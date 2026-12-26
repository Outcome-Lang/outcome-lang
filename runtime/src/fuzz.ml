(* ol fuzz: random event sequences for a program, checking what per-tick
   properties cannot say: that it never gets stuck.

   A property proved of every tick (always ...) says what holds in each
   state; it cannot say that something eventually stops: that a session
   marked working stops being working once its output goes quiet, that a
   worktree being removed leaves Removing, that a ping clears once its tab
   is gone. Those are stated as monitors, views the program declares beside
   its rules, by name:

     view stuck_NAME(...)     must be empty once the app has been left alone

   The driver runs seeded random sequences of events through the program,
   one event per tick as the host gives them (the verified incremental tick,
   IncrState, carrying the state), and now and then leaves the app alone: a
   quiet period, in which nobody acts and no process prints; the host only
   finishes what the app asked of it (every command it ran ends, each
   process it stopped reports that it has, one completion a tick) and its
   clock goes on ticking. After the quiet period every stuck_* view must be
   empty, in the last tick. A monitor that is not, or a tick that runs out
   of fuel, is reported with the events that led to it, shrunk to a short
   sequence that still does it, and a command line that runs it again.

   The events follow the program. For a desktop app (std/desktop.ol): the
   page is drawn (a tick with viewer(w), as the host draws each window) and
   what it shows is what is clicked: buttons and [data-click] elements,
   forms submitted with their named fields, data-keys keys, data-edit text,
   data-drag-out elements dragged out or dropped on data-drop ones; now and
   then on the page as drawn a tick earlier (the page lags the state). The
   processes are the pty facts the program draws: they print, report
   (OSC 7501), set titles, ring, notify, show progress and exit; one the
   program stops reports pty_stopped later. Commands (exec, exec_input,
   pipe), files read and written, folder pickers and notifications are
   answered later, in any order. The windows are the window facts; the
   clock only goes forward; now and then the app quits and starts again (a
   boot tick: no process and no unfinished command survives it). Strings
   come from small pools: the program's own string constants, a few paths
   and words; numbers from the state's. Any other input relation gets random
   values of its types.

   usage: ol fuzz FILE [--seed N] [--runs N] [--ticks N] [--quiet N]
                       [--quiet-ms MS] [--checks N] [--no-restart] [--cross] [-v]

   --runs sequences of --ticks events each (seeds N, N+1, ...), checked
   after --checks quiet periods each (spread over the run, the last at its
   end) of --quiet ticks --quiet-ms apart (by default 40 ticks 5 s apart:
   200 s). --cross runs the full tick beside the incremental one and checks
   they agree. *)

module C = Oc_core

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let int_of = function C.VInt z -> Some (Zint.int_of_z z) | _ -> None
let str_of = function C.VStr s -> Some s | _ -> None

(* ---------- events ---------- *)

type ev = {
  at : int; (* ms after the run's start *)
  viewer : int option; (* the window a page's event (or its clock) came from *)
  facts : (string * C.value list) list; (* without their tick id *)
  restart : bool; (* the app quit and started again: a boot tick *)
}

let show_ev (e : ev) =
  let facts = String.concat " + " (List.map (fun (n, vs) -> Zint.show_fact (n, vs)) e.facts) in
  Printf.sprintf "%8.1f s  %s%s%s" (float e.at /. 1000.)
    (if e.restart then (if e.at = 0 then "start (boot) " else "restart (boot) ") else "")
    (match e.viewer with Some w -> Printf.sprintf "[window %d] " w | None -> "")
    (if facts = "" then (if e.restart then "" else "clock") else facts)

(* what the host still owes the app: answers to what it asked *)
type req =
  | Exec of int (* exec, exec_input: exec_done *)
  | ExecBatch of int (* exec_batch: exec_batch_done *)
  | Pipe of int (* piped *)
  | ReadText of int (* text_read *)
  | ReadFile of int (* file_read *)
  | WriteText of int (* text_written *)
  | Pick of int (* folder_picked *)
  | Stopped of int (* pty_stopped *)

let req_of_fact (n, vs) =
  match (n, vs) with
  | "exec_done", id :: _ -> Option.map (fun i -> Exec i) (int_of id)
  | "exec_batch_done", id :: _ -> Option.map (fun i -> ExecBatch i) (int_of id)
  | "piped", id :: _ -> Option.map (fun i -> Pipe i) (int_of id)
  | "text_read", id :: _ -> Option.map (fun i -> ReadText i) (int_of id)
  | "file_read", id :: _ -> Option.map (fun i -> ReadFile i) (int_of id)
  | "text_written", id :: _ -> Option.map (fun i -> WriteText i) (int_of id)
  | "folder_picked", k :: _ -> Option.map (fun i -> Pick i) (int_of k)
  | "pty_stopped", id :: _ -> Option.map (fun i -> Stopped i) (int_of id)
  | _ -> None

type proc = { pid : int; cmd : string; cwd : string; alive : bool }

module SMap = Map.Make (String)

type world = {
  ist : C.ist;
  clock : int; (* the last tick's id: its time, in ms *)
  out : C.db; (* what the last tick output *)
  procs : proc list;
  pending : req list; (* oldest first *)
  windows : int list;
  notices : int list; (* notifications shown (their keys), latest first *)
  browsers : int list;
  stale : (int * cand list) list; (* each window's page as last drawn, the window last acted in first *)
  nticks : int;
  tried : int SMap.t; (* how often each kind of element was acted on *)
}

(* something the page offers *)
and cand = { cw : int; cf : (string * C.value list) list }

(* ---------- the program ---------- *)

type cfg = {
  seed : int;
  runs : int;
  ticks : int;
  quiet : int;
  quiet_ms : int;
  checks : int;
  restarts : bool;
  cross : bool;
  verbose : bool;
  trace : bool; (* print every event *)
  fuel : int;
  shrink_secs : float; (* how long a shrink may take *)
  watch : string list; (* relations to show along a shrunk sequence *)
}

let default_cfg =
  { seed = 1; runs = 20; ticks = 300; quiet = 40; quiet_ms = 5000; checks = 3; restarts = true; cross = false;
    verbose = false; trace = false; fuel = 100_000; shrink_secs = 120.; watch = [] }

type ctx = {
  cfg : cfg;
  prog : C.prog;
  init : C.db;
  inputs : (string * C.ty list) list; (* each input relation's columns *)
  outputs : string list;
  monitors : string list;
  states : string list; (* the state relations *)
  strs : string array; (* the program's string constants *)
  ints : int array; (* its small integer constants *)
  start : int; (* the clock at the first tick *)
  os : string;
  home : string;
  shell : string;
  tz : int;
}

let declared ctx n = List.mem_assoc n ctx.inputs
let fact n vs : C.fact = (Olart.intern n, vs)

(* the constants of the rules: string pools for the events *)
let constants (prog : C.prog) =
  let strs = Hashtbl.create 64 and ints = Hashtbl.create 16 in
  let value = function
    | C.VStr s when String.length s <= 60 -> Hashtbl.replace strs s ()
    | C.VInt z -> let i = Zint.int_of_z z in if abs i < 1000 then Hashtbl.replace ints i ()
    | _ -> ()
  in
  let rec expr (e : C.expr) =
    match e with
    | C.EConst (v, _) -> value v
    | C.EVar _ | C.ENil _ -> ()
    | C.EUn (_, a) | C.EFst a | C.ESnd a | C.EInl (_, a) | C.EInr (_, a) -> expr a
    | C.EBin (_, a, b) | C.EPair (a, b) | C.ECons (a, b) | C.ELet (_, a, b) -> expr a; expr b
    | C.ECase (a, _, b, _, c) | C.EIf (a, b, c) -> expr a; expr b; expr c
    | C.EFold (a, b, _, _, c) -> expr a; expr b; expr c
  in
  let lit = function
    | C.LPos (_, ps) | C.LNeg (_, ps) -> List.iter (function C.PConst v -> value v | _ -> ()) ps
    | C.LBind (_, e) | C.LGuard e | C.LIn (_, e) -> expr e
  in
  let rule (r : C.rule) =
    List.iter expr r.C.head_args;
    List.iter lit r.C.body;
    Option.iter expr r.C.ragg
  in
  List.iter (List.iter rule) prog.C.strata;
  List.iter rule prog.C.next_rules;
  let keys h = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) h []) in
  (Array.of_list (keys strs), Array.of_list (keys ints))

let is_monitor n = String.length n > 6 && String.sub n 0 6 = "stuck_"

let make_ctx cfg (prog : C.prog) (init : C.db) rng =
  let inputs, outputs, monitors =
    List.fold_left
      (fun (i, o, m) (d : C.reldecl) ->
        match d.C.rrole with
        | C.Input -> ((d.C.rname, d.C.rcols) :: i, o, m)
        | C.Output -> (i, d.C.rname :: o, m)
        | C.Derived when is_monitor d.C.rname -> (i, o, d.C.rname :: m)
        | _ -> (i, o, m))
      ([], [], []) prog.C.decls
  in
  let strs, ints = constants prog in
  let pick a = a.(Random.State.int rng (Array.length a)) in
  let os, home, shell =
    pick
      [| ("windows", "C:\\Users\\fuzz", "pwsh.exe"); ("linux", "/home/fuzz", "/bin/bash");
         ("macos", "/Users/fuzz", "/bin/zsh") |]
  in
  { cfg; prog; init; inputs = List.rev inputs; outputs; monitors = List.rev monitors; strs; ints;
    states = List.filter_map (fun (d : C.reldecl) -> if d.C.rrole = C.State then Some d.C.rname else None) prog.C.decls;
    (* some time in 2026, at a random hour *)
    start = 1_780_000_000_000 + Random.State.int rng 86_400_000; os; home; shell;
    tz = pick [| 0; 3_600_000; 7_200_000; -18_000_000; 19_800_000 |] }

(* ---------- values ---------- *)

let words = [| "x"; "main"; "hello world"; "fix the bug"; "09:30"; "23:59"; "1"; "2"; "-1"; "a\tb"; "ok" |]

let paths ctx =
  if ctx.os = "windows" then
    [| "C:\\Users\\fuzz\\code\\app"; "C:\\Users\\fuzz\\code\\app\\lib"; "C:\\Users\\fuzz\\code\\web"; "C:\\Users\\fuzz" |]
  else [| ctx.home ^ "/code/app"; ctx.home ^ "/code/app/lib"; ctx.home ^ "/code/web"; ctx.home |]

let pick rng a = a.(Random.State.int rng (Array.length a))
let pickl rng l = List.nth l (Random.State.int rng (List.length l))
let chance rng p = Random.State.float rng 1.0 < p

let rand_str ctx rng =
  let r = Random.State.int rng 100 in
  if r < 15 then ""
  else if r < 50 && Array.length ctx.strs > 0 then pick rng ctx.strs
  else if r < 75 then pick rng words
  else pick rng (paths ctx)

(* what a command printed: nothing, a line, or a few *)
let rand_out ctx rng =
  (* a line: a path, a word, or one of the program's constants (what it looks
     for in a command's output: "# branch.head ", "@@ "), alone or followed
     by more *)
  let line () =
    match Random.State.int rng 10 with
    | 0 | 1 | 2 -> pick rng (paths ctx)
    | 3 -> pick rng words
    | _ when Array.length ctx.strs = 0 -> pick rng words
    | 4 | 5 | 6 -> pick rng ctx.strs
    | _ ->
        pick rng ctx.strs
        ^ pick rng [| "main"; "1"; "-1,2 +1,3 @@"; "+1 -0"; pick rng (paths ctx); pick rng words; "a.txt"; "src/a.ml" |]
  in
  match Random.State.int rng 6 with
  | 0 -> ""
  | 1 -> line ()
  | _ -> String.concat "\n" (List.init (1 + Random.State.int rng 8) (fun _ -> line ())) ^ "\n"

(* a number of the state's (an id, mostly), or a small constant *)
let rand_int ctx rng (w : world) =
  let db = (C.ist_db w.ist) in
  let from_state () =
    match db with
    | [] -> None
    | _ -> (
        let _, vs = List.nth db (Random.State.int rng (List.length db)) in
        match List.filter_map int_of vs with [] -> None | is -> Some (List.nth is (Random.State.int rng (List.length is))))
  in
  match Random.State.int rng 3 with
  | 0 | 1 -> (match from_state () with Some i -> i | None -> Random.State.int rng 5)
  | _ -> if Array.length ctx.ints > 0 && chance rng 0.7 then pick rng ctx.ints else Random.State.int rng 5 - 1

let rec rand_value ctx rng w (t : C.ty) =
  match t with
  | C.TUnit -> C.VUnit
  | C.TBool -> C.VBool (Random.State.bool rng)
  | C.TInt -> vint (rand_int ctx rng w)
  | C.TStr -> vstr (rand_str ctx rng)
  | C.TProd (a, b) -> C.VPair (rand_value ctx rng w a, rand_value ctx rng w b)
  | C.TSum (a, b) -> if Random.State.bool rng then C.VInl (rand_value ctx rng w a) else C.VInr (rand_value ctx rng w b)
  | C.TList a ->
      List.fold_left (fun acc _ -> C.VCons (rand_value ctx rng w a, acc)) C.VNil (List.init (Random.State.int rng 3) Fun.id)

(* ---------- ticks ---------- *)

exception Out_of_fuel of int

let host_facts ctx ~boot ~viewer rid =
  let r = vint rid in
  let f n vs = if declared ctx n then [ fact n (r :: vs) ] else [] in
  f "tick" [] @ f "now" [ r ] @ f "host" [ vstr ctx.os; vstr ctx.home; vstr ctx.shell ] @ f "tz" [ vint ctx.tz ]
  @ (if boot then f "boot" [] else [])
  @ match viewer with Some v -> f "viewer" [ vint v ] | None -> []

let inputs_of ctx ~boot ~viewer rid facts =
  host_facts ctx ~boot ~viewer rid
  @ List.filter_map (fun (n, vs) -> if declared ctx n then Some (fact n (vint rid :: vs)) else None) facts

let rows out name = List.filter_map (fun ((r, vs) : C.fact) -> if r = name then Some vs else None) out

let sorted (db : C.db) = List.sort compare db

(* the tick of an event: the world after it *)
let step ?on_tick ctx (w : world) (e : ev) : world =
  let rid = max (ctx.start + e.at) (w.clock + 1) in
  let w = if e.restart then { w with procs = []; pending = []; notices = []; browsers = []; stale = [] } else w in
  (* what the event answers is owed no more *)
  let pending =
    List.fold_left
      (fun pend f ->
        match req_of_fact f with
        | Some q ->
            let rec drop = function [] -> [] | x :: r -> if x = q then r else x :: drop r in
            drop pend
        | None -> pend)
      w.pending e.facts
  in
  let procs =
    List.map
      (fun p -> if List.exists (function "pty_exit", id :: _ -> int_of id = Some p.pid | _ -> false) e.facts then { p with alive = false } else p)
      w.procs
  in
  let inputs = inputs_of ctx ~boot:(e.restart || w.nticks = 0) ~viewer:e.viewer rid e.facts in
  Option.iter (fun f -> f (C.ist_db w.ist) inputs) on_tick;
  let ist, out =
    match C.ist_tick w.ist inputs with
    | Some (((i, _), _), out) -> (i, out)
    | None -> raise (Out_of_fuel w.nticks)
  in
  if ctx.cfg.cross then begin
    match C.tick ctx.cfg.fuel ctx.prog (C.ist_db w.ist) inputs with
    | Some (st, out') ->
        if sorted st <> sorted (C.ist_db ist) || sorted out' <> sorted out then
          failwith (Printf.sprintf "tick %d: the incremental tick and the full tick disagree" w.nticks)
    | None -> failwith (Printf.sprintf "tick %d: the full tick ran out of fuel, the incremental one did not" w.nticks)
  end;
  let rows = rows out in
  (* the processes the pty facts ask for: a changed or missing one is stopped *)
  let want =
    List.filter_map
      (function [ id; cmd; cwd ] -> (match (int_of id, str_of cmd, str_of cwd) with Some i, Some c, Some d -> Some (i, (c, d)) | _ -> None) | _ -> None)
      (rows "pty")
  in
  let stopped, kept =
    List.partition (fun p -> match List.assoc_opt p.pid want with Some (c, d) -> c <> p.cmd || d <> p.cwd | None -> true) procs
  in
  let pending = pending @ List.filter_map (fun p -> if p.alive then Some (Stopped p.pid) else None) stopped in
  let procs =
    kept @ List.filter_map (fun (i, (c, d)) -> if List.exists (fun p -> p.pid = i) kept then None else Some { pid = i; cmd = c; cwd = d; alive = true }) want
  in
  let ids name k = List.filter_map (fun vs -> Option.bind (List.nth_opt vs 1) int_of |> Option.map k) (rows name) in
  let picks = match ids "pick_folder" (fun k -> Pick k) with p :: _ -> [ p ] | [] -> [] in
  let pending =
    pending @ ids "exec" (fun i -> Exec i) @ ids "exec_input" (fun i -> Exec i) @ ids "exec_batch" (fun i -> ExecBatch i) @ ids "pipe" (fun i -> Pipe i)
    @ ids "read_text" (fun i -> ReadText i) @ ids "read_file" (fun i -> ReadFile i) @ ids "write_text" (fun i -> WriteText i)
    @ picks
  in
  let windows =
    if List.mem "window" ctx.outputs then
      match List.filter_map (function id :: _ -> int_of id | [] -> None) (rows "window") with [] -> w.windows | l -> l
    else [ 0 ]
  in
  let notices = List.filteri (fun i _ -> i < 6) (ids "notify" Fun.id @ w.notices) in
  let browsers = if List.mem "browser" ctx.outputs then List.filter_map (function id :: _ -> int_of id | [] -> None) (rows "browser") else [] in
  { ist; clock = rid; out; procs; pending; windows; notices; browsers; stale = w.stale; nticks = w.nticks + 1; tried = w.tried }

let world0 ctx =
  { ist = C.ist_new ctx.cfg.fuel ctx.prog (C.add_facts ctx.init []); clock = ctx.start - 1; out = []; procs = []; pending = [];
    windows = [ 0 ]; notices = []; browsers = []; stale = []; nticks = 0; tried = SMap.empty }

(* ---------- the page ---------- *)

(* what a window's page offers to do, drawn as the host draws it *)
let page_cands ctx rng (w : world) win : cand list =
  let inputs = host_facts ctx ~boot:false ~viewer:(Some win) (w.clock + 1) in
  match C.ist_tick w.ist inputs with
  | None -> []
  | Some (_, out) ->
      let nodes = Hashtbl.create 256 and attrs = Hashtbl.create 256 and kids = Hashtbl.create 256 in
      List.iter
        (function
          | [ C.VStr k; key; C.VStr pk; pkey; _; C.VStr tag ] ->
              Hashtbl.replace nodes (k, key) (tag, (pk, pkey));
              Hashtbl.add kids (pk, pkey) (k, key)
          | _ -> ())
        (rows out "node");
      List.iter (function [ C.VStr k; key; C.VStr n; C.VStr v ] -> Hashtbl.add attrs (k, key) (n, v) | _ -> ()) (rows out "attr");
      let attr el n = List.assoc_opt n (Hashtbl.find_all attrs el) in
      let has el n = attr el n <> None in
      let tag el = match Hashtbl.find_opt nodes el with Some (t, _) -> t | None -> "" in
      let rec form_of el =
        match Hashtbl.find_opt nodes el with
        | Some (_, parent) -> if tag parent = "form" then Some parent else if Hashtbl.mem nodes parent then form_of parent else None
        | None -> None
      in
      let rec inside el anc = match Hashtbl.find_opt nodes el with Some (_, p) -> p = anc || (Hashtbl.mem nodes p && inside p anc) | None -> false in
      let els = Hashtbl.fold (fun el _ acc -> el :: acc) nodes [] |> List.sort compare in
      let c facts = { cw = win; cf = facts } in
      let el_vs (k, key) = [ vstr k; key ] in
      let rec descendants el = List.concat_map (fun k -> k :: descendants k) (List.rev (Hashtbl.find_all kids el)) in
      let field_value el =
        let t = tag el in
        if t = "select" then
          match List.filter_map (fun o -> if tag o = "option" then attr o "value" else None) (descendants el) with
          | [] -> ""
          | vs -> pickl rng vs
        else match attr el "value" with Some v when chance rng 0.3 -> v | _ -> rand_str ctx rng
      in
      let drops = List.filter (fun el -> has el "data-drop") els in
      List.concat_map
        (fun el ->
          let t = tag el in
          let submit_button = t = "button" && form_of el <> None && (match attr el "type" with Some ("button" | "reset") -> false | _ -> true) in
          let clicks =
            if (not submit_button)
               && (has el "data-click" || t = "button" || (t = "a" && not (has el "href"))
                  || (t = "input" && (match attr el "type" with Some ("checkbox" | "radio") -> true | _ -> false)))
            then [ c [ ("click", el_vs el) ] ]
            else []
          in
          let submits =
            if t = "form" then
              let fields =
                List.filter_map
                  (fun d ->
                    match attr d "name" with
                    | Some n when n <> "" && not (has d "disabled") -> Some ("field", [ vstr n; vstr (field_value d) ])
                    | _ -> None)
                  (descendants el)
              in
              (* the first value of each name *)
              let fields = List.fold_left (fun acc (r, vs) -> if List.exists (fun (_, vs') -> List.hd vs' = List.hd vs) acc then acc else acc @ [ (r, vs) ]) [] fields in
              [ c (("submitted", el_vs el) :: fields) ]
            else []
          in
          let edit () = ("edited", el_vs el @ (let v = rand_str ctx rng in [ vstr v; vint (String.length v); vint (String.length v) ])) in
          let edits = if has el "data-edit" then [ c [ edit () ] ] else [] in
          let keys =
            match attr el "data-keys" with
            | Some ks ->
                List.filter_map
                  (fun k -> if k = "" then None else Some (c (("keydown", el_vs el @ [ vstr k ]) :: (if has el "data-edit" then [ edit () ] else []))))
                  (String.split_on_char ' ' ks)
            | None -> []
          in
          let drags =
            if has el "data-drag-out" then
              c [ ("dragged_out", el_vs el) ]
              :: List.concat_map
                   (fun d ->
                     if d = el || inside d el then []
                     else
                       let zones = String.split_on_char ' ' (Option.value ~default:"" (attr d "data-drop")) in
                       let ats = if List.mem "before" zones || List.mem "after" zones then [ "before"; "after" ] else [ "left"; "center"; "right" ] in
                       List.filter_map
                         (fun a -> if List.mem a zones then Some (c [ ("dropped", el_vs el @ el_vs d @ [ vstr a ]) ]) else None)
                         ats)
                   drops
            else []
          in
          let loads =
            if t = "iframe" && has el "data-load" then [ c [ ("widget", el_vs el @ [ vstr "load"; vstr (Option.value ~default:"" (attr el "src")) ]) ] ]
            else []
          in
          clicks @ submits @ edits @ keys @ drags @ loads)
        els

(* what names a page's element in an event (not the text typed in it) *)
let page_key (facts : (string * C.value list) list) =
  match facts with
  | (("submitted" | "edited") as n, k :: key :: _) :: _ -> Some (n, [ k; key ])
  | ("widget", k :: key :: name :: _) :: _ -> Some ("widget", [ k; key; name ])
  | ((("click" | "keydown" | "dragged_out" | "dropped") as n), vs) :: _ -> Some (n, vs)
  | _ -> None

(* ---------- random events ---------- *)

let answer ctx rng (q : req) : string * C.value list =
  let code () = match Random.State.int rng 10 with 0 -> -1 | 1 | 2 -> 1 | _ -> 0 in
  match q with
  | Exec i -> let c = code () in ("exec_done", [ vint i; vint c; vstr (if c = -1 then "could not start" else rand_out ctx rng) ])
  | ExecBatch i -> let c = code () in ("exec_batch_done", [ vint i; vint c; vstr (if c = -1 then "could not start" else rand_out ctx rng) ])
  | Pipe i -> ("piped", [ vint i; vint (code ()) ])
  | ReadText i -> ("text_read", [ vint i; vint (pick rng [| 0; 0; 0; 1; 2 |]) ])
  | ReadFile i ->
      let c = pick rng [| 0; 0; 0; 1; 2; 3 |] in
      ("file_read", [ vint i; vint c; vstr (if c = 0 then rand_out ctx rng else "") ])
  | WriteText i -> if chance rng 0.8 then ("text_written", [ vint i; vint 0; vstr "" ]) else ("text_written", [ vint i; vint 1; vstr "access denied" ])
  | Pick k -> ("folder_picked", [ vint k; vstr (if chance rng 0.25 then "" else pick rng (paths ctx)) ])
  | Stopped i -> ("pty_stopped", [ vint i ])

let statuses = [| "idle"; "working"; "working"; "done"; "blocked"; "error"; "clear" |]
let status_kinds = [| ""; "permission"; "question"; "auth" |]

let proc_event ctx rng (p : proc) =
  let i = vint p.pid in
  match Random.State.int rng 100 with
  | r when r < 55 -> ("pty_output", [ i ])
  | r when r < 70 ->
      ( "pty_status",
        [ i; vstr (pick rng statuses); vstr (pick rng status_kinds); vstr (if chance rng 0.5 then "" else rand_str ctx rng);
          vstr (if chance rng 0.9 then "" else "other") ] )
  | r when r < 77 -> ("pty_title", [ i; vstr (rand_str ctx rng) ])
  | r when r < 82 -> ("pty_bell", [ i ])
  | r when r < 87 -> ("pty_notify", [ i; vstr (rand_str ctx rng); vstr (rand_str ctx rng) ])
  | r when r < 92 -> ("pty_progress", [ i; vint (Random.State.int rng 5); vint (Random.State.int rng 101) ])
  | _ -> ("pty_exit", [ i; vint (pick rng [| 0; 0; 1; 130; -1 |]) ])

let handled =
  [ "tick"; "now"; "host"; "tz"; "boot"; "viewer"; "click"; "submitted"; "field"; "keydown"; "edited"; "dragged_out"; "dropped";
    "widget"; "focused"; "pty_output"; "pty_exit"; "pty_stopped"; "pty_status"; "pty_title"; "pty_bell"; "pty_notify";
    "pty_progress"; "exec_done"; "exec_batch_done"; "piped"; "file_read"; "text_read"; "text_written"; "folder_picked"; "notice_clicked";
    "browser_closed"; "window_closed"; "cli" ]

let rand_dt rng =
  match Random.State.int rng 100 with
  | r when r < 60 -> 50 + Random.State.int rng 950
  | r when r < 85 -> 1000 + Random.State.int rng 3000
  | r when r < 97 -> 4000 + Random.State.int rng 11000
  | _ -> 15000 + Random.State.int rng 105000

let gen ctx rng (w : world) : world * ev =
  let at = w.clock + rand_dt rng - ctx.start in
  let ev ?viewer ?(restart = false) facts = { at; viewer; facts; restart } in
  let win () = pickl rng w.windows in
  let live = List.filter (fun p -> p.alive) w.procs in
  let others = List.filter (fun (n, _) -> not (List.mem n handled)) ctx.inputs in
  let weighted l =
    let total = List.fold_left (fun a (k, _) -> a + k) 0 l in
    let r = ref (Random.State.int rng total) in
    snd (List.find (fun (k, _) -> if !r < k then true else (r := !r - k; false)) l)
  in
  let page () =
    (* the page as drawn a tick ago, now and then: the user acts on what was shown *)
    (* mostly in the window acted in last (where a menu or dialog was opened) *)
    let v = match w.stale with (v0, _) :: _ when List.mem v0 w.windows && chance rng 0.7 -> v0 | _ -> win () in
    let now = page_cands ctx rng w v in
    let prev = Option.value ~default:[] (List.assoc_opt v w.stale) in
    (* what just appeared (a dialog, a menu, a form) is what is acted on
       next, more often than not *)
    let fresh = if prev = [] then [] else let old = List.map (fun c -> page_key c.cf) prev in List.filter (fun c -> not (List.mem (page_key c.cf) old)) now in
    let cs =
      if prev <> [] && chance rng 0.15 then prev
      else if fresh <> [] && chance rng 0.6 then fresh
      else now
    in
    let w = { w with stale = (v, now) :: List.remove_assoc v w.stale } in
    (* what kind of thing is done, then which element: a page with many
       drop targets is not mostly dragged about *)
    let kind c = match c.cf with (n, _) :: _ -> n | [] -> "" in
    let weight = function
      | "click" -> 60 | "submitted" -> 12 | "keydown" -> 10 | "edited" -> 6 | "dragged_out" -> 4 | "dropped" -> 5 | _ -> 3
    in
    let kinds = List.sort_uniq compare (List.map kind cs) in
    if kinds = [] then (w, ev ~viewer:v [])
    else
      let k = weighted (List.map (fun k -> (weight k, k)) kinds) in
      (* the kinds of element acted on less so far likelier: what a click
         opens (a dialog's buttons, a form) gets its turn *)
      let elem c = match c.cf with (n, C.VStr k :: _) :: _ -> n ^ ":" ^ k | _ -> kind c in
      let tried c = Option.value ~default:0 (SMap.find_opt (elem c) w.tried) in
      let c = weighted (List.map (fun c -> (1 + (60 / (1 + tried c)), c)) (List.filter (fun c -> kind c = k) cs)) in
      ({ w with tried = SMap.add (elem c) (tried c + 1) w.tried }, ev ~viewer:c.cw c.cf)
  in
  let has_page = List.exists (fun n -> declared ctx n) [ "click"; "submitted"; "keydown"; "edited"; "dragged_out"; "dropped" ] in
  let same f () = (w, f ()) in
  let others =
    List.concat
      [ (if declared ctx "focused" then [ (3, same (fun () -> ev ~viewer:(win ()) [ ("focused", [ C.VBool (Random.State.bool rng) ]) ])) ] else []);
        (if declared ctx "window_closed" && List.length w.windows > 1 then [ (1, same (fun () -> ev [ ("window_closed", [ vint (win ()) ]) ])) ] else []);
        (if declared ctx "notice_clicked" && w.notices <> [] then [ (1, same (fun () -> ev [ ("notice_clicked", [ vint (pickl rng w.notices) ]) ])) ] else []);
        (if declared ctx "browser_closed" && w.browsers <> [] then [ (1, same (fun () -> ev [ ("browser_closed", [ vint (pickl rng w.browsers) ]) ])) ] else []);
        (if declared ctx "cli" then
           [ ( 1,
               same (fun () ->
                   let word () = if chance rng 0.3 then string_of_int (rand_int ctx rng w) else rand_str ctx rng in
                   ev [ ("cli", [ vint (Random.State.int rng 1000); vstr (String.concat "\t" (List.init (1 + Random.State.int rng 3) (fun _ -> word ()))) ]) ]) ) ]
         else []);
        List.map
          (fun (n, tys) ->
            ( 1,
              same (fun () ->
                  match tys with
                  | C.TInt :: rest -> ev ~viewer:(win ()) [ (n, List.map (rand_value ctx rng w) rest) ]
                  | _ -> ev ~viewer:(win ()) [ (n, List.map (rand_value ctx rng w) tys) ]) ))
          others ]
  in
  (* each kind of event by its weight, among those that can happen now *)
  let kinds =
    List.concat
      [ (if ctx.cfg.restarts && declared ctx "boot" then [ (10, same (fun () -> ev ~restart:true [])) ] else []);
        [ (120, same (fun () -> ev ~viewer:(win ()) [])) ];
        (if has_page then [ (450, page) ] else []);
        (if w.pending <> [] then
           [ ( 100 + (60 * min 10 (List.length w.pending)),
               same (fun () ->
                   (* any answer owed, the older ones likelier (likelier still with more owed: the host answers within moments) *)
                   let n = List.length w.pending in
                   let k = min (Random.State.int rng n) (Random.State.int rng n) in
                   ev [ answer ctx rng (List.nth w.pending k) ]) ) ]
         else []);
        (* the host gives every batched command that ended since, in one tick (one fact for each id) *)
        (let batch = List.sort_uniq compare (List.filter_map (function ExecBatch i -> Some i | _ -> None) w.pending) in
         if List.length batch >= 2 then
           [ (80, same (fun () -> ev (List.map (fun i -> answer ctx rng (ExecBatch i)) (List.filteri (fun k _ -> k < 6) batch)))) ]
         else []);
        (if live <> [] then [ (200, same (fun () -> ev [ proc_event ctx rng (pickl rng live) ])) ] else []);
        (if others <> [] then [ (70, fun () -> weighted others ()) ] else []) ]
  in
  weighted kinds ()

(* ---------- quiet periods and monitors ---------- *)

(* Nobody acts and nothing prints: each answer owed comes (one a tick, the
   oldest first), and the clock ticks, quiet_ms apart. The stuck_* facts of
   the last tick. *)
let settle ctx (w : world) : world * C.fact list =
  let first = match w.windows with v :: _ -> Some v | [] -> None in
  let viewer = if declared ctx "viewer" then first else None in
  let w = ref w in
  for k = 1 to ctx.cfg.quiet do
    (* every answer owed (and owed since), 20 ms apart, then the clock *)
    let n = ref 0 in
    while !w.pending <> [] && !n < 500 do
      let q = List.hd !w.pending in
      let rng = Random.State.make [| !w.clock; k; !n |] in
      w := step ctx !w { at = !w.clock + 20 - ctx.start; viewer = None; facts = [ answer ctx rng q ]; restart = false };
      incr n
    done;
    w := step ctx !w { at = !w.clock + ctx.cfg.quiet_ms - ctx.start; viewer; facts = []; restart = false }
  done;
  let rid = !w.clock + ctx.cfg.quiet_ms in
  let inputs = inputs_of ctx ~boot:false ~viewer rid [] in
  match C.tick_d ctx.cfg.fuel ctx.prog (C.ist_db !w.ist) inputs with
  | Some (d, _) -> (!w, List.filter (fun ((r, _) : C.fact) -> is_monitor r) d)
  | None -> raise (Out_of_fuel !w.nticks)

(* ---------- runs ---------- *)

type failure = Stuck of string (* a monitor *) | Fuel

let show_failure = function Stuck m -> "monitor " ^ m | Fuel -> "a tick ran out of fuel"

(* the events again, from the start, then a quiet period: what fails *)

(* Whether an event could happen now (in a shrunk sequence it may not: the
   window it came from, the process, the request or the element it answers
   may be gone): one that could not is left out. One from a window that is
   not open comes from the first window (window ids depend on the windows
   opened before). *)
let possible ctx (w : world) (e : ev) : ev option * world =
  let live i = List.exists (fun p -> p.alive && Some p.pid = int_of i) w.procs in
  let e =
    match (e.viewer, w.windows) with
    | Some v, first :: _ when not (List.mem v w.windows) -> { e with viewer = Some first }
    | _ -> e
  in
  let viewer_ok = match e.viewer with Some v -> List.mem v w.windows | None -> true in
  let fact_ok (n, vs) =
    match (n, vs) with
    | ("pty_output" | "pty_exit" | "pty_status" | "pty_title" | "pty_bell" | "pty_notify" | "pty_progress"), i :: _ -> live i
    | "window_closed", v :: _ -> List.length w.windows > 1 && List.exists (fun x -> Some x = int_of v) w.windows
    | "notice_clicked", k :: _ -> List.exists (fun x -> Some x = int_of k) w.notices
    | "browser_closed", b :: _ -> List.exists (fun x -> Some x = int_of b) w.browsers
    | _ -> ( match req_of_fact (n, vs) with Some q -> List.mem q w.pending | None -> true)
  in
  if not (viewer_ok && List.for_all fact_ok e.facts) then (None, w)
  else
    match (page_key e.facts, e.viewer) with
    | Some k, Some v ->
        (* on the page as drawn now, or as it was drawn before *)
        let now = page_cands ctx (Random.State.make [| 0 |]) w v in
        let prev = Option.value ~default:[] (List.assoc_opt v w.stale) in
        let ok = List.exists (fun c -> page_key c.cf = Some k) (now @ prev) in
        ((if ok then Some e else None), { w with stale = (v, now) :: List.remove_assoc v w.stale })
    | _ -> (Some e, w)

(* the events again, from the start (those that can happen), then a quiet
   period: what fails, the stuck facts, and the events that happened *)
let replay ctx (evs : ev list) : failure list * C.fact list * ev list =
  let step_if (w, done_) e = match possible ctx w e with Some e, w -> (step ctx w e, e :: done_) | None, w -> (w, done_) in
  match List.fold_left step_if (world0 ctx, []) evs with
  | exception Out_of_fuel _ -> ([ Fuel ], [], evs)
  | w, done_ -> (
      match settle ctx w with
      | exception Out_of_fuel _ -> ([ Fuel ], [], List.rev done_)
      | _, facts -> (List.sort_uniq compare (List.map (fun ((r, _) : C.fact) -> Stuck r) facts), facts, List.rev done_))

(* Delta debugging (ddmin) on the events after the first (the app's start):
   the shortest sequence found that still fails the same way, within
   shrink_secs. The world after each prefix of the current sequence is kept,
   so a try replays only what follows the part it leaves out. *)
let shrink ctx (target : failure) (evs : ev list) : ev list =
  let deadline = Unix.gettimeofday () +. ctx.cfg.shrink_secs in
  let out_of_time () = Unix.gettimeofday () > deadline in
  let step_if w e = match possible ctx w e with Some e, w -> step ctx w e | None, w -> w in
  let next w e = match w with None -> None | Some w -> ( try Some (step_if w e) with Out_of_fuel _ -> None) in
  (* the worlds after each event of l, from w (None: out of fuel) *)
  let worlds w l = Array.of_list (List.rev (snd (List.fold_left (fun (w, acc) e -> let w' = next w e in (w', w' :: acc)) (w, []) l))) in
  let fails (w : world option) =
    match w with
    | None -> target = Fuel
    | Some w -> (
        match settle ctx w with
        | exception Out_of_fuel _ -> target = Fuel
        | _, facts -> List.exists (fun ((r, _) : C.fact) -> Stuck r = target) facts)
  in
  let arr = ref (Array.of_list evs) in
  (* pre.(k): the world after the first k events *)
  let pre = ref (Array.append [| Some (world0 ctx) |] (worlds (Some (world0 ctx)) evs)) in
  (* leave out the events a to b - 1 *)
  let try_remove a b =
    (not (out_of_time ()))
    &&
    let rest = Array.to_list (Array.sub !arr b (Array.length !arr - b)) in
    let tail = worlds !pre.(a) rest in
    let last = if Array.length tail = 0 then !pre.(a) else tail.(Array.length tail - 1) in
    fails last
    && begin
         arr := Array.append (Array.sub !arr 0 a) (Array.of_list rest);
         pre := Array.append (Array.sub !pre 0 (a + 1)) tail;
         true
       end
  in
  (* the first event (the start) stays *)
  let rec dd n =
    let len = Array.length !arr - 1 in
    if len > 1 && not (out_of_time ()) then begin
      let size = (len + n - 1) / n in
      let rec go i =
        if i * size >= len then false
        else
          let a = 1 + (i * size) in
          if try_remove a (min (1 + len) (a + size)) then true else go (i + 1)
      in
      if go 0 then dd (max (n - 1) 2) else if n < len then dd (min len (2 * n))
    end
  in
  dd 2;
  (* then each event alone, from the end *)
  let i = ref (Array.length !arr - 1) in
  while !i >= 1 && not (out_of_time ()) do
    ignore (try_remove !i (!i + 1));
    decr i
  done;
  Array.to_list !arr

(* --watch: the sequence again, each event with what changed in the watched
   relations (state, views, inputs and outputs) in its tick *)
let watch_replay ctx (evs : ev list) =
  let watched ((r, _) : C.fact) = List.mem r ctx.cfg.watch in
  let prev = ref [] in
  let show st inputs =
    match C.tick_d ctx.cfg.fuel ctx.prog st inputs with
    | Some (d, _) ->
        let now = List.sort_uniq compare (List.filter watched d) in
        List.iter (fun f -> if not (List.mem f now) then Printf.printf "               - %s\n" (Zint.show_fact f)) !prev;
        List.iter (fun f -> if not (List.mem f !prev) then Printf.printf "               + %s\n" (Zint.show_fact f)) now;
        prev := now
    | None -> print_endline "               (out of fuel)"
  in
  Printf.printf "  watching %s:\n" (String.concat ", " ctx.cfg.watch);
  let w =
    List.fold_left
      (fun w e ->
        match possible ctx w e with
        | Some e, w ->
            Printf.printf "    %s\n" (show_ev e);
            step ~on_tick:show ctx w e
        | None, w -> w)
      (world0 ctx) evs
  in
  match settle ctx w with
  | w', _ ->
      Printf.printf "    after the quiet period:\n";
      let viewer = match w'.windows with v :: _ when declared ctx "viewer" -> Some v | _ -> None in
      show (C.ist_db w'.ist) (inputs_of ctx ~boot:false ~viewer (w'.clock + ctx.cfg.quiet_ms) [])
  | exception Out_of_fuel _ -> print_endline "    the quiet period ran out of fuel"

type stats = { mutable seqs : int; mutable nticks : int; mutable nchecks : int; mutable hits : (failure * int) list;
               kinds : (string, int) Hashtbl.t; (* events by their first fact, or "clock" *)
               reached : (string, int) Hashtbl.t; (* the runs in which each relation had facts *)
               mutable shrunk : (failure * ev list) list (* each failure found first, and its shrunk sequence *) }

let run_one ctx st ~file run_seed (report : ctx -> failure -> ev list -> C.fact list -> unit) =
  let rng = Random.State.make [| run_seed |] in
  let ctx = make_ctx ctx.cfg ctx.prog ctx.init rng in
  let cfg = ctx.cfg in
  let boot = { at = 0; viewer = None; facts = []; restart = true } in
  let evs = ref [ boot ] in
  let found = ref false in
  let reached = Hashtbl.create 64 in
  let record_hit fs facts =
    let seq = List.rev !evs in
    List.iter
      (fun f ->
        let seen = List.mem_assoc f st.hits in
        st.hits <- (match List.assoc_opt f st.hits with Some n -> (f, n + 1) :: List.remove_assoc f st.hits | None -> (f, 1) :: st.hits);
        if not seen then begin
          Printf.printf "\n%s: %s, run with seed %d (ol fuzz %s --seed %d --runs 1 --ticks %d%s), after %d events\n%!" file (show_failure f)
            run_seed file run_seed cfg.ticks (if cfg.restarts then "" else " --no-restart") (List.length seq);
          report ctx f seq facts
        end)
      fs;
    found := true
  in
  let checks = List.init (max 1 cfg.checks) (fun k -> cfg.ticks * (k + 1) / max 1 cfg.checks) in
  (try
     let w = ref (step ctx (world0 ctx) boot) in
     let t = ref 1 in
     while (not !found) && !t <= cfg.ticks do
       let w', e = gen ctx rng !w in
       evs := e :: !evs;
       if cfg.trace then print_endline (show_ev e);
       (match step ctx w' e with
        | w'' -> w := w''; List.iter (fun ((r, _) : C.fact) -> Hashtbl.replace reached r ()) (C.ist_db w''.ist)
        | exception Out_of_fuel _ -> record_hit [ Fuel ] []);
       st.nticks <- st.nticks + 1;
       (let k = match e.facts with (n, _) :: _ -> n | [] -> if e.restart then "restart" else "clock" in
        Hashtbl.replace st.kinds k (1 + Option.value ~default:0 (Hashtbl.find_opt st.kinds k)));
       if (not !found) && List.mem !t checks then begin
         st.nchecks <- st.nchecks + 1;
         match settle ctx !w with
         | w'', [] -> st.nticks <- st.nticks + cfg.quiet; ignore w''
         | _, facts -> record_hit (List.sort_uniq compare (List.map (fun ((r, _) : C.fact) -> Stuck r) facts)) facts
         | exception Out_of_fuel _ -> record_hit [ Fuel ] []
       end;
       incr t
     done
   with Out_of_fuel _ -> record_hit [ Fuel ] []);
  Hashtbl.iter (fun r () -> Hashtbl.replace st.reached r (1 + Option.value ~default:0 (Hashtbl.find_opt st.reached r))) reached;
  st.seqs <- st.seqs + 1

let main cfg ~file (p : Elab.program) =
  let ctx = make_ctx cfg p.Elab.prog (C.add_facts p.Elab.init []) (Random.State.make [| 0 |]) in
  Printf.printf "%s: %d input relations; monitors: %s\n%!" file (List.length ctx.inputs)
    (if ctx.monitors = [] then "none (declare views named stuck_...)" else String.concat ", " ctx.monitors);
  let st = { seqs = 0; nticks = 0; nchecks = 0; hits = []; kinds = Hashtbl.create 32; reached = Hashtbl.create 64; shrunk = [] } in
  let report ctx f seq facts =
    let seq = shrink ctx f seq in
    let fs, facts', seq' = replay ctx seq in
    let seq, facts = if List.mem f fs then (seq', facts') else (seq, facts) in
    st.shrunk <- st.shrunk @ [ (f, seq) ];
    Printf.printf "  shrunk to %d events:\n" (List.length seq);
    List.iter (fun e -> Printf.printf "    %s\n" (show_ev e)) seq;
    (match f with
     | Stuck m ->
         Printf.printf "  then %d quiet ticks %d ms apart; still there:\n" cfg.quiet cfg.quiet_ms;
         List.iter (fun ((r, vs) : C.fact) -> if r = m then Printf.printf "    %s\n" (Zint.show_fact (r, vs))) facts
     | Fuel -> ());
    if cfg.watch <> [] then watch_replay ctx seq;
    flush stdout
  in
  for r = 0 to cfg.runs - 1 do
    run_one ctx st ~file (cfg.seed + r) report;
    if cfg.verbose then Printf.printf "run %d (seed %d): %d ticks so far\n%!" r (cfg.seed + r) st.nticks
  done;
  Printf.printf "\n%d sequences (seeds %d to %d), %d ticks, %d quiet periods checked: %s\n%!" st.seqs cfg.seed (cfg.seed + cfg.runs - 1)
    st.nticks st.nchecks
    (if st.hits = [] then "no monitor hit, no tick out of fuel"
     else String.concat ", " (List.map (fun (f, n) -> Printf.sprintf "%s (%d runs)" (show_failure f) n) (List.rev st.hits)));
  if cfg.verbose then begin
    let ks = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k n acc -> (k, n) :: acc) st.kinds []) in
    Printf.printf "events: %s\n" (String.concat ", " (List.map (fun (k, n) -> Printf.sprintf "%s %d" k n) ks));
    (* how much of the program the runs reached *)
    let runs r = Option.value ~default:0 (Hashtbl.find_opt st.reached r) in
    let never = List.filter (fun r -> runs r = 0) ctx.states in
    Printf.printf "state relations, by the runs that had facts of them: %s\n"
      (String.concat ", " (List.map (fun r -> Printf.sprintf "%s %d" r (runs r)) (List.filter (fun r -> runs r > 0) ctx.states)));
    Printf.printf "state relations never reached: %s\n%!" (if never = [] then "none" else String.concat ", " never)
  end;
  st

let parse_args (args : string list) =
  let rec go cfg = function
    | "--seed" :: n :: r -> go { cfg with seed = int_of_string n } r
    | "--runs" :: n :: r -> go { cfg with runs = int_of_string n } r
    | "--ticks" :: n :: r -> go { cfg with ticks = int_of_string n } r
    | "--quiet" :: n :: r -> go { cfg with quiet = int_of_string n } r
    | "--quiet-ms" :: n :: r -> go { cfg with quiet_ms = int_of_string n } r
    | "--checks" :: n :: r -> go { cfg with checks = int_of_string n } r
    | "--shrink-secs" :: n :: r -> go { cfg with shrink_secs = float_of_string n } r
    | "--watch" :: l :: r -> go { cfg with watch = String.split_on_char ',' l } r
    | "--no-restart" :: r -> go { cfg with restarts = false } r
    | "--cross" :: r -> go { cfg with cross = true } r
    | "-v" :: r -> go { cfg with verbose = true } r
    | "--trace" :: r -> go { cfg with trace = true } r
    | _ :: r -> go cfg r
    | [] -> cfg
  in
  go default_cfg args
