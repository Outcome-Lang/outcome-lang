(* terminol's ticks as ol-desktop runs them, without windows or processes:
   the app's ticks (incremental, IncrState.ist_tick, as the host carries
   them), each window's page tick and the JSON the host would send it, the
   terminals' program (std/term.ol) fed what processes print, typed keys and
   draws. Processes are simulated: an exec gets a canned answer at once (git
   status, a diff, a file list), a pty is a terminal that prints only what
   the benchmark feeds it. Nothing is started, saved or sent.

     tbench APP.olapp [PHASES]

   PHASES: comma-separated, default
     startup,idle,switch,typing,burst,diff,files,idle2
   Environment:
     TB_PROJECTS (3), TB_TABS (4 per project): the state's size
     TB_LOG FILE: what a burst prints (CRLF line ends are added); TB_DIFF
       FILE: what `git diff` prints; TB_FILES FILE: what `git ls-files` prints
     TB_SCROLL (2000): lines printed into the typing terminal first
     TB_KEYS (60), TB_SWITCH (24), TB_IDLE (20): events per phase
     TB_CHUNK (16384): bytes per terminal tick in a burst
     TB_FULL=1: full ticks (C.tick) instead of incremental, app and terminals
     TB_STRATA=1: also time the app's strata per phase (an untrusted copy of
       the incremental strata loop on a pstate of its own, as fzprof does;
       slows everything, so not for timing)
     TB_TSTRATA=1: the same for the terminal program
     TB_TRACE=1: a line per app tick (phase, viewer, committed or a page's,
       ms); with TB_STRATA=1 also each stratum over 3 ms and its dirty reads
     TB_DIGEST=FILE: a digest of every tick's next state and outputs, to
       diff two builds over the same events; TB_CHECK=1: every tick also as
       a full tick (C.tick), compared
     TB_GCCONF=1: the server's GC settings (Gcconf) instead of OCaml's defaults
       (the desktop host uses the defaults)
   Prints one line per (phase, metric): count, median, p90, mean, max (ms),
   then GC words and live memory per phase. Unproved bench code. *)

module C = Oc_core

external now : unit -> float = "tbench_now"
external cpu : unit -> float = "tbench_cpu"
external peak_rss : unit -> float = "tbench_peak_rss"
let process_start = now ()
let read_file f = In_channel.with_open_bin f In_channel.input_all
let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let fact n vs : C.fact = (Olart.intern n, vs)
let rows_of out name = List.filter_map (fun ((r, vs) : C.fact) -> if r = name then Some vs else None) out
let env_int k d = match Option.bind (Sys.getenv_opt k) int_of_string_opt with Some n -> n | None -> d
let flag k = Sys.getenv_opt k = Some "1"
let full = flag "TB_FULL"
let trace = flag "TB_TRACE"

(* ---------- what the host sends a page (copied from ol_desktop.ml) ---------- *)

let json_string (s : string) : string =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | '<' -> Buffer.add_string b "\\u003c"
      | c when Char.code c < 0x20 || Char.code c = 0x7f -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let value_json = function
  | C.VInt z -> Z.to_string z
  | C.VStr s -> json_string s
  | C.VBool b -> if b then "true" else "false"
  | _ -> "null"

let page_rels = [ "node"; "text"; "attr" ]

let page_json ?(set_text = []) out =
  let b = Buffer.create 4096 in
  let rel name rows =
    Buffer.add_string b (json_string name);
    Buffer.add_string b ":[";
    List.iteri
      (fun j vs ->
        if j > 0 then Buffer.add_char b ',';
        Buffer.add_char b '[';
        Buffer.add_string b (String.concat "," (List.map value_json vs));
        Buffer.add_char b ']')
      rows
    ;
    Buffer.add_char b ']'
  in
  Buffer.add_string b "olhost._result({\"out\":{";
  List.iter (fun name -> rel name (rows_of out name); Buffer.add_char b ',') page_rels;
  rel "set_text" (List.map (function _ :: r -> r | [] -> []) set_text);
  Buffer.add_string b "}})";
  Buffer.contents b

let term_json out =
  let b = Buffer.create 8192 in
  Buffer.add_char b '{';
  List.iteri
    (fun k name ->
      if k > 0 then Buffer.add_char b ',';
      Buffer.add_string b (json_string name);
      Buffer.add_string b ":[";
      List.iteri
        (fun j vs ->
          if j > 0 then Buffer.add_char b ',';
          Buffer.add_char b '[';
          Buffer.add_string b (String.concat "," (List.map value_json vs));
          Buffer.add_char b ']')
        (rows_of out name);
      Buffer.add_char b ']')
    page_rels;
  Buffer.add_char b '}';
  Buffer.contents b

(* the page's facts, sorted, to count what changed between two pages *)
let page_facts out = List.sort compare (List.filter (fun ((r, _) : C.fact) -> List.mem r page_rels) out)

let rec sym_diff a b n =
  match (a, b) with
  | [], l | l, [] -> n + List.length l
  | x :: a', y :: b' ->
      let c = compare x y in
      if c = 0 then sym_diff a' b' n else if c < 0 then sym_diff a' b (n + 1) else sym_diff a b' (n + 1)

(* ---------- statistics ---------- *)

let samples : (string * string, float list ref) Hashtbl.t = Hashtbl.create 64
let order = ref []
let phase = ref "setup"

let record metric v =
  let k = (!phase, metric) in
  match Hashtbl.find_opt samples k with
  | Some l -> l := v :: !l
  | None ->
      Hashtbl.add samples k (ref [ v ]);
      order := k :: !order

let timed metric f =
  let t0 = now () in
  let r = f () in
  record metric ((now () -. t0) *. 1000.);
  r

let gc_phase : (string, float array) Hashtbl.t = Hashtbl.create 16
let mem_phase : (string, int * int) Hashtbl.t = Hashtbl.create 16

(* ---------- strata profile (an untrusted copy of the incremental strata loop, as fzprof) ---------- *)

type prof = {
  ipl : C.iplan;
  mutable ps : C.pstate;
  times : (string, float array * int array) Hashtbl.t; (* per phase: time, runs per stratum *)
  pfuel : int;
}

let prof_new fuel prog db = { ipl = C.iplan_of prog; ps = C.pst_init db; times = Hashtbl.create 8; pfuel = fuel }

let prof_step pf ~commit inputs =
  let n = List.length pf.ipl.C.ip_strata in
  let tm, runs =
    match Hashtbl.find_opt pf.times !phase with
    | Some x -> x
    | None ->
        let x = (Array.make (n + 1) 0., Array.make (n + 1) 0) in
        Hashtbl.add pf.times !phase x;
        x
  in
  let ps = pf.ps in
  let dirty = Option.map (fun ch -> C.rs_of (C.fact_rels inputs @ ch)) ps.C.ps_dirty in
  let rec go i sps dirty m =
    match sps with
    | [] -> m
    | (sp, prs) :: sps' ->
        if C.dirty_in dirty sp.C.sp_reads then begin
          let ta = now () in
          match C.stratum_mp pf.pfuel sp prs (C.rm_clear sp.C.sp_heads m) with
          | Some m1 ->
              let ch = List.filter (fun r -> not (C.facts_eqb (C.rfacts m r) (C.rfacts m1 r))) (C.uniq sp.C.sp_heads) in
              tm.(i) <- tm.(i) +. (now () -. ta);
              if trace && now () -. ta > 0.003 then
                Printf.printf "  prof stratum #%d [%s] %.1f ms, dirty reads: %s\n" i
                  (String.concat " " (List.sort_uniq compare sp.C.sp_heads)) ((now () -. ta) *. 1000.)
                  (String.concat " " (List.filter (fun r -> C.dirty_in dirty [ r ]) (List.sort_uniq compare sp.C.sp_reads)));
              runs.(i) <- runs.(i) + 1;
              go (i + 1) sps' (Option.map (C.rs_add_all ch) dirty) m1
          | None -> failwith "fuel"
        end
        else go (i + 1) sps' dirty m
  in
  let mf = go 0 (C.plans_of pf.ipl.C.ip_strata) dirty (C.rm_add inputs ps.C.ps_map) in
  let t1 = now () in
  let m1 = C.rm_index pf.ipl.C.ip_nix mf in
  ignore (C.next_step m1 pf.ipl.C.ip_next m1);
  tm.(n) <- tm.(n) +. (now () -. t1);
  runs.(n) <- runs.(n) + 1;
  if commit then
    match C.itick pf.ipl pf.pfuel ps inputs with Some (((ps', _), _), _) -> pf.ps <- ps' | None -> failwith "fuel"

let prof_report name pf =
  let n = List.length pf.ipl.C.ip_strata in
  let strata = Array.of_list pf.ipl.C.ip_strata in
  Hashtbl.iter
    (fun ph (tm, runs) ->
      let total = Array.fold_left ( +. ) 0. tm in
      Printf.printf "strata %s phase %s: %.1f ms in all (%d strata)\n" name ph (total *. 1000.) n;
      let idx = List.filter (fun i -> runs.(i) > 0) (List.init (n + 1) Fun.id) in
      let idx = List.sort (fun a b -> compare tm.(b) tm.(a)) idx in
      List.iteri
        (fun k i ->
          if k < 15 then
            if i = n then Printf.printf "  next-step %8.2f ms %5.1f%% runs %d\n" (tm.(i) *. 1000.) (100. *. tm.(i) /. total) runs.(i)
            else
              let sp = strata.(i) in
              let heads = List.sort_uniq compare sp.C.sp_heads in
              let hs = String.concat " " heads in
              let hs = if String.length hs > 110 then String.sub hs 0 110 ^ "..." else hs in
              Printf.printf "  #%-4d %8.2f ms %5.1f%% runs %4d  heads [%s]\n" i (tm.(i) *. 1000.) (100. *. tm.(i) /. total) runs.(i) hs)
        idx)
    pf.times

(* ---------- the app, as the host runs it ---------- *)

let app_file = Sys.argv.(1)
let () = Desktop_engine.configure app_file
let app = Olart.decode_app (read_file app_file)
let a = app.Olart.client
let declared name = List.mem_assoc name a.Olart.inputs
let fuel = 100_000
let state = ref (C.add_facts a.Olart.init [])
let carried : (Desktop_engine.t * C.db) option ref = ref None
let clock = ref 1_800_000_000_000
let booted = ref false
let pending : (string * C.value list) Queue.t = Queue.create ()
let windows : (int, string ref * C.fact list ref) Hashtbl.t = Hashtbl.create 4 (* sent page, its facts *)
let app_prof = ref None

let ist_now () =
  match !carried with
  | Some (i, db) when db == !state -> i
  | _ ->
      let i = timed "ist_new" (fun () -> Desktop_engine.create fuel a.Olart.prog !state) in
      carried := Some (i, !state);
      i

let next_rid () = incr clock; !clock

(* TB_DIGEST=FILE: one line per tick (the app's, pages', terminals'): the
   digest of its next state and of its outputs, to compare two builds over
   the same events (run the benchmark's phases with each, diff the files).
   TB_CHECK=1: every tick of the app and the terminals also as a full tick
   (C.tick, the reference), and the two compared; prints how many differed. *)
let digest_oc = Option.map open_out_bin (Sys.getenv_opt "TB_DIGEST")
let check = flag "TB_CHECK"
let checked = ref 0
let mismatches = ref 0
let facts_text db = Olart.to_string (Olart.L (List.map Olart.fact_sx db))

let note kind (st : C.db) (out : C.db) =
  match digest_oc with
  | Some oc ->
      Printf.fprintf oc "%s %s %s %s\n" !phase kind (Digest.to_hex (Digest.string (facts_text st)))
        (Digest.to_hex (Digest.string (facts_text out)))
  | None -> ()

let check_against kind prog db inputs (st' : C.db) (out : C.db) =
  if check then begin
    incr checked;
    match C.tick 100_000 prog db inputs with
    | Some (st_ref, out_ref) when st_ref = st' && out_ref = out -> ()
    | _ -> incr mismatches; Printf.printf "check: %s tick in phase %s differs from the full tick\n%!" kind !phase
  end

let compute ~boot ?viewer ~commit given =
  let rid = next_rid () in
  let r = vint rid in
  let inputs =
    (if declared "tick" then [ fact "tick" [ r ] ] else [])
    @ (if declared "now" then [ fact "now" [ r; vint rid ] ] else [])
    @ (if declared "host" then [ fact "host" [ r; vstr "windows"; vstr "C:/Users/bench"; vstr "powershell.exe" ] ] else [])
    @ (if declared "tz" then [ fact "tz" [ r; vint 0 ] ] else [])
    @ (if boot && declared "boot" then [ fact "boot" [ r ] ] else [])
    @ (match viewer with Some w when declared "viewer" -> [ fact "viewer" [ r; vint w ] ] | _ -> [])
    @ List.filter_map (fun (n, vs) -> if declared n then Some (fact n (r :: vs)) else None) given
  in
  (match !app_prof with Some pf -> prof_step pf ~commit inputs | None -> ());
  let t0 = now () in
  let res =
    if full then
      match C.tick fuel a.Olart.prog !state inputs with
      | Some (st', out) -> Some (ist_now (), st', out)
      | None -> None
    else
      match Desktop_engine.tick (ist_now ()) inputs with
      | Some (((i, _), _), out) -> Some (i, i.Desktop_engine.ist_db, out)
      | None -> None
  in
  let dt = now () -. t0 in
  if trace then
    Printf.printf "trace %s viewer=%s commit=%b given=%s %.2f ms%s\n" !phase
      (match viewer with Some w -> string_of_int w | None -> "-") commit
      (String.concat "," (List.map fst given)) (dt *. 1000.)
      (match res with Some (_, st', _) when st' <> !state -> " (state changed)" | _ -> "");
  (match res with
   | Some (_, st', out) ->
       let kind = if commit then "app" else "page" in
       note kind st' out;
       check_against kind a.Olart.prog !state inputs st' out
   | None -> failwith ("app tick failed: " ^ Wasmrt.last_error ()));
  res

(* ---------- terminals ---------- *)

type vterm = { mutable ist : Desktop_engine.t; mutable st : C.db; mutable trid : int; mutable drawn : string; mutable dirty : bool }

let vterms : (int, vterm) Hashtbl.t = Hashtbl.create 8
let term_prof : (vterm * prof) option ref = ref None
let tp = match app.Olart.terminal with Some t -> t | None -> failwith "the app has no terminal program"
let term_declared name = List.mem_assoc name tp.Olart.inputs

let term_tick (t : vterm) given =
  t.trid <- t.trid + 1;
  let r = vint t.trid in
  let facts = List.filter_map (fun (n, vs) -> if term_declared n then Some (fact n (r :: vs)) else None) given in
  (match !term_prof with Some (me, pf) when me == t -> prof_step pf ~commit:true facts | _ -> ());
  if full then (
    match C.tick 100_000 tp.Olart.prog t.st facts with
    | Some (st', out) -> note "term" st' out; if st' <> t.st then t.dirty <- true; t.st <- st'
    | None -> failwith "terminal tick ran out of fuel")
  else
    match Desktop_engine.tick t.ist facts with
    | Some (((i, _), _), out) ->
        note "term" i.Desktop_engine.ist_db out;
        check_against "terminal" tp.Olart.prog t.ist.Desktop_engine.ist_db facts i.Desktop_engine.ist_db out;
        if i.Desktop_engine.ist_db != t.ist.Desktop_engine.ist_db then t.dirty <- true;
        t.ist <- i
    | None -> failwith "terminal tick ran out of fuel"

let term_page (t : vterm) =
  let inputs = if term_declared "draw" then [ fact "draw" [ vint 0 ] ] else [] in
  let out =
    if full then match C.tick 100_000 tp.Olart.prog t.st inputs with Some (_, o) -> o | None -> failwith "terminal draw failed"
    else
      match Desktop_engine.tick t.ist inputs with
      | Some (((i, _), _), o) -> check_against "terminal draw" tp.Olart.prog t.ist.Desktop_engine.ist_db inputs i.Desktop_engine.ist_db o; o
      | None -> failwith "terminal draw failed"
  in
  note "draw" [] out;
  out

let vterm id =
  match Hashtbl.find_opt vterms id with
  | Some t -> t
  | None ->
      let db = C.add_facts tp.Olart.init [] in
      let t = { ist = Desktop_engine.create 100_000 tp.Olart.prog db; st = db; trid = 0; drawn = ""; dirty = true } in
      Hashtbl.replace vterms id t;
      if id = 1001 && flag "TB_TSTRATA" then term_prof := Some (t, prof_new 100_000 tp.Olart.prog db);
      term_tick t [ ("size", [ vint 120; vint 40 ]) ];
      t

(* draw every terminal whose state changed: a draw tick, its JSON, sent if it differs *)
let flush_terms () =
  Hashtbl.iter
    (fun _ (t : vterm) ->
      if t.dirty then begin
        t.dirty <- false;
        let out = timed "term_draw_tick" (fun () -> term_page t) in
        let js = timed "term_draw_json" (fun () -> term_json out) in
        record "term_draw_kB" (float (String.length js) /. 1024.);
        if js <> t.drawn then t.drawn <- js
      end)
    vterms

(* ---------- the host's tick and render ---------- *)

let saved = ref ""

let schema_sx () =
  Olart.L (List.filter_map (fun (d : C.reldecl) -> if d.C.rrole = C.State then Some (Olart.decl_sx d) else None) a.Olart.prog.C.decls)

let save_text db = Olart.to_string (Olart.L [ Olart.A "ol-state-2"; schema_sx (); Olart.L (List.map Olart.fact_sx db) ])

let canned name = match Sys.getenv_opt name with Some f -> read_file f | None -> ""
let diff_text = lazy (canned "TB_DIFF")
let files_text = lazy (canned "TB_FILES")

let status_text =
  "# branch.oid 0123456789abcdef0123456789abcdef01234567\n# branch.head main\n# branch.upstream origin/main\n# branch.ab +1 -0\n1 .M N... 100644 100644 100644 0 0 runtime/a.ml\n1 .M N... 100644 100644 100644 0 0 runtime/b.ml\n"

let answer_exec ?(event="exec_done") id cmd =
  let has s =
    let n = String.length s in
    let rec go i = i + n <= String.length cmd && (String.sub cmd i n = s || go (i + 1)) in
    go 0
  in
  let out =
    if has " diff" then Lazy.force diff_text
    else if has "ls-files" then Lazy.force files_text
    else if has " status" then status_text
    else ""
  in
  Queue.add (event, [ vint id; vint 0; vstr out ]) pending

let render ?(set_text = []) w =
  let sent, facts = Hashtbl.find windows w in
  match timed "render_tick" (fun () -> compute ~boot:false ~viewer:w ~commit:false []) with
  | None -> ()
  | Some (_, _, out) ->
      let js = timed "page_json" (fun () -> page_json ~set_text out) in
      let same = timed "page_compare" (fun () -> js = !sent) in
      let pf = page_facts out in
      record "page_facts" (float (List.length pf));
      if not same || set_text <> [] then begin
        record "page_sent_kB" (float (String.length js) /. 1024.);
        record "page_facts_changed" (float (sym_diff !facts pf 0));
        sent := js
      end;
      facts := pf

let tick ?viewer given =
  let label = match given with (n, _) :: _ -> n | [] -> "clock" in
  let t_all = now () in
  match timed ("app_tick:" ^ label) (fun () -> compute ~boot:(not !booted) ?viewer ~commit:true given) with
  | None -> prerr_endline "tick out of fuel"
  | Some (i, st', out) ->
      booted := true;
      let changed = timed "state_compare" (fun () -> st' <> !state) in
      state := st';
      carried := Some (i, st');
      if changed then saved := timed "save_state_text" (fun () -> save_text st');
      List.iter (function [ C.VInt id; _; _ ] -> ignore (vterm (Z.to_int id)) | _ -> ()) (rows_of out "pty");
      List.iter (function [ _; C.VInt id; C.VStr cmd; _ ] -> answer_exec (Z.to_int id) cmd | _ -> ()) (rows_of out "exec");
      List.iter (function [ _; C.VInt id; C.VStr cmd; _ ] -> answer_exec ~event:"exec_batch_done" (Z.to_int id) cmd | _ -> ()) (rows_of out "exec_batch");
      List.iter (function [ _; C.VInt id; C.VStr cmd; _; _ ] -> answer_exec (Z.to_int id) cmd | _ -> ()) (rows_of out "exec_input");
      List.iter (function [ _; C.VInt id; _; _ ] -> Queue.add ("piped", [ vint (Z.to_int id); vint 0 ]) pending | _ -> ()) (rows_of out "pipe");
      List.iter (function [ _; C.VInt id; _ ] -> Queue.add ("file_read", [ C.VInt id; vint 1; vstr "" ]) pending | _ -> ()) (rows_of out "read_file");
      (* windows: the app's window facts *)
      let want = List.filter_map (function [ C.VInt id; _ ] -> Some (Z.to_int id) | _ -> None) (rows_of out "window") in
      List.iter (fun w -> if not (Hashtbl.mem windows w) then Hashtbl.replace windows w (ref "", ref [])) want;
      if want = [] && Hashtbl.length windows = 0 then Hashtbl.replace windows 0 (ref "", ref []);
      let set_text = rows_of out "set_text" in
      timed "render_all" (fun () -> Hashtbl.iter (fun w _ -> render ~set_text w) windows);
      record ("event_total:" ^ label) ((now () -. t_all) *. 1000.)

let pump () =
  (* The desktop host delivers consecutive batched completions together,
     with at most one completion per command id in a tick. *)
  let rec batch ids events = match Queue.peek_opt pending with
    | Some ("exec_batch_done", C.VInt id :: _) when not (List.exists (Z.equal id) ids) ->
        batch (id :: ids) (Queue.pop pending :: events)
    | _ -> List.rev events in
  while not (Queue.is_empty pending) do
    let ev = Queue.pop pending in
    match ev with
    | "exec_batch_done", C.VInt id :: _ -> tick (batch [id] [ev])
    | _ -> tick [ev]
  done

let advance ms = clock := !clock + ms
let click name key = tick ~viewer:1 [ ("click", [ vstr name; vint key ]) ]; pump ()
let clock_tick () = advance 1000; tick ~viewer:1 []; pump ()

(* ---------- the state: projects, repos, tabs ---------- *)

let nproj = env_int "TB_PROJECTS" 3
let ntabs = env_int "TB_TABS" 4

let seed () =
  let facts = ref [] in
  let add r vs = facts := fact r vs :: !facts in
  for p = 1 to nproj do
    let root = Printf.sprintf "C:/work/project%d" p in
    add "project" [ vint p; vstr (Printf.sprintf "project %d" p); vstr root ];
    add "repo" [ vint (100 + p); vint p; vstr (root ^ "/repo") ];
    for k = 1 to ntabs do
      let id = (p * 1000) + k in
      add "tab" [ vint id; vint p; vint 0; vstr (Printf.sprintf "shell %d" k); vstr ""; vstr root ]
    done;
    add "active" [ vint p; vint ((p * 1000) + 1) ]
  done;
  let screen = match C.cols a.Olart.prog.C.decls "win" with
    | Some [_;C.TSum (C.TUnit,C.TInt)] -> C.VInr (vint 1)
    | _ -> vint 1 in
  add "win" [ vint 1; screen ];
  let keep = List.filter (fun ((r, _) : C.fact) -> not (List.mem r [ "win"; "active"; "project"; "repo"; "tab" ])) a.Olart.init in
  C.add_facts (List.rev !facts @ keep) []

(* what a terminal prints, CRLF line ends *)
let crlf s =
  let b = Buffer.create (String.length s + (String.length s / 20)) in
  String.iteri (fun i c -> if c = '\n' && (i = 0 || s.[i - 1] <> '\r') then Buffer.add_string b "\r\n" else Buffer.add_char b c) s;
  Buffer.contents b

let log_text =
  lazy
    (match Sys.getenv_opt "TB_LOG" with
     | Some f -> crlf (read_file f)
     | None ->
         let b = Buffer.create (1 lsl 20) in
         for i = 1 to 20000 do
           Buffer.add_string b
             (Printf.sprintf "\027[32m[%5d/20000]\027[0m Compiling src/module_%05d.ml (ocamlopt -O3 -I lib -o _build/module_%05d.cmx)\r\n" i i i)
         done;
         Buffer.contents b)

let utf8_cut s =
  (* the longest prefix that ends at a character boundary *)
  let n = String.length s in
  let rec back i = if i > 0 && Char.code s.[i] land 0xC0 = 0x80 then back (i - 1) else i in
  if n = 0 then 0 else
    let i = back (n - 1) in
    let c = Char.code s.[i] in
    let len = if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4 in
    if i + len <= n then n else i

let feed (t : vterm) data chunk =
  let rec go s =
    if s <> "" then begin
      let piece = if String.length s <= chunk then s else String.sub s 0 (utf8_cut (String.sub s 0 chunk)) in
      let piece = if piece = "" then s else piece in
      timed "term_data_tick" (fun () -> term_tick t [ ("data", [ vstr piece ]) ]);
      flush_terms ();
      go (String.sub s (String.length piece) (String.length s - String.length piece))
    end
  in
  go data

let mark_phase name =
  Gc.compact ();
  let st = Gc.stat () in
  Hashtbl.replace mem_phase name (st.Gc.live_words, st.Gc.top_heap_words)

let gc_run name f =
  phase := name;
  let g0 = Gc.quick_stat () in
  let t0 = now () in
  let cpu0 = cpu () in
  f ();
  record "cpu_ms" ((cpu () -. cpu0) *. 1000.);
  record "peak_rss_MB" (peak_rss () /. 1048576.);
  let dt = now () -. t0 in
  let g1 = Gc.quick_stat () in
  Hashtbl.replace gc_phase name
    [| g1.Gc.minor_words -. g0.Gc.minor_words; g1.Gc.promoted_words -. g0.Gc.promoted_words;
       g1.Gc.major_words -. g0.Gc.major_words -. (g1.Gc.promoted_words -. g0.Gc.promoted_words);
       float (g1.Gc.minor_collections - g0.Gc.minor_collections); float (g1.Gc.major_collections - g0.Gc.major_collections);
       dt *. 1000. |];
  mark_phase name

let () =
  if flag "TB_GCCONF" then Gc.set { (Gc.get ()) with Gc.minor_heap_size = 384 * 1024 };
  let phases =
    String.split_on_char ',' (if Array.length Sys.argv > 2 then Sys.argv.(2) else "startup,idle,switch,typing,burst,diff,files,idle2")
  in
  Printf.printf "tbench: %s, %d projects x %d tabs, %s ticks\n%!" app_file nproj ntabs (if full then "full" else "incremental");
  let tab1 = 1001 in
  List.iter
    (fun ph ->
      match ph with
      | "startup" ->
          gc_run "startup" (fun () ->
              let seeded = seed () in
              let text = save_text seeded in
              (match Sys.getenv_opt "TB_DUMP_STATE" with
               | Some f -> Out_channel.with_open_bin f (fun oc -> output_string oc text)
               | None -> ());
              record "saved_state_kB" (float (String.length text) /. 1024.);
              let db =
                timed "load_state" (fun () ->
                    match Olart.of_string text with
                    | Olart.L [ Olart.A "ol-state-2"; _; Olart.L facts ] ->
                        let facts = List.map Olart.sx_fact facts in
                        let db = C.add_facts facts [] in
                        if not (C.db_okb a.Olart.prog.C.decls db) then failwith "saved state not well typed";
                        db
                    | _ -> failwith "bad state")
              in
              state := db;
              (* the host's check of a saved state (state_ok), relation by relation *)
              List.iter (fun (r, ks) -> if not (C.key_check db r ks) then Printf.printf "seeded state breaks key of %s
%!" r) app.Olart.state_keys;
              List.iter (fun ((r, _) as pr) -> if not (C.inv_check [ pr ] [] db) then Printf.printf "seeded state breaks a property of %s
%!" r) app.Olart.state_props;
              if flag "TB_STRATA" then app_prof := Some (prof_new fuel a.Olart.prog db);
              let t0 = now () in
              tick [];
              record "first_tick_and_pages" ((now () -. t0) *. 1000.);
              pump ();
              (* each terminal prints a banner and a prompt *)
              Hashtbl.iter
                (fun _ t -> feed t "Windows PowerShell\r\nCopyright (C) Microsoft Corporation.\r\n\r\nPS C:\\work> " 16384)
                vterms;
              record "until_quiet" ((now () -. t0) *. 1000.))
      | "idle" | "idle2" ->
          gc_run ph (fun () -> for _ = 1 to env_int "TB_IDLE" 20 do clock_tick () done)
      | "switch" ->
          gc_run "switch" (fun () ->
              for k = 1 to env_int "TB_SWITCH" 24 do
                advance 300;
                click "tab" (1000 + 1 + (k mod ntabs))
              done;
              click "tab" tab1)
      | "typing" ->
          gc_run "typing_fill" (fun () ->
              let t = vterm tab1 in
              let lines = env_int "TB_SCROLL" 2000 in
              let b = Buffer.create (lines * 80) in
              for i = 1 to lines do Buffer.add_string b (Printf.sprintf "line %d of earlier output, some words to wrap and fill the row\r\n" i) done;
              Buffer.add_string b "PS C:\\work> ";
              feed t (Buffer.contents b) 16384);
          gc_run "typing" (fun () ->
              let t = vterm tab1 in
              let text = "git log --oneline --graph --decorate --all | head -n 40 " in
              for k = 0 to env_int "TB_KEYS" 60 - 1 do
                let c = String.make 1 text.[k mod String.length text] in
                let t0 = now () in
                timed "term_key_tick" (fun () -> term_tick t [ ("key", [ vstr c; vint 0; vstr c ]) ]);
                flush_terms ();
                (* the shell echoes it *)
                timed "term_data_tick" (fun () -> term_tick t [ ("data", [ vstr c ]) ]);
                flush_terms ();
                record "key_to_frame_data" ((now () -. t0) *. 1000.)
              done)
      | "burst" ->
          gc_run "burst" (fun () ->
              let t = vterm tab1 in
              let data = Lazy.force log_text in
              record "burst_MB" (float (String.length data) /. 1048576.);
              let chunk = env_int "TB_CHUNK" 16384 in
              let t0 = now () in
              let n = ref 0 in
              let rec go s =
                if s <> "" then begin
                  let piece = if String.length s <= chunk then s else String.sub s 0 (utf8_cut (String.sub s 0 chunk)) in
                  let piece = if piece = "" then s else piece in
                  let ta = now () in
                  timed "term_data_tick" (fun () -> term_tick t [ ("data", [ vstr piece ]) ]);
                  flush_terms ();
                  record "chunk_to_frame" ((now () -. ta) *. 1000.);
                  incr n;
                  (* the app hears of output at most once a second: about every 8 chunks *)
                  if !n mod 8 = 0 then (advance 1000; tick [ ("pty_output", [ vint tab1 ]) ]; pump ());
                  go (String.sub s (String.length piece) (String.length s - String.length piece))
                end
              in
              go data;
              let dt = now () -. t0 in
              record "burst_total" (dt *. 1000.);
              record "burst_MB_per_s" (float (String.length data) /. 1048576. /. dt))
      | ph when String.starts_with ~prefix:"rerender" ph ->
          (* is a page tick costly because the tick before it was for no
             window (its page empty)? a render right after a render, and
             after ticks with and without a viewer *)
          gc_run ph (fun () ->
              let w = 1 in
              for _ = 1 to env_int "TB_RERENDER" 10 do
                advance 1000;
                timed "tick_viewer" (fun () -> tick ~viewer:w []);
                pump ();
                timed "render_again" (fun () -> render w);
                timed "render_again2" (fun () -> render w);
                advance 1000;
                timed "tick_noviewer" (fun () -> tick []);
                pump ()
              done)
      | "diff" ->
          gc_run "diff" (fun () ->
              click "gdiff" (-1);
              (* scroll the page: its clock ticks with the diff shown *)
              for _ = 1 to 5 do clock_tick () done)
      | "files" ->
          gc_run "files" (fun () ->
              click "gfiles" (-1);
              for _ = 1 to 5 do clock_tick () done)
      | other -> Printf.printf "unknown phase %s\n" other)
    phases;
  (* report *)
  Printf.printf "%-12s %-28s %6s %9s %9s %9s %9s\n" "phase" "metric" "n" "median" "p90" "mean" "max";
  List.iter
    (fun ((ph, m) as k) ->
      let l = Array.of_list !(Hashtbl.find samples k) in
      Array.sort compare l;
      let n = Array.length l in
      let pct p = l.(min (n - 1) (int_of_float (p *. float n))) in
      let mean = Array.fold_left ( +. ) 0. l /. float n in
      Printf.printf "%-12s %-28s %6d %9.3f %9.3f %9.3f %9.3f\n" ph m n (pct 0.5) (pct 0.9) mean l.(n - 1))
    (List.rev !order);
  Printf.printf "%-12s %12s %12s %12s %6s %6s %9s %10s %10s\n" "gc phase" "minor w" "promoted w" "major dir w" "minGC" "majGC" "wall ms" "live MB" "top MB";
  List.iter
    (fun ph ->
      match (Hashtbl.find_opt gc_phase ph, Hashtbl.find_opt mem_phase ph) with
      | Some g, Some (live, top) ->
          Printf.printf "%-12s %12.0f %12.0f %12.0f %6.0f %6.0f %9.1f %10.1f %10.1f\n" ph g.(0) g.(1) g.(2) g.(3) g.(4) g.(5)
            (float live *. 8. /. 1048576.) (float top *. 8. /. 1048576.)
      | _ -> ())
    [ "startup"; "idle"; "switch"; "rerender"; "rerender_diff"; "typing_fill"; "typing"; "burst"; "diff"; "files"; "idle2" ];
  Printf.printf "state facts %d, terminals %d, terminal state facts (tab %d) %d\n" (List.length !state) (Hashtbl.length vterms) tab1
    (match Hashtbl.find_opt vterms tab1 with Some t -> List.length (if full then t.st else t.ist.Desktop_engine.ist_db) | None -> 0);
  if check then Printf.printf "check: %d ticks compared with full ticks, %d differed\n" !checked !mismatches;
  Option.iter close_out digest_oc;
  Printf.printf "process cpu_ms %.3f peak_rss_MB %.3f wall_ms %.3f\n%!"
    (cpu () *. 1000.) (peak_rss () /. 1048576.) ((now () -. process_start) *. 1000.);
  (match !app_prof with Some pf -> prof_report "app" pf | None -> ());
  (match !term_prof with Some (_, pf) -> prof_report "term" pf | None -> ());
  if !mismatches <> 0 then exit 1
