(* Counterexamples through levels of rules and across ticks. Untrusted, like
   all of Cex: everything here only proposes facts or events; what is shown
   is confirmed by running the extracted core on them (run_strata, tick,
   inputs_of).

   - [support]: input and state facts on which a whole tick makes given
     derived facts (views, outputs). It works back through the rules that
     make each fact, as many levels as needed, solving each rule's body for
     the fact it must make (Cexsolve.model), aggregates included: the list a
     collect must hold is built by finding that many distinct solutions of
     its body.
   - [find_trace]: events, from the program's initial state, after which a
     tick goes wrong. The events to try come from working back from the state
     facts the failing tick needs, through the next rules that make them
     ([regress]); a best-first search over the states they reach then runs
     each tick with the verified core, and the trace found is shrunk. *)

module C = Oc_core
module S = Cexsolve

let debug = S.debug
let fuel = 100_000

(* when the search for an example stops (Cex sets it for each failure) *)
let deadline = ref infinity
let out_of_time () = Unix.gettimeofday () > !deadline

type prog_info = {
  decls : C.reldecl list;
  strata : C.rule list list;
  next_rules : C.rule list;
  keys : (string * int list) list; (* keys a set of facts that can happen keeps *)
}

let cols p rel = match C.cols p.decls rel with Some ts -> ts | None -> []
let role p rel = C.role_of p.decls rel
let is_base p rel = match role p rel with Some (C.Input | C.State) -> true | _ -> false
let is_input p rel = role p rel = Some C.Input
let is_state p rel = role p rel = Some C.State
let defs p = List.concat p.strata

(* a whole tick's facts, from input and state facts *)
let run_tick p (base : C.db) : C.db option = C.run_strata fuel p.strata (C.norm base)

(* ---------- one rule, solved for the fact it must make ---------- *)

type neg = string * C.value option list (* a fact like this must be absent *)

let tbool b = C.TC (C.VBool b)
let tand = function [] -> tbool true | x :: r -> List.fold_left (fun a b -> C.TBin (C.OAnd, a, b)) x r
let teq a b = C.TBin (C.OEq, a, b)

(* Lists an aggregate's fact can hold, with the facts each needs: set by
   the caller ([agg_lists] below), read when a body reads the aggregate. *)
let agg_memo : (C.fact, C.fact list) Hashtbl.t = Hashtbl.create 16

(* The facts [r]'s body reads and the facts it needs absent, for the body to
   hold with the head columns equal to [vals] (an aggregate rule: its group
   columns) and [extra] true. [avoid]: facts chosen already; a fact read here
   of a relation with a key either is one of them or has another key. *)
let rec body_for p ?(avoid = []) ?(extra = []) ?(depth = 2) ?(any_head = false) (r : C.rule) (vals : C.value list) :
    (C.fact list * neg list) option =
  match if out_of_time () then None else C.check_body p.decls [] r.C.body with
  | None -> None
  | Some g -> (
      let tmap x = Some (C.TA (C.AV x)) in
      let tr e = C.tr tmap e in
      let pos = List.filter_map (function C.LPos (rel, ps) -> Some (rel, ps) | _ -> None) r.C.body in
      let ty_of = function
        | C.AV x -> List.assoc_opt x g
        | C.AF (j, i) -> Option.bind (List.nth_opt pos j) (fun (rel, _) -> List.nth_opt (cols p rel) i)
        | _ -> None
      in
      let head =
        if any_head then Some []
        else if List.length vals < List.length r.C.head_args then None
        else
          List.fold_left
            (fun acc (e, v) ->
              match (acc, tr e) with Some l, Some t -> Some (C.LTrue (teq t (C.TC v)) :: l) | _ -> None)
            (Some []) (List.combine r.C.head_args (S.take (List.length r.C.head_args) vals))
      in
      let pats =
        List.concat
          (List.mapi
             (fun j (_, ps) ->
               List.concat
                 (List.mapi
                    (fun i pt ->
                      match pt with
                      | C.PVar x -> [ C.LTrue (teq (C.TA (C.AF (j, i))) (C.TA (C.AV x))) ]
                      | C.PConst c -> [ C.LTrue (teq (C.TA (C.AF (j, i))) (C.TC c)) ]
                      | C.PWild -> [])
                    ps))
             pos)
      in
      let conds =
        List.fold_left
          (fun acc l ->
            match (acc, l) with
            | None, _ -> None
            | Some a, C.LGuard e -> Option.map (fun t -> C.LTrue t :: a) (tr e)
            | Some a, C.LBind (x, e) -> Option.map (fun t -> C.LTrue (teq (C.TA (C.AV x)) t) :: a) (tr e)
            | Some a, _ -> Some a)
          (Some []) r.C.body
      in
      let members =
        List.filter_map (function C.LIn (x, e) -> Option.map (fun t -> (C.AV x, t)) (tr e) | _ -> None) r.C.body
      in
      let n_in = List.length (List.filter (function C.LIn _ -> true | _ -> false) r.C.body) in
      (* a fact read of a keyed relation is one already chosen, or has
         another key *)
      let avoid_lits =
        List.concat
          (List.mapi
             (fun j (rel, _) ->
               match List.assoc_opt rel p.keys with
               | None -> []
               | Some ks ->
                   List.filter_map
                     (fun (rel', vs) ->
                       if rel' <> rel then None
                       else
                         let col i v = teq (C.TA (C.AF (j, i))) (C.TC v) in
                         let same_key = tand (List.filter_map (fun i -> Option.map (col i) (List.nth_opt vs i)) ks) in
                         let same = tand (List.mapi col vs) in
                         Some (C.LTrue (C.TBin (C.OOr, C.TUn (C.ONot, same_key), same))))
                     avoid)
             pos)
      in
      (* the list column of a fact an aggregate makes: lists it can hold *)
      let cands a look =
        match a with
        | C.AF (j, i) -> (
            match List.nth_opt pos j with
            | Some (rel, ps) when i = List.length ps - 1 && depth > 0 -> (
                match List.filter (fun (ru : C.rule) -> ru.C.head = rel && ru.C.ragg <> None) (defs p) with
                | [] -> None
                | ars ->
                    let key = List.init i (fun k -> look (C.AF (j, k))) in
                    if List.exists Option.is_none key then None
                    else
                      let key = List.map Option.get key in
                      Some (List.concat_map (fun ar -> agg_lists p ~depth:(depth - 1) ~avoid ar key) ars))
            | _ -> None)
        | _ -> None
      in
      match (head, conds) with
      | Some head, Some conds when List.length members = n_in -> (
          let lits = head @ pats @ conds @ avoid_lits @ extra in
          let extra_atoms = List.concat (List.mapi (fun j (rel, _) -> List.mapi (fun i _ -> C.AF (j, i)) (cols p rel)) pos) in
          match S.model ~ty_of ~extra:extra_atoms ~members ~cands ~budget:20_000 lits with
          | None -> None
          | Some look ->
              let facts =
                List.mapi
                  (fun j (rel, _) ->
                    (rel, List.mapi (fun i t -> match look (C.AF (j, i)) with Some v -> v | None -> S.default_of t) (cols p rel)))
                  pos
              in
              let negs =
                List.filter_map
                  (function
                    | C.LNeg (rel, ps) ->
                        Some
                          ( rel,
                            List.map
                              (function C.PVar x -> look (C.AV x) | C.PConst c -> Some c | C.PWild -> None)
                              ps )
                    | _ -> None)
                  r.C.body
              in
              Some (facts, negs))
      | _ -> None)

(* Lists of up to four elements an aggregate rule [ar] can collect for group
   [key], each with base facts that make it: found by solving its body again
   and again, each time for an element not yet collected. Remembered in
   [agg_memo] for [support]. *)
and agg_lists p ~depth ~avoid (ar : C.rule) (key : C.value list) : C.value list =
  match ar.C.ragg with
  | None -> []
  | Some e -> (
      match C.tr (fun x -> Some (C.TA (C.AV x))) e with
      | None -> []
      | Some te ->
          let rec grow n (facts : C.fact list) (elems : C.value list) acc =
            if n = 0 then List.rev acc
            else
              let extra = List.map (fun v -> C.LFalse (teq te (C.TC v))) elems in
              match body_for p ~avoid:(avoid @ facts) ~extra ~depth ar key with
              | None -> List.rev acc
              | Some (fs, _) -> (
                  match support p ~depth ~avoid:(avoid @ facts) fs with
                  | None -> List.rev acc
                  | Some base -> (
                      let facts = S.dedup (facts @ base) in
                      match run_tick p facts with
                      | None -> List.rev acc
                      | Some d -> (
                          match
                            List.find_opt
                              (fun (rel, vs) -> rel = ar.C.head && S.take (List.length key) vs = key)
                              d
                          with
                          | Some ((_, vs) as f) ->
                              let l = List.nth vs (List.length key) in
                              let els = C.elems l in
                              if List.length els <= List.length elems then List.rev acc
                              else (
                                Hashtbl.replace agg_memo f facts;
                                grow (n - 1) facts els (l :: acc))
                          | None -> List.rev acc)))
          in
          grow 4 [] [] [])

(* ---------- derived facts, back to input and state facts ---------- *)

(* Input and state facts on which a whole tick makes every fact of [goals]
   (a goal that is an input or state fact is kept as it is). [avoid] as for
   [body_for]. Each goal tries the rules that make it, in order, [depth]
   levels deep, and keeps the first whose facts make it when run. *)
and support p ?(depth = 6) ?(avoid = []) (goals : C.fact list) : C.fact list option =
  List.fold_left
    (fun acc g ->
      match acc with
      | None -> None
      | Some got ->
          if is_base p (fst g) then Some (S.dedup (got @ [ g ]))
          else if depth <= 0 || out_of_time () then None
          else
            let made d = List.mem g d in
            let try_base base =
              let all = S.dedup (got @ base) in
              match run_tick p all with Some d when made d -> Some all | _ -> None
            in
            match Hashtbl.find_opt agg_memo g with
            | Some base when try_base base <> None -> try_base base
            | _ ->
                List.find_map
                  (fun (r : C.rule) ->
                    if r.C.head <> fst g || r.C.rwhen <> C.Now then None
                    else
                      let vals = snd g in
                      match r.C.ragg with
                      | Some _ -> (
                          (* the list: lists of more and more elements, until
                             one is this one *)
                          let key = S.take (List.length r.C.head_args) vals in
                          ignore (agg_lists p ~depth:(depth - 1) ~avoid:(avoid @ got) r key);
                          match Hashtbl.find_opt agg_memo g with Some base -> try_base base | None -> None)
                      | None -> (
                          match body_for p ~avoid:(avoid @ got) ~depth:(depth - 1) r vals with
                          | None -> None
                          | Some (fs, _) -> (
                              match support p ~depth:(depth - 1) ~avoid:(avoid @ got) fs with
                              | Some base -> try_base base
                              | None -> None)))
                  (defs p))
    (Some []) goals

(* ---------- events ---------- *)

type ev =
  | Http of string * string * (string * string) list * (string * string) list
    (* method, path, form fields, headers *)
  | Boot
  | Clock
  | WsOpen of Z.t
  | WsMsg of Z.t * string
  | WsClose of Z.t
  | Facts of (string * C.value list) list (* input facts, without their tick id *)

let pct_ok c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '-' || c = '_' || c = '.' || c = '~'

let pct ?(slash = false) s =
  String.concat ""
    (List.map
       (fun c -> if pct_ok c || (slash && c = '/') then String.make 1 c else Printf.sprintf "%%%02X" (Char.code c))
       (List.of_seq (String.to_seq s)))

let show_ev (rid : Z.t) = function
  | Http (m, path, form, hs) ->
      m ^ " " ^ path
      ^ (if form = [] then "" else ", form " ^ String.concat "&" (List.map (fun (k, v) -> k ^ "=" ^ v) form))
      ^ if hs = [] then "" else ", headers " ^ String.concat ", " (List.map (fun (k, v) -> k ^ ": " ^ v) hs)
  | Boot -> "boot (the program starts)"
  | Clock -> "the clock ticks"
  | WsOpen c -> Printf.sprintf "WebSocket %s opens" (Z.to_string c)
  | WsMsg (c, t) -> Printf.sprintf "WebSocket %s sends %S" (Z.to_string c) t
  | WsClose c -> Printf.sprintf "WebSocket %s closes" (Z.to_string c)
  | Facts [] -> "any event (the tick needs no input)"
  | Facts fs -> String.concat " + " (List.map (fun (r, vs) -> Zint.show_fact (r, C.VInt rid :: vs)) fs)

let rnd = "5eed5eed5eed5eed"

(* the input facts of an event, in the tick with id [rid] at time [tm] *)
let inputs_of p (schema : C.schema) (rid : Z.t) (tm : Z.t) (e : ev) : C.db =
  let ev =
    match e with
    | Http (m, path, form, hs) ->
        let body = String.concat "&" (List.map (fun (k, v) -> pct k ^ "=" ^ pct v) form) in
        let ctype = if form = [] then "" else "application/x-www-form-urlencoded" in
        Some (C.EvHttp (rid, tm, m, pct ~slash:true path, ctype, body, hs, rnd))
    | Boot -> Some (C.EvBoot (rid, tm))
    | Clock -> Some (C.EvClock (rid, tm))
    | WsOpen c -> Some (C.EvWsOpen (rid, tm, c))
    | WsMsg (c, t) -> Some (C.EvWsMsg (rid, tm, c, t))
    | WsClose c -> Some (C.EvWsClose (rid, tm, c))
    | Facts _ -> None
  in
  match (ev, e) with
  | Some ev, _ -> C.norm (C.inputs_of p.decls schema ev)
  | None, Facts fs ->
      C.norm
        (List.filter
           (fun f -> C.input_ok p.decls f && C.contract_ok schema.C.contract f)
           (("tick", [ C.VInt rid ]) :: ("time", [ C.VInt rid; C.VInt tm ])
           :: List.map (fun (r, vs) -> (r, C.VInt rid :: vs)) fs))
  | None, _ -> []

let platform = [ "request"; "segment"; "form"; "header"; "cookie"; "random"; "boot"; "clock"; "ws_open"; "ws_msg"; "ws_arg"; "ws_close" ]

(* Events that give these input facts (one event's worth), if the platform
   can give them: a request rebuilt from its path, segments, form fields
   and headers; a WebSocket event; or, for inputs the platform does not
   make (a host's), the facts themselves. *)
let events_of p (ins : C.fact list) : ev list =
  let ins = List.filter (fun (r, _) -> r <> "tick" && r <> "time") ins in
  let named r = List.filter (fun (x, _) -> x = r) ins in
  let str = function C.VStr s -> Some s | _ -> None in
  let int = function C.VInt n -> Some n | _ -> None in
  let plat, other = List.partition (fun (r, _) -> List.mem r platform) ins in
  let declared r = is_input p r in
  if plat <> [] && other <> [] then []
  else if plat = [] then
    (* a tick that needs no input: an event that gives the least *)
    if other = [] then
      if declared "request" then [ Http ("GET", "/", [], []) ] else if declared "clock" then [ Clock ] else [ Facts [] ]
    else if List.for_all (fun (r, vs) -> is_input p r && match vs with C.VInt _ :: _ -> true | _ -> false) other then
      [ Facts (List.map (fun (r, vs) -> (r, List.tl vs)) other) ]
    else []
  else
    let col i (_, vs) = List.nth_opt vs i in
    match named "request", named "ws_open", named "ws_close", named "ws_msg" @ named "ws_arg", named "boot", named "clock" with
    | reqs, [], [], [], [], [] when reqs <> [] || named "segment" <> [] || named "form" <> [] || named "header" <> [] || named "cookie" <> [] ->
        let meth = match reqs with f :: _ -> Option.value ~default:"GET" (Option.bind (col 1 f) str) | [] -> "GET" in
        let segs =
          List.sort compare
            (List.filter_map
               (fun f -> match (Option.bind (col 1 f) int, Option.bind (col 2 f) str) with Some i, Some s -> Some (Z.to_int i, s) | _ -> None)
               (named "segment"))
        in
        let from_segs =
          if segs = [] then []
          else
            let n = List.fold_left (fun m (i, _) -> max m (i + 1)) 0 segs in
            [ "/" ^ String.concat "/" (List.init n (fun i -> match List.assoc_opt i segs with Some s -> s | None -> "x")) ]
        in
        let paths =
          S.dedup ((match reqs with f :: _ -> Option.to_list (Option.bind (col 2 f) str) | [] -> []) @ from_segs)
        in
        let paths = if paths = [] then [ "/" ] else paths in
        (* a request's path starts with a slash *)
        let paths = S.dedup (List.concat_map (fun x -> if String.starts_with ~prefix:"/" x then [ x ] else [ "/" ^ x; x ]) paths) in
        let form =
          List.filter_map (fun f -> match (Option.bind (col 1 f) str, Option.bind (col 2 f) str) with Some k, Some v -> Some (k, v) | _ -> None) (named "form")
        in
        let cookies =
          List.filter_map (fun f -> match (Option.bind (col 1 f) str, Option.bind (col 2 f) str) with Some k, Some v -> Some (k ^ "=" ^ v) | _ -> None) (named "cookie")
        in
        let hs =
          List.filter_map (fun f -> match (Option.bind (col 1 f) str, Option.bind (col 2 f) str) with Some k, Some v -> Some (k, v) | _ -> None) (named "header")
          @ if cookies = [] then [] else [ ("cookie", String.concat "; " cookies) ]
        in
        List.map (fun path -> Http (meth, path, form, hs)) paths
    | [], [ f ], [], [], [], [] -> ( match Option.bind (col 1 f) int with Some c -> [ WsOpen c ] | None -> [])
    | [], [], [ f ], [], [], [] -> ( match Option.bind (col 1 f) int with Some c -> [ WsClose c ] | None -> [])
    | [], [], [], (_ :: _ as ws), [], [] -> (
        let msg = named "ws_msg" in
        let conn = match msg with f :: _ -> Option.bind (col 1 f) int | [] -> Some Z.one in
        let text =
          match msg with
          | f :: _ -> Option.bind (col 2 f) str
          | [] ->
              let args =
                List.sort compare
                  (List.filter_map
                     (fun f -> match (Option.bind (col 1 f) int, Option.bind (col 2 f) str) with Some i, Some s -> Some (Z.to_int i, s) | _ -> None)
                     (named "ws_arg"))
              in
              Some (String.concat " " (List.map snd args))
        in
        ignore ws;
        match (conn, text) with Some c, Some t -> [ WsMsg (c, t) ] | _ -> [])
    | [], [], [], [], [ _ ], [] -> [ Boot ]
    | [], [], [], [], [], [ _ ] -> [ Clock ]
    | _ -> []

(* ---------- working back across ticks ---------- *)

(* An event the search can use, and the tick id its facts had when they
   were worked out ([hint]): in a run its tick has another id, and later
   events that name the entity it made name it by its real id (see
   [rename]). *)
type aev = { ev : ev; hint : Z.t option }

(* the tick id facts of one event share: their first column *)
let hint_of (ins : C.fact list) : Z.t option =
  let rid (_, vs) = match vs with C.VInt n :: _ -> Some n | _ -> None in
  match List.find_opt (fun (r, _) -> r = "request") ins with
  | Some f -> rid f
  | None -> ( match ins with f :: _ -> rid f | [] -> None)

let aevs_of p (ins : C.fact list) : aev list = List.map (fun ev -> { ev; hint = hint_of ins }) (events_of p ins)

(* Events that make the state facts [goals] (and, through them, the state
   facts those need), working back through the next rules that make each:
   the events the search below tries. *)
let regress p ?(depth = 4) ?(limit = 24) (goals : C.fact list) : aev list =
  let seen = Hashtbl.create 16 in
  let evs = ref [] in
  let rec go depth goals =
    List.iter
      (fun g ->
        if depth > 0 && Hashtbl.length seen < limit && not (Hashtbl.mem seen g) then begin
          Hashtbl.add seen g ();
          List.iter
            (fun (r : C.rule) ->
              if r.C.head = fst g && r.C.ragg = None then
                match body_for p ~depth:2 r (snd g) with
                | None -> ()
                | Some (fs, _) -> (
                    match support p ~depth:4 fs with
                    | None -> ()
                    | Some base ->
                        (* a rule that keeps [g] as it is makes nothing new *)
                        if not (List.mem g base) then begin
                          let ins, st = List.partition (fun (rel, _) -> is_input p rel) base in
                          if ins <> [] then evs := !evs @ aevs_of p ins;
                          go (depth - 1) (List.filter (fun (rel, _) -> is_state p rel) st)
                        end))
            p.next_rules
        end)
      goals
  in
  go depth goals;
  S.dedup !evs

(* ---------- searching for a trace ---------- *)

type world = {
  info : prog_info;
  schema : C.schema;
  init : C.db;
  boots : bool; (* the program declares boot: its first tick is one *)
  host : bool; (* inputs come from a host, not only from the platform's events *)
  mutable fire : aev list option; (* [firing_events], once worked out *)
}

(* Events that make each rule that reads inputs fire (in some state): the
   events the program reacts to, for a trace to reach states the case's own
   facts do not lead to. Worked out once per program. *)
let firing_events w =
  match w.fire with
  | Some l -> l
  | None ->
      let p = w.info in
      let reads_input (r : C.rule) =
        r.C.ragg = None && List.exists (function C.LPos (rel, _) -> is_input p rel | _ -> false) r.C.body
      in
      let rules = S.take 60 (List.filter reads_input (p.next_rules @ defs p)) in
      let evs =
        List.concat_map
          (fun (r : C.rule) ->
            match body_for p ~any_head:true ~depth:1 r [] with
            | None -> []
            | Some (fs, _) ->
                let base = match support p ~depth:3 fs with Some b -> b | None -> fs in
                aevs_of p (List.filter (fun (rel, _) -> is_input p rel) base))
          rules
      in
      let l = S.take 40 (S.dedup evs) in
      w.fire <- Some l;
      l

(* Tick ids start above every number of the initial facts, as the runtime's
   do (Server.first_rid): they never meet the ids init facts give their own
   entities. *)
let rid0 init =
  let rec big v =
    match v with
    | C.VInt n -> Z.to_int (Z.min (Z.abs n) (Z.of_int 1_000_000_000))
    | C.VPair (a, b) | C.VCons (a, b) -> max (big a) (big b)
    | C.VInl a | C.VInr a -> big a
    | _ -> 0
  in
  let m = List.fold_left (fun m (_, vs) -> List.fold_left (fun m v -> max m (big v)) m vs) 0 init in
  let rec up b = if b > m then b else up (b * 10) in
  up 1000

(* [sg]: ids facts were worked out with, and the ids of the ticks that ran
   them. An event's numbers (and numbers in its strings: a path's segments,
   a form's values, a message's words) that are such an id are renamed. *)
let rename (sg : (Z.t * Z.t) list) (e : ev) : ev =
  let s_str s = match List.find_opt (fun (x, _) -> Z.to_string x = s) sg with Some (_, r) -> Z.to_string r | None -> s in
  let split c f s = String.concat (String.make 1 c) (List.map f (String.split_on_char c s)) in
  let rec v_val v =
    match v with
    | C.VInt n -> ( match List.assoc_opt n sg with Some r -> C.VInt r | None -> v)
    | C.VStr s -> C.VStr (s_str s)
    | C.VPair (a, b) -> C.VPair (v_val a, v_val b)
    | C.VCons (a, b) -> C.VCons (v_val a, v_val b)
    | C.VInl a -> C.VInl (v_val a)
    | C.VInr a -> C.VInr (v_val a)
    | _ -> v
  in
  match e with
  | Http (m, path, form, hs) ->
      Http (m, split '/' s_str path, List.map (fun (k, v) -> (k, s_str v)) form, List.map (fun (k, v) -> (k, s_str v)) hs)
  | WsMsg (c, t) -> WsMsg (c, split ' ' s_str t)
  | Facts fs -> Facts (List.map (fun (r, vs) -> (r, List.map v_val vs)) fs)
  | e -> e

(* one step of a trace: the event, and whether its ids are renamed *)
type step = aev * bool

let prog_of w = { C.decls = w.info.decls; strata = w.info.strata; next_rules = w.info.next_rules }

(* A step run as tick [k] (id rid0 + k) in state [st]: its input facts, the
   next state, the event as run, and the renaming after it. *)
let run_step w st k sg ((a, ren) : step) =
  let rid = Z.of_int (rid0 w.init + k) in
  let e = if ren then rename sg a.ev else a.ev in
  let ins = inputs_of w.info w.schema rid (Z.of_int (1000 * k)) e in
  let sg' = match a.hint with Some x when not (List.mem_assoc x sg) -> (x, rid) :: sg | _ -> sg in
  match C.tick fuel (prog_of w) st ins with Some (st', _) -> Some (ins, st', e, sg') | None -> None

(* Runs [steps] from the initial state; [bad] is asked about the last tick
   (its facts, and the next state). The events as run, and its message. *)
let replay w ~(bad : C.db -> C.db -> string option) (steps : step list) : (ev list * string) option =
  let rec go st k sg acc = function
    | [] -> None
    | s :: rest -> (
        match run_step w st k sg s with
        | None -> None
        | Some (ins, st', e, sg') ->
            if rest = [] then
              match run_tick w.info (ins @ st) with
              | Some d -> Option.map (fun m -> (List.rev (e :: acc), m)) (bad d st')
              | None -> None
            else go st' (k + 1) sg' (e :: acc) rest)
  in
  go (C.norm w.init) 1 [] [] steps

(* Events after which the last one's tick is bad, best first by how many of
   [goal] (state facts the failing tick needs) the state has; each tick run
   by the verified core. [finals]: events the last tick can be (the failing
   tick's own); [alphabet]: events to reach its state with. Each is tried as
   it is and with the ids of earlier ticks renamed. The trace found is
   shrunk: an event the failure does not need is dropped. *)
let find_trace w ?(secs = 1.0) ?(max_depth = 12) ~(goal : C.fact list) ~(finals : aev list) ~(alphabet : aev list)
    ~(bad : C.db -> C.db -> string option) () : (ev list * string) option =
  let deadline = min !deadline (Unix.gettimeofday () +. secs) in
  let start = if w.boots then [ ({ ev = Boot; hint = None }, false) ] else [] in
  let variants sg (a : aev) = if sg <> [] && rename sg a.ev <> a.ev then [ (a, true); (a, false) ] else [ (a, false) ] in
  let score st sg =
    let goal =
      C.norm (List.map (fun (r, vs) -> match rename sg (Facts [ (r, vs) ]) with Facts [ f ] -> f | _ -> (r, vs)) goal)
    in
    List.length (List.filter (fun g -> List.mem g st) goal)
  in
  let s0 =
    match start with
    | [ b ] -> ( match run_step w (C.norm w.init) 1 [] b with Some (_, st, _, _) -> Some st | None -> None)
    | _ -> Some (C.norm w.init)
  in
  match s0 with
  | None -> None
  | Some s0 ->
      let alphabet = S.dedup (alphabet @ finals) in
      let visited = Hashtbl.create 64 in
      Hashtbl.replace visited (s0, []) ();
      (* frontier: (state, steps in reverse, next tick number, renaming) *)
      let frontier = ref [ (s0, List.rev start, List.length start + 1, []) ] in
      let found = ref None in
      let expanded = ref 0 in
      let pick () =
        match !frontier with
        | [] -> None
        | x :: r ->
            let rank (st, steps, _, sg) = (-score st sg, List.length steps) in
            let best = List.fold_left (fun b y -> if compare (rank y) (rank b) < 0 then y else b) x r in
            frontier := List.filter (fun y -> y != best) !frontier;
            Some best
      in
      let rec loop () =
        if !found <> None || Unix.gettimeofday () > deadline then ()
        else
          match pick () with
          | None -> ()
          | Some (st, steps, k, sg) ->
              incr expanded;
              (* does a final event go wrong here? *)
              List.iter
                (fun fe ->
                  List.iter
                    (fun s ->
                      if !found = None then
                        match run_step w st k sg s with
                        | Some (ins, st', _, _) -> (
                            match run_tick w.info (ins @ st) with
                            | Some d -> ( match bad d st' with Some _ -> found := Some (List.rev (s :: steps)) | None -> ())
                            | None -> ())
                        | None -> ())
                    (variants sg fe))
                finals;
              if !found = None && List.length steps < max_depth then
                List.iter
                  (fun a ->
                    List.iter
                      (fun s ->
                        match run_step w st k sg s with
                        | Some (_, st', _, sg') when not (Hashtbl.mem visited (st', sg')) ->
                            Hashtbl.replace visited (st', sg') ();
                            frontier := (st', s :: steps, k + 1, sg') :: !frontier
                        | _ -> ())
                      (variants sg a))
                  alphabet;
              loop ()
      in
      loop ();
      debug
        (Printf.sprintf "trace search: %d states expanded, %d events to try, found %b" !expanded (List.length alphabet)
           (!found <> None));
      match !found with
      | None -> None
      | Some steps ->
          (* shrink: drop each step the failure does not need *)
          let rec shrink i steps =
            if i >= List.length steps - 1 then steps
            else
              let without = List.filteri (fun j _ -> j <> i) steps in
              if replay w ~bad without <> None then shrink i without else shrink (i + 1) steps
          in
          replay w ~bad (shrink (List.length start) steps)
