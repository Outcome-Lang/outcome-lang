(* The web platform.

   Each HTTP request, and each WebSocket event, becomes one tick of the
   verified core: the platform turns it into input facts, calls the extracted
   [tick], and turns the output facts back into a response or messages.
   Declared outcomes ([key], [answers]) are checked on every tick with the
   extracted, verified checkers; if one fails, the tick is rolled back (an
   HTTP client gets a 500 that says which outcome broke). *)

open Oc_core

let platform_rels =
  let open Ast in
  [
    ("request", (RInput, [ TyInt; TyStr; TyStr ]), "request(rid: int, method: str, path: str)");
    ("segment", (RInput, [ TyInt; TyInt; TyStr ]), "segment(rid: int, pos: int, seg: str)");
    ("form", (RInput, [ TyInt; TyStr; TyStr ]), "form(rid: int, key: str, value: str)");
    ( "response",
      (ROutput, [ TyInt; TyInt; TyStr; TyStr ]),
      "response(rid: int, status: int, ctype: str, body: str)" );
    ("redirect", (ROutput, [ TyInt; TyStr ]), "redirect(rid: int, location: str)");
    ("tick", (RInput, [ TyInt ]), "tick(rid: int)");
    ("boot", (RInput, [ TyInt ]), "boot(rid: int)");
    ("clock", (RInput, [ TyInt ]), "clock(rid: int)");
    ("ws_open", (RInput, [ TyInt; TyInt ]), "ws_open(rid: int, conn: int)");
    ("ws_msg", (RInput, [ TyInt; TyInt; TyStr ]), "ws_msg(rid: int, conn: int, text: str)");
    ("ws_arg", (RInput, [ TyInt; TyInt; TyStr ]), "ws_arg(rid: int, pos: int, arg: str)");
    ("ws_close", (RInput, [ TyInt; TyInt ]), "ws_close(rid: int, conn: int)");
    ("ws_send", (ROutput, [ TyInt; TyInt; TyStr ]), "ws_send(rid: int, conn: int, text: str)");
  ]

(* The platform only understands these shapes; a program that declares one of
   these names must use exactly this schema. *)
let check_platform (p : Elab.program) =
  List.iter
    (fun (name, (role, tys), sig_) ->
      match List.assoc_opt name p.Elab.rels with
      | Some ri ->
          if ri.Elab.role <> role || List.map snd ri.Elab.cols <> tys then
            Ast.error ri.Elab.rpos "the web platform defines %s %s"
              (match role with Ast.RInput -> "input" | Ast.ROutput -> "output" | _ -> "")
              sig_
      | None -> ())
    platform_rels;
  List.iter
    (fun (name, _) ->
      if List.mem name Oc_core.platform_names then
        Ast.error { Ast.line = 1; col = 1 } "%s is a relation of the web platform; a message needs another name" name)
    (p.Elab.msgs_in @ p.Elab.msgs_out);
  if not (List.mem_assoc "request" p.Elab.rels) then
    Ast.error { Ast.line = 1; col = 1 } "a web program must declare input request(rid: int, method: str, path: str)"

(* ---------- HTTP ---------- *)

type request = { meth : string; target : string; headers : (string * string) list; body : string }

let find_sub s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = if i + m > n then None else if String.sub s i m = sub then Some i else go (i + 1) in
  go 0

let read_request fd : request option =
  let buf = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let rec read_head () =
    match find_sub (Buffer.contents buf) "\r\n\r\n" with
    | Some i -> Some i
    | None ->
        if Buffer.length buf > 65536 then None
        else
          let k = Unix.read fd chunk 0 4096 in
          if k = 0 then None else (Buffer.add_subbytes buf chunk 0 k; read_head ())
  in
  match read_head () with
  | None -> None
  | Some i -> (
      let all = Buffer.contents buf in
      let head = String.sub all 0 i in
      match String.split_on_char '\n' head with
      | [] -> None
      | first :: rest -> (
          let first = String.trim first in
          match String.split_on_char ' ' first with
          | meth :: target :: _ ->
              let headers =
                List.filter_map
                  (fun l ->
                    match String.index_opt l ':' with
                    | Some j ->
                        Some
                          ( String.lowercase_ascii (String.trim (String.sub l 0 j)),
                            String.trim (String.sub l (j + 1) (String.length l - j - 1)) )
                    | None -> None)
                  rest
              in
              let len =
                match List.assoc_opt "content-length" headers with
                | Some v -> ( try int_of_string v with _ -> 0)
                | None -> 0
              in
              let body = Buffer.create len in
              Buffer.add_string body (String.sub all (i + 4) (String.length all - i - 4));
              while Buffer.length body < len do
                let k = Unix.read fd chunk 0 4096 in
                if k = 0 then raise Exit;
                Buffer.add_subbytes body chunk 0 k
              done;
              Some { meth; target; headers; body = Buffer.sub body 0 (min len (Buffer.length body)) }
          | _ -> None))

let reason = function
  | 200 -> "OK" | 201 -> "Created" | 204 -> "No Content" | 303 -> "See Other" | 304 -> "Not Modified"
  | 400 -> "Bad Request" | 403 -> "Forbidden" | 404 -> "Not Found" | 405 -> "Method Not Allowed"
  | 500 -> "Internal Server Error" | _ -> "Status"

let write_all fd s =
  let b = Bytes.of_string s in
  let rec go off = if off < Bytes.length b then go (off + Unix.write fd b off (Bytes.length b - off)) in
  go 0

(* In a sandbox (ol run --sandbox) the program may be untrusted: its pages
   may only load from, connect to and submit to this server (the browser
   enforces it), so the network sees only the program's [to net] requests.
   The only scripts are the platform's (ol.js, ol-dom.js): a program serves
   none ([script_type]), inline ones do not run, and nosniff keeps a script
   tag from running anything else. The sandbox directive stops automatic
   navigation (meta refresh) and popups. *)
let sandbox_csp =
  "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; \
   font-src 'self' data:; media-src 'self' blob:; connect-src 'self'; worker-src 'self'; form-action 'self'; \
   base-uri 'none'; object-src 'none'; frame-src 'none'; frame-ancestors 'self'; \
   sandbox allow-scripts allow-forms allow-same-origin allow-modals allow-downloads"

(* a content type a browser would run as a script *)
let script_type ctype =
  let essence = String.lowercase_ascii (String.trim (List.hd (String.split_on_char ';' ctype))) in
  let n = String.length essence in
  let rec has i = i + 6 <= n && (String.sub essence i 6 = "script" || has (i + 1)) in
  has 0

(* A URL that leads back to this server: a path, with no scheme and no other
   host. Browsers drop tabs, newlines and leading spaces from URLs and read a
   backslash as a slash, so this does too. *)
let local_url u =
  let u = String.concat "" (List.map (String.make 1) (List.filter (fun c -> c > ' ') (List.of_seq (String.to_seq u)))) in
  let n = String.length u in
  let scheme =
    match String.index_opt u ':' with
    | Some i when i > 0 ->
        let c0 = Char.lowercase_ascii u.[0] in
        c0 >= 'a' && c0 <= 'z'
        && String.for_all
             (fun c ->
               let c = Char.lowercase_ascii c in
               (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '+' || c = '-' || c = '.')
             (String.sub u 0 i)
    | _ -> false
  in
  let slash c = c = '/' || c = '\\' in
  not (scheme || (n >= 2 && slash u.[0] && slash u.[1]))

(* A header value a program supplies (a content type, a redirect's location)
   must be one line: a CR or LF in it would start headers of its own. *)
let header_safe v = not (String.exists (fun c -> Char.code c < 32 || Char.code c = 127) v)

let send fd status headers body =
  (* the platform's own headers first, and no value that could start another *)
  let headers = List.filter (fun (_, v) -> header_safe v) headers in
  let headers =
    if !Elab.sandbox then
      [ ("Content-Security-Policy", sandbox_csp); ("X-Content-Type-Options", "nosniff"); ("Referrer-Policy", "no-referrer");
        ("X-DNS-Prefetch-Control", "off") ]
      @ headers
    else headers
  in
  let hs =
    (("Content-Length", string_of_int (String.length body)) :: ("Connection", "close") :: headers)
    |> List.map (fun (k, v) -> k ^ ": " ^ v ^ "\r\n")
    |> String.concat ""
  in
  write_all fd (Printf.sprintf "HTTP/1.1 %d %s\r\n%s\r\n%s" status (reason status) hs body)

(* ---------- ticks ---------- *)

(* The current state, with what the server carries from one tick to the
   next: a [Carried.cst] (what incremental ticks carry, and each viewer
   relation's facts both ways), abstract outside this module, so that it is
   only ever built by the three functions [Carried.cst_built] covers; and
   each committed change as a [Carried.cstep], built only by [cst_tick] and
   [cst_set], so always right ([Carried.step_built_ok]: its facts added and
   removed are the difference of its two states). *)
module Cur : sig
  type t
  type step
  val make : int -> prog -> rel list -> (rel * int list) list -> db -> t (* [cst_new], with the viewer relations and keys *)
  val set : t -> db -> step (* [cst_set]: any new state *)
  val tick : t -> db -> (step * db) option (* [cst_tick]: the step, and the outputs *)
  val prev : step -> t (* the step's state before ([sp_old]) *)
  val next : step -> t (* and after ([sp_new]) *)
  val adds : step -> db (* the facts it gained *)
  val dels : step -> db (* and lost *)
  (* [Carried.share_step]: the open relations' messages, and further
     messages per connection *)
  val share : rel list -> ((rel * rel) * int) list -> int list -> step -> string list * (int * string list) list
  val snap : t -> rel -> (rel * int) option -> int -> string list (* [Carried.snap_step] *)
  val rows : t -> rel -> db (* [Carried.cst_rows]: one relation's facts *)
  val key_ok : step -> rel -> int list -> bool (* [Carried.key_step]: a key on the step's new state *)
  val answers : step -> db -> rel -> int list -> rel -> int list -> bool (* [Carried.answers_rows] on the new state *)
  val db : t -> db
  val prog : t -> prog
  val fuel : t -> int
  val carried : t -> bool (* holds a [pstate] *)
  val same : t -> t -> bool
end = struct
  type t = cst
  type step = cstep
  let make = cst_new
  let set = cst_set
  let tick = cst_tick
  let prev s = s.sp_old
  let next s = s.sp_new
  let adds s = s.sp_adds
  let dels s = s.sp_dels
  let share opens scs cs s =
    let texts, per = share_step opens scs (List.map Zint.z_of_int cs) s in
    (texts, List.map (fun (c, ts) -> (Zint.int_of_z c, ts)) per)
  let snap t r sc conn = snap_step t r sc (Zint.z_of_int conn)
  let rows = cst_rows
  let key_ok = key_step
  let answers s = answers_rows s.sp_new
  let db = cst_db
  let prog = cst_prog
  let fuel = cst_fuel
  let carried = cst_carried
  let same a b = a == b
end

type state = {
  mutable program : Elab.program; (* changes only in dev mode, when the source does *)
  mutable cur : Cur.t;
  mutable last_rid : int;
  mutable ticks : int;
  mutable written : int * int; (* facts deleted / inserted by the last tick *)
  mutable store : Storage.t option;
  mutable nfacts : int; (* how many facts the state has (for the log) *)
}

(* the current state *)
let db_of st = Cur.db st.cur

(* the viewer relations of the program's scoped shares *)
let viewers (p : Elab.program) = List.map Lexer.intern (List.sort_uniq compare (List.map (fun (_, (v, _)) -> v) p.Elab.scopes))

let is_state (p : Elab.program) r =
  match List.assoc_opt r p.Elab.rels with Some { Elab.role = Ast.RState; _ } -> true | _ -> false

(* the keys checked at run time on state relations: [Carried] keeps which
   hold, and checks them from each tick's delta *)
let state_keys (p : Elab.program) = List.filter_map (fun (r, ks) -> if is_state p r then Some (Lexer.intern r, ks) else None) p.Elab.keys

(* a carried state for [db] *)
let new_cur f (p : Elab.program) db = Cur.make f p.Elab.prog (viewers p) (state_keys p) db

(* makes [s] the current state (with nothing carried for incremental ticks) *)
let set_db st s =
  st.cur <- Cur.next (Cur.set st.cur s);
  st.nfacts <- List.length s

(* `ol run --dev`: the program runs before it is proved, so its properties
   are checked on every tick too (the ones about a fact's own columns). *)
let dev_mode = ref false

(* Writes a step's state change (its delta, [Carried.step_ok]: exactly the
   difference of its two states); the response is only sent after this. *)
let persist st (sp : Cur.step) =
  match st.store with
  | Some s -> st.written <- Storage.write_delta s ~dels:(Cur.dels sp) ~adds:(Cur.adds sp) ~last_rid:st.last_rid
  | None -> st.written <- (0, 0)

(* Request ids must be unique forever (programs name new entities by them),
   so they come from the clock and only ever increase. *)
let next_rid st =
  let now = int_of_float (Unix.gettimeofday () *. 1000.) in
  let rid = max now (st.last_rid + 1) in
  st.last_rid <- rid;
  rid

(* Rounds a stratum may take before the tick fails. Every tick of a checked
   program finishes (Termination.tick_terminates); in a sandbox a tick must
   never fail for want of fuel, since whether it fails could depend on what the
   program may not reveal, so it gets as much as it needs. *)
let fuel () = if !Elab.sandbox then max_int else 100_000

(* A sandboxed server limits each tick's inputs and its state
   ([TickLimit.within]: number of facts, width, largest value, longest
   relation name). When it starts, it computes what a tick can cost with
   those limits ([TickLimit.tick_costN], the bound [CostTick.tick_b_le]
   proves) and refuses to run if that is more than [tick_limit]. Ticks then
   run on the ordinary evaluator: per tick, only the inputs are checked, and
   the state's growth from the facts it gained ([TickLimit.within_next],
   with the count kept by [TickLimit.step_length]). The limits are set by
   [ol run --sandbox] ([sandbox_limits]). *)
type limits = { in_facts : int; st_facts : int; width : int; vsize : int; name : int }

let limits : limits option ref = ref None

(* what [ol run --sandbox] asks for; the width and name come from the
   program's declarations *)
let sandbox_limits : limits option ref = ref (Some { in_facts = 256; st_facts = 10_000; width = 0; vsize = 65_536; name = 0 })

(* [--tick-limit]: the largest tick bound a sandbox accepts *)
let tick_limit = ref 1_000_000_000_000

let vint n = VInt (Zint.z_of_int n)

let declared st name = List.mem_assoc name st.program.Elab.rels

(* [key name ks] and [answered f src k t kt] check a key and an answer on
   the next state for state relations; [state']: the next state, as a list
   only if some check reads it (dev mode's properties) *)
let violations_gen (p : Elab.program) (inputs : db) ~key ~answered (state' : db Lazy.t) (out : db) : string list =
  let state_rel name = is_state p name in
  let state' = if !dev_mode then Lazy.force state' else [] in
  let key_errs =
    List.filter_map
      (fun (name, ks) ->
        if (if state_rel name then key name ks else key_check out name ks) then None
        else
          let cols = match List.assoc_opt name p.Elab.rels with Some ri -> ri.Elab.cols | None -> [] in
          let col k = match List.nth_opt cols k with Some (c, _) -> c | None -> string_of_int k in
          Some (Printf.sprintf "key %s(%s) does not hold: two facts share a key" name
                  (String.concat ", " (List.map col ks))))
      p.Elab.keys
  in
  let answer_errs =
    List.concat_map
      (fun (src, k, targets) ->
        List.filter_map
          (fun ((r, _) as f) ->
            if r <> src then None
            else if List.exists (fun (t, kt) -> if state_rel t then answered f src k t kt else answers_check [ f ] out src [ k ] t [ kt ]) targets
            then None
            else Some (Printf.sprintf "%s is not answered" (Zint.show_fact f)))
          inputs)
      p.Elab.answers
  in
  let prop_errs =
    if not !dev_mode then []
    else
      let pure = List.filter (fun (_, (pr : prop)) -> pf_pure pr.pbody) p.Elab.props in
      List.filter_map
        (fun f -> if inv_check pure [] [ f ] then None else Some (Printf.sprintf "%s breaks a property" (Zint.show_fact f)))
        (state' @ out)
  in
  key_errs @ answer_errs @ prop_errs

(* on the next state as a list *)
let violations p inputs (state' : db) out =
  violations_gen p inputs
    ~key:(fun name ks -> key_check state' name ks)
    ~answered:(fun f src k t kt -> answers_check [ f ] state' src [ k ] t [ kt ])
    (Lazy.from_val state') out

(* on a step's new state, from its delta: [Carried.key_step_correct] (the
   same as [key_check] on the new state) and [Carried.answers_rows_correct]
   (the same as [answers_check] on it) *)
let violations_step p inputs (sp : Cur.step) out =
  violations_gen p inputs
    ~key:(fun name ks -> Cur.key_ok sp name ks)
    ~answered:(fun f src k t kt -> Cur.answers sp [ f ] src [ k ] t [ kt ])
    (lazy (Cur.db (Cur.next sp))) out

type outcome = Committed of db | Failed of string

(* What the platform knows of the program (Platform.schema): its clients'
   messages, its ports' messages, and their contracts. *)
let schema (p : Elab.program) = { msgs = p.Elab.msgs_in; exts = p.Elab.exts; contract = p.Elab.contracts }

(* The input facts of one event, as the verified core defines them
   ([Platform.inputs_of]); names are interned so that the evaluator's name
   comparisons hit the physical-equality fast path. *)
let event_inputs st ev =
  Devtools.record_event (Zint.int_of_z (ev_rid ev)) ev;
  List.map (fun (r, vs) -> (Lexer.intern r, vs)) (inputs_of st.program.Elab.prog.decls (schema st.program) ev)

(* One tick of the verified core: check the declared outcomes, store the state
   change, and only then make it current. *)
(* Called after every committed step: sends the changes to shared state to
   the connected clients (below). *)
let after_commit : (Cur.step -> unit) ref = ref (fun _ -> ())

(* Called with the output facts of every committed tick: sends a port's
   facts to its handler (below). *)
let to_ports : (db -> unit) ref = ref (fun _ -> ())

(* Makes a step current: stores its state change, then hands the outputs
   on. The step must start from the current state (it is the next state
   with what it carries, and the delta from the current one). *)
let commit_step st (sp : Cur.step) out : outcome =
  if not (Cur.same (Cur.prev sp) st.cur) then invalid_arg "Server.commit_step: a step from another state";
  match persist st sp with
  | exception e when !Elab.sandbox ->
      (* a sandboxed server never drops a tick quietly: whether it did could
         depend on what the program may not reveal *)
      Printf.printf "  storing the tick failed: %s; a sandboxed server stops rather than drop it
%!"
        (Printexc.to_string e);
      exit 1
  | exception Storage.Error e ->
      Printf.printf "  storage failed: %s (tick rolled back)\n" e;
      Failed "storage failed, so this tick was rolled back\n"
  | () ->
      st.cur <- Cur.next sp;
      st.nfacts <- st.nfacts + List.length (Cur.adds sp) - List.length (Cur.dels sp);
      st.ticks <- st.ticks + 1;
      !after_commit sp;
      !to_ports out;
      Committed out

(* Commits the next state [state'] (a parallel tick's), with nothing carried
   for incremental ticks. With [unchanged] (the new state is known to equal
   the old one: [Parallel.commit_count] compared them), there is nothing to
   store or to send to replicas, and the current state (with what it
   carries) stays. *)
let commit ?(unchanged = false) st (state', out) : outcome =
  if unchanged then begin
    st.written <- (0, 0);
    st.ticks <- st.ticks + 1;
    !to_ports out;
    Committed out
  end
  else commit_step st (Cur.set st.cur state') out

(* no log lines for rolled-back ticks (for tests) *)
let quiet = ref false

(* OL_PLOCAL=1: serial ticks run on the partitions they may touch
   ([Plocal]: proved, [PLocal.pl_tick_correct], given its cache); OL_PLOCAL=check: also the
   full tick, and stop if they differ. *)
let plocal_mode : [ `Off | `On | `Check ] ref =
  ref (match Sys.getenv_opt "OL_PLOCAL" with Some "check" -> `Check | Some ("1" | "on") -> `On | _ -> `Off)

let plocal : Plocal.t option ref = ref None
let plocal_checked = ref 0

let serial_tick st inputs =
  let full () = tick (fuel ()) st.program.Elab.prog (db_of st) inputs in
  if !plocal_mode = `Off || st.program.Elab.pspec = [] then full ()
  else begin
    let pl =
      match !plocal with
      | Some pl when pl.Plocal.prog == st.program -> pl
      | _ ->
          let pl = Plocal.create st.program (db_of st) in
          plocal := Some pl;
          pl
    in
    let r = Plocal.tick pl (db_of st) inputs in
    incr plocal_checked;
    if !plocal_mode = `Check then begin
      match (full (), r) with
      | Some (s1, o1), Some (s2, o2) when db_eqb s1 s2 && db_eqb o1 o2 -> ()
      | None, None -> ()
      | _ ->
          Printf.printf "Plocal: the tick on the partitions it may touch differs from the full tick\n%!";
          exit 3
    end;
    r
  end

(* By default (OL_INCR=0 turns it off; so does OL_PLOCAL, as the two are not
   proved together), serial ticks run incrementally ([IncrState.ist_tick], proved to
   compute [tick] on the current state by [IncrState.ist_tick_built]): the
   state's relation map, its first-key indexes and the previous tick's
   derived facts carry over in [st.cur], strata whose relations did not
   change are not run again, and the next state is computed as a delta. What
   a tick carries is part of the state it commits ([commit_step]), so a
   rolled-back tick leaves the current one as it was, and a state made
   current some other way (a parallel batch, a restore, a reload) carries
   nothing until its next incremental tick builds it. *)
let incr_on = ref (Sys.getenv_opt "OL_INCR" <> Some "0" && !plocal_mode = `Off)

let incr_tick st (inputs : db) : (Cur.step * db) option =
  let p = st.program.Elab.prog and f = fuel () in
  (* the tick is [tick] for [st.cur]'s program and fuel: a carried state is
     only ever made for the current ones, but if the program or the fuel
     were changed without it, start again for them *)
  if Cur.prog st.cur != p || Cur.fuel st.cur <> f then st.cur <- new_cur f st.program (db_of st);
  Cur.tick st.cur inputs

let run_tick ?(what = "") st (inputs : db) : outcome =
  let record =
    if !dev_mode then begin
      let rid = match inputs with (_, VInt z :: _) :: _ -> Zint.int_of_z z | _ -> 0 in
      let r = { Devtools.n = st.ticks + 1; rid; what; inputs; before = (db_of st); result = "ok" } in
      Devtools.add r;
      Some r
    end
    else None
  in
  let failed msg = (match record with Some r -> r.Devtools.result <- msg | None -> ()); Failed msg in
  let next () =
    if !incr_on then incr_tick st inputs
    else Option.map (fun (state', out) -> (Cur.set st.cur state', out)) (serial_tick st inputs)
  in
  let over_quota l sp =
    let n = st.nfacts + List.length (Cur.adds sp) - List.length (Cur.dels sp) in
    n > l.st_facts || not (fits (Cur.adds sp) l.width l.vsize l.name)
  in
  match !limits with
  | Some l when not (within inputs l.in_facts l.width l.vsize l.name) ->
      failed "This request is bigger than the sandbox allows, so it was not run\n"
  | _ ->
  match next () with
  | None -> failed "tick did not reach a fixpoint within the fuel bound"
  | Some (sp, _) when (match !limits with Some l -> over_quota l sp | None -> false) ->
      (* whether the state would grow past its quota can depend on what the
         program may not reveal: a sandboxed server stops rather than roll
         the tick back *)
      let l = Option.get !limits in
      Printf.printf "  the state would grow past its quota (%d facts, values of at most %d); a sandboxed server stops\n%!"
        l.st_facts l.vsize;
      exit 1
  | Some (sp, out) -> (
      match violations_step st.program inputs sp out with
      | _ :: _ as errs ->
          if not !quiet then List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
          failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
      | [] -> ( match commit_step st sp out with Failed msg -> failed msg | res -> res))

(* ---------- parallel ticks ----------

   Events wait here in rid order, each with its inputs (and so its rid) fixed,
   and with what to do with the tick's outcome once it is committed (send the
   response, deliver the messages, log). [drain] runs them.

   With worker domains ([ol run --workers N]), [drain] runs a batch of them at
   once, all on the current state, with the verified core's [Parallel.step]
   (as [Partition.step_d], which also keeps the tick's derived facts),
   and then commits them in order, as long as each one's result is what a
   serial run would have computed:
   - without partitions, [Parallel.commit_count] says how many: every tick
     up to and including the first that changes the state
     ([Parallel.commit_serial]);
   - with partitions ([partition ... by l.]), [Partition.resolve] brings each
     tick up to date with the state the ticks before it left: unchanged if
     the state is, rerun on just the partitions that changed if the tick is
     local and no global fact changed ([Partition.resolve_correct],
     [Partition.sched_serial]).
   The others run again, in the next batch. Only running [step] on several
   domains is trusted here: the batches, the commits, SQLite and all other
   I/O stay on this domain. *)

(* [abort]: what to do if computing the tick raises (as running it alone
   would, serially) *)
type item = { rid : int; inputs : db; what : string; finish : outcome -> unit; abort : exn -> unit }

let waiting : item Queue.t = Queue.create ()

let log_error e = Printf.printf "error: %s\n%!" (Printexc.to_string e)

let enqueue_inputs ?(abort = log_error) ~what ~rid inputs finish = Queue.add { rid; inputs; what; finish; abort } waiting

let enqueue ?abort st ~what ~rid ev finish = enqueue_inputs ?abort ~what ~rid (event_inputs st ev) finish

let pool : Pool.t option ref = ref None

(* batches run, ticks committed, ticks brought up to date on the partitions
   that changed, and ticks run again *)
let batches_n = ref 0
let committed_n = ref 0
let patched_n = ref 0
let rerun_n = ref 0

(* [Partition.tick_local], remembered for each set of input relations
   ([Partition.tick_local_set]: it depends on nothing else) *)
let local_memo : (string list, bool) Hashtbl.t = Hashtbl.create 16
let local_prog : prog option ref = ref None

let local_tick (p : Elab.program) inputs =
  if !local_prog != Some p.Elab.prog then begin
    Hashtbl.reset local_memo;
    local_prog := Some p.Elab.prog
  end;
  let names = List.sort_uniq compare (List.map fst inputs) in
  match Hashtbl.find_opt local_memo names with
  | Some b -> b
  | None ->
      let b = tick_local p.Elab.pspec p.Elab.prog inputs in
      Hashtbl.replace local_memo names b;
      b

(* How many ticks a batch takes: as many as there are domains, unless
   bringing ticks up to date or running them again wastes, on average, more
   than half of what running them in parallel took (every message to one
   room, say); then fewer, trying more again after a while. A matter of speed
   only: a batch of any width commits a serial run. *)
let width = ref 0
let waste = ref 0.
let calm = ref 0
let adaptive = ref (Sys.getenv_opt "OL_PAR_FIXED" = None)

let adapt maxw ~ran ~wasted =
  if !width = 0 || not !adaptive then width := maxw
  else begin
    waste := (0.9 *. !waste) +. (0.1 *. (if ran > 0. then wasted /. ran else 0.));
    if !waste > 0.6 && !width > 1 then begin
      width := !width / 2;
      calm := 0
    end
    else if !waste < 0.3 then begin
      incr calm;
      if !calm >= 32 && !width < maxw then begin
        width := min maxw (!width * 2);
        calm := 0
      end
    end
  end

let drain st =
  match !pool with
  | None ->
      while not (Queue.is_empty waiting) do
        let it = Queue.pop waiting in
        incr committed_n;
        match run_tick ~what:it.what st it.inputs with
        | res -> it.finish res
        | exception e -> it.abort e
      done
  | Some pl ->
      while not (Queue.is_empty waiting) do
        if !width = 0 then width := Pool.size pl;
        let n = min !width (Queue.length waiting) in
        let batch = Array.init n (fun _ -> Queue.pop waiting) in
        let s = (db_of st) and p = st.program in
        let ok inputs state' out = violations p inputs state' out = [] in
        (* [Some (d, r)]: [Partition.step_d]'s result (the tick's derived
           facts, and [Parallel.step]'s result: [Partition.step_d_step]);
           [None]: it raised, so it runs alone below *)
        let results = Array.make n None in
        let t0 = Unix.gettimeofday () in
        Pool.run pl n (fun i -> results.(i) <- (try Some (step_d ok (fuel ()) p.Elab.prog s batch.(i).inputs) with _ -> None));
        let ran = Unix.gettimeofday () -. t0 in
        let fixing = ref 0. in
        (* the results before the first that raised *)
        let rec computed i = if i < n then match results.(i) with Some r -> r :: computed (i + 1) | None -> [] else [] in
        let rds = Array.of_list (computed 0) in
        let rs = Array.map snd rds in
        incr batches_n;
        (* commits [r], the result of tick [i] on the current state; a failed
           tick runs again alone on that state, to say why (ticks are
           deterministic) *)
        let commit_item i r ~unchanged =
          let it = batch.(i) in
          incr committed_n;
          match (match r with Some r -> commit ~unchanged st r | None -> run_tick ~what:it.what st it.inputs) with
          | res -> it.finish res
          | exception e -> it.abort e
        in
        let k =
          if Array.length rs = 0 then begin
            (* the first one raised: alone, as it would serially *)
            commit_item 0 None ~unchanged:false;
            1
          end
          else if p.Elab.pspec = [] then begin
            let k = commit_count s (Array.to_list rs) in
            let rec go i =
              if i >= k then i
              else begin
                let r = rs.(i) in
                commit_item i r ~unchanged:(i < k - 1 || (match r with Some (st', _) -> db_eqb st' s | None -> true));
                (* a tick taken as read-only must have left the state as it was *)
                if i < k - 1 && (db_of st) != s && not (db_eqb (db_of st) s) then i + 1 else go (i + 1)
              end
            in
            go 0
          end
          else begin
            let rec go i =
              if i >= Array.length rs then i
              else begin
                let it = batch.(i) and cur = (db_of st) in
                let loc = cur != s && local_tick p it.inputs in
                let t1 = Unix.gettimeofday () in
                let res = resolve ok (fuel ()) p.Elab.prog p.Elab.pspec loc s cur it.inputs (fst rds.(i)) rs.(i) in
                if cur != s then fixing := !fixing +. (Unix.gettimeofday () -. t1);
                match res with
                | None -> i
                | Some r ->
                    if cur != s && not (db_eqb cur s) then incr patched_n;
                    commit_item i r ~unchanged:(match r with Some (st', _) -> db_eqb st' cur | None -> true);
                    go (i + 1)
              end
            in
            go 0
          end
        in
        adapt (Pool.size pl) ~ran ~wasted:(!fixing +. (ran *. float (n - k) /. float n));
        if k < n then begin
          rerun_n := !rerun_n + (n - k);
          let rest = Queue.create () in
          for i = k to n - 1 do Queue.add batch.(i) rest done;
          Queue.transfer waiting rest;
          Queue.transfer rest waiting
        end
      done

(* The output facts of one tick (their first column is the tick's id). *)
let mine rid out = List.filter (fun (_, vs) -> match vs with VInt z :: _ -> Zint.int_of_z z = rid | _ -> false) out

let stored_note st =
  let dels, adds = st.written in
  st.written <- (0, 0);
  if dels + adds > 0 then Printf.sprintf ", stored +%d -%d" adds dels else ""

(* The reply to request [rid], from its tick's outcome. *)
let respond rid res : int * (string * string) list * string =
    match res with
    | Failed msg -> (500, [ ("Content-Type", "text/plain; charset=utf-8") ], msg)
    | Committed out -> (
        let mine = mine rid out in
        let responses =
          List.filter_map
            (fun (r, vs) ->
              match (r, vs) with
              | "response", [ _; VInt _; VStr ct; VStr _ ] when not (header_safe ct) ->
                  Some (500, [ ("Content-Type", "text/plain") ], "a content type is one line\n")
              | "redirect", [ _; VStr loc ] when not (header_safe loc) ->
                  Some (500, [ ("Content-Type", "text/plain") ], "a redirect's location is one line\n")
              | "response", [ _; VInt _; VStr ct; VStr _ ] when !Elab.sandbox && script_type ct ->
                  Some (500, [ ("Content-Type", "text/plain") ], "a sandboxed program serves no scripts\n")
              | "response", [ _; VInt s; VStr _; VStr _ ] when Zint.int_of_z s < 100 || Zint.int_of_z s > 599 ->
                  Some (500, [ ("Content-Type", "text/plain") ], "a response's status is 100 to 599\n")
              | "response", [ _; VInt s; VStr ct; VStr b ] -> Some (Zint.int_of_z s, [ ("Content-Type", ct) ], b)
              | "redirect", [ _; VStr loc ] when !Elab.sandbox && not (local_url loc) ->
                  Some (500, [ ("Content-Type", "text/plain") ], "a sandboxed program redirects only to this server\n")
              | "redirect", [ _; VStr loc ] -> Some (303, [ ("Location", loc) ], "")
              | _ -> None)
            mine
        in
        match responses with
        | [ r ] -> r
        | [] -> (500, [ ("Content-Type", "text/plain") ], "the program produced no response for this request\n")
        | _ ->
            ( 500,
              [ ("Content-Type", "text/plain") ],
              "the program produced several responses for this request:\n"
              ^ String.concat "\n" (List.map Zint.show_fact mine) ^ "\n" ))

(* An HTTP request is one tick; its reply is sent once the tick is committed. *)
let handle st fd (req : request) =
  let t0 = Unix.gettimeofday () in
  let rid = next_rid st in
  let ctype = Option.value ~default:"" (List.assoc_opt "content-type" req.headers) in
  let inputs = event_inputs st (EvHttp (Zint.z_of_int rid, req.meth, req.target, ctype, req.body)) in
  let close () = try Unix.close fd with _ -> () in
  enqueue_inputs ~what:(req.meth ^ " " ^ req.target) ~rid inputs
    ~abort:(fun e -> log_error e; close ())
    (fun res ->
      let status, headers, body = respond rid res in
      Printf.printf "[tick %d] %s %s -> %d  (%d input facts, %d state facts%s, %.1f ms)\n%!" st.ticks req.meth
        req.target status (List.length inputs) st.nfacts (stored_note st)
        ((Unix.gettimeofday () -. t0) *. 1000.);
      (try send fd status headers body with e -> log_error e);
      close ())

(* ---------- WebSockets ----------

   A connection is named by the id of the tick that opened it. Every event on
   it is one tick: ws_open(rid, conn) when it opens; ws_msg(rid, conn, text)
   plus ws_arg(rid, i, word) (the text split on spaces) for each message; and
   ws_close(rid, conn) when it ends. The tick's ws_send(rid, conn, text) facts
   are delivered after its state change is stored. *)

type ws = {
  fd : Unix.file_descr;
  mutable buf : string;
  frag : Buffer.t;
  mutable frag_op : int;
  mutable synced : bool; (* has had its snapshot of the shared state *)
}

let conns : (int, ws) Hashtbl.t = Hashtbl.create 16
let closed : int Queue.t = Queue.create ()

let drop c =
  match Hashtbl.find_opt conns c with
  | Some w ->
      Hashtbl.remove conns c;
      (try Unix.close w.fd with _ -> ());
      Queue.add c closed
  | None -> ()

let send_ws c text =
  match Hashtbl.find_opt conns c with
  | Some w -> ( try write_all w.fd (Websocket.encode text) with _ -> drop c)
  | None -> ()

let deliver st rid out =
  List.iter
    (fun (r, vs) ->
      match (r, vs) with
      | "ws_send", [ _; VInt c; VStr text ] -> send_ws (Zint.int_of_z c) text
      | name, _ :: VInt c :: fields when List.mem_assoc name st.program.Elab.msgs_out ->
          (* a typed message, in the verified wire format (Protocol.encode) *)
          send_ws (Zint.int_of_z c) (encode name fields)
      | _ -> ())
    (mine rid out)

(* Any other event's tick: its messages are delivered once it is committed,
   then [and_then] runs. Message ticks are only logged when they store
   something or fail. *)
let ws_tick ?(and_then = ignore) st ~what ~quiet rid ev =
  let t0 = Unix.gettimeofday () in
  enqueue st ~what ~rid ev (fun res ->
      (match res with Committed out -> deliver st rid out | Failed _ -> ());
      let note = stored_note st in
      (match res with
       | Failed msg -> Printf.printf "[tick %d] %s -> failed: %s\n%!" st.ticks what msg
       | Committed _ when note <> "" || not quiet ->
           Printf.printf "[tick %d] %s  (%d state facts%s, %.1f ms)\n%!" st.ticks what st.nfacts note
             ((Unix.gettimeofday () -. t0) *. 1000.)
       | Committed _ -> ());
      and_then ())

let ws_message st c text =
  let rid = next_rid st in
  let shown = if String.length text > 60 then String.sub text 0 60 ^ "..." else text in
  ws_tick st ~what:(Printf.sprintf "ws #%d %s" c shown) ~quiet:true rid
    (EvWsMsg (Zint.z_of_int rid, Zint.z_of_int c, text))

let ws_closed st c =
  let rid = next_rid st in
  ws_tick st ~what:(Printf.sprintf "ws #%d closed" c) ~quiet:false rid
    (EvWsClose (Zint.z_of_int rid, Zint.z_of_int c))

(* What connection [c] sees of a shared relation: all of it, or its scope. *)
let view_of st r c db =
  match List.assoc_opt r st.program.Elab.scopes with
  | Some (v, i) -> scoped (Lexer.intern r) (Lexer.intern v) i (Zint.z_of_int c) db
  | None -> db

let ws_open ?(and_then = ignore) st fd key =
  write_all fd (Websocket.handshake_response key);
  let c = next_rid st in
  Hashtbl.replace conns c { fd; buf = ""; frag = Buffer.create 64; frag_op = 1; synced = false };
  ws_tick st ~what:(Printf.sprintf "ws #%d opened" c) ~quiet:false c (EvWsOpen (Zint.z_of_int c, Zint.z_of_int c))
    ~and_then:(fun () ->
      (* Shared state (Replica.v): every fact right after this tick, then the
         changes of each later tick (sent by [after_commit] to synced
         connections only). *)
      (match Hashtbl.find_opt conns c with
       | Some w ->
           List.iter
             (fun (r, _) ->
               (* [Carried.snap_step_correct]: [snapshot_texts r (view_of st r c (db_of st))] *)
               let sc = match List.assoc_opt r st.program.Elab.scopes with Some (v, i) -> Some (Lexer.intern v, i) | None -> None in
               List.iter (send_ws c) (Cur.snap st.cur (Lexer.intern r) sc c))
             st.program.Elab.shares;
           w.synced <- true
       | None -> ());
      and_then c)

(* What each connection in [cs] is sent after a tick from [old_st] to
   [new_st]: the changes of every shared relation (the open ones, then the
   scoped ones, each in [shares] order) restricted to its view (Replica.sync_correct,
   Replica.scoped_correct). [share_texts st] interns the relation names once;
   apply it to the states for each tick.

   The computation is Share.share_all, proved (Share.share_all_correct, for
   all states, sorted or not) to give each connection exactly the
   definition's messages, [sync_texts r (scoped r v i c old) (scoped r v i c new)]
   per scoped relation after the open relations' [sync_texts r old new], in
   order, while sharing the work between connections (one diff per relation,
   routed by each connection's scope; relations that can send nothing
   skipped). Here only names are interned and connection numbers converted:
   share_all returns one entry per connection of [cs], in order, whose
   connection is that one (share_all_correct), so pairing the results with
   [cs] keeps the native numbers. *)
let share_texts st =
  let open_rels, scoped_rels =
    List.partition (fun (r, _) -> not (List.mem_assoc r st.program.Elab.scopes)) st.program.Elab.shares
  in
  let open_rs = List.map (fun (r, _) -> Lexer.intern r) open_rels in
  let scoped_rs =
    List.map
      (fun (r, _) ->
        let v, i = List.assoc r st.program.Elab.scopes in
        ((Lexer.intern r, Lexer.intern v), i))
      scoped_rels
  in
  fun old_st new_st cs ->
    List.map2 (fun c (_, ts) -> (c, ts)) cs (share_all open_rs scoped_rs old_st new_st (List.map Zint.z_of_int cs))

(* The same messages for a committed step, from its delta:
   [Carried.share_step], proved ([Carried.share_step_correct], for a step
   [Carried.step_ok] holds of, which is every step [Cur] makes) to give
   every connection [c] of [cs] exactly [Share.share_def]'s messages as the
   open relations' messages followed by the [ts] of each [(c, ts)] in
   order ([Carried.msgs_for]). Only the connections whose view changed cost
   more than the changed facts they see. *)
let step_texts st =
  let open_rels, scoped_rels =
    List.partition (fun (r, _) -> not (List.mem_assoc r st.program.Elab.scopes)) st.program.Elab.shares
  in
  let open_rs = List.map (fun (r, _) -> Lexer.intern r) open_rels in
  let scoped_rs =
    List.map
      (fun (r, _) ->
        let v, i = List.assoc r st.program.Elab.scopes in
        ((Lexer.intern r, Lexer.intern v), i))
      scoped_rels
  in
  fun sp cs -> Cur.share open_rs scoped_rs cs sp

let synced c = match Hashtbl.find_opt conns c with Some w -> w.synced | None -> false

let install_sharing st =
  if st.program.Elab.shares <> [] then begin
    let texts = step_texts st in
    after_commit :=
      fun sp ->
        let cs = Hashtbl.fold (fun c w acc -> if w.synced then c :: acc else acc) conns [] in
        if cs <> [] then begin
          let opens, per = texts sp cs in
          (* each synced connection: the open relations' messages, then its own, in order *)
          if opens <> [] then List.iter (fun c -> List.iter (send_ws c) opens) cs;
          List.iter (fun (c, ts) -> if synced c then List.iter (send_ws c) ts) per
        end
  end

(* New bytes from a connection: one tick per complete text message. *)
let ws_read st c w =
  let chunk = Bytes.create 65536 in
  match Unix.read w.fd chunk 0 65536 with
  | exception _ -> drop c
  | 0 -> drop c
  | k -> (
      w.buf <- w.buf ^ Bytes.sub_string chunk 0 k;
      let rec frames () =
        if Hashtbl.mem conns c then
          match Websocket.parse w.buf with
          | None -> ()
          | Some (f, used) ->
              w.buf <- String.sub w.buf used (String.length w.buf - used);
              (match f.Websocket.opcode with
               | 0 | 1 | 2 ->
                   if f.opcode <> 0 then (Buffer.clear w.frag; w.frag_op <- f.opcode);
                   Buffer.add_string w.frag f.payload;
                   if Buffer.length w.frag > Websocket.max_payload then drop c
                   else if f.fin then begin
                     let text = Buffer.contents w.frag in
                     Buffer.clear w.frag;
                     if w.frag_op = 1 then ws_message st c text
                   end
               | 8 -> (try write_all w.fd (Websocket.encode ~opcode:8 "") with _ -> ()); drop c
               | 9 -> ( try write_all w.fd (Websocket.encode ~opcode:10 f.payload) with _ -> drop c)
               | _ -> ());
              frames ()
      in
      try frames () with Websocket.Protocol _ -> drop c)

(* [tick] works on a strictly sorted state and keeps it so
   (Termination.tick_state_sorted); [add_facts _ []] establishes that. *)
let load_state (p : Elab.program) ~db_path ~import =
  let mk db last_rid store =
    (* The proofs cover runs that start from a state meeting the properties;
       a stored state (perhaps written by an earlier version of the program)
       has to meet them too. *)
    let bad =
      List.filter (fun f -> not (db_okb p.Elab.prog.decls [ f ] && inv_check p.Elab.props db [ f ])) db
    in
    if bad <> [] then begin
      Printf.eprintf "the stored state breaks this program's properties (or types); %d fact%s, e.g.:\n"
        (List.length bad) (if List.length bad = 1 then "" else "s");
      List.iteri (fun i f -> if i < 5 then Printf.eprintf "  %s\n" (Zint.show_fact f)) bad;
      exit 1
    end;
    (* keys of state are proved by induction over ticks too *)
    List.iter
      (fun (r, ks) ->
        if not (key_check db r ks) then begin
          Printf.eprintf "the stored state breaks key %s (columns %s): two facts share it\n" r
            (String.concat ", " (List.map string_of_int ks));
          exit 1
        end)
      p.Elab.state_keys;
    let db = add_facts db [] in
    { program = p; cur = new_cur (fuel ()) p db; last_rid; ticks = 0; written = (0, 0); store;
      nfacts = List.length db }
  in
  match db_path with
  | None -> mk p.Elab.init 0 None
  | Some path ->
      let store, stored, last_rid, fresh = Storage.open_db path p in
      if fresh then begin
        (* A new database starts from the program's init facts, or from an
           older snapshot file being imported. *)
        let facts, last_rid =
          match import with
          | Some f ->
              let ic = open_in_bin f in
              let (db, last_rid) : db * int = Marshal.from_channel ic in
              close_in ic;
              Printf.printf "imported %d state facts from %s\n" (List.length db) f;
              (db, last_rid)
          | None -> (p.Elab.init, 0)
        in
        let st = mk facts last_rid (Some store) in
        Storage.write_all store (db_of st) ~last_rid;
        Printf.printf "created %s (%d state facts)\n" path (List.length (db_of st));
        st
      end
      else begin
        Printf.printf "loaded %d state facts from %s\n" (List.length stored) path;
        mk stored last_rid (Some store)
      end

(* A served client program as the browser gets it (Olart): compiled, and
   its properties proved, here, once; ol.js only runs it. *)
let client_artifact (c : Elab.program) : Olart.t =
  let inputs =
    List.filter_map
      (fun (n, (ri : Elab.rel_info)) ->
        if ri.Elab.role = Ast.RInput && not (List.mem_assoc n c.Elab.shared) then
          Some (n, List.map (fun (_, t) -> Elab.core_ty t) (List.tl ri.Elab.cols))
        else None)
      c.Elab.rels
  in
  let report =
    [ Printf.sprintf "%d relations, %d rules; verified checker accepted (when the server was checked)"
        (List.length c.Elab.rels) c.Elab.nrules ]
    @ List.map
        (fun ((d : Ast.prop_decl), n) -> Printf.sprintf "proved: %s (%d rule%s)" d.ptext n (if n = 1 then "" else "s"))
        c.Elab.prop_report
    @ List.filter (fun l -> String.length l > 7 && String.sub l 0 7 = "proved:") c.Elab.keys_report
    @ List.map
        (fun ((d : Ast.prop_decl), _) -> "from the server's proved properties: " ^ d.ptext)
        c.Elab.imports
  in
  { Olart.prog = c.Elab.prog; init = c.Elab.init; inputs; shared = c.Elab.shared; msgs_in = c.Elab.msgs_in;
    msgs_out = c.Elab.msgs_out; report }

(* ---------- ports ----------

   A port is a handler process the platform runs ([extern media = "cmd".]).
   Facts of [output r(rid, ...) to media] are written to its standard input,
   and each message it writes to its standard output becomes an event
   (Platform.EvExtern) and so a tick, its facts [input r(rid, ...) from
   media] decoded by the verified decoder and let in only if they meet their
   contract. Both directions use the wire format of client messages
   (Protocol.encode: "name field field ..."), each message framed as its
   length in bytes, a newline, then the message. *)

type port = { pname : string; ppid : int; to_h : Unix.file_descr; from_h : Unix.file_descr; mutable inbuf : string }

let ports : port list ref = ref []

let frame text = string_of_int (String.length text) ^ "\n" ^ text

(* The platform's net port ([to net] requests): runtime/ports/olnet.py,
   given each request's contract. It makes the requests (filling in the
   method, URL, headers, secrets and fixed fields itself) and sends each
   reply back as NAME_reply. *)
let net_command (p : Elab.program) =
  let jstr s =
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter
      (fun c ->
        match c with
        | '"' -> Buffer.add_string b "\\\""
        | '\\' -> Buffer.add_string b "\\\\"
        | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
        | c -> Buffer.add_char b c)
      s;
    Buffer.add_char b '"';
    Buffer.contents b
  in
  let value = function
    | VStr s -> jstr s
    | VInt z -> Big_int_Z.string_of_big_int z
    | VBool b -> string_of_bool b
    | _ -> "null"
  in
  let part = function Ast.NLit t -> "[\"text\"," ^ jstr t ^ "]" | Ast.NSecret k -> "[\"secret\"," ^ jstr k ^ "]" in
  let list f l = "[" ^ String.concat "," (List.map f l) ^ "]" in
  let msg (n : Elab.net_info) =
    Printf.sprintf "%s:{\"method\":%s,\"url\":%s,\"headers\":%s,\"fixed\":%s,\"fields\":%s}" (jstr n.Elab.net_name)
      (jstr n.Elab.net_method) (jstr n.Elab.net_url)
      (list (fun (h, parts) -> "[" ^ jstr h ^ "," ^ list part parts ^ "]") n.Elab.net_headers)
      (list (fun (f, v) -> "[" ^ jstr f ^ "," ^ value v ^ "]") n.Elab.net_fixed)
      (list (fun (f, _) -> jstr f) n.Elab.net_fields)
  in
  let dir =
    match Sys.getenv_opt "OL_PORTS" with
    | Some d -> d
    | None ->
        let up = Filename.dirname in
        Filename.concat (up (up (up (up (up Sys.executable_name))))) "runtime/ports"
  in
  (* in a sandbox, the secrets the operator gave, each for its host: the port
     checks them too *)
  let grants =
    if not !Elab.sandbox then ""
    else
      " "
      ^ Filename.quote
          ("{" ^ String.concat "," (List.map (fun (k, h) -> jstr k ^ ":" ^ jstr (String.lowercase_ascii h)) (Option.value ~default:[] !Elab.secret_grants)) ^ "}")
  in
  "python3 " ^ Filename.quote (Filename.concat dir "olnet.py") ^ " " ^ Filename.quote ("{" ^ String.concat "," (List.map msg p.Elab.nets) ^ "}") ^ grants

let start_ports (p : Elab.program) ~dir =
  ports :=
    List.map
      (fun (name, cmd) ->
        let in_r, in_w = Unix.pipe ~cloexec:true () in
        let out_r, out_w = Unix.pipe ~cloexec:true () in
        let shown = if name = "%net" then "the net port (" ^ String.concat ", " (List.map (fun n -> n.Elab.net_name) p.Elab.nets) ^ ")" else cmd in
        let cmd = if name = "%net" then net_command p else cmd in
        let pid =
          Unix.create_process "/bin/sh" [| "/bin/sh"; "-c"; "cd " ^ Filename.quote dir ^ " && exec " ^ cmd |] in_r out_w Unix.stderr
        in
        Unix.close in_r;
        Unix.close out_w;
        Printf.printf "port %s: started %s (pid %d)\n%!" name shown pid;
        { pname = name; ppid = pid; to_h = in_w; from_h = out_r; inbuf = "" })
      p.Elab.externs

let send_ports (p : Elab.program) (out : db) =
  List.iter
    (fun (r, vs) ->
      match (List.assoc_opt r p.Elab.ports_out, vs) with
      | Some port, _ :: fields -> (
          match List.find_opt (fun x -> x.pname = port) !ports with
          | Some h -> ( try write_all h.to_h (frame (encode r fields)) with _ -> Printf.printf "port %s: cannot write\n%!" port)
          | None -> ())
      | _ -> ())
    out

(* complete messages in a port's buffer, oldest first *)
let rec take_frames h =
  match String.index_opt h.inbuf '\n' with
  | None -> []
  | Some i -> (
      match int_of_string_opt (String.sub h.inbuf 0 i) with
      | None ->
          Printf.printf "port %s: bad frame header, input dropped\n%!" h.pname;
          h.inbuf <- "";
          []
      | Some n ->
          if String.length h.inbuf < i + 1 + n then []
          else begin
            let text = String.sub h.inbuf (i + 1) n in
            h.inbuf <- String.sub h.inbuf (i + 1 + n) (String.length h.inbuf - i - 1 - n);
            text :: take_frames h
          end)

(* ---------- dev mode ---------- *)

type dev = {
  files : unit -> string list; (* the source files to watch *)
  main : string; (* the program file, for the background prover *)
  recompile : unit -> (Elab.program * Elab.program option, string) result; (* without proofs *)
  reprove : unit -> (Elab.program * Elab.program option) option; (* with proofs (all cached once the prover is done) *)
}

let json_str s =
  let b = Buffer.create (String.length s + 8) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* Dev messages to the page start with this, which no program message does
   (ol-dom.js only looks for them when the page is served in dev mode). *)
let dev_prefix = "\001ol-dev "
let dev_status = ref ""

let dev_broadcast json = Hashtbl.iter (fun c _ -> send_ws c (dev_prefix ^ json)) conns

let set_status state text =
  dev_status := Printf.sprintf "{\"kind\":\"status\",\"state\":%s,\"text\":%s}" (json_str state) (json_str text);
  dev_broadcast !dev_status

(* The state a new version of the program starts from: the state relations it
   still has, unchanged, keep their facts (from the database, or memory);
   new ones start from their init facts. *)
let swap st ~db_path (p : Elab.program) =
  check_platform p;
  let old = st.program in
  let is_state (prog : Elab.program) r =
    match List.assoc_opt r prog.Elab.rels with Some ri -> ri.Elab.role = Ast.RState | None -> false
  in
  let kept =
    match (st.store, db_path) with
    | Some s, Some path ->
        Storage.close s;
        let store, facts, _, _ = Storage.open_db ~migrate:true path p in
        st.store <- Some store;
        facts
    | _ ->
        List.filter
          (fun ((r, _) as f) ->
            is_state p r && List.assoc_opt r old.Elab.rels = List.assoc_opt r p.Elab.rels
            && db_okb p.Elab.prog.decls [ f ])
          (db_of st)
  in
  let fresh_init = List.filter (fun (r, _) -> not (List.mem_assoc r old.Elab.rels)) p.Elab.init in
  let db = add_facts (kept @ fresh_init) [] in
  (match st.store with Some s when fresh_init <> [] -> ignore (Storage.write s ~old_state:(add_facts kept []) ~new_state:db ~last_rid:st.last_rid) | _ -> ());
  let bad = List.filter (fun f -> not (inv_check p.Elab.props db [ f ])) db in
  if bad <> [] then
    Printf.printf "dev: %d stored fact%s break the new properties, e.g. %s\n%!" (List.length bad)
      (if List.length bad = 1 then "" else "s") (Zint.show_fact (List.hd bad));
  st.program <- p;
  st.cur <- new_cur (fuel ()) p db;
  st.nfacts <- List.length db

let serve ?dev ?record ?(dir = ".") ?(workers = 1) (p : Elab.program) ~port ~db_path ~import ~client =
  Gcconf.apply ();
  check_platform p;
  let st =
    try load_state p ~db_path ~import
    with Storage.Error e -> Printf.eprintf "%s\n" e; exit 1
  in
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  (match !sandbox_limits with
   | Some l when !Elab.sandbox ->
       let decls = p.Elab.prog.decls in
       let width = List.fold_left (fun m d -> max m (List.length d.rcols)) 0 decls in
       let name = List.fold_left (fun m d -> max m (String.length d.rname)) 0 decls in
       let l = { l with width; name } in
       let w = tick_costN p.Elab.prog (Zint.z_of_int (l.in_facts + l.st_facts)) (Zint.z_of_int width)
                 (Zint.z_of_int l.vsize) (Zint.z_of_int name) in
       (match w with
        | None -> Printf.printf "this program has no bound on what a tick costs; a sandbox does not run it\n%!"; exit 1
        | Some w ->
            if Big_int_Z.gt_big_int w (Big_int_Z.big_int_of_int !tick_limit) then begin
              Printf.printf "a tick of this program could cost %s units with these limits, more than --tick-limit %d; lower --state-facts, --input-facts or --value-size\n%!"
                (Big_int_Z.string_of_big_int w) !tick_limit;
              exit 1
            end;
            Printf.printf "sandbox: each tick costs at most %s units (CostTick.tick_b_le), with at most %d input facts, %d state facts, values of at most %d\n%!"
              (Big_int_Z.string_of_big_int w) l.in_facts l.st_facts l.vsize);
       if not (within (db_of st) l.st_facts width l.vsize name) then begin
         Printf.printf "the stored state is bigger than its quota (%d facts, values of at most %d)\n%!" l.st_facts l.vsize;
         exit 1
       end;
       limits := Some l
   | _ -> ());
  (* Parallel ticks (Parallel.v); dev mode keeps one tick at a time, since its
     tick history records each tick with the state before it. A sandbox runs
     its ticks one at a time, so that each is checked against its quota. *)
  if workers > 1 && dev = None && !limits = None then begin
    if Pool.available then begin
      pool := Some (Pool.create workers);
      Printf.printf "parallel ticks: up to %d at once (%s)\n%!" workers
        (if p.Elab.pspec = [] then "Parallel.commit_serial" else "across partitions: Partition.sched_serial");
      Sys.set_signal Sys.sigterm
        (Sys.Signal_handle
           (fun _ ->
             Printf.printf
               "parallel ticks: %d batches, %d ticks committed (%d brought up to date on the partitions that changed), %d run again\n%!"
               !batches_n !committed_n !patched_n !rerun_n;
             exit 0))
    end
    else Printf.printf "parallel ticks need OCaml 5; running one tick at a time\n%!"
  end;
  install_sharing st;
  start_ports st.program ~dir;
  to_ports := (fun out -> send_ports st.program out);
  (match record with
   | Some path ->
       Devtools.start_recording path (db_of st) st.last_rid;
       Printf.printf "recording every event to %s (replay it with: ol replay FILE %s)\n%!" path path
   | None -> ());
  (* No connection survives a restart: a program can clear what it kept about
     them on boot(rid), the first tick after startup. *)
  if declared st "boot" then begin
    let rid = next_rid st in
    ws_tick st ~what:"boot" ~quiet:false rid (EvBoot (Zint.z_of_int rid))
  end;
  (* A served client program comes with ol.js, the verified core compiled to
     JavaScript (built next to this executable). The platform serves both;
     the program's rules never see these two requests. *)
  let make_assets client =
    match client with
    | None -> []
    | Some c ->
        let js = Filename.concat (Filename.dirname Sys.executable_name) "../web/olweb.bc.js" in
        if not (Sys.file_exists js) then begin
          Printf.eprintf "ol.js is missing (expected at %s); build the runtime first\n" js;
          exit 1
        end;
        let read f =
          let ic = open_in_bin f in
          let s = really_input_string ic (in_channel_length ic) in
          close_in ic;
          s
        in
        (* the page renderer, for clients that draw their page with node facts *)
        let dom = Filename.concat (Filename.dirname js) "ol_dom.js" in
        let asset ?gz path ctype body =
          (path, (ctype, body, Option.map read gz, "\"" ^ Digest.to_hex (Digest.string body) ^ "\""))
        in
        let gz = js ^ ".gz" in
        [ asset ?gz:(if Sys.file_exists gz then Some gz else None) "/ol.js" "text/javascript; charset=utf-8" (read js);
          asset "/client.olc" "text/plain; charset=utf-8" (Olart.encode (client_artifact c)) ]
        (* in a sandbox, it is told so: its URLs may then only lead back here *)
        @ (if Sys.file_exists dom then
             [ asset "/ol-dom.js" "text/javascript; charset=utf-8"
                 ((if !Elab.sandbox then "var OL_SANDBOX = true;\n" else "") ^ read dom) ]
           else [])
        (* the client's widgets: custom elements, loaded by ol-dom.js before it draws *)
        @
        let cdir = match p.Elab.client_file with Some (f, _) -> Filename.concat dir (Filename.dirname f) | None -> dir in
        let urls = List.map (fun w -> "/widgets/" ^ Filename.basename w) c.Elab.widgets in
        List.map2
          (fun w u ->
            let path = Filename.concat cdir w in
            asset u "text/javascript; charset=utf-8"
              (try read path with Sys_error _ -> Printf.sprintf "console.error(%S)" ("widget missing: " ^ path)))
          c.Elab.widgets urls
        @ [ asset "/widgets.json" "application/json" ("[" ^ String.concat "," (List.map (fun u -> Printf.sprintf "%S" u) urls) ^ "]") ]
  in
  let assets = ref (make_assets client) in
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (Unix.inet_addr_any, port));
  Unix.listen sock 64;
  Unix.set_nonblock sock;
  Printf.printf "listening on http://localhost:%d\n%!" port;
  if dev <> None then Printf.printf "dev tools: http://localhost:%d/_ol/debug (recent ticks, why each fact holds, time travel)\n%!" port;
  (* Accepted sockets wait here until their request arrives, so a browser's
     speculative idle connection never blocks the loop. *)
  let pending = ref [] in
  let http fd =
    try
      match read_request fd with
      | Some req when List.mem_assoc req.target !assets ->
          let ctype, body, gz, etag = List.assoc req.target !assets in
          let accepts_gzip =
            match List.assoc_opt "accept-encoding" req.headers with
            | Some a -> List.exists (fun e -> String.trim e = "gzip" || String.trim e = "*")
                          (List.map (fun e -> List.hd (String.split_on_char ';' e)) (String.split_on_char ',' a))
            | None -> false
          in
          let body, etag, extra =
            match gz with
            | Some z when accepts_gzip -> (z, String.sub etag 0 (String.length etag - 1) ^ "-gz\"", [ ("Content-Encoding", "gzip") ])
            | _ -> (body, etag, [])
          in
          (* revalidated on every load, downloaded only when it changed *)
          if List.assoc_opt "if-none-match" req.headers = Some etag then send fd 304 [ ("ETag", etag) ] ""
          else
            send fd 200
              ([ ("Content-Type", ctype); ("Cache-Control", "no-cache"); ("ETag", etag); ("Vary", "Accept-Encoding") ]
               @ extra @ if dev <> None then [ ("X-OL-Dev", "1") ] else [])
              body;
          Unix.close fd
      | Some req when dev <> None && String.length req.target >= 5 && String.sub req.target 0 5 = "/_ol/" ->
          drain st;
          let path, query =
            match String.index_opt req.target '?' with
            | Some i -> (String.sub req.target 0 i, String.sub req.target (i + 1) (String.length req.target - i - 1))
            | None -> (req.target, "")
          in
          let param k =
            List.find_map
              (fun kv ->
                match String.index_opt kv '=' with
                | Some i when String.sub kv 0 i = k -> Some (url_dec true (String.sub kv (i + 1) (String.length kv - i - 1)))
                | _ -> None)
              (String.split_on_char '&' query)
          in
          let tick_n () = Option.bind (param "n") int_of_string_opt |> Option.map Devtools.find |> Option.join in
          let json body = send fd 200 [ ("Content-Type", "application/json"); ("Cache-Control", "no-store") ] body in
          (match path with
           | "/_ol/debug" -> send fd 200 [ ("Content-Type", "text/html; charset=utf-8") ] Devtools.page
           | "/_ol/ticks" -> json (Devtools.summary st.program (db_of st))
           | "/_ol/tick" -> (
               match tick_n () with Some r -> json (Devtools.detail st.program r) | None -> send fd 404 [] "no such tick\n")
           | "/_ol/why" -> (
               match (tick_n (), param "fact") with
               | Some r, Some f -> json (Devtools.why_json st.program r f)
               | _ -> send fd 404 [] "no such tick\n")
           | "/_ol/restore" when req.meth = "POST" -> (
               match tick_n () with
               | Some r ->
                   (* time travel: the live state becomes the state before tick n *)
                   let sp = Cur.set st.cur r.Devtools.before in
                   persist st sp;
                   st.cur <- Cur.next sp;
                   st.nfacts <- List.length r.Devtools.before;
                   !after_commit sp;
                   Printf.printf "dev: state restored to before tick %d (%d facts)\n%!" r.Devtools.n (List.length (db_of st));
                   dev_broadcast "{\"kind\":\"reload\"}";
                   send fd 200 [ ("Content-Type", "text/plain") ] (Printf.sprintf "restored the state before tick %d\n" r.Devtools.n)
               | None -> send fd 404 [] "no such tick\n")
           | _ -> send fd 404 [] "unknown dev path\n");
          Unix.close fd
      | Some req
        when (declared st "ws_msg" || st.program.Elab.msgs_in <> [])
             && String.lowercase_ascii (Option.value ~default:"" (List.assoc_opt "upgrade" req.headers))
                = "websocket" -> (
          (* in a sandbox, only the server's own pages may connect: a browser on
             another site sends its own Origin. (Clients that are not browsers
             send none.) *)
          let same_origin =
            match (List.assoc_opt "origin" req.headers, List.assoc_opt "host" req.headers) with
            | None, _ -> true
            | Some o, Some h -> Elab.url_host o = String.lowercase_ascii (String.trim h)
            | Some _, None -> false
          in
          if !Elab.sandbox && not same_origin then (send fd 403 [] "a sandboxed server takes connections only from its own pages\n"; Unix.close fd)
          else
          match List.assoc_opt "sec-websocket-key" req.headers with
          | Some key ->
              ws_open st fd key ~and_then:(fun c ->
                  if dev <> None && !dev_status <> "" then send_ws c (dev_prefix ^ !dev_status))
          | None -> send fd 400 [] "missing Sec-WebSocket-Key\n"; Unix.close fd)
      | Some req -> handle st fd req
      | None -> send fd 400 [] "bad request\n"; Unix.close fd
    with e ->
      Printf.printf "error: %s\n%!" (Printexc.to_string e);
      (try Unix.close fd with _ -> ())
  in
  (* A program that declares clock(rid) gets a tick every second; its rid,
     like every rid, is the time in milliseconds (never behind the clock). *)
  let clock () = declared st "clock" in
  let next_clock = ref (Unix.gettimeofday () +. 1.) in
  (* dev mode: watch the sources; on a change, run the new version at once
     (keeping the state) and prove it in the background *)
  let mtimes () = match dev with Some d -> List.map (fun f -> try (Unix.stat f).Unix.st_mtime with _ -> 0.) (d.files ()) | None -> [] in
  let seen = ref (mtimes ()) in
  let prover : (int * Unix.file_descr * Buffer.t) option ref = ref None in
  let start_prover () =
    match dev with
    | None -> ()
    | Some d ->
        (match !prover with
         | Some (pid, fd, _) ->
             (try Unix.kill pid Sys.sigkill with _ -> ());
             (try ignore (Unix.waitpid [] pid) with _ -> ());
             Unix.close fd
         | None -> ());
        let r, w = Unix.pipe ~cloexec:true () in
        let pid = Unix.create_process Sys.executable_name [| Sys.executable_name; "check"; d.main |] Unix.stdin w w in
        Unix.close w;
        prover := Some (pid, r, Buffer.create 4096);
        Printf.printf "dev: proving in the background...\n%!";
        set_status "proving" ""
  in
  let finish_prover pid fd buf =
    Unix.close fd;
    prover := None;
    let code = match Unix.waitpid [] pid with _, Unix.WEXITED c -> c | _ -> 1 | exception _ -> 1 in
    let out = Buffer.contents buf in
    if code = 0 then begin
      Printf.printf "dev: proved.\n%!";
      (* the proved version checks fewer things on every tick *)
      (match dev with
       | Some d -> (match d.reprove () with Some (p', _) -> (try swap st ~db_path p' with Ast.Error (_, m) -> Printf.printf "dev: %s\n%!" m) | None -> ())
       | None -> ());
      set_status "proved" out
    end
    else begin
      Printf.printf "dev: NOT proved:\n%s\n%!" out;
      set_status "failed" out
    end
  in
  let dev_poll () =
    match dev with
    | None -> ()
    | Some d ->
        let now = mtimes () in
        if now <> !seen then begin
          seen := now;
          match d.recompile () with
          | Error msg ->
              Printf.printf "dev: %s\n%!" msg;
              set_status "error" msg
          | Ok (p', c') -> (
              try
                swap st ~db_path p';
                install_sharing st;
                assets := make_assets c';
                Printf.printf "dev: reloaded (%d state facts kept)\n%!" (List.length (db_of st));
                dev_broadcast "{\"kind\":\"reload\"}";
                start_prover ()
              with
              | Ast.Error (_, m) -> Printf.printf "dev: %s\n%!" m; set_status "error" m
              | Storage.Error m -> Printf.printf "dev: storage: %s\n%!" m; set_status "error" m)
        end
  in
  if dev <> None then begin
    dev_mode := true;
    start_prover ()
  end;
  while true do
    dev_poll ();
    while not (Queue.is_empty closed) do ws_closed st (Queue.pop closed) done;
    if clock () && Unix.gettimeofday () >= !next_clock then begin
      next_clock := Float.max (!next_clock +. 1.) (Unix.gettimeofday () +. 0.5);
      let rid = next_rid st in
      ws_tick st ~what:"clock" ~quiet:true rid (EvClock (Zint.z_of_int rid))
    end;
    (* every tick waiting so far, before waiting for more *)
    drain st;
    let ws_fds = Hashtbl.fold (fun c w acc -> (w.fd, c) :: acc) conns [] in
    let prover_fd = match !prover with Some (_, fd, _) -> [ fd ] | None -> [] in
    let port_fds = List.map (fun h -> h.from_h) !ports in
    let fds = (sock :: !pending) @ List.map fst ws_fds @ prover_fd @ port_fds in
    let timeout = if clock () then Float.max 0. (!next_clock -. Unix.gettimeofday ()) else -1. in
    let timeout = if dev <> None then (if timeout < 0. then 0.3 else Float.min timeout 0.3) else timeout in
    let ready, _, _ = try Unix.select fds [] [] timeout with Unix.Unix_error (Unix.EINTR, _, _) -> ([], [], []) in
    List.iter
      (fun fd ->
        if fd = sock then begin
          (* every connection waiting, so that their requests can be ticks
             of one batch *)
          let rec accept_all () =
            match Unix.accept sock with
            | c, _ ->
                (try
                   Unix.clear_nonblock c;
                   Unix.setsockopt_float c Unix.SO_RCVTIMEO 5.;
                   Unix.setsockopt_float c Unix.SO_SNDTIMEO 5.
                 with _ -> ());
                pending := c :: !pending;
                accept_all ()
            | exception Unix.Unix_error _ -> ()
          in
          accept_all ()
        end
        else if List.mem fd port_fds then begin
          match List.find_opt (fun h -> h.from_h = fd) !ports with
          | Some h -> (
              let chunk = Bytes.create 65536 in
              match Unix.read fd chunk 0 65536 with
              | 0 | (exception _) ->
                  Printf.printf "port %s: its handler exited\n%!" h.pname;
                  (try Unix.close h.from_h; Unix.close h.to_h with _ -> ());
                  ports := List.filter (fun x -> x != h) !ports
              | k ->
                  h.inbuf <- h.inbuf ^ Bytes.sub_string chunk 0 k;
                  List.iter
                    (fun text ->
                      let rid = next_rid st in
                      let shown = if String.length text > 60 then String.sub text 0 60 ^ "..." else text in
                      let ev = EvExtern (Zint.z_of_int rid, text) in
                      if not (List.exists (fun (r, _) -> List.mem_assoc r st.program.Elab.ports_in)
                                (inputs_of st.program.Elab.prog.decls (schema st.program) ev))
                      then Printf.printf "port %s: message dropped (not a declared message, or it breaks its contract): %s\n%!" h.pname shown;
                      ws_tick st ~what:(Printf.sprintf "port %s: %s" h.pname shown) ~quiet:false rid
                        (EvExtern (Zint.z_of_int rid, text)))
                    (take_frames h))
          | None -> ()
        end
        else if prover_fd = [ fd ] then begin
          match !prover with
          | Some (pid, pfd, buf) -> (
              let chunk = Bytes.create 65536 in
              match Unix.read pfd chunk 0 65536 with
              | 0 | (exception _) -> finish_prover pid pfd buf
              | k -> Buffer.add_subbytes buf chunk 0 k)
          | None -> ()
        end
        else if List.mem fd !pending then begin
          pending := List.filter (fun x -> x <> fd) !pending;
          http fd
        end
        else
          match List.assoc_opt fd ws_fds with
          | Some c -> ( match Hashtbl.find_opt conns c with Some w -> ws_read st c w | None -> ())
          | None -> ())
      ready
  done
