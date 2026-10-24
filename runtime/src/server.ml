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

type state = {
  mutable program : Elab.program; (* changes only in dev mode, when the source does *)
  mutable db : db;
  mutable last_rid : int;
  mutable ticks : int;
  mutable written : int * int; (* facts deleted / inserted by the last tick *)
  mutable store : Storage.t option;
}

(* `ol run --dev`: the program runs before it is proved, so its properties
   are checked on every tick too (the ones about a fact's own columns). *)
let dev_mode = ref false

(* Writes the tick's state change; the response is only sent after this. *)
let persist st state' =
  match st.store with
  | Some s -> st.written <- Storage.write s ~old_state:st.db ~new_state:state' ~last_rid:st.last_rid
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

let vint n = VInt (Zint.z_of_int n)

let declared st name = List.mem_assoc name st.program.Elab.rels

let violations (p : Elab.program) (inputs : db) (state' : db) (out : db) : string list =
  let role_db name =
    match List.assoc_opt name p.Elab.rels with
    | Some { Elab.role = Ast.RState; _ } -> state'
    | _ -> out
  in
  let key_errs =
    List.filter_map
      (fun (name, ks) ->
        if key_check (role_db name) name ks then None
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
            else if List.exists (fun (t, kt) -> answers_check [ f ] (role_db t) src [ k ] t [ kt ]) targets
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
(* Called after every committed tick with the old and the new state: sends
   the changes to shared state to the connected clients (below). *)
let after_commit : (db -> db -> unit) ref = ref (fun _ _ -> ())

(* Called with the output facts of every committed tick: sends a port's
   facts to its handler (below). *)
let to_ports : (db -> unit) ref = ref (fun _ -> ())

let run_tick ?(what = "") st (inputs : db) : outcome =
  let record =
    if !dev_mode then begin
      let rid = match inputs with (_, VInt z :: _) :: _ -> Zint.int_of_z z | _ -> 0 in
      let r = { Devtools.n = st.ticks + 1; rid; what; inputs; before = st.db; result = "ok" } in
      Devtools.add r;
      Some r
    end
    else None
  in
  let failed msg = (match record with Some r -> r.Devtools.result <- msg | None -> ()); Failed msg in
  match tick (fuel ()) st.program.Elab.prog st.db inputs with
  | None -> failed "tick did not reach a fixpoint within the fuel bound"
  | Some (state', out) -> (
      match violations st.program inputs state' out with
      | _ :: _ as errs ->
          List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
          failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
      | [] -> (
          match persist st state' with
          | exception e when !Elab.sandbox ->
              (* a sandboxed server never drops a tick quietly: whether it did could
                 depend on what the program may not reveal *)
              Printf.printf "  storing the tick failed: %s; a sandboxed server stops rather than drop it\n%!"
                (Printexc.to_string e);
              exit 1
          | exception Storage.Error e ->
              Printf.printf "  storage failed: %s (tick rolled back)\n" e;
              failed "storage failed, so this tick was rolled back\n"
          | () ->
              let old = st.db in
              st.db <- state';
              st.ticks <- st.ticks + 1;
              !after_commit old state';
              !to_ports out;
              Committed out))

(* The output facts of one tick (their first column is the tick's id). *)
let mine rid out = List.filter (fun (_, vs) -> match vs with VInt z :: _ -> Zint.int_of_z z = rid | _ -> false) out

let stored_note st =
  let dels, adds = st.written in
  st.written <- (0, 0);
  if dels + adds > 0 then Printf.sprintf ", stored +%d -%d" adds dels else ""

let handle st (req : request) : int * (string * string) list * string =
  let t0 = Unix.gettimeofday () in
  let rid = next_rid st in
  let ctype = Option.value ~default:"" (List.assoc_opt "content-type" req.headers) in
  let inputs = event_inputs st (EvHttp (Zint.z_of_int rid, req.meth, req.target, ctype, req.body)) in
  let status, headers, body =
    match run_tick ~what:(req.meth ^ " " ^ req.target) st inputs with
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
  in
  Printf.printf "[tick %d] %s %s -> %d  (%d input facts, %d state facts%s, %.1f ms)\n%!" st.ticks
    req.meth req.target status (List.length inputs) (List.length st.db) (stored_note st)
    ((Unix.gettimeofday () -. t0) *. 1000.);
  (status, headers, body)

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

(* Message ticks are only logged when they store something or fail. *)
let ws_tick st ~what ~quiet rid ev =
  let t0 = Unix.gettimeofday () in
  let inputs = event_inputs st ev in
  let res = run_tick ~what st inputs in
  (match res with Committed out -> deliver st rid out | Failed _ -> ());
  let note = stored_note st in
  match res with
  | Failed msg -> Printf.printf "[tick %d] %s -> failed: %s\n%!" st.ticks what msg
  | Committed _ when note <> "" || not quiet ->
      Printf.printf "[tick %d] %s  (%d state facts%s, %.1f ms)\n%!" st.ticks what (List.length st.db) note
        ((Unix.gettimeofday () -. t0) *. 1000.)
  | Committed _ -> ()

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

let ws_open st fd key =
  write_all fd (Websocket.handshake_response key);
  let c = next_rid st in
  Hashtbl.replace conns c { fd; buf = ""; frag = Buffer.create 64; frag_op = 1; synced = false };
  ws_tick st ~what:(Printf.sprintf "ws #%d opened" c) ~quiet:false c (EvWsOpen (Zint.z_of_int c, Zint.z_of_int c));
  (* Shared state (Replica.v): every fact now, then the changes of each later
     tick (sent by [after_commit] to synced connections only). *)
  match Hashtbl.find_opt conns c with
  | Some w ->
      List.iter
        (fun (r, _) -> List.iter (send_ws c) (snapshot_texts (Lexer.intern r) (view_of st r c st.db)))
        st.program.Elab.shares;
      w.synced <- true
  | None -> ()

let install_sharing st =
  let open_rels, scoped_rels =
    List.partition (fun (r, _) -> not (List.mem_assoc r st.program.Elab.scopes)) st.program.Elab.shares
  in
  if st.program.Elab.shares <> [] then
    after_commit :=
      fun old_st new_st ->
        let texts = List.concat_map (fun (r, _) -> sync_texts (Lexer.intern r) old_st new_st) open_rels in
        Hashtbl.iter
          (fun c w ->
            if w.synced then begin
              List.iter (send_ws c) texts;
              (* each connection's view (Replica.scoped_correct) *)
              List.iter
                (fun (r, _) ->
                  List.iter (send_ws c)
                    (sync_texts (Lexer.intern r) (view_of st r c old_st) (view_of st r c new_st)))
                scoped_rels
            end)
          conns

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
    { program = p; db = add_facts db []; last_rid; ticks = 0; written = (0, 0); store }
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
        Storage.write_all store st.db ~last_rid;
        Printf.printf "created %s (%d state facts)\n" path (List.length st.db);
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
          st.db
  in
  let fresh_init = List.filter (fun (r, _) -> not (List.mem_assoc r old.Elab.rels)) p.Elab.init in
  let db = add_facts (kept @ fresh_init) [] in
  (match st.store with Some s when fresh_init <> [] -> ignore (Storage.write s ~old_state:(add_facts kept []) ~new_state:db ~last_rid:st.last_rid) | _ -> ());
  let bad = List.filter (fun f -> not (inv_check p.Elab.props db [ f ])) db in
  if bad <> [] then
    Printf.printf "dev: %d stored fact%s break the new properties, e.g. %s\n%!" (List.length bad)
      (if List.length bad = 1 then "" else "s") (Zint.show_fact (List.hd bad));
  st.program <- p;
  st.db <- db

let serve ?dev ?record ?(dir = ".") (p : Elab.program) ~port ~db_path ~import ~client =
  Gcconf.apply ();
  check_platform p;
  let st =
    try load_state p ~db_path ~import
    with Storage.Error e -> Printf.eprintf "%s\n" e; exit 1
  in
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  install_sharing st;
  start_ports st.program ~dir;
  to_ports := (fun out -> send_ports st.program out);
  (match record with
   | Some path ->
       Devtools.start_recording path st.db st.last_rid;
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
           | "/_ol/ticks" -> json (Devtools.summary st.program st.db)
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
                   let old = st.db in
                   persist st r.Devtools.before;
                   st.db <- r.Devtools.before;
                   !after_commit old st.db;
                   Printf.printf "dev: state restored to before tick %d (%d facts)\n%!" r.Devtools.n (List.length st.db);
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
              ws_open st fd key;
              if dev <> None && !dev_status <> "" then send_ws st.last_rid (dev_prefix ^ !dev_status)
          | None -> send fd 400 [] "missing Sec-WebSocket-Key\n"; Unix.close fd)
      | Some req ->
          let status, headers, body = handle st req in
          send fd status headers body;
          Unix.close fd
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
                Printf.printf "dev: reloaded (%d state facts kept)\n%!" (List.length st.db);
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
          let c, _ = Unix.accept sock in
          (try
             Unix.setsockopt_float c Unix.SO_RCVTIMEO 5.;
             Unix.setsockopt_float c Unix.SO_SNDTIMEO 5.
           with _ -> ());
          pending := c :: !pending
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
