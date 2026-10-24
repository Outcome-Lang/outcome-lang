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

let send fd status headers body =
  let hs =
    (("Content-Length", string_of_int (String.length body)) :: ("Connection", "close") :: headers)
    |> List.map (fun (k, v) -> k ^ ": " ^ v ^ "\r\n")
    |> String.concat ""
  in
  write_all fd (Printf.sprintf "HTTP/1.1 %d %s\r\n%s\r\n%s" status (reason status) hs body)

(* ---------- ticks ---------- *)

type state = {
  program : Elab.program;
  mutable db : db;
  mutable last_rid : int;
  mutable ticks : int;
  mutable written : int * int; (* facts deleted / inserted by the last tick *)
  store : Storage.t option;
}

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

let fuel = 100_000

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
  key_errs @ answer_errs

type outcome = Committed of db | Failed of string

(* The input facts of one event, as the verified core defines them
   ([Platform.inputs_of]); names are interned so that the evaluator's name
   comparisons hit the physical-equality fast path. *)
let event_inputs st ev =
  List.map (fun (r, vs) -> (Lexer.intern r, vs))
    (inputs_of st.program.Elab.prog.decls st.program.Elab.msgs_in ev)

(* One tick of the verified core: check the declared outcomes, store the state
   change, and only then make it current. *)
(* Called after every committed tick with the old and the new state: sends
   the changes to shared state to the connected clients (below). *)
let after_commit : (db -> db -> unit) ref = ref (fun _ _ -> ())

let run_tick st (inputs : db) : outcome =
  match tick fuel st.program.Elab.prog st.db inputs with
  | None -> Failed "tick did not reach a fixpoint within the fuel bound"
  | Some (state', out) -> (
      match violations st.program inputs state' out with
      | _ :: _ as errs ->
          List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
          Failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
      | [] -> (
          match persist st state' with
          | exception Storage.Error e ->
              Printf.printf "  storage failed: %s (tick rolled back)\n" e;
              Failed "storage failed, so this tick was rolled back\n"
          | () ->
              let old = st.db in
              st.db <- state';
              st.ticks <- st.ticks + 1;
              !after_commit old state';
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
    match run_tick st inputs with
    | Failed msg -> (500, [ ("Content-Type", "text/plain; charset=utf-8") ], msg)
    | Committed out -> (
        let mine = mine rid out in
        let responses =
          List.filter_map
            (fun (r, vs) ->
              match (r, vs) with
              | "response", [ _; VInt s; VStr ct; VStr b ] -> Some (Zint.int_of_z s, [ ("Content-Type", ct) ], b)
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
  let res = run_tick st inputs in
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

let serve (p : Elab.program) ~port ~db_path ~import ~client =
  Gcconf.apply ();
  check_platform p;
  let st =
    try load_state p ~db_path ~import
    with Storage.Error e -> Printf.eprintf "%s\n" e; exit 1
  in
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  install_sharing st;
  (* No connection survives a restart: a program can clear what it kept about
     them on boot(rid), the first tick after startup. *)
  if declared st "boot" then begin
    let rid = next_rid st in
    ws_tick st ~what:"boot" ~quiet:false rid (EvBoot (Zint.z_of_int rid))
  end;
  (* A served client program comes with ol.js, the verified core compiled to
     JavaScript (built next to this executable). The platform serves both;
     the program's rules never see these two requests. *)
  let assets =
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
        @ if Sys.file_exists dom then [ asset "/ol-dom.js" "text/javascript; charset=utf-8" (read dom) ] else []
  in
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (Unix.inet_addr_any, port));
  Unix.listen sock 64;
  Printf.printf "listening on http://localhost:%d\n%!" port;
  (* Accepted sockets wait here until their request arrives, so a browser's
     speculative idle connection never blocks the loop. *)
  let pending = ref [] in
  let http fd =
    try
      match read_request fd with
      | Some req when List.mem_assoc req.target assets ->
          let ctype, body, gz, etag = List.assoc req.target assets in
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
              ([ ("Content-Type", ctype); ("Cache-Control", "no-cache"); ("ETag", etag); ("Vary", "Accept-Encoding") ] @ extra)
              body;
          Unix.close fd
      | Some req
        when (declared st "ws_msg" || st.program.Elab.msgs_in <> [])
             && String.lowercase_ascii (Option.value ~default:"" (List.assoc_opt "upgrade" req.headers))
                = "websocket" -> (
          match List.assoc_opt "sec-websocket-key" req.headers with
          | Some key -> ws_open st fd key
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
  let clock = declared st "clock" in
  let next_clock = ref (Unix.gettimeofday () +. 1.) in
  while true do
    while not (Queue.is_empty closed) do ws_closed st (Queue.pop closed) done;
    if clock && Unix.gettimeofday () >= !next_clock then begin
      next_clock := Float.max (!next_clock +. 1.) (Unix.gettimeofday () +. 0.5);
      let rid = next_rid st in
      ws_tick st ~what:"clock" ~quiet:true rid (EvClock (Zint.z_of_int rid))
    end;
    let ws_fds = Hashtbl.fold (fun c w acc -> (w.fd, c) :: acc) conns [] in
    let fds = (sock :: !pending) @ List.map fst ws_fds in
    let timeout = if clock then Float.max 0. (!next_clock -. Unix.gettimeofday ()) else -1. in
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
