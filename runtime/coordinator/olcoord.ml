(* I/O adapter for the extracted delegation authority.

   SECURITY BOUNDARY: no authentication, authorization, grant reconstruction,
   accounting, retry handling, JSON/config decoding or response construction is
   implemented here. Those decisions, journal sequencing and replay checks are
   extracted from Delegation{,Protocol,Journal}.v and Coordination.v.

   This adapter remains trusted for faithful HTTP/SQLite I/O, time and entropy,
   and persist-before-publish ordering. It reuses the existing OL HTTP parser,
   sender, random source and storage primitives. It is not a proved socket or
   SQLite implementation. Only loopback service is supported. *)
module Exact = Z
open Delegation_core
module S = Olc.Storage
module H = Olc.Server

let die message = failwith ("olcoord: " ^ message)
let ztext z = Sqlite3.Data.TEXT (Exact.to_string z)
let text s = Sqlite3.Data.TEXT s

let get_text stmt column =
  match Sqlite3.column stmt column with
  | Sqlite3.Data.TEXT value -> value
  | _ -> die "journal column has the wrong SQLite type"

let statement db sql f =
  let st = Sqlite3.prepare db sql in
  Fun.protect ~finally:(fun () -> ignore (Sqlite3.finalize st)) (fun () -> f st)

let run db sql args =
  statement db sql (fun st -> S.run_stmt db st args "journal write")

let rows db sql args f =
  statement db sql (fun st ->
    List.iteri (fun i arg -> S.check db (Sqlite3.bind st (i + 1) arg) "journal bind") args;
    let rec loop () =
      match Sqlite3.step st with
      | Sqlite3.Rc.ROW -> f st; loop ()
      | Sqlite3.Rc.DONE -> ()
      | rc -> S.check db rc "journal read"
    in
    loop ())

let read_file path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let now () = Exact.of_int64 (Int64.of_float (Unix.gettimeofday ()))

let append db (e : journal_event) =
  run db
    "INSERT INTO coord_events(sequence, time, entropy, method, path, body, status, response) VALUES (?, ?, ?, ?, ?, ?, ?, ?)"
    [ztext e.je_sequence; ztext e.je_time; text e.je_entropy; text e.je_method;
     text e.je_path; text e.je_body; ztext e.je_status; text e.je_response];
  let row = Sqlite3.last_insert_rowid db in
  List.iteri (fun ordinal (name, value) ->
    run db "INSERT INTO coord_headers(event, ordinal, name, value) VALUES (?, ?, ?, ?)"
      [Sqlite3.Data.INT row; Sqlite3.Data.INT (Int64.of_int ordinal); text name; text value])
    e.je_headers

let replay db initial =
  let state = ref (journal_start initial) in
  rows db "SELECT rowid, sequence, time, entropy, method, path, body, status, response FROM coord_events ORDER BY rowid" []
    (fun st ->
      let row = Sqlite3.column st 0 in
      let headers = ref [] in
      rows db "SELECT name, value FROM coord_headers WHERE event = ? ORDER BY ordinal" [row]
        (fun hs -> headers := (get_text hs 0, get_text hs 1) :: !headers);
      let event = {
        je_sequence = Exact.of_string (get_text st 1);
        je_time = Exact.of_string (get_text st 2);
        je_entropy = get_text st 3;
        je_method = get_text st 4;
        je_path = get_text st 5;
        je_headers = List.rev !headers;
        je_body = get_text st 6;
        je_status = Exact.of_string (get_text st 7);
        je_response = get_text st 8;
      } in
      match journal_accept !state event with
      | Some next -> state := next
      | None -> die "journal rejected by the verified replay checker");
  !state

let initialize db config =
  (* Exclusive connection locking provides one authority for this database.
     No active-active or replicated-leader behavior is implied. *)
  S.exec db "PRAGMA journal_mode=DELETE";
  S.exec db "PRAGMA synchronous=FULL";
  S.exec db "PRAGMA foreign_keys=ON";
  S.exec db "PRAGMA locking_mode=EXCLUSIVE";
  S.exec db "BEGIN EXCLUSIVE";
  S.exec db "CREATE TABLE IF NOT EXISTS ol_meta(key TEXT PRIMARY KEY, value TEXT NOT NULL)";
  S.exec db "CREATE TABLE IF NOT EXISTS coord_events(sequence TEXT NOT NULL UNIQUE, time TEXT NOT NULL, entropy TEXT NOT NULL, method TEXT NOT NULL, path TEXT NOT NULL, body TEXT NOT NULL, status TEXT NOT NULL, response TEXT NOT NULL)";
  S.exec db "CREATE TABLE IF NOT EXISTS coord_headers(event INTEGER NOT NULL, ordinal INTEGER NOT NULL, name TEXT NOT NULL, value TEXT NOT NULL, PRIMARY KEY(event, ordinal))";
  let config_time =
    match S.meta_get db "coord_config", S.meta_get db "coord_genesis_time" with
    | None, None ->
        let at = now () in
        S.meta_set db "coord_config" config;
        S.meta_set db "coord_genesis_time" (Exact.to_string at);
        at
    | Some stored, Some at when journal_config_matches stored config -> Exact.of_string at
    | _ -> die "genesis differs from the durable journal or metadata is incomplete"
  in
  let initial = match protocol_init config_time config with
    | Some s -> s
    | None -> die "genesis rejected by the verified initializer"
  in
  let state = replay db initial in
  S.exec db "COMMIT";
  state

let receive fd =
  let input = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let deadline = Unix.gettimeofday () +. 10. in
  let rec read () =
    match H.parse_request (Buffer.contents input) with
    | `Req (request, _, _) -> Some request
    | `Bad (status, body) -> H.send fd status [("Content-Type", "text/plain")] body; None
    | `Need ->
        let remaining = deadline -. Unix.gettimeofday () in
        if remaining <= 0. then None
        else
          let ready, _, _ = Unix.select [fd] [] [] remaining in
          if ready = [] then None
          else
            let n = Unix.read fd chunk 0 (Bytes.length chunk) in
            if n = 0 then None
            else (Buffer.add_subbytes input chunk 0 n; read ())
  in
  read ()

let serve db state port =
  let socket = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt socket Unix.SO_REUSEADDR true;
  Unix.bind socket (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  Unix.listen socket 64;
  Printf.printf "olcoord listening on http://127.0.0.1:%d (one durable authority)\n%!" port;
  let state = ref state in
  while true do
    let fd, _ = Unix.accept socket in
    Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
      let request =
        try receive fd with Unix.Unix_error _ -> None
      in
      match request with
      | None -> ()
      | Some req ->
          let event, next = journal_prepare !state (now ())
            (H.random_hex ()) req.H.meth req.H.target req.H.headers req.H.body in
          (* A storage exception terminates the authority, with no success
             response or publication. Restart replays the committed prefix. *)
          S.exec db "BEGIN EXCLUSIVE";
          append db event;
          S.exec db "COMMIT";
          state := next;
          (try H.send fd (Exact.to_int event.je_status)
            (protocol_headers event.je_status)
            event.je_response
           with Unix.Unix_error _ -> ()))
  done

let () =
  let config = ref "" and database = ref "" and port = ref 8790 and check = ref false in
  Arg.parse
    [("--config", Arg.Set_string config, "FILE Operator genesis JSON (required)");
     ("--db", Arg.Set_string database, "FILE Durable journal (required for serving)");
     ("--port", Arg.Set_int port, "PORT Loopback port (default 8790)");
     ("--check", Arg.Set check, " Validate genesis and exit")]
    (fun _ -> raise (Arg.Bad "unexpected argument"))
    "olcoord --config genesis.json --db authority.sqlite [--port 8790]";
  try
    ignore (Unix.umask 0o077);
    Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
    if !config = "" then die "--config is required";
    let raw_config = read_file !config in
    if !check then begin
      match protocol_init (now ()) raw_config with
      | Some _ -> print_endline "genesis accepted by the verified initializer"
      | None -> die "genesis rejected by the verified initializer"
    end else begin
      if !database = "" then die "--db is required";
      if !port < 1 || !port > 65535 then die "invalid port";
      let db = Sqlite3.db_open !database in
      Fun.protect ~finally:(fun () -> ignore (Sqlite3.db_close db)) (fun () ->
        let state = initialize db raw_config in
        serve db state !port)
    end
  with exn ->
    (* Do not print request/config contents, credentials or tokens. *)
    let message = match exn with
      | Failure s -> s
      | _ -> "olcoord: I/O failure; no success response published"
    in
    prerr_endline message; exit 1
