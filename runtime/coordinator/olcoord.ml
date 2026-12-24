(* I/O adapter for the extracted delegation authority.

   SECURITY BOUNDARY: no authentication, authorization, grant reconstruction,
   accounting, retry handling, JSON/config decoding or response construction is
   implemented here. Those decisions, which requests are journaled, journal
   sequencing and replay checks are extracted from Delegation{,Protocol,Journal}.v
   and Coordination.v.

   This adapter remains trusted for faithful HTTP/SQLite I/O, time and entropy,
   and persist-before-publish ordering. It reuses the existing OL HTTP parser,
   sender, random source and storage primitives. It is not a proved socket or
   SQLite implementation. Only loopback service is supported.

   Resource limits enforced here (availability only, not security decisions):
   a request is at most [max_request] bytes and must arrive within
   [request_timeout] seconds; at most [max_conns] connections are open; reads
   are multiplexed, so a stalled client delays nobody else. *)
module Exact = Z
open Delegation_core
module S = Olc.Storage
module H = Olc.Server

let max_request = 65536 + 16384 (* head + body; commands are a few hundred bytes *)
let max_conns = 64
let request_timeout = 10.
let send_timeout = 5.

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

let seconds wall = Exact.of_int64 (Int64.of_float wall)

(* Seconds since boot, including suspend (CLOCK_BOOTTIME on Linux). It is never
   stepped, so it tells a wall-clock jump apart from elapsed time. *)
let uptime () = Olc.Ol_platform.boot_uptime ()

let boot_id () = Olc.Ol_platform.boot_id ()

(* The journal never lets time go backward, so a single request served while
   the wall clock is far ahead would expire every grant permanently. A forward
   step of more than [max_step] seconds beyond the elapsed boot time since the
   last served request is refused (503, nothing persisted) until the clock
   returns. Across a restart within the same boot the same comparison is made
   against the anchor persisted with the last write, and the coordinator does
   not start unless the operator passes --accept-clock. [max_step] = 0 turns
   the guard off; otherwise an unreadable boot clock fails closed. *)
type clock = { mutable wall : float; mutable boot : float; max_step : float }

let clock_reading c =
  let wall = Unix.gettimeofday () in
  if c.max_step <= 0. then (c.wall <- wall; Some wall)
  else match uptime () with
    | None -> None
    | Some boot ->
        let expected = c.wall +. (boot -. c.boot) in
        if wall <= expected +. c.max_step then begin
          (* Keep the anchor monotonic so a backward NTP step cannot later look like a forward jump. *)
          if wall >= c.wall then (c.wall <- wall; c.boot <- boot);
          Some wall
        end else None

let anchor_key = "coord_clock_anchor"

let anchor_text c =
  match boot_id () with
  | Some id -> Some (Printf.sprintf "%s %.3f %.3f" id c.wall c.boot)
  | None -> None

let save_anchor db c =
  match anchor_text c with Some a -> S.meta_set db anchor_key a | None -> ()

(* Refuse to start after a forward wall-clock jump since the last persisted
   request, when both readings come from the same boot. A reboot loses the
   boot clock, so the first reading after one is trusted (and reported). *)
let check_restart_clock db c accept =
  if c.max_step > 0. && not accept then
    match S.meta_get db anchor_key with
    | None -> ()
    | Some anchor ->
        (match String.split_on_char ' ' anchor, boot_id () with
         | [id; wall; boot], Some current when id = current ->
             let elapsed = c.boot -. float_of_string boot in
             let ahead = c.wall -. (float_of_string wall +. elapsed) in
             if ahead > c.max_step then
               die (Printf.sprintf
                 "the wall clock is %.0f s further ahead than the time elapsed since the last \
                  request; check the clock, or restart with --accept-clock to accept it" ahead)
         | [_; _; _], Some _ ->
             prerr_endline "olcoord: rebooted since the last request; the wall clock was not checked"
         | [_; _; _], None ->
             prerr_endline "olcoord: boot id unavailable on this OS; restart clock jump check skipped"
         | _ -> die "the persisted clock anchor is malformed")

let floor_key = "coord_time_floor"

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

let replay db initial genesis_time =
  let state = ref (journal_start initial genesis_time) in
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
        let at = seconds (Unix.gettimeofday ()) in
        S.meta_set db "coord_config" config;
        S.meta_set db "coord_genesis_time" (Exact.to_string at);
        at
    | Some stored, Some at when journal_config_matches stored config -> Exact.of_string at
    | _ -> die "genesis differs from the durable journal or metadata is incomplete"
  in
  let initial = match protocol_init_impl config_time config with
    | Some s -> s
    | None -> die "genesis rejected by the verified initializer"
  in
  let replayed = replay db initial config_time in
  (* Answers that needed no journal entry still raised the clock floor. *)
  let state = match S.meta_get db floor_key with
    | Some floor -> journal_raise_time replayed (Exact.of_string floor)
    | None -> replayed
  in
  S.exec db "COMMIT";
  state

let format_response status headers body =
  let headers = List.filter (fun (_, v) -> H.header_safe v) headers in
  let b = Buffer.create (256 + String.length body) in
  Buffer.add_string b "HTTP/1.1 ";
  Buffer.add_string b (string_of_int status);
  Buffer.add_char b ' ';
  Buffer.add_string b (H.reason status);
  Buffer.add_string b "\r\nContent-Length: ";
  Buffer.add_string b (string_of_int (String.length body));
  Buffer.add_string b "\r\nConnection: close\r\n";
  List.iter (fun (k, v) ->
    Buffer.add_string b k; Buffer.add_string b ": "; Buffer.add_string b v; Buffer.add_string b "\r\n") headers;
  Buffer.add_string b "\r\n";
  Buffer.add_string b body;
  Buffer.contents b

(* One complete request: decide (extracted), persist if the extracted journal
   policy says so, then publish the successor and reply. A storage exception
   terminates the authority with no reply; restart replays the committed prefix. *)
let handle db clock state floor (req : H.request) =
  match clock_reading clock with
  | None ->
      prerr_endline "olcoord: the wall clock jumped forward; refusing requests until it returns or the coordinator restarts";
      (503, [("Content-Type", "text/plain"); ("Cache-Control", "no-store")],
       "the coordinator's clock jumped forward; an operator must check it\n")
  | Some wall ->
      let (recorded, next), (status, response) =
        journal_handle !state (seconds wall) (H.random_hex ())
          req.H.meth req.H.target req.H.headers req.H.body
      in
      (match recorded with
       | Some event ->
           S.exec db "BEGIN EXCLUSIVE";
           append db event;
           save_anchor db clock;
           S.exec db "COMMIT";
           floor := event.je_time
       | None when Exact.gt next.js_time !floor ->
           (* At most one small write per second: time is whole seconds. *)
           S.exec db "BEGIN EXCLUSIVE";
           S.meta_set db floor_key (Exact.to_string next.js_time);
           save_anchor db clock;
           S.exec db "COMMIT";
           floor := next.js_time
       | None -> ());
      state := next;
      (Exact.to_int status, protocol_headers status, response)

type conn = {
  fd : Unix.file_descr;
  tls : Olc.Ol_tls.conn option;
  mutable tls_ready : bool;
  input : Buffer.t;
  mutable output : string option;
  mutable offset : int;
  mutable deadline : float;
}

let serve ?tls_ctx ~bind db state port clock =
  let addr = Olc.Ol_platform.resolve_bind_addr bind in
  if not (Olc.Ol_platform.is_loopback_addr addr) then
    die "olcoord binds loopback addresses only (e.g. 127.0.0.1 or ::1)";
  let socket = Olc.Ol_platform.listen_socket ~host:bind ~port () in
  let scheme = if tls_ctx <> None then "https" else "http" in
  Printf.printf "olcoord listening on %s://%s (one durable authority)\n%!"
    scheme (Olc.Ol_platform.format_host_port bind port);
  Olc.Ol_platform.install_shutdown_handlers ();
  let state = ref state and floor = ref state.js_time in
  let conns = ref [] and chunk = Bytes.create 4096 in
  let close c =
    conns := List.filter (fun x -> x.fd != c.fd) !conns;
    try Unix.close c.fd with Unix.Unix_error _ -> ()
  in
  let append_wire c s =
    if s <> "" then
      c.output <- Some (match c.output with None -> s | Some prev -> prev ^ s)
  in
  let flush c =
    match c.output with
    | None -> ()
    | Some s ->
        let len = String.length s in
        let rec go () =
          if c.offset >= len then (
            c.output <- None;
            c.offset <- 0;
            if c.tls_ready || c.tls = None then close c)
          else
            match Unix.single_write_substring c.fd s c.offset (len - c.offset) with
            | 0 -> close c
            | n -> c.offset <- c.offset + n; go ()
            | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()
            | exception Unix.Unix_error _ -> close c
        in
        go ()
  in
  let queue_reply c status headers body =
    let plain = format_response status headers body in
    let encrypted =
      match c.tls with
      | None -> Some plain
      | Some tc -> (
          try
            let enc = Olc.Ol_tls.encrypt tc plain in
            Olc.Ol_tls.shutdown tc;
            Some (enc ^ Olc.Ol_tls.take_out tc)
          with Failure _ -> None)
    in
    match encrypted with
    | None -> close c
    | Some wire ->
        c.output <- Some wire;
        c.offset <- 0;
        c.deadline <- Unix.gettimeofday () +. send_timeout;
        flush c
  in
  let accept () =
    match Unix.accept ~cloexec:true socket with
    | exception Unix.Unix_error _ -> () (* EAGAIN, ECONNABORTED, EMFILE...: keep serving *)
    | fd, _ ->
        if List.length !conns >= max_conns then (try Unix.close fd with Unix.Unix_error _ -> ())
        else begin
          (try Unix.set_nonblock fd with Unix.Unix_error _ -> ());
          (try Unix.setsockopt fd Unix.TCP_NODELAY true with Unix.Unix_error _ -> ());
          let tls = Option.map Olc.Ol_tls.create_conn tls_ctx in
          conns := { fd; tls; tls_ready = (tls = None); input = Buffer.create 1024; output = None; offset = 0;
                     deadline = Unix.gettimeofday () +. request_timeout } :: !conns
        end
  in
  let json_err msg =
    let b = Buffer.create (String.length msg + 32) in
    Buffer.add_string b "{\"ok\":false,\"error\":\"";
    String.iter (fun ch -> match ch with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' | '\r' -> ()
      | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c) (String.trim msg);
    Buffer.add_string b "\"}\n";
    Buffer.contents b
  in
  let process_input c =
    if Buffer.length c.input > max_request then
      queue_reply c 413 [("Content-Type", "application/json")] (json_err "the request is too large")
    else
      match H.parse_request (Buffer.contents c.input) with
      | `Need -> ()
      | `Bad (status, body) -> queue_reply c status [("Content-Type", "application/json")] (json_err body)
      | `Req (_, _, used) when used <> Buffer.length c.input ->
          queue_reply c 400 [("Content-Type", "application/json")] (json_err "one bounded request per connection")
      | `Req (req, _, _) ->
          let status, headers, body = handle db clock state floor req in
          queue_reply c status headers body
  in
  let read c =
    match Unix.read c.fd chunk 0 (Bytes.length chunk) with
    | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()
    | exception Unix.Unix_error _ -> close c
    | 0 -> close c
    | n -> (
        match c.tls with
        | None ->
            Buffer.add_subbytes c.input chunk 0 n;
            process_input c
        | Some tc -> (
            try
              Olc.Ol_tls.feed tc chunk 0 n;
              if not c.tls_ready then begin
                match Olc.Ol_tls.handshake tc with
                | `Done ->
                    c.tls_ready <- true;
                    append_wire c (Olc.Ol_tls.take_out tc)
                | `Want_io ->
                    append_wire c (Olc.Ol_tls.take_out tc);
                    flush c
              end;
              if c.tls_ready then begin
                let rec drain_plain () =
                  match Olc.Ol_tls.read tc 16384 with
                  | Olc.Ol_tls.Data s -> Buffer.add_string c.input s; drain_plain ()
                  | Olc.Ol_tls.Want_io -> ()
                  | Olc.Ol_tls.Eof -> ()
                in
                drain_plain ();
                append_wire c (Olc.Ol_tls.take_out tc);
                if Buffer.length c.input > 0 then process_input c else flush c
              end
            with Failure _ -> close c))
  in
  let running = ref true in
  while !running do
    if Olc.Ol_platform.shutdown_requested () then running := false
    else begin
      let now = Unix.gettimeofday () in
      List.iter (fun c -> if c.deadline <= now then close c) !conns;
      let wait = Float.min 0.25 (List.fold_left (fun w c -> Float.min w (c.deadline -. now)) 1. !conns) in
      let readers = socket :: List.filter_map (fun c -> if c.output = None || not c.tls_ready then Some c.fd else None) !conns in
      let writers = List.filter_map (fun c -> if c.output <> None then Some c.fd else None) !conns in
      let r_ready, w_ready =
        try let r, w, _ = Unix.select readers writers [] (Float.max 0. wait) in (r, w)
        with Unix.Unix_error (Unix.EINTR, _, _) -> ([], [])
      in
      List.iter (fun fd ->
        if fd = socket then accept ()
        else match List.find_opt (fun c -> c.fd = fd) !conns with
          | Some c -> read c
          | None -> ()) r_ready;
      List.iter (fun fd ->
        match List.find_opt (fun c -> c.fd = fd) !conns with
        | Some c -> flush c
        | None -> ()) w_ready
    end
  done;
  (try Unix.close socket with _ -> ());
  let drain_until = Unix.gettimeofday () +. 2.0 in
  while !conns <> [] && Unix.gettimeofday () < drain_until do
    let writers = List.filter_map (fun c -> if c.output <> None then Some c.fd else None) !conns in
    if writers = [] then List.iter close !conns
    else
      let _, w_ready, _ =
        try Unix.select [] writers [] 0.1 with Unix.Unix_error _ -> ([], [], [])
      in
      List.iter (fun fd -> match List.find_opt (fun c -> c.fd = fd) !conns with Some c -> flush c | None -> ()) w_ready
  done;
  List.iter close !conns;
  Printf.printf "olcoord stopped cleanly\n%!"

let () =
  let config = ref "" and database = ref "" and port = ref 8790 and bind = ref "127.0.0.1"
  and tls_cert = ref "" and tls_key = ref ""
  and check = ref false and max_step = ref 300 and accept_clock = ref false in
  Arg.parse
    [("--version", Arg.Unit (fun () -> Printf.printf "olcoord %s\n" Olart.version; exit 0), " Print version and exit");
     ("-V", Arg.Unit (fun () -> Printf.printf "olcoord %s\n" Olart.version; exit 0), " Print version and exit");
     ("--config", Arg.Set_string config, "FILE Operator genesis JSON (required)");
     ("--db", Arg.Set_string database, "FILE Durable journal (required for serving)");
     ("--bind", Arg.Set_string bind, "HOST Loopback bind address (default 127.0.0.1; e.g. ::1)");
     ("--port", Arg.Set_int port, "PORT Loopback port (default 8790)");
     ("--tls-cert", Arg.Set_string tls_cert, "FILE TLS certificate chain PEM (enables HTTPS)");
     ("--tls-key", Arg.Set_string tls_key, "FILE TLS private key PEM (required with --tls-cert)");
     ("--max-clock-step", Arg.Set_int max_step,
      "SECONDS Refuse requests after a larger forward wall-clock jump (default 300; 0 disables)");
     ("--accept-clock", Arg.Set accept_clock,
      " Start even though the wall clock jumped forward since the last request");
     ("--check", Arg.Set check, " Validate genesis and exit")]
    (fun _ -> raise (Arg.Bad "unexpected argument"))
    "olcoord --config genesis.json --db authority.sqlite [--bind 127.0.0.1] [--port 8790] [--tls-cert FILE --tls-key FILE]";
  try
    if not Sys.win32 then ignore (Unix.umask 0o077);
    Olc.Ol_platform.ignore_sigpipe ();
    if !config = "" then die "--config is required";
    let raw_config = read_file !config in
    if !check then begin
      match protocol_init (seconds (Unix.gettimeofday ())) raw_config with
      | Some _ -> print_endline "genesis accepted by the verified initializer"
      | None -> die "genesis rejected by the verified initializer"
    end else begin
      if !database = "" then die "--db is required";
      if !port < 1 || !port > 65535 then die "invalid port";
      if !max_step < 0 then die "invalid --max-clock-step";
      let tls_ctx =
        match !tls_cert, !tls_key with
        | "", "" -> None
        | c, k when c <> "" && k <> "" -> Some (Olc.Ol_tls.create_ctx ~cert:c ~key:k)
        | _ -> die "--tls-cert and --tls-key must be given together"
      in
      let max_step = float_of_int !max_step in
      let boot = match uptime () with
        | Some b -> b
        | None when max_step <= 0. -> 0.
        | None -> die "no boot clock available to check the wall clock against; pass --max-clock-step 0 to run unguarded"
      in
      let clock = { wall = Unix.gettimeofday (); boot; max_step } in
      let db = Sqlite3.db_open !database in
      Fun.protect ~finally:(fun () -> ignore (Sqlite3.db_close db)) (fun () ->
        let state = initialize db raw_config in
        check_restart_clock db clock !accept_clock;
        serve ?tls_ctx ~bind:!bind db state !port clock)
    end
  with exn ->
    (* Do not print request/config contents, credentials or tokens. *)
    let message = match exn with
      | Failure s -> s
      | _ -> "olcoord: I/O failure; no success response published"
    in
    prerr_endline message; exit 1
