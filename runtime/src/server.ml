(* The web platform.

   Each HTTP request, and each WebSocket event, becomes one tick of the
   verified core: the platform turns it into input facts, calls the extracted
   [tick], and turns the output facts back into a response or messages.
   Declared outcomes ([key], [answers]) are checked on every tick with the
   extracted, verified checkers; if one fails, the tick is rolled back (an
   HTTP client gets a 500 that says which outcome broke). *)

open Oc_core

(* Waiting on many descriptors (ol_ioset.c, epoll): a descriptor's interest
   (1 readable, 2 writable) is set when it changes, and a wait returns only
   the ready ones. What changes a descriptor's interest [touch]es it, and the
   main loop sets the touched ones before it waits; once a second it sets
   every descriptor's again, so a change the bookkeeping missed costs at most
   a second. *)
module Io = struct
  type t
  external create : unit -> t = "ol_ioset_create"
  external set_ : t -> Unix.file_descr -> int -> int -> unit = "ol_ioset_set"
  external wait_ : t -> int -> int -> int array = "ol_ioset_wait"

  let ep = lazy (create ())
  let cur : (Unix.file_descr, int) Hashtbl.t = Hashtbl.create 64
  let dirty : (Unix.file_descr, unit) Hashtbl.t = Hashtbl.create 64
  let fd_to_tok : (Unix.file_descr, int) Hashtbl.t = Hashtbl.create 64
  let tok_to_fd : (int, Unix.file_descr) Hashtbl.t = Hashtbl.create 64
  let next_tok = ref 1

  let token_of fd =
    if not Sys.win32 then (Obj.magic fd : int)
    else
      match Hashtbl.find_opt fd_to_tok fd with
      | Some t -> t
      | None ->
          let t = !next_tok in
          incr next_tok;
          Hashtbl.replace fd_to_tok fd t;
          Hashtbl.replace tok_to_fd t fd;
          t

  let touch fd = Hashtbl.replace dirty fd ()

  let set ?(force = false) fd want =
    let old = Option.value ~default:0 (Hashtbl.find_opt cur fd) in
    if force || old <> want then begin
      let tok = token_of fd in
      set_ (Lazy.force ep) fd tok want;
      if want = 0 then Hashtbl.remove cur fd else Hashtbl.replace cur fd want
    end

  (* before closing [fd]: the kernel drops it from the set, and so must [cur],
     since the number comes back as another descriptor *)
  let forget fd =
    let tok_opt =
      if not Sys.win32 then Some (Obj.magic fd : int)
      else Hashtbl.find_opt fd_to_tok fd
    in
    Option.iter (fun tok -> try set_ (Lazy.force ep) fd tok 0 with _ -> ()) tok_opt;
    Hashtbl.remove cur fd;
    Hashtbl.remove dirty fd;
    if Sys.win32 then
      Option.iter (fun tok -> Hashtbl.remove fd_to_tok fd; Hashtbl.remove tok_to_fd tok) tok_opt

  (* the ready descriptors; iterate directly without intermediate list allocation *)
  let iter_wait ~max timeout_ms f =
    let a = wait_ (Lazy.force ep) max timeout_ms in
    let n = Array.length a / 2 in
    for i = 0 to n - 1 do
      let tok = Array.unsafe_get a (2 * i) in
      let flags = Array.unsafe_get a ((2 * i) + 1) in
      if not Sys.win32 then
        f (Obj.magic tok : Unix.file_descr) flags
      else
        match Hashtbl.find_opt tok_to_fd tok with
        | Some fd -> f fd flags
        | None -> ()
    done

  let wait ~max timeout_ms : (Unix.file_descr * int) list =
    let acc = ref [] in
    iter_wait ~max timeout_ms (fun fd flags -> acc := (fd, flags) :: !acc);
    List.rev !acc
end

(* ---------- what the server is doing: metrics and logs ----------

   With ol run --metrics, GET /_ol/metrics answers, to clients on this
   machine only, the server's counters in Prometheus's text format: ticks by
   kind and outcome, how long they took (a histogram), replies by status
   class, commits and the time they took, ticks run again or brought up to
   date, open connections, the state's size. OL_LOG=json writes one JSON
   object per tick instead of a line of text. *)
module Metrics = struct
  let enabled = ref false
  let log_mode = Sys.getenv_opt "OL_LOG"
  let json = log_mode = Some "json"
  let log_off = log_mode = Some "none" || log_mode = Some "quiet"
  let log_buffered = log_mode = Some "buffered"
  let started = Unix.gettimeofday ()
  let buckets = [| 0.5; 1.; 2.; 5.; 10.; 25.; 50.; 100.; 250.; 500.; 1000. |]
  let hist = Array.make (Array.length buckets + 1) 0
  let ms_sum = ref 0.
  let ticks : (string * string, int) Hashtbl.t = Hashtbl.create 8 (* kind, outcome *)
  let replies : (string, int) Hashtbl.t = Hashtbl.create 8 (* status class *)
  let commits = ref 0
  let commit_secs = ref 0.

  let bump t k = Hashtbl.replace t k (1 + Option.value ~default:0 (Hashtbl.find_opt t k))

  let tick ~kind ~ok ms =
    bump ticks (kind, if ok then "committed" else "failed");
    ms_sum := !ms_sum +. ms;
    let rec slot i = if i >= Array.length buckets || ms <= buckets.(i) then i else slot (i + 1) in
    let i = slot 0 in
    hist.(i) <- hist.(i) + 1

  let reply status = bump replies (Printf.sprintf "%dxx" (status / 100))

  let commit secs =
    incr commits;
    commit_secs := !commit_secs +. secs

  let esc s =
    let b = Buffer.create (String.length s + 2) in
    String.iter
      (function
        | '"' -> Buffer.add_string b "\\\""
        | '\\' -> Buffer.add_string b "\\\\"
        | '\n' -> Buffer.add_string b "\\n"
        | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
        | c -> Buffer.add_char b c)
      s;
    Buffer.contents b

  (* What a client sent (a request's target, a message's text) in a line of
     the log: no control character of either kind (a C1 one is C2 80 to C2 9F
     in UTF-8), so it cannot start a line of its own nor drive the operator's
     terminal. *)
  let plain s =
    let n = String.length s and utf8 = text_ok (VStr s) in
    let high i = i < n && s.[i] >= '\x80' && s.[i] <= '\x9f' in
    let bad i =
      let c = Char.code s.[i] in
      c < 32 || c = 127
      || (c >= 128 && ((not utf8) || (s.[i] = '\xc2' && high (i + 1)) || (i > 0 && s.[i - 1] = '\xc2' && high i)))
    in
    let rec any i = i < n && (bad i || any (i + 1)) in
    if not (any 0) then s
    else begin
      let b = Buffer.create (n + 32) in
      String.iteri (fun i c -> if bad i then Printf.bprintf b "\\x%02x" (Char.code c) else Buffer.add_char b c) s;
      Buffer.contents b
    end

  (* the same for a message of several lines, on one *)
  let one_line s = plain (String.map (function '\n' -> ' ' | c -> c) (String.trim s))

  (* the start of a long text, cut between two characters *)
  let short s =
    if String.length s <= 60 then s
    else
      let rec cut i = if i > 56 && Char.code s.[i] land 0xC0 = 0x80 then cut (i - 1) else i in
      String.sub s 0 (cut 60) ^ "..."

  (* one tick, as the log has it *)
  let log ~n ~kind ~what ?status ~ms ~facts ~stored ?failed () =
    if log_off && failed = None then ()
    else if json then begin
      Printf.printf "{\"tick\":%d,\"kind\":\"%s\",\"what\":\"%s\",%s\"ms\":%.3f,\"state_facts\":%d,\"stored\":\"%s\"%s}\n" n kind
        (esc what)
        (match status with Some s -> Printf.sprintf "\"status\":%d," s | None -> "")
        ms facts (esc stored)
        (match failed with Some m -> Printf.sprintf ",\"failed\":\"%s\"" (esc m) | None -> "");
      if not log_buffered then flush stdout
    end
    else begin
      let what = plain what in
      (match failed with
       | Some m -> Printf.printf "[tick %d] %s -> failed: %s\n" n what (one_line m)
       | None ->
           Printf.printf "[tick %d] %s%s  (%d state facts%s, %.1f ms)\n" n what
             (match status with Some s -> Printf.sprintf " -> %d" s | None -> "")
             facts stored ms);
      if not log_buffered || failed <> None then flush stdout
    end

  let render ~gauges =
    let b = Buffer.create 2048 in
    let line fmt = Printf.bprintf b (fmt ^^ "\n") in
    line "# TYPE ol_ticks_total counter";
    Hashtbl.iter (fun (k, o) n -> line "ol_ticks_total{kind=\"%s\",outcome=\"%s\"} %d" k o n) ticks;
    line "# TYPE ol_tick_ms histogram";
    let acc = ref 0 in
    Array.iteri
      (fun i le ->
        acc := !acc + hist.(i);
        line "ol_tick_ms_bucket{le=\"%g\"} %d" le !acc)
      buckets;
    acc := !acc + hist.(Array.length buckets);
    line "ol_tick_ms_bucket{le=\"+Inf\"} %d" !acc;
    line "ol_tick_ms_sum %.3f" !ms_sum;
    line "ol_tick_ms_count %d" !acc;
    line "# TYPE ol_replies_total counter";
    Hashtbl.iter (fun c n -> line "ol_replies_total{status=\"%s\"} %d" c n) replies;
    line "# TYPE ol_commits_total counter";
    line "ol_commits_total %d" !commits;
    line "# TYPE ol_commit_seconds_total counter";
    line "ol_commit_seconds_total %.6f" !commit_secs;
    List.iter (fun (name, typ, v) -> line "# TYPE %s %s" name typ; line "%s %g" name v) gauges;
    line "# TYPE ol_uptime_seconds gauge";
    line "ol_uptime_seconds %.1f" (Unix.gettimeofday () -. started);
    Buffer.contents b
end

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
    ("page_response", (ROutput, [ TyInt; TyInt ]), "page_response(rid: int, status: int)");
    ("header", (RInput, [ TyInt; TyStr; TyStr ]), "header(rid: int, name: str, value: str)");
    ("cookie", (RInput, [ TyInt; TyStr; TyStr ]), "cookie(rid: int, name: str, value: str)");
    ("response_header", (ROutput, [ TyInt; TyStr; TyStr ]), "response_header(rid: int, name: str, value: str)");
    ("random", (RInput, [ TyInt; TyStr ]), "random(rid: int, hex: str)");
    ("time", (RInput, [ TyInt; TyInt ]), "time(rid: int, ms: int)");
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
          (* an output's str column may be html: the platform sends it as text *)
          let as_str t = if role = Ast.ROutput && t = Ast.TyHtml then Ast.TyStr else t in
          if ri.Elab.role <> role || List.map (fun (_, t) -> as_str t) ri.Elab.cols <> tys then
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

let find_sub ?(from = 0) s sub =
  let n = String.length s and m = String.length sub in
  if m = 0 then Some from
  else if from < 0 || from + m > n then None
  else
    let c0 = String.unsafe_get sub 0 in
    let rec matches i j =
      if j >= m then true
      else if String.unsafe_get s (i + j) = String.unsafe_get sub j then matches i (j + 1)
      else false
    in
    let rec go i =
      if i + m > n then None
      else
        match String.index_from_opt s i c0 with
        | None -> None
        | Some k when k + m > n -> None
        | Some k -> if matches k 1 then Some k else go (k + 1)
    in
    go from

let is_token_char = function
  | '!' | '#' | '$' | '%' | '&' | '\'' | '*' | '+' | '-' | '.' | '^' | '_' | '`' | '|' | '~'
  | '0'..'9' | 'A'..'Z' | 'a'..'z' -> true
  | _ -> false

(* Strict RFC 9110 non-negative ASCII decimal Content-Length parser. *)
let parse_content_length v =
  let s = String.trim v in
  let n = String.length s in
  if n = 0 then None
  else
    let rec go i acc =
      if i >= n then Some acc
      else
        let c = String.unsafe_get s i in
        if c < '0' || c > '9' then None
        else
          let d = Char.code c - 48 in
          if acc > (max_int - d) / 10 then None
          else go (i + 1) (acc * 10 + d)
    in
    go 0 0

let max_head = 65536

let max_body = match Option.bind (Sys.getenv_opt "OL_MAX_BODY") int_of_string_opt with Some n when n >= 0 -> n | _ -> 8 lsl 20

(* Each connection is a descriptor, and a process has only so many
   (ulimit -n). Some are kept for the database, the port handlers and files,
   so that what fails at the limit is a new connection and not a tick. *)
let max_conns =
  let asked = match Option.bind (Sys.getenv_opt "OL_MAX_CONNS") int_of_string_opt with Some n when n > 0 -> n | _ -> 10000 in
  let limit = Ol_platform.fd_limit () in
  max 1 (min asked (limit - min 64 (limit / 4)))

(* 0: no limit. Behind a proxy every client has the proxy's address. *)
let max_conns_per_addr =
  match Option.bind (Sys.getenv_opt "OL_MAX_CONNS_PER_ADDR") int_of_string_opt with Some n when n > 0 -> n | _ -> 0

let max_total_inbuf =
  match Option.bind (Sys.getenv_opt "OL_MAX_TOTAL_INBUF") int_of_string_opt with Some n when n > 0 -> n | _ -> 256 lsl 20

(* Output that waits for its descriptor to take it: the main loop never
   blocks in a write, so one reader that has stopped reading (a client, a
   port's handler) holds up nobody else. [flush] writes what the descriptor
   takes now and raises Unix_error if it is broken. *)
module Outq = struct
  type t = { q : string Queue.t; mutable off : int (* of the first, already written *); mutable bytes : int }

  let create () = { q = Queue.create (); off = 0; bytes = 0 }
  let add t s = if s <> "" then (Queue.add s t.q; t.bytes <- t.bytes + String.length s)
  let clear t = Queue.clear t.q; t.off <- 0; t.bytes <- 0
  let pending t = t.bytes
  let is_empty t = t.bytes = 0
  let length t = Queue.length t.q
  let to_list t = List.of_seq (Queue.to_seq t.q)

  (* without what is already partly written: another reader could not tell
     where the next string starts *)
  let restart t =
    if t.off > 0 then begin
      let s = Queue.pop t.q in
      t.bytes <- t.bytes - (String.length s - t.off);
      t.off <- 0
    end

  let rec flush t fd =
    match Queue.peek_opt t.q with
    | None -> ()
    | Some s -> (
        let n = String.length s - t.off in
        let rec write n =
          match Unix.single_write_substring fd s t.off n with
          (* a pipe on Windows takes a write whole or not at all *)
          | 0 when n > 64 -> write (n / 2)
          | k -> k
        in
        match write n with
        | 0 -> ()
        | k ->
            t.bytes <- t.bytes - k;
            if k = n then (ignore (Queue.pop t.q); t.off <- 0) else t.off <- t.off + k;
            flush t fd
        | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ())
end

(* Split strict CRLF-delimited lines from [s] (rejects bare LF or stray CR). *)
let split_crlf s =
  let n = String.length s in
  let rec go start acc =
    if start > n then Some (List.rev acc)
    else
      match String.index_from_opt s start '\r' with
      | None ->
          let tail = String.sub s start (n - start) in
          if String.contains tail '\n' then None else Some (List.rev (tail :: acc))
      | Some r ->
          if r + 1 >= n || String.unsafe_get s (r + 1) <> '\n' then None
          else
            let line = String.sub s start (r - start) in
            if String.contains line '\n' then None
            else go (r + 2) (line :: acc)
  in
  go 0 []

(* Parse headers strictly per RFC 9112 §5.1 (no whitespace before ':', token names only,
   no malformed lines missing ':'). *)
let parse_headers_strict lines =
  let rec go acc = function
    | [] -> Some (List.rev acc)
    | l :: rest ->
        (match String.index_opt l ':' with
         | None -> None
         | Some 0 -> None
         | Some j ->
             let raw_name = String.sub l 0 j in
             if not (String.for_all is_token_char raw_name) then None
             else
               let name = String.lowercase_ascii raw_name in
               let value = String.trim (String.sub l (j + 1) (String.length l - j - 1)) in
               go ((name, value) :: acc) rest)
  in
  go [] lines

(* A request at the start of [s]: the request and how many bytes it took,
   [`Need] if more must come, or an error status to answer and close with. *)
let parse_request (s : string) : [ `Need | `Bad of int * string | `Req of request * string * int ] =
  match find_sub s "\r\n\r\n" with
  | None -> if String.length s > max_head then `Bad (431, "the request's head is too large\n") else `Need
  | Some i when i > max_head -> `Bad (431, "the request's head is too large\n")
  | Some i -> (
      let head = String.sub s 0 i in
      let framed meth target version rest =
        match parse_headers_strict rest with
        | None -> `Bad (400, "bad header\n")
        | Some headers ->
            (* Reject Transfer-Encoding unconditionally (prevents TE.CL smuggling). *)
            if List.mem_assoc "transfer-encoding" headers then
              `Bad (400, "Transfer-Encoding is not supported; send a Content-Length\n")
            else
              let values k = List.filter_map (fun (h, v) -> if h = k then Some v else None) headers in
              match values "content-length", values "host" with
              | _ :: _ :: _, _ -> `Bad (400, "duplicate Content-Length\n")
              (* a server in front of this one may have routed the request by the other *)
              | _, _ :: _ :: _ -> `Bad (400, "duplicate Host\n")
              | cl_values, _ -> (
                  let len = match cl_values with [ v ] -> parse_content_length v | _ -> Some 0 in
                  match len with
                  | None -> `Bad (400, "bad Content-Length\n")
                  | Some n when n > max_body -> `Bad (413, Printf.sprintf "the body is larger than %d bytes\n" max_body)
                  | Some n ->
                      if String.length s < i + 4 + n then `Need
                      else `Req ({ meth; target; headers; body = String.sub s (i + 4) n }, version, i + 4 + n))
      in
      match split_crlf head with
      | None | Some [] -> `Bad (400, "bad request\n")
      | Some (first :: rest) -> (
          match String.split_on_char ' ' first with
          | [ meth; target; version ]
            when meth <> "" && target <> "" && String.for_all is_token_char meth
                 && (version = "HTTP/1.1" || version = "HTTP/1.0") -> framed meth target version rest
          | [ meth; target ] when meth <> "" && target <> "" && String.for_all is_token_char meth ->
              framed meth target "HTTP/1.0" rest
          | _ -> `Bad (400, "bad request\n")))

let read_request fd : request option =
  let buf = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let rec loop () =
    match parse_request (Buffer.contents buf) with
    | `Req (req, _, _) -> Some req
    | `Bad _ -> None
    | `Need ->
        if Buffer.length buf > max_head + max_body then None
        else
          let k = Unix.read fd chunk 0 4096 in
          if k = 0 then None else (Buffer.add_subbytes buf chunk 0 k; loop ())
  in
  loop ()

(* Whether a connection stays open after this request's reply: HTTP/1.1
   unless it says close; HTTP/1.0 only if it asks to. *)
let keeps_alive (req : request) (first_line_version : string) =
  let c = String.lowercase_ascii (Option.value ~default:"" (List.assoc_opt "connection" req.headers)) in
  if first_line_version = "HTTP/1.0" then c = "keep-alive" else c <> "close"

type hconn = {
  hfd : Unix.file_descr;
  tls : Ol_tls.conn option;
  mutable tls_ready : bool;
  inb : Buffer.t; (* bytes read that are not a request yet *)
  mutable need_total : int; (* >0 once headers parsed and waiting for full body *)
  outq : Outq.t; (* reply bytes not written yet (encrypted if tls <> None) *)
  mutable keep : bool; (* stay open once the reply is written *)
  mutable head : bool; (* the request being answered is a HEAD: its reply has no body *)
  mutable eof : bool; (* the client has sent all it will (it may still be reading) *)
  mutable phase : [ `Reading | `Busy | `Writing ];
  mutable since : float; (* when the phase began (or the first byte of a request came) *)
  local : bool; (* the client is on this machine (loopback) *)
}

let hconns : (Unix.file_descr, hconn) Hashtbl.t = Hashtbl.create 64
let total_inbuf = ref 0

(* whose each connection is ([Ol_platform.addr_key]), and how many each has:
   HTTP connections and the WebSockets they became *)
let peers : (Unix.file_descr, string) Hashtbl.t = Hashtbl.create 64
let peer_conns : (string, int) Hashtbl.t = Hashtbl.create 64
let conns_of who = Option.value ~default:0 (Hashtbl.find_opt peer_conns who)

let peer_drop fd =
  match Hashtbl.find_opt peers fd with
  | None -> ()
  | Some who ->
      Hashtbl.remove peers fd;
      if conns_of who <= 1 then Hashtbl.remove peer_conns who else Hashtbl.replace peer_conns who (conns_of who - 1)

let peer_add fd who =
  peer_drop fd;
  Hashtbl.replace peers fd who;
  Hashtbl.replace peer_conns who (conns_of who + 1)

let hconn_close (h : hconn) =
  total_inbuf := max 0 (!total_inbuf - Buffer.length h.inb);
  Buffer.reset h.inb;
  Hashtbl.remove hconns h.hfd;
  Io.forget h.hfd;
  peer_drop h.hfd;
  try Unix.close h.hfd with _ -> ()

(* At the limit, connections that wait for their client (between requests,
   in the middle of one, or for some time to take a reply) make room for a
   new one: the oldest of the address that has the most of them. So a client
   that opens many and says nothing loses its own, and does not keep the
   others out. Finding them reads every connection, so some go at once, and it
   may take a tenth of the server's time, with up to 50 ms saved for a burst;
   past that a new connection is refused. *)
let room_time = ref 0.05 and room_since = ref 0.

let make_room () =
  let t0 = Unix.gettimeofday () in
  room_time := Float.min 0.05 (!room_time +. (0.1 *. Float.max 0. (t0 -. !room_since)));
  room_since := t0;
  !room_time > 0.
  && begin
       let count = Hashtbl.create 64 in
       let of_who who = Option.value ~default:0 (Hashtbl.find_opt count who) in
       let waiting =
         Hashtbl.fold
           (fun fd h acc ->
             if h.phase = `Reading || (h.phase = `Writing && t0 -. h.since > 5.) then begin
               let who = Option.value ~default:"" (Hashtbl.find_opt peers fd) in
               Hashtbl.replace count who (of_who who + 1);
               (who, h) :: acc
             end
             else acc)
           hconns []
       in
       let first =
         List.map (fun (who, h) -> (- of_who who, h.since, h)) waiting
         |> List.sort (fun (n, t, _) (n', t', _) -> compare (n, t) (n', t'))
       in
       let some = max 1 (List.length waiting / 32) in
       List.iteri (fun i (_, _, h) -> if i < some then hconn_close h) first;
       room_time := !room_time -. (Unix.gettimeofday () -. t0);
       waiting <> []
     end

let next_full_note = ref 0.
let note_full why =
  let now = Unix.gettimeofday () in
  if now >= !next_full_note then begin
    next_full_note := now +. 60.;
    Printf.printf "warning: %s; %d HTTP connections open: those that wait for their client are closed to make room\n%!" why (Hashtbl.length hconns)
  end

(* writes what the socket takes now; then, once the reply is out, the
   connection reads the next request or closes *)
let hconn_flush (h : hconn) =
  match Outq.flush h.outq h.hfd with
  | exception Unix.Unix_error _ -> hconn_close h
  | () ->
      Io.touch h.hfd;
      if Outq.is_empty h.outq && h.phase = `Writing then
        (* a client that has sent all it will has no more requests once those
           in its buffer are answered *)
        if h.keep && not (h.eof && Buffer.length h.inb = 0) then (h.phase <- `Reading; h.since <- Unix.gettimeofday ())
        else hconn_close h

let reason = function
  | 200 -> "OK" | 201 -> "Created" | 204 -> "No Content" | 303 -> "See Other" | 304 -> "Not Modified"
  | 400 -> "Bad Request" | 403 -> "Forbidden" | 404 -> "Not Found" | 405 -> "Method Not Allowed"
  | 408 -> "Request Timeout" | 411 -> "Length Required" | 413 -> "Content Too Large"
  | 421 -> "Misdirected Request" | 431 -> "Request Header Fields Too Large"
  | 500 -> "Internal Server Error" | 503 -> "Service Unavailable" | _ -> "Status"

let write_all fd s =
  let b = Bytes.unsafe_of_string s in
  let len = Bytes.length b in
  let rec go off = if off < len then go (off + Unix.write fd b off (len - off)) in
  go 0

(* In a sandbox (ol run --sandbox) the program may be untrusted: its pages
   may only load from, connect to and submit to this server (the browser
   enforces it), so the network sees only the program's [to net] requests.
   The only scripts are the platform's (ol.js, ol-dom.js): a program serves
   none ([script_type]), inline ones do not run, and nosniff keeps a script
   tag from running anything else. The sandbox directive stops popups, and a
   page in a frame from navigating the one around it. No directive stops a
   page that navigates itself, by a meta refresh, or a connection opened
   ahead of a link: such markup is refused ([Markup.check]). What stays is a
   link the visitor follows, wherever it leads and whatever its URL holds. *)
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

(* Browser Origin is a serialized HTTP(S) origin, not an arbitrary URL.
   A native client may omit it; multiple origins or hosts are ambiguous. *)
let header_values name headers = List.filter_map (fun (n, v) -> if n = name then Some v else None) headers

let websocket_origin_ok headers =
  match header_values "origin" headers, header_values "host" headers with
  | [], _ -> true
  | [ o ], [ h ] ->
      let o = String.lowercase_ascii o and h = String.lowercase_ascii (String.trim h) in
      h <> "" && header_safe o && header_safe h
      && not (String.exists (fun c -> List.mem c [ '/'; '\\'; '?'; '#'; '@'; ' ' ]) h)
      && (o = "http://" ^ h || o = "https://" ^ h)
  | _ -> false

(* A request that may change something, from a page of this site or from no
   page at all. A form on any other site can post here with the visitor's
   cookies, so by default such a request is refused before the program sees
   it. Browsers say where a request comes from in Sec-Fetch-Site (over https,
   and to this machine), which holds behind a proxy that sends another Host,
   and in Origin, which is this server's own or another's. Clients that are
   no browsers send neither. *)
let own_site (meth : string) headers =
  List.mem meth [ "GET"; "HEAD"; "OPTIONS" ]
  ||
  match header_values "sec-fetch-site" headers with
  | [ s ] -> List.mem (String.lowercase_ascii (String.trim s)) [ "same-origin"; "none" ]
  | _ :: _ -> false
  | [] -> websocket_origin_ok headers

(* read when a request comes: ol run --allow-cross-origin-post sets it *)
let cross_origin_post_allowed () = Sys.getenv_opt "OL_ALLOW_CROSS_ORIGIN_POST" = Some "1"

(* The names this server goes by (OL_HOSTS, separated by commas), if the
   operator says: a request for any other is refused. Without them, a name
   someone else controls can be pointed at this server's address, and pages
   of that name then read it from a visitor's browser as their own. *)
let host_names =
  lazy
    (List.filter (( <> ) "")
       (List.map (fun s -> String.lowercase_ascii (String.trim s))
          (String.split_on_char ',' (Option.value ~default:"" (Sys.getenv_opt "OL_HOSTS")))))

let without_port h =
  match String.rindex_opt h ':' with
  | Some i when not (String.contains_from h i ']') -> String.sub h 0 i
  | _ -> h

let host_of headers = Option.map (fun h -> String.lowercase_ascii (String.trim h)) (List.nth_opt (header_values "host" headers) 0)
let host_named h = List.mem h (Lazy.force host_names) || List.mem (without_port h) (Lazy.force host_names)

let host_ok headers =
  Lazy.force host_names = [] || match host_of headers with Some h -> host_named h | None -> false

(* A request for the operator's own pages (--dev, --metrics): from a program
   on this machine ([local], its address), under a name of this machine or
   one of OL_HOSTS, not passed on by a proxy, whose clients may be anywhere,
   and not from another site's page. *)
let operator_request ~local headers =
  let this_machine h =
    let n = without_port h in
    n = "localhost" || String.ends_with ~suffix:".localhost" n || n = "[::1]"
    || (String.starts_with ~prefix:"127." n && String.for_all (function '0' .. '9' | '.' -> true | _ -> false) n)
  in
  local
  && (match host_of headers with Some h -> this_machine h || host_named h | None -> true)
  && not (List.exists (fun (k, _) -> List.mem k [ "forwarded"; "via"; "x-real-ip" ] || String.starts_with ~prefix:"x-forwarded-" k) headers)
  && websocket_origin_ok headers

(* A sandboxed program's reply as a browser takes it: the type to send it
   with, or why it is not sent. A type is TYPE/SUBTYPE and parameters, since
   browsers differ in what they make of anything else; a page is UTF-8, said
   so, since in another encoding (UTF-7, UTF-16) its text could be markup
   this has not read ([Markup.check]). *)
let sandbox_type ctype body : (string, string) result =
  let essence = String.lowercase_ascii (String.trim (List.hd (String.split_on_char ';' ctype))) in
  let token s =
    s <> ""
    && String.for_all (function 'a' .. 'z' | '0' .. '9' | '!' | '#' | '$' | '&' | '^' | '_' | '.' | '+' | '-' -> true | _ -> false) s
  in
  let ends suffix = String.ends_with ~suffix essence in
  match String.split_on_char '/' essence with
  | [ t; sub ] when token t && token sub && not (String.contains ctype ',') ->
      let xml = ends "/xml" || ends "+xml" || ends "/xsl" in
      if script_type ctype then Error "a sandboxed program serves no scripts\n"
      else if t = "multipart" || t = "message" then Error "a sandboxed program's reply is one document (not multipart)\n"
      else if not (essence = "text/html" || xml) then Ok ctype
      else if not (text_ok (VStr body)) then Error "a sandboxed program's page is UTF-8 text\n"
      else (
        match Markup.check ~xml ~local_url body with
        | Ok () -> Ok (essence ^ "; charset=utf-8")
        | Error what -> Error (Printf.sprintf "a sandboxed program's page may not have %s\n" what))
  | _ -> Error (Printf.sprintf "%S is not a content type\n" ctype)

let send fd status headers body =
  (* the platform's own headers first, and no value that could start another *)
  let headers = List.filter (fun (_, v) -> header_safe v) headers in
  let headers =
    (* a reply is what its type says, never what a browser guesses from it *)
    ("X-Content-Type-Options", "nosniff")
    ::
    (if !Elab.sandbox then
       (* same-origin rather than no-referrer, with which a browser says
          "Origin: null" in a page's own form posts too ([own_site]) *)
       [ ("Content-Security-Policy", sandbox_csp); ("Referrer-Policy", "same-origin"); ("X-DNS-Prefetch-Control", "off") ] @ headers
     else headers)
  in
  let conn = Hashtbl.find_opt hconns fd in
  (* an error reply closes the connection: what follows it in the stream may
     not be a request *)
  (match conn with Some h when status >= 400 && status <> 404 && status <> 405 -> h.keep <- false | _ -> ());
  let keep = match conn with Some h -> h.keep | None -> false in
  (* a 204 or a 304 has no body, nor a length (RFC 9110): on a kept
     connection what followed its headers would be read as the next reply *)
  let bodyless = status = 204 || status = 304 in
  let body_len = String.length body in
  (* a HEAD's reply is the GET's headers, its length too, and no body *)
  let body = if bodyless then "" else match conn with Some { head = true; _ } -> "" | _ -> body in
  let b = Buffer.create (256 + String.length body) in
  Buffer.add_string b "HTTP/1.1 ";
  Buffer.add_string b (string_of_int status);
  Buffer.add_char b ' ';
  Buffer.add_string b (reason status);
  if not bodyless then begin
    Buffer.add_string b "\r\nContent-Length: ";
    Buffer.add_string b (string_of_int body_len)
  end;
  Buffer.add_string b "\r\nConnection: ";
  Buffer.add_string b (if keep then "keep-alive" else "close");
  Buffer.add_string b "\r\n";
  List.iter (fun (k, v) -> Buffer.add_string b k; Buffer.add_string b ": "; Buffer.add_string b v; Buffer.add_string b "\r\n") headers;
  Buffer.add_string b "\r\n";
  Buffer.add_string b body;
  let bytes = Buffer.contents b in
  match conn with
  | Some h -> (
      match h.tls with
      | None -> Outq.add h.outq bytes; Io.touch fd
      | Some tc -> (
          match Ol_tls.encrypt tc bytes with
          | wire -> Outq.add h.outq wire; Io.touch fd
          | exception Failure _ -> hconn_close h))
  | None -> write_all fd bytes

(* Done with a request on [fd]: its queued reply goes out, then the
   connection reads the next request or closes. A connection that is not one
   of [hconns] just closes. *)
let release fd =
  match Hashtbl.find_opt hconns fd with
  | Some h ->
      h.phase <- `Writing;
      h.since <- Unix.gettimeofday ();
      hconn_flush h
  | None -> ( try Unix.close fd with _ -> ())

(* ---------- ticks ---------- *)

(* The current state, with what the server carries from one tick to the
   next: a [Carried.cst] (what incremental ticks carry, and each viewer
   relation's facts both ways), abstract outside this module, so that it is
   only ever built by the three functions [Carried.cst_built] covers; and
   each committed change as a [Carried.cstep], built only by [cst_tick] and
   [cst_set], so always right ([Carried.step_built_ok]: its facts added and
   removed are the difference of its two states).

   With generated code (OL_GEN, and a compiled module registered for the
   program: [GirServer]), the carried state is a [GirServer.gst]: a [cst]
   and the generated code's carried tables. Ticks run through the
   generated code when it can, else through [cst_tick]; either way the
   step is [tick]'s and right ([GirServer.gst_tick_spec],
   [GirServer.gstep_built_ok]). Code that updates the tables in place
   ([genh_checked]) changes them under the state a tick started from
   ([GirServer.gst_tick_frame]: only the tick's new state holds them
   after); so a state hands its tables to at most one tick ([owns],
   below), and a state that ticked again (its tick was rolled back, or a
   group commit put it back) reloads them from its facts, proved the same
   ([GirServer.gst_tick_spec] holds whatever the caller says of [own]).
   TRUSTED (docs/archive/research/codegen.md): [owns] is true only while no
   in-place tick has been given the state's tables. *)
module Cur : sig
  type t
  type step
  val make : ?ids:bool -> ?gen:gkind option -> int -> prog -> rel list -> (rel * int list) list -> db -> t
    (* [gst_new]: [cst_new], with the viewer relations and keys, and the code ([KH]: in place) *)
  val set : t -> db -> step (* [cst_set]: any new state *)
  val tick : ?compiled_only:bool -> t -> db -> (step * db) option (* the step and outputs; compiled_only forbids evaluator fallback *)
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
  val fast : t -> db -> bool (* [CostIncr.fast_path]: the tick is incremental *)
  val gen : t -> gkind option (* the generated code it ticks through ([KH]: in place, [KM]: skipping strata) *)
  val gen_ticks : int ref (* ticks the generated code ran (no fallback) *)
  val gen_reloads : int ref (* in-place ticks from a state that no longer owned its tables *)
  val same : t -> t -> bool
end = struct
  type t = { g : gst; mutable owns : bool (* its tables were given to no in-place tick *) }
  type step = { gs : gstep0; old : t; nw : t }
  let wrap g = { g; owns = true }
  let make ?(ids = !Ol_budget.ids_on) ?(gen = None) f p vs keys s = wrap (gst_new_config ids (Secondary_config.rows ()) f p vs keys s gen)
  let set t s = let gs = gst_set t.g s in { gs; old = t; nw = wrap gs.gp_new }
  let gen_ticks = ref 0
  let gen_reloads = ref 0
  let tick ?(compiled_only = false) t inputs =
    let own = t.owns in
    (* KHS, KW, KD, KK, KA: the Wasm module updates its tables in place, as KH's do *)
    (match t.g.gs_mode with
     | Some (_, (KH | KHS | KW | KD | KK | KA | KAK)) -> if not own then incr gen_reloads; t.owns <- false
     | _ -> ());
    let result = if compiled_only then
      Gir_hook.with_compiled_only (fun () -> gst_tick_compiled t.g own inputs)
      else gst_tick t.g own inputs in
    match result with
    | Some (gs, out) ->
        if gs.gp_new.gs_tabs <> None then incr gen_ticks;
        Some ({ gs; old = t; nw = wrap gs.gp_new }, out)
    | None -> None
  let prev s = s.old
  let next s = s.nw
  let adds s = s.gs.gp_step.sp_adds
  let dels s = s.gs.gp_step.sp_dels
  let share opens scs cs s =
    let texts, per = share_step opens scs (List.map Zint.z_of_int cs) s.gs.gp_step in
    (texts, List.map (fun (c, ts) -> (Zint.int_of_z c, ts)) per)
  let snap t r sc conn = snap_step t.g.gs_c r sc (Zint.z_of_int conn)
  let rows t = cst_rows t.g.gs_c
  let key_ok s = key_step s.gs.gp_step
  let answers s = answers_rows s.gs.gp_step.sp_new
  let db t = cst_db t.g.gs_c
  let prog t = cst_prog t.g.gs_c
  let fuel t = cst_fuel t.g.gs_c
  let carried t = cst_carried t.g.gs_c
  let fast t inputs = fast_path t.g.gs_c.cs_ist inputs
  let gen t = Option.map snd t.g.gs_mode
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

(* The generated code to run [p]'s ticks through at fuel [f], if any: with
   OL_GEN set, the carried-state code a linked module was printed from
   ([GirGen.genh_checked], in place; [GirSkip.genm], skipping strata whose
   relations did not change; [GirGen.genc]), the first of OL_GEN_KIND's
   letters (h, m, c, w; default hmc) that one was printed for. 'w' is
   [genh_checked]'s code ([KH], in place) as the Wasm backend compiled it
   (runtime/wasmrt/girwasm.ml registers its load, step and dump with
   Gir_hook, as a printed module does), so [GirServer.gst_tick_spec] and the
   [owns] rule are the same as for 'h'. With OL_WASM_SKIP=1 (opt-in) 'w'
   is [GirOrder.genwo]'s code ([GirSkipW.genw] on the program with its rule
   bodies in static order and equality indexes, [KW]: strata skipped when
   what they read did not change, every carried value a table); its module
   is the proved composition's when that compiles the program
   (girwasm.ml's [prepare_skip]: [GirWasmEndToEndW.wasm_compile_w] at
   [ord_prog p], whose step theorem still takes #257's prefix provenance as
   a hypothesis), else genwo's code at the mixed library (unproved; `ol
   run` prints which). Which code runs
   only decides speed outside a sandbox ([GirServer.gst_tick_spec]). Sandboxes
   select KH unconditionally and require a successful compiled-only tick. *)
let gen_choice : (prog * int * gkind option) option ref = ref None

(* OL_WASM_SKIP=1: the Wasm backend compiles [GirSkipW.genw]'s code (KW);
   OL_WASM_SKIP=proved: the same, but only the proved composition's module
   (runtime/wasmrt/girwasm.ml's [skip_strict]: where it does not compile the
   program, nothing is registered and ticks run on the interpreter) *)
let wasm_skip = (match Sys.getenv_opt "OL_WASM_SKIP" with Some ("1" | "proved") -> true | _ -> false)
                && Sys.getenv_opt "OL_WASM_LIB" <> Some "proved"

(* OL_WASM_DELTA=1 (with OL_WASM_SKIP=1): the Wasm backend compiles
   [GirDeltaOrder.gendo]'s code (KD; runtime/wasmrt/girwasm.ml's delta_on), each
   delta state carried as a base and two overlays *)
let wasm_delta = wasm_skip && Sys.getenv_opt "OL_WASM_DELTA" = Some "1"

(* With OL_WASM_DELTA=1, unless OL_WASM_PAGE=0: [GirDeltaPage.gendko]'s code
   (KK; girwasm.ml's page_on): gendo's, with a kept ordered list for each
   page of a collected list ([GirDeltaPageTick.gendko_tick_spec]); gendo's
   (KD) when gendko does not cover the program *)
let wasm_page = wasm_delta && Sys.getenv_opt "OL_WASM_PAGE" <> Some "0"

(* With OL_WASM_DELTA=1, unless OL_WASM_AGG=0: [GirDeltaAgg.gendak]'s code
   (KAK, or KA without page lists; girwasm.ml's agg_on): gendko's (kept
   page lists), or gendo's when
   gendko does not cover the program, with the served aggregates kept in
   stores, when the program has an aggregate it serves
   ([GirDeltaAgg.saggs]). If the aggregate generator declines, try KK
   with pages enabled, then KD. *)
let wasm_agg = wasm_delta && Sys.getenv_opt "OL_WASM_AGG" <> Some "0"

(* false: no generated code, whatever is linked (for tests) *)
let gen_on = ref true

(* true when executing a verified certified Wasm artifact (`ol run --cert`),
   selecting KHS (`genh_st_checked`) and compiled-only dispatch. *)
let certified_mode = ref false

let gen_mode f (p : prog) : gkind option =
  if !certified_mode then Some KHS else
  if !Elab.sandbox then Some KH else
  if not !gen_on then None else
  match !gen_choice with
  | Some (q, g, m) when q == p && g = f -> m
  | _ ->
      let has k = Gir_hook.find Gir_hook.Step (Obj.repr k.gk_step) <> None in
      let m =
        if not Gir_hook.wasm_wanted then None
        else
          let candidate =
            if wasm_delta then
              (match (if wasm_agg && saggs p <> [] then gmode f p (if wasm_page then KAK else KA) else None) with
               | Some mode -> Some mode
               | None ->
                 match (if wasm_page then gendko f p else None) with
                 | Some k -> Some (k, KK)
                 | None -> Option.map (fun k -> (k, KD)) (gendo f p))
            else if wasm_skip then Option.map (fun k -> (k, KW)) (genwo f p)
            else Option.map (fun k -> (k, KH)) (genh_checked f p)
          in
          match candidate with
          | Some (k, kd) when has k -> Some kd
          | _ -> None
      in
      gen_choice := Some (p, f, m);
      m

(* a carried state for [db] *)
let new_cur f (p : Elab.program) db = Cur.make ~gen:(gen_mode f p.Elab.prog) f p.Elab.prog (viewers p) (state_keys p) db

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
  | Some s ->
      let c0 = Unix.gettimeofday () in
      st.written <- Storage.write_delta s ~dels:(Cur.dels sp) ~adds:(Cur.adds sp) ~last_rid:st.last_rid;
      (* a commit of its own (group commits are counted by Server.in_group) *)
      if (not !Storage.in_group) && st.written <> (0, 0) then Metrics.commit (Unix.gettimeofday () -. c0)
  | None -> st.written <- (0, 0)

(* Tick ids must be unique forever (programs name new entities by them), so
   they count up, from where the stored state left off. They are not the time
   (Platform.ev_time is): a burst of ticks does not move time forward, and an
   id does not say when what it names was made. *)
let next_rid st =
  let rid = st.last_rid + 1 in
  st.last_rid <- rid;
  Option.iter (fun s -> Storage.reserve s rid) st.store;
  rid

(* Where a new state's ids start: the clock when the state was made, in
   milliseconds, so they never meet the small ids a program's init facts use
   for their own entities. After that they count up by one. *)
let first_rid () = int_of_float (Unix.gettimeofday () *. 1000.)

(* The time of an event: the clock, in milliseconds (time(rid, ms)). *)
let now_ms () = int_of_float (Unix.gettimeofday () *. 1000.)
let now_z () = Zint.z_of_int (now_ms ())

(* Rounds a stratum may take before the tick fails. Every tick of a checked
   program finishes (Termination.tick_terminates); in a sandbox a tick must
   never fail for want of fuel, since whether it fails could depend on what the
   program may not reveal, so it gets as much as it needs. *)
let fuel_override : int option ref = ref None
let fuel () =
  match !fuel_override with
  | Some f -> f
  | None -> if !Elab.sandbox then max_int else 100_000

(* A sandboxed server limits each tick's inputs (how many facts) and its
   state (how many facts), the size of every value in them, and the
   magnitude of every integer in their integer columns. When it
   starts, it computes from those limits a bound on what a tick costs
   (CostCheck: [sandbox_symbols], checked by [sandbox_ok]; the bound
   [sandbox_W]) and refuses to run if that is more than [tick_limit]. Ticks
   then run on the ordinary incremental evaluator: per tick, the inputs are
   checked ([inputs_okb]), the tick must take the incremental path
   ([fast_path]), and what it commits is checked ([commit_okb]);
   [CostCheck.sandbox_tick]: such a tick costs at most the bound, and leaves
   a state the next tick's bound again holds for. The limits are set by
   [ol run --sandbox] ([sandbox_limits]); width and name are unused (the
   analysis takes them from the program). *)
type limits = { in_facts : int; st_facts : int; width : int; vsize : int; int_max : int; name : int }

let limits : limits option ref = ref None

(* the sandbox's plan, its symbols, and its bound *)
type sbox = {
  sb_cp : cplan;
  sb_keys : (rel * int list) list;
  sb_lims : ((rel * int) * int) list;
  sb_caps : (rel * int) list;
  sb_sg : int -> Big_int_Z.big_int;
  sb_w : Big_int_Z.big_int;
}

let sbox : sbox option ref = ref None

(* the program's caps ([limit r n.]), as the bound takes them *)
let caps_of (p : Elab.program) = List.map (fun (r, n) -> (Lexer.intern r, n)) p.Elab.caps

(* the state's quota: [n], or less when every state relation has a cap (the
   caps' sum: the state can hold no more) *)
let state_quota (p : Elab.program) n =
  let states = List.filter_map (fun (r, (ri : Elab.rel_info)) -> if ri.Elab.role = Ast.RState then Some r else None) p.Elab.rels in
  if states <> [] && List.for_all (fun r -> List.mem_assoc r p.Elab.caps) states then
    List.fold_left (fun a r -> let k = List.assoc r p.Elab.caps in if k >= n - a then n else a + k) 0 states
  else n

(* The column limits the bound may use: column [k] of a state relation whose
   proved property says [len(x) <= n] (or [== n], [< n]) of its [k]-th variable, at the top of
   its conjunctions, as a limit on the value's size. Like the keys, they are
   checked on what each tick commits (CostCheck.commit_okb), so the bound
   does not rest on how they were found. *)
let column_limits (p : Elab.program) : ((rel * int) * int) list =
  let rec conj = function EBin (OAnd, a, b) -> conj a @ conj b | e -> [ e ] in
  let rec guards = function PfAnd (a, b) -> guards a @ guards b | PfGuard e -> conj e | _ -> [] in
  (* Bound.v: vsize (VStr s) = 1 + String.length s. Do not allocate a
     string whose length is an untrusted source-level constant. *)
  let size_of_len n = n + 1 in
  List.sort_uniq compare
    (List.concat_map
       (fun (r, (pr : prop)) ->
         if not (is_state p r) then []
         else
           List.filter_map
             (function
               | EBin ((OLe | OEq), EUn (OStrLen, EVar x), EConst (VInt z, _))
               | EBin (OEq, EConst (VInt z, _), EUn (OStrLen, EVar x))
                 when Big_int_Z.is_int_big_int z && Big_int_Z.sign_big_int z >= 0
                      && Big_int_Z.lt_big_int z (Big_int_Z.big_int_of_int max_int) -> (
                   match List.find_index (( = ) x) pr.pvars0 with
                   | Some k -> Some ((Lexer.intern r, k), size_of_len (Big_int_Z.int_of_big_int z))
                   | None -> None)
               | EBin (OLt, EUn (OStrLen, EVar x), EConst (VInt z, _))
                 when Big_int_Z.is_int_big_int z && Big_int_Z.sign_big_int z > 0 -> (
                   match List.find_index (( = ) x) pr.pvars0 with
                   | Some k -> Some ((Lexer.intern r, k), size_of_len (Big_int_Z.int_of_big_int z - 1))
                   | None -> None)
               | _ -> None)
             (guards pr.pbody))
       p.Elab.props)

(* what [ol run --sandbox] asks for; the width and name come from the
   program's declarations *)
let sandbox_limits : limits option ref = ref (Some { in_facts = 256; st_facts = 10_000; width = 0; vsize = 65_536; int_max = max_int; name = 0 })

(* [--tick-limit]: the largest tick bound a sandbox accepts *)
let tick_limit = ref 1_000_000_000_000

(* [--strict-bounds]: require explicit state caps, state string bounds,
   keyed joins, guarded string parses, and proved Wasm RAM/instruction budgets *)
let strict_bounds = ref false

(* [--wasm-instr-limit]: optional cap on proved Wasm instructions / tick *)
let wasm_instr_limit : Big_int_Z.big_int option ref = ref None

(* Pure, operator-owned admission data. Serialize values rather than closures.
   The artifact loader binds this plan to the exact compiler/program/limits.
   Runtime input, stored-state and commit checks still use this same plan. *)
type sandbox_data = {
  sd_keys : (rel * int list) list;
  sd_lims : ((rel * int) * int) list; sd_caps : (rel * int) list;
  sd_symbols : Big_int_Z.big_int array; sd_w : Big_int_Z.big_int;
}

let prepare_sandbox p l tick_limit =
  let refuse message = invalid_arg ("sandbox admission: " ^ message) in
  let started = Sys.time () in
  let mark label = if Sys.getenv_opt "OL_BOUND_PROFILE" = Some "1" then
    Printf.eprintf "sandbox analysis: %s (%.3fs CPU)\n%!" label (Sys.time () -. started) in
  (* The computation is Olart.Sandbox_budget.prepare, which the certificate
     verifier shares: a client's checked claim and this admission compute the
     same bound from the same program, keys, column limits and caps. *)
  let module B = Olart.Sandbox_budget in
  match B.prepare ~intern:Lexer.intern ~mark ~prog:p.Elab.prog ~props:p.Elab.props
          ~state_keys:(List.map (fun (r, ks) -> Lexer.intern r, ks) p.Elab.state_keys @ state_keys p)
          ~caps:(caps_of p)
          { B.in_facts = l.in_facts; st_facts = l.st_facts; vsize = l.vsize; int_max = l.int_max } with
  | Error message -> refuse message
  | Ok b ->
      if Big_int_Z.gt_big_int b.B.w (Big_int_Z.big_int_of_int tick_limit) then refuse "tick cost exceeds admission budget";
      (match !wasm_instr_limit with
       | Some lim when Big_int_Z.gt_big_int b.B.wasm_instrs lim ->
           refuse (Printf.sprintf "Wasm instruction budget %s exceeds --wasm-instr-limit %s"
             (Big_int_Z.string_of_big_int b.B.wasm_instrs) (Big_int_Z.string_of_big_int lim))
       | _ -> ());
      { sb_cp=b.B.cp; sb_keys=b.B.keys; sb_lims=b.B.lims; sb_caps=b.B.caps; sb_sg=b.B.sg; sb_w=b.B.w }

let save_sandbox b =
  {sd_keys=b.sb_keys; sd_lims=b.sb_lims; sd_caps=b.sb_caps;
   sd_symbols=Array.init (an_n b.sb_cp) b.sb_sg; sd_w=b.sb_w}

let restore_sandbox p b =
  (* The cheap execution plan contains native closures; reconstruct it from
     the admitted IR rather than serializing closures/code pointers. *)
  let cp = cplan_of p.Elab.prog in
  if Array.length b.sd_symbols <> an_n cp then invalid_arg "invalid admitted sandbox symbols";
  {sb_cp=cp; sb_keys=b.sd_keys; sb_lims=b.sd_lims; sb_caps=b.sd_caps;
   sb_sg=(fun i -> if i >= 0 && i < Array.length b.sd_symbols then b.sd_symbols.(i) else Big_int_Z.zero_big_int);
   sb_w=b.sd_w}

let fmt_bytes (z : Big_int_Z.big_int) : string =
  let b = Big_int_Z.float_of_big_int z in
  if b < 1024. then Printf.sprintf "%s B" (Big_int_Z.string_of_big_int z)
  else if b < 1048576. then Printf.sprintf "%.1f KiB (%s B)" (b /. 1024.) (Big_int_Z.string_of_big_int z)
  else Printf.sprintf "%.2f MiB (%s B)" (b /. 1048576.) (Big_int_Z.string_of_big_int z)

(* Static rule discipline diagnostics run on the post-reordered program
   ([GirOrder.ord_prog]): catches unkeyed Cartesian products between
   multi-fact relations and unguarded wide-string [int(s)] / [s == show(..)]
   coercions, returning actionable diagnostics with exact source lines. *)
let rule_bound_diagnostics (p : Elab.program) (cp : cplan) (lims : ((rel * int) * int) list)
    (sg : int -> Big_int_Z.big_int) (l : limits) : string list * string list =
  let ev b = bevalN sg b in
  let e x = Printf.sprintf "%.2g" (Big_int_Z.float_of_big_int x) in
  let one = Big_int_Z.unit_big_int in
  let line_of (r : rule) =
    match List.find_opt (fun ((r0 : rule), _) ->
      r0.head = r.head && r0.rwhen = r.rwhen && r0.head_args = r.head_args && List.length r0.body = List.length r.body)
      p.Elab.rules_at with
    | Some (_, pos) -> Printf.sprintf "line %d (rule %s)" pos.Ast.line r.head
    | None -> Printf.sprintf "rule %s" r.head
  in
  let is_short_str_guard = function
    | EBin ((OLe | OEq), EUn (OStrLen, EVar v), EConst (VInt z, _))
    | EBin (OEq, EConst (VInt z, _), EUn (OStrLen, EVar v))
      when Big_int_Z.is_int_big_int z && Big_int_Z.int_of_big_int z <= 64 -> Some v
    | EBin (OLt, EUn (OStrLen, EVar v), EConst (VInt z, _))
      when Big_int_Z.is_int_big_int z && Big_int_Z.int_of_big_int z <= 65 -> Some v
    | _ -> None
  in
  let rec guard_vars = function
    | EBin (OAnd, a, b) -> guard_vars a @ guard_vars b
    | e -> Option.to_list (is_short_str_guard e)
  in
  let ordered = ord_prog p.Elab.prog in
  let all_rules = List.concat ordered.strata @ ordered.next_rules in
  let cartesian = ref [] and coercions = ref [] in
  let add rref msg = if not (List.mem msg !rref) then rref := msg :: !rref in
  List.iter
    (fun (r : rule) ->
      let loc = line_of r in
      let bound = ref [] and short_str = ref [] and seen_multi = ref [] in
      let mark_bound v = if not (List.mem v !bound) then bound := v :: !bound in
      let mark_short v = if not (List.mem v !short_str) then short_str := v :: !short_str in
      let rec scan_expr = function
        | EUn (OParseInt, EVar v) when l.vsize > 64 && not (List.mem v !short_str) ->
            add coercions (Printf.sprintf
              "%s: unguarded `int(%s)` on wide string (up to %d bytes); add guard `len(%s) <= 20` before `int(%s)` to cut parse cost"
              loc v l.vsize v v)
        | EBin (OEq, EVar v, EUn (OShow, _)) | EBin (OEq, EUn (OShow, _), EVar v)
          when l.vsize > 64 && not (List.mem v !short_str) ->
            add coercions (Printf.sprintf
              "%s: comparing wide string `%s` (up to %d bytes) against `show(...)`; guard `len(%s) <= 20` or join on an integer key instead"
              loc v l.vsize v)
        | EUn (_, a) | EFst a | ESnd a | EInl (_, a) | EInr (_, a) -> scan_expr a
        | EBin (_, a, b) | EPair (a, b) | ECons (a, b) -> scan_expr a; scan_expr b
        | EIf (c, a, b) -> scan_expr c; scan_expr a; scan_expr b
        | ELet (_, a, b) -> scan_expr a; scan_expr b
        | ECase (a, _, l0, _, r0) -> scan_expr a; scan_expr l0; scan_expr r0
        | EFold (xs, init, _, _, body) -> scan_expr xs; scan_expr init; scan_expr body
        | EVar _ | EConst _ | ENil _ -> ()
      in
      List.iter
        (function
          | LPos (rel_name, ps) ->
              let pvars = List.filter_map (function PVar v -> Some v | _ -> None) ps in
              let c = ev (an_ct cp rel_name) in
              let shares_bound = List.exists (fun v -> List.mem v !bound) pvars in
              if Big_int_Z.gt_big_int c one then begin
                (match !seen_multi with
                 | (prev_r, prev_c) :: _ when not shares_bound ->
                     add cartesian (Printf.sprintf
                       "%s: unkeyed Cartesian join between `%s` (<= %s facts) and `%s` (<= %s facts); share a key variable or add `limit`"
                       loc prev_r (e prev_c) rel_name (e c))
                 | _ -> ());
                seen_multi := (rel_name, c) :: !seen_multi
              end;
              List.iteri
                (fun k pat ->
                  match pat with
                  | PVar v ->
                      mark_bound v;
                      (match List.assoc_opt (rel_name, k) lims with
                       | Some sz when sz <= 65 -> mark_short v
                       | _ -> ())
                  | _ -> ())
                ps
          | LNeg (_, _) -> ()
          | LBind (v, ex) -> scan_expr ex; mark_bound v
          | LIn (v, ex) -> scan_expr ex; mark_bound v
          | LGuard ex ->
              List.iter mark_short (guard_vars ex);
              scan_expr ex)
        r.body;
      List.iter scan_expr r.head_args;
      Option.iter scan_expr r.ragg)
    all_rules;
  (List.rev !cartesian, List.rev !coercions)

(* [--strict-bounds]: enforce programmer discipline so every state relation
   and state string column has an explicit proved bound, rules avoid unkeyed
   Cartesian joins and unguarded wide string parses, and proved Wasm RAM and
   instruction budgets fit within the requested limits. *)
let strict_bounds_check (p : Elab.program) (l : limits) ?wasm_instr_limit ?memory_limit ()
    : (Olart.Sandbox_budget.plan, string list) result =
  let errs = ref [] in
  let fail msg = errs := msg :: !errs in
  let lims = column_limits p in
  (* 1. Every state relation must declare an explicit `limit r N.` *)
  List.iter
    (fun (r, (ri : Elab.rel_info)) ->
      if ri.Elab.role = Ast.RState then begin
        if not (List.mem_assoc r p.Elab.caps) then
          fail (Printf.sprintf
            "uncapped state relation `%s`: add `limit %s N.` (e.g. `limit %s 256.`) so bounds do not fall back to --state-facts (%d)"
            r r r l.st_facts);
        (* 2. Every string column of a state relation must have a proved length bound *)
        List.iteri
          (fun k (col_name, ty) ->
            if ty = Ast.TyStr && not (List.mem_assoc (Lexer.intern r, k) lims) then
              fail (Printf.sprintf
                "unbounded state string `%s.%s`: add a proved `always %s(...) => len(%s) <= N.` (otherwise bounded by --value-size %d)"
                r col_name r col_name l.vsize))
          ri.Elab.cols
      end)
    p.Elab.rels;
  let module B = Olart.Sandbox_budget in
  match B.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
          ~state_keys:(List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys @ state_keys p)
          ~caps:(caps_of p)
          { B.in_facts = l.in_facts; st_facts = l.st_facts; vsize = l.vsize; int_max = l.int_max } with
  | Error msg ->
      fail ("no proved static bound: " ^ msg);
      Error (List.rev !errs)
  | Ok plan ->
      let cart, coer = rule_bound_diagnostics p plan.B.cp plan.B.lims plan.B.sg l in
      List.iter fail cart;
      List.iter fail coer;
      if Big_int_Z.gt_big_int plan.B.w (Big_int_Z.big_int_of_int !tick_limit) then
        fail (Printf.sprintf "proved tick bound %s exceeds --tick-limit %d"
          (Big_int_Z.string_of_big_int plan.B.w) !tick_limit);
      (match wasm_instr_limit with
       | Some lim when Big_int_Z.gt_big_int plan.B.wasm_instrs lim ->
           fail (Printf.sprintf "proved Wasm instruction budget %s exceeds --wasm-instr-limit %s"
             (Big_int_Z.string_of_big_int plan.B.wasm_instrs) (Big_int_Z.string_of_big_int lim))
       | _ -> ());
      (match memory_limit with
       | Some mem when Big_int_Z.gt_big_int plan.B.wasm_peak_bytes (Big_int_Z.big_int_of_int mem) ->
           fail (Printf.sprintf
             "proved Wasm peak linear memory %s (%s x 64 KiB pages) exceeds memory ceiling %s; tighten `limit` / `always len(...) <= N` or raise --memory-mib"
             (fmt_bytes plan.B.wasm_peak_bytes) (Big_int_Z.string_of_big_int plan.B.wasm_pages)
             (fmt_bytes (Big_int_Z.big_int_of_int mem)))
       | _ -> ());
      if !errs <> [] then Error (List.rev !errs) else Ok plan

(* [ol check --tick-bound]: the sandbox's tick bound for [l], where it goes
   (per-route specialization via [CostRoute.routed_sandbox_tick], proved Wasm
   peak linear memory & instruction budget via [GirWasmBound], each stratum's
   bound, each state relation's next step), and what the program could change
   to lower it. *)
let tick_report (p : Elab.program) (l : limits) =
  let module B = Olart.Sandbox_budget in
  let s_keys = List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys @ state_keys p in
  let caps = caps_of p in
  match B.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
          ~state_keys:s_keys ~caps
          { B.in_facts = l.in_facts; st_facts = l.st_facts; vsize = l.vsize; int_max = l.int_max } with
  | Error _ ->
      print_string "tick bound: none; the program is outside what the proved bound covers (a recursive rule, or a relation it cannot bound)\n"
  | Ok plan ->
    let cp = plan.B.cp and keys = plan.B.keys and lims = plan.B.lims and sg = plan.B.sg in
    let n = Big_int_Z.big_int_of_int and f = Big_int_Z.float_of_big_int in
    let l = { l with st_facts = plan.B.state_facts } in
    let ev b = bevalN sg b in
    let w = plan.B.w and w_base = plan.B.w_base in
    let fw = f w in
    let e x = Printf.sprintf "%.2g" (f x) in
    let pct_of tot x = if tot <= 0. then 0. else 100. *. f x /. tot in
    let secs a = let t = fw *. a *. 1e-9 in if t < 1. then Printf.sprintf "%.0f ms" (t *. 1000.) else Printf.sprintf "%.1f s" t in
    (match plan.B.routed_w with
     | Some _ when plan.B.route_cases <> [] ->
         Printf.printf "tick bound (CostRoute.routed_sandbox_tick): %s steps, about %s to %s a tick (0.3 to 0.6 ns a step),\n"
           (e w) (secs 0.3) (secs 0.6);
         let ratio = if fw > 0. then f w_base /. fw else 1. in
         Printf.printf "  unrouted sum (CostCheck.sandbox_tick): %s steps (%.2fx tighter across %d mutually-exclusive routes + GirOrder)\n"
           (e w_base) ratio (List.length plan.B.route_cases)
     | Some _ when Big_int_Z.lt_big_int w w_base ->
         Printf.printf "tick bound (CostRoute.routed_sandbox_tick, GirOrder): %s steps, about %s to %s a tick (0.3 to 0.6 ns a step),\n"
           (e w) (secs 0.3) (secs 0.6);
         Printf.printf "  pre-reorder bound (CostCheck.sandbox_tick): %s steps (%.2fx tighter)\n"
           (e w_base) (if fw > 0. then f w_base /. fw else 1.)
     | _ ->
         Printf.printf "tick bound (CostCheck.sandbox_tick): %s steps, about %s to %s a tick (0.3 to 0.6 ns a step),\n"
           (e w) (secs 0.3) (secs 0.6));
    Printf.printf "  for %d input facts, %d state facts, values of size %d (--input-facts, --state-facts, --value-size)\n"
      l.in_facts l.st_facts l.vsize;
    Printf.printf "wasm peak linear memory (GirWasmBound): %s (%s x 64 KiB pages; static <= 64 KiB, state <= %s, inputs <= %s, derived <= %s)\n"
      (fmt_bytes plan.B.wasm_peak_bytes) (Big_int_Z.string_of_big_int plan.B.wasm_pages)
      (fmt_bytes plan.B.wasm_state_bytes) (fmt_bytes plan.B.wasm_input_bytes) (fmt_bytes plan.B.wasm_derived_bytes);
    Printf.printf "wasm instruction budget (GirWasmBound): %s instructions / tick\n" (e plan.B.wasm_instrs);
    if plan.B.route_cases <> [] && plan.B.routed_w <> None then begin
      let s_n = n l.vsize and nin_n = n l.in_facts and nst_n = n l.st_facts and zl_n = n l.int_max in
      let routes =
        List.map
          (fun c ->
            let cw = case_W p.Elab.prog keys lims caps s_n nin_n nst_n zl_n c in
            let ci = case_wasm_instrs p.Elab.prog keys lims caps s_n nin_n nst_n zl_n c in
            let cm = case_wasm_peak B.default_static_top p.Elab.prog keys lims caps s_n nin_n nst_n zl_n c in
            (cw, ci, cm, B.show_rcase c))
          (full_cases plan.B.route_cases)
        |> List.sort (fun (a, _, _, _) (b, _, _, _) -> Big_int_Z.compare_big_int b a)
      in
      print_string "by route (worst-case route sets the tick bound):\n";
      List.iteri
        (fun i (cw, ci, cm, label) ->
          if i < 10 then
            Printf.printf "  %-28s  %8s steps  %8s wasm instrs  %s peak RAM\n"
              label (e cw) (e ci) (fmt_bytes cm))
        routes
    end;
    let fw_base = f w_base in
    let pct x = pct_of fw_base x in
    let strata =
      List.mapi
        (fun j ((sp, _), b) -> (ev b, Printf.sprintf "stratum %d (%s)" j (String.concat ", " sp.sp_heads), Some sp))
        (List.combine cp.cp_strata (an_scbs cp keys lims))
    in
    let nexts =
      List.map
        (fun np ->
          let (((c, na), nr), fz) = an_nb cp keys lims np in
          (ev c, Printf.sprintf "next step of %s (adds at most %s facts, removes %s, of at most %s bytes)" np.np_rel (e (ev na))
             (e (ev nr)) (e (ev fz)), None))
        cp.cp_ip.ip_next
    in
    let pieces = List.sort (fun (a, _, _) (b, _, _) -> Big_int_Z.compare_big_int b a) (strata @ nexts) in
    let covered = List.fold_left (fun acc (b, _, _) -> Big_int_Z.add_big_int acc b) Big_int_Z.zero_big_int pieces in
    let hints = ref [] in
    let hint h = if not (List.mem h !hints) then hints := h :: !hints in
    let inputs_wide = ref false in
    print_string "where it goes:\n";
    List.iteri
      (fun i (b, what, sp) ->
        if i < 8 && pct b >= 0.5 then begin
          Printf.printf "  %5.1f%%  %s  %s\n" (pct b) (e b) what;
          match sp with
          | Some sp when pct b >= 5. ->
              List.iter
                (fun (r : rule) ->
                  let ((c, k), z) = an_rb cp keys lims r in
                  if pct (ev c) >= 1. then
                    begin
                      Printf.printf "            rule %s: costs %s, makes %s facts of at most %s bytes\n" r.head (e (ev c)) (e (ev k)) (e (ev z));
                      (* a big relation read before a small one sharing a variable with it:
                         reading the small one first would make the big one a lookup *)
                      let pos = List.filter_map (function LPos (x, ps) -> Some (x, ps) | _ -> None) r.body in
                      let vars ps = List.filter_map (function PVar v -> Some v | _ -> None) ps in
                      match pos with
                      | (x, ps) :: rest ->
                          let cx = ev (an_ct cp x) in
                          List.iter
                            (fun (y, qs) ->
                              let cy = ev (an_ct cp y) in
                              if y <> x && Big_int_Z.lt_big_int (Big_int_Z.mult_int_big_int 10 cy) cx
                                 && List.exists (fun v -> List.mem v (vars ps)) (vars qs) then
                                hint (Printf.sprintf "rule %s reads %s (up to %s facts) before %s (up to %s): reading %s first makes %s a lookup"
                                        r.head x (e cx) y (e cy) y x))
                            rest
                      | [] -> ()
                    end)
                sp.sp_rules
          | _ -> ()
        end)
      pieces;
    Printf.printf "  %5.1f%%  %s  the rest (the inputs, the state's checks, the outputs)\n"
      (pct (Big_int_Z.sub_big_int w_base covered)) (e (Big_int_Z.sub_big_int w_base covered));
    (* what the program could change *)
    let cart, coer = rule_bound_diagnostics p cp lims sg l in
    List.iter hint cart;
    List.iter hint coer;
    List.iter
      (fun (r, (ri : Elab.rel_info)) ->
        let rr = Lexer.intern r in
        let base = ri.Elab.role = Ast.RState || ri.Elab.role = Ast.RInput in
        if base && List.mem rr (an_R cp) then begin
          List.iteri
            (fun k (c, t) ->
              if t = Ast.TyStr && an_cs cp keys lims rr k = SL (BV 0) then
                if ri.Elab.role = Ast.RState then
                  hint (Printf.sprintf "%s.%s: strings of up to %d bytes; a proved `always %s(...) => len(%s) <= N` limits them"
                          r c l.vsize r c)
                else inputs_wide := true)
            ri.Elab.cols;
          if ri.Elab.role = Ast.RState && not (List.mem_assoc r p.Elab.caps) then
            hint (Printf.sprintf "%s: up to %s facts (the state quota); `limit %s N.` caps it" r (e (ev (an_ct cp rr))) r)
        end)
      p.Elab.rels;
    if !inputs_wide then
      hint (Printf.sprintf "the inputs' strings: up to %d bytes; a guard `len(x) <= N` in a rule narrows x for what follows it" l.vsize);
    if !hints <> [] then begin
      print_string "what would lower it:\n";
      List.iter (fun h -> Printf.printf "  %s\n" h) (List.rev !hints)
    end

let vint n = VInt (Zint.z_of_int n)

let declared st name = List.mem_assoc name st.program.Elab.rels

(* the program that was checked, for one that runs in its place ([on_demand]) *)
let rewritten : (prog * prog) list ref = ref []
let as_checked p = match List.assq_opt p !rewritten with Some q -> q | None -> p

(* [key name ks] and [answered f src k t kt] check a key and an answer on
   the next state for state relations, and [state_rows r] gives its facts of
   [r]; [state']: the next state, as a list only if some check reads it (dev
   mode's properties). Keys and answers of other relations are checked
   against the tick's facts of them, as their proved forms say
   ([Static.tick_keys], [Answers.tick_answers]): its inputs, its outputs,
   and its views, which the tick does not keep, so they are computed again
   from the state [before] it ([Partition.tick_d]), only when a check is
   about a view. *)
let violations_gen (p : Elab.program) ~(before : db Lazy.t) (inputs : db) ~key ~answered ~state_rows (state' : db Lazy.t)
    (out : db) : string list =
  let state_rel name = is_state p name in
  let state' = if !dev_mode then Lazy.force state' else [] in
  let derived =
    lazy (match tick_d (fuel ()) (as_checked p.Elab.prog) (Lazy.force before) inputs with Some (d, _) -> Some d | None -> None)
  in
  (* the tick's facts of a relation that is not state ([None]: they could
     not be computed again) *)
  let tick_db name =
    match List.assoc_opt name p.Elab.rels with
    | Some { Elab.role = Ast.RInput; _ } -> Some inputs
    | Some { Elab.role = Ast.ROutput; _ } -> Some out
    | _ -> Lazy.force derived
  in
  let lost = "the tick's facts could not be computed again to check it" in
  let key_errs =
    List.filter_map
      (fun (name, ks) ->
        let ok =
          if state_rel name then Some (key name ks) else Option.map (fun d -> key_check d name ks) (tick_db name)
        in
        if ok = None then Some (Printf.sprintf "key %s: %s" name lost)
        else if ok = Some true then None
        else
          let cols = match List.assoc_opt name p.Elab.rels with Some ri -> ri.Elab.cols | None -> [] in
          let col k = match List.nth_opt cols k with Some (c, _) -> c | None -> string_of_int k in
          Some (match Olart.checked_input_error name with Some e -> e | None ->
            Printf.sprintf "key %s(%s) does not hold: two facts share a key" name
                  (String.concat ", " (List.map col ks))))
      p.Elab.keys
  in
  let answer_errs =
    List.concat_map
      (fun (src, k, targets) ->
        let srcs = if state_rel src then Some (state_rows src) else tick_db src in
        let targets =
          List.map (fun (t, kt) -> (t, kt, if state_rel t then Some [] else tick_db t)) targets
        in
        match srcs with
        | Some srcs when List.for_all (fun (_, _, d) -> d <> None) targets ->
            List.filter_map
              (fun ((r, _) as f) ->
                if r <> src then None
                else if
                  List.exists
                    (fun (t, kt, d) ->
                      if state_rel t then answered f src k t kt
                      else match d with Some d -> answers_check [ f ] d src [ k ] t [ kt ] | None -> false)
                    targets
                then None
                else Some (Printf.sprintf "%s is not answered" (Zint.show_fact f)))
              srcs
        | _ -> [ Printf.sprintf "answers %s: %s" src lost ])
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
  let cap_errs =
    List.filter_map
      (fun (r, n) ->
        let k = List.length (state_rows r) in
        if k <= n then None else Some (Printf.sprintf "limit %s %d: the state would hold %d %s facts" r n k r))
      p.Elab.caps
  in
  key_errs @ answer_errs @ cap_errs @ prop_errs

(* on the next state as a list, of a tick from [before] *)
let violations p ~before inputs (state' : db) out =
  violations_gen p ~before:(Lazy.from_val before) inputs
    ~key:(fun name ks -> key_check state' name ks)
    ~answered:(fun f src k t kt -> answers_check [ f ] state' src [ k ] t [ kt ])
    ~state_rows:(fun r -> List.filter (fun (r', _) -> r' = r) state')
    (Lazy.from_val state') out

(* on a step's new state, from its delta: [Carried.key_step_correct] (the
   same as [key_check] on the new state) and [Carried.answers_rows_correct]
   (the same as [answers_check] on it) *)
let violations_step p inputs (sp : Cur.step) out =
  violations_gen p ~before:(lazy (Cur.db (Cur.prev sp))) inputs
    ~key:(fun name ks -> Cur.key_ok sp name ks)
    ~answered:(fun f src k t kt -> Cur.answers sp [ f ] src [ k ] t [ kt ])
    ~state_rows:(fun r -> Cur.rows (Cur.next sp) r)
    (lazy (Cur.db (Cur.next sp))) out

(* a step's caps broken ([limit r n.]): outside a sandbox a tick past one is
   rolled back like one that breaks a [checked] key; in a sandbox, where
   whether a tick fails must not depend on data, it is past the quota
   ([commit_okb] checks the caps), which stops the server *)
let cap_violations (p : Elab.program) (sp : Cur.step) =
  List.filter_map
    (fun (r, n) ->
      let k = List.length (Cur.rows (Cur.next sp) r) in
      if k <= n then None else Some (Printf.sprintf "limit %s %d: the state would hold %d %s facts" r n k r))
    p.Elab.caps

type outcome = Committed of db | Failed of string

(* What the platform knows of the program (Platform.schema): its clients'
   messages, its ports' messages, and their contracts. *)
let schema (p : Elab.program) = { msgs = p.Elab.msgs_in; exts = p.Elab.exts; contract = p.Elab.contracts; jsons = p.Elab.jsons }

(* Single-pass expansion & validation of an event into interned input facts.
   Returns [Ok facts] (already validated against [input_contracts]/[input_keys]
   and filtered by legacy port contracts) or [Error msg] on contract failure. *)
let expand_and_validate ?expanded st ev =
  Devtools.record_event (Zint.int_of_z (ev_rid ev)) ev;
  let p = st.program in
  let sc = schema p in
  let exp = match expanded with Some e -> e | None -> expand_event sc ev in
  let raw =
    List.filter (input_ok p.Elab.prog.decls)
      (("tick", [ VInt (ev_rid ev) ]) :: ("time", [ VInt (ev_rid ev); VInt (ev_time ev) ]) :: exp)
  in
  match Olart.input_error p.Elab.input_contracts p.Elab.input_keys raw with
  | Some err -> Error err
  | None ->
      let facts =
        if sc.contract = [] then raw
        else List.filter (contract_ok sc.contract) raw
      in
      Ok (List.map (fun (r, vs) -> (Lexer.intern r, vs)) facts)

(* A request has at most OL_MAX_FIELDS (2000) form fields (its query's and
   its body's together), headers, and cookies: the core keeps the first of
   each name ([Platform.first_keys]), which takes time in their number
   squared, on the one thread that serves everybody. *)
let max_fields = match Option.bind (Sys.getenv_opt "OL_MAX_FIELDS") int_of_string_opt with Some n when n > 0 -> n | _ -> 2000

(* how many [sep]-separated parts [s] has, none if it is empty *)
let parts sep s = if s = "" then 0 else String.fold_left (fun n c -> if c = sep then n + 1 else n) 1 s

(* An event as the core gets it, or the status and text to refuse it with.
   Every request passes here before the core expands it: ol run's ([handle])
   and a hosted instance's ([Instance.event_inputs]). *)
let admit_event (ev : event) : (event, int * string) result =
  match ev with
  | EvHttp (rid, ms, meth, target, ctype, body, headers, rnd) ->
      (* a media type is the same in any case (RFC 9110), and the core looks
         for the form type in lower case; its parameters keep theirs *)
      let ctype =
        let i = Option.value ~default:(String.length ctype) (String.index_opt ctype ';') in
        String.lowercase_ascii (String.sub ctype 0 i) ^ String.sub ctype i (String.length ctype - i)
      in
      let query =
        match String.index_opt target '?' with
        | Some i -> parts '&' (String.sub target (i + 1) (String.length target - i - 1))
        | None -> 0
      in
      let form = if String.starts_with ~prefix:"application/x-www-form-urlencoded" ctype then parts '&' body else 0 in
      let cookies =
        List.fold_left (fun n (k, v) -> if String.lowercase_ascii k = "cookie" then n + parts ';' v else n) 0 headers
      in
      let refuse status what = Error (status, Printf.sprintf "the request has more than %d %s\n" max_fields what) in
      if query + form > max_fields then refuse 413 "form fields"
      else if List.compare_length_with headers max_fields > 0 then refuse 431 "headers"
      else if cookies > max_fields then refuse 431 "cookies"
      else Ok (EvHttp (rid, ms, meth, target, ctype, body, headers, rnd))
  | _ -> Ok ev

(* The input facts of one event, as the verified core defines them
   ([Platform.inputs_of]); names are interned so that the evaluator's name
   comparisons hit the physical-equality fast path. *)
let event_inputs st ev =
  Devtools.record_event (Zint.int_of_z (ev_rid ev)) ev;
  let p = st.program in
  let sc = schema p in
  let raw =
    List.filter (input_ok p.Elab.prog.decls)
      (("tick", [ VInt (ev_rid ev) ]) :: ("time", [ VInt (ev_rid ev); VInt (ev_time ev) ]) :: expand_event sc ev)
  in
  (* Preserve a failing batch for enqueue_inputs to refuse, before a legacy
     port filter can hide the offending row. No evaluator sees this batch. *)
  let facts =
    match Olart.input_error p.Elab.input_contracts p.Elab.input_keys raw with
    | Some _ -> raw
    | None -> if sc.contract = [] then raw else List.filter (contract_ok sc.contract) raw
  in
  List.map (fun (r, vs) -> (Lexer.intern r, vs)) facts

(* One tick of the verified core: check the declared outcomes, store the state
   change, and only then make it current. *)
(* Called after every committed step: sends the changes to shared state to
   the connected clients (below). *)
let after_commit : (Cur.step -> unit) ref = ref (fun _ -> ())

(* Called with the output facts of every committed tick: sends a port's
   facts to its handler (below). *)
let to_ports : (db -> unit) ref = ref (fun _ -> ())

(* Group commit: while [drain] runs a batch in one storage transaction
   (Storage.begin_group), what committed ticks send (replica updates, port
   messages, replies) waits in [deferred], and goes out once the batch's
   writes are synced; if that commit fails, every tick of the batch is
   rolled back instead and answered as failed. Outside a batch, effects run
   at once. *)
type pending =
  | Send of (unit -> unit)
  | Reply of (outcome -> unit) * outcome * (int * int)
  | Abort of (unit -> unit) (* what a tick that raised says, whether or not the others are stored *)

let deferred : pending Queue.t option ref = ref None

let later f = match !deferred with Some q -> Queue.add (Send f) q | None -> f ()

(* A sandboxed server stops, and does not commit the tick, where another
   would roll it back and go on: a trap in the Wasm, a state past its quota,
   a failed write. Whether that happens can depend on what the program may
   not reveal, so going on would answer one more question about it per
   request. Its client gets a 500, the ticks before it are stored and
   answered, and the main loop ends the server ([serve]). *)
exception Sandbox_stop of string

(* Outputs kept to answer the same request again while the state stays as it
   is (Page_reuse, opt-in: OL_REUSE=1; OL_REUSE=check also runs the tick and
   stops the server if it differs). Never in a sandbox: how fast an answer
   comes would tell whether someone else asked the same. [at]: the state
   they are for. *)
let reuse_mode = ref (match Sys.getenv_opt "OL_REUSE" with Some ("1" | "check" as m) -> Some m | _ -> None)

type reuse = { pages : Cur.step Page_reuse.t; mutable at : Cur.t }

let reuse : reuse option ref = ref None
let reuse_hits = ref 0

(* the kept outputs for [st]'s program and state *)
let pages st =
  if !reuse_mode = None || !Elab.sandbox || !certified_mode || !dev_mode then None
  else begin
    let p = st.program.Elab.prog in
    let r =
      match !reuse with
      | Some r when r.pages.Page_reuse.p == p -> r
      | _ ->
          let r = { pages = Page_reuse.plan p; at = st.cur } in
          reuse := Some r;
          r
    in
    if r.at != st.cur then (Page_reuse.clear r.pages; r.at <- st.cur);
    Some r
  end

(* Makes a step current: stores its state change, then hands the outputs
   on. The step must start from the current state (it is the next state
   with what it carries, and the delta from the current one). *)
let commit_step st (sp : Cur.step) out : outcome =
  if not (Cur.same (Cur.prev sp) st.cur) then invalid_arg "Server.commit_step: a step from another state";
  match persist st sp with
  | exception e when !Elab.sandbox ->
      raise (Sandbox_stop (Printf.sprintf "storing the tick failed: %s; a sandboxed server stops rather than drop it" (Printexc.to_string e)))
  | exception Storage.Error e ->
      Printf.printf "  storage failed: %s (tick rolled back)\n" e;
      Failed "storage failed, so this tick was rolled back\n"
  | () ->
      (* a step that adds and deletes nothing leaves the state as it was *)
      (match !reuse with
       | Some r when r.at == st.cur && Cur.adds sp = [] && Cur.dels sp = [] -> r.at <- Cur.next sp
       | _ -> ());
      st.cur <- Cur.next sp;
      st.nfacts <- st.nfacts + List.length (Cur.adds sp) - List.length (Cur.dels sp);
      st.ticks <- st.ticks + 1;
      later (fun () -> !after_commit sp; !to_ports out);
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
    later (fun () -> !to_ports out);
    Committed out
  end
  else commit_step st (Cur.set st.cur state') out

(* no log lines for rolled-back ticks (for tests) *)
let quiet = ref false

let serial_tick st inputs = tick (fuel ()) st.program.Elab.prog (db_of st) inputs

(* By default (OL_INCR=0 turns it off for reference checks), serial ticks run
   incrementally ([IncrState.ist_tick], proved to compute [tick] on the current
   state by [IncrState.ist_tick_built]): the state's relation map, its first-key
   indexes and the previous tick's derived facts carry over in [st.cur], strata
   whose relations did not change are not run again, and the next state is
   computed as a delta. What a tick carries is part of the state it commits
   ([commit_step]), so a rolled-back tick leaves the current one as it was, and
   a state made current some other way (a parallel batch, a restore, a reload)
   carries nothing until its next incremental tick builds it. *)
let incr_on = ref (Sys.getenv_opt "OL_INCR" <> Some "0")

(* the tick is [tick] for [st.cur]'s program and fuel: a carried state is
   only ever made for the current ones, but if the program or the fuel were
   changed without it, start again for them *)
let sandbox_cur st =
  let p = st.program.Elab.prog and f = fuel () in
  if Cur.prog st.cur != p || Cur.fuel st.cur <> f then st.cur <- new_cur f st.program (db_of st);
  st.cur

let incr_tick st (inputs : db) : (Cur.step * db) option = Cur.tick ~compiled_only:(!Elab.sandbox || !certified_mode) (sandbox_cur st) inputs

(* Outside a sandbox, OL_GEN=check compares every generated tick with
   [ist_tick] on the same state (the reference does not touch the carried
   state), and the server stops if they differ. *)
let gen_checking = Sys.getenv_opt "OL_GEN" = Some "check"
let gen_checked = ref 0

let gen_check st inputs (r : (Cur.step * db) option) =
  if gen_checking && not !Elab.sandbox && Cur.gen st.cur <> None then begin
    let p = Cur.prog st.cur and f = Cur.fuel st.cur in
    let reference = ist_tick (ist_new f p (db_of st)) inputs in
    incr gen_checked;
    match (r, reference) with
    | Some (sp, o1), Some ((((i', _), _), o2)) when db_eqb (Cur.db (Cur.next sp)) (ist_db i') && db_eqb o1 o2 -> ()
    | None, None -> ()
    | _ ->
        Printf.printf "OL_GEN=check: a tick through generated code differs from ist_tick\n%!";
        (* which facts differ: the first differing relation of the next
           state, then of the outputs, with the rows only one side has *)
        let diff what (a : db) (b : db) =
          let rels = List.sort_uniq compare (List.map fst a @ List.map fst b) in
          match List.find_opt (fun r -> let g d = List.sort compare (List.filter (fun (q, _) -> q = r) d) in g a <> g b) rels with
          | None -> ()
          | Some r ->
              let only x y = List.filter (fun f -> fst f = r && not (List.mem f y)) x in
              (* strings in full up to 2000 bytes (show_fact cuts them at 40) *)
              let sv = function
                | VStr s -> Printf.sprintf "%S" (if String.length s > 2000 then String.sub s 0 2000 ^ "..." else s)
                | v -> Zint.show_value v in
              let show = List.iter (fun (q, vs) -> Printf.printf "    %s(%s)\n" q (String.concat ", " (List.map sv vs))) in
              Printf.printf "  %s: first differing relation %s\n   only through generated code:\n" what r;
              show (only a b);
              Printf.printf "   only in ist_tick:\n";
              show (only b a);
              (* one fact each side: where their strings first differ *)
              (match (only a b, only b a) with
               | [ (_, va) ], [ (_, vb) ] when List.length va = List.length vb ->
                   List.iteri (fun k (x, y) ->
                     match (x, y) with
                     | VStr s, VStr t when s <> t ->
                         let n = min (String.length s) (String.length t) in
                         let i = ref 0 in
                         while !i < n && s.[!i] = t.[!i] do incr i done;
                         let tail u = String.sub u !i (min 200 (String.length u - !i)) in
                         Printf.printf "   column %d: lengths %d and %d, first difference at byte %d:\n    gen: %S\n    ist: %S\n"
                           k (String.length s) (String.length t) !i (tail s) (tail t)
                     | _ -> ()) (List.combine va vb)
               | _ -> ())
        in
        Printf.printf "  inputs: %s\n" (String.concat "; " (List.map Zint.show_fact inputs));
        (match (r, reference) with
         | Some (sp, o1), Some ((((i', _), _), o2)) ->
             diff "next state" (Cur.db (Cur.next sp)) (ist_db i');
             diff "outputs" o1 o2
         | Some _, None -> Printf.printf "  the generated tick has a result, ist_tick has none\n"
         | None, Some _ -> Printf.printf "  ist_tick has a result, the generated tick has none\n"
         | None, None -> ());
        Printf.printf "%!";
        exit 3
  end;
  r

let gen_report () =
  if Gir_hook.enabled then
  Printf.printf "generated code: %d ticks ran through it%s\n%!" !Cur.gen_ticks
    (if gen_checking && not !Elab.sandbox then Printf.sprintf ", %d checked against ist_tick" !gen_checked else "")

let run_tick ?(what = "") ?(validated = false) st (inputs : db) : outcome =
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
    if !Elab.sandbox || !incr_on || Cur.gen st.cur <> None then gen_check st inputs (incr_tick st inputs)
    else Option.map (fun (state', out) -> (Cur.set st.cur state', out)) (serial_tick st inputs)
  in
  let over_quota b sp = not (commit_okb b.sb_cp b.sb_keys b.sb_lims b.sb_caps b.sb_sg (Cur.db (Cur.next sp)) (Cur.adds sp)) in
  let input_err =
    if validated then None
    else Olart.input_error st.program.Elab.input_contracts st.program.Elab.input_keys inputs
  in
  match input_err with
  | Some error -> failed ("tick refused: " ^ error)
  | None ->
  match !sbox with
  | Some b when not (inputs_okb b.sb_cp b.sb_keys b.sb_lims b.sb_sg inputs) ->
      failed "This request is bigger than the sandbox allows, so it was not run\n"
  | Some _ when not (Cur.fast (sandbox_cur st) inputs) ->
      failed "This request would take the full evaluator, which a sandbox does not run\n"
  | _ ->
  let kept = pages st in
  match Option.bind kept (fun r -> Page_reuse.find r.pages inputs) with
  | Some (sp, out) -> (
      incr reuse_hits;
      if !reuse_mode = Some "check" then begin
        match tick (fuel ()) st.program.Elab.prog (db_of st) inputs with
        | Some (s, o) when db_eqb s (db_of st) && db_eqb o out -> ()
        | _ -> Printf.printf "OL_REUSE=check: kept outputs differ from the tick's\n%!"; exit 3
      end;
      match violations_step st.program inputs sp out with
      | _ :: _ as errs ->
          if not !quiet then List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
          failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
      | [] -> commit ~unchanged:true st ([], out))
  | None ->
  match next () with
  | None when !Elab.sandbox -> raise (Sandbox_stop "sandbox Wasm execution failed; the server stops before committing")
  | None -> failed "tick did not reach a fixpoint within the fuel bound"
  | Some (sp, _) when !sbox = None && cap_violations st.program sp <> [] ->
      let errs = cap_violations st.program sp in
      if not !quiet then List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
      failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
  | Some (sp, _) when (match !sbox with Some b -> over_quota b sp | None -> false) ->
      (* whether the state would grow past its quota can depend on what the
         program may not reveal: a sandboxed server stops rather than roll
         the tick back *)
      let l = Option.get !limits in
      raise
        (Sandbox_stop
           (Printf.sprintf "the state would grow past its quota (%d facts%s, values of at most %d, integers of at most %d); a sandboxed server stops"
              l.st_facts (if st.program.Elab.caps = [] then "" else ", and its limits") l.vsize l.int_max))
  | Some (sp, out) -> (
      match violations_step st.program inputs sp out with
      | _ :: _ as errs ->
          if not !quiet then List.iter (fun e -> Printf.printf "  outcome violated: %s (tick rolled back)\n" e) errs;
          failed ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
      | [] -> (
          match commit_step st sp out with
          | Failed msg -> failed msg
          | res ->
              (match kept with
               | Some r when r.at == st.cur -> Page_reuse.keep r.pages inputs sp out
               | _ -> ());
              res))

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

let log_error = function
  | Sandbox_stop _ -> () (* said once, with the shape of its request ([drain_some]) *)
  | e -> Printf.printf "error: %s\n%!" (Printexc.to_string e)

(* The shape of a tick's event, for the operator to find what stopped a
   sandboxed server: the method, and how many input facts of each relation.
   No values: they are the client's. *)
let input_shape (inputs : db) =
  let count = Hashtbl.create 16 in
  List.iter (fun (r, _) -> Hashtbl.replace count r (1 + Option.value ~default:0 (Hashtbl.find_opt count r))) inputs;
  let counts = List.sort compare (Hashtbl.fold (fun r n acc -> Printf.sprintf "%s %d" r n :: acc) count []) in
  let meth =
    match List.assoc_opt "request" inputs with Some (_ :: VStr m :: _) -> "a " ^ Metrics.plain (Metrics.short m) ^ " request" | _ -> "an event"
  in
  Printf.sprintf "%s with the input facts %s" meth (if counts = [] then "(none)" else String.concat ", " counts)

let enqueue_inputs ?(abort = log_error) ?(validated = false) st ~what ~rid inputs finish =
  (* Serial, parallel and remote execution share this admission check. *)
  if validated then Queue.add { rid; inputs; what; finish; abort } waiting
  else
    match Olart.input_error st.program.Elab.input_contracts st.program.Elab.input_keys inputs with
    | Some error -> finish (Failed ("tick refused: " ^ error))
    | None -> Queue.add { rid; inputs; what; finish; abort } waiting

let enqueue ?abort st ~what ~rid ev finish =
  match expand_and_validate st ev with
  | Error error -> finish (Failed ("tick refused: " ^ error))
  | Ok inputs -> enqueue_inputs ?abort ~validated:true st ~what ~rid inputs finish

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
  (match !local_prog with
   | Some q when q == p.Elab.prog -> ()
   | _ ->
       Hashtbl.reset local_memo;
       local_prog := Some p.Elab.prog);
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

(* a committed tick's outcome is handed on once its group is stored *)
let reply st (it : item) res =
  match !deferred with Some q -> Queue.add (Reply (it.finish, res, st.written)) q | None -> it.finish res

let fail_later (it : item) e =
  let f () = it.abort e in
  match !deferred with Some q -> Queue.add (Abort f) q | None -> f ()

(* how many ticks share one storage commit, at most: enough that a burst of
   writes costs one sync, few enough that the first reply does not wait long *)
let group_limit = 64

(* OL_GROUP_COMMIT=0: a transaction (and a sync) per tick, as before *)
let grouping = Sys.getenv_opt "OL_GROUP_COMMIT" <> Some "0"

(* Runs [f] (some ticks) with its storage writes in one transaction, and
   hands on what the ticks send only once that is committed. *)
let in_group st f =
  match st.store with
  | Some s when grouping && !deferred = None ->
      let q = Queue.create () and before = st.cur and ticks = st.ticks and nfacts = st.nfacts in
      let flush () =
        (* one item that raises (a reply to a connection that broke, say)
           does not keep the others, of ticks already stored, from going out *)
        Queue.iter
          (fun it ->
            try match it with Send g | Abort g -> g () | Reply (finish, res, w) -> st.written <- w; finish res
            with e -> Printf.printf "error: after a commit: %s\n%!" (Printexc.to_string e))
          q
      in
      Storage.begin_group s;
      deferred := Some q;
      (* Even if the drain raises after some ticks, those ticks may only be
         published through the same checked commit as a normal batch. Keep
         the original exception (and backtrace) until storage is resolved. *)
      let raised = try f (); None with e -> Some (e, Printexc.get_raw_backtrace ()) in
      deferred := None;
      let c0 = Unix.gettimeofday () in
      (match Storage.end_group s with
       | () -> if st.ticks > ticks then Metrics.commit (Unix.gettimeofday () -. c0); flush ()
       | exception Storage.Error e ->
           Printf.printf "  storage failed: %s (the %d ticks of the batch rolled back)\n%!" e (st.ticks - ticks);
           st.cur <- before;
           st.ticks <- ticks;
           st.nfacts <- nfacts;
           Queue.iter
             (function
               | Reply (finish, _, _) -> st.written <- (0, 0); finish (Failed "storage failed, so this tick was rolled back\n")
               | Abort g -> g ()
               | Send _ -> ())
             q;
           if !Elab.sandbox then
             raise (Sandbox_stop "storing a batch of ticks failed; a sandboxed server stops rather than drop them"));
      (match raised with None -> () | Some (e, bt) -> Printexc.raise_with_backtrace e bt)
  | _ -> f ()

let drain_some st =
  match !pool with
  | None ->
      let k = ref 0 in
      while not (Queue.is_empty waiting) && !k < group_limit do
        let it = Queue.pop waiting in
        incr k;
        incr committed_n;
        match run_tick ~what:it.what ~validated:true st it.inputs with
        | res -> reply st it res
        | exception (Sandbox_stop why as e) ->
            Printf.eprintf "%s\n  the tick was for %s\n%!" why (input_shape it.inputs);
            fail_later it e;
            raise e
        | exception e -> fail_later it e
      done
  | Some pl ->
      let start = !committed_n in
      while not (Queue.is_empty waiting) && !committed_n - start < group_limit do
        if !width = 0 then width := Pool.size pl;
        (* this machine's domains take [local] ticks, remote workers the rest *)
        let n = min (!width + Remote.capacity ()) (Queue.length waiting) in
        let local = min n !width in
        let batch = Array.init n (fun _ -> Queue.pop waiting) in
        let s = (db_of st) and p = st.program in
        (* the outcomes of a tick on state [before] *)
        let ok before inputs state' out = violations p ~before inputs state' out = [] in
        (* [Some (d, r)]: [Partition.step_d]'s result (the tick's derived
           facts, and [Parallel.step]'s result: [Partition.step_d_step]);
           [None]: it raised, so it runs alone below *)
        let results = Array.make n None in
        let t0 = Unix.gettimeofday () in
        let jobs = if n > local then Remote.dispatch s (Array.map (fun it -> it.inputs) batch) local else [] in
        Pool.run pl local (fun i -> results.(i) <- (try Some (step_d (ok s) (fuel ()) p.Elab.prog s batch.(i).inputs) with _ -> None));
        Remote.collect jobs results Fun.id;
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
          | res -> reply st it res
          | exception e -> fail_later it e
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
                let res = resolve (ok cur) (fuel ()) p.Elab.prog p.Elab.pspec loc s cur it.inputs (fst rds.(i)) rs.(i) in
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

(* Runs every waiting tick, up to [group_limit] of them per storage commit. *)
let drain st = while not (Queue.is_empty waiting) do in_group st (fun () -> drain_some st) done

(* The output facts of one tick (their first column is the tick's id). *)
let mine rid out = List.filter (fun (_, vs) -> match vs with VInt z :: _ -> Zint.int_of_z z = rid | _ -> false) out

let stored_note st =
  let dels, adds = st.written in
  st.written <- (0, 0);
  if dels + adds > 0 then Printf.sprintf ", stored +%d -%d" adds dels else ""

(* The reply to request [rid], from its tick's outcome. *)
(* A header a program adds to its reply: a token name and a one-line value,
   not one the platform sets (the reply's framing, type and location, and the
   sandbox's policy). A sandboxed program may only add headers that cannot
   send anything anywhere else: cookies for this server, caching, and the like
   (no CORS, no refresh, no links to preload). *)
let platform_headers =
  [ "content-length"; "content-type"; "connection"; "transfer-encoding"; "location"; "upgrade";
    "x-content-type-options"; "content-encoding"; "x-dns-prefetch-control" ]

let sandbox_headers =
  [ "set-cookie"; "cache-control"; "expires"; "vary"; "content-language"; "content-disposition"; "last-modified";
    "x-frame-options"; "permissions-policy"; "etag" ]

let program_header name value : (string * string, string) result =
  let n = String.lowercase_ascii name in
  let token c =
    match c with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' | '!' | '#' | '$' | '%' | '&' | '\'' | '*' | '+' | '.' | '^' | '_' | '`' | '|' | '~' -> true
    | _ -> false
  in
  if name = "" || not (String.for_all token name) then Error (Printf.sprintf "%S is not a header name" name)
  else if not (header_safe value) then Error (Printf.sprintf "the value of header %s is one line" name)
  else if List.mem n platform_headers then Error (Printf.sprintf "the platform sets %s itself" name)
  else if !Elab.sandbox && not (List.mem n sandbox_headers) then
    Error (Printf.sprintf "a sandboxed program cannot set %s (only %s)" name (String.concat ", " sandbox_headers))
  else if
    !Elab.sandbox && n = "set-cookie"
    && List.exists
         (fun a -> String.lowercase_ascii (String.trim (List.hd (String.split_on_char '=' a))) = "domain")
         (List.tl (String.split_on_char ';' value))
  then Error "a sandboxed program's cookie is for this server alone (no Domain)"
  else Ok (name, value)

let text_plain = [ ("Content-Type", "text/plain; charset=utf-8") ]

(* The reply, or [Error why]: the platform's account of what went wrong (a
   failed tick, a program that answered wrongly). That account names the
   program's outcomes and facts, so it is for the operator. *)
let respond_why rid res : (int * (string * string) list * string, string) result =
    match res with
    | Failed msg -> Error msg
    | Committed out -> (
        let mine = mine rid out in
        let responses =
          List.filter_map
            (fun (r, vs) ->
              match (r, vs) with
              (* a 1xx is not a reply: the client would wait for the one after it *)
              | "page_response", [ _; VInt s ] ->
                  let status = Zint.int_of_z s in
                  if status < 200 || status > 599 then Some (Error "a page's status is 200 to 599\n")
                  else (try Some (Ok (status, [("Content-Type", "text/html; charset=utf-8")], Page_html.render ~sandbox:!Elab.sandbox out))
                    with Failure _ | Not_found -> Some (Error "invalid HTTP page\n"))
              | "response", [ _; VInt _; VStr ct; VStr _ ] when not (header_safe ct) ->
                  Some (Error "a content type is one line\n")
              | "redirect", [ _; VStr loc ] when not (header_safe loc) ->
                  Some (Error "a redirect's location is one line\n")
              | "response", [ _; VInt s; VStr _; VStr _ ] when Zint.int_of_z s < 200 || Zint.int_of_z s > 599 ->
                  Some (Error "a response's status is 200 to 599\n")
              | "response", [ _; VInt s; VStr ct; VStr b ] when !Elab.sandbox ->
                  Some (Result.map (fun ct -> (Zint.int_of_z s, [ ("Content-Type", ct) ], b)) (sandbox_type ct b))
              | "response", [ _; VInt s; VStr ct; VStr b ] -> Some (Ok (Zint.int_of_z s, [ ("Content-Type", ct) ], b))
              | "redirect", [ _; VStr loc ] when !Elab.sandbox && not (local_url loc) ->
                  Some (Error "a sandboxed program redirects only to this server\n")
              | "redirect", [ _; VStr loc ] -> Some (Ok (303, [ ("Location", loc) ], ""))
              | _ -> None)
            mine
        in
        (* response_header(rid, name, value): headers the program adds to its
           reply (several of one name, such as Set-Cookie, are sent as several
           lines); those the platform sets itself are refused *)
        let extra, bad =
          List.fold_left
            (fun (ok, bad) (r, vs) ->
              match (r, vs) with
              | "response_header", [ _; VStr n; VStr v ] -> (
                  match program_header n v with
                  | Ok h -> (ok @ [ h ], bad)
                  | Error why -> (ok, bad @ [ why ]))
              | _ -> (ok, bad))
            ([], []) mine
        in
        match responses with
        | _ when bad <> [] -> Error (String.concat "\n" bad ^ "\n")
        | [ Ok (s, hs, b) ] -> Ok (s, hs @ extra, b)
        | [ Error why ] -> Error why
        | [] -> Error "the program produced no response for this request\n"
        | _ ->
            Error
              ("the program produced several responses for this request:\n"
              ^ String.concat "\n" (List.map Zint.show_fact mine) ^ "\n"))

(* The reply with the reason for an error in it, for tools and --dev. *)
let respond rid res = match respond_why rid res with Ok r -> r | Error why -> (500, text_plain, why)

(* The reply as a client gets it. Why a request failed goes to the log
   ([say]); the client is told only that it did, and under which number to
   look for it. With --dev it is told why too. *)
let respond_public ?(say = fun s -> Printf.printf "%s\n%!" s) ~what rid res =
  match respond_why rid res with
  | Ok r -> r
  | Error why when !dev_mode -> (500, text_plain, why)
  | Error why ->
      say (Printf.sprintf "[request %d] %s failed: %s" rid (Metrics.plain what) (Metrics.one_line why));
      (500, text_plain, Printf.sprintf "the request failed (request %d in the server's log)\n" rid)

(* 128 bits from the operating system's random source, as hex: an HTTP
   request's random(rid, hex) fact, for session tokens. Part of the event, so
   a recording replays the same bits. *)
let hex_digits = "0123456789abcdef"

let random_hex () =
  let b = Ol_platform.random_bytes 16 in
  let out = Bytes.create 32 in
  for i = 0 to 15 do
    let v = Char.code (String.unsafe_get b i) in
    Bytes.unsafe_set out (2 * i) (String.unsafe_get hex_digits (v lsr 4));
    Bytes.unsafe_set out ((2 * i) + 1) (String.unsafe_get hex_digits (v land 0xF))
  done;
  Bytes.unsafe_to_string out

(* An HTTP request is one tick; its reply is sent once the tick is committed. *)
let handle st fd (req : request) =
  let t0 = Unix.gettimeofday () in
  let rid = next_rid st in
  let ctype = Option.value ~default:"" (List.assoc_opt "content-type" req.headers) in
  let rand = if declared st "random" || !Devtools.recorder <> None then random_hex () else "" in
  let close () = release fd in
  match admit_event (EvHttp (Zint.z_of_int rid, now_z (), req.meth, req.target, ctype, req.body, req.headers, rand)) with
  | Error (status, why) ->
      Metrics.reply status;
      send fd status text_plain why;
      close ()
  | Ok ev ->
  (* Expand once for UTF-8 text validation and input preparation. *)
  let expanded = expand_event (schema st.program) ev in
  if List.exists (fun (_, vs) -> not (List.for_all text_ok vs)) expanded then begin
    send fd 400 [ ("Content-Type", "text/plain; charset=utf-8") ] "the request's text is not UTF-8\n";
    close ()
  end
  else
    let finish res =
      let status, headers, body = respond_public ~what:(req.meth ^ " " ^ req.target) rid res in
      let ms = (Unix.gettimeofday () -. t0) *. 1000. in
      Metrics.tick ~kind:"http" ~ok:(match res with Committed _ -> true | Failed _ -> false) ms;
      Metrics.reply status;
      Metrics.log ~n:st.ticks ~kind:"http" ~what:(req.meth ^ " " ^ req.target) ~status ~ms ~facts:st.nfacts
        ~stored:(stored_note st) ();
      (try send fd status headers body with e -> log_error e);
      close ()
    in
    match expand_and_validate ~expanded st ev with
    | Error err -> finish (Failed ("tick refused: " ^ err))
    | Ok inputs ->
        enqueue_inputs ~validated:true st ~what:(req.meth ^ " " ^ req.target) ~rid inputs
          ~abort:(fun e ->
            log_error e;
            (* the client is told, not left to take the next reply for this one *)
            Metrics.reply 500;
            (try send fd 500 text_plain (Printf.sprintf "the request failed (request %d in the server's log)\n" rid)
             with e -> log_error e);
            close ())
          finish

(* ---------- WebSockets ----------

   A connection is named by the id of the tick that opened it. Every event on
   it is one tick: ws_open(rid, conn) when it opens; ws_msg(rid, conn, text)
   plus ws_arg(rid, i, word) (the text split on spaces) for each message; and
   ws_close(rid, conn) when it ends. The tick's ws_send(rid, conn, text) facts
   are delivered after its state change is stored. *)

let max_ws_outq = 4 lsl 20
let max_ws_inbuf = Websocket.max_payload + 65536
let ws_write_timeout = 30.
let ws_read_buf = Bytes.create 65536

(* A message has OL_WS_MESSAGE_SECS seconds (30; 0 for no limit) from its
   first byte to its last: what has come of one is held in memory. *)
let ws_message_secs =
  match Option.bind (Sys.getenv_opt "OL_WS_MESSAGE_SECS") float_of_string_opt with
  | Some x when Float.is_finite x && x >= 0. -> x
  | _ -> 30.

let ws_ping_secs =
  match Option.bind (Sys.getenv_opt "OL_WS_PING_SECS") float_of_string_opt with
  | Some x when Float.is_finite x && x >= 0. -> x
  | _ -> 30.

type ws = {
  fd : Unix.file_descr;
  tls : Ol_tls.conn option;
  inbuf : Buffer.t;
  mutable need : int; (* bytes the frame at the start of [inbuf] takes, as far as it has said *)
  outq : Outq.t;
  mutable out_since : float;
  mutable last_rx : float;
  mutable last_ping : float;
  frag : Buffer.t;
  mutable frag_op : int; (* the opcode of the message whose fragments are coming, 0 for none *)
  mutable msg_since : float; (* when the message that is coming began, 0 for none *)
  mutable held : int; (* its bytes in [total_inbuf] *)
  mutable synced : bool; (* has had its snapshot of the shared state *)
  mutable closing : bool;
}

let new_ws ?tls ?(outq = Outq.create ()) fd =
  let now = Unix.gettimeofday () in
  { fd; tls; inbuf = Buffer.create 256; need = 0; outq; out_since = now; last_rx = now; last_ping = now;
    frag = Buffer.create 64; frag_op = 0; msg_since = 0.; held = 0; synced = false; closing = false }

(* what [w] holds of messages that have not come whole counts with the HTTP
   requests' ([OL_MAX_TOTAL_INBUF]) *)
let ws_hold w n =
  total_inbuf := max 0 (!total_inbuf + n - w.held);
  w.held <- n

let conns : (int, ws) Hashtbl.t = Hashtbl.create 16
let closed : int Queue.t = Queue.create ()

(* each connection's descriptor, for the main loop to find it by *)
let ws_by_fd : (Unix.file_descr, int) Hashtbl.t = Hashtbl.create 16

let drop c =
  match Hashtbl.find_opt conns c with
  | Some w ->
      Hashtbl.remove conns c;
      Hashtbl.remove ws_by_fd w.fd;
      ws_hold w 0;
      Io.forget w.fd;
      peer_drop w.fd;
      (try Unix.close w.fd with _ -> ());
      Queue.add c closed
  | None -> ()

(* Non-blocking flush of a WebSocket's outbound buffer so a slow client never
   freezes the single-threaded event loop. *)
let ws_flush c (w : ws) =
  let before = Outq.pending w.outq in
  match Outq.flush w.outq w.fd with
  | exception Unix.Unix_error _ -> drop c
  | () ->
      if Outq.pending w.outq < before then w.out_since <- Unix.gettimeofday ();
      Io.touch w.fd;
      if w.closing && Outq.is_empty w.outq then drop c

let ws_put c w wire =
  if Outq.is_empty w.outq then w.out_since <- Unix.gettimeofday ();
  Outq.add w.outq wire;
  ws_flush c w

let send_ws_raw c encoded =
  if encoded <> "" then
    match Hashtbl.find_opt conns c with
    | Some w when not w.closing -> (
        let encrypted =
          match w.tls with
          | None -> Some encoded
          | Some tc -> (try Some (Ol_tls.encrypt tc encoded) with Failure _ -> None)
        in
        match encrypted with
        | None -> drop c
        | Some "" -> ()
        | Some wire when Outq.pending w.outq + String.length wire > max_ws_outq -> drop c
        | Some wire -> ws_put c w wire)
    | _ -> ()

let send_ws c text = send_ws_raw c (Websocket.encode text)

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
      let ms = (Unix.gettimeofday () -. t0) *. 1000. in
      let kind =
        match ev with
        | EvClock _ -> "clock" | EvBoot _ -> "boot" | EvExtern _ -> "port" | EvWsOpen _ -> "ws_open"
        | EvWsClose _ -> "ws_close" | EvWsMsg _ -> "ws_msg" | EvHttp _ -> "http"
      in
      Metrics.tick ~kind ~ok:(match res with Committed _ -> true | Failed _ -> false) ms;
      (match res with
       | Failed msg -> Metrics.log ~n:st.ticks ~kind ~what ~ms ~facts:st.nfacts ~stored:note ~failed:msg ()
       | Committed _ when note <> "" || not quiet -> Metrics.log ~n:st.ticks ~kind ~what ~ms ~facts:st.nfacts ~stored:note ()
       | Committed _ -> ());
      and_then ())

let ws_message st c text =
  let rid = next_rid st in
  ws_tick st ~what:(Printf.sprintf "ws #%d %s" c (Metrics.short text)) ~quiet:true rid
    (EvWsMsg (Zint.z_of_int rid, now_z (), Zint.z_of_int c, text))

let ws_closed st c =
  let rid = next_rid st in
  ws_tick st ~what:(Printf.sprintf "ws #%d closed" c) ~quiet:false rid
    (EvWsClose (Zint.z_of_int rid, now_z (), Zint.z_of_int c))

(* What connection [c] sees of a shared relation: all of it, or its scope. *)
let view_of st r c db =
  match List.assoc_opt r st.program.Elab.scopes with
  | Some (v, i) -> scoped (Lexer.intern r) (Lexer.intern v) i (Zint.z_of_int c) db
  | None -> db

(* The frames whole in a connection's buffer: one tick per complete text
   message. They are read in place, and what is left is moved once, so a
   buffer full of small frames costs its length. *)
let ws_frames st c w =
  if Buffer.length w.inbuf > 0 && Buffer.length w.inbuf >= w.need then begin
    let s = Buffer.contents w.inbuf in
    let len = String.length s in
    w.need <- 0;
    let rec go off =
      if off >= len || w.closing || not (Hashtbl.mem conns c) then off
      else
        match Websocket.parse_at s off with
        | `Need n -> w.need <- n; off
        | `Frame (f, used) ->
            (match f.Websocket.opcode with
             | 0 | 1 | 2 ->
                 if (f.opcode = 0) <> (w.frag_op <> 0) then raise (Websocket.Protocol "a fragment out of place");
                 if f.opcode <> 0 then w.frag_op <- f.opcode;
                 if Buffer.length w.frag + String.length f.payload > Websocket.max_payload then
                   raise (Websocket.Protocol "message too large");
                 if f.fin then begin
                   let text =
                     if Buffer.length w.frag = 0 then f.payload else (Buffer.add_string w.frag f.payload; Buffer.contents w.frag)
                   in
                   Buffer.reset w.frag;
                   let op = w.frag_op in
                   w.frag_op <- 0;
                   if op = 1 then ws_message st c text
                 end
                 else Buffer.add_string w.frag f.payload
             | 8 ->
                 send_ws_raw c (Websocket.encode ~opcode:8 "");
                 w.closing <- true;
                 if Outq.is_empty w.outq then drop c
             | 9 -> send_ws_raw c (Websocket.encode ~opcode:10 f.payload)
             | _ -> ());
            if w.frag_op = 0 then w.msg_since <- 0.;
            go (off + used)
    in
    let off = go 0 in
    if off > 0 then begin
      Buffer.reset w.inbuf;
      if off < len then Buffer.add_substring w.inbuf s off (len - off)
    end
  end;
  if Hashtbl.mem conns c then begin
    ws_hold w (Buffer.length w.inbuf + Buffer.length w.frag);
    if w.held = 0 && w.frag_op = 0 then w.msg_since <- 0.
    else if w.msg_since = 0. then w.msg_since <- Unix.gettimeofday ();
    if !total_inbuf > max_total_inbuf then begin
      Printf.printf "ws #%d: dropped, unfinished requests and messages hold more than %d bytes\n%!" c max_total_inbuf;
      drop c
    end
  end

(* [early]: what the client sent after its request without waiting for the
   answer; [outq]: what the connection has still to write *)
let ws_open ?tls ?outq ?(early = "") ?(and_then = ignore) st fd key =
  let resp = Websocket.handshake_response key in
  let encrypted =
    match tls with
    | None -> Some resp
    | Some tc -> (try Some (Ol_tls.encrypt tc resp) with Failure _ -> None)
  in
  match encrypted with
  | None ->
      Io.forget fd;
      peer_drop fd;
      (try Unix.close fd with _ -> ())
  | Some wire ->
      let c = next_rid st in
      let w = new_ws ?tls ?outq fd in
      Hashtbl.replace conns c w;
      Hashtbl.replace ws_by_fd fd c;
      ws_put c w wire;
      Io.touch fd;
      ws_tick st ~what:(Printf.sprintf "ws #%d opened" c) ~quiet:false c (EvWsOpen (Zint.z_of_int c, now_z (), Zint.z_of_int c))
        ~and_then:(fun () ->
          (* Shared state (Replica.v): every fact right after this tick, then the
             changes of each later tick (sent by [after_commit] to synced
             connections only). *)
          (match Hashtbl.find_opt conns c with
           | Some w ->
               let b = Buffer.create 256 in
               List.iter
                 (fun (r, _) ->
                   (* [Carried.snap_step_correct]: [snapshot_texts r (view_of st r c (db_of st))] *)
                   let sc = match List.assoc_opt r st.program.Elab.scopes with Some (v, i) -> Some (Lexer.intern v, i) | None -> None in
                   List.iter (fun msg -> Buffer.add_string b (Websocket.encode msg)) (Cur.snap st.cur (Lexer.intern r) sc c))
                 st.program.Elab.shares;
               send_ws_raw c (Buffer.contents b);
               w.synced <- true
           | None -> ());
          and_then c);
      if early <> "" && Hashtbl.mem conns c then begin
        Buffer.add_string w.inbuf early;
        try ws_frames st c w with Websocket.Protocol _ -> drop c
      end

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
        (* Fast path: when nothing changed in state, no shared view changed. *)
        if Cur.adds sp = [] && Cur.dels sp = [] then ()
        else
          let cs = Hashtbl.fold (fun c w acc -> if w.synced then c :: acc else acc) conns [] in
          if cs <> [] then begin
            let opens, per = texts sp cs in
            (* Pre-encode open messages once across all synced connections. *)
            if opens <> [] then begin
              let b = Buffer.create 256 in
              List.iter (fun msg -> Buffer.add_string b (Websocket.encode msg)) opens;
              let raw_opens = Buffer.contents b in
              List.iter (fun c -> send_ws_raw c raw_opens) cs
            end;
            List.iter
              (fun (c, ts) ->
                if ts <> [] && synced c then begin
                  let b = Buffer.create 256 in
                  List.iter (fun msg -> Buffer.add_string b (Websocket.encode msg)) ts;
                  send_ws_raw c (Buffer.contents b)
                end)
              per
          end
  end

(* New bytes from a connection: one tick per complete text message. *)
let ws_read st c w =
  match Unix.read w.fd ws_read_buf 0 65536 with
  | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()
  | exception _ -> drop c
  | 0 -> drop c
  | k -> (
      let fed_ok =
        match w.tls with
        | None ->
            if Buffer.length w.inbuf + k > max_ws_inbuf then false
            else (Buffer.add_subbytes w.inbuf ws_read_buf 0 k; true)
        | Some tc -> (
            try
              Ol_tls.feed tc ws_read_buf 0 k;
              let rec drain_tls () =
                match Ol_tls.read tc 65536 with
                | Ol_tls.Data s ->
                    if Buffer.length w.inbuf + String.length s > max_ws_inbuf then raise Exit
                    else (Buffer.add_string w.inbuf s; drain_tls ())
                | Ol_tls.Want_io -> ()
                | Ol_tls.Eof -> raise Exit
              in
              drain_tls ();
              let extra = Ol_tls.take_out tc in
              if extra <> "" then ws_put c w extra;
              true
            with Failure _ | Exit -> false)
      in
      if not fed_ok then drop c
      else begin
        w.last_rx <- Unix.gettimeofday ();
        if Hashtbl.mem conns c then try ws_frames st c w with Websocket.Protocol _ -> drop c
      end)

(* A database written for another shape of the state (Storage.migration):
   one tick, from the state relations that did not change, with the old facts
   of the others as inputs ([input old_todo(...) from stored todo]); the
   program's next rules make the new state. Its properties are proved for
   those rules like for any (given what the program says of the old facts,
   which is checked here first), and load_state checks the result as it checks
   any stored state. *)
let rec migrate (p : Elab.program) path =
  if p.Elab.stored <> [] && Sys.file_exists path then
    Fun.protect ~finally:(Storage.lock path) (fun () -> migrate_locked p path)

(* what stops it is [Storage.Error]: of ol run, or of one hosted instance *)
and migrate_locked p path =
  let refuse fmt = Printf.ksprintf (fun s -> raise (Storage.Error s)) fmt in
  match Storage.migration path p with
  | None -> ()
  | Some m ->
      let decls = p.Elab.prog.decls in
      let bad = List.filter (fun f -> not (db_okb decls [ f ] && inv_check p.Elab.contracts (norm m.Storage.old) [ f ])) m.Storage.old in
      if bad <> [] then
        refuse "%s: the stored facts break what the program says of them (always ... of the inputs that read them); %d fact%s, e.g.:%s"
          path (List.length bad) (if List.length bad = 1 then "" else "s")
          (String.concat "" (List.filteri (fun i _ -> i < 5) (List.map (fun f -> "\n  " ^ Zint.show_fact f) bad)));
      List.iter
        (fun (r, ks) ->
          if not (key_check (norm m.Storage.old) r ks) then
            refuse "%s: the stored facts break key %s, which the program says they meet: two facts share it" path r)
        p.Elab.stored_keys;
      let rid = m.Storage.last_rid + 1 in
      let z = Zint.z_of_int rid in
      let declared r = List.mem_assoc r p.Elab.rels in
      let inputs =
        m.Storage.old
        @ (if declared "tick" then [ ("tick", [ VInt z ]) ] else [])
        @ if declared "time" then [ ("time", [ VInt z; VInt (Zint.z_of_int (int_of_float (Unix.gettimeofday () *. 1000.))) ]) ] else []
      in
      (match Olart.input_error p.Elab.input_contracts p.Elab.input_keys inputs with
       | Some error -> refuse "%s: migration refused: %s" path error
       | None -> ());
      match tick 100_000 p.Elab.prog (add_facts m.Storage.kept []) (add_facts inputs []) with
      | None -> refuse "%s: migrating it did not reach a fixpoint" path
      | Some (state', _) ->
          m.Storage.commit state' rid;
          let count r db = List.length (List.filter (fun (r', _) -> r' = r) db) in
          Printf.printf "%s: migrated %s (%d old facts read; now %s)\n%!" path (String.concat ", " m.Storage.changed)
            (List.length m.Storage.old)
            (String.concat ", " (List.map (fun t -> Printf.sprintf "%d %s" (count t state') t) m.Storage.changed))

(* [tick] works on a strictly sorted state and keeps it so
   (Termination.tick_state_sorted); [add_facts _ []] establishes that. *)
(* The program to run, with views evaluated only for the keys a tick asks
   about (Demand_plan, opt-in: OL_DEMAND=1): the same states and outputs on
   every run from facts of state relations with facts of input relations
   ([ticks_dm]), as [load_state] and [input_ok] see to. Checks made while it
   runs about views it may not have use the first ([as_checked]). Not
   for a sandbox, a certificate or a cost bound: those speak of the program
   as it was checked. *)
let on_demand (p : Elab.program) =
  if Sys.getenv_opt "OL_DEMAND" <> Some "1" || !Elab.sandbox || !certified_mode then p
  else begin
    let q = Demand_plan.prog ~say:(fun l -> Printf.printf "%s\n%!" l) p.Elab.prog in
    if q != p.Elab.prog then rewritten := (q, p.Elab.prog) :: !rewritten;
    { p with Elab.prog = q }
  end

let load_state (p : Elab.program) ~db_path =
  let mk db last_rid store =
    (* The proofs cover runs that start from a state of state facts only
       (Static.reach_keys, Live: as the compiler checks of init facts); a
       stored state has to be one too. *)
    let not_state = List.filter (fun f -> not (has_role p.Elab.prog.decls State f)) db in
    if not_state <> [] then begin
      Printf.eprintf "the stored state has facts of relations that are not state in this program; %d fact%s, e.g.:\n"
        (List.length not_state) (if List.length not_state = 1 then "" else "s");
      List.iteri (fun i f -> if i < 5 then Printf.eprintf "  %s\n" (Zint.show_fact f)) not_state;
      exit 1
    end;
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
  | None -> mk p.Elab.init (first_rid ()) None
  | Some path ->
      migrate p path;
      let store, stored, last_rid, fresh = Storage.open_db path p in
      if fresh then begin
        (* A new database starts from the program's init facts. *)
        let st = mk p.Elab.init (first_rid ()) (Some store) in
        let last_rid = st.last_rid in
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
    msgs_out = c.Elab.msgs_out; report; keys = c.Elab.keys; answers = c.Elab.answers;
    input_contracts = c.Elab.input_contracts; input_keys = c.Elab.input_keys }

(* A server program as another host gets it (Olart.server): compiled and
   proved here, once; the host only runs it (runtime/cloudflare). *)
let server_artifact (p : Elab.program) : Olart.server =
  let report =
    [ Printf.sprintf "%d relations, %d rules; verified checker accepted" (List.length p.Elab.rels) p.Elab.nrules ]
    @ List.map
        (fun ((d : Ast.prop_decl), n) -> Printf.sprintf "proved: %s (%d rule%s)" d.ptext n (if n = 1 then "" else "s"))
        p.Elab.prop_report
    @ List.filter (fun l -> String.length l > 7 && String.sub l 0 7 = "proved:") p.Elab.keys_report
  in
  { Olart.sprog = p.Elab.prog; sinit = p.Elab.init; smsgs_in = p.Elab.msgs_in; smsgs_out = p.Elab.msgs_out;
    sexts = p.Elab.exts; scontracts = p.Elab.contracts; sshares = p.Elab.shares; sscopes = p.Elab.scopes;
    skeys = p.Elab.keys; sanswers = p.Elab.answers; sstate_keys = p.Elab.state_keys; sprops = p.Elab.props;
    snets =
      List.map
        (fun (n : Elab.net_info) ->
          { Olart.nname = n.Elab.net_name; nmethod = n.Elab.net_method; nurl = n.Elab.net_url;
            nheaders =
              List.map
                (fun (h, parts) -> (h, List.map (function Ast.NLit t -> (false, t) | Ast.NSecret k -> (true, k)) parts))
                n.Elab.net_headers;
            nfixed = n.Elab.net_fixed; nfields = List.map fst n.Elab.net_fields;
            nbody = Option.value ~default:"" n.Elab.net_body; nblob = Option.value ~default:"" n.Elab.net_blob;
            nstream = Option.value ~default:"" n.Elab.net_stream })
        p.Elab.nets;
    sreport = report; sjsons = p.Elab.jsons; scaps = p.Elab.caps; sports_out = p.Elab.ports_out; sports_in = p.Elab.ports_in;
    sinput_contracts = p.Elab.input_contracts; sinput_keys = p.Elab.input_keys }

(* ---------- ports ----------

   A port is a handler process the platform runs ([extern media = "cmd".]).
   Facts of [output r(rid, ...) to media] are written to its standard input,
   and each message it writes to its standard output becomes an event
   (Platform.EvExtern) and so a tick, its facts [input r(rid, ...) from
   media] decoded by the verified decoder and let in only if they meet their
   contract. Both directions use the wire format of client messages
   (Protocol.encode: "name field field ..."), each message framed as its
   length in bytes, a newline, then the message. *)

type port = {
  pname : string;
  shown : string; (* what runs, for the log *)
  spawn : Unix.file_descr -> Unix.file_descr -> int; (* starts the handler on these two, its pid *)
  nets : (string * net_shape) list; (* the net port's contracts *)
  waiting : (string, int) Hashtbl.t; (* its requests that have no reply yet, as sent, and how many of each *)
  mutable ppid : int;
  mutable to_h : Unix.file_descr;
  mutable from_h : Unix.file_descr;
  mutable state : port_state;
  mutable gen : int; (* how many times it has been started *)
  mutable started : float;
  mutable wait : float; (* seconds before it is started again *)
  mutable fails : int; (* how many times in a row it ended within a minute *)
  mutable deaf : bool; (* it has closed its input *)
  inbuf : Buffer.t;
  mutable need : int; (* bytes the message at the start of [inbuf] takes, as far as it has said *)
  outq : Outq.t; (* messages it has not read yet *)
  mutable dropped : int; (* how many did not fit since the queue was last empty *)
}

and port_state =
  | Up
  | Ending of { since : float; broken : bool; mutable killed : bool } (* its pipes are closed, it has not exited yet *)
  | Down of float (* started again then *)
  | Finished (* it exited by itself, with code 0, or failed too often *)

and net_shape = { arity : int (* fields the program fills in *); streamed : bool }

let ports : port list ref = ref []

(* Events that say a request got no reply, for a net port that ended with
   requests open: the main loop runs their ticks. *)
let port_events : (port * string) Queue.t = Queue.create ()

(* how many times in a row a handler is started again before the server gives
   it up; 0: never *)
let port_restarts =
  match Option.bind (Sys.getenv_opt "OL_PORT_RESTARTS") int_of_string_opt with Some n when n >= 0 -> n | _ -> 20

(* what a handler that does not read its messages may leave waiting *)
let max_port_queue =
  match Option.bind (Sys.getenv_opt "OL_MAX_PORT_QUEUE") int_of_string_opt with Some n when n > 0 -> n | _ -> 64 lsl 20

let frame text = string_of_int (String.length text) ^ "\n" ^ text

(* The platform's net port ([to net] requests): runtime/ports/olnet.py,
   given each request's contract. It makes the requests (filling in the
   method, URL, headers, secrets and fixed fields itself) and sends each
   reply back as NAME_reply.

   A streamed reply (reply stream sse / lines) comes back one piece at a
   time, as NAME_chunk messages: the port holds one piece of a stream, and
   reads no more of it from the network until the server has run that
   piece's tick. The server says so with "%ack", one for each message the
   port sent, in the order they were sent (after the tick's own outputs, so
   a NAME_stop the tick made reaches the port first). A piece is at most
   [frame] bytes: the size of a value in a sandbox, so its tick is within
   the tick bound. *)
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
    Printf.sprintf "%s:{\"method\":%s,\"url\":%s,\"headers\":%s,\"fixed\":%s,\"fields\":%s,\"body\":%s,\"blob\":%s,\"stream\":%s,\"frame\":%d}" (jstr n.Elab.net_name)
      (jstr n.Elab.net_method) (jstr n.Elab.net_url)
      (list (fun (h, parts) -> "[" ^ jstr h ^ "," ^ list part parts ^ "]") n.Elab.net_headers)
      (list (fun (f, v) -> "[" ^ jstr f ^ "," ^ value v ^ "]") n.Elab.net_fixed)
      (list (fun (f, _) -> jstr f) n.Elab.net_fields)
      (match n.Elab.net_body with Some t -> jstr t | None -> "null")
      (match n.Elab.net_blob with Some f -> jstr f | None -> "null")
      (match n.Elab.net_stream with Some k -> jstr k | None -> "null")
      (match !limits with Some l -> max 1 (min l.vsize (1 lsl 20)) | None -> 1 lsl 20)
  in
  let script = Ol_assets.olnet_path () in
  let py = Ol_assets.python_executable () in
  let contracts_json = "{" ^ String.concat "," (List.map msg p.Elab.nets) ^ "}" in
  let grants_opt =
    if not !Elab.sandbox then None
    else
      Some
        ("{"
         ^ String.concat ","
             (List.map (fun (k, h) -> jstr k ^ ":" ^ jstr (String.lowercase_ascii h))
                (Option.value ~default:[] !Elab.secret_grants))
         ^ "}")
  in
  (py, script, contracts_json, grants_opt)

let port_start h =
  let in_r, in_w = Unix.pipe ~cloexec:true () in
  let out_r, out_w = Unix.pipe ~cloexec:true () in
  let close = List.iter (fun fd -> try Unix.close fd with _ -> ()) in
  let pid = try h.spawn in_r out_w with e -> close [ in_r; in_w; out_r; out_w ]; raise e in
  close [ in_r; out_w ];
  Ol_platform.set_nonblock_pipe in_w;
  h.ppid <- pid;
  h.to_h <- in_w;
  h.from_h <- out_r;
  h.state <- Up;
  h.gen <- h.gen + 1;
  h.started <- Unix.gettimeofday ();
  h.deaf <- false;
  h.need <- 0;
  Buffer.reset h.inbuf;
  Io.touch out_r;
  Printf.printf "port %s: started %s (pid %d)\n%!" h.pname h.shown pid

(* The environment of a port's handler: what programs in general rely on
   (where things are, the locale, certificates, the interpreters' own
   settings), and not the rest of the server's, which may hold any
   credential of whoever runs it. The operator names what a handler needs
   beyond that in OL_PORT_ENV: NAME for every handler, PORT:NAME for one,
   * for everything. The net port gets its own settings, and [secrets]. *)
let usual_env =
  [ "PATH"; "HOME"; "USER"; "LOGNAME"; "SHELL"; "PWD"; "LANG"; "LANGUAGE"; "TZ"; "TERM"; "TMPDIR"; "TMP"; "TEMP";
    "LD_LIBRARY_PATH"; "DYLD_LIBRARY_PATH"; "VIRTUAL_ENV"; "CONDA_PREFIX"; "NODE_PATH"; "NODE_OPTIONS"; "JAVA_HOME";
    "SSL_CERT_FILE"; "SSL_CERT_DIR"; "REQUESTS_CA_BUNDLE"; "CURL_CA_BUNDLE"; "NODE_EXTRA_CA_CERTS";
    (* Windows' own *)
    "SYSTEMROOT"; "SYSTEMDRIVE"; "WINDIR"; "COMSPEC"; "PATHEXT"; "OS"; "APPDATA"; "LOCALAPPDATA"; "PROGRAMDATA";
    "ALLUSERSPROFILE"; "PUBLIC"; "USERPROFILE"; "USERNAME"; "USERDOMAIN"; "COMPUTERNAME"; "HOMEDRIVE"; "HOMEPATH";
    "NUMBER_OF_PROCESSORS" ]

let usual_prefix = [ "LC_"; "XDG_"; "PYTHON"; "PROGRAMFILES"; "COMMONPROGRAMFILES"; "PROCESSOR_" ]
let proxies = [ "HTTP_PROXY"; "HTTPS_PROXY"; "ALL_PROXY"; "NO_PROXY" ]

let port_env ~name ~secrets =
  let split s = List.filter (( <> ) "") (List.map String.trim (String.split_on_char ',' s)) in
  let same = if Sys.win32 then fun a b -> String.uppercase_ascii a = String.uppercase_ascii b else ( = ) in
  let named =
    List.filter_map
      (fun e ->
        match String.index_opt e ':' with
        | None -> if name = "%net" then None else Some e
        | Some i -> if String.sub e 0 i = name then Some (String.sub e (i + 1) (String.length e - i - 1)) else None)
      (split (Option.value ~default:"" (Sys.getenv_opt "OL_PORT_ENV")))
  in
  let passes k v =
    let up = String.uppercase_ascii k in
    let k' = if Sys.win32 then up else k in
    let starts = List.exists (fun prefix -> String.starts_with ~prefix k') in
    List.mem k' usual_env || starts usual_prefix
    || (List.mem up proxies && (name = "%net" || not (String.contains v '@'))) (* a proxy's password is a secret *)
    || (name = "%net" && (starts [ "OL_NET_" ] || List.exists (same k) secrets))
    || List.exists (fun n -> n = "*" || same n k) named
  in
  Array.of_list
    (List.filter
       (fun kv ->
         match String.index_from_opt kv (min 1 (String.length kv)) '=' with
         | Some i -> passes (String.sub kv 0 i) (String.sub kv (i + 1) (String.length kv - i - 1))
         | None -> false)
       (Array.to_list (Unix.environment ())))

(* The secrets the net port may read: those the contracts name. One the
   operator gave for a host (--secret NAME=HOST) goes to no other, in a
   sandbox or not: the compiler refuses a contract that says so, and here
   the port does not get the secret at all. (In a sandbox the port has the
   grants themselves, and refuses any other secret.) *)
let net_secrets (p : Elab.program) =
  let uses =
    List.concat_map
      (fun (n : Elab.net_info) ->
        List.concat_map
          (fun (_, parts) -> List.filter_map (function Ast.NSecret k -> Some (k, Elab.url_host n.Elab.net_url) | _ -> None) parts)
          n.Elab.net_headers)
      p.Elab.nets
  in
  let elsewhere (k, host) =
    match Option.bind !Elab.secret_grants (List.assoc_opt k) with
    | Some h -> String.lowercase_ascii h <> host
    | None -> false
  in
  let kept_back = List.sort_uniq compare (List.map fst (List.filter elsewhere uses)) in
  List.iter
    (fun k -> Printf.printf "the net port does not get the secret %s: a contract sends it to a host it was not given for\n%!" k)
    kept_back;
  List.filter (fun k -> not (List.mem k kept_back)) (List.sort_uniq compare (List.map fst uses))

let start_ports (p : Elab.program) ~dir =
  (* the platform's other ports ("%blobs", "%access") are provided by the
     Cloudflare host (runtime/cloudflare); ol run has none of them yet *)
  List.iter
    (fun (name, cmd) ->
      if cmd <> "%net" && String.length cmd > 0 && cmd.[0] = '%' then begin
        Printf.eprintf "port %s: %s is a port of the Cloudflare host (ol build cloudflare); ol run does not provide it\n"
          name cmd;
        exit 1
      end)
    p.Elab.externs;
  ports :=
    List.map
      (fun (name, cmd) ->
        let shown = if name = "%net" then "the net port (" ^ String.concat ", " (List.map (fun n -> n.Elab.net_name) p.Elab.nets) ^ ")" else cmd in
        let env = port_env ~name ~secrets:(if name = "%net" then net_secrets p else []) in
        let spawn =
          if name = "%net" then
            let py, script, contracts_json, grants_opt = net_command p in
            let argv =
              match grants_opt with
              | None -> [| py; script; contracts_json |]
              | Some g -> [| py; script; contracts_json; g |]
            in
            fun in_r out_w -> Unix.create_process_env py argv env in_r out_w Unix.stderr
          else if Sys.win32 then
            let comspec = Option.value ~default:"cmd.exe" (Sys.getenv_opt "COMSPEC") in
            (* from [dir], not by a cd in the command: the quotes around the
               path would reach cmd.exe escaped, which it does not read *)
            fun in_r out_w ->
              let back = Sys.getcwd () in
              Sys.chdir dir;
              Fun.protect ~finally:(fun () -> Sys.chdir back) (fun () ->
                Unix.create_process_env comspec [| comspec; "/c"; cmd |] env in_r out_w Unix.stderr)
          else
            fun in_r out_w ->
              Unix.create_process_env "/bin/sh" [| "/bin/sh"; "-c"; "cd " ^ Filename.quote dir ^ " && exec " ^ cmd |] env in_r out_w Unix.stderr
        in
        let nets =
          if name <> "%net" then []
          else
            List.map
              (fun (n : Elab.net_info) -> (n.Elab.net_name, { arity = List.length n.Elab.net_fields; streamed = n.Elab.net_stream <> None }))
              p.Elab.nets
        in
        let h =
          { pname = name; shown; spawn; nets; waiting = Hashtbl.create 16; ppid = 0; to_h = Unix.stdin; from_h = Unix.stdin;
            state = Down 0.; gen = 0; started = 0.; wait = 1.; fails = 0; deaf = false; inbuf = Buffer.create 256; need = 0;
            outq = Outq.create (); dropped = 0 }
        in
        port_start h;
        h)
      p.Elab.externs

(* Messages wait in the port's queue until its handler reads them: the
   server never waits for a handler. *)
let port_flush h =
  if h.state = Up && not h.deaf then
    match Outq.flush h.outq h.to_h with
    | () ->
        Io.touch h.to_h;
        if Outq.is_empty h.outq && h.dropped > 0 then begin
          Printf.printf "port %s: its handler reads again; %d messages to it were dropped\n%!" h.pname h.dropped;
          h.dropped <- 0
        end
    | exception Unix.Unix_error _ ->
        Printf.printf "port %s: cannot write\n%!" h.pname;
        Io.touch h.to_h;
        h.deaf <- true;
        Outq.clear h.outq

(* [text] (NAME field ...) from the end of its name on, over [k] fields: where
   they end. A string is its length, a colon and its bytes; the others have
   no space. *)
let skip_fields text i k =
  let len = String.length text in
  let rec field i k =
    if k = 0 then Some i
    else if i >= len || text.[i] <> ' ' then None
    else
      let rec digits j = if j < len && text.[j] >= '0' && text.[j] <= '9' then digits (j + 1) else j in
      let j = digits (i + 1) in
      if j < len && text.[j] = ':' then
        match int_of_string_opt (String.sub text (i + 1) (j - i - 1)) with
        | Some n when n >= 0 && n <= len - j - 1 -> field (j + 1 + n) (k - 1)
        | _ -> None
      else field (Option.value ~default:len (String.index_from_opt text j ' ')) (k - 1)
  in
  field i k

let name_end text = Option.value ~default:(String.length text) (String.index_opt text ' ')

(* A request sent to the net port is open until its NAME_reply comes, which
   repeats its fields. A stream's fields are open once, however often it is
   asked for. *)
let net_opened h text =
  match List.assoc_opt (String.sub text 0 (name_end text)) h.nets with
  | None -> () (* NAME_stop *)
  | Some n ->
      let k = Option.value ~default:0 (Hashtbl.find_opt h.waiting text) in
      if not (n.streamed && k > 0) then Hashtbl.replace h.waiting text (k + 1)

let net_answered h text =
  let i = name_end text in
  let name = String.sub text 0 i in
  if String.ends_with ~suffix:"_reply" name then
    let base = String.sub name 0 (i - 6) in
    match List.assoc_opt base h.nets with
    | None -> ()
    | Some n -> (
        match skip_fields text i n.arity with
        | None -> ()
        | Some j -> (
            let key = base ^ String.sub text i (j - i) in
            match Hashtbl.find_opt h.waiting key with
            | Some k when k > 1 -> Hashtbl.replace h.waiting key (k - 1)
            | _ -> Hashtbl.remove h.waiting key))

(* the event of a request that gets no reply: status 0, and why *)
let net_unanswered h text why =
  let i = name_end text in
  if List.mem_assoc (String.sub text 0 i) h.nets then
    Queue.add
      ( h,
        Printf.sprintf "%s_reply%s 0 %d:%s" (String.sub text 0 i) (String.sub text i (String.length text - i))
          (String.length why) why )
      port_events

(* the port has ended: whatever it was given and has not answered gets no
   reply. What it had not begun to read it gets when it is started again,
   without the acknowledgements, which were for its predecessor. *)
let net_ended h =
  Outq.restart h.outq;
  let queued = List.filter (( <> ) (frame "%ack")) (Outq.to_list h.outq) in
  Outq.clear h.outq;
  List.iter (Outq.add h.outq) queued;
  let left = Hashtbl.create 16 in
  let count t f = Option.value ~default:0 (Hashtbl.find_opt t f) in
  List.iter (fun f -> Hashtbl.replace left f (count left f + 1)) queued;
  let was = Hashtbl.fold (fun text k acc -> (text, k) :: acc) h.waiting [] in
  Hashtbl.reset h.waiting;
  List.iter
    (fun (text, k) ->
      let kept = min k (count left (frame text)) in
      if kept > 0 then Hashtbl.replace h.waiting text kept;
      for _ = kept + 1 to k do net_unanswered h text "the net port ended before it had a reply" done)
    (List.sort compare was)

(* the handler is not started again: nothing will read what waits for it *)
let port_finish h =
  h.state <- Finished;
  Hashtbl.iter (fun text k -> for _ = 1 to k do net_unanswered h text "the net port is not running" done) h.waiting;
  Hashtbl.reset h.waiting;
  Outq.clear h.outq

let port_send h text =
  let why =
    if h.state = Finished then Some "its handler has finished"
    else if h.deaf then Some "its handler has closed its input"
    else if Outq.pending h.outq > 0 && Outq.pending h.outq + String.length text > max_port_queue then
      Some (Printf.sprintf "its handler has not read the %d bytes waiting for it" (Outq.pending h.outq))
    else None
  in
  match why with
  | Some why ->
      if h.dropped = 0 then Printf.printf "port %s: messages to it are dropped: %s\n%!" h.pname why;
      h.dropped <- h.dropped + 1;
      net_unanswered h text "the net port is not taking requests"
  | None ->
      Outq.add h.outq (frame text);
      net_opened h text;
      port_flush h

let send_ports (p : Elab.program) (out : db) =
  List.iter
    (fun (r, vs) ->
      match (List.assoc_opt r p.Elab.ports_out, vs) with
      | Some port, _ :: fields -> (
          match List.find_opt (fun x -> x.pname = port) !ports with
          | Some h -> port_send h (encode r fields)
          | None -> ())
      | _ -> ())
    out

(* The handler's pipes are closed: because it exited, or, with [broken],
   because what it sends cannot be read any more. How it ends decides what
   comes next ([port_poll]). *)
let port_end ?broken h =
  Option.iter (fun why -> Printf.printf "port %s: %s; its handler is stopped\n%!" h.pname why) broken;
  List.iter (fun fd -> Io.forget fd; try Unix.close fd with _ -> ()) [ h.from_h; h.to_h ];
  if broken <> None && not Sys.win32 then (try Unix.kill h.ppid Sys.sigterm with _ -> ());
  h.state <- Ending { since = Unix.gettimeofday (); broken = broken <> None; killed = false };
  if h.nets <> [] then net_ended h else Outq.restart h.outq

(* A handler that failed is started again, after 1 second, then 2, up to 60
   if it keeps failing, and given up after OL_PORT_RESTARTS (20) times in a
   row. It gets the messages it had not begun to read; those it had are not
   sent twice. One that exited with code 0 has finished; the net port never
   does, by itself. *)
let port_again h now =
  if now -. h.started > 60. then (h.wait <- 1.; h.fails <- 0);
  h.fails <- h.fails + 1;
  if h.fails > port_restarts then begin
    Printf.printf "port %s: its handler failed %d times in a row and is not started again\n%!" h.pname h.fails;
    port_finish h
  end
  else begin
    Printf.printf "port %s: its handler is started again in %g s%s\n%!" h.pname h.wait
      (if h.fails = 1 && h.nets = [] then " (it gets the usual environment variables only: OL_PORT_ENV names others)" else "");
    h.state <- Down (now +. h.wait);
    h.wait <- Float.min 60. (h.wait *. 2.)
  end

let port_poll now =
  List.iter
    (fun h ->
      match h.state with
      | Up -> if Sys.win32 && not (Outq.is_empty h.outq) then port_flush h
      | Finished -> ()
      | Down at when now < at -> ()
      | Down _ -> (
          try port_start h; port_flush h
          with Unix.Unix_error (e, _, _) ->
            Printf.printf "port %s: cannot start %s: %s\n%!" h.pname h.shown (Unix.error_message e);
            port_again h now)
      | Ending e -> (
          match Unix.waitpid [ Unix.WNOHANG ] h.ppid with
          | 0, _ ->
              if now -. e.since > 5. && not e.killed then begin
                e.killed <- true;
                try Unix.kill h.ppid Sys.sigkill with _ -> ()
              end
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
          | exception Unix.Unix_error _ -> port_again h now
          | _, Unix.WEXITED 0 when not e.broken && not e.killed && h.nets = [] ->
              Printf.printf "port %s: its handler exited (code 0)\n%!" h.pname;
              port_finish h
          | _, how ->
              Printf.printf "port %s: its handler exited%s\n%!" h.pname
                (match how with
                 | Unix.WEXITED n -> Printf.sprintf " (code %d)" n
                 | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> " (stopped by a signal)");
              port_again h now))
    !ports

(* the longest the main loop may sleep: a pipe on Windows does not say when
   it can be written *)
let port_timeout () =
  if not (Queue.is_empty port_events) then 0.
  else if Sys.win32 && List.exists (fun h -> h.state = Up && not (Outq.is_empty h.outq)) !ports then 0.01 else infinity

let max_port_frame = 16 lsl 20

(* The complete messages in a port's buffer, oldest first, and what is wrong
   with what follows them, if it cannot be a message. Where the next one
   starts is then unknown, and the text of a message could pass for one, so
   the handler is not read any further. *)
let take_frames h =
  if Buffer.length h.inbuf < h.need then ([], None)
  else begin
    let s = Buffer.contents h.inbuf in
    let len = String.length s in
    h.need <- 0;
    let rec go off acc =
      match String.index_from_opt s off '\n' with
      | None -> (off, acc, if len - off > 20 then Some "it sent something that is not a message" else None)
      | Some i -> (
          match parse_content_length (String.sub s off (i - off)) with
          | None -> (off, acc, Some "it sent something that is not a message")
          | Some n when n > max_port_frame ->
              (off, acc, Some (Printf.sprintf "it sent a message of %d bytes, more than %d" n max_port_frame))
          | Some n when len < i + 1 + n -> h.need <- i + 1 + n - off; (off, acc, None)
          | Some n -> go (i + 1 + n) (String.sub s (i + 1) n :: acc))
    in
    let off, acc, broken = go 0 [] in
    if off > 0 then begin
      Buffer.reset h.inbuf;
      Buffer.add_substring h.inbuf s off (len - off)
    end;
    (List.rev acc, broken)
  end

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

(* a send may drop its connection: not while the table is walked *)
let dev_broadcast json =
  List.iter (fun c -> send_ws c (dev_prefix ^ json)) (Hashtbl.fold (fun c _ acc -> c :: acc) conns [])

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
        (* the old one stays open until the new one is: if that fails, the old
           program goes on, and stores what it does *)
        let store, facts, _, _ = Storage.open_db ~migrate:true path p in
        Storage.close s;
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

(* A remote worker (Remote): computes the ticks of a server's batches. *)
let serve_worker (p : Elab.program) ~host ~port ~key ~workers =
  if !Elab.sandbox then begin
    prerr_endline "sandbox execution requires the Wasm host (ol run or ol instances), not native remote workers";
    exit 2
  end;
  Gcconf.apply ();
  let pool = if workers > 1 && Pool.available then Some (Pool.create workers) else None in
  (* the outcomes of a tick on state [before] *)
  let ok before inputs state' out = violations p ~before inputs state' out = [] in
  Ol_platform.ignore_sigpipe ();
  Remote.serve_worker p ~host ~port ~key ~pool ~step:(fun s inp ->
    if Olart.input_error p.Elab.input_contracts p.Elab.input_keys inp <> None then None
    else try Some (step_d (ok s) (fuel ()) p.Elab.prog s inp) with _ -> None)

let serve ?dev ?record ?admitted_bounds ?(bind = "0.0.0.0") ?tls ?(dir = ".") ?(workers = 1) ?(remote_workers = []) ?worker_key (p : Elab.program) ~port ~db_path ~client =
  Gcconf.apply ();
  check_platform p;
  let tls_ctx =
    match tls with
    | None -> None
    | Some (cert, key) -> (
        try Some (Ol_tls.create_ctx ~cert ~key)
        with Failure msg -> Printf.eprintf "%s\n%!" msg; exit 2)
  in
  let st =
    try load_state p ~db_path
    with Storage.Error e -> Printf.eprintf "%s\n" e; exit 1
  in
  Ol_platform.ignore_sigpipe ();
  Ol_platform.install_shutdown_handlers ();
  (match !sandbox_limits with
   | Some l when !Elab.sandbox ->
       let refuse msg = Printf.printf "%s; a sandbox does not run it\n%!" msg; exit 1 in
       (* the bound is for incremental ticks with non-recursive strata
          recomputed ([IvmTick.ivm_enabled] false) *)
       if not !incr_on then refuse "the program needs incremental ticks (OL_INCR, partitions)";
       if Sys.getenv_opt "OL_IVM" = Some "1" then refuse "OL_IVM=1 maintains strata, which the bound does not cover";
       (* Admission retains the reference cost model and state/input quotas.
          Execution is Wasm-only, with separate memory and call limits; W is
          not an instruction count or memory bound for the Wasm backend. *)
       gen_on := true;
       Ol_budget.ids_on := false;
       st.cur <- new_cur (fuel ()) p (db_of st);
       if Cur.gen st.cur = None then refuse "the program has no compiled Wasm tick";
       let b = match admitted_bounds with Some b -> b | None -> prepare_sandbox p l !tick_limit in
       let cp=b.sb_cp and keys=b.sb_keys and lims=b.sb_lims and caps=b.sb_caps and sg=b.sb_sg and w=b.sb_w in
       let l = { l with st_facts = state_quota p l.st_facts } in
       let n = Big_int_Z.big_int_of_int in
       Printf.printf "sandbox admission: reference-model cost at most %s steps (CostCheck.sandbox_tick), for at most %d input facts, %d state facts, values of size %d, integers of at most %d; execution is Wasm-only\n%!"
         (Big_int_Z.string_of_big_int w) l.in_facts l.st_facts l.vsize l.int_max;
       if Big_int_Z.gt_big_int w (n !tick_limit) then
         refuse (Printf.sprintf "that is more than the tick limit (%d)" !tick_limit);
       if not (state_okb cp keys lims caps sg (db_of st)) then
         refuse (Printf.sprintf "the stored state is bigger than its quota (%d facts, values of at most %d, integers of at most %d)" l.st_facts l.vsize l.int_max);
       limits := Some l;
       sbox := Some { sb_cp = cp; sb_keys = keys; sb_lims = lims; sb_caps = caps; sb_sg = sg; sb_w = w }
   | _ -> ());
  (* Parallel ticks (Parallel.v); dev mode keeps one tick at a time, since its
     tick history records each tick with the state before it. A sandbox runs
     its ticks one at a time, so that each is checked against its quota. *)
  (* generated code runs on the serial path (parallel batches run full
     ticks), which it outruns: with it, ticks run one at a time *)
  if Cur.gen st.cur <> None && (workers > 1 || remote_workers <> []) then
    Printf.printf "generated code: ticks run one at a time (not in parallel batches)
%!";
  if (workers > 1 || remote_workers <> []) && dev = None && !limits = None && Cur.gen st.cur = None then begin
    if Pool.available then begin
      pool := Some (Pool.create workers);
      Option.iter (fun key -> Remote.connect ~key p remote_workers) worker_key;
      Printf.printf "parallel ticks: up to %d at once (%s)\n%!" workers
        (if p.Elab.pspec = [] then "Parallel.commit_serial" else "across partitions: Partition.sched_serial")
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
    ws_tick st ~what:"boot" ~quiet:false rid (EvBoot (Zint.z_of_int rid, now_z ()))
  end;
  (* A served client program comes with ol.js, the verified core compiled to
     JavaScript (built next to this executable). The platform serves both;
     the program's rules never see these two requests. *)
  let make_assets client =
    match client with
    | None -> []
    | Some c ->
        let js =
          match Ol_assets.find_web_file "olweb.bc.js" with
          | Some p -> p
          | None ->
              Printf.eprintf "ol.js (olweb.bc.js) is missing; build the web runtime or set OL_WEB_DIR\n";
              exit 1
        in
        let read f =
          let ic = open_in_bin f in
          let s = really_input_string ic (in_channel_length ic) in
          close_in ic;
          s
        in
        (* the page renderer, for clients that draw their page with node facts *)
        let dom = Ol_assets.find_web_file "ol_dom.js" in
        let asset ?gz path ctype body =
          (path, (ctype, body, Option.map read gz, "\"" ^ Digest.to_hex (Digest.string body) ^ "\""))
        in
        let gz =
          match Ol_assets.find_web_file "olweb.bc.js.gz" with
          | Some p -> Some p
          | None ->
              let side = js ^ ".gz" in
              if Sys.file_exists side then Some side else None
        in
        let art = client_artifact c in
        let olc = Olart.encode art in
        [ asset ?gz "/ol.js" "text/javascript; charset=utf-8" (read js);
          asset "/client.olc" "text/plain; charset=utf-8" olc ]
        (* the plans ol.js would build from it, built here once (Olart.plan_blob).
           Their format has no integer beyond 32 bits: a program with one (a
           time in milliseconds) is served without, and ol.js builds them *)
        @ (match Olart.plan_blob olc art with
           | blob -> [ asset "/client.plan" "text/plain; charset=utf-8" blob ]
           | exception Failure why ->
               Printf.printf "client.plan is not served (%s): browsers build the plans themselves\n%!" why;
               [])
        (* in a sandbox, it is told so: its URLs may then only lead back here *)
        @ (match dom with
           | Some dom_path ->
               [ asset "/ol-dom.js" "text/javascript; charset=utf-8"
                   ((if !Elab.sandbox then "var OL_SANDBOX = true;\n" else "") ^ read dom_path) ]
           | None -> [])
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
  let sock =
    try Ol_platform.listen_socket ~host:bind ~port ()
    with
    | Failure msg -> Printf.eprintf "%s\n%!" msg; exit 2
    | Unix.Unix_error (e, fn, _) -> Printf.eprintf "%s(%s:%d): %s\n%!" fn bind port (Unix.error_message e); exit 1
  in
  let scheme = if tls_ctx <> None then "https" else "http" in
  let host_port = Ol_platform.format_host_port bind port in
  Printf.printf "listening on %s://%s\n%!" scheme host_port;
  (match Cur.gen st.cur with
   | Some kd ->
       Printf.printf "generated code: ticks run through the compiled module (%s)%s\n%!"
         (match kd with KH -> "tables updated in place" | KHS -> "certified cross-tick Wasm tables" | KM -> "strata skipped when unchanged" | KW -> "strata skipped when unchanged, in place" | KD -> "strata skipped when unchanged, state kept as base and overlays" | KA -> "strata skipped when unchanged, state kept as base and overlays, aggregates kept in stores" | KAK -> "strata skipped when unchanged, state kept as base and overlays, aggregates and pages maintained" | KK -> "strata skipped when unchanged, state kept as base and overlays, pages kept as ordered lists" | KC -> "carried tables")
         (if gen_checking && not !Elab.sandbox then ", each checked against ist_tick" else "")
   | None -> if Gir_hook.enabled then Printf.printf "generated code: no compiled module for this program; ticks run as usual\n%!");
  if dev <> None then Printf.printf "dev tools: %s://%s/_ol/debug (recent ticks, why each fact holds, time travel)\n%!" scheme host_port;
  (* A request read whole from its connection (hconns): answered here, or as
     a tick, whose reply goes out once it is committed. *)
  let local fd = match Hashtbl.find_opt hconns fd with Some h -> h.local | None -> false in
  let http fd (req : request option) =
    try
      match req with
      | Some req when req.meth = "GET" && req.target = "/_ol/healthz" ->
          send fd 200 [ ("Content-Type", "application/json"); ("Cache-Control", "no-store") ]
            (Printf.sprintf "{\"status\":\"ok\",\"version\":%S,\"ticks\":%d}\n" Olart.version st.ticks);
          release fd
      | Some req when not (host_ok req.headers) ->
          Metrics.reply 421;
          send fd 421 text_plain "this server does not go by that name\n";
          release fd
      | Some req when !Metrics.enabled && req.target = "/_ol/metrics" && operator_request ~local:(local fd) req.headers ->
          let gauges =
            [ ("ol_state_facts", "gauge", float st.nfacts);
              ("ol_http_connections", "gauge", float (Hashtbl.length hconns));
              ("ol_ws_connections", "gauge", float (Hashtbl.length conns));
              ("ol_batches_total", "counter", float !batches_n);
              ("ol_ticks_committed_total", "counter", float !committed_n);
              ("ol_ticks_run_again_total", "counter", float !rerun_n);
              ("ol_ticks_brought_up_to_date_total", "counter", float !patched_n);
              ("ol_last_rid", "gauge", float st.last_rid) ]
          in
          send fd 200 [ ("Content-Type", "text/plain; version=0.0.4"); ("Cache-Control", "no-store") ] (Metrics.render ~gauges);
          release fd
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
          release fd
      | Some req when dev <> None && String.length req.target >= 5 && String.sub req.target 0 5 = "/_ol/" ->
          if not (operator_request ~local:(local fd) req.headers) then begin
            send fd 403 text_plain "dev tools are for this machine only, at localhost or a name in OL_HOSTS\n";
            release fd
          end
          else begin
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
               if List.assoc_opt "x-ol-devtools" req.headers <> Some "1" || not (websocket_origin_ok req.headers) then
                 send fd 403 [ ("Content-Type", "text/plain") ] "missing X-OL-Devtools or invalid Origin\n"
               else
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
          release fd
          end
      | Some req
        when (declared st "ws_msg" || st.program.Elab.msgs_in <> [])
             && String.lowercase_ascii (Option.value ~default:"" (List.assoc_opt "upgrade" req.headers))
                = "websocket" -> (
          (* Enforce same-origin WebSocket policy by default (prevents CSWSH);
             explicitly opt out only outside sandbox via OL_WS_ALLOW_CROSS_ORIGIN=1. *)
          let allow_xorigin = (not !Elab.sandbox) && Sys.getenv_opt "OL_WS_ALLOW_CROSS_ORIGIN" = Some "1" in
          let same_origin = websocket_origin_ok req.headers in
          if (not allow_xorigin) && not same_origin then
            (send fd 403 [] "WebSocket connections are only allowed from the same origin\n"; release fd)
          else
          match List.assoc_opt "sec-websocket-key" req.headers with
          | Some key ->
              (* Keep the socket non-blocking so a stalled client cannot freeze the loop. *)
              let ws_tls, outq, early =
                match Hashtbl.find_opt hconns fd with
                | Some h ->
                    let early = Buffer.contents h.inb in
                    total_inbuf := max 0 (!total_inbuf - String.length early);
                    Buffer.reset h.inb;
                    (h.tls, Some h.outq, early)
                | None -> (None, None, "")
              in
              Hashtbl.remove hconns fd;
              ws_open ?tls:ws_tls ?outq ~early st fd key ~and_then:(fun c ->
                  if dev <> None && !dev_status <> "" then send_ws c (dev_prefix ^ !dev_status))
          | None -> send fd 400 [] "missing Sec-WebSocket-Key\n"; release fd)
      | Some req when not (own_site req.meth req.headers || cross_origin_post_allowed ()) ->
          Metrics.reply 403;
          Printf.printf "%s refused: sent by a page of another site (ol run --allow-cross-origin-post lets such requests in)\n%!"
            (Metrics.plain (Metrics.short (req.meth ^ " " ^ req.target)));
          send fd 403 text_plain "a page of another site cannot send this request\n";
          release fd
      | Some req -> handle st fd req
      | None -> send fd 400 [] "bad request\n"; release fd
    with e ->
      Printf.printf "error: %s\n%!" (Printexc.to_string e);
      (match Hashtbl.find_opt hconns fd with
       | Some h when h.phase = `Busy && Outq.is_empty h.outq ->
           (try send fd 500 text_plain "the request failed\n"; release fd with _ -> hconn_close h)
       | Some h -> hconn_close h
       | None -> ())
  in
  (* Reusable read buffers for the single-threaded event loop. *)
  let http_read_buf = Bytes.create 16384 in
  let port_read_buf = Bytes.create 65536 in
  (* bytes have come on an HTTP connection: read them all, and handle a
     request once it is whole (one at a time per connection) *)
  let rec hconn_read (h : hconn) =
    let put out = if out <> "" then (Outq.add h.outq out; hconn_flush h) in
    let rec go () =
      match Unix.read h.hfd http_read_buf 0 16384 with
      | 0 -> `Eof
      | k -> (
          match h.tls with
          | None ->
              if !total_inbuf + k > max_total_inbuf then `Broken
              else begin
                Buffer.add_subbytes h.inb http_read_buf 0 k;
                total_inbuf := !total_inbuf + k;
                if Buffer.length h.inb > max_head + max_body then `More else go ()
              end
          | Some tc -> (
              try
                Ol_tls.feed tc http_read_buf 0 k;
                if not h.tls_ready then begin
                  match Ol_tls.handshake tc with
                  | `Done -> h.tls_ready <- true; put (Ol_tls.take_out tc)
                  | `Want_io -> put (Ol_tls.take_out tc)
                end;
                let eof = ref false and over = ref false in
                if h.tls_ready && Hashtbl.mem hconns h.hfd then begin
                  let rec drain_plain () =
                    match Ol_tls.read tc 16384 with
                    | Ol_tls.Data s ->
                        let n = String.length s in
                        if !total_inbuf + n > max_total_inbuf then over := true
                        else begin
                          Buffer.add_string h.inb s;
                          total_inbuf := !total_inbuf + n;
                          if Buffer.length h.inb <= max_head + max_body then drain_plain ()
                        end
                    | Ol_tls.Want_io -> ()
                    | Ol_tls.Eof -> eof := true
                  in
                  drain_plain ();
                  if Hashtbl.mem hconns h.hfd then put (Ol_tls.take_out tc)
                end;
                if !over then `Broken
                else if !eof then `Eof
                else if not (Hashtbl.mem hconns h.hfd) then `Broken
                else if Buffer.length h.inb > max_head + max_body then `More
                else go ()
              with Failure _ -> `Broken))
      | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> `More
      | exception Unix.Unix_error _ -> `Broken
    in
    let was_empty = Buffer.length h.inb = 0 in
    match go () with
    | `Broken -> if Hashtbl.mem hconns h.hfd then hconn_close h
    | (`More | `Eof) as got ->
        if Hashtbl.mem hconns h.hfd then begin
          if was_empty && Buffer.length h.inb > 0 then h.since <- Unix.gettimeofday ();
          (* the end of what the client sends is not the end of the
             connection: it may close its side right after a request and wait
             for the reply. What it sent whole is answered first. *)
          if got = `Eof then (h.eof <- true; Io.touch h.hfd);
          if h.tls_ready then hconn_try h else if h.eof then hconn_close h
        end
  (* a whole request in the buffer: handle it without O(N^2) re-copying while
     accumulating a large body *)
  and hconn_try (h : hconn) =
    if h.phase = `Reading && Buffer.length h.inb = 0 then (if h.eof then hconn_close h)
    else if h.phase = `Reading then begin
      if h.need_total > 0 && Buffer.length h.inb < h.need_total then (if h.eof then hconn_close h)
      else
        let raw = Buffer.contents h.inb in
        match parse_request raw with
        | `Need when h.eof -> hconn_close h
        | `Need ->
            (* If headers are complete, remember total needed bytes so we skip
               copying/re-parsing the body buffer until all bytes arrive. *)
            (match find_sub raw "\r\n\r\n" with
             | Some i when i <= max_head ->
                 let head = String.sub raw 0 i in
                 (match split_crlf head with
                  | Some (_ :: rest) ->
                      (match parse_headers_strict rest with
                       | Some hs ->
                           (match List.assoc_opt "content-length" hs |> Option.map parse_content_length |> Option.join with
                            | Some cl when cl <= max_body -> h.need_total <- i + 4 + cl
                            | _ -> ())
                       | None -> ())
                  | _ -> ())
             | _ -> ())
        | `Bad (status, msg) ->
            h.need_total <- 0;
            h.keep <- false;
            h.head <- false;
            h.phase <- `Busy;
            Io.touch h.hfd;
            send h.hfd status [ ("Content-Type", "text/plain") ] msg;
            release h.hfd
        | `Req (req, version, used) ->
            let rest_len = Buffer.length h.inb - used in
            let rest = if rest_len > 0 then Buffer.sub h.inb used rest_len else "" in
            total_inbuf := max 0 (!total_inbuf - used);
            (* gives a large body's memory back: a kept connection may be idle for long *)
            Buffer.reset h.inb;
            if rest_len > 0 then Buffer.add_string h.inb rest;
            h.need_total <- 0;
            h.keep <- keeps_alive req version;
            h.head <- req.meth = "HEAD";
            h.phase <- `Busy;
            Io.touch h.hfd;
            h.since <- Unix.gettimeofday ();
            http h.hfd (Some req)
    end
  in
  (* what has waited too long goes: a request that has not come whole in
     10 s (408), an idle connection after 30 s, a reply not taken in 30 s *)
  let hconn_sweep now =
    Hashtbl.fold (fun _ h acc -> h :: acc) hconns []
    |> List.iter (fun h ->
           match h.phase with
           | `Reading when Buffer.length h.inb > 0 && now -. h.since > 10. ->
               h.keep <- false;
               h.head <- false;
               h.phase <- `Busy;
               Io.touch h.hfd;
               send h.hfd 408 [ ("Content-Type", "text/plain") ] "the request did not arrive in time\n";
               release h.hfd
           | `Reading when Buffer.length h.inb = 0 && now -. h.since > 30. -> hconn_close h
           | `Writing when now -. h.since > 30. -> hconn_close h
           | _ -> ());
    (* Drop stalled WebSocket writers and send server ping keepalives. *)
    Hashtbl.fold
      (fun c (w : ws) acc ->
        if (not (Outq.is_empty w.outq)) && now -. w.out_since > ws_write_timeout then (`Drop c) :: acc
        else if ws_message_secs > 0. && w.msg_since > 0. && now -. w.msg_since > ws_message_secs then begin
          Printf.printf "ws #%d: dropped, a message did not arrive in %g s\n%!" c ws_message_secs;
          (`Drop c) :: acc
        end
        else if ws_ping_secs > 0. && not w.closing then
          if now -. w.last_rx >= (2. *. ws_ping_secs) +. 10. then (`Drop c) :: acc
          else if now -. w.last_rx >= ws_ping_secs && now -. w.last_ping >= ws_ping_secs then (`Ping (c, w)) :: acc
          else acc
        else acc)
      conns []
    |> List.iter (function
         | `Drop c -> drop c
         | `Ping (c, w) ->
             w.last_ping <- now;
             send_ws_raw c (Websocket.encode ~opcode:9 ""))
  in
  (* A program that declares clock(rid) gets a tick every second, and every
     tick has its time (time(rid, ms)). *)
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
             Io.forget fd;
             Unix.close fd
         | None -> ());
        let r, w = Unix.pipe ~cloexec:true () in
        let pid = Unix.create_process Sys.executable_name [| Sys.executable_name; "check"; d.main |] Unix.stdin w w in
        Unix.close w;
        prover := Some (pid, r, Buffer.create 4096);
        Io.touch r;
        Printf.printf "dev: proving in the background...\n%!";
        set_status "proving" ""
  in
  let finish_prover pid fd buf =
    Io.forget fd;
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
  (* the descriptors the loop waits on, and what each wants *)
  let kind_of fd =
    if fd = sock then `Sock
    else match Hashtbl.find_opt hconns fd with
      | Some h -> `Http h
      | None -> (
          match Hashtbl.find_opt ws_by_fd fd with
          | Some c -> `Ws c
          | None -> (
              match List.find_opt (fun ph -> ph.state = Up && (ph.from_h = fd || ph.to_h = fd)) !ports with
              | Some ph -> if ph.from_h = fd then `Port ph else `Port_in ph
              | None -> ( match !prover with Some (_, pfd, _) when pfd = fd -> `Prover | _ -> `None)))
  in
  (* after an accept that failed for want of a descriptor or memory: when to
     accept again (0: now). The socket would be ready at once, every time. *)
  let accept_after = ref 0. in
  let wants fd =
    match kind_of fd with
    | `Sock -> if !accept_after > 0. then 0 else 1
    | `Http h -> (if (h.phase = `Reading && not h.eof) || not h.tls_ready then 1 else 0) lor if Outq.is_empty h.outq then 0 else 2
    | `Ws c ->
        (match Hashtbl.find_opt conns c with
         | Some w -> (if w.closing then 0 else 1) lor (if Outq.is_empty w.outq then 0 else 2)
         | None -> 0)
    | `Port_in ph -> if Outq.is_empty ph.outq || Sys.win32 then 0 else 2
    | `None -> 0
    | _ -> 1
  in
  let all_fds () =
    (sock :: (match !prover with Some (_, fd, _) -> [ fd ] | None -> []))
    @ List.concat_map (fun ph -> if ph.state = Up then [ ph.from_h; ph.to_h ] else []) !ports
    @ Hashtbl.fold (fun fd _ acc -> fd :: acc) ws_by_fd []
    @ Hashtbl.fold (fun fd _ acc -> fd :: acc) hconns []
  in
  let again = ref [] and next_full = ref 0. in
  (* a message from a port is an event: its tick *)
  let port_event ?(and_then = ignore) h text =
    let rid = next_rid st in
    let shown = Metrics.short text in
    let ev = EvExtern (Zint.z_of_int rid, now_z (), text) in
    if not (List.exists (fun (r, _) -> List.mem_assoc r st.program.Elab.ports_in)
              (inputs_of st.program.Elab.prog.decls (schema st.program) ev))
    then Printf.printf "port %s: message dropped (not a declared message, or it breaks its contract): %s\n%!" h.pname (Metrics.plain shown);
    ws_tick ~and_then st ~what:(Printf.sprintf "port %s: %s" h.pname shown) ~quiet:false rid ev
  in
  Io.touch sock;
  let failed = ref false in
  (try while not (Ol_platform.shutdown_requested ()) do
    dev_poll ();
    while not (Queue.is_empty closed) do ws_closed st (Queue.pop closed) done;
    for _ = 1 to Queue.length port_events do let h, text = Queue.pop port_events in port_event h text done;
    if clock () && Unix.gettimeofday () >= !next_clock then begin
      next_clock := Float.max (!next_clock +. 1.) (Unix.gettimeofday () +. 0.5);
      let rid = next_rid st in
      ws_tick st ~what:"clock" ~quiet:true rid (EvClock (Zint.z_of_int rid, now_z ()))
    end;
    (* requests already whole in their buffers (pipelined, or read before
       the reply went out) *)
    let retry = !again in
    again := [];
    List.iter (fun fd -> match Hashtbl.find_opt hconns fd with Some h -> hconn_try h | None -> ()) retry;
    (* every tick waiting so far, before waiting for more *)
    drain st;
    (* what changed sets its interest; once a second, every descriptor's
       does, and connections that waited too long go *)
    let now = Unix.gettimeofday () in
    port_poll now;
    if !accept_after > 0. && now >= !accept_after then (accept_after := 0.; Io.touch sock);
    if now >= !next_full then begin
      next_full := now +. 1.;
      hconn_sweep now;
      let known = Hashtbl.create (Hashtbl.length Io.cur + 16) in
      List.iter (fun fd -> Hashtbl.replace known fd ()) (all_fds ());
      List.iter (fun fd -> Io.set ~force:true fd (wants fd)) (all_fds ());
      List.iter (fun fd -> if not (Hashtbl.mem known fd) then Io.set fd 0)
        (Hashtbl.fold (fun fd _ acc -> fd :: acc) Io.cur [])
    end;
    let touched = Hashtbl.fold (fun fd () acc -> fd :: acc) Io.dirty [] in
    Hashtbl.reset Io.dirty;
    List.iter
      (fun fd ->
        Io.set fd (wants fd);
        match Hashtbl.find_opt hconns fd with
        | Some h when h.phase = `Reading && h.tls_ready && (Buffer.length h.inb > 0 || h.eof) -> again := fd :: !again
        | _ -> ())
      touched;
    let timeout = if clock () then Float.max 0. (!next_clock -. Unix.gettimeofday ()) else 0.25 in
    let timeout = Float.min timeout (Float.min 0.25 (port_timeout ())) in
    let timeout = let f = Float.max 0. (!next_full -. Unix.gettimeofday ()) in Float.min timeout f in
    let timeout = if !again <> [] then 0. else timeout in
    Io.iter_wait ~max:1024 (int_of_float (Float.ceil (timeout *. 1000.)))
      (fun fd flags ->
        match kind_of fd with
        | `Sock ->
          (* every connection waiting, so that their requests can be ticks
             of one batch *)
          let rec accept_all () =
            match Unix.accept ~cloexec:true sock with
            | c, addr ->
                let who = Ol_platform.addr_key addr in
                let full () =
                  Hashtbl.length hconns + Hashtbl.length conns >= max_conns
                  && begin
                       note_full (Printf.sprintf "%d connections, the most this server keeps (OL_MAX_CONNS, and ulimit -n)" max_conns);
                       not (make_room ())
                     end
                in
                if (max_conns_per_addr > 0 && conns_of who >= max_conns_per_addr) || full () then (try Unix.close c with _ -> ())
                else begin
                  peer_add c who;
                  (try Unix.set_nonblock c with _ -> ());
                  (try Unix.setsockopt c Unix.TCP_NODELAY true with _ -> ());
                  let h_tls = Option.map Ol_tls.create_conn tls_ctx in
                  Hashtbl.replace hconns c
                    { hfd = c; tls = h_tls; tls_ready = (h_tls = None); inb = Buffer.create 1024;
                      need_total = 0; outq = Outq.create (); keep = true; head = false; eof = false; phase = `Reading;
                      since = Unix.gettimeofday ();
                      local = (match addr with Unix.ADDR_INET (a, _) -> Ol_platform.is_loopback_addr a | Unix.ADDR_UNIX _ -> true) };
                  Io.touch c
                end;
                accept_all ()
            (* a client that left before it was accepted *)
            | exception Unix.Unix_error ((Unix.ECONNABORTED | Unix.EINTR), _, _) -> accept_all ()
            | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> ()
            | exception Unix.Unix_error (e, _, _) ->
                note_full ("accept: " ^ Unix.error_message e);
                ignore (make_room ());
                accept_after := Unix.gettimeofday () +. 0.5;
                Io.set sock 0
          in
          accept_all ()
        | `None -> Io.set fd 0
        | `Http h ->
            if flags land 2 <> 0 && Hashtbl.mem hconns h.hfd && not (Outq.is_empty h.outq) then hconn_flush h;
            if flags land 1 <> 0 && Hashtbl.mem hconns h.hfd && ((h.phase = `Reading && not h.eof) || not h.tls_ready) then hconn_read h
        | `Port h -> (
              match Unix.read fd port_read_buf 0 65536 with
              | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()
              | 0 | (exception _) -> port_end h
              | k ->
                  Buffer.add_subbytes h.inbuf port_read_buf 0 k;
                  let texts, broken = take_frames h and gen = h.gen in
                  List.iter
                    (fun text ->
                      if h.nets <> [] then net_answered h text;
                      (* the net port waits for this before it reads the next
                         piece of a streamed reply *)
                      let ack () =
                        if h.nets <> [] && h.gen = gen && h.state = Up then (Outq.add h.outq (frame "%ack"); port_flush h)
                      in
                      port_event ~and_then:ack h text)
                    texts;
                  Option.iter (fun why -> port_end ~broken:why h) broken)
        | `Port_in h -> port_flush h
        | `Prover -> (
          match !prover with
          | Some (pid, pfd, buf) when pfd = fd -> (
              match Unix.read pfd port_read_buf 0 65536 with
              | 0 | (exception _) -> finish_prover pid pfd buf
              | k -> Buffer.add_subbytes buf port_read_buf 0 k)
          | _ -> ())
        | `Ws c ->
            (match Hashtbl.find_opt conns c with
             | Some w when w.fd = fd ->
                 if flags land 2 <> 0 && not (Outq.is_empty w.outq) then ws_flush c w;
                 if flags land 1 <> 0 && Hashtbl.mem conns c && not w.closing then ws_read st c w
             | _ -> ()))
  done with Sandbox_stop _ -> failed := true);
  (* Graceful shutdown: stop accepting, drain in-flight ticks & replies,
     notify WebSockets, terminate child ports, and checkpoint/close SQLite.
     After a [Sandbox_stop] no tick runs any more: what waits is answered
     as failed. *)
  Io.forget sock;
  (try Unix.close sock with _ -> ());
  (try if not !failed then drain st with Sandbox_stop _ -> failed := true);
  Queue.iter (fun (it : item) -> try it.abort (Sandbox_stop "") with _ -> ()) waiting;
  Queue.clear waiting;
  Hashtbl.iter (fun _ h -> h.keep <- false) hconns;
  Hashtbl.fold (fun c _ acc -> c :: acc) conns []
  |> List.iter (fun c ->
       match Hashtbl.find_opt conns c with
       | Some w ->
           w.closing <- true;
           let frame = Websocket.encode ~opcode:8 "" in
           let wire = match w.tls with None -> frame | Some tc -> (try Ol_tls.encrypt tc frame with Failure _ -> "") in
           ws_put c w wire
       | None -> ());
  let drain_until = Unix.gettimeofday () +. 2.0 in
  while (Hashtbl.length hconns > 0 || Hashtbl.length conns > 0) && Unix.gettimeofday () < drain_until do
    let pending = ref false in
    Hashtbl.fold (fun _ h acc -> h :: acc) hconns []
    |> List.iter (fun (h : hconn) -> if Outq.is_empty h.outq then hconn_close h else (pending := true; hconn_flush h));
    Hashtbl.fold (fun c w acc -> (c, w) :: acc) conns []
    |> List.iter (fun (c, (w : ws)) -> if Outq.is_empty w.outq then drop c else (pending := true; ws_flush c w));
    if !pending then Unix.sleepf 0.01
  done;
  (* the messages of the last ticks, to handlers that read them *)
  let unsent () = List.filter (fun ph -> ph.state = Up && not (Outq.is_empty ph.outq)) !ports in
  List.iter port_flush (unsent ());
  while unsent () <> [] && Unix.gettimeofday () < drain_until do
    Unix.sleepf 0.01;
    List.iter port_flush (unsent ())
  done;
  Hashtbl.fold (fun _ h acc -> h :: acc) hconns [] |> List.iter hconn_close;
  Hashtbl.fold (fun c _ acc -> c :: acc) conns [] |> List.iter drop;
  (match !prover with
   | Some (pid, pfd, _) ->
       (try Unix.kill pid Sys.sigkill with _ -> ());
       (try ignore (Unix.waitpid [ Unix.WNOHANG ] pid) with _ -> ());
       Io.forget pfd;
       (try Unix.close pfd with _ -> ());
       prover := None
   | None -> ());
  List.iter
    (fun ph ->
      if ph.state = Up then port_end ph;
      match ph.state with
      | Ending _ ->
          if not Sys.win32 then (try Unix.kill ph.ppid Sys.sigterm with _ -> ());
          (try ignore (Unix.waitpid [ Unix.WNOHANG ] ph.ppid) with _ -> ())
      | _ -> ())
    !ports;
  ports := [];
  if !pool <> None then
    Printf.printf
      "parallel ticks: %d batches, %d ticks committed (%d brought up to date on the partitions that changed), %d run again\n%!"
      !batches_n !committed_n !patched_n !rerun_n;
  gen_report ();
  Option.iter Storage.close st.store;
  st.store <- None;
  if !failed then exit 1;
  Printf.printf "server stopped cleanly\n%!"
