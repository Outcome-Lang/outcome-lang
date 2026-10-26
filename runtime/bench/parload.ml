(* A closed-loop HTTP load generator for parallel ticks (bench/par.sh).

     parload PORT fill N                       N POSTs to /add, one at a time
     parload PORT CLIENTS SECONDS POST_PERCENT
       CLIENTS domains, each sending its next request when the last is
       answered, for SECONDS: GET / or (POST_PERCENT of them) POST /add.
       Prints requests per second, the median and 99th percentile latency,
       and how many replies were neither 200 nor 303.
     parload PORT rooms CLIENTS SECONDS ROOMS
       bench/rooms.ol over WebSockets: CLIENTS connections spread over ROOMS
       rooms (made first, then filled with 64 notes each); then each sends
       its next note when the reply to the last has come, for SECONDS.
       Prints messages per second and the latency.
     parload PORT hrooms CLIENTS SECONDS ROOMS POST_PERCENT
       bench/http_rooms.ol over HTTP: each client reads its room (GET /r/ROOM),
       or adds a note to it (POST_PERCENT of the time). *)

let request port meth target body =
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Fun.protect ~finally:(fun () -> Unix.close s) (fun () ->
      Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
      let req =
        Printf.sprintf "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: %d\r\n\r\n%s"
          meth target (String.length body) body
      in
      let b = Bytes.of_string req in
      let rec put off = if off < Bytes.length b then put (off + Unix.write s b off (Bytes.length b - off)) in
      put 0;
      let chunk = Bytes.create 65536 in
      let first = ref "" in
      let rec get () =
        match Unix.read s chunk 0 65536 with
        | 0 -> ()
        | k ->
            if !first = "" then first := Bytes.sub_string chunk 0 (min k 12);
            get ()
      in
      get ();
      if String.length !first >= 12 then int_of_string (String.sub !first 9 3) else 0)

(* ---------- WebSockets (rooms mode) ---------- *)

type ws = { s : Unix.file_descr; mutable buf : string }

let write_all s str =
  let b = Bytes.of_string str in
  let rec put off = if off < Bytes.length b then put (off + Unix.write s b off (Bytes.length b - off)) in
  put 0

let ws_connect port =
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  Unix.setsockopt s Unix.TCP_NODELAY true;
  write_all s
    "GET / HTTP/1.1\r\nHost: x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n";
  let w = { s; buf = "" } in
  let chunk = Bytes.create 4096 in
  let rec head () =
    let n = String.length w.buf in
    let rec find i = if i + 4 > n then None else if String.sub w.buf i 4 = "\r\n\r\n" then Some i else find (i + 1) in
    match find 0 with
    | Some i -> w.buf <- String.sub w.buf (i + 4) (n - i - 4)
    | None -> (
        match Unix.read s chunk 0 4096 with
        | 0 -> failwith "handshake"
        | k -> w.buf <- w.buf ^ Bytes.sub_string chunk 0 k; head ())
  in
  head ();
  w

(* a masked text frame (the mask is zero, so the payload goes as it is) *)
let ws_send w text =
  let len = String.length text in
  let b = Buffer.create (len + 8) in
  Buffer.add_char b '\x81';
  if len < 126 then Buffer.add_char b (Char.chr (0x80 lor len))
  else begin
    Buffer.add_char b (Char.chr (0x80 lor 126));
    Buffer.add_char b (Char.chr (len lsr 8));
    Buffer.add_char b (Char.chr (len land 0xFF))
  end;
  Buffer.add_string b "\000\000\000\000";
  Buffer.add_string b text;
  write_all w.s (Buffer.contents b)

(* the next text message from the server *)
let rec ws_recv w =
  let n = String.length w.buf in
  let frame =
    if n < 2 then None
    else
      let len7 = Char.code w.buf.[1] land 0x7F in
      let hdr, len =
        if len7 < 126 then (2, Some len7)
        else if n >= 4 then (4, Some ((Char.code w.buf.[2] lsl 8) lor Char.code w.buf.[3]))
        else (4, None)
      in
      match len with
      | Some len when n >= hdr + len -> Some (String.sub w.buf hdr len, hdr + len)
      | _ -> None
  in
  match frame with
  | Some (text, used) ->
      w.buf <- String.sub w.buf used (n - used);
      text
  | None -> (
      let chunk = Bytes.create 65536 in
      match Unix.read w.s chunk 0 65536 with
      | 0 -> failwith "closed"
      | k -> w.buf <- w.buf ^ Bytes.sub_string chunk 0 k; ws_recv w)

(* a typed message: its name, then each string as length:bytes (Protocol.encode) *)
let msg name args = String.concat " " (name :: List.map (fun a -> string_of_int (String.length a) ^ ":" ^ a) args)

let rooms_load port clients secs rooms =
  let room c = Printf.sprintf "room%d" (c mod rooms) in
  let ws = Array.init clients (fun _ -> ws_connect port) in
  for c = 0 to rooms - 1 do
    ws_send ws.(c) (msg "make" [ room c ]);
    ignore (ws_recv ws.(c))
  done;
  Array.iteri (fun c w -> ws_send w (msg "enter" [ room c ])) ws;
  (* 64 notes in every room *)
  for i = 0 to 63 do
    for r = 0 to rooms - 1 do
      (* connection r is in room r *)
      ws_send ws.(r) (msg "add" [ Printf.sprintf "fill %d" i ]);
      ignore (ws_recv ws.(r))
    done
  done;
  let t_end = Unix.gettimeofday () +. secs in
  let client c () =
    let w = ws.(c) and lat = ref [] and n = ref 0 in
    while Unix.gettimeofday () < t_end do
      let t0 = Unix.gettimeofday () in
      ws_send w (msg "add" [ Printf.sprintf "c%d n%d" c !n ]);
      ignore (ws_recv w);
      incr n;
      lat := (Unix.gettimeofday () -. t0) :: !lat
    done;
    (!n, !lat)
  in
  let t0 = Unix.gettimeofday () in
  let rs = List.map Domain.join (List.init clients (fun c -> Domain.spawn (client c))) in
  let dt = Unix.gettimeofday () -. t0 in
  let n = List.fold_left (fun a (k, _) -> a + k) 0 rs in
  let lat = Array.of_list (List.concat_map snd rs) in
  Array.sort compare lat;
  let pct q = if Array.length lat = 0 then 0. else lat.(min (Array.length lat - 1) (int_of_float (q *. float (Array.length lat)))) in
  Printf.printf "%d connections in %d rooms: %.0f messages/s (%d in %.1f s), latency p50 %.2f ms, p99 %.2f ms\n%!" clients rooms
    (float n /. dt) n dt (pct 0.5 *. 1000.) (pct 0.99 *. 1000.)

let () =
  match Array.to_list Sys.argv with
  | [ _; port; "fill"; n ] ->
      let port = int_of_string port in
      for i = 1 to int_of_string n do
        ignore (request port "POST" "/add" (Printf.sprintf "title=todo+%d+%%3Cb%%3E" i))
      done
  | [ _; port; clients; secs; post ] ->
      let port = int_of_string port and clients = int_of_string clients in
      let secs = float_of_string secs and post = int_of_string post in
      let t_end = Unix.gettimeofday () +. secs in
      let client c () =
        let rng = Random.State.make [| c |] in
        let lat = ref [] and bad = ref 0 and n = ref 0 in
        while Unix.gettimeofday () < t_end do
          let t0 = Unix.gettimeofday () in
          let status =
            try
              if Random.State.int rng 100 < post then
                request port "POST" "/add" (Printf.sprintf "title=c%d+n%d" c !n)
              else request port "GET" "/" ""
            with _ -> 0
          in
          if status <> 200 && status <> 303 then incr bad;
          incr n;
          lat := (Unix.gettimeofday () -. t0) :: !lat
        done;
        (!n, !bad, !lat)
      in
      let t0 = Unix.gettimeofday () in
      let rs = List.map Domain.join (List.init clients (fun c -> Domain.spawn (client c))) in
      let dt = Unix.gettimeofday () -. t0 in
      let n = List.fold_left (fun a (k, _, _) -> a + k) 0 rs and bad = List.fold_left (fun a (_, b, _) -> a + b) 0 rs in
      let lat = Array.of_list (List.concat_map (fun (_, _, l) -> l) rs) in
      Array.sort compare lat;
      let pct q = if Array.length lat = 0 then 0. else lat.(min (Array.length lat - 1) (int_of_float (q *. float (Array.length lat)))) in
      Printf.printf "%d clients, %d%% POST: %.0f requests/s (%d in %.1f s), latency p50 %.2f ms, p99 %.2f ms, %d bad\n%!" clients
        post (float n /. dt) n dt (pct 0.5 *. 1000.) (pct 0.99 *. 1000.) bad
  | [ _; port; "rooms"; clients; secs; rooms ] ->
      rooms_load (int_of_string port) (int_of_string clients) (float_of_string secs) (int_of_string rooms)
  | [ _; port; "hrooms"; clients; secs; rooms; post ] ->
      (* bench/http_rooms.ol: GET /r/ROOM or (POST_PERCENT of them) POST a note to it,
         each client in room (client mod ROOMS); 64 notes in every room first *)
      let port = int_of_string port and clients = int_of_string clients and rooms = int_of_string rooms in
      let secs = float_of_string secs and post = int_of_string post in
      for i = 0 to 63 do
        for r = 0 to rooms - 1 do
          ignore (request port "POST" (Printf.sprintf "/r/room%d" r) (Printf.sprintf "text=fill+%d" i))
        done
      done;
      let t_end = Unix.gettimeofday () +. secs in
      let client c () =
        let rng = Random.State.make [| c |] in
        let lat = ref [] and n = ref 0 and bad = ref 0 in
        let target = Printf.sprintf "/r/room%d" (c mod rooms) in
        while Unix.gettimeofday () < t_end do
          let t0 = Unix.gettimeofday () in
          let status =
            try
              if Random.State.int rng 100 < post then request port "POST" target (Printf.sprintf "text=c%d+n%d" c !n)
              else request port "GET" target ""
            with _ -> 0
          in
          if status <> 200 && status <> 303 then incr bad;
          incr n;
          lat := (Unix.gettimeofday () -. t0) :: !lat
        done;
        (!n, !bad, !lat)
      in
      let t0 = Unix.gettimeofday () in
      let rs = List.map Domain.join (List.init clients (fun c -> Domain.spawn (client c))) in
      let dt = Unix.gettimeofday () -. t0 in
      let n = List.fold_left (fun a (k, _, _) -> a + k) 0 rs and bad = List.fold_left (fun a (_, b, _) -> a + b) 0 rs in
      let lat = Array.of_list (List.concat_map (fun (_, _, l) -> l) rs) in
      Array.sort compare lat;
      let pct q = if Array.length lat = 0 then 0. else lat.(min (Array.length lat - 1) (int_of_float (q *. float (Array.length lat)))) in
      Printf.printf "%d clients in %d rooms, %d%% POST: %.0f requests/s (%d in %.1f s), latency p50 %.2f ms, p99 %.2f ms, %d bad\n%!"
        clients rooms post (float n /. dt) n dt (pct 0.5 *. 1000.) (pct 0.99 *. 1000.) bad
  | _ ->
      prerr_endline "usage: parload PORT fill N | parload PORT CLIENTS SECONDS POST_PERCENT | parload PORT rooms CLIENTS SECONDS ROOMS";
      exit 2
