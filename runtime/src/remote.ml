(* Tick workers on other machines.

     ol worker app.ol --worker-key KEY [--listen [HOST:]PORT] [--workers N]   (each worker)
     ol run app.ol --workers 4 --remote-workers hostA:9200,hostB:9200 --worker-key KEY

   A batch of ticks (Server.drain_some) is computed by the server's own
   domains and by its remote workers: each worker gets the state the batch
   starts from (as the changes since the last batch it computed) and some of
   the batch's inputs, computes each tick's [Partition.step_d] on that state
   with the same verified core, and sends the results back. The server then
   commits the whole batch as it does for its own domains: with
   [Partition.sched] (resolve), or [Parallel.commit_count] without
   partitions. Those theorems ([sched_serial]) say what is committed is a
   serial run of the batch, whoever computed each result on the batch's
   state; a worker that fails or answers late only makes its ticks run
   again. The state stays on the server (the sequencer): workers spread the
   work of computing ticks, not the state.

   The link (TRUSTED, small; this file):
   - Both sides hold the same secret, KEY. A connection starts with each side
     sending a fresh 32-byte nonce; the session key is HMAC-SHA256(KEY,
     both nonces). Every message after that is a frame: its length (8 hex
     digits, at most [max_frame] bytes), the message, and HMAC-SHA256 of the
     session key over the direction, a sequence number and the message,
     checked in constant time before anything reads the message. A peer
     without KEY cannot get a frame accepted; a frame cannot be replayed,
     reordered or reflected. The link is authenticated, not encrypted: run
     it on a network where seeing the state is acceptable.
   - Messages are trees of the proved codec (Cdio; Codec.db_cd for facts),
     never Marshal, so a frame's bytes are only ever read by extracted code.
   - A worker listens on loopback unless it is given a host.
   - The server refuses a worker running a different program (by a digest of
     the compiled core's encoding). *)

open Oc_core

type result = (db option * (db * db) option) option

type request = Batch of (db * db) * int * db list (* the changes, the size of the state after them, the inputs *)
type reply = Results of result list | Lost of string

(* ---------- the program, the key and the address ---------- *)

let sha_hex s = Digestif.SHA256.(to_hex (digest_string s))

let program_id (p : Elab.program) = sha_hex (Cdio.to_string (prog_to_cd p.Elab.prog))

(* The shared secret: a file's contents, without surrounding blanks. *)
let read_key path : (string, string) Stdlib.result =
  match Cdio.read_file ~limit:4096 path with
  | exception (Sys_error msg | Cdio.Bad msg) -> Error ("worker key: " ^ msg)
  | s ->
      let k = String.trim s in
      if String.length k < 16 then Error ("worker key " ^ path ^ ": use at least 16 bytes of secret")
      else Ok k

(* "PORT" (loopback) or "HOST:PORT". *)
let parse_listen (s : string) : (string * int, string) Stdlib.result =
  let host, port =
    match String.rindex_opt s ':' with
    | Some i -> (String.sub s 0 i, String.sub s (i + 1) (String.length s - i - 1))
    | None -> ("127.0.0.1", s)
  in
  match int_of_string_opt port with
  | Some n when n >= 1 && n <= 65535 && host <> "" -> Ok (host, n)
  | _ -> Error ("--listen takes PORT or HOST:PORT, not " ^ s)

(* ---------- the authenticated link ---------- *)

let max_frame =
  match Option.bind (Sys.getenv_opt "OL_REMOTE_MAX_FRAME") int_of_string_opt with
  | Some n when n > 0 && n <= (1 lsl 29) -> n
  | _ -> 64 lsl 20

let io_timeout =
  match Option.bind (Sys.getenv_opt "OL_REMOTE_TIMEOUT") float_of_string_opt with
  | Some t when t > 0. -> t
  | _ -> 30.

type link = {
  fd : Unix.file_descr;
  ic : in_channel;
  oc : out_channel;
  session : string;
  mine : char;
  theirs : char;
  mutable sent : int;
  mutable received : int;
}

let nonce () = Ol_platform.random_bytes 32

let hmac key msg = Digestif.SHA256.hmac_string ~key msg

let mac l dir seq payload =
  Digestif.SHA256.to_raw_string (hmac l.session (Printf.sprintf "%c%016x" dir seq ^ payload))

let len_mac l dir seq hex =
  Digestif.SHA256.to_raw_string (hmac l.session (Printf.sprintf "L%c%016x%s" dir seq hex))

let is_hex8 s =
  String.length s = 8 && String.for_all (function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false) s

let hello = "OLW3"

(* Read exact bytes within a wall-clock deadline so a slowloris peer cannot
   reset SO_RCVTIMEO byte by byte and lock the worker slot. *)
let read_exact_deadline fd n deadline =
  let buf = Bytes.create n in
  let rec go off =
    if off >= n then Bytes.unsafe_to_string buf
    else
      let left = deadline -. Unix.gettimeofday () in
      if left <= 0. then failwith "handshake timeout";
      let r, _, _ =
        try Unix.select [ fd ] [] [] left
        with Unix.Unix_error (Unix.EINTR, _, _) -> ([], [], [])
      in
      if r = [] then go off
      else
        match Unix.read fd buf off (n - off) with
        | 0 -> raise End_of_file
        | k -> go (off + k)
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> go off
  in
  go 0

(* Exchanges nonces and derives the session key. [listener] is the worker. *)
let open_link ~key ~listener ?deadline fd ic oc =
  let mine = nonce () in
  output_string oc (hello ^ mine);
  flush oc;
  let head, theirs =
    match deadline with
    | Some dl ->
        let h = read_exact_deadline fd (String.length hello) dl in
        if h <> hello then failwith "not an ol worker link";
        (h, read_exact_deadline fd 32 dl)
    | None ->
        let h = really_input_string ic (String.length hello) in
        if h <> hello then failwith "not an ol worker link";
        (h, really_input_string ic 32)
  in
  ignore head;
  let server_nonce, worker_nonce = if listener then (theirs, mine) else (mine, theirs) in
  let session = Digestif.SHA256.to_raw_string (hmac key ("ol worker session" ^ server_nonce ^ worker_nonce)) in
  { fd; ic; oc; session; mine = (if listener then 'W' else 'S'); theirs = (if listener then 'S' else 'W');
    sent = 0; received = 0 }

let send l (t : cdtree) =
  let payload = Cdio.to_string t in
  if String.length payload > max_frame then failwith "message too large";
  let hex = Printf.sprintf "%08x" (String.length payload) in
  output_string l.oc hex;
  (* Authenticate the 8-byte length prefix before the receiver allocates. *)
  output_string l.oc (len_mac l l.mine l.sent hex);
  output_string l.oc payload;
  output_string l.oc (mac l l.mine l.sent payload);
  l.sent <- l.sent + 1;
  flush l.oc

(* The next message; [Failure] on a frame whose length MAC or payload MAC does
   not check before allocating or decoding. *)
let receive ?(limit = max_frame) ?deadline l : cdtree =
  let read_n n =
    match deadline with
    | Some dl -> read_exact_deadline l.fd n dl
    | None -> really_input_string l.ic n
  in
  let hex = read_n 8 in
  let got_lmac = read_n 32 in
  let exp_lmac = len_mac l l.theirs l.received hex in
  if not (Digestif.SHA256.equal (Digestif.SHA256.of_raw_string got_lmac) (Digestif.SHA256.of_raw_string exp_lmac)) then
    failwith "a frame length failed its MAC (wrong key, or changed in transit)";
  let len =
    if not (is_hex8 hex) then failwith "bad frame length";
    match int_of_string_opt ("0x" ^ hex) with
    | Some n when n >= 0 && n <= limit -> n
    | _ -> failwith "bad frame length"
  in
  let payload = read_n len in
  let got = read_n 32 in
  let expected = mac l l.theirs l.received payload in
  if not (Digestif.SHA256.equal (Digestif.SHA256.of_raw_string got) (Digestif.SHA256.of_raw_string expected)) then
    failwith "a frame failed its MAC (wrong key, or changed in transit)";
  l.received <- l.received + 1;
  match Cdio.of_string payload with Some t -> t | None -> failwith "corrupt message"

(* ---------- messages, in the proved codec ---------- *)

let db = db_to_cd
let get_db = Cdio.proved "facts" db_of_cd
let delta = Cdio.pair db db
let get_delta = Cdio.get_pair get_db get_db

let request_cd (Batch (d, size, inputs)) = Cdio.(node 0 [ delta d; int size; list db inputs ])

let request_of_cd t =
  match Cdio.get_node 0 t with
  | [ d; size; inputs ] -> Batch (get_delta d, Cdio.get_int size, Cdio.get_list get_db inputs)
  | _ -> Cdio.bad "a batch has three parts"

let result_cd : result -> cdtree = Cdio.(opt (pair (opt db) (opt delta)))
let result_of_cd : cdtree -> result = Cdio.(get_opt (get_pair (get_opt get_db) (get_opt get_delta)))

let reply_cd = function
  | Results rs -> Cdio.(node 0 [ list result_cd rs ])
  | Lost why -> Cdio.(node 1 [ str why ])

let reply_of_cd (t : cdtree) : reply =
  match t with
  | CdNode (tag, [ rs ]) when Cdio.is_tag 0 tag -> Results (Cdio.get_list result_of_cd rs)
  | CdNode (tag, [ why ]) when Cdio.is_tag 1 tag -> Lost (Cdio.get_str why)
  | _ -> Cdio.bad "a reply is results or a reason"

(* the state after a batch's changes: the proved [IncrState.apply_delta]
   ([apply_delta_spec]: from the old state, the facts the new one gained and
   lost give the new one), on sorted lists ([add_facts]) *)
let apply (state : db) (dels, adds) = apply_delta state (add_facts adds []) (add_facts dels [])

let addr_of host = try Unix.inet_addr_of_string host with Failure _ -> (Unix.gethostbyname host).Unix.h_addr_list.(0)

(* ---------- the server's side ---------- *)

type worker = { name : string; link : link; cap : int; mutable known : db; mutable alive : bool }

let workers : worker list ref = ref []

let capacity () = List.fold_left (fun n w -> if w.alive then n + w.cap else n) 0 !workers

let connect ~key (p : Elab.program) (targets : string list) =
  List.iter
    (fun target ->
      match
        let host, port =
          match String.rindex_opt target ':' with
          | Some i -> (String.sub target 0 i, int_of_string (String.sub target (i + 1) (String.length target - i - 1)))
          | None -> ("127.0.0.1", int_of_string target)
        in
        let addr = addr_of host in
        let sock = Unix.socket (Unix.domain_of_sockaddr (Unix.ADDR_INET (addr, port))) Unix.SOCK_STREAM 0 in
        (try
           Unix.setsockopt sock Unix.TCP_NODELAY true;
           Unix.setsockopt_float sock Unix.SO_RCVTIMEO io_timeout;
           Unix.setsockopt_float sock Unix.SO_SNDTIMEO io_timeout;
           Unix.connect sock (Unix.ADDR_INET (addr, port));
           let ic = Unix.in_channel_of_descr sock and oc = Unix.out_channel_of_descr sock in
           let dl = Unix.gettimeofday () +. 10. in
           let link = open_link ~key ~listener:false ~deadline:dl sock ic oc in
           send link (Cdio.node 0 [ Cdio.str (program_id p) ]);
           match receive ~limit:4096 ~deadline:dl link with
           | CdNode (tag, [ n ]) when Cdio.is_tag 0 tag ->
               let cap = Cdio.get_int n in
               if cap < 1 || cap > 4096 then failwith "it offers an impossible number of ticks";
               { name = target; link; cap; known = []; alive = true }
           | _ -> failwith "it runs a different program"
         with e ->
           (try Unix.close sock with _ -> ());
           raise e)
      with
      | w ->
          workers := !workers @ [ w ];
          Printf.printf "remote worker %s: computes %d ticks of each batch\n%!" target w.cap
      | exception e ->
          Printf.printf "no remote worker at %s (%s)\n%!" target
            (match e with Failure m | Cdio.Bad m -> m | End_of_file -> "it closed the connection: a different key?" | e -> Printexc.to_string e))
    targets

let lose w why =
  if w.alive then begin
    Printf.printf "  lost remote worker %s (%s): its ticks run here\n%!" w.name why;
    w.alive <- false;
    (try Unix.close w.link.fd with _ -> ())
  end

(* Hands out the inputs [inputs.(i)], for [i] from [first], to the live
   workers, in order, each as many as it takes; returns, for each worker
   that got some, where its share starts and how many. *)
let dispatch (s : db) (inputs : db array) (first : int) : (worker * int * int) list =
  let n = Array.length inputs in
  let rec go i = function
    | [] -> []
    | w :: rest when not w.alive -> go i rest
    | w :: rest ->
        if i >= n then []
        else
          let k = min w.cap (n - i) in
          let dels, adds = Storage.diff w.known s in
          (match send w.link (request_cd (Batch ((dels, adds), List.length s, Array.to_list (Array.sub inputs i k)))) with
           | () -> w.known <- s
           | exception e -> lose w (Printexc.to_string e));
          if w.alive then (w, i, k) :: go (i + k) rest else go i rest
  in
  go first !workers

(* Reads each share's results into [results] (a failed worker's stay [None]). *)
let collect (jobs : (worker * int * int) list) (results : 'a option array) (wrap : result -> 'a option) =
  List.iter
    (fun (w, i, k) ->
      match reply_of_cd (receive w.link) with
      | Results rs when List.length rs = k -> List.iteri (fun j r -> results.(i + j) <- wrap r) rs
      | Results _ -> lose w "it answered for another number of ticks"
      | Lost why -> w.known <- []; lose w why
      | exception e -> lose w (match e with Failure m | Cdio.Bad m -> m | e -> Printexc.to_string e))
    jobs

(* ---------- the worker's side ---------- *)

(* [step state inputs]: the tick's [step_d] on [state], or [None] if it
   raised. Serves one server at a time, until it goes. A connection that does
   not complete the keyed handshake within a few seconds is closed. *)
let serve_worker (p : Elab.program) ~host ~port ~key ~(pool : Pool.t option) ~(step : db -> db -> result) =
  let addr = addr_of host in
  let sock = Unix.socket (Unix.domain_of_sockaddr (Unix.ADDR_INET (addr, port))) Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (addr, port));
  Unix.listen sock 4;
  (* a connection that cannot be accepted (its client has left, or there is no
     descriptor for it) does not end the worker *)
  let rec accept () =
    match Unix.accept ~cloexec:true sock with
    | fd, _ -> fd
    | exception Unix.Unix_error ((Unix.EINTR | Unix.ECONNABORTED), _, _) -> accept ()
    | exception Unix.Unix_error (e, _, _) ->
        Printf.printf "worker: a connection could not be accepted: %s\n%!" (Unix.error_message e);
        Unix.sleepf 0.5;
        accept ()
  in
  let cap = match pool with Some pl -> Pool.size pl | None -> 1 in
  let id = program_id p in
  Printf.printf "worker: waiting for a server on %s:%d (%d ticks at once)\n%!" host port cap;
  while true do
    let fd = accept () in
    (match
       Unix.setsockopt fd Unix.TCP_NODELAY true;
       Unix.setsockopt_float fd Unix.SO_RCVTIMEO 10.;
       Unix.setsockopt_float fd Unix.SO_SNDTIMEO 10.;
       let ic = Unix.in_channel_of_descr fd and oc = Unix.out_channel_of_descr fd in
       let dl = Unix.gettimeofday () +. 10. in
       let link = open_link ~key ~listener:true ~deadline:dl fd ic oc in
       (match receive ~limit:4096 ~deadline:dl link with
        | CdNode (tag, [ pid ]) when Cdio.is_tag 0 tag && Cdio.get_str pid = id -> ()
        | _ ->
            send link (Cdio.node 1 [ Cdio.str "a different program" ]);
            failwith "a server of a different program");
       Unix.setsockopt_float fd Unix.SO_RCVTIMEO 0.;
       Unix.setsockopt_float fd Unix.SO_SNDTIMEO io_timeout;
       send link (Cdio.node 0 [ Cdio.int cap ]);
       Printf.printf "worker: a server connected\n%!";
       let state = ref [] and batches = ref 0 in
       (try
          while true do
            match request_of_cd (receive link) with
            | Batch ((dels, adds), size, inputs) ->
                state := apply !state (dels, adds);
                if List.length !state <> size then begin
                  state := [];
                  send link (reply_cd (Lost "its copy of the state does not match the server's"))
                end
                else begin
                  let inputs = Array.of_list inputs in
                  let out = Array.make (Array.length inputs) None in
                  let s = !state in
                  (match pool with
                   | Some pl -> Pool.run pl (Array.length inputs) (fun i -> out.(i) <- step s inputs.(i))
                   | None -> Array.iteri (fun i inp -> out.(i) <- step s inp) inputs);
                  incr batches;
                  send link (reply_cd (Results (Array.to_list out)))
                end
          done
        with End_of_file | Sys_error _ | Unix.Unix_error _ | Failure _ | Cdio.Bad _ -> ());
       Printf.printf "worker: the server went away after %d batches\n%!" !batches
     with
     | () -> ()
     | exception (End_of_file | Sys_error _ | Unix.Unix_error _ | Failure _ | Cdio.Bad _) ->
         Printf.printf "worker: refused a connection (no key, or another program)\n%!");
    try Unix.close fd with _ -> ()
  done
