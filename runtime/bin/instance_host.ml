(* Private HTTP host for multiple strictly admitted sandbox programs. No tenant
   gets an admission interface. The operator supplies an immutable manifest and
   secret key. Every request binds deployment AND tenant before loading code.

   Each loaded program runs in a process of its own (a worker: this executable
   again), so what one tenant's program does to its process, an endless load, a
   native crash, a full heap, ends that process and nobody else's requests. The
   host itself runs no tenant's code: it reads requests, hands each worker one at
   a time with a deadline, and starts a worker again when it is lost. At most
   [max_warm] workers exist. Idle eviction closes the instance (its Wasm store,
   memory and database handle); durable state and compiled artifacts remain on
   disk, and the worker keeps the program and its native module for the next
   wake. With [shared] (--shared-process, and on Windows) the same code runs
   the programs inside the host: less memory, no such boundary.

   Workers have the host's user and files, so this bounds faults and time, not
   what native code that escaped Wasm could read: run the host in a bounded
   container, separately from the control plane, and shard its failure domain. *)
open Olc
open Oc_core

(* What a wake needs that does not change between wakes. [start] makes a new
   Wasm instance in the active context. *)
type image = { program:Elab.program; bounds:Server.sbox; stamp:float*float*int*int; start:unit -> unit }
(* One program, where it runs. *)
type app = { id:string; tenant:string; source:string; artifact:string; database:string;
  mutable image:image option;
  mutable live:Instance.t option; mutable used:float }

let valid s = s <> "" && String.length s <= 128 &&
  String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'-'|'_' -> true | _ -> false) s
let read path = let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
    let n = in_channel_length ic in if n > 65536 then failwith "operator file too large";
    really_input_string ic n)
let equal a b =
  let diff = ref (String.length a lxor String.length b) in
  for i=0 to String.length b-1 do
    diff := !diff lor ((if i < String.length a then Char.code a.[i] else 0) lxor Char.code b.[i])
  done; !diff = 0
let manifest path =
  let entries = String.split_on_char '\n' (read path) |> List.filter_map (fun line ->
    let line = String.trim line in
    if line = "" || String.starts_with ~prefix:"#" line then None else
    match String.split_on_char '\t' line with
    | [id;tenant;source;artifact;database] when valid id && valid tenant ->
        List.iter (fun p -> if Filename.is_relative p then failwith "manifest paths must be absolute") [source;artifact;database];
        let database = Filename.concat (Unix.realpath (Filename.dirname database)) (Filename.basename database) in
        Some {id;tenant;source;artifact;database;image=None;live=None;used=0.}
    | _ -> failwith "manifest requires deployment, tenant, source, artifact, database (tab separated)") in
  if List.length entries > 64 then failwith "manifest exceeds 64 deployments";
  if List.length (List.sort_uniq String.compare (List.map (fun e -> e.id) entries)) <> List.length entries then
    failwith "duplicate deployment";
  if List.length (List.sort_uniq String.compare (List.map (fun e -> e.database) entries)) <> List.length entries then
    failwith "deployments must have separate databases";
  entries

let stop e = Option.iter Instance.close e.live; e.live <- None
let drop e = stop e; e.image <- None
let stamp e = let s = Unix.stat (Filename.concat e.artifact "program.admitted") in
  s.Unix.st_mtime, s.Unix.st_ctime, s.Unix.st_size, s.Unix.st_ino
(* The admitted program, its cost plan and its native module: compiled from
   the admitted proofs, checked and deserialized once, then kept across
   evictions. Admitted.load's source and policy digests are a staleness check
   on an operator-owned directory; a resident instance never repeated it
   either. A replaced artifact has another stamp and is loaded again. *)
let load entries max_warm e =
  let now = stamp e in
  match e.image with
  | Some i when i.stamp = now -> i
  | _ ->
    e.image <- None;
    let rec room () =
      let loaded = List.filter (fun x -> x.image <> None) entries in
      if List.length loaded >= max_warm then
        match List.sort (fun a b -> compare a.used b.used) (List.filter (fun x -> x.live = None) loaded) with
        | oldest :: _ -> oldest.image <- None; room ()
        | [] -> () in
    room ();
    let p, client, bounds, max_memory = Admitted.load e.artifact e.source in
    Server.check_platform p;
    if List.exists (fun name -> List.mem_assoc name p.Elab.rels) ["clock";"ws_open";"ws_msg";"ws_close"] then
      failwith "clock and socket events are outside the HTTP instance profile";
    if client <> None then failwith "browser sockets are outside the instance HTTP profile";
    let prepared = match Girwasm.prepare_server ~cache_dir:e.artifact ~sandbox:true p.prog max_int with
      | Ok m -> m | Error _ -> failwith "compiled Wasm could not load" in
    let start () = match Girwasm.register_prepared ~sandbox:true ~max_memory prepared with
      | Ok () -> () | Error _ -> failwith "compiled Wasm could not load" in
    let i = { program=p; bounds; stamp=now; start } in
    e.image <- Some i; i
let wake entries max_warm e =
  match e.live with Some i -> i | None ->
  let began = Unix.gettimeofday () in
  let warm = List.filter (fun e -> e.live <> None) entries in
  if List.length warm >= max_warm then stop (List.hd (List.sort (fun a b -> compare a.used b.used) warm));
  let before = e.image in
  let image = load entries max_warm e in
  let reused = match before with Some i -> i == image | None -> false in
  let p = image.program in
  let instance = Instance.create ~initialize:image.start ~db_path:e.database ~admitted_bounds:image.bounds
    ~identity:{tenant=e.tenant;deployment=e.id} ~limits:(Option.get !Server.sandbox_limits)
    ~tick_limit:!Server.tick_limit p in
  (* The same boot contract as the standalone host, before any request. *)
  let rid = Instance.next_rid instance in
  let event = EvBoot (Zint.z_of_int rid, Server.now_z ()) in
  let inputs = Olart.event_facts p.prog.decls (Server.schema p) event in
  (match Instance.tick instance ~rid inputs with Error m -> Instance.close instance; failwith m | Ok _ -> ());
  e.live <- Some instance;
  Printf.printf "instance awake: %s (%s, %.0f ms)\n%!" e.id
    (if reused then "program kept loaded" else "program loaded from disk") ((Unix.gettimeofday () -. began) *. 1000.);
  instance

(* ---------- one request, in the worker or, when shared, in the host ---------- *)

type page = int * (string * string) list * string
type job = Start | Request of Server.request | Sleep
type result =
  | Page of page
  | Stopped     (* this request's tick failed (a trap, a quota, an outcome): its instance is
                   closed, and the next request wakes one from the last committed state *)
  | Not_started (* the program did not load, or its stored state is refused, or is in use by
                   another host: what is not so for ever is tried again *)
type answer = { woke:bool; resident:bool; loaded:bool; result:result }

let max_page = 4*1024*1024
let plain status text = Page (status, ["Content-Type","text/plain"], text)
let size (_,headers,body) = List.fold_left (fun n (k,v) -> n + String.length k + String.length v) (String.length body) headers
(* The operator log gets the reason; the client never does. *)
let log_error what e reason = Printf.eprintf "%s: %s: %s\n%!" what e.id reason
let why = function Storage.Error m | Failure m | Invalid_argument m | Sys_error m -> m | e -> Printexc.to_string e

let perform apps max_warm e job =
  let woke = ref false in
  let result =
    try match job with
    | Sleep -> stop e; Page (204,[],"")
    | Start | Request _ ->
      let instance = match e.live with Some i -> i | None -> let i = wake apps max_warm e in woke := true; i in
      match job with Start | Sleep -> Page (204,[],"") | Request r ->
        (* Never expose operator credentials to the uploaded program. *)
        let headers = List.filter (fun (k,_) -> not (List.mem k ["x-ol-key";"x-ol-deployment";"x-ol-tenant";"authorization";"cookie"])) r.headers in
        let rid = Instance.next_rid instance in
        let event = EvHttp (Zint.z_of_int rid, Server.now_z (), r.meth, r.target,
          Option.value ~default:"" (List.assoc_opt "content-type" r.headers), r.body, headers, Server.random_hex ()) in
        match Instance.refused event with Some (status,text) -> plain status text | None ->
        (* Input construction uses this instance's own admitted schema. *)
        let inputs = Instance.event_inputs instance event in
        if List.exists (fun (_,vs) -> not (List.for_all text_ok vs)) inputs then plain 400 "invalid UTF-8"
        else (match Instance.tick instance ~rid inputs with
          | Error reason when Instance.stopped instance -> log_error "instance stopped" e reason; stop e; Stopped
          | Error _ -> plain 503 "instance unavailable"
          | Ok output ->
              let page = Server.respond_public ~say:(log_error "request failed" e) ~what:(r.meth ^ " " ^ r.target)
                rid (Server.Committed output) in
              if size page > max_page then plain 502 "response too large" else Page page)
    with reason -> log_error "instance could not start" e (why reason); drop e; Not_started in
  { woke = !woke; resident = e.live <> None; loaded = e.image <> None; result }

(* ---------- between host and worker: length-prefixed trees of the proved codec ---------- *)

let frame t = let s = Cdio.to_string t in
  let b = Bytes.create 4 in Bytes.set_int32_be b 0 (Int32.of_int (String.length s)); Bytes.to_string b ^ s
let length_of s = Int32.to_int (String.get_int32_be s 0) land 0xffffffff
let tree s = match Cdio.of_string s with Some t -> t | None -> Cdio.bad "not a message"
let strings = Cdio.(list (pair str str)) and get_strings = Cdio.(get_list (get_pair get_str get_str))
(* what one message may hold: a request (64 KiB of head, 512 KiB of body), an answer *)
let max_request = 1 lsl 20 and max_answer = max_page + 65536

(* With the deployment goes the digest of the executable, which the artifact and the
   compiled files are bound to: hashing it is most of what a small program's load costs. *)
let of_app e = Cdio.(node 0 [str (Admitted.compiler ()); str e.id; str e.tenant; str e.source; str e.artifact; str e.database])
let to_app t = match List.map Cdio.get_str (Cdio.get_node 0 t) with
  | [compiler;id;tenant;source;artifact;database] ->
      Proofcache.known_build := Some compiler;
      {id;tenant;source;artifact;database;image=None;live=None;used=0.}
  | _ -> Cdio.bad "expected a deployment"
let of_job = function
  | Start -> Cdio.node 1 []
  | Request r -> Cdio.(node 2 [str r.Server.meth; str r.target; strings r.headers; str r.body])
  | Sleep -> Cdio.node 3 []
let to_job t = match t with
  | CdNode (n, [meth;target;headers;body]) when Cdio.is_tag 2 n ->
      Request { Server.meth = Cdio.get_str meth; target = Cdio.get_str target; headers = get_strings headers; body = Cdio.get_str body }
  | CdNode (n, []) when Cdio.is_tag 1 n -> Start
  | CdNode (n, []) when Cdio.is_tag 3 n -> Sleep
  | _ -> Cdio.bad "expected a job"
let of_answer a = Cdio.(node 4 [bool a.woke; bool a.resident; bool a.loaded;
  match a.result with
  | Page (status,headers,body) -> node 0 [int status; strings headers; str body]
  | Stopped -> node 1 [] | Not_started -> node 2 []])
let to_answer t = match Cdio.get_node 4 t with
  | [woke;resident;loaded;result] ->
      { woke = Cdio.get_bool woke; resident = Cdio.get_bool resident; loaded = Cdio.get_bool loaded; result = match result with
        | CdNode (n, [status;headers;body]) when Cdio.is_tag 0 n ->
            Page (Cdio.get_int status, get_strings headers, Cdio.get_str body)
        | CdNode (n, []) when Cdio.is_tag 1 n -> Stopped
        | CdNode (n, []) when Cdio.is_tag 2 n -> Not_started
        | _ -> Cdio.bad "expected a result" }
  | _ -> Cdio.bad "expected an answer"

(* The worker: its deployment and then one job after another from standard input, a
   socket to the host, each answered there. When the host closes it, the worker closes
   its database, as a server that stops does, and ends. *)
let worker_variable = "OL_INSTANCE_WORKER"
(* this very executable, also when another has taken its name since *)
let executable () = if Sys.file_exists "/proc/self/exe" then "/proc/self/exe" else Sys.executable_name
let work () =
  List.iter (fun s -> Sys.set_signal s Sys.Signal_ignore) [Sys.sigint; Sys.sigterm; Sys.sigpipe];
  (* out of memory, the system should end this process and not the host *)
  (try Out_channel.with_open_text "/proc/self/oom_score_adj" (fun oc -> output_string oc "500") with Sys_error _ -> ());
  let rec exactly n b from = if from < n then
    match Unix.read Unix.stdin b from (n-from) with
    | 0 -> raise End_of_file | k -> exactly n b (from+k)
    | exception Unix.Unix_error (Unix.EINTR,_,_) -> exactly n b from in
  let receive () =
    let b = Bytes.create 4 in exactly 4 b 0;
    let n = length_of (Bytes.to_string b) in
    if n > max_request then Cdio.bad "message too large";
    let b = Bytes.create n in exactly n b 0; tree (Bytes.unsafe_to_string b) in
  let e = to_app (receive ()) in
  (try
    while true do
      let answer = frame (of_answer (perform [e] 1 e (to_job (receive ())))) in
      ignore (Unix.write_substring Unix.stdin answer 0 (String.length answer))
    done
  with End_of_file | Unix.Unix_error _ -> ());
  drop e; exit 0

(* ---------- the host ---------- *)

type connection = { fd:Unix.file_descr; tls:Ol_tls.conn option; mutable tls_ready:bool;
  input:Buffer.t; mutable output:string option; mutable offset:int;
  mutable since:float; (* when it was accepted, then when its reply was ready *)
  mutable known:bool;  (* it has shown the operator key *)
  mutable phase:[`Reading | `Waiting | `Replied] }
type worker = { pid:int; pipe:Unix.file_descr; received:Buffer.t; mutable sending:string;
  mutable until:float option; (* while it has a job, or is leaving: when that must be done *)
  mutable leaving:bool;       (* told to end; it closes its end of the pipe when it has *)
  mutable serving:connection option }
type entry = { app:app; mutable worker:worker option; queue:(connection * job * float) Queue.t;
  mutable resident:bool; mutable loaded:bool; mutable starts:int;
  mutable failed:bool; (* the last request or start failed; cleared by the next that does not *)
  mutable failures:int; mutable retry:float }

let leave_seconds = 3. (* for closing the database when it is told to end *)
let load_seconds = 60. (* for a job that may load and start the program *)
let job_seconds = 10.  (* for a request to a resident instance *)
let wait_seconds = 60. (* a request's wait for its turn *)
let max_queued = 16    (* requests waiting for one deployment, of the 64 connections *)
let max_connections = 64

(* The first failure to start is tried again by the next request, later ones after
   1, 2, 4, .. 30 seconds. A program whose stored state is refused is so refused each
   time: it runs again only when the operator has put the state right. *)
let delay failures = if failures <= 1 then 0. else Float.min 30. (2. ** float_of_int (min 10 (failures-2)))

(* A page as HTTP can carry it: a worker's answer is not taken on trust. *)
let sound (status,headers,_) = status >= 200 && status <= 599 && List.for_all (fun (k,v) ->
  k <> "" && String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'-'|'_' -> true | _ -> false) k
  && String.for_all (fun c -> c = '\t' || (c >= ' ' && c <> '\127')) v) headers

let serve ?tls ?(shared=false) path ~port ~bind ~key_file ~idle ~max_warm =
  if port < 1 || port > 65535 || idle < 2. || idle > 3600. || max_warm < 1 || max_warm > 64 then
    failwith "port, idle timeout or warm capacity is outside the host limits";
  if not !Elab.sandbox then
    failwith "instance host requires --sandbox --strict";
  if Sys.getenv_opt worker_variable = Some "1" then work ();
  let shared = shared || Sys.win32 in
  let tls_ctx = Option.map (fun (cert, key) -> Ol_tls.create_ctx ~cert ~key) tls in
  let key = String.trim (read key_file) in
  if String.length key < 32 then failwith "operator key must have at least 32 characters";
  if not shared then (ignore (Admitted.compiler ()); Gc.compact () (* it read the whole executable *));
  let fresh app = { app; worker=None; queue=Queue.create (); resident=false; loaded=false; starts=0; failed=false; failures=0; retry=0. } in
  let digest () = match read path with s -> Digest.string s | exception e -> Printexc.to_string e in
  let seen = ref (digest ()) in
  let entries = ref (List.map fresh (manifest path)) in
  let now = ref (Unix.gettimeofday ()) in
  let connections : connection list ref = ref [] in
  let socket = Ol_platform.listen_socket ~host:bind ~port () in
  Unix.set_close_on_exec socket; Unix.set_nonblock socket;
  Ol_platform.ignore_sigpipe ();
  Ol_platform.install_shutdown_handlers ();
  let close c = (try Unix.close c.fd with _ -> ()); connections := List.filter (fun x -> x != c) !connections in
  let append_wire c s =
    if s <> "" then c.output <- Some (match c.output with None -> s | Some prev -> prev ^ s) in
  let reply c page =
    let status, headers, body =
      if size page > max_page then (502, ["Content-Type","text/plain"], "response too large")
      else if not (sound page) then (502, ["Content-Type","text/plain"], "invalid response")
      else page in
    let headers = headers @ ["Content-Length",string_of_int(String.length body);"Connection","close";
      "Content-Security-Policy",Server.sandbox_csp;"X-Content-Type-Options","nosniff";
      "Referrer-Policy","same-origin";"X-DNS-Prefetch-Control","off"] in
    let plain = Printf.sprintf "HTTP/1.1 %d %s\r\n%s\r\n\r\n%s" status (Server.reason status)
      (String.concat "\r\n" (List.map (fun (k,v) -> k ^ ": " ^ v) headers)) body in
    (* after what is still to be written: the end of a TLS handshake *)
    append_wire c (match c.tls with
      | None -> plain
      | Some tc ->
          let enc = Ol_tls.encrypt tc plain in
          Ol_tls.shutdown tc;
          enc ^ Ol_tls.take_out tc);
    c.phase <- `Replied; c.since <- !now in
  let error ?(headers=[]) c status message = reply c (status,("Content-Type","text/plain")::headers,message) in

  (* ---- workers ---- *)
  let state e = if shared then (e.app.live <> None, e.app.image <> None) else (e.resident, e.loaded) in
  (* An idle worker is told to end, so that it closes its database (all of the state
     is then in the one file); one that hangs or was in the middle of something is
     killed, by which nothing is lost: a commit is durable before its answer. *)
  let leave e = Option.iter (fun w ->
    w.leaving <- true; w.until <- Some (!now +. leave_seconds);
    try Unix.shutdown w.pipe Unix.SHUTDOWN_SEND with Unix.Unix_error _ -> ()) e.worker in
  let end_worker e = match e.worker with None -> () | Some w ->
    (try Unix.kill w.pid Sys.sigkill with Unix.Unix_error _ -> ());
    let rec reap () = try ignore (Unix.waitpid [] w.pid) with Unix.Unix_error (Unix.EINTR,_,_) -> reap () | Unix.Unix_error _ -> () in
    reap ();
    (try Unix.close w.pipe with Unix.Unix_error _ -> ());
    e.worker <- None; e.resident <- false; e.loaded <- false in
  (* the same for several, and wait for it *)
  let end_workers es =
    let idle = List.filter (fun e -> match e.worker with Some w -> w.until = None || w.leaving | None -> false) es in
    List.iter leave idle;
    let until = Unix.gettimeofday () +. leave_seconds in
    let rec gone w =
      let left = until -. Unix.gettimeofday () in
      if left > 0. then match Unix.select [w.pipe] [] [] left with
        | [], _, _ -> ()
        | _ -> (match Unix.read w.pipe (Bytes.create 4096) 0 4096 with 0 -> () | _ -> gone w)
        | exception Unix.Unix_error (Unix.EINTR,_,_) -> gone w in
    List.iter (fun e -> try Option.iter gone e.worker with Unix.Unix_error _ -> ()) idle;
    List.iter end_worker es in
  let not_started e =
    e.failed <- true; e.failures <- e.failures+1; e.retry <- !now +. delay e.failures in
  let finish e c job (a:answer) =
    e.resident <- a.resident; e.loaded <- a.loaded; e.app.used <- !now;
    if a.woke then e.starts <- e.starts+1;
    let to_client f = Option.iter f c in
    match a.result with
    | Page page -> if job <> Sleep then (e.failed <- false; e.failures <- 0); to_client (fun c -> reply c page)
    | Stopped -> e.failed <- true; e.failures <- 0; to_client (fun c -> error c 503 "instance unavailable")
    | Not_started -> not_started e; to_client (fun c -> error c 503 "instance could not start") in
  let lost e w why =
    log_error "instance stopped" e.app why;
    end_worker e; not_started e;
    Option.iter (fun c -> if List.memq c !connections then error c 503 "instance unavailable") w.serving in
  let start_worker e =
    let ours, theirs = Unix.socketpair ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
    let env = Array.append (Array.of_list (List.filter (fun v -> not (String.starts_with ~prefix:(worker_variable ^ "=") v))
      (Array.to_list (Unix.environment ())))) [| worker_variable ^ "=1" |] in
    match Unix.create_process_env (executable ()) Sys.argv env theirs Unix.stdout Unix.stderr with
    | pid -> Unix.close theirs; Unix.set_nonblock ours;
        let w = { pid; pipe=ours; received=Buffer.create 4096; sending=frame (of_app e.app); until=None; leaving=false; serving=None } in
        e.worker <- Some w; w
    | exception x -> Unix.close ours; Unix.close theirs; raise x in
  let give e w c job =
    w.sending <- w.sending ^ frame (of_job job);
    w.serving <- c;
    w.until <- Some (!now +. if e.resident then job_seconds else load_seconds) in
  (* A place for one more worker: when there are [max_warm], that of the least
     recently used one with nothing to do, once it has ended. *)
  let room () =
    let running = List.filter (fun e -> e.worker <> None) !entries in
    List.length running < max_warm || begin
      if not (List.exists (fun e -> match e.worker with Some w -> w.leaving | None -> false) running) then
        List.sort (fun a b -> compare a.app.used b.app.used)
          (List.filter (fun e -> match e.worker with Some w -> w.until = None | None -> false) running)
        |> List.to_seq |> Seq.take 1 |> Seq.iter leave;
      false
    end in
  (* One job at a time to each deployment that has any, longest wait first. *)
  let dispatch () =
    let rec head e = match Queue.peek_opt e.queue with
      | Some (c,_,_) when not (List.memq c !connections) -> ignore (Queue.pop e.queue); head e
      | Some (c,_,at) when !now -. at > wait_seconds -> ignore (Queue.pop e.queue); error c 503 "instance busy"; head e
      | Some (_,_,at) -> Some (at,e) | None -> None in
    List.iter (fun (_,e) ->
      if !now < e.retry then begin
        let headers = ["Retry-After",string_of_int (int_of_float (ceil (e.retry -. !now)))] in
        Queue.iter (fun (c,_,_) -> error c 503 "instance could not start" ~headers) e.queue;
        Queue.clear e.queue
      end else match e.worker with
      | Some { until=Some _; _ } -> ()
      | w when shared || w <> None || room () ->
          let c,job,_ = Queue.pop e.queue in
          if shared then begin
            e.app.used <- !now;
            let a = perform (List.map (fun e -> e.app) !entries) max_warm e.app job in
            now := Unix.gettimeofday (); finish e (Some c) job a
          end else (try give e (match w with Some w -> w | None -> start_worker e) (Some c) job
            with Unix.Unix_error (x,_,_) ->
              log_error "instance could not start" e.app (Unix.error_message x);
              end_worker e; not_started e; error c 503 "instance could not start")
      | _ -> ())
      (List.sort (fun (a,_) (b,_) -> compare a b) (List.filter_map head !entries)) in
  let from_worker e w =
    let bytes = Bytes.create 65536 in
    match Unix.read w.pipe bytes 0 65536 with
    | 0 when w.leaving -> end_worker e
    | exception Unix.Unix_error ((Unix.EAGAIN|Unix.EWOULDBLOCK|Unix.EINTR),_,_) -> ()
    | exception Unix.Unix_error (x,_,_) -> lost e w (Unix.error_message x)
    | 0 -> lost e w "its process ended"
    | n ->
        Buffer.add_subbytes w.received bytes 0 n;
        let have = Buffer.length w.received in
        if have >= 4 then begin
          let want = 4 + length_of (Buffer.sub w.received 0 4) in
          if w.until = None || want > 4 + max_answer || have > want then lost e w "its process broke the protocol"
          else if have = want then
            match to_answer (tree (Buffer.sub w.received 4 (want-4))) with
            | exception Cdio.Bad _ -> lost e w "its process broke the protocol"
            | a ->
                let c = Option.bind w.serving (fun c -> if List.memq c !connections then Some c else None) in
                let asleep = w.serving = None in
                Buffer.reset w.received; w.until <- None; w.serving <- None;
                finish e c (if asleep then Sleep else Start) a
        end in
  let to_worker e w =
    match Unix.single_write_substring w.pipe w.sending 0 (String.length w.sending) with
    | n -> w.sending <- String.sub w.sending n (String.length w.sending - n)
    | exception Unix.Unix_error ((Unix.EAGAIN|Unix.EWOULDBLOCK|Unix.EINTR),_,_) -> ()
    | exception Unix.Unix_error (x,_,_) -> lost e w (Unix.error_message x) in
  let sleep e =
    (if shared then ignore (perform [] max_warm e.app Sleep)
     else Option.iter (fun w -> give e w None Sleep) e.worker);
    Printf.printf "instance idle: %s\n%!" e.app.id in
  let remove e =
    let w = e.worker in
    end_workers [e]; drop e.app;
    let gone c = if List.memq c !connections then error c 404 "deployment unavailable" in
    Option.iter (fun w -> Option.iter gone w.serving) w;
    Queue.iter (fun (c,_,_) -> gone c) e.queue; Queue.clear e.queue in

  (* The manifest as it was last good: a file that is being written, or has a
     mistake in it, changes nothing until it is right, and says so in the log.
     An empty one is right, and removes every deployment. *)
  let read_manifest () =
    let current = digest () in
    if current <> !seen then begin
      seen := current;
      match manifest path with
      | exception reason ->
          Printf.eprintf "instance host: the manifest is not used, the last good one stays: %s\n%!"
            (why reason)
      | next ->
          let same a b = (a.id,a.tenant,a.source,a.artifact,a.database) = (b.id,b.tenant,b.source,b.artifact,b.database) in
          let old = !entries in
          entries := List.map (fun app -> match List.find_opt (fun e -> same app e.app) old with Some e -> e | None -> fresh app) next;
          List.iter (fun e -> if not (List.memq e !entries) then remove e) old
    end in

  let request c (r:Server.request) =
    let header name = Option.value ~default:"" (List.assoc_opt name r.headers) in
    let names = List.map fst r.headers in
    let ready = r.meth = "HEAD" && r.target = "/_ol/instance-ready" in
    let duplicate n = List.length (List.filter ((=) n) names) > 1 in
    if List.mem_assoc "transfer-encoding" r.headers || List.exists duplicate ["content-length";"x-ol-key";"x-ol-deployment";"x-ol-tenant"] then error c 400 "invalid request framing"
    else if not (equal (header "x-ol-key") key) then error c 403 "access denied"
    else match List.find_opt (fun e -> e.app.id = header "x-ol-deployment" && e.app.tenant = header "x-ol-tenant") !entries with
    | None -> error c 404 "deployment unavailable"
    | Some e when r.meth="GET" && r.target="/_ol/instance-status" ->
        let resident, loaded = state e in
        reply c (200,["Content-Type","application/json"],Printf.sprintf
          "{\"resident\":%b,\"failed\":%b,\"starts\":%d,\"pid\":%d,\"loaded\":%b}" resident e.failed e.starts (Unix.getpid ()) loaded)
    (* what the standalone server refuses before a program sees it: the gateway passes
       on the visitor's Host, Origin and Sec-Fetch-Site *)
    | Some _ when not ready && not (Server.host_ok r.headers) -> error c 421 "this server does not go by that name"
    | Some e when not (Server.own_site r.meth r.headers || Server.cross_origin_post_allowed ()) ->
        log_error "request refused" e.app (Server.Metrics.plain (Server.Metrics.short (r.meth ^ " " ^ r.target)) ^
          ": sent by a page of another site (--allow-cross-origin-post lets such requests in)");
        error c 403 "a page of another site cannot send this request"
    | Some e when Queue.length e.queue >= max_queued -> error c 503 "instance busy" ~headers:["Retry-After","1"]
    | Some e ->
        c.phase <- `Waiting;
        Queue.push (c, (if ready then Start else Request r), !now) e.queue in
  (* The operator key is checked as soon as the head is there: without it a
     connection cannot make the host hold a body. *)
  let known c = c.known || begin
    let s = Buffer.contents c.input in
    match Server.find_sub s "\r\n\r\n" with
    | None -> if String.length s > Server.max_head then error c 431 "request head too large"; false
    | Some i ->
        let headers = match Server.split_crlf (String.sub s 0 i) with
          | Some (_ :: lines) -> Server.parse_headers_strict lines | _ -> None in
        (match Option.map (List.filter (fun (k,_) -> k = "x-ol-key")) headers with
         | None -> error c 400 "bad request"
         | Some [_,k] when equal k key -> c.known <- true
         | Some (_::_::_) -> error c 400 "invalid request framing"
         | Some _ -> error c 403 "access denied");
        c.known
  end in
  let process_input c =
    if c.phase = `Reading && known c then
    if Buffer.length c.input > 589824 then error c 413 "request too large"
    else match Server.parse_request (Buffer.contents c.input) with
    | `Need -> () | `Bad (s,m) -> error c s m
    | `Req (r,_,used) -> if used <> Buffer.length c.input || String.length r.body > 524288 then error c 400 "one bounded request per connection" else request c r in
  Printf.printf "instance host: %d deployments, at most %d warm, %s, %s://%s\n%!"
    (List.length !entries) max_warm (if shared then "all in this process" else "each in its own process")
    (if tls_ctx <> None then "https" else "http")
    (Ol_platform.format_host_port bind port);

  let rec accept budget =
    if budget > 0 then match Unix.accept ~cloexec:true socket with
    | exception Unix.Unix_error _ -> ()
    | fd,_ ->
      Unix.set_nonblock fd;
      (* full: the oldest connection that has not shown the key makes way, so
         that idle strangers cannot keep the operator out *)
      if List.length !connections >= max_connections then
        Option.iter close (List.find_opt (fun c -> not c.known && c.phase = `Reading) !connections);
      if List.length !connections >= max_connections then Unix.close fd
      else connections := !connections @ [{fd;tls=Option.map Ol_tls.create_conn tls_ctx;tls_ready=(tls_ctx=None);input=Buffer.create 1024;
        output=None;offset=0;since= !now;known=false;phase=`Reading}];
      accept (budget-1) in
  let turn ~accepting wait =
    let reading c = c.phase = `Reading && (c.output=None || not c.tls_ready) in
    let workers = List.filter_map (fun e -> Option.map (fun w -> e,w) e.worker) !entries in
    let readers = (if accepting then [socket] else []) @ List.filter_map (fun c -> if reading c then Some c.fd else None) !connections
      @ List.map (fun (_,w) -> w.pipe) workers in
    let writers = List.filter_map (fun c -> if c.output<>None then Some c.fd else None) !connections
      @ List.filter_map (fun (_,w) -> if w.sending <> "" then Some w.pipe else None) workers in
    let readable,writable,_ =
      try Unix.select readers writers [] wait
      with Unix.Unix_error (Unix.EINTR, _, _) -> ([], [], []) in
    now := Unix.gettimeofday ();
    let current e w = match e.worker with Some x -> x == w | None -> false in
    List.iter (fun (e,w) ->
      if List.mem w.pipe writable then to_worker e w;
      if current e w && List.mem w.pipe readable then from_worker e w;
      if current e w then match w.until with
        | Some t when !now > t -> if w.leaving then end_worker e else lost e w "it did not answer in time"
        | _ -> ()) workers;
    let served = !connections in
    if List.mem socket readable then accept 32;
    List.iter (fun c ->
      try
        if List.mem c.fd readable then begin
          let bytes = Bytes.create 16384 in
          let n = Unix.read c.fd bytes 0 16384 in
          if n=0 then close c else
            match c.tls with
            | None -> Buffer.add_subbytes c.input bytes 0 n; process_input c
            | Some tc ->
                Ol_tls.feed tc bytes 0 n;
                if not c.tls_ready then begin
                  match Ol_tls.handshake tc with
                  | `Done -> c.tls_ready <- true; append_wire c (Ol_tls.take_out tc)
                  | `Want_io -> append_wire c (Ol_tls.take_out tc)
                end;
                if c.tls_ready then begin
                  let rec drain_p () =
                    match Ol_tls.read tc 16384 with
                    | Ol_tls.Data s -> Buffer.add_string c.input s; drain_p ()
                    | Ol_tls.Want_io | Ol_tls.Eof -> ()
                  in
                  drain_p ();
                  append_wire c (Ol_tls.take_out tc);
                  if Buffer.length c.input > 0 then process_input c
                end
        end;
        if List.mem c.fd writable then match c.output with None -> () | Some s ->
          let n = Unix.single_write_substring c.fd s c.offset (String.length s-c.offset) in
          c.offset <- c.offset+n;
          if c.offset=String.length s then (
            c.output <- None; c.offset <- 0;
            if c.phase = `Replied then close c)
      with Unix.Unix_error ((Unix.EAGAIN|Unix.EWOULDBLOCK),_,_) -> () | _ -> close c) served;
    List.iter (fun c -> if c.phase <> `Waiting && !now -. c.since > 10. then close c) !connections;
    dispatch () in
  let looked = ref 0. in
  while not (Ol_platform.shutdown_requested ()) do
    if !now -. !looked >= 0.25 then (looked := !now; read_manifest ());
    List.iter (fun e ->
      let busy = (match e.worker with Some w -> w.until <> None | None -> false) || not (Queue.is_empty e.queue) in
      if fst (state e) && not busy && !now -. e.app.used >= idle then sleep e) !entries;
    turn ~accepting:true 0.25
  done;
  (try Unix.close socket with _ -> ());
  (* what has begun may finish and be answered, for two seconds *)
  List.iter (fun c -> if c.phase = `Reading then close c) !connections;
  let drain_until = Unix.gettimeofday () +. 2.0 in
  while !connections <> [] && Unix.gettimeofday () < drain_until do turn ~accepting:false 0.1 done;
  List.iter close !connections;
  end_workers !entries;
  List.iter (fun e -> drop e.app) !entries;
  Printf.printf "instance host stopped cleanly\n%!"
