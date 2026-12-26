(* Private HTTP host for multiple strictly admitted sandbox programs. One
   scheduler serializes instance ticks; no tenant gets an admission interface.
   The operator supplies an immutable manifest and secret key. Every request
   binds deployment AND tenant before loading code. Idle eviction closes only
   that instance (its Wasm store, memory and database handle); durable state
   and compiled artifacts remain on disk. The admitted program and its native
   module stay loaded for the next wake, for at most [max_warm] deployments,
   and are reloaded when the operator replaces program.admitted.
   Native crashes and OCaml GC are shared: run this host in a bounded worker
   container, separately from the control plane, and shard its failure domain. *)
open Olc
open Oc_core

(* What a wake needs that does not change between wakes. [start] makes a new
   Wasm instance in the active context. *)
type image = { program:Elab.program; bounds:Server.sbox; stamp:float*int*int; start:unit -> unit }
type entry = { id:string; tenant:string; source:string; artifact:string; database:string;
  mutable image:image option;
  mutable live:Instance.t option; mutable used:float; mutable failed:bool; mutable starts:int }
type connection = { fd:Unix.file_descr; tls:Ol_tls.conn option; mutable tls_ready:bool;
  input:Buffer.t; mutable output:string option; mutable offset:int; since:float }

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
        Some {id;tenant;source;artifact;database;image=None;live=None;used=0.;failed=false;starts=0}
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
  s.Unix.st_mtime, s.Unix.st_size, s.Unix.st_ino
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
  if e.failed then failwith "instance stopped; operator restart required";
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
  e.starts <- e.starts+1;
  Printf.printf "instance awake: %s (%s, %.0f ms)\n%!" e.id
    (if reused then "program kept loaded" else "program loaded from disk") ((Unix.gettimeofday () -. began) *. 1000.);
  instance

let serve ?tls path ~port ~bind ~key_file ~idle ~max_warm =
  if port < 1 || port > 65535 || idle < 2. || idle > 3600. || max_warm < 1 || max_warm > 64 then
    failwith "port, idle timeout or warm capacity is outside the host limits";
  if not !Elab.sandbox then
    failwith "instance host requires --sandbox --strict";
  let tls_ctx = Option.map (fun (cert, key) -> Ol_tls.create_ctx ~cert ~key) tls in
  let key = String.trim (read key_file) in
  if String.length key < 32 then failwith "operator key must have at least 32 characters";
  let entries = ref (manifest path) in
  let manifest_stamp () = let s=Unix.stat path in s.Unix.st_mtime,s.Unix.st_size in
  let stamp = ref (manifest_stamp ()) in
  let reload () =
    try
      let changed = manifest_stamp () in
      if changed <> !stamp then begin
        let next = manifest path in
        let same a b = (a.id,a.tenant,a.source,a.artifact,a.database) = (b.id,b.tenant,b.source,b.artifact,b.database) in
        List.iter (fun old -> if not (List.exists (same old) next) then drop old) !entries;
        entries := List.map (fun entry -> Option.value ~default:entry (List.find_opt (same entry) !entries)) next;
        stamp := changed
      end
    with _ -> List.iter drop !entries; entries := [] in
  let connections : connection list ref = ref [] in
  let socket = Ol_platform.listen_socket ~host:bind ~port () in
  Ol_platform.ignore_sigpipe ();
  Ol_platform.install_shutdown_handlers ();
  let close c = (try Unix.close c.fd with _ -> ()); connections := List.filter (fun x -> x != c) !connections in
  let append_wire c s =
    if s <> "" then c.output <- Some (match c.output with None -> s | Some prev -> prev ^ s) in
  let reply c (status,headers,body) =
    let status, headers, body =
      if String.length body > 4*1024*1024 then
        (502, ["Content-Type","text/plain"], "response too large")
      else (status, headers, body) in
    let headers = headers @ ["Content-Length",string_of_int(String.length body);"Connection","close";
      "Content-Security-Policy",Server.sandbox_csp;"X-Content-Type-Options","nosniff";
      "Referrer-Policy","no-referrer";"X-DNS-Prefetch-Control","off"] in
    let plain = Printf.sprintf "HTTP/1.1 %d %s\r\n%s\r\n\r\n%s" status (Server.reason status)
      (String.concat "\r\n" (List.map (fun (k,v) -> k ^ ": " ^ v) headers)) body in
    let wire = match c.tls with
      | None -> plain
      | Some tc ->
          let enc = Ol_tls.encrypt tc plain in
          Ol_tls.shutdown tc;
          enc ^ Ol_tls.take_out tc in
    c.output <- Some wire;
    c.offset <- 0 in
  let error c status message = reply c (status,["Content-Type","text/plain"],message) in
  let request c (r:Server.request) =
    let header name = Option.value ~default:"" (List.assoc_opt name r.headers) in
    let names = List.map fst r.headers in
    let duplicate n = List.length (List.filter ((=) n) names) > 1 in
    if List.mem_assoc "transfer-encoding" r.headers || List.exists duplicate ["content-length";"x-ol-key";"x-ol-deployment";"x-ol-tenant"] then error c 400 "invalid request framing"
    else if not (equal (header "x-ol-key") key) then error c 403 "access denied"
    else match List.find_opt (fun e -> e.id = header "x-ol-deployment" && e.tenant = header "x-ol-tenant") !entries with
    | None -> error c 404 "deployment unavailable"
    | Some e when r.meth="GET" && r.target="/_ol/instance-status" ->
        reply c (200,["Content-Type","application/json"],Printf.sprintf
          "{\"resident\":%b,\"failed\":%b,\"starts\":%d,\"pid\":%d,\"loaded\":%b}" (e.live<>None) e.failed e.starts (Unix.getpid ()) (e.image<>None))
    | Some e ->
      try
        let instance = wake !entries max_warm e in
        if r.meth = "HEAD" && r.target = "/_ol/instance-ready" then begin
          e.used <- Unix.gettimeofday (); reply c (204,[],"")
        end else begin
        (* Never expose operator credentials to the uploaded program. *)
        let headers = List.filter (fun (k,_) -> not (List.mem k ["x-ol-key";"x-ol-deployment";"x-ol-tenant";"authorization";"cookie"])) r.headers in
        let rid = Instance.next_rid instance in
        let event = EvHttp (Zint.z_of_int rid, Server.now_z (), r.meth, r.target,
          header "content-type", r.body, headers, Server.random_hex ()) in
        (* Input construction uses this instance's own admitted schema. *)
        let inputs = Instance.event_inputs instance event in
        if List.exists (fun (_,vs) -> not (List.for_all text_ok vs)) inputs then error c 400 "invalid UTF-8"
        else (match Instance.tick instance ~rid inputs with
          | Error reason ->
              if Instance.stopped instance then (Printf.eprintf "instance stopped: %s: %s
%!" e.id reason; e.failed <- true; drop e);
              error c 503 "instance unavailable"
          | Ok output -> reply c (Server.respond rid (Server.Committed output)));
        e.used <- Unix.gettimeofday ()
        end
      with reason ->
        (* The operator log gets the reason; the client never does. *)
        Printf.eprintf "instance could not start: %s: %s
%!" e.id (Printexc.to_string reason);
        e.failed <- true; drop e; error c 503 "instance could not start" in
  Printf.printf "instance host: %d deployments, at most %d warm, %s://%s\n%!"
    (List.length !entries) max_warm (if tls_ctx <> None then "https" else "http")
    (Ol_platform.format_host_port bind port);
  let process_input c =
    if Buffer.length c.input > 589824 then error c 413 "request too large"
    else match Server.parse_request (Buffer.contents c.input) with
    | `Need -> () | `Bad (s,m) -> error c s m
    | `Req (r,_,used) -> if used <> Buffer.length c.input || String.length r.body > 524288 then error c 400 "one bounded request per connection" else request c r in
  while not (Ol_platform.shutdown_requested ()) do
    reload ();
    let now = Unix.gettimeofday () in
    List.iter (fun e -> if e.live <> None && now -. e.used >= idle then (stop e; Printf.printf "instance idle: %s\n%!" e.id)) !entries;
    List.iter (fun c -> if now -. c.since > 10. then close c) !connections;
    let readers = socket :: List.filter_map (fun c -> if c.output=None || not c.tls_ready then Some c.fd else None) !connections in
    let writers = List.filter_map (fun c -> if c.output<>None then Some c.fd else None) !connections in
    let readable,writable,_ =
      try Unix.select readers writers [] 0.25
      with Unix.Unix_error (Unix.EINTR, _, _) -> ([], [], []) in
    if List.mem socket readable then (try
      let fd,_ = Unix.accept socket in Unix.set_nonblock fd;
      if List.length !connections >= 64 then Unix.close fd else
        let tls = Option.map Ol_tls.create_conn tls_ctx in
        connections := !connections @ [{fd;tls;tls_ready=(tls=None);input=Buffer.create 1024;output=None;offset=0;since=Unix.gettimeofday()}]
      with Unix.Unix_error _ -> ());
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
            if c.tls_ready || c.tls = None then close c)
      with Unix.Unix_error ((Unix.EAGAIN|Unix.EWOULDBLOCK),_,_) -> () | _ -> close c) !connections
  done;
  (try Unix.close socket with _ -> ());
  let drain_until = Unix.gettimeofday () +. 2.0 in
  while !connections <> [] && Unix.gettimeofday () < drain_until do
    let writers = List.filter_map (fun c -> if c.output <> None then Some c.fd else None) !connections in
    if writers = [] then List.iter close !connections
    else
      let _, w_ready, _ = try Unix.select [] writers [] 0.1 with Unix.Unix_error _ -> ([], [], []) in
      List.iter (fun c ->
        if List.mem c.fd w_ready then
          match c.output with
          | None -> ()
          | Some s -> (
              try
                let n = Unix.single_write_substring c.fd s c.offset (String.length s - c.offset) in
                c.offset <- c.offset + n;
                if c.offset >= String.length s then close c
              with Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> () | _ -> close c))
        !connections
  done;
  List.iter close !connections;
  List.iter drop !entries;
  Printf.printf "instance host stopped cleanly\n%!"
