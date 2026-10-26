(* A primary and its standby (Replication): todos are added through the
   primary, the primary is killed (SIGKILL, mid-traffic), and every add it
   answered is in the standby, which then serves. Usage: failover_check
   OL_EXE (from dune, which builds ol.exe). *)

let fail fmt = Printf.ksprintf (fun m -> print_endline ("failover: " ^ m); exit 1) fmt

let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "ol_failover_%d" (Unix.getpid ()))

let todo =
  let rec up d n = if n = 0 then d else up (Filename.dirname d) (n - 1) in
  (* the test runs in runtime/_build/default/test *)
  Filename.concat (up (Sys.getcwd ()) 4) "examples/todo/todo.ol"

let spawn ol args log =
  let out = Unix.openfile log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o644 in
  let pid = Unix.create_process ol (Array.of_list (ol :: args)) Unix.stdin out out in
  Unix.close out;
  pid

let rec wait_port port n =
  if n = 0 then fail "nothing listens on port %d" port;
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  match Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port)) with
  | () -> Unix.close s
  | exception Unix.Unix_error _ -> Unix.close s; Unix.sleepf 0.1; wait_port port (n - 1)

(* one HTTP request; the status, or None if the connection failed *)
let http port meth path body =
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  match
    Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
    let req =
      Printf.sprintf "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: %d\r\n\r\n%s"
        meth path (String.length body) body
    in
    ignore (Unix.write_substring s req 0 (String.length req));
    let b = Buffer.create 4096 and chunk = Bytes.create 4096 in
    let rec read () = match Unix.read s chunk 0 4096 with 0 -> () | k -> Buffer.add_subbytes b chunk 0 k; read () in
    read ();
    Buffer.contents b
  with
  | text ->
      Unix.close s;
      (match String.split_on_char ' ' text with _ :: code :: _ -> Some (int_of_string_opt code, text) | _ -> None)
  | exception Unix.Unix_error _ -> Unix.close s; None

let () =
  let ol = Sys.argv.(1) in
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  (try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let f n = Filename.concat dir n in
  let standby = spawn ol [ "run"; todo; "--db"; f "s.sqlite"; "--standby"; "9131"; "--port"; "8131" ] (f "s.log") in
  wait_port 9131 100;
  let primary = spawn ol [ "run"; todo; "--db"; f "p.sqlite"; "--replicate-to"; "127.0.0.1:9131"; "--port"; "8130" ] (f "p.log") in
  wait_port 8130 100;
  (* adds, answered one after another; the primary dies after a random one,
     with the next one possibly in flight *)
  let answered = ref [] in
  let kill_after = 40 + Random.int 40 in
  let killer =
    Domain.spawn (fun () ->
        while List.length !answered < kill_after do Unix.sleepf 0.001 done;
        Unix.kill primary Sys.sigkill)
  in
  (try
     for i = 1 to 1000 do
       let t = Printf.sprintf "t%d" i in
       match http 8130 "POST" "/add" ("title=" ^ t) with
       | Some (Some 303, _) -> answered := t :: !answered
       | _ -> raise Exit
     done
   with Exit -> ());
  Domain.join killer;
  ignore (Unix.waitpid [] primary);
  wait_port 8131 100;
  let page = match http 8131 "GET" "/" "" with Some (Some 200, text) -> text | _ -> fail "the standby did not take over" in
  let has t =
    let n = String.length t + 1 and needle = ">" ^ t in
    let rec go i = i + n <= String.length page && ((String.sub page i n = needle && (i + n = String.length page || page.[i + n] = '<')) || go (i + 1)) in
    go 0
  in
  let missing = List.filter (fun t -> not (has t)) !answered in
  Unix.kill standby Sys.sigterm;
  ignore (Unix.waitpid [] standby);
  if missing <> [] then fail "%d answered adds are not in the standby: %s" (List.length missing) (String.concat " " missing);
  Printf.printf "failover: the primary was killed after %d answered adds; the standby took over with every one of them\n"
    (List.length !answered)
