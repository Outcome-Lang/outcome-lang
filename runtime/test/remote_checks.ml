(* Remote tick workers (runtime/src/remote.ml): the keyed link and its
   messages in the proved codec.

   A worker with a key runs in a child process. A connection that is not an
   ol link, and a server with another key, are refused, and the worker goes
   on serving. A server with the key gets its batches computed: the worker's
   copy of the state follows the changes it is sent (IncrState.apply_delta),
   and every result comes back as the worker computed it. *)

open Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("remote: " ^ m); exit 1) fmt
let z n = VInt (Zint.z_of_int n)

let src = {|input add(rid: int, n: int)
state num(n: int)
next num(n) :- num(n).
next num(n) :- add(_, n).
|}

(* what the worker computes for a tick: easy to compute here too *)
let step (s : db) (inp : db) : Olc.Remote.result = Some (Some (add_facts inp s), Some ([], inp))

let rec connect_raw port tries =
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  match Unix.connect sock (Unix.ADDR_INET (Unix.inet_addr_loopback, port)) with
  | () -> sock
  | exception Unix.Unix_error _ when tries > 0 ->
      Unix.close sock;
      Unix.sleepf 0.1;
      connect_raw port (tries - 1)

let () =
  let p = Elab.compile ~file:"remote.ol" src in
  let key = "remote-checks-shared-secret-0001" in
  let port = 21000 + (Unix.getpid () mod 20000) in
  let pid =
    match Unix.fork () with
    | 0 ->
        (try Olc.Remote.serve_worker p ~host:"127.0.0.1" ~port ~key ~pool:None ~step with _ -> ());
        exit 0
    | pid -> pid
  in
  Fun.protect ~finally:(fun () -> (try Unix.kill pid Sys.sigkill with _ -> ()); ignore (Unix.waitpid [] pid))
  @@ fun () ->
  (* not an ol link: refused, and the worker goes on *)
  let sock = connect_raw port 100 in
  let oc = Unix.out_channel_of_descr sock in
  output_string oc "GET / HTTP/1.1\r\nHost: x\r\n\r\n";
  flush oc;
  (try ignore (input_char (Unix.in_channel_of_descr sock)) with _ -> ());
  Unix.close sock;
  (* another key: refused *)
  Olc.Remote.connect ~key:"another-shared-secret-of-16+" p [ Printf.sprintf "127.0.0.1:%d" port ];
  if !Olc.Remote.workers <> [] then fail "a server with another key was taken";
  (* the key: served *)
  Olc.Remote.connect ~key p [ Printf.sprintf "127.0.0.1:%d" port ];
  if List.length !Olc.Remote.workers <> 1 then fail "a server with the key was refused";
  let state = ref [] in
  for batch = 1 to 20 do
    let inputs = Array.init 1 (fun i -> [ ("add", [ z batch; z (batch * 10 + i) ]) ]) in
    let jobs = Olc.Remote.dispatch !state inputs 0 in
    if jobs = [] then fail "batch %d was not handed out" batch;
    let results = Array.make (Array.length inputs) None in
    Olc.Remote.collect jobs results (fun r -> Some r);
    Array.iteri (fun i r ->
      if r <> Some (step !state inputs.(i)) then fail "batch %d: the worker's result differs" batch) results;
    (* the next batch starts from a state with more facts: the worker follows *)
    state := add_facts [ ("num", [ z batch ]) ] !state
  done;
  if List.exists (fun w -> not w.Olc.Remote.alive) !Olc.Remote.workers then fail "the worker was lost";
  print_endline "remote: a non-ol connection and a wrong key are refused; 20 batches over the keyed link come back as computed"
