(* Tick workers on other machines.

     ol worker app.ol --listen 9200 [--workers N]            (on each worker machine)
     ol run app.ol --workers 4 --remote-workers hostA:9200,hostB:9200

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

   The server refuses a worker running a different program (by a digest of
   the compiled core). This is part of the trusted platform. *)

open Oc_core

type result = (db option * (db * db) option) option

type request = Batch of (db * db) * int * db list (* the changes, the size of the state after them, the inputs *)
type reply = Results of result list | Lost of string

let program_id (p : Elab.program) = Digest.to_hex (Digest.string (Marshal.to_string p.Elab.prog []))

let send oc v =
  Marshal.to_channel oc v [];
  flush oc

(* ---------- the server's side ---------- *)

type worker = { name : string; ic : in_channel; oc : out_channel; cap : int; mutable known : db; mutable alive : bool }

let workers : worker list ref = ref []

let capacity () = List.fold_left (fun n w -> if w.alive then n + w.cap else n) 0 !workers

let connect (p : Elab.program) (targets : string list) =
  List.iter
    (fun target ->
      let host, port =
        match String.rindex_opt target ':' with
        | Some i -> (String.sub target 0 i, int_of_string (String.sub target (i + 1) (String.length target - i - 1)))
        | None -> ("127.0.0.1", int_of_string target)
      in
      match
        let addr = (Unix.gethostbyname host).Unix.h_addr_list.(0) in
        let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
        Unix.setsockopt sock Unix.TCP_NODELAY true;
        Unix.connect sock (Unix.ADDR_INET (addr, port));
        let ic = Unix.in_channel_of_descr sock and oc = Unix.out_channel_of_descr sock in
        output_string oc (program_id p ^ "\n");
        flush oc;
        match String.split_on_char ' ' (input_line ic) with
        | [ "ok"; n ] -> { name = target; ic; oc; cap = int_of_string n; known = []; alive = true }
        | _ -> failwith "it runs a different program"
      with
      | w ->
          workers := !workers @ [ w ];
          Printf.printf "remote worker %s: computes %d ticks of each batch\n%!" target w.cap
      | exception e ->
          Printf.printf "no remote worker at %s (%s)\n%!" target (match e with Failure m -> m | e -> Printexc.to_string e))
    targets

let lose w why =
  if w.alive then Printf.printf "  lost remote worker %s (%s): its ticks run here\n%!" w.name why;
  w.alive <- false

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
          (match send w.oc (Batch ((dels, adds), List.length s, Array.to_list (Array.sub inputs i k))) with
           | () -> w.known <- s
           | exception e -> lose w (Printexc.to_string e));
          if w.alive then (w, i, k) :: go (i + k) rest else go i rest
  in
  go first !workers

(* Reads each share's results into [results] (a failed worker's stay [None]). *)
let collect (jobs : (worker * int * int) list) (results : 'a option array) (wrap : result -> 'a option) =
  List.iter
    (fun (w, i, k) ->
      match (Marshal.from_channel w.ic : reply) with
      | Results rs when List.length rs = k -> List.iteri (fun j r -> results.(i + j) <- wrap r) rs
      | Results _ -> lose w "it answered for another number of ticks"
      | Lost why -> w.known <- []; lose w why
      | exception e -> lose w (Printexc.to_string e))
    jobs

(* ---------- the worker's side ---------- *)

(* [step state inputs]: the tick's [step_d] on [state], or [None] if it
   raised. Serves one server at a time, until it goes. *)
let serve_worker (p : Elab.program) ~port ~(pool : Pool.t option) ~(step : db -> db -> result) =
  let sock = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt sock Unix.SO_REUSEADDR true;
  Unix.bind sock (Unix.ADDR_INET (Unix.inet_addr_any, port));
  Unix.listen sock 4;
  let cap = match pool with Some pl -> Pool.size pl | None -> 1 in
  Printf.printf "worker: waiting for a server on port %d (%d ticks at once)\n%!" port cap;
  while true do
    let fd, _ = Unix.accept sock in
    Unix.setsockopt fd Unix.TCP_NODELAY true;
    let ic = Unix.in_channel_of_descr fd and oc = Unix.out_channel_of_descr fd in
    (match input_line ic with
     | id when id = program_id p ->
         output_string oc (Printf.sprintf "ok %d\n" cap);
         flush oc;
         Printf.printf "worker: a server connected\n%!";
         let state = ref [] and batches = ref 0 in
         (try
            while true do
              match (Marshal.from_channel ic : request) with
              | Batch ((dels, adds), size, inputs) ->
                  state := Replication.apply !state (dels, adds);
                  if List.length !state <> size then begin
                    state := [];
                    send oc (Lost "its copy of the state does not match the server's")
                  end
                  else begin
                    let inputs = Array.of_list inputs in
                    let out = Array.make (Array.length inputs) None in
                    let s = !state in
                    (match pool with
                     | Some pl -> Pool.run pl (Array.length inputs) (fun i -> out.(i) <- step s inputs.(i))
                     | None -> Array.iteri (fun i inp -> out.(i) <- step s inp) inputs);
                    incr batches;
                    send oc (Results (Array.to_list out))
                  end
            done
          with End_of_file | Sys_error _ | Unix.Unix_error _ | Failure _ -> ());
         Printf.printf "worker: the server went away after %d batches\n%!" !batches
     | _ ->
         output_string oc "a different program\n";
         flush oc
     | exception (End_of_file | Sys_error _ | Unix.Unix_error _) -> ());
    try Unix.close fd with _ -> ()
  done
