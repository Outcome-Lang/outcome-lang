open Oc_core

let obligation i value =
  OProp ([], [], mkRule ("prefetch_" ^ string_of_int i) [] Now [],
    { pvars0 = []; pbody = PfGuard (EConst (VBool value, TBool)) })

let () =
  let facts = List.init 1031 (fun i -> obligation i (i mod 3 <> 0)) in
  Proofcache.prefetch (List.map (fun ob () -> ob) (facts @ facts));
  List.iter (fun ob ->
    if Proofcache.oracle ob <> Some (ob_ok ob) then
      failwith "prefetched proof differs from verified checker") facts;
  (* A missed deadline cannot populate successes or run queued constructors. *)
  let built = ref 0 in
  let later = List.init 300 (fun i () -> incr built; obligation (2000 + i) true) in
  Proofcache.prefetch ~deadline:(Unix.gettimeofday () -. 1.) later;
  if !built <> 0 then failwith "expired prefetch executed constructors";
  (* Check the actual live batch passed to the proof scheduler, independently
     of number of rules. This catches recreating the full temporary array. *)
  let largest = ref 0 in
  let old = !Par.run in
  Fun.protect ~finally:(fun () -> Par.run := old) (fun () ->
    Par.run := Some (fun n f ->
      largest := max !largest n;
      for i = 0 to n - 1 do f i done);
    Proofcache.prefetch (List.init 4099 (fun i () -> obligation (4000 + i) true)));
  if !largest = 0 || !largest > 256 then
    failwith "proof scheduler retained an unbounded batch";
  print_endline "proof prefetch: verified results, duplicate inputs, deadlines and bounded live batches agree"
