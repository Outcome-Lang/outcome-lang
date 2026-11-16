(* Run through benchq. Retained-state reach, with new request IDs on every
   tick. The original suite remains the cold/reload benchmark. Every timed
   response is checked; eight/many exercise distinct seeds and eviction. *)
module C = Oc_core
let vi n = C.VInt (Zint.z_of_int n)
let vs s = C.VStr s
let some why = function Some x -> x | None -> failwith why
let () =
  let mode = if Array.length Sys.argv > 1 then Sys.argv.(1) else "single" in
  let sources = match mode with "single" -> 1 | "eight" -> 8 | "many" -> 32 | _ -> failwith "single|eight|many" in
  let ic = open_in_bin "bench/suite/reach.ol" in
  let src = really_input_string ic (in_channel_length ic) in close_in ic;
  let p = (Elab.compile (src ^ "\nnext edge(x,y) :- edge(x,y).\n")).Elab.prog in
  let n = 200 in
  let edges = C.add_facts (List.concat (List.init n (fun j ->
    let i = j+1 in
    (if i<n then ["edge",[vi i;vi (i+1)]] else []) @
    ["edge",[vi i;vi ((i*7 mod n)+1)]]))) [] in
  let k = some "genh" (C.genh_checked 1_000_000 p) in
  (match Girwasm.register_carried p k with Ok () -> () | Error e -> failwith e);
  let tabs = ref (some "load" (C.genc_load k edges)) in
  let count = ref 0 in
  let tick () =
    incr count;
    let rid = vi (2_000_000_000 + !count) in
    let s = string_of_int (1 + ((!count-1) mod sources)) in
    let ins = C.add_facts ["request",[rid;vs "GET";vs ("/reach/"^s)];
      "segment",[rid;vi 0;vs "reach"]; "segment",[rid;vi 1;vs s]; "tick",[rid]] [] in
    let (((t,a),d),o) = some "tick" (C.genc_tick k !tabs ins) in
    tabs := t;
    let expected = ["response",[rid;vi 200;vs "text/plain";vs "reachable=200 sum=20100"]] in
    if a <> [] || d <> [] || not (C.db_eqb o expected) then failwith "reach cache benchmark response differs"
  in
  (* Warm the requested working set before timing. *)
  for _ = 1 to sources do tick () done;
  if Sys.getenv_opt "OL_SUITE_CHECK_ONLY" = Some "1" then
    for _ = 1 to 32 do tick () done
  else begin
    Benchlib.measure "wasm" ("reach-retained-" ^ mode) n tick;
    (* OL_BENCH_CPU=N: N more ticks by the process's CPU time (Sys.time),
       which other processes' load on the machine does not stretch as it
       does the wall-clock samples above *)
    match Option.bind (Sys.getenv_opt "OL_BENCH_CPU") int_of_string_opt with
    | Some reps when reps > 0 ->
        let t0 = Sys.time () in
        for _ = 1 to reps do tick () done;
        Printf.printf "wasm reach-retained-%s cpu_us=%.3f (%d ticks, process CPU time)\n%!" mode
          ((Sys.time () -. t0) /. float reps *. 1e6) reps
    | _ -> ()
  end;
  let h,m,c = !Girwasm.reach_cache_stats () in
  Printf.printf "reach cache: ticks=%d hits=%d misses=%d graph_changes=%d\n%!" !count h m c
