(* Shared timing and hashing for the OCaml benchmarks (same method as the C and Rust ones). *)

let fnv (s : string) =
  let h = ref 0xcbf29ce484222325L in
  String.iter
    (fun c ->
      h := Int64.logxor !h (Int64.of_int (Char.code c));
      h := Int64.mul !h 0x100000001b3L)
    s;
  !h

let now () = Unix.gettimeofday ()

(* Median and min time per operation, over 11 samples of an adaptive batch
   (3 samples when one operation takes over half a second). *)
let measure lang name n (op : unit -> unit) =
  let reps = ref 1 in
  let single = ref 0. in
  (try
     while true do
       let t0 = now () in
       for _ = 1 to !reps do op () done;
       let dt = now () -. t0 in
       if !reps = 1 then single := dt;
       if dt > 0.002 || !reps > 1 lsl 30 then raise Exit;
       reps := !reps * 2
     done
   with Exit -> ());
  let k = if !single > 0.5 then 3 else 11 in
  let s =
    Array.init k (fun _ ->
        let t0 = now () in
        for _ = 1 to !reps do op () done;
        (now () -. t0) /. float_of_int !reps)
  in
  Array.sort compare s;
  Printf.printf "%s %s N=%d median_us=%.3f min_us=%.3f\n%!" lang name n (s.(k / 2) *. 1e6) (s.(0) *. 1e6)

let title i = Printf.sprintf "Task %d <x> & \"q\"" i
