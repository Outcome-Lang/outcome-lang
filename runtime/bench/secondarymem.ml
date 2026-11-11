(* Isolate secondary-index retention and construction at varied cardinality.
   Every invocation must run through benchq. Payload rows remain alive while
   only the secondary cache is dropped between full major collections. *)
module C = Oc_core
let[@inline never] encounter cache fs budget =
  let _,c=C.secondary_obtain budget "r" 1 fs !cache in cache:=c
let[@inline never] indexed_rows cache = C.secondary_used !cache
let[@inline never] drop cache = cache:=[]
let[@inline never] live_bytes () =
  (* Finish a second major cycle so objects marked before the drop do not
     masquerade as retained cache. Function boundaries keep old values out
     of the caller's stack roots. *)
  Gc.full_major (); Gc.full_major (); (Gc.stat ()).Gc.live_words * (Sys.word_size / 8)
let[@inline never] run n cardinal budget =
  if n<0 || cardinal<1 || budget<0 then invalid_arg "nonnegative rows/budget and positive cardinality required";
  let v n = C.VInt (Z.of_int n) in
  let fs=List.init n (fun k -> "r",[v k;v (k mod cardinal)]) in
  let cache=ref [] in
  for _=1 to 8 do encounter cache fs budget done;
  Gc.full_major ();
  let allocated=Gc.allocated_bytes () and started=Unix.gettimeofday () in
  encounter cache fs budget;
  let build_us=(Unix.gettimeofday () -. started) *. 1e6 in
  let build_allocated=Gc.allocated_bytes () -. allocated in
  let indexed=indexed_rows cache in
  if indexed>budget then failwith "row budget exceeded";
  let expected=if budget>0 && n>=128 && n<=budget && min n cardinal>=4 then n else 0 in
  if indexed<>expected then failwith "unexpected admission";
  let live=live_bytes () in
  drop cache;
  let without=live_bytes () in
  ignore (Sys.opaque_identity fs);
  ignore (Sys.opaque_identity cache);
  if expected>0 && live-without < 24*expected then
    failwith (Printf.sprintf "measurement retained a stale root: before=%d after=%d remaining_rows=%d" live without (indexed_rows cache));
  Printf.printf "SECONDARY_MEMORY rows=%d distinct=%d budget=%d indexed=%d build_us=%.3f build_allocated_bytes=%.0f live_bytes=%d without_cache_bytes=%d cache_bytes=%d\n%!"
    n cardinal budget indexed build_us build_allocated live without (live-without)

let () =
  if Array.length Sys.argv <> 4 then begin
    prerr_endline "usage: secondarymem ROWS DISTINCT_VALUES ROW_BUDGET"; exit 2
  end;
  run (int_of_string Sys.argv.(1)) (int_of_string Sys.argv.(2)) (int_of_string Sys.argv.(3))
