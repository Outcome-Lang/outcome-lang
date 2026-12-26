(* Seconds on a high-resolution monotonic clock; only differences mean anything. *)
external now : unit -> float = "ol_bench_now"
