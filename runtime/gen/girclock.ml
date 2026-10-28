(* Monotonic wall clock for diagnostics and replay timings. *)
external now : unit -> float = "ol_gir_clock"
