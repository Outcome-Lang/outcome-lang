(* Runtime GC settings, shared by the server and the benchmark drivers so
   both measure the same configuration. A tick allocates many short-lived
   values (rows, strings, environments); a 3 MB minor heap lets most of them
   die young without overflowing the CPU caches the way larger sizes do. *)
let apply () = Gc.set { (Gc.get ()) with Gc.minor_heap_size = 384 * 1024 }
