(* A wall-clock limit on the whole process, for work whose length someone else
   chose: checking an untrusted program, verifying an untrusted certificate.

   [start ~seconds what]: unless [stop] comes first, the process ends after that
   long, whatever it is doing, with [what] on stderr and exit status 1. A thread
   of its own keeps the time (deadline_stubs.c). A signal, or a check between
   steps, would not do: the time can go on another domain, in one long step of
   the prover, or in Cranelift, and Windows has no interval timers. What other
   runs rely on (proofs, compiled modules, admitted artifacts) is written beside
   its name and renamed, so ending here leaves none of it half written. *)

external start_ : int -> string -> bool = "ol_deadline_start"
external stop : unit -> unit = "ol_deadline_stop" [@@noalloc]

(* [Failure] when the time cannot be kept: then the work must not begin *)
let start ~seconds what =
  let ms = int_of_float (Float.min 1e9 (Float.max 1. (seconds *. 1000.))) in
  if not (start_ ms what) then failwith "cannot start the timer that limits this work"
