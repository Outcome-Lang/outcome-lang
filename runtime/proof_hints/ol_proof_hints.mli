(** Candidate proofs only. Uploads never supply a cached Boolean.
    Scopes restore on exceptions; use an isolated worker per concurrent
    admission because routing state, like Ol_budget, is process-global. *)
type evidence = (int * int list) list
type mode = Search | Record | Check of int list option
val next : unit -> mode
val record : int list -> unit
val collect : (unit -> 'a) -> 'a * evidence
val check : evidence -> (unit -> 'a) -> 'a
