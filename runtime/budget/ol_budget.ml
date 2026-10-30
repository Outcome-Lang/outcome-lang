(* The step budget of the verified checker's case splitter ([Props.refute_fuel]);
   [ol --check-budget N] sets it. *)

let steps = ref 1_000_000

let fuel () = !steps

(* Whether the server's carried states are made with [IncrState.ist_ids] on
   (ticks may carry the state on relation ids); a sandboxed server clears it
   before making its state (its tick bound covers ticks on names) *)
let ids_on = ref true
