(* The step budget of the verified checker's case splitter ([Props.refute_fuel]);
   [ol --check-budget N] sets it. *)

let steps = ref 1_000_000

let fuel () = !steps

(* [IncrState.ids_on]: whether a tick may carry the state on relation ids; a
   sandboxed server clears it (its tick bound covers ticks on names) *)
let ids_on = ref true
