(* The step budget of the verified checker's case splitter ([Props.refute_fuel]);
   [ol --check-budget N] sets it. *)

let steps = ref 1_000_000

let fuel () = !steps
