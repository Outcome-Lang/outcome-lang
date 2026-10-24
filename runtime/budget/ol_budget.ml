(* The step budget of the verified checker's case splitter ([Props.refute_fuel]);
   [ol --check-budget N] sets it. *)

let steps = ref 100000

let fuel () = !steps
