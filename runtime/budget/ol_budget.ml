(* The step budget of the verified checker's case splitter ([Props.refute_fuel]);
   [ol --check-budget N] sets it. *)

let steps = ref 1_000_000

let fuel () = !steps

(* The evaluation budget. The runtime's [eval] is the proved [Expr.eval_b]
   (see the realization in extraction/Extract.v): every expression pays for
   its steps from the budget left on the current domain before taking them,
   and raises [Over] when a step costs more than is left. Whenever [eval]
   returns, it returns what the proved [eval] does (Cost.eval_b_realizes).
   The budget is unlimited ([max_int]) unless [with_budget] sets one. *)

exception Over

(* whether a budget was ever set: until then [eval] runs without one *)
let active = ref false

let left () = !(Tick_budget.cell ())
let set b = Tick_budget.cell () := b

(* [f ()] with budget [b]; the budget it left (or [Over]), and the budget
   from before is restored either way. *)
let with_budget b f =
  if b < max_int then active := true;
  let c = Tick_budget.cell () in
  let saved = !c in
  c := b;
  match f () with
  | r -> let l = !c in c := saved; (r, l)
  | exception e -> c := saved; raise e

(* Expr.zwords: the machine words of an integer, S (log2 |z| + 1) / 64 *)
let zwords z = 1 + Z.numbits z lsr 6
