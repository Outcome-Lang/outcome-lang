# Static per-tick bounds: plan

Goal: a sandboxed program's tick has a proved bound on its work and memory, as
polynomials in the size of its inputs and state, so the runtime needs no
trusted budget counter. Nothing in the runtime is trusted and unproved.

Done on this branch (`cost-bounds`):

- `Cost.v`: `eval_b`, expressions evaluated within a budget, with an exact cost
  (`eval_b_cost`).
- `Bound.v`: `ebound`, a bound on an expression's cost and value size from its
  variables' sizes (`ebound_sound`); per rule (`rule_bound_sound`), per program
  (`prog_bounded`), printed as polynomials (`rule_poly_sound`). `zwords`
  computed in Rocq (`zwords_eq`).

The trusted counter and exception are gone: bounds are checked when a sandboxed
server starts, and ticks run on the ordinary evaluator (part 3).

## 1. Counts and sizes per tick (evaluator-independent) (done)

`Counts.tick_count`, `TickBound.tick_bounds` (proved, no axioms).

For a database `d`: `length d` (dbs are strictly sorted, so duplicate-free) and
`maxsize d`, the largest `vsize` of a value in a fact.

- Per stratum, the least model `M` of base `B` lies in an over-approximating
  universe (Termination.v's argument, with the value-creating part computed
  from `eval_body` solutions so its length is countable):
  `length M <= length B + sum_gen |eval_body B| + sum_copy V^arity`, with
  `V <= max_arity * (length B + gen) + consts`.
- `length (eval_body d ls E) <= length d ^ (positive literals)`.
- Value sizes: a rule-level size analysis (`ebound` with bound variables
  chained: matched variables at most `maxsize B`, `x = e` at most `e`'s size
  bound) bounds each value a value-creating rule makes; an aggregate's list at
  most `pairs * (element size + 1) + 1`. Copying rules make no new values.
- Strata compose: `(N, S) -> (N', S')`, polynomials. The next state the same
  way from the final database.
- Theorem: for a bounded, checked program, inputs and state with at most `N`
  facts of size at most `S` give a tick whose final database and next state
  have at most `Pn(N, S)` facts of size at most `Ps(N, S)`.

## 2. Work of a costed evaluator (done)

`CostEval`, `CostBody`, `CostRule`, `CostTick.tick_b_le`: `tick_b` computes exactly
`tick` at a cost at most `tick_cost p N A S L` (proved, no axioms). Naive joins and
insertion: slower than the optimized evaluator.

An evaluator written in the budget monad (as `eval_b`): pure, every step paid
before it is taken, so its cost is part of its definition. Proved to compute
exactly what `tick` does when it does not give up, and to cost at most a
static polynomial `Pw(N, S)` given the bounds of part 1. Sandboxed programs run
on it (no counter: its budget is the static bound, which it never exceeds).
Start with the reference evaluator (no indexes); cost the optimized one later.

## 3. Enforcement (done)

- At startup: `TickLimit.tick_costN` (exact, Zarith) for `--input-facts`,
  `--state-facts`, `--value-size`; refuse if over `--tick-limit` or if the stored
  state is over quota. Per tick: `within` on the inputs, and the state's growth
  from the facts added (`within_next`, `step_length`). No costed evaluator at
  run time: ticks run on the ordinary (incremental) evaluator.
- The counter, the exception and `--tick-budget` are removed; `LANGUAGE.md` updated.

## 4. Open

- Tight bounds: per-relation counts (a join is bounded by the product of its
  literals' relations, not total^k), one round for non-recursive strata. Today
  the todo example's bound is about 10^600 even with a 2-fact quota.
- The bound is on `tick_b`'s work, not the ordinary evaluator's: cost the
  incremental evaluator (a proof-only costed mirror, as `tick_b` is of `tick`),
  so the proved bound is about the code that runs.
- Then merge into `main`.
