# Static per-tick bounds: plan

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../language.md).

Goal: a sandboxed program's tick has a proved bound on its work, computed when
the server starts from limits on its inputs and state, so the runtime needs no
budget counter and runs at full speed. Nothing in the runtime is trusted and
unproved; cost models exist only in the proofs.

## Done

- `Cost.v`: `eval_b`, expressions evaluated within a budget, with an exact cost
  (`eval_b_cost`).
- `Bound.v`: `ebound`, a bound on an expression's cost and value size from its
  variables' sizes (`ebound_sound`); per rule, per program (`prog_bounded`,
  what a sandbox requires), printed as polynomials (`rule_poly_sound`).
- `TickLimit.v`, `DbSize.v`: what a sandboxed server checks per tick (inputs
  `within` the limits; the state's growth, `within_next`, `step_length`).
- Retired (git history, before e983abb): a costed copy of the reference tick
  (`tick_b`, `CostTick.tick_b_le`). It bounded the wrong evaluator, and its
  counts were global (a join of `request` and `todo` bounded by total^2,
  every stratum bounded as recursive), so the todo example's bound was about
  10^600.

## The bound, rebuilt

### 1. Per-relation bounds (the analysis)

For every relation r, symbolic bounds `c r` (facts) and `z r` (largest value),
as `bexp` over the limits: symbol 0 the largest value of inputs and state,
1 an input relation's facts, 2 the state's facts. Derived bounds get symbols
of their own (a table of definitions, each over earlier symbols), so bounds
stay small trees and no arithmetic on large numbers happens in extracted code;
the numbers are computed once, over N (Zarith), when a server starts.

- Base relations: inputs (one fact per event for the platform's singular
  relations, `--input-facts` otherwise; checked per tick) and state relations
  (`--state-facts`, checked at commit).
- A non-recursive stratum is one round: a rule's solutions are at most the
  product of its positive literals' counts and of its `x in e` lists' lengths
  (a list's length is at most its size); head values by `ebound` with matched
  variables at most their relation's `z`; an aggregate's list by its solutions.
- A recursive stratum: the universe argument (`Termination.v`) over the
  stratum's own reads.
- Soundness is local: if every relation a stratum reads is within its bounds,
  so is everything it defines. No claim about which facts the map holds.

### 2. What the running evaluator costs

Cost functions (nat-valued, proof-only, never extracted) that follow the code
that runs, step by step, calling the real functions for intermediate results:
`IncrState.ist_tick` (the server's `Carried.cst_tick`), with IVM off.

- values and facts: comparisons, `merge`, `fresh`, `norm`, `facts_eqb`,
  `key_runs`, `filter_rel`;
- relation maps: `VMap`/`ValueSet` operations (at most the number of
  relations in the map, each a comparison), `rm_get`, `rm_first`, `rm_add`,
  `rm_index`, `build_rmap`, index trees (`build_kindex`, `kix_find`);
- plans: `ceval` against `ebound` of the source expression, `exec_cols`,
  `rexec` (cost at most the product of candidate counts), `heads_out`,
  aggregation (`ksort`, `runs`, `canon`), `plan_out`;
- strata: `stratum_mp` (non-recursive; recursive through `saturate_x`),
  `run_strata_cp`/`run_strata_ivm` with their dirty sets;
- next step: `rel_delta` (`flat_out` through `eval_body_ix`, `keep_holds`,
  `in_rmap`), `next_one`, `next_step_q`;
- `citick_ivm`, `ist_tick`, `cst_tick` (views, keys).

The invariant that ties them together: in every map a tick builds, every
relation's entry is within its bounds (carried state relations within the
quota, derived ones within their analysis bounds, input relations empty
between ticks).

### 3. The theorem and the server

- `sandbox_ok i inputs` (extracted): inputs within the per-relation limits,
  and the conditions under which `ist_tick` takes its incremental path
  (`db_okb`, `itick_ok`, a sorted typed state), so that the fallback full
  tick never runs in a sandbox.
- Theorem: on a carried state within its bounds, with `sandbox_ok`, the cost
  of `cst_tick` is at most `W`, and the next carried state is within its
  bounds when the state is within the quota.
- The server computes W at startup (`tick_limit`), refuses to run a sandbox
  with IVM on (`ivm_enabled`), runs ticks incrementally, checks `sandbox_ok`
  per tick and the quota at commit.

### 4. Then

- Measure W against real ticks (work counts) on the examples.
- Update `LANGUAGE.md`; merge into `main`.

Status (2026-10-30): the port to main's compiled evaluator is integrated into
`codex/future-work-20261030` (including main's b4cc019). LANGUAGE.md describes
the bounds and trusted runtime switches. `limit_checks.ml` measures the extracted
cost functions on 50 cold/carried capped-todo ticks: maximum 1,428 modeled work
units, below W = 984,920. This is a small regression workload, not a general
wall-clock calibration or a measurement of every example.
