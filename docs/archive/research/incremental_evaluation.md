# Incremental evaluation

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

`tick` starts every reaction from a list of the whole state: it rebuilds the relation map,
every first-key index, every stratum's facts and the whole next state. `Incr.itick` keeps
what carries over between ticks and redoes only what may have changed. It is generic
platform machinery: nothing in it knows any program. `IncrProof.itick_spec` proves it
computes `tick`; the server uses it by default (`OL_INCR=0` turns it off).

## What carries over (`pstate`)

One relation map (`rmap`, as in `tick`): the state's relations, the facts the strata derived
in the previous tick, and every first-key index built so far; plus the relations whose facts
may differ from the previous tick's database (`ps_dirty`; `None` before the first tick).
Input relations are emptied at the end of each tick and listed as changed.

## One tick (`itick`)

1. Add the inputs to the map (only their relations' entries change).
2. Strata, in order (`run_strata_c`). A stratum none of whose relations is dirty keeps its
   facts, which are still in the map. A dirty stratum is re-run on the map (its heads
   cleared first; a recursive stratum saturates the facts of just the relations it reads and
   defines). Each of its relations whose facts came out different becomes dirty; one whose
   facts came out the same does not, so later strata stay clean (cutoff).
3. Outputs: the output relations' entries.
4. The next state as a delta per state relation (`rel_delta`):
   - added: facts of its non-keep next rules that are not in the state (looked up through
     the relation's first-key index);
   - removed, using its keep rules `next R(xs) :- R(xs), B` (distinct variables, no `x = e`
     in `B`): nothing if one has `B` empty (`KAll`); if one has only negated literals in `B`
     (`KAnti`, the common `next R(..) :- R(..), not drop(..)`), only facts of `R` matching a
     fact of a negated relation can stop being kept, so the candidates are found by joining
     from the negated relation (`cand_rules`: `R(xs) :- D(ps), R(xs)`, with `R` looked up
     by first key) instead of scanning `R`; otherwise every fact of `R` (`KScan`). A
     candidate is removed if no keep rule keeps it and no other rule makes it.
5. The map is updated with the changed relations only (`rm_set`); unchanged relations keep
   their entries and first-key indexes for the next tick. The tick returns the next
   `pstate`, the facts added and removed, and the outputs.

Programs where this does not apply (strata that share relations or read later ones, inputs
of relations rules define, a first state with derived facts) fall back to `tick` on the
whole state (`itick_full`); checked programs with platform inputs never do.

Why not counting or DRed: both need per-fact derivation counts or a rederivation pass over
every rule, with multiset reasoning in the proof. Relation-level change tracking and
recompute-on-dirty need only "a stratum's output depends on the relations it reads"
(`saturate_ref_frame`), and the keep-rule delta needs only the meaning of one rule
(`keep_rule_iff`). Negation and `collect` need nothing special: a dirty stratum is
recomputed whole. Semi-naive rounds inside recursive strata are unchanged; across ticks a
recursive stratum is either kept or re-saturated.

## Proof (`theories/IncrProof.v`, about 1,350 lines; `Incr.v` 300)

Main theorem, for any fuel, checked program `p`, state `s` with `db_ok (decls p) s`, and
`pstate` `ps` with `pst_ok fuel p ps s`:

    itick (iplan_of p) fuel ps inputs = Some (ps', adds, dels, outs) ->
      exists s', tick fuel p s inputs = Some (s', outs) /\ pst_ok fuel p ps' s' /\
                 adds = fresh s' s /\ dels = fresh s s'
    itick ... = None -> tick fuel p s inputs = None

`pst_ok` (the invariant): `s` strictly sorted, the map well formed; with no previous tick
the map holds exactly `s`; with one, it holds `s` on relations no stratum defines, and on
the strata's relations the facts of `dp`, where `run_strata fuel (strata p) dq = Some dp`
for some `dq` with no derived facts, `s` has only next-rule relations, and outside
`ps_dirty` `s` has the same facts as `dq`. `pst_init_ok` starts it; `pst_db_spec` reads `s`
back. Key lemmas: `run_strata_c_spec` (strata, by induction with `cache_inv`),
`stratum_m_spec`, `saturate_ref_frame`, `flat_out_agree` (a rule only reads the map's
entries for its relations), `rel_delta_spec`, `keep_rule_iff`, `cand_sound`,
`cand_complete`, `next_fold_spec`, `outputs_m`. It rests on `Safety.tick_eq`.
`Print Assumptions itick_spec`: closed under the global context (no axioms, no
`Admitted`). `db_ok` and `wf_prog` are only used for one fact: every state fact of a
relation has that relation's arity (so keep rules see all of them).

The server (by default; `OL_INCR=0` or `OL_PLOCAL` turns it off) carries an `IncrState.ist` as its current state:
the state together with the plan, the fuel and (once an incremental tick has run) the
`pstate` standing for it. It is built only by `ist_new` (load, reload), `ist_with` (a
parallel commit, a restored state: no `pstate`) and `ist_tick`; `ist_built_ok` says every
`ist` they build satisfies `ist_ok`, and `ist_tick_spec` that `ist_tick` from one gives
exactly `tick`'s next state (as the result's `ist_db`) and outputs. A missing `pstate` is
built by `pst_init` when a tick needs one, after checking at run time (`sorted_b`,
`db_okb`, `wf_prog`) what `itick_spec` assumes; inputs are checked with `db_okb` on every
incremental tick (`tick_sound` keeps the state well-typed only for well-typed inputs). A
rolled-back tick does not replace the current `ist`, so nothing has to agree with a cache:
the state the server stores, shares and commits is the `pstate`'s by construction.
Trusted: that `Server` builds `cur` only with those functions, and that `incr_tick`
starts a new `ist` when the program or fuel in `cur` is not physically the current one.
`runtime/test/incr_agrees.ml` runs the serial server path both ways, with rollbacks,
restored states and reloads in between.

## Measured

See bench/README.md ("Incremental ticks"). Friendzi at 50 lobbies: 1.98 to 0.40 ms per
event (report 3.29 to 0.29); todo-post-1000 30 to 12.8 µs; GETs unchanged (their work is
the page).

## Limits, and what is left

Status update (2026-10-30): item 2's non-recursive maintenance, including computed
heads and single-rule `collect` groups, is proved in `Ivm.v`/`IvmTick.v` and
available with `OL_IVM=1`. Item 4's storage, key and sharing delta paths exist
(`Carried.v`, `Storage.write_delta`, `Replica.v`); full-state materialization
has not disappeared everywhere. The partition-local frame lemma and
`pl_tick_correct` below are now proved in `PLocal.v`. The remaining storage,
recursive delta and per-stratum partition proposals are still open. See
[the audit](../future-work-audit.md) for the consolidated status.

1. Relation entries are sorted lists: a changed relation costs O(|R|) (a merge, and a
   first-key index rebuilt when next read). This is what is left of todo-post-1000.
   Next: entries as verified balanced trees of facts (first-key lookup is a range of the
   tree). Only the `rm_*` lemmas of Rules.v/Safety.v and this file's map lemmas would
   change (about 400 lines); everything above them uses `rm_ok`/`agree_on`.
2. A dirty stratum is re-run over all its facts: on Friendzi an event in one lobby re-runs
   views over every lobby (`runtime/bench/incrprobe.ml` lists them; `open` re-runs 54 of
   106 strata). Next, fact-level deltas for non-recursive strata: the solutions in the new
   database that are not old ones use a new fact of a positive literal or lost a matching
   fact of a negated one (`Safety.eval_body_split` already proves the positive half for
   semi-naive rounds), and symmetrically for removed ones; candidates found that way are
   re-checked with the head bound (as `keep_holds` does), and `collect` recomputes only the
   affected groups. Estimate 1,000 to 1,500 lines of proof, mostly the negation half and
   goal-directed re-checking.
3. Recursive strata re-saturate from the relations they read; insert-only changes could
   resume semi-naive from the delta (the existing `sat_loop_eq` invariant), deletions need
   DRed.
4. The server still turns the next state into a list (`pst_db`) for the key checks,
   `Storage.write` and sharing, which diff old and new states: O(state) per tick outside
   the tick. They can take `adds`/`dels` directly (keys: check only added facts through an
   index; storage: write the delta; sharing: send the delta).
5. Parallel ticks, `Partition.step_d` and dev tools still use `tick`.

## Partition-local ticks

`plocal` (branch `worktree-agent-aea299f420d853f97`) runs a whole tick on only the
partitions an event may touch, using cached per-partition quiet ticks; it needs partition
declarations and an unproved frame lemma. Incremental ticks need no declarations and are
proved, but their granularity is the relation (strata) and the fact only in the next step.
They overlap on copy rules (both avoid re-deriving untouched state) and on clean strata.
They compose best per stratum: keep the `pstate`, and when a dirty stratum's relations are
all partitioned and its changed facts lie in partitions `R`, re-run it on `R` only. That
needs a per-stratum frame lemma (a partition-local stratum's output restricted to `R` is
its output on its inputs restricted to `R`, `Partition.rule_local`), which is simpler than
the whole-tick one because most strata are non-recursive. Running `plocal`'s local tick
itself as an `itick` does not work directly: its restricted state differs every tick, so
there is no map to carry over.
