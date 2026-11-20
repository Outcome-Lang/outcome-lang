# Compiled evaluation: measurements, ceiling, design, first proof

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Status (2026-10-26): stage one done. The profile and the ceiling experiment are
in `runtime/bench/ceiling.ml`; the first proved slice is `theories/Plan.v`
(plans for rule bodies, proved equal to the evaluator, wired behind
`OL_INCR=plan` in `bench/suite.exe` only). The server does not use any of it.

All timings: `benchq -Kind headless -Cores 2`, OCaml 5.3 flambda, medians of
3 runs (each itself a median of 11 batches), other work running on the
machine. Ratios are more reliable than absolute numbers; run-to-run noise was
up to 30% on some runs.

## 1. Where the time goes

`bench/ceiling.exe bench breakdown` re-runs one incremental tick
(`Incr.itick`, as the suite times it) stratum by stratum and rule by rule.
`perf` (image `ol-perf:1`) gives the flat profile; OCaml frames have no frame
pointers, so the per-phase split comes from the OCaml-level timers.

### todo-get-1000 (itick 662–750 µs, warm: all three strata are dirty)

| piece | µs |
|---|---|
| stratum 0 `items(rid, collect((id, row(id,t,d)))) :- request(rid,"GET","/"), todo(id,t,d)` | 573 |
|   body (join request x todo, 1000 solutions) | 28 |
|   head + aggregate expressions (`row(...)` per solution: lets, 6 `++`, `show`, `escape`) | 460 |
|   grouping + `canon` (one group, already sorted) | 16 |
| stratum 2 `response(...page(rows))`: `fold` over 1000 rows + `join` | 70 |
| rest (inputs, next step, outputs, bookkeeping) | < 1 |

Flat profile: major GC (`do_some_marking`, `pool_sweep`, `caml_shared_try_alloc`)
and minor GC (`oldify_*`) about 22%; `eval` 10%; `caml_alloc_string`, `^`, blits
(string building) about 15%; `escape` (Buffer per character) about 12%;
`lookup` + `caml_string_equal` (environment lookups by name) 8%; Zarith
(`ml_z_div_rem`, `ml_z_compare`, `show_int` digits) about 6%. 300K words
allocated per tick.

So todo is **expression evaluation and allocation**, not joins: the body is
4% of the tick.

### reach-200 (itick 245–260 µs, cold: the state has no next rule, so every tick starts from `pst_init`)

| piece | µs |
|---|---|
| stratum 0 (recursive: `reach` from the request, semi-naive rounds over sorted lists) | 237 |
| stratum 1 `found(rid, collect(n))` | 8 |
| stratum 2 `response` (two folds, `show`) | 5 |

Flat profile: `value_cmp` 15%, `compare`/`vals_cmp`/`fact_cmp` 12% (fact
ordering in `norm`/`merge`/`fresh` and the first-key index), `flat_map`/`app`
8%, `caml_string_equal` 4% (relation-name tests), Zarith compare 4%, `eval` 3%,
GC about 5%. 147K words per tick.

So reach is **set maintenance in the semi-naive loop** (sorted fact lists,
generic structural comparison), not expression work.

### report-300x1500 (itick 660–750 µs, cold)

| piece | µs |
|---|---|
| stratum 0 `spent(c, collect((o,a)))`: body 41, head 40, **grouping (1500 pairs into 300 groups) 200**, map update 2 | 333 |
| stratum 1 `line(c, ...)`: first-key index of `customer` 17, body (join) 42, head (`fold` sum, `show`, `++`) 79 | 172 |
| stratum 2 `lines(rid, collect((c,t)))` | 18 |
| stratum 3 `response` | 8 |

Flat profile: `value_cmp` 16%, `vals_cmp`/`compare`/`leb`/merge sort 12%,
GC about 22%, `eval` + `lookup` 8%, Zarith compare 4%. 504K words per tick.

So report is **grouping (a generic merge sort on value lists) and GC**.

### Friendzi (50 lobbies x 8 players, one `report` tick, dumped by `fzprof` with `FZ_DUMP`)

| piece | µs |
|---|---|
| what the server runs (`IncrState.ist_tick`) | 516 |
|   of which `pst_db` (the next state as one sorted list) | 344–377 |
|   of which `itick` (evaluation) | 99 |
|     20 of 106 strata re-evaluated | 19 |
|     `next_step` (state delta) | 28 |
|     first-key indexes for the next step | 7 |
| the same tick from a cold state (all 106 strata) | 1,350 |
|   rule bodies (joins) | 390 |
|   head expressions / grouping / map updates | 78 / 63 / 40 |

`fzprof`'s per-event "tick ms" (about 1.1 ms for a report) adds the input
check, the state list and the server's bookkeeping on top. **In a warm
Friendzi tick, evaluation is about 100 µs of about 1.1 ms**; the state list
(`pst_db`, `rm_facts` sorting the whole state every tick) and the commit path
dominate. That is being made delta-based by another branch; until it lands,
faster evaluation cannot move Friendzi's per-event cost by more than ~10%.
Cold ticks (after a restart, a parallel commit, a restored state) are
join-bound (390 µs of 776 in rule bodies, e.g. `competing_p` 154 µs for 400
solutions, through first-key lookups that return a whole lobby per probe).

## 2. Ceiling experiment

`bench/ceiling.exe bench ceiling` runs, on the suite's inputs, four
hand-written variants of the three programs and checks that each one's
outputs equal `itick`'s (they do):

- **R, representation alone**: the same generic interpreter (rule bodies
  walked literal by literal, environments as association lists, expressions
  interpreted, `collect` by sort + dedup), but over native data: machine
  integers, interned relation and variable ids, facts as arrays, relations
  in arrays of stores with hash membership tables and hash first-column
  indexes, semi-naive recursion over hash sets.
- **S, specialization alone**: what a compiler would emit per rule (fixed
  join order, patterns matched in place, no environments, expressions as
  direct code, grouping chosen per rule: an integer-key sort for report),
  over the evaluator's own data: `value` with Zarith integers, facts as
  `(string, value list)`, the carried `rmap` and its first-key indexes,
  sorted fact lists with the core's `norm`/`merge`/`fresh`/`canon`.
- **B, both**: the same specialized code over native data (typed tuples,
  machine integers, hash indexes carried with the state, monomorphic
  comparisons, strings built in one allocation).
- **B+** (todo only): B plus fusion: `items` is only read by `response`, so
  its rows are written straight into the page's buffer and never built as
  values. Not something a rule-by-rule compiler does.
- **P**: the proved plans of `Plan.v` (section 4), extracted.

| µs per tick | evaluator | P (proved) | R | S | B | B+ | Rust |
|---|---|---|---|---|---|---|---|
| todo-get-1000 | 724 | ~700 | 866 | 403 | 260 | 129 | 32.7 |
| reach-200 | 259 | ~260 | 151 | 154 | 26.8 | | 5.5 |
| report-300x1500 | 751 | ~685 | 710 | 198 | 159 | | 22 |

| speedup over the evaluator | P | R | S | B | B+ |
|---|---|---|---|---|---|
| todo-get-1000 | 1.05x | 0.84x | 1.8x | 2.8x | 5.6x |
| reach-200 | 1.0x | 1.7x | 1.7x | 9.7x | |
| report-300x1500 | 1.05x | 1.06x | 3.8x | 4.7x | |
| still behind Rust | 21x / 47x / 31x | | 12x / 28x / 9x | 8x / 4.9x / 7.2x | 3.9x |

(P from the alternating suite A/B, `OL_INCR=1` vs `OL_INCR=plan`, medians of
3: todo-get-10 6.9 → 5.4, todo-get-100 52.6 → 48.3, todo-get-1000 747 → 704,
todo-post-1000 12.3 → 12.7, reach-200 256 → 261, report 717 → 684. Within
noise for reach and post, 5–8% for the others.)

What this says:

1. **Specialization matters more than representation on its own** (S beats R
   everywhere except reach, where they tie), but the two multiply: B is
   2.8–9.7x. Representation alone (R) does not help todo at all (its costs
   are strings and allocation, which native ints and arrays do not touch)
   and helps reach through its data structures (hash sets instead of sorted
   list merges), not through the integers.
2. **What specialization buys is not dispatch.** P removes environment
   lookups by name, per-column bind-or-compare decisions and expression
   dispatch on names, and gains about 5%. S's gains come from things a
   plan interpreter over the same values still pays: an `option` and a
   `value` box for every intermediate expression result, `let` chains that
   only rename (`let %a1 = id in let id = %a1 in ...`, six pushes per row in
   todo), generic structural comparison in grouping (report's 200 µs
   becomes a sort on one integer key), and building `(key, value)` pairs and
   environments that are immediately taken apart.
3. **Native integers are a small part.** Zarith keeps small integers
   unboxed and the profiles show 4–6% in Zarith calls. The integer column
   matters through `value` boxing and generic comparison, i.e. through the
   representation of facts, not through `Z`.
4. **The OCaml ceiling is 4–8x from Rust.** B still spends 20–30% in the GC
   (rows promoted, large strings allocated in the major heap), in `escape`'s
   per-character buffer calls, and in materializing collected lists that the
   semantics requires (`items` is a sorted, duplicate-free list of 1000
   pairs). Fusion (B+) takes todo to 3.9x of Rust.
5. **For Friendzi today, evaluation is not the bottleneck** (section 1).

### Expression rewriting, measured on todo's row (`ceiling.exe bench exprs`)

The aggregate expression of todo's `items` rule, over its 1000 solutions
(medians of 3 runs):

| | µs |
|---|---|
| `eval` over environments (the evaluator) | 492 |
| `ceval` over slots (`Plan.v`) | 507 |
| + alias `let`s removed (`let %a1 = id in ... let id = %a1 in`) | 428 |
| + the `++` chain built in one `String.concat` | 418 |
| native (machine int, `string_of_int`, same `escape`) | 210 |
| 1000 x `show_int` (proved, Zarith division per digit) | 147 |
| 1000 x `string_of_int` | 51 |
| 1000 x `escape` (as extracted) | 119 |

Rewriting the expression saves ~15%. The rest is primitives: `show_int` and
`escape` alone are ~270 µs of todo-get-1000's ~720. A trusted realization of
`show_int` by Zarith's own decimal conversion (`Z.to_string`, checked
against the proved definition like `str_cmp` is) would save ~100 µs there
without any compilation; it is the cheapest win found.

## 3. Design

### Source and target

The source is a checked program after elaboration: `prog` (strata of
`rule`s, `next_rules`), as `Rules.tick` and `Incr.itick` see it. The unit of
compilation is one rule; a stratum's compiled form is its rules' compiled
forms plus the stratum's evaluation strategy; a program's is `Incr.iplan`
with every stratum and next-rule plan compiled (`Plan.cplan`), computed once
when the program is loaded and carried in the server's state (`IncrState.ist`).

The target is a **plan IR** interpreted by a proved, extracted evaluator,
not OCaml source. Generating OCaml (or C) text from plans would put an
unverified code generator and the OCaml compiler's treatment of it in the
trusted base; a plan interpreter keeps the trusted base where it is
(extraction). Section 2 shows an interpreter's dispatch is not where the
time is, so little is lost.

A rule's plan (`Plan.v`, first slice):

- **slots**: variables become positions in a list of values, assigned by
  the static order in which the body binds them (the static context `cx`);
- **steps**: `PScan r k os` (join with the facts of `r`), `PNot r k os`
  (no fact of `r` matches), `PLet e` (new slot), `PIf e` (filter);
- **access path** `k`: the relation's slice, or a first-key lookup with the
  key taken from a constant or a slot;
- **column actions** `os`: skip / equal to constant / equal to slot / bind;
- **compiled expressions** `cexpr`: `eval` with slot indexes instead of
  names;
- **head**: compiled argument expressions, the aggregate's expression, or
  the copy-rule shortcut.

Later slices extend the IR (section 5): composite-key access paths, join
orders other than the written one, `let`-alias elimination and fused string
building in `cexpr`, typed grouping, and plans for recursive strata
(semi-naive deltas) and the next step's keep and generator rules.

### Correctness statement

The reference is the evaluator as it is: for a non-recursive stratum,
`Rules.flat_out m r` (what `Incr.stratum_m` and `Rules.run_strata_p` apply to
each rule). Everything is stated through one correspondence: a slot list
`sv` under the static context `cx` stands for the environment
`combine cx sv`.

First slice (proved, closed under the global context):

```coq
Theorem cexp_correct : forall e cx sv, length sv = length cx ->
  ceval sv (cexp cx e) = eval (combine cx sv) e.

Theorem cbody_correct : forall ls rels srels m cx sv, length sv = length cx ->
  (forall x, In x (body_rels ls) -> mem x srels = true) ->
  eval_body_ix rels srels (mk_index m []) [] ls (combine cx sv) =
    map (combine (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv) /\
  Forall (fun sv' => length sv' = length (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv).

Theorem plan_out_eq : forall m r, plan_out m (compile_rule r) = flat_out m r.

Theorem citick_eq : forall p fuel ps inputs,
  citick (cplan_of p) fuel ps inputs = itick (iplan_of p) fuel ps inputs.

Corollary citick_spec : forall fuel p ps s inputs,
  wf_prog p = true -> db_ok (decls p) s -> pst_ok fuel p ps s ->
  match citick (cplan_of p) fuel ps inputs with
  | Some (ps', adds, dels, outs) =>
      exists s', tick fuel p s inputs = Some (s', outs) /\ pst_ok fuel p ps' s' /\
                 adds = fresh s' s /\ dels = fresh s s'
  | None => tick fuel p s inputs = None
  end.
```

These are **exact** equalities (same lists, same order) on **every**
relation map, which is why they need no invariant on the map: the plan
mirrors the access path `eval_body_ix` picks at run time (`ckey`/`pcands`),
so equality is pointwise. Exact equality composes for free: `stratum_mp`,
`run_strata_cp` and `citick` are literally equal to their evaluator
counterparts, so `itick_spec` (and hence `tick`) carries over without new
reasoning.

Once plans choose access paths or join orders of their own, outputs are
equal only **as sets**. Second slice (proved, closed): a plan whose atoms are
looked up by any selection of their known columns (`avail`: constants and
variables bound earlier; `sel` picks a subset), over any candidate `source`
that returns only facts of the database and every fact agreeing on the given
columns (`source_ok`), computes the reference solutions:

```coq
Definition source_ok (get : source) (d : db) : Prop :=
  forall r kvs f,
    (In f (get r kvs) -> In f d /\ fst f = r) /\
    (In f d -> fst f = r -> Forall (col_ok (snd f)) kvs -> In f (get r kvs)).

Theorem gbody_iff : forall ls sel get d cx sv,
  source_ok get d -> (forall r ks, incl (sel r ks) ks) -> length sv = length cx ->
  (forall E', In E' (eval_body d ls (combine cx sv)) <->
              exists sv', In sv' (gexec get (fst (gbody sel cx ls)) sv) /\ E' = combine (snd (gbody sel cx ls)) sv') /\ ...

Theorem gplan_out_iff : forall sel get d r f,
  source_ok get d -> (forall r ks, incl (sel r ks) ks) ->
  In f (gplan_out get (gcompile sel r)) <-> In f (rule_out d r).

Corollary gplan_out_flat : forall m d r f, rm_ok m d ->
  In f (gplan_out (rm_source m) (gcompile (fun _ ks => ks) r)) <-> In f (flat_out m r).
```

`rm_source` (first-key index, then a filter on every known column) is the
reference instance; a carried multi-column index needs only `source_ok`.
Join reordering is covered through the declarative semantics instead: a
typed rule's facts are its `consequence`s (`Semantics.apply_rule_iff`),
which do not depend on the body's order, so any typed permutation of the body
gives the same facts on a well-formed keyed map (`NextOrder.perm_rule_iff`).
Next rules on ids run in `ord_rule`'s order (`IdMap.icnplan_of`), and
nonrecursive strata on ids in `sord_rule`'s (`IdMap.sp_prs`, `istratum_ag`);
the names path, the cost model and the Wasm backend still run bodies as
written. That is enough downstream:
rule outputs are normalized (`norm`) before they reach a relation map
(`rm_add`), so set-equal outputs give equal maps (`Safety.norm_ext`), and
aggregation goes through `canon`, which is set-based (`Safety.canon_ext`).
The existing lemmas `rm_first_spec`, `build_kindex_spec` (any key function,
so composite keys come for free), `eval_body_ext` and `rule_of_ext` are the
tools; the new obligation per optimization is a local one (this access path
returns a superset of the matching facts, filtered by the column actions).

### Integration with incremental ticks and the carried state

- Non-recursive strata: `Plan.stratum_mp` replaces `Incr.stratum_m`'s
  non-recursive branch, `run_strata_cp` mirrors `run_strata_c` (dirty
  tracking, change detection by `facts_eqb` unchanged). Done.
- Plans are compiled once: `cplan_of p` holds `iplan_of p` and the
  compiled strata. To use it in the server, `IncrState.ist` would carry a
  `cplan` instead of an `iplan` (or beside it), built by `ist_new`, kept by
  `ist_with` and `ist_tick`; `ist_tick_spec` goes through unchanged after
  rewriting with `citick_eq`. (Not done: `IncrState.v` and `Incr.v` are being
  changed by other branches; this is a mechanical follow-up once they land.)
- Recursive strata: compile their rules too, and replace `saturate`'s
  sorted-list rounds by delta rounds over plans (the linear-rule delta
  literal becomes a `PScan` over the delta). The reference is `saturate` (or
  `Safety.saturate_eq`'s `saturate_ref`); the proof reuses
  `Safety.sat_split_eq`'s argument with plans in place of `fast_out`.
- Next step: `Incr.rel_delta` evaluates generator rules with `flat_out` and
  keep rules with `eval_body_ix` (`keep_holds`); both are plan-shaped and
  compile the same way (`keep_holds` with slots for the kept fact's
  variables).
- Carried indexes: first-key indexes already persist in the carried `rmap`
  for relations that did not change. Composite-key indexes need a place in
  the carried state (a second map from `(relation, key columns)` to
  `kindex`, invalidated with the relation's entry); that touches `Rules.v`'s
  `rentry` or adds a parallel structure to `pstate`.

### Extraction trust it adds

- Slice one adds nothing: plans are ordinary inductive types and functions
  over the existing `value`, `rmap` and lists.
- Native integers through Rocq's primitive `Uint63`/`Sint63`
  (`ExtrOCamlInt63`, extracted to OCaml `int`) add the kernel's primitive
  integer axioms and their OCaml realization to the trusted base. They do
  not have `Z`'s meaning: the language's integers are unbounded, so a value
  representation would need a small/big split (`VSmall (i : int63)` with a
  proof that it denotes `Z` when no overflow occurred, falling back to `Z`
  otherwise). Section 2 says this is worth little on its own.
- Arrays through `PArray` (`ExtrOCamlPArray`) add the persistent-array
  implementation shipped with Rocq (an OCaml module with mutation behind a
  persistent interface) to the trusted base. Useful for tuples (fixed-arity
  facts as arrays: O(1) column access instead of `nth`) and for slot
  environments.
- Interned relation ids (`rel := positive` or `int63` instead of `string`)
  add no trust (the intern table is built and checked at load), but every
  file that uses `String.eqb`/`str_cmp` on relation names changes. Relation
  names are already interned strings compared by pointer first, so the gain
  is in fact comparison (`fact_cmp` starts with the name), not in equality
  tests.
- Hash tables have no verified counterpart in the standard library; the
  verified alternatives are the AVL maps and red-black sets already used
  (`VMap`, `ValueSet`, `FactSet`), or `PArray`-based open addressing with its
  own proofs. Section 2's R and B used OCaml hash tables, which a proved
  version would replace by those (a constant factor slower).

## 4. What is proved now

`theories/Plan.v` (in `_CoqProject`, extracted: `citick`, `cplan_of`,
`plan_out`, `compile_rule`): the plan IR above, its evaluator `exec`, the
compilers `cexp`/`ccols`/`ckey`/`cbody`/`compile_rule`, the exact-equality
statements of section 3 (`cexp_correct`, `cbody_correct`, `plan_out_eq`,
`citick_eq`, `citick_spec`), and the set-equality slice over any sound source
(`gbody_iff`, `gplan_out_iff`, `rm_source_ok`, `gplan_out_flat`; not
extracted, not wired). `Print Assumptions` of `plan_out_eq`, `citick_spec`,
`gbody_iff`, `gplan_out_iff`, `gplan_out_flat`: closed under the global
context. No `Admitted`, `admit` or new axiom. `OL_INCR=plan` in
`bench/suite.exe` and the P column of `bench/ceiling.exe` time `citick`;
every suite run checks it against `tick`.

## 5. Staged plan

Effort is for one person who knows the proofs; it assumes the commit path
and clock work land first and `Incr.v` stops moving.

| stage | what | proof shape | expected gain (from section 2) | effort |
|---|---|---|---|---|
| 0 (done) | plans with slots, compiled expressions, column actions, evaluator's access paths, non-recursive strata | exact equality with `flat_out`, `itick` | ~5% | done |
| 1 | carry `cplan` in `IncrState.ist`; server flag `OL_PLAN` | rewrite `ist_tick_spec` with `citick_eq` | (enables the rest in the server) | 1–2 days |
| 2a | trusted fast `show_int` (Zarith `Z.to_string`), with an agreement test | none (trusted realization, like `str_cmp`) | ~100 µs of todo-get-1000 (~1.15x) | 1 day |
| 2 | expression optimizations in `cexpr`: `let`-alias and constant elimination (static map from names to slots instead of `combine cx sv`), flattened `++` chains built in one `String.concat`, `fold` specialized for count/sum/reverse-cons | `ceval (opt e) = ceval e` per rewrite; associativity of `append` | measured on todo's row: ~15% of the expression time, ~1.1x on todo | 1 week |
| 3 | grouping specialized per rule: single-column keys compared with `value_cmp` on the column, groups built in a `VMap` when keys are not sorted, `canon` skipped when the scan order is provably sorted | set equality via `in_apply_agg_ps`, `canon_ext` | report's 200 µs grouping: ~1.5x on report | 1 week |
| 4 | composite-key access paths with indexes carried in the state (the set-equality framework, `gbody_iff`, is done); strata over them, with the map invariant (`rm_ok`) threaded through `run_strata_c` | `source_ok` for the carried index via `build_kindex_spec` with tuple keys; `norm_ext` for stratum equality | Friendzi cold ticks (390 µs of joins), larger apps' joins; little on the suite | 1–2 weeks |
| 5 | recursive strata over plans with delta rounds over `ValueSet`/`FactSet` instead of sorted lists | adapt `sat_split_eq` | reach: R/S suggest ~1.7x; B's 9.7x needs native sets | 2–3 weeks |
| 6 | representation: interned relation ids, fixed-arity tuples (`PArray`), small/big integers | touches Rules/Incr/Safety/IncrProof throughout | the S → B step: 1.3–6x | 1–2 months |
| 7 | fusion of views read by exactly one rule into their reader (todo's `items` into the page) | equivalence of the two-stratum and fused evaluations for views not observable elsewhere (not outputs, not in the carried state) | todo 2x beyond B | 2–3 weeks, after 6 |

## 6. Recommendation

The quest is worth it only in part, and not in the order "compile first".

- The cheap, proved compilation (stage 0) works and is exact, but buys ~5%:
  dispatch and name lookups are not where the time is.
- The large factors need **representation** work (stage 6) together with
  specialization: B is 3–10x, S alone 1.7–3.8x. Of S's gains, the ones a
  proved plan evaluator can capture without changing the value
  representation are expression rewriting (stage 2, measured at ~15% of
  todo's expression time) and specialized grouping (stage 3); together
  maybe 1.2–1.5x on the suite. A fast `show_int` (stage 2a, trusted, not
  compilation) is worth about as much on todo as stage 2.
- Even B is 4–8x from Rust, because of allocation and the GC on top of the
  semantics' materialized sets and lists. "40x to Rust" can plausibly become
  "5–10x", not "1–2x".
- For Friendzi, evaluation is ~10% of a warm tick today; the state-list and
  commit path is the first thing to fix (in progress elsewhere). After that,
  re-profile: if evaluation becomes dominant, stages 2–4 are next.

Suggested order: stage 2a now (a day); wait for the commit-path branch; then
stages 1–3 (about 2–3 weeks, proved, modest but safe gains, each measurable
on its own); re-measure;
start stage 6 only if the suite (or a real app) is then evaluation-bound,
since it is a rewrite of the core's data representation and its proofs.
