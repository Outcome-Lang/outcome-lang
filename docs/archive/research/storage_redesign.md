# Storage redesign: design study

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Status (2026-10-26): study only. No Rocq changes; the numbers come from
untrusted prototypes (scratch patches of the extracted `oc_core.ml`, never
committed) and from the bench tools in `runtime/bench/` (`reprprof.ml`,
`ceiling.ml`, `fzprof.ml`, `suite.ml`). Timings: `benchq -Kind headless
-Cores 2`, alternating A/B, medians, with other sessions' load on the
machine. Main at e21a7f8.

## Conclusion first

- **What is left in Friendzi is bookkeeping proportional to whole relations,
  not joins or lookups.** After this round's work (relation ids, compiled
  next step, sharing), a round-2 report tick spends most of its time
  re-deriving whole views, diffing and rebuilding relation lists, and
  rebuilding indexes for relations that changed by a few facts.
- **The design that pays has three parts that only work together**:
  1. the tick tracks what changed (deltas) instead of rediscovering it;
  2. each relation is stored by partition key (its first column), with the
     first-key index as the primary storage;
  3. partition-local strata are re-evaluated only for the partitions the
     deltas touch.

  On their own, cheaper parts measured small or negative. A per-partition
  prototype without tracked deltas gains only 5–25% and slows round 1. A
  faster integer map gains 4%. Composite keys are slower.
- **Measured ceilings.** For Friendzi round 2 the combined design is worth
  about **1.8x** on the tick (about 240 → 130 µs). That is an estimate
  assembled from a measured profile split, not a single prototype run. On the
  suite, this design does little: the suite's gap is expression evaluation,
  grouping and GC, not incremental bookkeeping.
- **Against Rust, the realistic floor under the proved-before-core rule is
  about 10–20x geomean** (today: 42x). The untrusted native ceiling (`B` in
  `ceiling.ml`) is 4–9x from Rust. What separates proved OCaml from that is
  native integers (small), allocation and GC from persistent structures, and
  materialized lists. Closing those needs either new trust (mutable arrays)
  or a much larger proved runtime.
- **Recommendation.** Do tick-tracked deltas first (2–3 weeks). It is useful
  on its own (change tests and the next step become delta-driven), and it is
  the cheap way to learn whether the bookkeeping estimate holds. Partitioned
  storage and partition-scoped re-evaluation follow only if the delta
  milestone shows the predicted share. Each step has a kill criterion below.

## 1. The problem, with numbers

### Friendzi (50 lobbies x 8 players)

Server path, proofs on (`fzprof FZ_INCR=1`, 2 rounds), e21a7f8, mean ms per
event:

| event | count | tick | commit | total |
|---|---|---|---|---|
| report (both rounds) | 320 | 0.164–0.174 | 0.031 | 0.20 |
| open | 450 | 0.49–0.51 | 0.007 | 0.50 |
| start | 50 | 0.33–0.34 | 0.13–0.16 | 0.47–0.50 |
| join | 400 | 0.14–0.15 | 0.13 | 0.27–0.28 |
| add_game | 100 | 0.15–0.17 | 0.02 | 0.17–0.19 |

Reports per round (`FZ_EVENTS=report`):

| report tick | mean | median |
|---|---|---|
| round 1 | 0.061 ms | 0.055 ms |
| round 2 | 0.377 ms | 0.353 ms |

On the replayed 2-round trace (`reprprof`, `ist_tick` per event) a round-1
report costs about 35 µs and a round-2 report about 240 µs.

Where a round-2 report goes (replay, parts of the tick; µs per event):

| part | µs |
|---|---|
| re-evaluating dirty strata | 168 |
| next step | 35 |
| change tests (`facts_eqb` on re-evaluated heads) | 18 |
| first-key index for the next step | 12 |
| the rest (inputs, checks, outputs) | about 10 |

The dirty strata are dominated by views re-derived over all 50 lobbies
whenever one lobby changes:

| stratum | µs per event |
|---|---|
| `competing_p(l,p) :- pname(l,p,_), health(l,p,h), h > 0, not judge(l,p)` | 40 |
| `open_after(l) :- matchup(l,m,_,_), not done(l,m), not resolve_now(l,m)` | 26 |
| `oops`, `block`, `rep_no` families | 8–10 each |
| `won_after`, `want`, `losses`, `new_seat`, ... | 3–6 each |

Every re-evaluated stratum pays work proportional to its relations, whatever
changed:
- producing every output fact;
- `norm` (sorting or checking) the output;
- merging it into the map;
- a `facts_eqb` change test over the whole head relation;
- rebuilding the first-key index of every changed relation it reads.

### What did not help (measured this round, untrusted ceilings)

| idea | round-2 replay | verdict |
|---|---|---|
| faster integer map (OCaml `Map.Make(Int)` in place of `NMap`) | 140 → 134 µs over the whole trace (4%) | lookups are no longer the cost |
| composite (two-column) keys | 240 → 330–460 µs | table rebuilds cost more than probes save |
| next-step skip for all modes (physical, then content compare) | no change | round-2 next-step relations really change |
| IVM (`OL_IVM=1`, rmap path) | 268 vs 240 µs | its candidate and merge work is also proportional to the relation |
| partition-scoped re-evaluation **without** tracked deltas or partitioned storage | round 2: 240 → 224 µs; round 1: 35 → 46 µs (slower); fzprof open 0.50 → 0.37 ms; report mean 0.174 → 0.14–0.156 ms | the diff to find changes, plus filter and merge, cost about what the joins did |

### Suite (server path, `OL_INCR=ist`, µs)

| benchmark | ol (yours, e21a7f8) | ol (mine) | Rust | gap |
|---|---|---|---|---|
| todo-get-1000 | 570 | 624 | 32.6 | 17–19x |
| reach-200 | 217 | 231 | 5.5 | 39–42x |
| report-300x1500 | 616 | 631 | 21.4 | 29x |
| geomean (six benchmarks) | 42x | | | |

The suite's ticks are not incremental in the Friendzi sense. todo-get and
report are cold aggregate views, and reach is recursive from a request.
Their costs are expression evaluation (`show`, `escape`, string building),
grouping, and GC (about 25% of todo and report profiles).

## 2. Candidate designs

The proofs would be restated the same way as `IdMap.v`: a new carried
representation, an agreement relation to today's `rmap`/`pstate`, a
per-operation agreement lemma, and the existing `pstate` kept as a witness in
`ist_ok`. Then `ist_tick_spec`, `ist_tick_built` and `cst_tick_spec` keep
their statements, and no theorem about `tick` changes.

### A. Tick-tracked deltas

Each stratum returns, besides the new map, the facts its heads gained and
lost (sorted lists). The strata loop carries them.
- Change tests become `nonempty added || nonempty removed`, replacing
  `facts_eqb` over whole relations.
- The dirty set is built from the deltas.
- The next step reads the deltas of the relations it reads, so a relation
  whose reads gained or lost nothing is skipped exactly, for every mode.
- The commit already receives a delta.

What changes:
- `Plan.v`/`IdMap.v`: `istratum` returns `(map, added, removed)`, computed as
  `fresh new old` / `fresh old new` per head. The first version still pays
  O(relation) once; it is the interface that matters.
- `IvmTick.v`/`IdMap.v`: `irun` carries deltas; `citick_go_id` passes them to
  the next step.
- `Incr.v`/`IvmTick.v`: a delta-driven skip in the next step (`skip_q` from
  deltas, for all modes), plus the frame lemma for the strata run that the
  KAnti skip needed.

Proofs: `added = fresh new old` by construction, `fresh_iff` gives the
meaning, and change tests are equal by `fresh` emptiness iff `facts_eqb`. No
new trust.

### B. Per-partition (first-key) primary storage

A relation's entry becomes a balanced tree from first-column value to that
key's sorted run of facts, which is today's `kindex` promoted to primary
storage. Its fact list is materialized only when someone needs the whole
list (outputs, `pst_db`), by an in-order traversal.
- Replacing one key's run costs O(log n + k).
- There is no separate index to rebuild.
- `rm_first` and `kix_find` read the tree directly.

What changes:
- `Rules.v`: `rentry` becomes `(tree, option list cache)`.
- `rm_get` is the traversal, `rm_first` is a lookup, and `rm_add` merges runs
  per key.
- `Safety.v`/`IncrProof.v`/`Ivm.v`/`IvmTick.v`/`IdMap.v`: every lemma that
  reads `rm_get` as a list goes through one abstraction lemma: the
  traversal is the old list (sorted, the same facts).

To limit churn, do it as a parallel layer like `IdMap`: a new entry type with
agreement `traverse e = fst old_entry` and `lookup e k = kix_find k ...`, used
only by the id path. Then the reference evaluator (`Rules.tick`) and its
proofs do not move. No new trust: the trees are ordinary inductive data,
balanced as `ixt` already is.

### C. Partition-scoped re-evaluation of partition-local strata

A stratum is partition-local when every rule's head, positive atoms and
negated atoms share the variable in column 0, and it has no copy rules. In
Friendzi about 40% of stratum runs are, including the two biggest. With A and
B, its new output is its old output with the runs of the touched keys K
replaced by the rules evaluated for k ∈ K (first atom read by key):
O(|K| · work per partition · log n).

What changes:
- `IdMap.v` (or a new file): a locality check per compiled stratum, and
  restricted plan execution.
- Proof: a per-partition frame lemma. For a partition-local rule, the
  solutions whose partition variable is k are exactly the solutions over the
  facts with first column k. That gives "output restricted to K equals
  restricted evaluation", and "output outside K is unchanged" given that the
  reads did not change outside K, which is exactly what the deltas from A
  provide. This is equality as sets, then `norm` and the runs make the lists
  equal.
- `Partition.v` has related machinery (`pspec`, `rule_local`, `part_of`),
  though stated over whole ticks.

No new trust.

### D. Native integers for proved-small values

Values keep `Z`, but a value constructor for small integers (or an
extraction of `Z` operations with an OCaml fast path) would cut `ml_z_compare`
and boxing.
- Profiles put Zarith compare at 2–4% of Friendzi and of reach and report,
  and AVL heights in Zarith (`Z.add`/`Z.max` in `FMapAVL`) at another 2–4%.
- A proved small/big split touches `value` itself, so all of `Types`,
  `Expr`, `Rules` and every proof over values.
- The heights could instead use an integer module with exact semantics, but
  `FMapAVL.IntMake` needs `opp`/`sub` with exact `Z` meaning. A
  sign-magnitude `nat` pair would do: about 150 lines, no new trust.

Ceiling about 5%. Not worth a value-type change; the heights part is cheap if
wanted.

### E. In-place or persistent updates

The tick allocates fresh lists and trees and leaves the old ones to the GC.
GC is about 6–10% of a Friendzi tick and about 25% of the todo and report
suite ticks.
- True in-place updates need mutable arrays (Rocq's `PArray` and its
  extraction to `parray.ml`). That is new trust, and the persistent-array
  semantics hides the mutation from the proofs.
- Persistent structures with less allocation (B's run trees) cut some of it
  with no new trust.

### F. Others that matter

- **Fused or specialized expression evaluation for the suite** (from
  `compiled_evaluation.md`, stages 2–3 and 7). This is the suite's real
  bottleneck: `S` (specialization alone) is 1.7–3.3x faster than the proved
  path on todo and report today. It is unrelated to storage, but it is what
  the Rust gap on todo and report is made of.
- **Delta-driven sharing**: already mostly done (`share_step`); with A the
  remaining scans of changed scoped relations shrink further.

## 3. Measured ceilings

| design | Friendzi round 1 | Friendzi round 2 | open | join | suite | how |
|---|---|---|---|---|---|---|
| today (e21a7f8) | 35 µs | 240 µs | 0.50 ms | 0.28 ms | 624 / 231 / 631 µs | measured |
| C alone (no deltas, list storage) | 46 µs (worse) | 224 µs | 0.37 ms | 0.27 ms | unchanged | measured prototype |
| A + B + C | about 33 µs | about 130 µs | about 0.25 ms | about 0.25 ms | within noise | **estimate** from the profile split below |
| D (native ints) | about −3% | about −3% | | | about −3% | estimate from profile shares |
| E (in place, new trust) | about −5% | about −8% | | | −10 to −20% | estimate from GC share |
| native ceiling `B` (untrusted, specialized + native data) | n/a | n/a | n/a | n/a | 290 / 24.5 / 136 µs | measured (`ceiling.exe`) |

How the A + B + C round-2 estimate was made. The partition prototype was run
with its phases as separate functions and profiled on round-2 events. Shares
of `ist_tick`:

| phase | share |
|---|---|
| restricted joins (stay) | 18% |
| finding changes by diffing (gone with A) | 16% |
| filter and merge of the output (most of it gone with B) | about 9% |
| other strata (not partition-local; unchanged) | about 33% |
| change tests (gone with A) | about 5% |
| next-step index (gone with B) | about 6% |
| next step (about half gone with A) | about 13% |

Removing the parts each design takes away leaves about 54% of 240 µs, so
about 130 µs. That assumes the new structures cost nothing to maintain. In
practice B's trees cost something per update, so treat 130 µs as optimistic;
150–170 µs is plausible.

The open estimate scales the measured partition prototype (0.50 → 0.37 ms) by
the same removal of diff and splice costs; it is a guess. Join is mostly
commit plus small ticks, so little changes.

## 4. Recommended design and milestones

Each milestone is proved end to end (no `Admitted`, Print Assumptions closed,
the existing theorems keep their statements), merged on its own, with benchq
A/B and the 7 test configurations.

| # | milestone | theories | effort | expected gain | kill early if |
|---|---|---|---|---|---|
| 1 | Tick-tracked deltas: `istratum` and `irun` return per-head added/removed; change tests and the dirty set from deltas | `IdMap.v`, `IvmTick.v` | 1–2 weeks | round 2: change tests 18 µs → about 0 (8%) | the deltas cost more to compute than the `facts_eqb` they replace (measure first with an untrusted patch: one day) |
| 2 | Delta-driven next step: skip any next relation whose reads have empty deltas, all modes; generators read deltas | `Incr.v`, `IvmTick.v`, `IdMap.v` | 2 weeks | round 2: next step 35 → about 15 µs | after 1, the next step's reads still change on most round-2 ticks (the earlier skip ceiling says they might) |
| 3 | Partitioned entries on the id path: run trees as primary storage, with agreement to list entries | new `PartMap.v`, `IdMap.v`, `IncrState.v` | 4–6 weeks | removes index rebuilds (6%) and makes splices cheap; enables 4 | an untrusted prototype of 1 + 3 (one week) shows round-2 rebuild costs not dropping below 15% of the tick |
| 4 | Partition-scoped re-evaluation of partition-local strata | new file over `Plan.v`/`IdMap.v`; frame lemma | 3–4 weeks | round 2: about 240 → 130–170 µs cumulative; open about 0.5 → 0.25–0.35 ms | the restricted joins plus maintenance exceed half of today's stratum cost on the round-2 trace |

Total: about 10–14 weeks for the whole path. The order front-loads the cheap
milestones, each useful on its own, and each answers whether the next one
pays.

Risks:
- **Proof churn in 3.** Every list-based lemma must go through the traversal
  abstraction. Doing it as a parallel id-path layer, as with `IdMap`, keeps
  the reference evaluator out of it.
- **Locality is per program.** Programs without a partition key gain only
  from 1–3.
- **A 2-round trace is one workload.** Run the same A/B on `bench/rooms.ol`
  and `http_rooms.ol` before milestone 4.

## 5. What it would and would not close against Rust

| | todo-get-1000 | reach-200 | report-300x1500 | geomean |
|---|---|---|---|---|
| Rust | 32.6 µs | 5.5 µs | 21.4 µs | 1x |
| ol today (server path) | 570–624 µs (17–19x) | 217–231 µs (39–42x) | 616–631 µs (29x) | 42x |
| ol after this storage plan | about the same | about the same | about the same | about 42x |
| untrusted native ceiling `B` | 290 µs (9x) | 24.5 µs (4.5x) | 136 µs (6.4x) | about 5–8x |

- **Would close:** Friendzi-style incremental workloads, where the work per
  tick should be proportional to the change. Round 2 in particular: about
  1.4–1.8x on the tick, and more at larger lobby counts, since the removed
  costs grow with the relations.
- **Would not close:** the suite gap. That needs proved specialization of
  expressions and grouping (todo, report: `S` is 1.7–3.3x today), proved
  semi-naive recursion over native sets (reach: `B` is 9x faster than the
  proved path), and less allocation. Under the proved-before-core rule, OCaml
  lists and persistent trees with Zarith integers set a floor. My estimate for
  everything provable without new trust is about 10–20x geomean from Rust;
  getting toward the native ceiling's 5–8x would need mutable arrays (new
  trust) or a proved code generator.
