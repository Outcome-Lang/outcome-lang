# Future-work audit — 2026-10-30

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../language.md).

Worktree: `scratch/future-work`; branch: `codex/future-work-20261030`.
Started at `943c5b9`, then incorporated the completed cost-bound port
`b4cc019`, generated-state indexing from `cg-index`, and the computed-head,
aggregate-maintenance and fact-identity changes from `ivm-agg`.

**This is not a claim that every research proposal is implemented.** The repository
contains overlapping plans, superseded TODOs, evaluation transcripts, proposals with
explicit multiweek estimates, and suggestions for other projects. The tables below
distinguish completed changes from work that remains.

## Scope

Searched repository-owned documentation, proofs, runtime, examples, editor code,
benchmarks and evaluation tooling for future work, TODOs, deferrals, suggestions and
unchecked tasks. Read the planning documents and compared them with code and branch
history. Historical model transcripts, vendored dependencies, benchmark fixtures and
ordinary uses of words such as “pending” are not new project requirements.
The original checkout's untracked `research_notes/where_ol_fits.md` was read but
left untouched; its cross-project suggestions are accounted for below.

## Implemented or integrated in this worktree

| Source | Change and evidence |
|---|---|
| EGRESS_TODO §1 | The net port parses the runtime's grant map and checks an exact host/port before reading a secret. Empty maps deny all secrets; malformed URLs, user information and unauthorized hosts are rejected. Six Python regression tests cover this independent enforcement layer. |
| EGRESS_TODO §2 | A sandbox contract naming client input must cover the sources of all client-visible data, including scoped shares and HTTP output. The existing verified flow checker checks those sinks; diagnostics explain feedback. This is the conservative alternative in the TODO, not a proof of the client's entire closed-loop behavior. |
| EGRESS_TODO “Also” | Origin matching rejects duplicate/foreign/malformed origins; native clients may omit Origin. Tests cover DNS-prefetch and other owned headers and SQLite integer round trips beyond int64. LANGUAGE.md documents the policies. |
| STATIC_BOUNDS_PLAN | Integrated the completed compiled-tick cost proof. Retained its soundness across the new CIx carry constructor. Quota sums saturate instead of overflowing, column-size bounds do not allocate enormous dummy strings, and limit literals reject oversized integers. Fifty modeled cold/carried ticks stay below their static bound. |
| compiled_evaluation / codegen index follow-up | Integrated CIx: generated ticks maintain a per-relation index from their deltas, so row/key lookups no longer scan the whole state list. The carry invariant and generated-server proofs still build. |
| incremental_evaluation §2 | Integrated proved computed-head maintenance and single-rule aggregate maintenance by affected group, with candidate-count fallback. Direct tests compare 753 transitions with full evaluation, including deletion, negation and duplicate derivations. IVM remains opt-in. |
| Incremental comparison cost | Integrated the physical-identity fast path for fact comparison. Agreement tests cover 200,000 pairs, copies and self-comparisons. Updated affected cost and GIR proofs. |
| where_ol_fits range-index proposal (follow-up) | Added proved integer grid buckets and automatic one-/two-dimensional range-guard access paths in the carried relation-id evaluator. `GridPlan.grid_rexec_eq` proves exact list equality, including ordering and duplicates. Grids are rebuilt per rule evaluation; other evaluator paths and a persistent grid cache are not part of this change. See LANGUAGE.md, Integer range joins. |
| llm-ergonomics open items | The verified arithmetic checker knows byte and character lengths are nonnegative. Empty/nonempty reply coverage proves; strict-positive length claims still fail. |
| llm-ergonomics open items | A reply reading collect without its route gets a specific diagnostic naming the missing route and absent-group case. |
| distribution_via_partitions §“missing lemma” | Added Commutation.local_ticks_commute. It proves state commutation with disjoint write sets and explicit preservation of globals and untouched partitions. The scheduler must establish those frames; locality alone is insufficient. |
| CALCULUS proxy proof | Added ProxyProof.proxy_response_was_forwarded: every response in an arbitrary typed-input run refers to a request forwarded in an earlier tick. Pending-state provenance is inductive. This does not assert eventual upstream delivery or exactly one response over a whole run. |
| Stale documentation | Updated the platform, incremental, egress, static-bound and ergonomics statuses, retaining unfinished items instead of silently marking them done. |

## Already implemented before this work

| Source | Existing implementation |
|---|---|
| language_critique V1–V8, L1–L11, P1–P5, D1–D3, G1–G6 | These tasks are marked done in that document. The compiler/runtime contain the property and outcome checkers, mutations/retention, routes, nominal/refined types, aggregates, reports, headers/cookies/sessions, migrations, observability and documentation they describe. No blanket claim that every original benchmark acceptance threshold was rerun here. |
| language_critique S3/S4/S5/S7/S8 | Group commit, event-driven HTTP, replication/failover, the documented in-memory state policy, and proved migrations exist. The runtime suite exercises the relevant implementations. |
| incremental_evaluation §4 | Delta storage, indexed key checks and replica deltas exist. Full-state lists still occur in other paths. |
| incremental_evaluation “Partition-local ticks” | PLocal.frame and pl_tick_correct are proved; the old “unproved frame lemma” wording is historical. |
| compiled_evaluation stages 1/2a/6 | Plans are carried; fast show_int exists; relation IDs and generated native representations exist. The larger representation proposal is only partly realized. |
| codegen “step one” | Generated next-state candidates and skipped strata exist in GirSkip. The subsequent proposals below remain distinct. |
| llm_eval older epochs | Reply binding substitution, witness columns, route exclusions, route-compatible default answers, and string #bad path values already exist. The epoch narratives are historical measurements, not a current task list. |

## Still outstanding

| Source | Remaining work and boundary |
|---|---|
| language_critique S1/S2 | The O(delta log n) acceptance target at 1,000 versus 1,000,000 rows is not established. Entries still use lists, and some operations/materialization scale with relation or state size. |
| incremental_evaluation §1/§3 | Balanced-tree primary entries; recursive insertion deltas and deletion/rederivation across ticks. Non-recursive IVM does not implement these. |
| incremental_evaluation §5; codegen follow-ups | Incremental/generated parallel batch execution and all dev-tool paths. Current verified scheduling remains in use. |
| compiled_evaluation stages 2–7 | Further verified expression rewrites, specialized grouping, composite access paths, recursive native-set plans, remaining representation changes and view fusion. Existing codegen implements parts, not every proposed stage. |
| ivm-agg later commits c52e7bb/b5f8a65/1907a48 | Composite indexes and a per-tick shared difference cache were not integrated: their changes to maps, plans and strata require a further port of the sandbox cost model. The completed earlier aggregate/computed-head commits are integrated. |
| storage_redesign milestones 1–4 | Tick-tracked deltas, a fully delta-driven next step, partitioned run-tree primary storage, and partition-scoped stratum evaluation, with the proposed benchmark gates. The source estimates 10–14 weeks and explicitly requires measurements before choosing later stages. |
| codegen “step two” / “Then” | Incremental generated strata, further in-place genm updates, and removal of remaining full-state apply_delta/whole-schema passes. |
| language_critique S6; distribution steps 2–5 | A sharded runtime model, output-aware serial equivalence, sequencing globals, partition ownership/routing/migration, per-shard replicated logs, clock/ID policy and CALM analysis. Remote workers and the new conditional commutation theorem do not implement a distributed shard service. |
| language_critique final review | Static proofs for promise/foreign next-state obligations. Their existing verified runtime checks remain. Key-checker worst-case performance also remains an optimization topic. An unstated requirement cannot be inferred or proved automatically. |
| CALCULUS | An ITree run model; stronger proxy exactly-once and eventual-response properties under explicit ID/fairness/timeout assumptions. |
| llm-ergonomics / EPOCHS | Int-valued #bad paths: a malformed integer has no decoded int, so this needs a specified optional/raw-value interface and compatibility plan. Existing #bad arities are preserved. |
| llm-ergonomics / EPOCHS | Paid epoch-8/model evaluation and route_exclusions measurement. No account top-up or paid model calls were made. The five local HTTP reference suites all pass. |
| llm-ergonomics “pending/” | The current tree has no pending/ examples to integrate. Existing notes and task references were retained and tested; old prose alone is not an artifact to merge. |
| EGRESS_TODO | Interactive browser policy checks, the more precise alternative of analyzing client flow, and merging the resulting branch into main. The isolated worktree is committed and reviewable; main was not changed. |
| STATIC_BOUNDS_PLAN | Cost measurements across the broader example suite and real-time calibration. The new modeled-cost regression is intentionally a small, bounded workload. |
| Novelty review, follow-up notes, RESEARCH | Empirical Z3/Ivy/lemma-guesser comparisons, monitor-frequency measurements, a CertiCoq-Wasm evaluation or documented adoption decision, missing literature checks and publication wording. These are research/evaluation tasks, not implemented compiler features; historical external-status claims were not refreshed. |
| Original untracked where_ol_fits.md | Runtime row/cost limits and the integer grid range-join path above now have implementations. Compile-process isolation, control-plane rate limits/logging, policy library and host integration, module contracts, rational/float semantics, vectorized queries, SQL/DuckDB export, Rust/Python bindings, browser arena and renderer/terminol product suggestions remain separate work. The note refers to other branches/projects as well as this language. |

## Verification

- Full Rocq build and extraction; no Admitted or new axioms. The new length,
  aggregate, commutation, proxy and grid results print “Closed under the global context”.
  After integration with main, the sandbox theorem uses the explicit ist_ids state
  field, with ist_ids i = false as its premise; the runtime constructs sandboxed
  states with that setting. There is no assumed global ids_on parameter.
- Default OCaml 5.3 runtime suite, including generated-code comparisons, rollback,
  state restoration, remote/parallel ticks, storage, egress and failover.
- OL_IVM=1 incremental agreement, aggregate and fuzz suites.
- Direct maintenance test: 753 transitions; fact comparator: 200,000 pairs.
- Grid follow-up: 720 exact rule comparisons, 50 ticks with moving/deleted points
  and reloads, large/negative coordinates, strict bounds, malformed/duplicate rows,
  and cell-enumeration fallbacks. A sparse lookup visits 1 of 10,000 rows; the
  benchmark reports construction plus query time without imposing a timing threshold.
- Sandbox cost model: 50 ticks; maximum 1,428 <= 984,920 modeled work units.
- HTTP references: bookmarks 35/35, polls 34/34, inventory 37/37,
  reservations 36/36, tickets 34/34 (176/176).
- Proof assumption checks and command logs are in the worktree's ignored
  scratch/verification directory. These tests do not establish the performance
  targets or the unfinished architectural features listed above.
