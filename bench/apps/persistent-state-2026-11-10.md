# Persistent interpreter state, 2026-11-10

Keyed tables now retain their immutable first-key trees as authoritative in-memory state. Sparse known-key writes copy tree paths and defer table and whole-state row lists until requested. Relations whose compiled plans scan without a first key retain strict lists alongside their indexes, preserving list-tail sharing. This follows the [sparse-index work](sparse-writes-2026-11-10.md).

The [complete measurement record](persistent-state-2026-11-10.json) includes paired runs, diagnostics, source/executable hashes, commands and validation logs. These are evaluator improvements; SQLite server timings are reported separately below.

The subsequent [read-performance follow-up](read-performance-2026-11-10.md) evaluates removing scan overhead while retaining these persistent-write gains.

## Evaluator comparison

Incremental interpreter at N=1000, **microseconds per tick**. Each value is the median of two independently launched run medians, in before/after/after/before order. Each run has 11 samples averaging a complete application trace. These are not p95 latencies or timings of only successful writes; queries, rejected commands and restoration writes are included.

| Profile | Before | After | Speedup |
| --- | ---: | ---: | ---: |
| inbox-read | 327.07 | 542.40 | 0.60x |
| inbox-change | 850.50 | 282.30 | 3.01x |
| sales-read | 509.61 | 1,066.60 | 0.48x |
| sales-change | 719.60 | 1,257.77 | 0.57x |
| stock-change | 1,980.31 | 2.52 | 785.52x |
| jobs-idle | 587.93 | 722.31 | 0.81x |
| jobs-ready | 573.27 | 721.45 | 0.79x |
| jobs-claim | 1,189.52 | 312.05 | 3.81x |
| acl-read | 1,322.98 | 1,235.73 | 1.07x |
| acl-revoke | 1,277.70 | 1,491.95 | 0.86x |

Stock, inbox changes and job claims improve substantially. Scans do not share those gains: several read traces and sales changes are slower in this matrix. The run-to-run spread is large, and these results do not establish a universal speedup. N=1000 means 48,000 inbox facts, 40,000 purchases/SKUs, 40,008 job/lease facts or 14,000 permission facts.

The first tree-only implementation made sales changes slower by rebuilding a flat list for the next scan. The final scan-aware representation retains its list instead. A focused follow-up alternates individual before/after launches, reverses the middle pair, and reports the median of three run medians:

| Profile | Before | After | Speedup |
| --- | ---: | ---: | ---: |
| sales-read | 413.14 | 535.64 | 0.77x |
| sales-change | 593.69 | 636.21 | 0.93x |
| inbox-read | 314.56 | 413.87 | 0.76x |

All **70 final measured cases** passed differential preflight against the reference evaluator and independent native control, checked every timed output and verified final state. The JSON also retains the earlier tree-only measurements and runner failures. The native controls are handwritten OCaml algorithmic targets, not JS/Go/Rust ports.

## Stock scaling and allocation

The stock trace's known-key edits stay approximately flat over these tested sizes. It is a 13-tick mix of successful changes, zero adjustments and rejections, not a pure write latency benchmark.

| Actual stock rows | Before, us/tick | After, us/tick | Speedup |
| --- | ---: | ---: | ---: |
| 1,000 | 16.18 | 2.33 | 7.0x |
| 10,000 | 289.99 | 2.49 | 116.4x |
| 100,000 | 6,658.43 | 2.92 | 2280.7x |

Separately instrumented runs report **bytes allocated per whole tick**. Instrumentation changes timing and nested phase times overlap.

| Trace | Before | After |
| --- | ---: | ---: |
| stock-change | 2,233,709 | 18,649 |
| inbox-change | 2,123,631 | 1,355,882 |
| sales-change | 5,376,983 | 5,377,236 |

The stock path no longer scans and copies the relation and global fact lists for each sparse write. Scan-oriented sales still allocates heavily while evaluating its rules; preserving its list avoids the additional tree-to-list reconstruction but does not provide a secondary index or incremental aggregate.

## Durability and complete server cost

SQLite still receives the same proved additions and deletions through `Storage.write_delta`. The default WAL mode uses `synchronous=FULL`. Responses and effects wait until the transaction commits. The existing default groups up to 64 ticks into a commit; `OL_GROUP_COMMIT=0` retains a separate transaction per changed tick. Read-only ticks do not need a state write. The existing opt-in `walnormal` mode has its existing weaker sync policy; this optimization does not change storage configuration.

An existing exception-path bug was fixed: if draining a group raises and its subsequent COMMIT fails, queued success replies and effects are no longer released. The failure follows the normal rollback path and preserves the original drain exception.

The [durable stock benchmark](../../runtime/bench/durable_stock.ml) exercises `Server.run_tick`, the unchanged stock fixture's contracts, SQLite WAL/FULL and a separate COMMIT for every changed tick. Each completed case performs 50 warmup writes and five measured batches of 50 writes, verifies 300 commits and effects in order, then closes and reopens the database to compare rows and the last request ID. Seeding, initialization and reopening are outside tick timing. Values are medians of five batch averages.

| Actual stock rows | Complete durable server tick |
| --- | ---: |
| 1,000 | 6.18 ms |
| 10,000 | 14.41 ms |
| 100,000 | 240 s timeout during server-init |

The 100,000-row timeout occurs in server initialization before warmup; it is not a measured tick latency. Startup uses the pairwise `key_check` in [Outcomes.v](../../theories/Outcomes.v), which has quadratic work on a valid table. During ticks, `violations_gen` still recomputes derived facts to check the stock fixture's derived-key contract, materializing and reevaluating state. Those costs remain even though the incremental evaluator is faster. These measurements include SQLite and the shared Windows/Docker filesystem; they do not isolate fsync latency.

There is **no PostgreSQL adapter in this checkout**, so no PostgreSQL durability or performance claim is made. This representation change does not replace the transaction boundary.

## Implementation and verification

[TreeRows.v](../../theories/TreeRows.v) proves that an index can supply an equivalent canonical row list, including guarded handling of malformed search trees. [SparseIndex.v](../../theories/SparseIndex.v) repairs roots, selects scan-oriented list retention, and proves preservation for either representation. Standard Rocq coinductive extraction supplies OCaml lazy row views; no custom extraction realization or new axiom was added. Snapshot closures capture current roots rather than previous states, and scan-oriented updates force their list computation to prevent a deferred update chain.

[IncrState.v](../../theories/IncrState.v) proves exact agreement of next state, outputs, additions, deletions and failure behavior. First-column and first-column-prefix composite key validation reads only relevant buckets; its equality to the general checker is proved in [Carried.v](../../theories/Carried.v). Other key layouts retain the general checker.

Validation passed: the full 252-source Rocq build; eight audited theorems closed under the global context; runtime `dune @check`; 2,000 keyed writes with weak-reference checks, retained snapshots and forks; 200 scan-capable point writes followed by a full scan; 300 index cases and 205 differential ticks; 1,014/1,023 tree nodes shared after a sparse edit; recursive memo regressions; 2,557 todo/rooms/timers ticks; grid and carried/stateful/reach Wasm regressions; fresh strict checks for five fixtures and 40 application checks across native, incremental and both Wasm configurations.

Storage tests cover successful and failed COMMITs with normal and exceptional group drains, deferred replies/effects, restoration of in-memory state, reopening, subsequent writes after failure, 96 optimized server ticks, and process exit with an uncommitted tail. Process-exit recovery tests do not simulate a power cut or faulty storage hardware.

The sparse fast path still handles up to 64 additions/deletions at known keys. Unseen keys, large batches and unsupported index forms rebuild. Empty key positions may remain until rebuild/restore, containing no deleted facts. Snapshots and scans still materialize rows. **Changed Wasm table storage is unchanged.** Secondary indexes, incremental aggregates, startup key checking and retained derived-contract validation remain separate improvements.

## Reproduction

Baseline source: `9ac8bb7` (main `1d19089` only added documentation). Implementation: `6e213ff`. Both executables use OCaml 5.3.0+flambda in `ol-dev:wasmrt`. All measurements and profiles went through `benchq`, with no concurrent builds/tests from this task. Docker used Linux CPU 3 and a 6 GiB limit; benchq reserved two Windows cores. This is a shared workstation and those CPU namespaces differ, so this is not exclusive physical-core isolation. The JSON contains every run's environment and the exact runner scripts and hashes.
