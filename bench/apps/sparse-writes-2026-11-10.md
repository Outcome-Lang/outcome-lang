# Sparse interpreter writes, 2026-11-10

The production incremental interpreter now repairs carried first-key indexes from the tick's existing additions and deletions. A sparse edit to known keys copies the affected search paths and reuses the rest of the tree. This follows the [recursive-index and Wasm retention work](production-2026-11-10.md). The [measurement record](sparse-writes-2026-11-10.json) contains every run, source and executable hashes, commands, profiling output and validation logs.

The subsequent [persistent-state change](persistent-state-2026-11-10.md) removes flat row copies for keyed tables and measures the full SQLite server path separately. The remaining-cost discussion below describes this earlier implementation.

## Before and after

Incremental interpreter, N=1000, **microseconds per tick**. Each cell is the median of two independently launched run medians; each run has 11 samples of complete trace averages. Run order was before, after, after, before. These are not p95 latencies or timings of only successful writes: the traces include queries, rejected commands and restoration writes.

| Profile | Before | After | Speedup |
| --- | ---: | ---: | ---: |
| inbox-read | 395.6 | 341.1 | 1.16x |
| inbox-change | 2,119.4 | 745.1 | **2.84x** |
| sales-read | 519.3 | 428.0 | 1.21x |
| sales-change | 3,683.6 | 753.8 | **4.89x** |
| stock-change | 5,675.7 | 1,567.7 | **3.62x** |
| jobs-idle | 646.4 | 532.1 | 1.21x |
| jobs-ready | 574.9 | 526.0 | 1.09x |
| jobs-claim | 1,397.6 | 1,055.1 | 1.32x |
| acl-read | 1,100.4 | 1,097.4 | 1.00x |
| acl-revoke | 1,470.9 | 1,169.8 | 1.26x |

N=1000 has 48,000 inbox facts, 40,000 purchases/SKUs, 40,008 job/lease facts or 14,000 permission facts. All **60 measured cases** passed: repeated before/after comparisons at N=1000 and the new implementation at N=10 and N=100, across all ten profiles. Each case checks full state, outputs and deltas against the full evaluator and independent native control before timing, checks every timed output, and checks the final state. No successful case uses an evaluator fallback.

Variation was material. The two sales-change run medians were 579 and 928 microseconds after, versus 3,627 and 3,740 before. Stock changes were 1,476–1,660 after versus 5,491–5,861 before. The write gains are large in both runs. Smaller differences in read timings should not be treated as established algorithmic improvements; read-only ticks do not repair indexes.

## Allocation evidence

Separate instrumented runs show why the write traces improve. These are profiled means and allocations, distinct from the batch medians above.

| Trace | Whole tick allocation before | After | Reduction |
| --- | ---: | ---: | ---: |
| inbox-change | 5.09 MB | 2.12 MB | 58% |
| sales-change | 11.56 MB | 5.38 MB | 53% |
| stock-change | 10.80 MB | 2.23 MB | 79% |

The stock lookup stratum's index preparation falls from 8.57 MB to 112 bytes per tick; repairing the state index adds about 1.38 KB. Sales index preparation falls from 6.19 MB to 112 bytes, with about 1.44 KB of repair work. Inbox index preparation falls from 2.97 MB to 90 bytes, with about 907 bytes of repair work. A structural test also confirms that a one-key update shares **1,014 of 1,023 tree nodes** and leaves the previous snapshot unchanged.

## Implementation and proof

[SparseIndex.v](../../theories/SparseIndex.v) patches existing tree buckets by first key. It uses the already computed state delta, without scanning the tables again to discover it. Unchanged entries keep their indexes. The fast path handles up to 64 added/deleted rows per relation; an unseen key, a larger batch, or an unsupported index representation rebuilds the index. A newly empty relation releases its index. Restoration still clears the carried state.

`patch_index_ok` proves the repaired index's lookup membership. `carried_map_delta` connects the actual state delta to each relation, and `repair_ps_ok` preserves the carried semantic witness. [IncrState.v](../../theories/IncrState.v) uses these results in `ist_tick_spec`, preserving the exact next state, outputs, deltas and failure behavior. The new theorems report `Closed under the global context`; the runtime code is extracted from these definitions. The existing costed sandbox path remains unchanged.

Validation passed: the full Rocq project build; 300 index cases and 205 full-evaluator differential ticks; physical sharing, snapshot isolation, bulk/no-op guards, deletion, insertion and restoration checks; 49 recursive-cache regression ticks; 2,557 existing todo/rooms/timers regression ticks with rollbacks; 720 grid rule comparisons and 50 changing-state ticks; fresh strict checks for all five application fixtures and 40 small application checks.

## Remaining costs

This change implements sparse maintenance of the interpreter's first-key index. Its flat fact lists still need scans and prefix copies when applying updates, and affected derived results still need evaluation. Bucket edits depend on the number of rows sharing a first key. Secondary-index representations currently rebuild rather than receive sparse patches.

Deleted keys retain empty tree positions so later writes can reuse the balanced search paths. Those positions contain no deleted facts, but their nodes can remain until a rebuild, restore or empty table releases them. New-key insertion and bulk replacements rebuild; general balanced insertion/deletion is a separate improvement.

**Wasm writes are unchanged by this patch.** Its unchanged-table retention remains enabled, but changed tables still need replacement. Sparse Wasm storage updates and more selective maintenance of derived results remain further work; these timings do not claim constant-time full writes.

## Reproduction

Baseline: `3e3b5d1`. Implementation: `9ac8bb7`. Both executables use OCaml 5.3.0+flambda in `ol-dev:wasmrt`. All timed runs and profiling went through `benchq`, with no concurrent builds or tests from this task. Docker used Linux CPU 3 and a 6 GiB limit; benchq reserved two Windows cores. This was a shared workstation, and the CPU namespaces differ, so these settings do not establish exclusive physical-core isolation.

The JSON includes the runner scripts and executable SHA-256 hashes. The baseline executable is the same verified snapshot used for the previous production report's after measurements. The instrumented runner was updated to include the production index-repair step; its measurements are identified separately.
