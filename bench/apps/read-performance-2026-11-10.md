# Read performance after persistent state, 2026-11-10

The interpreter now checks an outer equality or constant before allocating variable bindings for an unkeyed scan candidate. An inbox query can reject another user's notification before constructing the notification's bound variables. Survivors still go through the complete original matcher. The row lookup compares directly, without allocating an optional result for every rejected row.

This follows the [persistent-state change](persistent-state-2026-11-10.md). It adds no persistent index, no cached query result and no storage writes. The [measurement record](read-performance-2026-11-10.json) includes every final run, phase profiles, executable/source hashes, validation logs and runner scripts.

## Three-version comparison

Incremental evaluator at N=1000, **microseconds per tick**. N=1000 includes 48,000 inbox facts, 40,000 purchases/SKUs, 40,008 job/lease facts or 14,000 permission facts. Each cell is the median of three independently launched run medians. Within each profile, version order rotates across rounds; each run measures 11 samples of full trace batch averages.

| Profile | Before persistent state | Persistent state | With read guard | Speedup vs persistent state |
| --- | ---: | ---: | ---: | ---: |
| inbox-read | 348.22 | 428.31 | 258.05 | 1.66x |
| inbox-change | 693.08 | 172.24 | 112.25 | 1.53x |
| sales-read | 425.09 | 559.06 | 335.34 | 1.67x |
| sales-change | 584.48 | 642.93 | 563.90 | 1.14x |
| stock-change | 1,485.15 | 2.16 | 2.26 | 0.96x |
| jobs-idle | 527.57 | 606.50 | 434.00 | 1.40x |
| jobs-ready | 491.67 | 609.00 | 436.20 | 1.40x |
| jobs-claim | 969.98 | 252.97 | 194.43 | 1.30x |
| acl-read | 1,083.54 | 1,042.05 | 1,076.50 | 0.97x |
| acl-revoke | 1,208.70 | 1,151.40 | 1,158.06 | 0.99x |

Inbox and sales reads take about 40% less time than the persistent-state version, and are also faster than the older baseline. Stock updates retain their large earlier gain, although this matrix moves from 2.16 to 2.26 microseconds. ACL medians are 0.6–3.3% slower. These smaller movements are inconclusive on this shared workstation: individual run medians are retained in the JSON, including an inbox-read control run at 740 microseconds versus 426–428 in the other two rounds.

These traces include queries, successful changes, rejected commands and restoration writes. They are not p95 latencies or pure successful-write latencies. They exclude HTTP and SQLite persistence. All **120 measured cases** passed (90 in the large matrix and 30 small-state checks): full state, outputs and deltas were checked against the reference evaluator and native OCaml control before timing; every timed output and each final state were checked. The older baseline is included to make the retained write gains and any remaining read differences visible.

A separate N=1 check exercises small tables, where most rows can match the requested account. These are single-run medians of 11 batch samples, without the repeated launches of the large matrix; small differences are less conclusive.

| Profile | Before persistent state | Persistent state | With read guard |
| --- | ---: | ---: | ---: |
| inbox-read | 2.61 | 2.72 | 2.69 |
| inbox-change | 3.29 | 3.23 | 3.33 |
| sales-read | 4.28 | 5.03 | 4.42 |
| sales-change | 4.77 | 5.24 | 5.32 |
| stock-change | 2.35 | 2.17 | 2.16 |
| jobs-idle | 1.21 | 1.46 | 1.23 |
| jobs-ready | 1.58 | 1.80 | 1.69 |
| jobs-claim | 2.11 | 2.19 | 2.21 |
| acl-read | 6.04 | 6.05 | 6.13 |
| acl-revoke | 5.83 | 6.07 | 6.23 |

## Allocation evidence

Separately instrumented runs report bytes allocated per whole tick. Nested phase times overlap, so profiled timing is not substituted for the table above.

| Profile | Persistent state | With read guard | Reduction |
| --- | ---: | ---: | ---: |
| inbox-read | 3,349,870 | 24,726 | 99.3% |
| sales-read | 4,224,986 | 68,466 | 98.4% |
| sales-change | 5,377,231 | 3,992,071 | 25.8% |
| stock-change | 18,649 | 18,649 | 0.0% |

The first constant or outer-slot equality is prepared once per scan. Most unrelated rows are then rejected without allocating bindings or temporary lookup results. The interpreter selects the original executor when a rule has no useful scan guard, and existing range-grid execution is retained. Matching rows still pay for the original check as well as the guard, so a small or unselective relation may see little benefit.

## Why this need not be a read/write tradeoff

The prior change removed full-state copying from keyed writes. The initial version shifted row materialization onto scans; retaining strict lists for relations with scans removed the largest regression. Ordinary column matching still did unnecessary work for rejected rows. This follow-up removes that work while keeping the persistent table roots.

This experiment does not isolate every compiler or memory-layout contribution to the previous read regression, and it does not establish a universal performance guarantee. It demonstrates a concrete way to reduce scan work without adding an index to maintain. Unguarded workloads have the same evaluation algorithm; small timing differences should be treated cautiously on this shared workstation.

Full scans remain linear in relation size. Secondary indexes could avoid visiting unrelated rows entirely, at the cost of memory and sparse index maintenance on writes. That is a different design choice from accepting slower generic scans. Join ordering and incremental aggregates remain additional opportunities. The existing SQLite commit-before-effect boundary and persistence policy are unchanged; the end-to-end validation costs documented in the previous report remain separate.

## Proof and validation

[ReadPlan.v](../../theories/ReadPlan.v) proves that the guard is necessary for every successful original column match, even when preceding columns introduce variables or compare repeated local variables. It then proves **exact list equality** with the original executor, preserving duplicates, order, malformed-row behavior and missing-slot failures. [GridPlan.v](../../theories/GridPlan.v) uses the proved executor when no range grid is selected. No new axiom or extraction realization was added, and the existing cost-bounded sandbox executor is unchanged.

Validation passed: the full 253-source Rocq project; eight closed proof audits including the guard, grid executor, incremental tick and carried/server tick theorems; runtime `dune @check`; 20,000 randomized guard/nested-plan cases and targeted repeated-variable, duplicate-row and indexed-dispatch checks; persistent-state weak-reference/snapshot tests; real SQLite COMMIT-failure and process-recovery tests; sparse-index, recursive memo, 2,557 incremental application ticks, grid and carried/stateful/reach Wasm regressions; fresh strict checks for all five benchmark fixtures and 40 cross-backend application checks.

The raw validation log also retains an initial runner error: directly launched Wasm tests lacked their dune actions' required environment. Those tests passed after applying the documented settings; no runtime change was needed. Wasm checks establish compatibility, not a Wasm performance gain from this interpreter change.

## Reproduction

Before persistent state: `9ac8bb7`. Persistent state: `c69fe98` (implementation `6e213ff`). Read guard: `ad40c2f`. All executables use OCaml 5.3.0+flambda in `ol-dev:wasmrt`. Measurements and profiling ran through `benchq`, reserving two Windows cores, with Docker pinned to Linux CPU 3 and limited to 6 GiB. No build or test from this task overlapped the measurements. The machine is shared and CPU namespaces differ, so these settings do not provide exclusive physical-core isolation. The implementation and measurements were isolated from concurrent platform work in a separate checkout.
