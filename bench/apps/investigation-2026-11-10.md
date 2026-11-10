# Common apps: profiling investigation, 2026-11-10

The biggest costs are rebuilding state and indexes. The permission graph walk
itself is small, and most of the slow Wasm sales tick is unrelated to computing
totals. A benchmark-only prototype reusing recursive indexes improves the
permission traces by roughly **6–7x**. This investigation does not enable that
prototype in the production evaluator or change runtime defaults.

[All 26 diagnostic probes](investigation-2026-11-10.json) include commands,
source/binary hashes, full tick metrics, allocation counts and phase output.
They use N=1000 and the same fixtures as the [initial baseline](baseline-2026-11-10.md).
The diagnostic source with no mutation rules is an explicit ablation, not a
replacement for the complete sales app.

## Wasm: unchanged state is still rebuilt

`OL_WASM_PROF=2` separates the module call from the host boundary. These are
**mean microseconds per step**, including preflight/warmup, rather than the
batch medians in the baseline:

| Profile | Wasm step call | Reclaim check/compaction | Other measured boundary work |
| --- | ---: | ---: | ---: |
| sales-read | 1,329.95 | 1,942.03 | 3.30 |
| stock-change | 885.91 | 1,139.99 | 2.69 |
| acl-read | 82.36 | 13.29 | 0.67 |

In separate counter runs, sales incurred 28 compactions in 112 steps and
stock 48 in 195 steps: approximately one every four ticks. A sales compaction
took about 8.7ms; stock about 4.5ms. The host dumps state into OCaml values,
clears the instance, and encodes/loads it again.

This follows the current generator's structure. In
[`cgh_next`](../../theories/GirGen.v), an unconditional copy rule uses the
carried table with in-place insertion. A conditional keep/update instead
materializes the complete next table and computes additions/deletions with two
whole-table differences. The carried Wasm epilogue in
[`GirWasm.v`](../../theories/GirWasm.v) retains the replacement array in the
carried region. Repeated replacements drive the compactions in
[`girwasm.ml`](../../runtime/wasmrt/girwasm.ml).

The instruction-count probe corroborates this: the sales next-table definition
accounts for about 40% of estimated Wasm instructions; row differences about
18%, row sorting about 14%, and searches used while retaining rows about 15%.
These are instruction estimates, not percentages of CPU time; host work is
outside those counters. The profiler previously assigned slots using the
unfused program while executing fused code. That diagnostic mapping is fixed
as part of this investigation.

Two experiments isolate the cost:

| Experiment | Sales read | Stock change | Interpretation |
| --- | ---: | ---: | --- |
| Normal compaction, counter probe | 3.58ms | 1.85ms | Complete applications |
| 64MiB reclaim threshold | 1.59ms | 0.79ms | Fewer compactions, higher memory use; same application behavior |
| Sales source with only reads and unconditional keep | 0.118ms | — | Same seeded orders and read outputs; mutation support removed |

The read-only probe has zero compactions. This makes avoiding unnecessary state
replacement the first Wasm target. Simply raising the threshold leaves the
reconstruction/diff work intact and allows more memory growth; 64MiB is a
carried-region threshold, **not a total-memory cap**. It is not promoted as a
new default. The larger threshold also spreads expensive pauses across fewer
ticks; these averages do not establish tail-latency improvement.

## Incremental: reuse is lost at two boundaries

The instrumented CId path in
[`appincrprof.ml`](../../runtime/bench/appincrprof.ml) copies the control flow
of `ist_tick`, `irun`, `istratum` and `saturate_x`, with phase timers and allocation
counts. The harness checks its outputs, state and deltas against the reference
evaluator before measuring. Nested phases overlap and include instrumentation
overhead; their values must not all be added together.

- **Permission reads:** rebuilding the recursive stratum's indexes takes about
  2.47ms of a 3.01ms mean profiled tick, allocating 6.91MB. The fixed-point rounds
  take only 7.2us. `istratum` flattens the relevant relations, then `saturate_x`
  calls `build_index` afresh, including the unchanged membership/parent data.
- **Stock changes:** indexing takes about 3.52ms of a 4.90ms mean tick and
  allocates 8.57MB. In [`IdMap.v`](../../theories/IdMap.v), `next_one_i` gives a
  changed relation a new fact list and an absent index (`None`); the following
  tick's `iindex` builds it again. Even one-row changes trigger this cycle.
  Applying the delta to the sorted state list also walks/copies a prefix.
- **Sales reads:** evaluating the `amounts` rule consumes about 400us and
  allocates 4.20MB, despite selecting only 40 purchases. The account is the
  second column, whereas purchase ID is first. The measured rule's index phase
  does almost nothing. This is a secondary lookup/row-selection target as well
  as a grouping workload; the current measurements do not attribute every
  allocation inside that rule to a particular function.

## Index reuse prototype

`APPBENCH_PROFILE_INCR=1 APPBENCH_REUSE_RECURSIVE_INDEX=1` selects a prototype
inside the benchmark profiler. It builds the recursive stratum's index from
the carried per-relation entries, then preserves those entries for later
ticks. Changed relations still receive fresh entries from the core's normal
state update path. It does **not** memoize the permission decision or closure.

The A/B order was reversed for the second round. Both variants have the same
phase instrumentation; entries below are median microseconds per tick:

| Profile | Normal, round 1 | Reuse, round 1 | Normal, round 2 | Reuse, round 2 |
| --- | ---: | ---: | ---: | ---: |
| acl-read | 3,002.17 | 457.70 | 3,124.42 | 513.67 |
| acl-revoke | 3,333.09 | 469.08 | 3,027.70 | 523.42 |

For the first read round, reuse costs 2.1us and about 3KB per tick. Total
profiled allocations fall from about 7.53MB to 0.62MB per read tick. Remaining
time largely goes into flattening, normalization/sortedness checks and
partitioning the recursive database. Those are subsequent targets; caching
whole reach results would be a separate optimization.

Validation covers all ten application traces at N=3 and N=1000 with the
instrumented path, both with and without reuse. An additional **60 graph-edit
ticks** compare outputs, complete state and deltas with `C.tick`: inserts,
deletes, duplicate inserts, same-size edge replacement, cycles, an empty graph,
and restoration. Every diagnostic probe also passed its normal preflight and
timed output checks. These tests support the experiment; the prototype has
**no new equivalence proof and is not production code**.

## Implementation priorities

1. Add a proved no-change path for conditional state retention in generated
   carried code, then compile small keyed updates as deltas rather than complete
   replacement tables. This attacks both Wasm reconstruction and compaction.
2. Preserve the recursive evaluator's reusable relation indexes, with an
   equivalence proof against the current `build_index` path. The prototype
   supplies evidence that this is worthwhile before adding result memoization.
3. Maintain indexes across sparse state deltas rather than invalidating the
   entire relation index. Also avoid eager indexing for inactive rules.
4. Improve secondary-column lookup for the account-filtered aggregate. Recheck
   the original fixtures after each change so workload simplification does not
   masquerade as a compiler speedup.

## Reproduce

Build as in the [suite README](README.md). Tests run outside the benchmark queue:

```sh
bash scripts/wasmrt.sh 'APPBENCH_PROFILE_INCR=1 APPBENCH_REUSE_RECURSIVE_INDEX=1 runtime/_build/default/bench/appbench.exe --check-index-cache'
bash scripts/wasmrt.sh 'runtime/_build/default/bin/ol.exe check bench/apps/probes/sales-readonly.ol --strict --fresh'
```

Run the recorded probe sequence through the queue:

```sh
export OL_DOCKER_FLAGS='--cpuset-cpus=3 --memory=6g --memory-swap=6g'
benchq -Kind headless -Cores 2 -Name app-profiles -- \
  bash bench/apps/docker.sh profile scratch/appbench/profiles-1 1000
```

[`profile.sh`](profile.sh) preserves commands, environment, hashes and raw logs
in a new directory. On a local Linux toolchain, invoke it directly through
`benchq`. `APPBENCH_LOOP_SECONDS` extends the warm loop for external/instruction
profilers; `APPBENCH_SOURCE` selects the explicitly labelled diagnostic source.
Normal `appbench` runs continue to use the extracted evaluator and original app.

The recorded run began at 19:16:55 UTC and completed in 31 seconds on the same
CPU/container setup as the baseline. No concurrent builds/tests were launched
by this task. Other host activity was unmeasured, and the sales-change counter
run was noticeably noisier than its phase run; retain the raw data rather than
treating that variation as a new regression. Compilation, loading and
preflight are excluded from the harness's batch timings, while Wasm's at-exit
aggregate counters include preflight/warmup. The cache comparison is two
interleaved rounds, not a tail-latency or production capacity study.
