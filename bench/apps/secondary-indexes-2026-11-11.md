# Bounded secondary indexes, 2026-11-11

Repeated account/user lookups now acquire secondary equality indexes automatically
in the incremental interpreter. At N=1000, warmed inbox reads improve **56.1x**
and sales reads **58.6x** over `cf1c87e`. The extra retained heap is **0.78 MiB**
for 32,000 notifications and **0.96 MiB** for 40,000 purchases. Memory and
construction costs are real: 65,536 distinct keys retain **4.50 MiB**, and that
index takes about **35 ms** to build in the separate cardinality experiment.

Use automatic admission with a bounded default, plus a deployment override.
Programmers need not annotate each lookup. `OL_SECONDARY_INDEX_ROWS=0` disables
the cache; a positive integer changes the server's row budget. This is not a
strict byte or RSS limit. The [measurement record](secondary-indexes-2026-11-11.json)
contains individual runs, diagnostics, validation logs, hashes and runner scripts.

## Warm application performance

Incremental evaluator at N=1000, **microseconds per tick**. Each cell is the median
of three independently launched run medians; each launch takes 11 samples of
whole-trace batch averages. Version order rotates within each profile across
rounds. The baseline executable is frozen from `cf1c87e`; the new implementation
is `22f2b97`. The off and auto columns use the same new executable.

| Profile | Before | New, indexes off | New, automatic | Speedup vs before |
| --- | ---: | ---: | ---: | ---: |
| inbox-read | 258.50 | 282.00 | 4.61 | 56.1x |
| inbox-change | 112.46 | 115.09 | 4.00 | 28.1x |
| sales-read | 340.09 | 362.99 | 5.80 | 58.6x |
| sales-change | 534.62 | 556.54 | 545.84 | 0.98x |
| stock-change | 2.25 | 2.25 | 2.23 | 1.01x |
| jobs-idle | 426.45 | 447.76 | 121.47 | 3.5x |
| jobs-ready | 439.67 | 451.46 | 121.86 | 3.6x |
| jobs-claim | 195.03 | 199.51 | 62.90 | 3.1x |
| acl-read | 1028.17 | 1034.29 | 1042.62 | 0.99x |
| acl-revoke | 1033.65 | 1074.85 | 1035.80 | 1.00x |

N=1000 means 48,000 inbox facts, 40,000 purchases/SKUs, 40,008 job/lease facts,
or 14,000 permission facts. These are warm evaluator costs, excluding HTTP,
SQLite and index construction. Traces include successful changes, rejected
commands, reads and restoration writes; they are not pure-write costs or p95
request latencies. This experiment does not change the generated Wasm executor
and does not make a new Rust comparison.

Inbox updates change receipts, so the notification index survives. Sales price
updates change purchases, invalidating that index before it can repay repeated
rebuilds; this changing trace never promotes it. Jobs retain a queue equality
index, but still inspect the queue's rows for deadlines. ACL recursion gains
nothing from this initial nonrecursive implementation. Stock uses its existing
first-key index and does not enter the secondary path.

Sales-change is 2.1% slower than the frozen baseline, and ACL-read is 1.4% slower;
there is no universal speedup. The off control is itself about 9% slower on
inbox-read and 7% on sales-read. This experiment does not isolate compiler layout
from added runtime overhead or shared-machine variation. Both controls and all
individual runs are retained rather than assuming that disabling the feature
reproduces the old executable's performance.

## Memory and promotion cost

The application diagnostic collects the same warmed evaluator before and after
dropping only its secondary cache. Existing state rows remain alive. The
difference is live OCaml heap attributable to the cache, not total RSS, allocator
capacity or a peak-memory measurement. Bucket cells and AVL nodes are new;
row facts, values and their strings are shared.

| Indexed relation | Rows | Distinct values | Extra live bytes | Extra MiB | Observed promotion tick |
| --- | ---: | ---: | ---: | ---: | ---: |
| Notification owner | 32,000 | 1,000 | 816,128 | 0.78 | 8.12 ms |
| Purchase account | 40,000 | 1,000 | 1,008,128 | 0.96 | 11.38 ms |
| Job queue | 40,000 | 8 | 960,512 | 0.92 | 5.89 ms |

Promotion times are individual diagnostic observations of the entire tick, not
isolated build medians. All three promote on application tick 10: the initial
cold tick uses the existing initialization path, followed by nine encounters
with unchanged rows. The much larger first cold tick and every subsequent
observation are recorded separately. Timing the warm loop alone would hide this
one-time cost. These examples suggest roughly tens of subsequent reads to repay
construction; the exact break-even point depends on the query and write pattern.

At N=10/100, the inbox index retains 8,288/81,728 bytes and the sales index
10,208/100,928 bytes. Tiny or budget-rejected tables retain only an 80-byte
candidate entry in these examples. With a 16,000-row budget, the 32,000-row inbox
table is declined. Sales-change also retains only an 80-byte waiting entry.
Stock and both ACL profiles retain no secondary entries.

The separate `secondarymem` experiment fills the default row budget while
varying cardinality. It uses three fresh processes per case and reports median
construction time. Two full major collections and function boundaries prevent
recently marked objects or stale stack roots from distorting the retention
measurement. Admission is checked in every invocation.

| Rows | Distinct values | Indexed rows | Retained MiB | Build median | Cumulative build allocation |
| --- | ---: | ---: | ---: | ---: | ---: |
| 65,536 | 3 | 0 | 0.00008 | 7.30 ms | 14.50 MiB |
| 65,536 | 4 | 65,536 | 1.50 | 6.61 ms | 14.50 MiB |
| 65,536 | 1,024 | 65,536 | 1.55 | 21.68 ms | 35.66 MiB |
| 65,536 | 65,536 | 65,536 | 4.50 | 34.92 ms | 61.50 MiB |
| 65,537 | 65,537 | 0 | 0.00008 | 0.62 ms | 592 bytes |
| 65,536, budget zero | 65,536 | 0 | 0 | below useful timer resolution | 160 bytes |

Allocation is cumulative bytes allocated during construction, **not peak live
memory**. A row budget cannot cap transient allocation or process RSS. The
three-value case builds once before discovering insufficient cardinality and
discarding the index; it then declines further attempts until the table changes.
Earlier unsuccessful standalone retention measurements are explicitly excluded
in the JSON; only `cardinality-measured/results.log` supplies this table.

## Admission and invalidation

- Only equality-guarded, unkeyed positive scans of state relations in
  nonrecursive strata qualify. Existing first-key/composite-prefix and range-grid
  paths retain their behavior.
- A relation must have at least 128 rows. Its first eligible column is considered;
  other columns use the existing scan path. After nine encounters with identical
  rows, it builds only if the remaining row budget fits the entire relation.
- Retention requires at least four distinct indexed values. This is a simple
  heuristic, not a measured benefit estimator. At most one indexed column per
  relation and eight relation entries are retained; total indexed row references
  default to 65,536 per evaluator.
- A state change evicts caches for the changed relations. Restore clears the
  cache. Equal immutable row lists can reuse their table; physical identity
  makes the normal unchanged case cheap, with structural equality as a fallback.
- Tables declined for budget or cardinality do not retry until their rows
  change. Eviction can remove old candidates to admit other relations. There is
  no incremental maintenance of a secondary index after writes in this version.
- Separate evaluators and retained snapshots can each keep caches. Server
  configuration accepts a nonnegative integer budget; the browser interpreter
  uses the default. The sandbox's cost-bounded path does not enable this cache.

The memory cost is modest for the measured account buckets, but is not negligible
for many live evaluators or mostly unique keys. Keep the automatic bounded
default for ordinary applications. Lower or disable the budget when memory or
promotion latency matters more than warm lookup speed. Per-query hints can wait
until workloads demonstrate a need to override the planner's choice.

## Small tables

N=1, microseconds per tick; single launches with 11 batch samples. These tables
are below the promotion threshold. Admission bookkeeping still adds overhead:
jobs-idle moves from 1.19 to 1.42 microseconds, about 19%, although the absolute
change is only 0.23 microseconds.

| Profile | Before | New, indexes off | New, automatic |
| --- | ---: | ---: | ---: |
| inbox-read | 2.639 | 2.564 | 2.813 |
| inbox-change | 3.157 | 3.146 | 3.297 |
| sales-read | 4.337 | 4.229 | 4.438 |
| sales-change | 4.649 | 4.527 | 4.827 |
| stock-change | 2.081 | 2.060 | 2.040 |
| jobs-idle | 1.190 | 1.214 | 1.417 |
| jobs-ready | 1.621 | 1.636 | 1.833 |
| jobs-claim | 2.186 | 2.233 | 2.383 |
| acl-read | 6.042 | 6.203 | 6.053 |
| acl-revoke | 6.108 | 6.178 | 6.164 |

The JSON also retains diagnostic allocation profiles. Disabled evaluators use
the existing nested phase instrumentation, while secondary-enabled evaluators
measure the actual extracted tick as a whole. Those allocation differences
include different instrumentation overhead and are not used to claim production
allocation savings.

## Proof, validation and durability

[SecondaryIndex.v](../../theories/SecondaryIndex.v) proves exact bucket lookup
and executor list equality: order, duplicates, malformed rows and missing outer
slots preserve their behavior. The table record carries its lookup proof; cache
metadata is checked against the table before use. Cache acquisition/preparation
preserves the retained-row accounting and eight-entry limit.
[SecondaryTick.v](../../theories/SecondaryTick.v) proves the new tick agrees with
the existing evaluator and retains the recursive memo invariant. The existing
incremental, carried and generated-server tick theorems still close.

The extraction adds a trusted shortcut: physically identical immutable row
lists are equal, otherwise use the extracted structural equality. The tests
compare this realization on shared, copied, changed and malformed data. No new
Rocq axiom is added. This qualification matters: the Gallina proof does not itself
prove OCaml physical equality.

Passed: the full 255-source Rocq project; nine closed proof audits; runtime
`dune @check`; 8,000 randomized bucket/identity/nested-plan cases plus admission,
reuse, eviction, updates, deletes, same-size replacements, duplicate inputs,
misses, restores, forks, fuel failure and rejected-key candidates; existing
read-plan, persistent-state, sparse-index, recursive-memo, incremental agreement
and grid regressions; real SQLite COMMIT-failure and restart tests; carried,
proved-stateful and reach Wasm checks; fresh strict checks for all five app
fixtures and 40 cross-backend checks. All 120 normal measured cases passed their
reference/native output, state and delta preflights, timed output checks and final
state checks. The 49 application diagnostics and 18 final cardinality cases also
completed successfully.

Indexes are derived in-memory caches. SQLite writes, group-commit policy and
commit-before-effects ordering are unchanged. This work does not add a PostgreSQL
adapter or change the durability contract. Read gains here should not be quoted
as end-to-end durable-server gains.

## Reproduction

Use OCaml 5.3.0+flambda in `ol-dev:wasmrt`. Build and test outside `benchq`;
queue every timing or profiler through it. The recorded setup reserves two
Windows cores, pins Docker to Linux CPU 3 and limits it to 6 GiB. No build or test
from this task overlaps timings. The workstation is shared, and Windows/Linux
CPU namespaces differ, so these settings are not exclusive physical isolation.
Implementation and measurements used a separate checkout from concurrent
platform work.

```sh
bash build.sh -j4
bash scripts/wasmrt.sh 'cd runtime && dune build -j2 @check bench/appbench.exe bench/secondarymem.exe test/secondary_index.exe'
bash scripts/wasmrt.sh 'runtime/_build/default/test/secondary_index.exe'

export OL_DOCKER_FLAGS='--cpuset-cpus=3 --memory=6g --memory-swap=6g'
benchq -Kind headless -Cores 2 -- bash scripts/wasmrt.sh \
  'OL_STD=/work/std OL_SECONDARY_INDEX_ROWS=65536 runtime/_build/default/bench/appbench.exe incr inbox-read 1000'
benchq -Kind headless -Cores 2 -- bash scripts/wasmrt.sh \
  'OL_STD=/work/std APPBENCH_CACHE_DIAGNOSTICS=1 runtime/_build/default/bench/appbench.exe incr sales-read 1000'
benchq -Kind headless -Cores 2 -- bash scripts/wasmrt.sh \
  'runtime/_build/default/bench/secondarymem.exe 65536 65536 65536'
```
