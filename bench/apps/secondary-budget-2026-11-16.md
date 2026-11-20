# The secondary index budget, 2026-11-16

The secondary index cache of the incremental interpreter admitted at most 65,536
indexed row references per evaluator (`OL_SECONDARY_INDEX_ROWS`), so a relation
of 100,000 rows never got its index: `join_good.ol`, which looks purchases up by
customer on every request, cost 2.3 us a lookup at 10,000 purchases and 778 us at
100,000 (ticket #236). The default is now **1,048,576** (2^20,
`runtime/lang/secondary_config.ml`). The core proves the same tick for every
budget, so this is a policy change only. The [JSON record](secondary-budget-2026-11-16.json)
has every launch, the per-position tick times and the commands.

## Why 2^20

An index refers to each row of its relation once and a relation has at most one,
so the indexes of a state with fewer rows than the budget always fit, and their
memory follows the state's: 24 bytes per indexed row when the column has few
distinct values, 72 when every value is distinct, against about 128 bytes for a
two-column fact alone and about 290 bytes per fact of the whole live heap in
`join_good.ol`. The budget only caps relations of more than about a million rows,
where an index would cost 24 to 72 MiB and take 0.1 to 0.5 s to build. Lower it
when many evaluators with large states share a machine, or when that one-time
pause matters more than the reads. The browser interpreter keeps 65,536.

## join-good, old and new budget

The same binary, launches alternating between `OL_SECONDARY_INDEX_ROWS=65536`
and the default, microseconds per tick (median over three launches of each
launch's whole-trace median; the per-position lookup ticks, `APPBENCH_TICK_US=1`,
are in the JSON); every timed output and the state were checked against the
reference evaluator and the native control.

| Purchases | 65,536 (old default) | 1,048,576 (new default) |
|---:|---:|---:|
| 1,000 | 2.13 | 2.16 |
| 10,000 | 2.27 | 2.29 |
| 100,000 | 778 | 2.38 |

At 100,000 purchases a lookup now costs 1.04x what it costs at 10,000 (the
ticket asked for under 2x). Single lookups at 100,000: 910-1,222 us with the old
budget, 2.1-3.1 us with the new one.

## Memory and promotion in join-good

`APPBENCH_CACHE_DIAGNOSTICS=1`, default budget, one launch each: the evaluator's
live heap with and without its secondary cache after two full major collections.

| Purchases | Indexed rows | Cache | Live heap without it | Promotion tick (tenth encounter) | First tick |
|---:|---:|---:|---:|---:|---:|
| 100,000 | 100,000 | 2.75 MiB | 30.9 MiB | 37 ms | 33 ms |
| 1,000,000 | 1,000,000 | 27.5 MiB | 307 MiB | 456 ms | 301 ms |

The purchase column indexed has 10,000 (100,000 purchases) and 100,000 (a
million) distinct customers: 28.8 bytes per row. Lookups cost 2.3 us at both
sizes once promoted.

## Construction and retention, `secondarymem`

`runtime/bench/secondarymem.exe ROWS DISTINCT BUDGET`, three fresh processes per
case (median shown): a two-column relation, the second column indexed.

| Rows | Distinct values | Budget | Indexed | Build | Allocated while building | Retained |
|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 4 | 2^20 | 100,000 | 8.2 ms | 22.9 MiB | 2.29 MiB |
| 100,000 | 1,000 | 2^20 | 100,000 | 28.2 ms | 55.0 MiB | 2.34 MiB |
| 100,000 | 100,000 | 2^20 | 100,000 | 46.0 ms | 97.8 MiB | 6.87 MiB |
| 100,000 | 100,000 | 65,536 | 0 (refused) | 0.3 ms | 616 bytes | 104 bytes |
| 1,000,000 | 4 | 2^20 | 1,000,000 | 85.4 ms | 229 MiB | 22.9 MiB |
| 1,000,000 | 1,000 | 2^20 | 1,000,000 | 285 ms | 549 MiB | 22.9 MiB |
| 1,000,000 | 1,000,000 | 2^20 | 1,000,000 | 533 ms | 1,127 MiB | 68.7 MiB |

Allocation while building is cumulative, not peak live memory; the relation's
own facts are 122 MiB at a million rows (128 bytes each).

## Setup

Source: `speed/joinorder` after `c3a4f06`, i5-13600KF, Docker Desktop (WSL2), the
container pinned to Linux CPU 3 with 6 GiB, through `benchq -Kind headless
-Cores 2`. The machine was shared with other agents' benchmarks and builds that
pin the same CPU, so absolute times carry that load; the old and new columns
alternated launch by launch.

```sh
export OL_DOCKER_FLAGS='--cpuset-cpus=3 --memory=6g --memory-swap=6g' APPBENCH_SCALES='10 100 1000' \
  APPBENCH_BACKENDS=incr APPBENCH_TIMEOUT=900 APPBENCH_TICK_US=1 APPBENCH_PROFILES=join-good
OL_SECONDARY_INDEX_ROWS=65536 benchq -Kind headless -Cores 2 -- bash bench/apps/docker.sh measure OUT-old-1
benchq -Kind headless -Cores 2 -- bash bench/apps/docker.sh measure OUT-new-1
# ... three of each, alternating; then
APPBENCH_SCALES='1000 10000' APPBENCH_CACHE_DIAGNOSTICS=1 benchq -Kind headless -Cores 2 -- bash bench/apps/docker.sh measure OUT-diag
# and secondarymem ROWS DISTINCT BUDGET for each case above, three processes each
```
