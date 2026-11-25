# Common application benchmarks

Five small OL applications, five programs for shapes real programs use
(aggregates, a newest-20 page, both in one program, join body order), twenty
retained-state traces, and independent handwritten OCaml controls. These complement the frozen [original suite](../README.md):
they ask whether a small request stays inexpensive when **unrelated state grows**.
The implementations and deterministic seed/trace generators are in
[appbench.ml](../../runtime/bench/appbench.ml).
The [initial measured baseline](baseline-2026-11-10.md) includes all three scales.
The [profiling investigation](investigation-2026-11-10.md) separates table
replacement/compaction from query work and tests reuse of recursive indexes.
The [production optimization results](production-2026-11-10.md) record the
proved implementation, before/after timings, and remaining regressions.
The [sparse-write results](sparse-writes-2026-11-10.md) measure production
first-key index repair, including allocation savings and remaining scans.
The [persistent-state results](persistent-state-2026-11-10.md) measure removal
of flat state copies, scan-aware list retention, stock scaling to 100,000 rows,
and a separate SQLite durable-server benchmark.
The [read-performance follow-up](read-performance-2026-11-10.md) compares all
three interpreter versions and measures filtering unrelated rows before
allocating their variable bindings.
The [secondary-index results](secondary-indexes-2026-11-11.md) measure automatic
equality indexes, including their retained heap, promotion cost and write behavior.
The [shapes record](shapes-2026-11-16.md) measures aggregates, a newest-20 page,
join body order and Friendzi at 1k/10k/100k rows on incr and Wasm.
The [Wasm strata-skipping record](wasm-skip-2026-11-16.md) and the
[equality-index record](wasm-eq-2026-11-19.md) measure the opt-in skip path
(`OL_WASM_SKIP=1`) and its proved equality indexes. Since 2026-11-20 the skip
path also puts rule bodies in a proved static order (`GirOrder.genwo`);
`wasm-skip-noord` runs the bodies as written.

Production now carries verified recursive-index memos in `ist_tick` and retains
unchanged Wasm replacement buffers. Table retention can be disabled for A/B runs
with `OL_WASM_RETAIN=0`; it is independent of `OL_WASM_FUSE`. This still computes
replacement rows and their deltas. The incremental interpreter now patches
first-key indexes for sparse writes to known keys, reusing unchanged tree
branches. Keyed tables now use those roots as their state, with row lists and
whole-state snapshots materialized on demand. Relations with unkeyed scans
also list their rows from the patched index when a rule first reads them
(until 2026-11-16 they kept a strict list, merged on every write: a one-row
write to ledger's line or feed's post then cost 1.2 ms and 6.2 ms at 100,000
rows, now 10 us and 4 us; #235, `IncrState.strict_rows`). Unkeyed
scans reject rows using an outer equality or constant before allocating their
variable bindings. Repeated nonrecursive equality reads of unchanged state can
automatically acquire a bounded secondary index. `OL_SECONDARY_INDEX_ROWS=0`
disables that cache; the default permits 1,048,576 indexed row references
across at most eight relations per evaluator (65,536 before 2026-11-16, which
dropped the index of a 100,000-row relation:
[secondary-budget-2026-11-16.md](secondary-budget-2026-11-16.md)). Since 2026-11-16 a write of at most 64
rows edits the index of the relation it changes instead of dropping it
(`theories/SecondaryPatch.v`), a one-sided integer guard right after an indexed
scan reads the bucket in that column's order (`theories/SecondaryOrder.v`), and
recursive strata run on retained per-relation first-key indexes
(`theories/RecIndex.v`); the same variable disables all three. On relation
ids, a next rule whose key a later literal binds reads that literal first and
looks the state row up by key (`theories/NextOrder.v`: sales'
`purchase(o, c, s, _), revised(o, a)` reads `revised`), a view or output rule
outside recursion reads its input and key lookups before a scan when that scans
less (`NextOrder.sord_rule`, since 2026-11-16: join-bad reads its request first
and costs what join-good does), and a written relation
whose list a sorted secondary table already holds is not normalized again
(`SecondaryTick.norm_known`). Larger writes,
composite and two-sided range scans outside the grid path, validation and
changed Wasm tables still have separate costs.

| App | Profiles | State at scale N | What it can expose |
| --- | --- | --- | --- |
| [Inbox](inbox.ol) | `inbox-read`, `inbox-change` | 32N notifications + 16N receipts | Secondary-key lookup, anti-joins, sparse read/unread changes |
| [Sales](sales.ol) | `sales-read`, `sales-change` | 40N purchases | Account grouping, repeated amounts, aggregate invalidation after one price changes |
| [Stock](stock.ol) | `stock-change` | 40N SKUs | Guarded keyed writes, unchanged-state cost, missing keys and insufficient stock |
| [Jobs](jobs.ol) | `jobs-idle`, `jobs-ready`, `jobs-backlog`, `jobs-claim` | 40N jobs + 8 leases | Deadline/range filtering, empty polling, anti-joins and claim/release changes |
| [Permissions](permissions.ol) | `acl-read`, `acl-revoke` | 14N facts | String-key recursive joins, cycles, explicit denies, revoke/restore invalidation |
| [Tally](tally.ol) | `tally-read`, `tally-change` | 100N lines + 10N closed | A global `count()` and `sum()` (collect of a tuple per solution, then a fold) after one line opens or closes |
| [Ledger](ledger.ol) | `ledger-read`, `ledger-change` | 100N lines, N accounts | `count`/`sum`/`min`/`max` per account kept for every account; one amount changes |
| [Feed](feed.ol) | `feed-read`, `feed-change` | 100N posts | A newest-20 page: `collect` of every post, then `enumerate` positions `20g..20g+19`; the newest post comes and goes |
| [Blog](blog.ol) | `blog-read`, `blog-change` | 100N posts, N authors | The feed's newest-20 page beside `count()` and `max()` per author over every post, in one program; the newest post comes and goes |
| [Join](join_good.ol) | `join-good`, `join-bad` | 10N customers, 100N purchases, 100 products | The same three-way join with the selective input literal first ([join_good](join_good.ol)) or last ([join_bad](join_bad.ol)) |

Default measured scales are 10 and 100. Add 1000 for 40,000 purchases/SKUs/jobs,
48,000 inbox facts, or 14,000 permission facts (and 100,000 rows in the
tally, ledger, feed, blog and join tables). N is a population multiplier,
not the number of rows returned. Reads visit the first, middle and last tenant
and a missing tenant. Permission IDs are strings on purpose: the current
two-integer-column reach shortcut does not cover this common shape.

## Traces and controls

`APPBENCH_CACHE_DIAGNOSTICS=1` adds per-tick cold/promotion observations and a
retained-memory measurement after timing. The latter collects the warmed
evaluator, drops only its secondary cache, then collects again and reports the
difference in live OCaml heap bytes. It is not RSS or transient peak memory.
Diagnostic runs warm through at least 32 ticks before timing and should be
reported separately from normal runs. Run them through `benchq` as usual.
`APPBENCH_PROFILE_INCR=1` reports whole-tick allocation; secondary-enabled
evaluators use the actual extracted tick, without the legacy phase breakdown.

- **Inbox reads:** 32 notifications per user, half already read, returning 16
  rows for an existing user. Changes mark notification 1 read, query, unmark,
  query again, then reject a missing notification.
- **Sales:** 40 orders per account, four statuses. Equal amounts on different
  orders count separately. Changes reprice order 0, read totals, restore its
  price, read again, then reject negative and missing-order updates.
- **Stock:** first/middle/last SKU each gets decrement, increment,
  insufficient-stock rejection, and zero adjustment; one missing SKU request
  ends the 13-tick trace. State starts at 100 units per SKU.
- **Jobs:** eight queues. Only the first 32 jobs are due at time 100; all other
  jobs have deadlines above 1,000,000. Idle polls use time 0, ready polls use
  1000, visiting queues 0, 1, 2, 7 and missing queue 8. Backlog polls advance
  the cutoff to include three quarters of all jobs at N=1000. Set
  `APPBENCH_JOBS_CUTOFF` to an integer to time a different cutoff on the same
  rows and queues in `jobs-backlog`. Set `APPBENCH_JOBS_SHUFFLE=1` to assign
  the same deadlines to different job IDs using a fixed seed. Claim/release affects
  job 1 with a poll after each change and a missing-job rejection.
- **Permissions:** four users and eight groups per tenant; a chain ends in a
  cycle back to group 3. Group 7 grants one document and user 1 is explicitly
  denied it. Reads include allowed, denied, wrong-document and unknown-user
  cases. Revocation removes the grant, checks denial, restores it, checks
  access, then checks the explicit deny still applies.
- **Tally:** every tenth line starts closed. Reads ask for the open count and
  total four times; changes close line 1, read, reopen it, read, then reject
  a missing line.
- **Ledger:** line `i` belongs to account `i mod N` (100 lines each). Reads
  visit the first, middle and last account and a missing one; changes set
  line 0 to a new maximum, read, restore it, read, then reject a negative and
  a missing-line update. The native control keeps totals and scans the
  account's 100 lines for min/max.
- **Feed:** post `p` has time `10p`. Reads fetch pages 0, 1, 2 and one past
  the end; changes publish a newer post, read page 0, retract it, read page
  0, then reject a second retraction and a duplicate publish. The native
  control is an ordered map read from the front.
- **Blog:** post `p` has time `10p` and author `p mod N` (100 posts each).
  Reads alternate pages 0, 1, 2 and one past the end with the post count and
  latest time of the first, middle and last author and a missing one; changes
  publish a newer post by author 0, read page 0, then author 0, retract it,
  read author 0, then page 0, then reject a second retraction and a duplicate
  publish. The native control keeps the feed's ordered map and a set of times
  per author.
- **Join:** purchase `o` belongs to customer `o mod 10N` and product
  `7o mod 100`. Reads visit the first, middle and last customer and a missing
  one (10 rows each). The two programs differ only in their body order.

Every trace restores its exact initial state. Every tick has a new request ID.
There is no increasing-state POST loop and no repeated identical input that
lets the incremental path skip a request. Each tick contains one command, so
the checked input-key contracts of stock and sales hold by construction.

The native controls use per-user buckets, maintained account totals, a stock
array, deadline-ordered queue lists, and hash-based graph traversal. They
materialize the same output facts and include the common input construction
and output comparison. They are **algorithmic targets**, not equivalent
general-purpose databases: they omit OL's generic state validation, persistent
representation and delta construction. Ratios to them measure room for
improvement, not a language-only speed difference. No handwritten SQL/Rust,
HTTP, disk persistence, rendering or concurrent clients are included.

## Build, check, measure

From the repository root, using the existing `ol-dev:wasmrt` image:

```sh
# Build and tests run directly, outside benchq.
bash scripts/wasmrt.sh 'cd runtime && dune build -j2 bench/appbench.exe bin/ol.exe'
bash bench/apps/docker.sh check scratch/appbench/check-1

# All timed runs on the shared workstation go through benchq.
# Set CPU affinity appropriate to your Docker host; this is the recorded setup.
export OL_DOCKER_FLAGS='--cpuset-cpus=3 --memory=6g --memory-swap=6g'
benchq -Kind headless -Cores 2 -Name common-apps -- \
  bash bench/apps/docker.sh measure scratch/appbench/run-1

# A larger or narrower follow-up (use a fresh output directory each time).
export APPBENCH_SCALES='10 100 1000'
export APPBENCH_PROFILES='sales-read sales-change stock-change'
benchq -Kind headless -Cores 2 -Name app-scaling -- \
  bash bench/apps/docker.sh measure scratch/appbench/run-2
```

`check` freshly proves all five fixtures with `ol check --strict --fresh`, then
checks all profiles at N=3 without timing. The matrix defaults to `native incr
wasm wasm-rc`; override `APPBENCH_BACKENDS` to include `ref` (the full reference
evaluator). `wasm` sets `OL_WASM_FUSE=1` and disables reach caching; `wasm-rc`
sets `OL_WASM_FUSE=rc OL_WASM_REACH_CACHE=1`, an experimental backend setting.
`wasm-proved` sets `OL_WASM_LIB=proved OL_WASM_FUSE=0`: the module of
`GirWasmEntry.wasm_compile` that `GirWasmEndToEnd`'s theorems cover; it refuses
programs with a pure copy rule (a `keep` with no update or delete, as in tally
and join). Each case runs in a fresh process. No Wasm variant silently falls back.
`APPBENCH_TICK_US=1` also times each trace position on its own after the
batches (median of 11 cycles, outputs checked) and prints `APPBENCH_TICKS`, to
separate a one-row-change tick from the reads around it.

For a local Linux toolchain, replace the Docker adapter with `bash
bench/apps/run.sh`. `APPBENCH_EXE` and `APPBENCH_OL` can override the two local
binaries. `APPBENCH_TIMEOUT` defaults to 180 seconds **per case**, including
its preflight. All matrices continue after a refused/failed/timed-out case,
record it without a timing, and return a failing exit code.

The new output directory contains raw per-case logs, `manifest.tsv`,
`environment.txt` (CPU, affinity, toolchain, revision when available, flags,
source and binary hashes), `results.json`, and `summary.md`. Generated runs
belong under ignored `scratch/`. Keep curated measurements with their
environment and hashes when publishing a comparison.

## Validation and timing boundary

Before timing, every step of **two complete cycles** is compared against both
the full reference evaluator and the independent native implementation:
outputs, complete next state, and incremental/Wasm additions and deletions.
The harness then warms another cycle, checks every timed output, and checks
the final state. Wasm registration and native carried tables are required;
unsupported compilation, bailouts, traps and mismatches cannot become fast
successful results. Compilation inside the measurement process skips proof
search; run the separate strict check first.

`appbench --check-index-cache` exercises the production memo through inserts,
deletes, cycles, same-size graph replacements, empty graphs and restores. The
older `APPBENCH_REUSE_RECURSIVE_INDEX=1` option remains a diagnostic prototype;
normal incremental benchmarks call the proved `ist_tick` directly. The phase
profiler without that option follows the production memo path. For relocated
binary snapshots, set `OL_STD=/work/std` in Docker (or the checkout's `std`
directory locally) so both snapshots resolve the same standard modules.

Times cover carried **full evaluator ticks**, input construction and exact
output comparisons. They exclude source compilation, Wasmtime compilation,
initial loading/index construction, reference preflight and full-state dumps.
The native control does its own mutable update rather than constructing an OL
delta. Calibration doubles batches of entire traces until at least 20ms;
11 samples give median/minimum microseconds per tick (3 samples if one trace
takes over 0.5s). Allocation and GC during ticks are included.

These are medians of **trace-average batches**, not individual request medians
or p95/p99 latency. Read traces include misses; mutation traces mix writes,
reads and rejections. Compare the same profile and scale across backends.
Use separate latency instrumentation before drawing tail-latency conclusions.

For triage, a useful provisional goal is below 1ms of core CPU per small
request at N=1000, with little growth as unrelated rows are added. This is a
performance target for these fixtures, not a production SLA or a CI timing
assertion. A 10x population increase causing roughly 10x tick time is worth
investigating even while absolute latency is still small. Very fast native
controls can make ratios look enormous; consider absolute time and scaling
together. The suite covers one pagination shape (feed) but not yet broad fan-out, deep graphs,
skewed/hot tenants, cold starts or memory ceilings.
