# A proved WebAssembly backend for GIR

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

## Compiled incremental maintenance (design, 2026-11-20, branch `speed/wasmivm`)

**Why.** Wasm is OL's portable target, and the compiled tick should cost no
more than the incremental interpreter's (`incr`, `IncrState.ist_tick`). The
skip path (`GirIndex.genwx`, `OL_WASM_SKIP=1`) is already at or under incr
on ticks that change nothing and on reads that an equality index serves.
After a write it is not. incr keeps structures between ticks and patches
them from the state's delta (`ist_tick` runs `repair_maps`, `spatch`,
`tk_patch` and `apatch` on `(adds, dels)`), so its cost follows the change.
genw keeps only whole tables and one flag per relation: it recomputes a
changed stratum in full, rebuilds a changed state table by a whole-table
merge, and lets the host reclaim (dump, then load) once the garbage piles
up. This section measures the gap, attributes it, and lays out the
generator that closes it. Step 1 (static body order) is proved and on the
skip path since 2026-11-20 (`GirOrder.genwo`, branch `speed/genwo`); the
rest is not proved yet. Since 2026-11-24 (branch `speed/runproved`, #295)
the skip path runs the proved composition's module whenever that compiles
the program, and falls back, saying why, when it does not ("The skip path
runs the proved composition's module", below). Since 2026-11-24 (branch
`speed/hostglue`, #149) the host's side of that module is proved too
(`GirWasmHostGlue`: clear, reset, the images written, reclaims at any
threshold, an instance's whole life of loads and runs), a reload after a
trap goes to a new instance, and `OL_WASM_SKIP=proved` runs the proved
module only, ticking on the interpreter elsewhere ("The skip path's host
glue, proved", below).

### Friendzi compiler and host measurements (2026-11-25)

The symbol-enabled skip generator can now start a join with rows derived
from the current input. For example, a request for one player can bind
the key before the rule reads the player table. `SymbolsGir.gens_input_tick_spec`
proves that the reordered GIR tick gives the original program's outputs
and state changes. The host checks that the generated module has the
relation slots the server expects before selecting it.

The server also maintains a first-column index for each relation with a
declared key starting at column zero. A compiled write updates the affected
buckets, and uniqueness checks for a composite key compare the remaining
columns within that bucket. A full snapshot reads the current relation
tables on demand. A tick with an empty delta shares the old snapshot.
`GirServer.ist_after_keys_spec` proves that the resulting state equals
applying the delta to the previous state.

On the first lobby's eighth join, the `at` relation grew from 81 rows
in the 10-lobby run to 401 in the 50-lobby run. Its uniqueness check read
one row in either case. The corresponding `pname` relation grew from
71 to 351 rows, while its lobby bucket held eight in both runs.

With eight rows per first key, looking up a bucket in a 400-row relation
took 0.054 µs versus 4.40 µs for a scan. At 2,000 rows it took 0.12 µs
versus 23.9 µs. These are isolated `ist_first` calls on the extracted
runtime, with 10,000 lookups per run, cycling through every group and one
missing key. Both paths returned the same rows. Times are medians of three runs.

The comparison used `fzprof friendzi.ol L 8 2`, eight players per lobby
and two rounds, with an in-memory database. The Wasm runs used
`OL_WASM_SKIP=1 OL_WASM_SYMBOLS=1 OL_WASM_DELTA=0 OL_WASM_FUSE=0`.
All backends used `FZ_INCR=1 FZ_NOSHARE=1 FZ_NOPROVE=1`.
The baseline was `75c6b1f`. The SHA-256 of the Friendzi fixture was
`4a7469d215a2f70306aa15b60b18d68e09e7981f1e6cd9e5d440ad195e6053b4`.

Median cumulative tick time, in milliseconds, after the proof and runtime
builds finished. Each backend ran on the same pinned CPU, with backend
order rotated across launches. The regular trace had five launches.
Three more with `FZ_FORCE_SNAPSHOT=1` included reading the resulting
state on every tick. Tick time excludes validation, persistence and
delivery. The harness also reads the previous state outside that timer.

| Lobbies | Events | Snapshot read inside tick timer | Wasm at `75c6b1f` | Updated Wasm | Incremental interpreter |
|---:|---:|---|---:|---:|---:|
| 10 | 280 | On demand | 35.2 | 34.7 | 40.5 |
| 50 | 1,378 | On demand | 364.7 | 329.7 | 375.2 |
| 10 | 280 | Every event | 35.1 | 37.0 | 49.7 |
| 50 | 1,378 | Every event | 377.1 | 341.5 | 672.4 |

At 50 lobbies, the updated Wasm took less tick time than the baseline in
all five paired runs and less than the interpreter in four of five. The
median join fell from 249 to 213 µs (interpreter 195 µs), and report
from 317 to 267 µs (interpreter 215 µs). Open took 227 µs in updated Wasm
and 381 µs in the interpreter. In this fixture, 160 of 320 reports changed
state. A report that leaves state unchanged can still evaluate rules.
The median wall time for setup and both rounds, including validation,
was 6.32 s in the old Wasm, 6.33 s in the updated Wasm and 6.58 s in
the interpreter. At 10 lobbies the difference between Wasm builds was
smaller than the run-to-run spread.

The instrumented module (`OL_WASM_VARIANT=p`) used an estimated
81,129,856 instructions at 10 lobbies, down from 82,519,596 (1.7%).
At 50 lobbies the estimate fell from 1,146,249,424 to 1,113,854,081 (2.8%).
Separate runs with `OL_GEN=check FZ_INCR=check` compared state and outputs
on every event. All 280 ticks at 10 lobbies, 438 at 20, and 1,378 at 50
ran through the generated module and agreed with the reference.

A separate experiment kept every eligible per-lobby collection between
ticks. At 50 lobbies that raised the estimated instruction count from
1.146 to 1.226 billion and raised the number of memory reclaims from
5 to 209. The benchmarked compiler leaves that optimization out.

Ledger exercises a different path. At `75c6b1f`, the `ledger-change 1000`
trace with `OL_WASM_SKIP=1 OL_WASM_DELTA=1` used `gendak` and maintained
two of four aggregates.
With 100,000 rows the two reads after a change took 81.0 and 79.5 ms.
The incremental interpreter took 9.1 µs at both positions. These are
medians of 11 cycles from one launch per backend. In that run, the compiler
maintained count and sum and rebuilt minimum and maximum after a write.

### Incremental grouped minimum and maximum on Ledger (2026-11-25)

With `OL_WASM_SKIP=1 OL_WASM_DELTA=1 OL_WASM_EXTREMA=1`, the compiled
module maintains all four Ledger aggregates. For each minimum or maximum,
it orders the source rows by group, amount and the remaining source
columns. Two lines with the same amount have separate entries. On a write
it updates the index and the stored answers for the touched groups. If a
group has *d* rows in its deletion overlay, the next answer can be found
by looking at at most *d* + 1 base rows at the corresponding end and the
overlay rows for that group. A read uses the stored answer.

The generator accepts a single integer grouping column and an integer
amount from one unfiltered state relation. It can run alongside the
existing count, sum and ordered-page stores. The strict proved profile
uses its existing generator. Rocq checks preservation of the contributor
index across updates and compaction, the deletion-window bound at either
end, and the relation between the aggregate fold and the extreme amount.
The refinement proof connecting the generated head updates and load to
the complete tick remains open.

The comparison uses `appbench wasm ledger-change 1000` and
`appbench incr ledger-change 1000`. The fixture has 1,000 accounts with 100 lines
each. It changes one amount, reads the account, restores the amount,
reads again, then attempts two invalid writes. Both Wasm configurations
use the same extracted binary, with `OL_WASM_FUSE=0`. Each launch checks
the output, state and deltas against the reference before timing, checks
every timed output, and verifies that the trace restores the initial state.

Times are in microseconds. Each column is the median of three launches
on the same pinned CPU after the builds finished, with the backend order
rotated. The first four rows use the harness's per-position timing
(`APPBENCH_TICK_US=1`, 11 samples per launch). The last row uses separately
timed batches of all six events.

| Ledger operation | Wasm, extrema off | Wasm, extrema on | Incremental interpreter |
|---|---:|---:|---:|
| Change one amount | 90.1 | 68.2 | 6.9 |
| Read after change | 79,542 | 3.1 | 9.1 |
| Restore amount | 27,550 | 68.9 | 6.9 |
| Read after restore | 79,791 | 3.8 | 9.1 |
| Whole trace, average per event | 37,141 | 34.4 | 7.2 |

With 100 lines per account throughout, the compiled amount change took
6.9 µs at 10 accounts and 11.0 µs at 100 accounts (one additional launch
at each size). In that revision, updating a single group's head merged
tables containing every group's head. The count and sum stores also
rebuilt their head tables on changes.

### Ledger write measurements (2026-11-25)

Under `OL_WASM_EXTREMA=1`, changing one line now updates the summaries
for the accounts named by the old and new contributors. The compiler
looks up those summaries and applies the signed folds to their rows.
It keeps pending additions and deletions for the summaries and for
their query results in Wasm. Removing a group's last contributor removes
its result. A count that stays the same produces an empty result delta.

Queries see the base tables with their pending changes applied. A point
write usually touches a few rows. A compaction merges the pending rows
into the base and clears them. `patch_groups_view` proves the generated
update represents the new table, including compaction, given the old
and new rows for all affected groups and agreement elsewhere. The full
compiler refinement for extrema remains open.

The comparison uses the previous compiler from `91124a7`, the updated
compiler, and the incremental interpreter. All three use the same
benchmark harness. Both Wasm runs use `OL_GEN=1 OL_WASM_SKIP=1
OL_WASM_DELTA=1 OL_WASM_EXTREMA=1 OL_WASM_FUSE=0`. The harness checks
both delta directions, intermediate states and outputs before timing,
then checks every timed output and the final state.

`ledger-change` writes to the first account. `ledger-change-last` runs
the same six events against the last line of the last account.
`ledger-change-spread` changes one line in each of 96 different accounts,
reads the last account, restores the 96 amounts, and reads again. This
exercises accumulation and compaction across a sequence of writes.

Times are microseconds. Each entry below is the median of three process
launches pinned to the same CPU, with backend order rotated. The Rocq
build and a separate large trace shared the machine on other CPUs. The
per-operation rows use the harness's 11 separately timed samples. Whole
trace averages are measured independently in batches.

| Ledger operation | Previous Wasm | Updated Wasm | Incremental interpreter |
|---|---:|---:|---:|
| Change first account, 100,000 lines | 78.9 | 6.9 | 7.2 |
| Restore first account | 82.0 | 8.1 | 7.2 |
| Read first account after change | 5.0 | 5.0 | 10.0 |
| First-account trace, average per event | 43.5 | 6.2 | 7.6 |
| Change last account, 100,000 lines | 83.9 | 10.0 | 8.1 |
| Restore last account | 81.1 | 11.0 | 8.8 |
| Read last account after change | 4.1 | 8.1 | 18.1 |
| Last-account trace, average per event | 45.3 | 6.6 | 12.1 |
| 96-account write trace, 10,000 lines, average per event | 17.9 | 12.8 | 28.2 |

On the 100,000-line dataset, the same 96-account trace averaged 111.0 µs
per event in the previous Wasm compiler, 19.3 µs in the updated compiler,
and 34.0 µs in the incremental interpreter. These measurements used one
launch per backend, run sequentially on a second pinned CPU.

### Deep pages and secondary indexes (2026-11-25)

On a kept page with no pending additions or removals, the generated Wasm
now reads the requested ranks directly from the sorted base. With pending
rows it uses the existing prefix merge. `kwindow_table_eval` proves that
either table contains the correct row at every requested rank. The Feed
trace now requests the middle and last valid pages in addition to the
first three pages and the out-of-range page.

In the incremental Wasm path, Sales maintains a second ordering of its
purchases by account and order ID. Each successful price change patches
the index with the purchase rows removed and added. Jobs orders jobs by
queue, deadline and job ID. A poll finds the requested queue and the
deadline cutoff by binary search. Equal deadlines retain every job ID.
The compiler keeps the original row order for the rule that consumes
the matches, including when the due dates and job IDs have different orders.

The compiler selects these indexes from equality and upper-bound scans
over state tables whose columns are all integers. Each
selected ordering costs a sorted copy of the source at load and two tables
of pending changes. The index lookup rewrite runs with `OL_WASM_SKIP=1
OL_WASM_DELTA=1` on the ordinary delta query path. The aggregate and symbol
generators retain their own selection rules. The end-to-end refinement of
the index lookup rewrite is open.

The comparison uses the previous compiler at `a844e3f` and the same six
Feed requests on each backend. At scale 1,000, Feed has 100,000 posts,
Sales has 40,000 purchases and Jobs has 40,000 jobs. Both Wasm runs used
`OL_GEN=1 OL_GEN_KIND=w OL_WASM_SKIP=1 OL_WASM_DELTA=1 OL_WASM_EXTREMA=1
OL_WASM_FUSE=0`. Each result is the median of three launches on the same
pinned CPU, rotating backend order. The proof build and runtime checks
shared the machine on other CPUs. Individual operations use 11 samples
per launch. Trace averages come from separately timed batches and include
output checking. Times are in microseconds.

| Operation | Previous Wasm | Updated Wasm | Incremental interpreter |
|---|---:|---:|---:|
| Feed, first 20 posts | 4.1 | 2.1 | 5.0 |
| Feed, middle page (page 2,500) | 556.0 | 1.9 | 56.0 |
| Feed, last page (page 4,999) | 1,211.9 | 2.1 | 106.1 |
| Feed, six requests, average per request | 326.45 | 3.10 | 34.36 |
| Sales, change one price | 1.9 | 2.1 | 6.0 |
| Sales, read that account after the change | 56.0 | 5.0 | 11.0 |
| Sales, six-event trace, average per event | 18.43 | 3.35 | 4.94 |
| Jobs, idle polls, average per poll | 8.11 | 1.60 | 0.99 |
| Jobs, ready polls, average per poll | 10.62 | 2.04 | 1.87 |

Jobs' poll traces each query four populated queues and one missing queue.
Across these traces the remaining gap to the interpreter is about 0.6 µs
per idle poll and 0.2 µs per ready poll.

### Gap table at perf/speed cdda046

Trace average per tick (us), N=1000: 100k rows for tally, ledger, feed and
join; 40k for sales, stock and jobs; 48k for inbox; 14k for acl. `genh` is
the default Wasm code (`wasm`, fused), `genw` is `wasm-skip` (unfused). The
last column is the trace position with the largest genw - incr gap (the
per-position median of 11 cycles). ledger, tally, feed, sales, stock and
join-bad are medians of three launches (backend order rotated); the rest
are one launch.

| Profile | incr | genh | genw | genw fused | worst position: incr / genw |
|---|---:|---:|---:|---:|---|
| ledger-change | 7.7 | 62,672 | 47,908 | 44,509 | read after a write: 9.1 / 87,630 |
| tally-change | 4.4 | 35,225 | 37,210 | 40,982 | read after a write: 3.1 / 60,026 |
| feed-read | 4.7 | 22,595 | 19,656 | 19,167 | any page: 5.0 / 20,065 |
| join-bad | 2.4 | 15,161 | 14,800 | 14,721 | any read: 1.0 / 14,870 |
| feed-change | 4.2 | 12,687 | 10,147 | 10,013 | page after a change: 6.0 / 18,910 |
| sales-change | 5.2 | 2,500 | 1,076 | 1,234 | restore a price: 4.1 / 9,630 |
| stock-change | 2.4 | 1,659 | 671 | 649 | a decrement: 3.1 / 4,420 |
| inbox-change | 4.0 | 401 | 115 | 111 | mark read: 2.1 / 18.8 |
| sales-read | 5.7 | 1,214 | 53.7 | 52.8 | an unknown account: 1.0 / 46 |
| acl-revoke | 7.0 | 103 | 12.1 | 11.9 | 4.1 / 5.0 |
| jobs-ready | 2.1 | 97.4 | 9.3 | 10.6 | a poll: 1.0 / 9.1 |
| jobs-idle | 0.9 | 96.0 | 7.8 | 9.3 | a poll: 1.0 / 9.1 |
| jobs-claim | 2.3 | 61.3 | 4.7 | 4.5 | a poll: 1.9 / 8.1 |
| acl-read | 7.4 | 96.8 | 6.6 | 6.6 | 7.2 / 7.9 |
| inbox-read, ledger-read, tally-read, join-good | 1.0-4.6 | 277-57,926 | 1.2-4.2 | 1.2-4.1 | at or under incr |

At N=10 and N=100 the order is the same. genw is at or under incr on every
profile except ledger-change, tally-change, feed and join-bad (N=10:
177-294 us against 4-5) and, from N=100, sales-change and stock-change.
Friendzi (`fzprof friendzi.ol L 8 2`, mean tick per event, three launches,
the same-launch ratio's median): genw unfused is 1.17x incr at 10 lobbies
and 1.17x at 50; fused it is 0.92x at 10 and 1.14x at 50 (incr 0.16 and
0.30 ms). Agreement: `OL_GEN=check FZ_INCR=check fzprof friendzi.ol 20 6 2`,
fused and unfused, all 438 ticks equal.

### Where the Wasm time goes

genw unfused at N=1000, one launch per profile: `OL_WASM_PROF=1` (module
step time, number and cost of reclaims) and `OL_WASM_VARIANT=p`
(instructions per step definition and per primitive, summed over the
whole run, so the costly ticks dominate). The host boundary (encoding
inputs, decoding results) is not a factor at these shapes: it costs about
1 us per tick (`OL_WASM_PROF=2`, earlier records).

| Profile: ticks | Cause | Evidence |
|---|---|---|
| ledger: read after a write (82-88 ms) | aggregate recompute | the four aggregate collects re-run over 100k lines: `PSortRows` of the collected rows 55% of instructions, `PSortPairs` (grouping) 16%, the four cache merges 4 x 4.8% |
| ledger: the tick after that read (53-61 ms) | reclaim | 52 reclaims in 156 steps (2 per 6-tick cycle), 27 ms each: a rewritten list-column cache keeps the whole arena (`deep_keep`), so the carried region passes the threshold at once |
| tally: read after a write (57-60 ms), the tick after (33-34 ms) | aggregate recompute, reclaim | the same shape: 52 reclaims in 130 steps, 25 ms each (this profile's instruction counters overflowed, so only step times and reclaims are given) |
| feed: every page (19-21 ms) | sorting for pages | `PSortRows` of every post's `(0 - t, p, s)` 67-71% of instructions; the collect and window definitions 26-28% |
| feed: publish, retract (0.9-1.5 ms) | next-state table rebuild, reclaim | the post table rebuilt by `PMinusRows`/`PMergeRows`/`PArr`; 12 reclaims in 156 steps, 28 ms each |
| join-bad: every read (14.8 ms) | body order | the prototype below removes all of it |
| sales: a price write (0.56-0.62 ms), a later write (8.9-9.6 ms) | next-state table rebuild, reclaim | the purchase table rebuilt; 32 reclaims in 390 steps, 11 ms each |
| sales: reads (47-54 us) | no maintained index | 98% in the amounts collect, which scans every purchase: `ix_prog` gives no index to a relation that changes |
| stock: a write (146-250 us), some writes (4.4-4.5 ms) | next-state table rebuild, reclaim | `PMinusRows` 25%, `PMergeRows` 25%, `PArr` 11%; 58 reclaims in 507 steps, 6.3 ms each; dump and load 39% of instructions |
| inbox: a mark (18-28 us); trace average 115 us | next-state table rebuild, reclaim | receipt table rebuilt (20%) and sorted (14%); 23 reclaims in 2,145 steps, 10 ms each: 107 us per tick amortized, which the per-position medians hide |
| jobs: polls (8-9 us) | no range index | the queue index finds 5,000 jobs, each then tested against the deadline |
| Friendzi, 50 lobbies (1.17x incr) | string comparison; next-state table rebuild; per-lobby strata | module step 383 us per event (all but the host boundary), 5 reclaims in 1,378 steps (negligible); `f1`, the string comparison helper, 49% of instructions; whole-table merges of state relations with the tick's facts (`PArr(PMergeRows(PToList(...), ...))`) about 10%; binary searches over string-keyed tables about 9% |

So, by cause:
- **a changed stratum recomputed in full:** aggregates, and the page sort.
- **the host reclaim:** an O(state) dump and load, 6-28 ms at these sizes,
  every 3 to 100 ticks.
- **the next-state table rebuilt by a whole merge:** O(rows) per write,
  and the garbage that triggers the reclaims.
- **body order.**
- **no index on a changing relation, no range index.**
- **string comparison and per-lobby strata** (Friendzi).

### What to compile, in order of the measured gap

1. **Aggregates maintained from deltas** (ledger, tally, sales' amounts):
   up to 88 ms per tick at N=1000, plus the reclaims their list-column
   caches force. incr: `AggMaint`/`AggTick`.
2. **Reclaim** (every profile with writes): 6-28 ms each, every few ticks.
   No incr counterpart: incr's garbage is the OCaml GC's.
3. **Kept ordered lists** for `collect` + `enumerate` windows (feed): 19-20
   ms per page. incr: `TopK`.
4. **Body order** (join-bad): 14.8 ms. incr: `NextOrder`.
5. **Delta-maintained state tables** (stock, sales and feed writes, inbox
   marks): 0.17-1 ms per write at 40-100k rows. incr: keyed tables
   patched in place (`IdMap`).
6. **Maintained and composite indexes** (sales-read 48 us, jobs polls 8-9
   us). incr: `SecondaryPatch`, `SecondaryOrder`.
7. **What only a compiler can do** (Friendzi's 1.17x; every profile's
   constant):
   - a step function per input event, holding only the strata that event
     reaches (a DBToaster-style trigger);
   - equality-only string columns interned to integer symbols at the host
     boundary;
   - static index selection (composite and range indexes, chosen from the
     access paths after body order);
   - fixed row layouts.

The order of work differs from this order of gaps. Body order is
independent, and its prototype is measured below. Every maintained
structure is patched from a state relation's delta, so delta-maintained
state tables (5) come first. The cheaper reclaim (2) is needed by every
representation, and it helps genw as it is.

### The carried-state representation

The model every Wasm proof rests on: a carried table is a 16-byte header
(row pointer, count, capacity, low-water word) over one contiguous sorted
row array whose bytes lie below global 1 (`ctab`/`cinv`), capacities apart
(`cinv_owned`); every library instance satisfies `inst_ok`, whose
`call_spec` keeps every byte below the heap pointer (`same_below hp`); the
epilogue moves the step's new row buffers into the gap (`move_tab`) and
copies their strings (`keep_tab`, from the low-water word up); the host
reclaims (dump, then load: O(state)) when the carried region passes twice
the live size (at least 4 MiB).

- **A: mutate in place** (sorted array + memmove, a mutable B-tree, a hash
  index). Measured below: memmove 20 us at 100k rows (1.8 at 10k), a mutable B+tree 0.17 us per keyed
  update. Proof: writes below global 1 break `same_below`, so each mutating
  primitive needs its own contract, as `PInsRows` has (`pins_pre`/
  `pins_post`, `same_below_except` header and capacity). That one primitive
  took about 3,800 lines (13 `WasmInsRows*` files, about 2,040, plus the
  step glue, about 1,780), and its step theorem is still open on payload
  provenance through table views (#224 item 2: no live value may point into
  a capacity the write overwrites, which region footprints cannot express);
  `f_insrows` also merges into scratch and copies back, O(table). A table
  mutated in place also makes every `YA` view taken before the write stale,
  so all reads must precede all writes (`plan_no_ins`), which rules out
  maintaining a derived structure after the state write in the same step.
  Not recommended.
- **B: persistent path-copying B+tree (or HAMT) in the arena.** New nodes
  go above the heap pointer and old ones never change, so `same_below`
  holds as it is. Measured: 1.05 us at 100k rows (4 nodes of 1,416 B copied) per keyed update including the keep's
  copy of the new path. But it is a new kind of carried value: a `gty` and
  an `rmem` predicate for a tree, a tree version of every table read the
  generated code uses (`PLen`, `PGet`, `PBsearch`, `PRBsearch`,
  `PToList`, the scans), each with an `inst_ok`/`inst_okF` proof (for scale:
  `PTabEq` 478 lines, the searches about 960, the mixed merges about 1,250),
  and a new keep that copies the reachable new nodes into the gap and
  relinks them (`move_tab`/`keep_tab` handle one contiguous array). Each
  write also leaves its old path below global 1 until a reclaim (about 5.7 KB
  bytes per write here), so an O(state) reclaim comes every few hundred
  writes unless the reclaim itself becomes incremental.
- **C (recommended): an immutable base plus small sorted overlays.** A
  maintained table is three flat tables: the base `B` (unchanged between
  compactions), `P` (rows added since) and `M` (base rows removed since),
  standing for `(B \ M) ∪ P` with `P ∩ B = ∅`, `M ⊆ B`, all strictly
  sorted: exactly `apply_rows B P M` (`SecondaryPatch.table_patch_spec`).
  A write `(A, D)` gives `P' = (P \ D) ∪ (A \ B)` and
  `M' = (M ∪ (D ∩ B)) \ A`: small lists and one `PRBsearch` probe of `B`
  per changed row. When `|P| + |M|` passes a cap, the step compacts:
  `B' = (B \ M) ∪ P`, today's merge, O(rows), amortized over cap writes.
  Measured: 1.0 us per update and lookup at 100k rows with the cap at 2√N (632 rows), 1.7 us at cap 256, 5.4 us at cap 64; a lookup alone 0.07-0.09 us. Every value is still a flat sorted array, so every
  existing instance and the existing epilogue apply unchanged: `B` comes
  back as a view of its own carried table (O(1) since #259), `P` and `M`
  are small fresh arrays (`move_tab`), and the garbage a write leaves is at
  most cap rows. No new Wasm instance and no new memory predicate: the new
  work is in GIR. Reads of a maintained table in rule bodies become small
  GIR macros over existing primitives: a scan merge-walks `B \ M` with
  `P`; a first-column lookup (`sel0`) takes `B`'s `PBsearch` range, checks
  each row against `M` (skipped when `M` is empty), and merges `P`'s
  range; `not r(x)` (`mem_row`) is `(x ∈ B ∧ x ∉ M) ∨ x ∈ P`; the k-th row
  (a page) is a binary search over `B`'s positions with the counts of `M`
  and `P` below them (`XWhile`), O(log rows · log cap). Each macro gets one
  GIR lemma: it evaluates as the plain read of `PArr (apply_rows B P M)`.
  `cg_plan`'s proofs then carry over by congruence.

C is chosen because its proof cost sits where the project's proofs are
cheap (GIR semantics, set-level lemmas that already exist) and it adds
nothing to the Wasm proof stack beyond what #257 must build for genw anyway.
B stays the option for a relation whose writes are too many for one cap
(each write then copies O(cap) overlay rows); measure that case before
building it.

Micro benchmark (`scratch/wasmivm/repr_micro.c`, native C at -O2, one
keyed update on a table of 16-byte rows, median of three launches; Wasm
runs these about 1.5-2x slower, the ratios hold). At 100k rows:
- a whole-table rebuild as genw does it (list, minus, merge, repack, one
  compare call per row): 680 us;
- memmove in place: 20 us; a mutable B+tree (fanout 32): 0.17 us;
- a persistent B+tree with path copying plus the keep's copy of the new
  path: 1.05 us;
- the overlay of option C: 1.0 us amortized at cap 2√N, compactions
  included;
- 20 rows read by rank from the tree: 0.06 us, where collecting and
  sorting the 100k rows takes 3.3 ms.

Both B and C leave about 5 KB of garbage per write at 100k rows (B its old
path, C its old overlays), and a compaction of C leaves a whole base. At
today's reclaim (25 ms for a 100k-row state, by host dump and load) that is
80-90 us per write amortized, so either representation needs the
in-module reclaim (step 2 below) to reach microseconds.

### Proof plan

Four layers. Only the second is new work in kind; the others reuse what
exists or what #257 is building.

1. **Semantic delta lemmas (exist, set- or list-level, reusable as they
   are):**
   - state update: `apply_rows` with `SecondaryPatch.table_patch_spec`.
     genw's next-state code already builds each delta-form relation's
     removed and added lists from the tick's inputs (`cgk_one`'s KAnti
     mode, gR and gG), and `genw_tick_spec` already proves
     `adds = fresh s' s`, `dels = fresh s s'`;
   - aggregate stores: `AggMaint.patch_groups_ok` (generic over fact
     lists and oracles: the counts per (group, value) after taking off the
     old candidate facts and adding the new ones) and `render_a_iff` (a
     store renders exactly the collect rule's output);
   - kept ordered lists: `TopK.sc_patch_list` (deleting the removed rows'
     values from a canonical list and inserting the added ones gives the
     new relation's canonical list, under `inj_ok`) and `win_read_eq` (a
     window read is enumerate's slice);
   - body order: `NextOrder.perm_rule_iff` (any permutation of a typed
     body; `sord_rule_iff` is its incr form), the reference-semantics
     analogue of `GirIndex.ix_body_iff`;
   - anything else: `Ivm.ivm_spec`/`ivm_spec_c` (set-level
     delete-and-rederive; off by default in incr, and it returns the whole
     new output, so it only helps a stratum whose output is small).
2. **GIR refinement (new, in `genw_tick_spec`'s style):**
   `gend_tick_spec : gend fuel p = Some g -> crepd fuel p t s ->
   genc_tick g t inputs = Some (t', adds, dels, outs) -> exists s',
   tick fuel p s inputs = Some (s', outs) /\ crepd fuel p t' s' /\
   adds = fresh s' s /\ dels = fresh s s'`, with `crepd` = `crepw` plus:
   each maintained state relation's three tables stand for its slice of
   `s` (`apply_rows B P M`, with the side conditions), and each store
   stands for a function of `s` alone (an aggregate store for AggMaint's
   count map of `s`, a kept list for `canon (inner_vals r os t s)`, an
   index for `r`'s rows with the column moved first). The stores are
   patched at the end of the step that changes `s`, so unlike genw's head
   caches they never refer to the previous tick's database and no delta is
   carried into the next tick. genm's per-stratum and next-state theorems
   (`skip_stratum_ok`, `skip_strata_ok`, `skip_next_ok`, `cgk_one_ok`)
   stay as they are for the strata gend still runs. A store's read equals
   its stratum's head (layer 1), and the overlay read lemmas (above) cover
   unmaintained strata that read maintained tables.
3. **Wasm library: nothing new for C.** Every primitive gend emits already
   has an `inst_ok`/`inst_okF` instance in `WasmLib.st_inst`. A later
   primitive (a specialized row compare for fixed layouts, symbol tables)
   would get its own instance proof, as `PTabEq` did (#258).
4. **Composition: #257, generalized.** What gend needs from it, by #257's
   plan step (wincr's status above):
   - step 3 (`step_pre` abstracted from `genh_checked` to shape facts,
     with the GIR tick theorem as a parameter): gend supplies
     `gend_tick_spec`/`crepd`;
   - step 1 (the suffix's carried results are a fresh array, a view of the
     same carried table, or the flags row): gend produces only these three
     kinds (bases are views; overlays and stores are fresh arrays or
     views), so it needs no fourth kind;
   - step 2 (the prefix fragment: `okA`, `no_ins`, `XGLet`, `PTabEq` in
     `simF`): gend adds no construct beyond genw's;
   - step 4 (list-column caches, `deep_keep`): not needed for what gend
     maintains, because its aggregate stores are flat rows (group, count,
     sum) or (group, value, multiplicity), not genw's list-column collect
     caches. This also removes the whole-arena keep those caches force;
   - step 5 (`wasm_compile_w`, the load generalization): gend's entry
     `wasm_compile_d` has the same shape.
   gend should start once steps 1 to 3 are closed for genw, and be stated
   against the same abstract `step_pre`.

### The generator: `gend`, on genw's frame

`gend` (new file `theories/GirDelta.v`) extends genw: it keeps genw's
frame unchanged (carried values are all tables, read through views; the
flags row; cached heads; `skip_strata`; `skip_next`) and is compiled by
the same `compile_carried_v`. It adds four things, each chosen by a static
analysis of the program, so a program that uses none of them gets exactly
genwx's code:
- **delta states:** a state relation whose next rules are in delta form
  (`next r(x) :- r(x), not k(x).` plus `next r(x) :- g(x).`, which
  `add`/`delete`/`keep` and every fixture produce) and whose columns are
  flat is carried as `B, P, M`. Its next value is the overlay update from
  the step's removed and added lists (already built by `cgk_one`), its
  adds/dels are those lists, and it compacts above the cap. It is read
  through the overlay macros.
- **stores:** a cacheable stratum (reads no input) whose rule is an
  aggregate of a supported kind (`count`/`sum`: a (group, count, sum)
  table; `min`/`max`: a (group, value, multiplicity) table plus its
  first/last row per group), a `collect` + `enumerate` window over a delta
  state (a kept list: the collected values as a sorted table, read by
  rank), or an equality index `!r.c` on a delta state (`ix_prog`'s index,
  now maintained, so relations that change can have one) becomes a
  carried flat table. It is patched at the step's end from its source's
  (A, D).
- **triggers** (later): one step function per input relation, or per
  set of input relations one command can carry (known from `checked key`
  contracts and the host's command shapes). It contains only the strata
  that input reaches (a static dependency closure); the flags of other
  relations fold to false, so their strata and flag tests disappear. This
  is DBToaster's trigger per event kind. Its proof is a GIR simplifier
  lemma (folding `XIf false a b` to `b` preserves `geval`) and the host's
  dispatch (`genc_tick` of the trigger = `genc_tick` of the general step
  when the other inputs are empty).
- **symbols** (built opt-in, W8; see "Step 8 started: symbols" below): a
  string column used only by equality (joins, negation, keys: never `<`,
  min/max, ordered collect or string functions) is carried as an integer:
  packed when at most 7 bytes, else from the host's table. The semantic
  theorem is proved (`Symbols.sym_tick`: `tick` commutes with the
  renaming, up to sorting). The carried order is then by symbol, and the
  host sorts each slot back.

Index selection and fixed layouts follow the same route. The compiler
knows every access path statically (after body order), so it can choose a
composite or range index (jobs: queue then deadline) and fix each row's
layout (no per-column type dispatch in compares once strings are symbols).
gend stays opt-in (`OL_WASM_DELTA=1`, on top of `OL_WASM_SKIP=1`) until
`wasm_compile_d`'s theorems close, as for genw (#118).

### Steps and predicted wins

Each step is a ticket (see the `speed/wasmivm` report). The predictions are
for N=1000 and assume each step's code does per changed row what incr does,
at generated Wasm's per-row cost (about 5x below incr's per row, shapes
record).

1. **Static body order, proved** (`genwo = genwx ∘ ord_prog`): join-bad
   14.8 ms to 1.7 us (measured with the prototype). Small: a program
   rewrite, like the indexes. **Done** (branch `speed/genwo`, 2026-11-20):
   the skip path runs `GirOrder.genwo`; join-bad 2.2 us at N=1000 (section
   below).
2. **In-module reclaim:** compact the carried tables inside the module
   (move every live buffer down at memory speed, as the keep epilogue
   does) instead of the host's dump and load. At memory-copy speed, a
   100k-row state (about 1.6 MB) should take well under 1 ms, against
   25 ms today (estimate, not measured). Predicted: stock's 4.4 ms ticks to about 0.3 ms; sales'
   9.6 ms to about 0.5 ms; tally and ledger's post-read ticks (33-61 ms)
   to the step alone (about 8 ms, until step 4); inbox-change's trace
   average 115 us to about 10. This helps genh and genw as they are, and
   it is needed by any representation, since every write leaves garbage.
   Proof: the keep's lemmas (`keep_all_wp`) on a step that changes nothing,
   with the gap at the arena's base; the overlap of source and destination
   (moving down, in address order) is new.
3. **Delta states** (`gend`'s core: overlays, the read macros,
   compaction): stock writes 146-250 us to about 2-3 us; sales price
   writes 0.6 ms to about 5 us; feed publish and retract 0.9-1.5 ms to
   about 3 us; inbox marks 18-28 us to about 3 us. Garbage per write falls
   from O(table) to O(cap) rows.
4. **Aggregate stores** (flat, patched from the delta states): ledger's
   read after a write 82-88 ms to about 10 us; tally's 57-60 ms to about 3
   us. The `deep_keep` reclaims go with the list-column caches.
5. **Kept ordered lists** (feed): a page 19-21 ms to about 5 us (rank read
   0.06 us in the micro benchmark, against 3.3 ms to collect and sort
   100k rows).
6. **Maintained and composite indexes:**
   - sales reads 48 us to about 4 us. `wasm-skip-ixall` measured 4.1 us
     while its index was fresh; maintained, it stays fresh after writes,
     so sales-change's reads (243-299 us) fall to about 5.
   - jobs polls 8-9 us to about 2 (queue then deadline, a range search).
7. **Triggers per input event:** Friendzi, the per-event strata and flag
   tests; every profile's 1-2 us floor.
8. **Symbols and fixed layouts:** Friendzi's string comparisons (49% of
   its instructions), string-keyed binary searches (about 9%) and string
   payloads in the keep. Needs the renaming theorem.

Steps 1 and 2 need nothing from the others. Steps 3 to 6 are `gend`, in
that order. Steps 3 to 6 and 8 wait on #257's steps 1 to 3 for their Wasm
theorems; each can be built and measured opt-in before that. Friendzi needs
3, 7 and 8 to get under incr at 50 lobbies: its state relations change every
event (no static indexes), and every touched stratum runs for every lobby.

### Static body order (proved, 2026-11-20, branch `speed/genwo`)

`GirOrder.ord_prog` puts every rule body in `NextOrder.sord_rule`'s static
order before `GirIndex.ix_prog` chooses indexes: every relation counts as
indexed (the generated code looks any table up by binary search on its first
column), and the relations a bound column in any position serves are those
`ix_prog` can index (`ord_ixable`: flat state relations the program never
changes). The unproved prototype (feb1dfa, `OL_WASM_ORDER=1`, backend
`wasm-skip-ord`) took the next-rule heads there instead; on the bench
profiles both reorder the same one rule. `genwo = genwx ∘ ord_prog` is the
skip path now: `GirServer`'s `KW`, `girwasm.ml`'s `prepare_server`,
`server.ml` with `OL_WASM_SKIP=1`, `bench/suite.ml` and appbench's skip
backends. The prototype branch is gone; `wasm-skip-noord` and
`wasm-skip-fused-noord` (`OL_WASM_ORDER=0`, appbench only) run genwx on the
bodies as written, and `OL_WASM_IX_DIAG=1` lists the reordered rules.

The proof does not go through incr's maps. `GirOrder.tick_map_rules`: any
rewrite that keeps each rule's head, permutes its body and derives the same
facts from any database (`perm_rw`) keeps `tick`, because a round of a
stratum depends only on the facts its rules derive (`apply_all_ext`, over
`saturate_ref` and `run_strata`). `sord_rule` is such a rewrite
(`NextOrder.sord_rule_parts`, from `Semantics.apply_rule_iff`), so
`tick_ord_prog : StronglySorted flt s -> tick fuel (ord_prog p) s i = tick
fuel p s i`, and `genwo_load_spec`/`genwo_tick_spec` restate genwx's
theorems against the program as written. All closed, with
`GirServer.gst_tick_spec`; genwx and its theorems are unchanged.

Only join-bad's rule moves among the 18 profiles (`APPBENCH_ORDER
reordered_rules=1`; 0 elsewhere, so the other 17 programs, and their code,
are unchanged); Friendzi has 8 (seven `add_no` rules read the `add_game`
input before `add_try`, and one `next setup` rule reads `host` first). Trace
average (us), N=1000, wasm-skip unfused, median of five launches per binary,
base and new alternating (the first of each pair rotated per round), each
container pinned to the core benchq assigned (`speed_pin.sh`). base = a
452a022 binary (genwx); new = this branch (genwo; a30185b, #257's flags row,
merged in); noord = genwx in the new binary, in the same launch:

| Profile | base | new | new/base | new/noord, same launch |
|---|---:|---:|---:|---:|
| **join-bad** | 17,532 | **2.17** | 1/8,080 | 1/8,070 |
| join-good | 2.40 | 1.97 | 0.82 | 1.02 |
| inbox-read | 4.38 | 4.64 | 1.06 | 0.99 |
| inbox-change | 142.1 | 151.6 | 1.07 | 1.02 |
| sales-read | 54.7 | 56.0 | 1.02 | 0.94 |
| sales-change | 1,219 | 1,150 | 0.94 | 0.90 |
| stock-change | 811.6 | 923.6 | 1.14 | 1.04 |
| jobs-idle | 7.58 | 7.66 | 1.01 | 0.95 |
| jobs-ready | 7.81 | 9.23 | 1.18 | 0.95 |
| jobs-claim | 4.54 | 4.90 | 1.08 | 1.02 |
| acl-read | 6.58 | 6.50 | 0.99 | 0.99 |
| acl-revoke | 15.6 | 16.8 | 1.07 | 0.86 |
| tally-read | 1.27 | 1.58 | 1.24 | 0.96 |
| tally-change | 49,732 | 47,468 | 0.95 | 1.00 |
| ledger-read | 2.00 | 1.81 | 0.91 | 1.00 |
| ledger-change | 54,743 | 51,159 | 0.93 | 0.99 |
| feed-read | 21,360 | 24,141 | 1.13 | 0.95 |
| feed-change | 11,486 | 11,280 | 0.98 | 0.96 |

join-bad's five new runs are 1.86-2.20 us: join-good's order, as the
prototype measured (incr 2.4-2.5 in the gap table). For the other 17 no
rule moves, so the ordered program and its code are the ones genwx
compiles, and the same-launch ratio to it, 0.86-1.04, is this machine's
noise. Against the 452a022 binary the medians run 0.82-1.24. The ones above
1.05 (tally-read 1.24 on 1.3-1.6 us, jobs-ready 1.18, stock-change 1.14,
feed-read 1.13, and jobs-claim, inbox-change, inbox-read, acl-revoke at
1.06-1.08) are 0.86-1.04 against noord in the same launch, and noord over
base is 1.00-1.31 for them: they come with the binary (the a30185b merge,
layout, noise), not with the order. Five earlier unpinned rounds (every
agent's container on VM CPU 3) doubled some runs and are not used.

Friendzi's 8 reordered rules do no measurable harm. Its tick timings on
this shared machine swung up to 3.5x between runs of one binary, so the
comparison is by instruction count (`OL_WASM_VARIANT=p`, the module's
instructions summed over the run; repeated runs give the same count):
`fzprof friendzi.ol L 8 2`, genwo against genwx in a 2f1426e binary (a30185b
merged, so the same genw), new/old = 0.9997 at 10 lobbies and 0.9999 at 50,
unfused and fused (136,647,080 / 136,688,586 and 2,350,064,840 /
2,350,271,461 unfused). Agreement: `OL_GEN=check FZ_INCR=check fzprof
friendzi.ol 20 6 2` on genwo, fused and unfused, all 438 ticks equal.

Commands and scripts: `scratch/genwo/` in the worktree (`ab_pin.sh`,
`ab_sum.py`, `ab_ratio.py`, `fz_check.sh`, `fz_instr.sh`).

### How it was measured

Source perf/speed cdda046 (the prototype adds only an opt-in branch).
i5-13600KF, Docker Desktop (WSL2), container pinned to CPU 3
(`OL_DOCKER_FLAGS='--cpuset-cpus=3 --memory=6g --memory-swap=6g'`),
`benchq -Kind headless -Cores 2`, one launch at a time. The machine was
shared: other agents' builds, and another project's benchmark on other
cores, ran during some launches, and the machine rebooted once (the runs it
cut were rerun from scratch). Every launch checked every case before timing
(two complete cycles against the reference evaluator and the native
control: outputs, next state, added and removed rows) and every timed
output. Commands and scripts: `scratch/wasmivm/` in the worktree
(`gap_table.sh`, `repeats.sh`, `after_gap2.sh`, `prof.sh`, `fz_*.sh`,
`repr_micro.c`).

```sh
APPBENCH_SCALES='10 100' (then '1000') APPBENCH_BACKENDS='incr wasm wasm-skip wasm-skip-fused' \
  APPBENCH_TIMEOUT=600 APPBENCH_TICK_US=1 APPBENCH_PROFILES='<4-5 profiles>' \
  benchq -Kind headless -Cores 2 -- bash bench/apps/docker.sh measure OUT
# attribution, inside scripts/wasmrt.sh, wasm-skip unfused at N=1000:
OL_WASM_PROF=1 appbench.exe wasm PROFILE 1000      # module step time, reclaims
OL_WASM_VARIANT=p appbench.exe wasm PROFILE 1000   # instruction counts
```

### Step 2 done: in-module reclaim (2026-11-20, branch `speed/reclaim`)

`GirWasmReclaim.add_reclaim` appends a `reclaim` function to a carried
module. It runs the step's own keep code (`keep_tabs`, every table as an
array result) twice with global 1 at 0, so every row buffer and string
moves:

1. Copy 1: from the old carried top up to global 0. The host first raises
   global 0 by what copy 1 moves (each table's capacity, read from the
   headers) and grows the memory to hold it.
2. Copy 2: when copy 1 kept every table and its size fits, back down from
   `T` (the static data's end) up to the old top.

Each copy's destination lies apart from everything its sources read. No
copy overwrites a byte it has yet to read, so no overlapping move is
needed. Both globals end at the last copy's cursor. When copy 2 cannot
run, the function returns 0 and the host falls back to dump and load; the
tables stay valid either way.

Proved, closed under the global context, no new trust:

- `GirWasmReclaimRun.copy_tabs_wp`: one copy keeps every table and moves
  it below its cursor, or keeps its capacity, with capacities pairwise
  apart.
- `GirWasmReclaimSound.add_reclaim_sound`: for any module `add_reclaim`
  accepts, a normal return keeps `carried_ready` with the same rows.
  `add_reclaim` checks `T` against the headers and data segments itself.
- `GirWasmReclaimFuncs.invoke_add_func`: the appended function changes no
  other invocation.
- `GirWasmEndToEndReclaim`: `wasm_load_sound_r`, `wasm_step_sound_r` and
  `wasm_reclaim_sound`, and `wasm_run_sound_r` for ticks with reclaims
  between them, at `wasm_compile_r` (`wasm_compile` with the reclaim).

The proof uses the existing exact-execution lemmas (`move_tab_wp`,
`moved_ctabF_gen`), not `keep_all_wp`. `keep_all_wp`'s invariant ties the
gap's start to the move threshold (global 1). The reclaim needs threshold
0 and a gap elsewhere, so it has its own invariant, `cM`.

The runtime uses the reclaim by default (`OL_WASM_RECLAIM_MODE=host` for
the old path). It applies when every carried table has flat columns
(`flat_col`: int, bool, string, unit; strings since branch
`speed/reclaimstr`, below). genw's list-column caches (tally, ledger) fall
back to dump and load, unless `OL_WASM_RECLAIM_DROP=1` (UNPROVED, skip path
only). That prologue empties those caches and sets the flags row as genw's
load does, so the next step recomputes, as after a host reload.

#### Strings (2026-11-20, branch `speed/reclaimstr`)

`add_reclaim` takes `flat_col` schemas; the reclaim function is the same
code. Proved, closed under the global context, no new trust
(`add_reclaim_sound`, `wasm_reclaim_sound`, `wasm_run_sound_r`):

- `GirWasmReclaimRun.cM` has payload facts (`pays`): every payload lies
  apart from every capacity, and is either copied (`inside D d`) or where
  the copy's `OP` puts it (outside the destination), and not yet scanned
  while the flag is 0. `OP` is `p + n <= G` for copy 1 and
  `G <= p /\ p + n <= d1` for copy 2: that is what bounds an old payload
  below the new top, a zero-length one's pointer included.
- `cM_str` is one `keep_str` that fits: `ctabF_patch` for the scanned
  table, `ctabF_union3` for the others, whose footprints avoid the
  scanned capacity and the free gap (`ctabF_flat`: a flat table's
  footprint is its capacity and its payloads). The scan is
  `GirWasmCarriedTab.keep_tab_wp` with the row invariant `rowK`
  (`str_step`, `fields_step`, `scan_wp`).
- The frame is now every byte outside the headers, the destination and
  the initial capacities, because `keep_tab` patches a kept table's
  fields in place; the data segments lie outside all three.
- The empty-destination case does not arise: the copy assumes each
  initial capacity lies wholly below the destination or wholly above it
  (`Pos0`, true of both copies), so the cursor is never inside a kept
  table's rows, even for an empty string.
- `GirWasmReclaimSound.ready_of` rebuilds `carried_ready` from these:
  `ctabF_lim` with the payload ends, `cown`'s cross-table footprints by
  `ctabF_flat`, and `ins_payloads_out` from the payloads' separation
  from the capacities.

The host's copy-1 room (`girwasm.ml`, `maybe_reclaim`) adds every
string's bytes to the capacities, summed in place over each row buffer
(`Wasmrt.mem_sum32`). Copying the rows out to OCaml first cost about as
much as the reclaim (inbox 1.4 of 2.8 ms, feed 3.6 of 6.1 ms; one launch
each). `OL_WASM_PROF=1` splits each in-module reclaim into the room and
the call.

Measured at N=1000, binary 6d55aba, baseline the same binary with
`OL_WASM_RECLAIM_MODE=host`. Each row is the median of three alternating
benchq launches (`-Kind headless -Cores 2`, the container pinned by
`speed_pin.sh` to the core benchq gave), with outputs checked by appbench
(`scratch/reclaimstr/ab.sh`, `bench_driver.sh`, `summarize.py`); the
machine was shared, with other agents' builds and tests running.
Columns: trace average per tick in us, reclaims in steps, us per reclaim
(before and after), then the in-module reclaim's room and call in us.

| Path | Profile | Per tick | Reclaims | Each | Room + call |
|---|---|---:|---|---:|---:|
| skip (`wasm-skip`) | inbox-change | 146 to 42.0 | 23/2,145 to 123/8,385 | 10,214 to 1,704 | 187 + 1,516 |
| skip | feed-change | 12,865 to 9,476 | 12/156 to 24/156 | 29,643 to 2,433 | 96 + 2,335 |
| default (`wasm`) | inbox-change | 540 to 502 | 7/585 to 11/585 | 12,060 to 909 | 24 + 882 |
| default | feed-change | 18,041 to 15,337 | 13/156 to 25/156 | 32,668 to 2,552 | 172 + 2,378 |

The call is now the floor: two copies, each one `keep_str` step with a
`memory.copy` per string. feed carries 100,000 posts with a title each,
so a reclaim copies 200,000 strings: about 10 ns a string, plus the row
buffers. Halving it needs one copy per reclaim; under 1 ms for feed also
needs a cheaper string copy than a `memory.copy` call each (#301: one
copy per reclaim, by a proved scan that finds whether everything lies
above room for a single downward copy; #302: a cheaper string copy).
Reclaims also dominate inbox-change's skip trace (123 of them, 1.7 ms
each, over 8,385 steps of 17.6 us), so the threshold (#289) matters as
much.

Friendzi (20 lobbies, 438 ticks, wasm-skip, `scratch/reclaimstr/fz_check.sh`)
agrees with `tick` fused and unfused. At the default threshold that run
never reclaims; with a reclaim after every step (`OL_WASM_RECLAIM=1`) all
437 reclaims ran in the module, about 42 us each, and it still agrees.
The forced-reclaim smoke run over every appbench profile
(`scratch/reclaimstr/smoke2.sh`) checks every tick; at scale 3 a few calls
return 0 (copy 2 does not fit below the old top) and fall back.

Measured at N=1000. Each row is the median of three alternating benchq
launches, with outputs checked by appbench (`scratch/reclaim/ab.sh`,
`bench_driver.sh`). The binary was 838eaf6; the baseline is the same
binary with `OL_WASM_RECLAIM_MODE=host`, whose module is byte for byte
7ac0a4f's. The container was pinned to CPU 5, because another agent's
benchmarks held CPU 3; the machine was shared. Columns: trace average per
tick in us, then reclaims in steps, then us per reclaim, before and after.

| Path | Profile | Per tick | Reclaims | Each |
|---|---|---:|---|---:|
| skip (`wasm-skip`) | stock-change | 631 to 40.0 | 97/845 to 845/10,985 | 4,753 to 36.9 |
| skip | sales-change | 956 to 247 | 32/390 to 146/1,326 | 8,295 to 122 |
| skip | tally-change | 38,700 (falls back) | 52/130 | 25,278 |
| skip, `OL_WASM_RECLAIM_DROP=1` | tally-change | 38,700 to 28,695 | 52/130 | 25,278 to 476 |
| skip, `OL_WASM_RECLAIM_DROP=1` | ledger-change | 48,513 to 44,843 | 52/156 | 26,528 to 613 |
| default (`wasm`) | stock-change | 1,472 to 883 | 39/338 to 39/507 | 4,994 to 60.8 |
| default | sales-change | 2,377 to 1,418 | 19/234 to 25/234 | 9,543 to 243 |
| default | ledger-change | 63,084 to 57,904 | 13/156 to 25/156 | 20,493 to 482 |
| proved (`wasm-proved`) | stock-change | 1,972 to 800 | 84/338 to 84/507 | 4,915 to 61.6 |
| proved | sales-change | 3,127 to 1,342 | 39/156 to 129/390 | 8,499 to 156 |

Notes:
- Step counts differ because appbench repeats faster cycles more often.
- After an in-module reclaim the live size has no load image in it, so
  the threshold (twice the live size) is lower and reclaims come more
  often (ledger: 25 against 13).
- tally and ledger still recompute every stratum after a drop reclaim, as
  after a load. Most of their tick is the aggregate recompute (step 4).
- inbox, feed and Friendzi carry strings: they reclaim in the module
  since branch `speed/reclaimstr` (above).
- An earlier series on the e2a2ca5 binary, pinned to CPU 3, gave the
  same picture: stock skip 618 to 42.5 us per tick, sales skip 1,000 to
  274.

### Step 8 started: symbols (2026-11-20, branch `speed/symbols`, W8)

String columns the program reads only by equality are carried as
integers. Opt-in: `OL_WASM_SYMBOLS=1` on top of `OL_WASM_SKIP=1`
(`OL_WASM_SYMBOLS_DIAG=1` prints the columns, `=2` the analysis's rounds).
It stays opt-in until #257's step obligation (`step_prefix_tables_w`) closes (closed 2026-11-24, #257 part 6).

**The renaming.** `sg` is any involution on values (`sg (sg v) = v`) that
maps each string of at most 7 bytes to its `pack`: its bytes plus one as
base-257 digits, the first the lowest, so at least 0 and below 2^57
(`sg_short`). An involution, not a host table, because the theorem needs
both directions (the renamed program's consequences pulled back), and an
involution makes the image of a set its preimage. Short strings are packed
because a program may compute a string into a symbol column (Friendzi's
lobby code is `code_of(mix(rid, c))`, guarded by `len(l) == 5`), and the
module can compute `pack` itself (`pk_e`: 7 `OByte`s, no new primitive). A
string of 8 bytes or more cannot be packed into an `i64` injectively, so
the host's table (`Wasmsym`) gives it `-(1 + index)`. It only grows, so
each answer it gave is the final table's. A rule may therefore put a
computed string into a symbol column only when it proves the string short.
`sg_pack` (`sg_pack_inv`, `sg_pack_short`, `sym_tick_pack`) shows the
hypotheses can be met. The host's `sg` is `sg_pack` with the table's
strings swapped with the negative integers. That it is an involution is
trusted glue.

**The analysis (`Symbols.sym_cols`).** It starts from every `TStr` column
and gives columns up until each rule is `rule_ok` (a greatest fixpoint,
`refine`, at most one round per column). The result is then checked
(`sym_ok`), with no columns as the fallback, so `sym_cols_ok` holds of
every program. A rule's symbol variables are those at a symbol column of a
body atom. Each must sit only at symbol columns. It may appear in an
expression only as one side of `=` against another symbol variable or a
constant (`sym_eq`; the constant is renamed). It may be bound by `x = y`
or `x = constant`. No binder may share its name. An aggregate's value
column is never a symbol. A symbol column in a head takes a symbol
variable, a constant, or a variable the body bounds to at most 7 bytes by a
guard (`len(x) == k`, `<= k`, `< k`, with k at most 7). The last is
allowed only in a rule that already creates values (`generative`), so the
stratification check is unchanged. It is rewritten to `pk_e x`.
`sym_prog sg C p` renames the constants, packs those heads, and makes those
columns' declared types `TInt`.

**Theorems (all "Closed under the global context").**
- `Symbols.consequence_ren`: a rule's consequences over a set, renamed
  (`rnf`), are the renamed rule's consequences over the renamed set.
- `Symbols.tick_ren`: from corresponding sorted states, the renamed
  program's tick succeeds exactly when the program's does (at the same
  fuel: rounds correspond one to one, `saturate_ref_ren`), with
  corresponding next state and outputs.
- `Symbols.sym_tick` (headline): `tick` commutes with the renaming up to
  sorting, both ways: `s2' = norm (map rnf s')`, `o2 = norm (map rnf o)`,
  and back.
- `Symbols.sym_cols_ok`: the analysis is sound.
- `SymbolsGir.gens_tick_spec` / `gens_load_spec`: `genwx_tick_spec` and
  `genwx_load_spec` for the program, through the code of the renamed
  program (reordered when `ord`, as genwo is: `tick_orp`) and a host that
  renames inputs and renames results back (`norm (map rnf ...)`).
- `SymbolsWasm.wasm_run_sound_sym` / `wasm_load_run_sound_sym`:
  `wasm_run_sound_w` / `wasm_load_run_sound_w` for the renamed program's
  module (`wasm_compile_w fuel (orp ord ps)`), with the premise `step_prefix_tables_w` (a Section
  hypothesis until #257 part 6, now closed): any number of ticks, renamed back, agree with the program's
  `tick` (`ticks_agree_sym`).

**The host.** `Girwasm.prepare_symbols` compiles genwo's code of
`sym_prog sg (sym_cols p) p`, that is genwx of the reordered renamed
program (`SymbolsGir.gens_by true`, which checks `wf_prog` of both
programs; `~order:false`, genwx on the bodies as written, for appbench's
`OL_WASM_ORDER=0`). It registers that module under the program's own genwo
code (the server's `KW` since perf/speed 8336794), so `GirServer`, appbench
and the reference paths are unchanged. `symbols_carried` renames each tick's input slots and the loaded
state on the way in, and the step's and the dump's rows back, each slot
sorted again (`Wasmsym.slots`, trusted glue equal to `norm (map rnf
...)` slot by slot). The module's own reclaim (dump and load inside the
instance) stays in the renamed space. Coupling with the reclaim work: a
symbol column is a word column (8 bytes, no string payload), so the
in-module reclaim moves those rows by copy 1. Interned strings are not in
the arena at all.

**Measured (2026-11-20, shared machine: other agents' builds and
benchmarks ran throughout, so the timings are noisy; the instruction
counts are not).** Friendzi, `fzprof friendzi.ol L 8 2`, skip path
unfused (`OL_WASM_VARIANT=p`, `OL_WASM_PROF=1`, one launch each through
`benchq -Kind headless -Cores 2` and `speed_pin.sh`):

| | 10 lobbies off | 10 lobbies on | 50 lobbies off | 50 lobbies on |
|---|---:|---:|---:|---:|
| Wasm instructions | 136.7 M | 82.9 M | 2,350 M | 1,155 M |
| `f1` (string compare) | 38.9% | 2.9% | 49.4% | 2.1% |
| module step (us) | 170 (median of 3) | 139 (median of 3) | 473 | 266 |

String-keyed binary searches became integer ones (`PBsearch [arr<(int,
...)>; int]`). What is left at 50 lobbies is the next-state table rebuilds
(`PArr(PMergeRows(...))`, about 20%), grouping (`PSortPairs`, 7.5%) and
the binary searches (about 20%): delta states and per-lobby strata (steps
3 and 7).

Mean tick per event, same-launch ratio to incr. Six launches in two sets
of three, backend order rotated (`scratch/symbols/fz_run.sh`,
`fzparse.py`). `skip` and `skipf` are without symbols, `syms` and `symfs`
with them:

| | skip | skipf | syms | symfs |
|---|---:|---:|---:|---:|
| 10 lobbies, launches 1-3 | 1.03 | 1.26 | 1.26 | 1.22 |
| 10 lobbies, launches 4-6 | 1.27 | 1.84 | 1.01 | 1.13 |
| 10 lobbies, all six | 1.14 | 1.51 | 1.14 | 1.18 |
| 50 lobbies, launches 1-3 | 1.54 | 1.26 | 1.03 | 1.02 |
| 50 lobbies, launches 4-6 | 1.08 | 1.12 | 0.80 | 0.92 |
| 50 lobbies, all six | 1.37 | 1.19 | 0.97 | 0.99 |

The individual ratios ranged from 0.6 to 3.3 under the load. At 50
lobbies symbols took the skip path from above incr to about incr in every
launch. At 10 lobbies the module step is 18% shorter, but the launches
cannot tell the end-to-end tick apart from the skip path's. Agreement:
`OL_GEN=check FZ_INCR=check fzprof friendzi.ol 20 6 2` with
`OL_WASM_SYMBOLS=1`, unfused and fused: 438 of 438 ticks equal each,
nothing differs. 138 columns are symbols, among them the lobby code, which
the program computes with a length guard.

appbench, N=1000, `wasm-skip` without and with symbols (two launches each,
alternating; outputs checked before timing): acl-read 7.3 / 9.1 to 3.7 /
3.1 us, acl-revoke 13.7 / 17.1 to 6.1 / 4.3 (incr 7.5-10.3), inbox-change
152 / 130 to 18.3 / 14.4 (incr 4.1-4.4), inbox-read 4.9 / 4.5 to 4.0 /
4.0, join-good 4.5 / 2.0 to 2.5 / 2.3. join-bad did not change (body
order). `APPBENCH_BACKENDS='wasm-skip wasm-skip-fused' OL_WASM_SYMBOLS=1
bash bench/apps/docker.sh check` passes, all 20 profiles. acl (15
columns), inbox (2) and join (2) use symbols; the other apps have none.

**Open (next steps, in order):**
- The host glue is trusted: `Wasmsym.sg` is an involution, and
  `Wasmsym.slots` is `norm (map rnf ...)` slot by slot. Extracting the
  slot renaming from Rocq would leave only the table trusted.
- The table only grows. Every distinct string of 8 bytes or more seen at a
  symbol column stays, and Friendzi's `ws_msg.text` is one. Rebuilding the
  table at a reclaim would bound it: dump and decode, then a new table with
  the program's constants interned again in the same order, so the
  module's constants keep their ids, then encode and load.
- Composition with `GirServer`: the symbols module is registered under the
  program's own genwx code, so `gst_tick_spec` covers it only through the
  hook. A `KS` kind would carry the renamed tables in the proved dispatch.
- End to end it waited on #257's `step_prefix_tables_w` (closed, part 6), as
  `wasm_run_sound_w` does.

### Fusion on the skip path: measured, and its composition proved (2026-11-20, branch `speed/fuseproof`)

**Decision: ship the skip path unfused (#118); keep `OL_WASM_FUSE` opt-in.**
Fusion changes nothing on any program the proved skip path covers today,
and the one program where it pays (Friendzi, 4-6% of the module's
instructions) is covered by neither the unfused nor the fused composition.
The fused composition is now proved all the same (below), so turning fusion
on later needs only its own provenance premise, not new end-to-end work.

What fusion does on the skip path (`OL_WASM_FUSE_DIAG=2`, which prints per
stage of `fuse_lines true` the step definitions it rewrites; the stages
compose to `fuse_lines true` on every program checked):

| Program | Step definitions | Rewritten | Fused module = unfused | Proved composition (`wasm_compile_w`, `_wf`) |
|---|---:|---|---|---|
| inbox, sales, stock, jobs, acl, feed, join-good, join-bad (14 profiles) | 27-74 | none | yes, byte for byte | compiles |
| tally, ledger, blog (6 profiles) | 72-92 | none | yes, byte for byte | refuses: 2-4 of 10-13 carried schemas are list-column caches |
| Friendzi | 932 | 2: def 603 (chain/join), def 511 (group point) | no | refuses: the compiler at `proved_lib_st` (three instances missing, and one `glet` refused; below) |

`GirRetain.retain_prog` (applied after fusion off the proved profile)
rewrites nothing on any of them.

Friendzi, instruction counts (`OL_WASM_VARIANT=p`, the module's
instructions over the run; repeated runs give the same count to the
instruction): `fzprof friendzi.ol L 8 2`, `OL_WASM_SKIP=1`,

| Lobbies | unfused | fused | fused/unfused |
|---:|---:|---:|---:|
| 10 | 136,647,080 | 131,162,266 | 0.960 |
| 50 | 2,350,064,840 | 2,214,789,706 | 0.942 |

Tick time per event (count-weighted mean over the event kinds; three
benchq launches of three interleaved reps each, order alternated, pinned
by `speed_pin.sh`; unfused against fused, medians of the nine runs each):
0.392 against 0.324 ms at 10 lobbies (same-rep fused/unfused median
0.87, runs 0.57-1.52), 0.502 against 0.495 at 50 (median 0.96, runs
0.88-1.29). Every run ran all its ticks through the module (280 and
1,378). On this shared machine single runs swing 0.57-1.52 against
their neighbour in the same launch, so the counts are the measure.

Apps, N=1000, trace average (us), median of five launches (seven for
blog), both backends in each launch (each profile runs both in turn), the
order alternated per round; every launch checked every case and every
timed output. The modules are byte for byte the same (all 20 profiles,
`phase.sh`'s module comparison), so these ratios are noise: the machine's,
and possibly the host heap the fusion pass leaves behind at compile time
(appbench runs the module in-process). Blog's two profiles drifted in
opposite directions for five rounds, then not:

| Profile | wasm-skip | wasm-skip-fused | fused/unfused, same launch: median (range) |
|---|---:|---:|---|
| acl-read | 6.99 | 7.80 | 1.01 (0.96-1.17) |
| acl-revoke | 15.20 | 14.24 | 1.03 (0.63-1.04) |
| blog-change | 42,105 | 51,676 | 1.23 (0.88-1.46) |
| blog-read | 19,317 | 18,013 | 0.92 (0.68-0.95) |
| feed-change | 11,949 | 11,209 | 0.95 (0.93-1.08) |
| feed-read | 20,736 | 23,267 | 1.04 (0.97-1.17) |
| inbox-change | 121 | 137 | 1.05 (0.90-1.14) |
| inbox-read | 4.43 | 4.34 | 0.99 (0.88-1.01) |
| jobs-claim | 4.87 | 4.83 | 1.01 (0.82-1.05) |
| jobs-idle | 7.50 | 7.47 | 0.98 (0.96-1.25) |
| jobs-ready | 7.76 | 7.92 | 1.00 (0.95-1.03) |
| join-bad | 1.84 | 1.87 | 1.02 (0.86-1.15) |
| join-good | 1.90 | 1.97 | 1.06 (0.79-1.17) |
| ledger-change | 55,694 | 52,783 | 0.99 (0.79-1.26) |
| ledger-read | 2.03 | 2.15 | 0.94 (0.81-1.33) |
| sales-change | 250 | 249 | 1.00 (0.95-1.02) |
| sales-read | 53.33 | 55.08 | 1.01 (0.96-1.20) |
| stock-change | 42.18 | 43.16 | 1.03 (0.97-1.20) |
| tally-change | 44,641 | 41,303 | 1.01 (0.86-1.16) |
| tally-read | 1.40 | 1.59 | 1.14 (0.88-1.28) |

**The composition (`theories/GirWasmSkipWFused.v`, closed).**
`wasm_compile_wf` is `GirWasmEndToEndW.wasm_compile_w` with genwx's step
put through `fuse_lines true ni` (`genwxf_checked`: `fuse_gc` of
`genwx_checked`'s code), at `proved_lib_st`. `fuse_lines_ok` (a
refinement: when the fused program returns, the original returns the same)
gives the GIR side (`fuse_gc_tick`, then `genwx_tagged_tick_spec`). The
generic step theorems (`step_sound_v`, `step_suffix_save_view_fr`) take of
a generator its code's shape: `okA`/`no_ins` of the definitions and the
main, the main a tuple ending in one global per carried table, and each of
those globals a slot of genw's kinds (array, or a projection of an `XIf`
whose else branch has a view there). These are not proved of the pass:
`genwxf_checked` checks them (`fshape_ok`, boolean, with `tab_slot_b` etc.
proved to imply the `Prop` versions) and refuses the fused code otherwise;
the check passes on all 20 app profiles and on Friendzi. Fused code's
`PAppend`, loops, `PCmp` and group folds need nothing new: the compiler
types them at `proved_lib_st` like any other primitive, and
`proved_lib_st_ok`/`_okF` cover their instances.
- `wasm_load_sound_wf`: closed. The module's load is genwx's
  (`load_genwf_ready` repeats `GirWasmSkipWLoad.load_genw_ready`'s proof
  for a generator whose load, dump and carried tables are genwx's; a
  generalization of `load_genw_ready` over the generator would remove the
  copy).
- `wasm_step_sound_wf`, `wasm_run_sound_wf`, `wasm_load_run_sound_wf`:
  closed but for `step_prefix_tables_wf`, `step_prefix_tables_w`'s
  statement at `step_pre_wf` (an explicit argument, as in
  `GirWasmEndToEndW`).

The two premises are the same statement about two generators. Where
fusion rewrites nothing (every app profile) the fused code is genwx's, so
each instance of the fused premise is an instance of the unfused one. On
Friendzi the two rewritten definitions keep genw's table-producing
wrappers: 511 is `PArr(PMergeRows(PToList(g); PSortRows(with([nil]; ...))))`
(a merge birth with new rule code inside), 603 is a skipped stratum's
`XIf(g; glet(PArr(PMergeRows(...)); ...))` with a `join` rewritten inside
a rule. So if #257's proof of the premise (part 5's H2/H3: births and
`sime_r_all` for the code between them) reads the rule code under each
birth only through `okA`, it covers the fused code too once the births are
stated over a boolean check of the wrappers that `fshape_ok` can include.
That is the one change asked of #257 for the two to close together.

To flip the default to fused later: close `step_prefix_tables_wf` (above;
both compositions cover Friendzi since #291, below), and have the runtime
compile `wasm_compile_wf`'s code (genwo's, when #257 moves `wasm_compile_w` to
genwo: one line in `genwxf_checked`). Both `wasm_compile_w` and
`wasm_compile_wf` are extracted, so `OL_WASM_FUSE_DIAG=1` reports per
program whether the proved compositions compile it and why not. (Done
for the runtime side since #295: with `OL_WASM_SKIP=1 OL_WASM_FUSE=1` the
module run is `wasm_compile_wf fuel (ord_prog p)`'s where it compiles;
"The skip path runs the proved composition's module", below.)

Checked (`scratch/fuseproof/phase.sh`, at c4c4af6): the Rocq build with
the extraction regenerated (additions only), dune `@check` and the whole
runtime, `dune runtest`, the skip modules of all 20 profiles (fused =
unfused for 20 of 20), `bench/apps/docker.sh check` on `wasm-skip` and
`wasm-skip-fused` (40 of 40 checked), and Friendzi agreement
(`OL_GEN=check FZ_INCR=check fzprof friendzi.ol 20 6 2`, fused and
unfused: 438 of 438 ticks through the module, each equal to `tick`).

Scripts: `scratch/fuseproof/` (`ab_fuse.sh`, `ab_fuse.py`, `fz_bench.sh`,
`fz_run.sh`, `fzsum.py`, `fz_instr.sh`, `app_diag.sh`, `phase.sh`).

### Status of step 3, `gend` (2026-11-20, branch `speed/gend`)

Built as designed (representation C): `theories/GirDeltaSub.v` (the reads)
and `theories/GirDelta.v` (the generator and its proofs), opt-in as
`OL_WASM_DELTA=1` with `OL_WASM_SKIP=1` (backends `wasm-delta`,
`wasm-delta-fused`; `wasm-delta-ord` adds the unproved static body order,
measurement only).

- Reads: `dsub D` rewrites code written against a table into code over
  its base and overlays. A scan (whole table or first-column window)
  whose body does not read the row's index becomes `ocore`: the overlay
  rows in the window, merged, are events; each event's place in the base
  is a `PRBsearch`; the base is scanned in index ranges between them, a
  removed row skipped, an added row run once. The rows reach the body in
  the table's order, so no permutation argument is needed. Any other read
  merges the table (`mat`). `dsub_ok`: under `orel` (each entry's base,
  overlays and `oinv` where the plain code has the table), when the
  rewritten code returns, the plain code returns the same value; the core
  is `segs_window` (the scan's rows are the window of `oview B P M`).
  Closed.
- Next state: `cgd_one` is cgk_one's code up to the removed rows
  (through `dsub`), then the added rows by `omem` (membership through the
  overlays), then `P' = (P \ R) ∪ (A \ M)`, `M' = (M ∪ (R \ P)) \ A`, the
  base as it is, and a compaction when `(|P|+|M|)² > 4|B| + 4096`. With
  input facts of the relation it is cgk_one's next table with empty
  overlays. `cgd_block` proves it from `cgk_one_ok` on a run of the plain
  code in the plain globals (`ovl_update` is the set algebra).
  `dnext_ok`: all states, delta and plain. Closed.
- Frame: `gend` is genw's frame (flags row as the last definition, every
  carried table a global, as genw since bcf26d8), carried tables genw's
  then each delta state's `P`, `M`. `crepd` is genw's `crepw` on `mview`
  (each delta state's table replaced by `oview B P M`) plus `oinv`.
  `gend_load_spec`: closed.
- Decision kept: no new Wasm instance or memory predicate was needed; the
  overlays are flat tables; every primitive gend emits already has an
  instance (`docker.sh check` passes all 18 profiles on `wasm-delta` and
  `wasm-delta-fused`).

Done in the second session (same branch):
- The tick: `gend_tick_spec` (GirDelta.v) is genw_tick_spec's proof with
  a ghost. After the step's prefix, `gupd Dov` replaces each overlaid
  table by the table its base and overlays stand for: each delta state's
  tick table (at `n + nc + i`) and its carried view (at `gv0 + j`).
  `gupd_orel` gives `orel` from the carried `oinv` and the tick's
  overlays (empty, with the whole table's length checked, when the inputs
  have facts of the relation). The strata run on the ghost (`dsub_defs`,
  `wstrata_ok`), the next state on the real globals (`dnext_ok`). The
  step's tuple reads only tables no entry overlays: a stratum sets its
  heads' tables at fresh globals (`wstrata_fresh`), so an output's or a
  cached head's table is never a base. `dnext_ops` and `novs_nth` place
  each delta state's next overlays among the carried tables.
  `gendx_load_spec` and `gendx_tick_spec` restate both on the program
  with equality indexes. Closed.
- Reads: `ocore` scans the base's window directly when both overlay
  windows are empty (`owin_empty`: each window's two bounds are equal),
  and between the events otherwise (`ocore_ev`); `ocore_ok` covers both,
  so `dsub_ok` is unchanged.
- Next state: a block that removed and added no row returns the tick's
  overlays themselves, not fresh copies (`cgd_upd`; `cgd_block` reproved).
- Body order (`theories/GirDeltaOrder.v`): `iord_rule` is `sord_rule`'s
  greedy order with one more cheap scan, a relation each of whose rules
  reads an input or such a relation (`inp_rels`: it has facts only on a
  tick with inputs). It reorders a rule only when fewer relations are
  read slowly and both orders type, so it is a `GirOrder.perm_rw`
  (`iord_perm_rw`). sales' and ledger's `next r(o, ...) :- r(o, ...),
  revised(o, a)` then read `revised` first and look `r` up by key.
  `iord_prog` applies it to genwo's program (`ord_prog`, which keeps
  that rule as it is); `tick_iord_prog` is `tick_map_rules` then
  `tick_ord_prog`. `gendo = gendx ∘ iord_prog`, with `gendo_load_spec`
  and `gendo_tick_spec`.
- Server: `GirServer` kind `KD` (`gmode` = gendo, `gtabs_ok` = `crepd` on
  `gendo_prog p`, `pre_in` = `ix_strip`); `gst_tick_spec` is unchanged and
  closed. server.ml picks KD for `OL_GEN_KIND=w` with `OL_WASM_SKIP=1
  OL_WASM_DELTA=1`; girwasm.ml and appbench compile gendo's code.

Measured (N=1000, `APPBENCH_TICK_US=1`, per-position medians of 11
cycles, then the median of 3 benchq launches with the backend order
alternating, `speed_pin.sh`, outputs checked against the reference
evaluator; shared machine), wasm-skip -> wasm-delta, us:

| Tick | wasm-skip | wasm-delta |
|---|---:|---:|
| stock writes (positions 0-12) | 2.1-5,715 (writes 176-5,715) | 1.0-1.9 |
| inbox marks | 25.0, 28.8 | 1.9, 1.9 |
| feed publish, retract | 1,355, 1,688 | 3.1, 31.0 |
| feed pages | 23,919, 24,832 | 22,677, 23,948 |
| feed last two ticks | 23.8, 3.1 | 26.0, 6.9 |
| sales price writes | 651, 13,149 | 319, 313 |
| sales reads after a write | 260, 380 | 273, 262 |
| tally-change reads | 69,855, 72,205 | 84,897, 82,314 |
| ledger-change reads | 112,653, 112,188 | 106,338, 106,821 |
| inbox-read | 3.8, 4.1, 3.1, 1.0 | 4.1, 4.1, 4.1, 1.0 |

Trace averages: stock 987 -> 2.1, inbox-change 157 -> 3.4, sales-change
1,340 -> 196, feed-change 12,364 -> 7,796, tally-change 47,017 -> 52,722.

Measured again after the second session (binary 8b89346; wasm-skip is now
genwo, wasm-delta gendo; both with the in-module reclaim; the same
method, `scratch/gend2/bench5.sh`, `summ5.sh`; the machine was loaded,
and the appbench check and the Friendzi run of this branch ran during the
launches), us per tick, position by position:

| Profile | wasm-skip | wasm-delta |
|---|---|---|
| stock-change | 77, 61, 2.9, 2.1, 88, 102, 2.1, 1.9, 133, 192, 4.1, 2.1, 1.9 | 2.1, 2.9, 1.9, 1.9, 1.9, 2.9, 1.9, 1.9, 2.1, 2.9, 2.1, 1.9, 1.9 |
| sales-change (writes at 0, 2) | 794, 332, 687, 323, 3.1, 1.9 | 2.1, 56, 3.1, 46, 1.9, 1.0 |
| inbox-change | 29.1, 6.0, 30.0, 6.0, 2.1 | 1.9, 5.0, 1.9, 5.0, 1.2 |
| inbox-read | 3.8, 4.1, 4.1, 1.2 | 4.1, 4.1, 3.1, 1.0 |
| feed-change | 1,424, 30,122, 1,979, 30,286, 24.8, 3.1 | 3.1, 27,797, 31.9, 28,283, 26.0, 5.0 |
| tally-change | 54.8, 103,377, 49,944, 92,246, 51,231 | 26.9, 80,297, 42,890, 81,368, 46,669 |
| ledger-change | 1,598, 122,351, 89,759, 135,183, 93,331, 35.0 | 6.9, 124,763, 83,058, 123,913, 85,019, 32.2 |

- Sales price writes: 2.1 and 3.1 us (the reorder); its reads after a
  write, 56 and 46 us, are the amounts collect scanning every purchase by
  account (no index on a relation that changes, step 6).
- Tally's reads are now under wasm-skip (80,297 against 103,377): the
  empty-window scan.
- Still slower than wasm-skip: feed's last two ticks (26.0 against 24.8,
  5.0 against 3.1: a step that changes nothing still carries two more
  tables per delta state), inbox-read's first read (4.1 against 3.8) and
  ledger's first read (124,763 against 122,351, within this run's noise).
- Reclaims on wasm-delta (`OL_WASM_PROF=1`, one launch per mode,
  `scratch/gend2/rc.sh`): stock 3 in 173,225 steps, all in the module, 118
  us each (host mode: 5, 7,882 us each); inbox 5 in 133,185 steps, 15,878
  us each, all by dump and load (string columns); tally 52 in 130 steps,
  45,228 us each, and ledger 36 in 108 steps, 60,467 us each, all by dump
  and load (genw's list-column caches); sales and feed none.

Final run, binary d3872ea (after the size guard below; the machine less
loaded than above), same method, us:

| Profile | wasm-skip | wasm-delta |
|---|---|---|
| stock-change | 56, 47, 2.1, 1.9, 67, 68, 1.9, 1.2, 90, 126, 2.1, 1.9, 1.0 | 2.1, 2.9, 1.2, 1.9, 1.9, 2.1, 1.0, 1.2, 1.9, 2.1, 1.0, 1.2, 1.0 |
| sales-change | 588, 310, 564, 311, 2.1, 1.9 | 1.9, 88, 4.1, 55, 1.9, 1.9 |
| inbox-change | 21.9, 6.2, 24.8, 6.0, 2.1 | 1.9, 5.0, 1.9, 4.1, 1.2 |
| inbox-read | 4.1, 4.1, 4.1, 1.0 | 4.1, 4.1, 4.1, 1.0 |
| feed-change | 1,056, 23,990, 1,315, 23,693, 16.0, 3.1 | 3.1, 23,345, 20.0, 23,858, 17.2, 4.1 |
| tally-change | 44.1, 73,965, 42,921, 72,986, 43,999 | 17.9, 78,804, 46,532, 82,479, 46,056 |
| ledger-change | 1,585, 103,393, 72,571, 105,178, 71,049, 20.0 | 6.9, 95,928, 64,340, 94,118, 65,756, 22.2 |

Here tally's reads are 6-13% slower than wasm-skip again (the run above
had wasm-skip under more load): a probe whose windows are empty still
makes four searches on the overlays (#307). Feed's last two ticks are
about 1 us slower (#306).

Friendzi: the extracted `dsub` rewrote a scan's body once per use, which
is exponential in the nesting of scans, and `oscan` repeats its body, so
gendo's code for Friendzi never finished. d3872ea rewrites the body once
and reads a body longer than `ocap` (300) over the merged table, but the
module is still too large: wasmtime refuses it ("WebAssembly translation
error", `fzprof friendzi.ol 2 2 1`, about 7 minutes) and the server falls
back, so the Friendzi agreement run does not exercise gend (#304: a scan
form with the body once).

#304 done (2026-11-24, branch `speed/gendfz`): Friendzi compiles under
gendo, and every Friendzi tick runs through the module (438 of 438, fused
and unfused, `OL_GEN=check FZ_INCR=check`, 20 lobbies x 6 players, 2
rounds).
- Why the module was refused: the GIR-to-Wasm compiler (`GirWasm.cexp`)
  gives every construct fresh locals and never reuses one, so the step
  function's locals grow with its code (about 0.7 per `gsize` node), and
  wasmtime refuses a function of more than 50,000 locals. genwo's step for
  Friendzi already has 34,215; `ocore` writes a scan's body five times
  (96 locals for a keyed scan before its body), and gendo's step had
  97,767. Counted by construct (scratch/gendfz/lprobe: cexp copied with
  each node's locals tagged), the rest of gendo's excess over genwo is the
  next-state code of 23 delta states (about 3,000: `XMatchL`, folds,
  `compact_test`'s arithmetic), unchanged here.
- Three more scan forms in `GirDeltaSub`, all proved (`oscan_core_ok`):
  `ocore1` (the body once: one loop over the events' items, 103 locals
  before the body), `olist` (a fold over the window's rows of B less M,
  merged with P; 8 locals for a whole table, 35 keyed) and `okey` (a keyed
  scan of one key: B's window less all of M, merged with all of P, each
  row's first column tested against the key; 19 locals, a plain keyed
  scan 14). `oform_of`/`okform` pick them: in a program with more than
  `olean` (16) overlaid tables, `okey` for a scan of one key and `olist`
  otherwise; else `ocore1` for a body longer than `ocap` (300), else
  `ocore`. The bench programs (at most four state relations) get the same
  modules as before (all 40 appbench modules byte-identical).
- Friendzi's step under gendo: 40,647 locals unfused, 40,630 fused (genwo
  34,215); module 2.42 MB (genwo 1.70).
- Compile time: the proved compiler appends each local to a list
  (`fresh`), O(locals^2) cells that die young; girwasm's `with_compile_gc`
  runs the compile with a 64 MB minor heap (OL_WASM_COMPILE_MINOR).
  `compile_carried_v` alone on gendo's Friendzi code: 58.0 s with OCaml's
  default minor heap, 23.1 s with 64 MB; then the encoder 0.7-1.2 s and
  wasmtime 15-27 s. A cold `fzprof friendzi.ol 2 2 1` (parse, compile,
  24 ticks; one pinned launch, shared machine): gendo 43.4 s unfused,
  45.7 s fused, genwo 26.6 s; without the minor heap 69.2 s and 42.0 s.
- Speed (fzprof, 8 players, 2 rounds, tick ms summed over events, median
  of 3 pinned launches, shared machine): 10 lobbies incr 93, wasm-skip
  143, with symbols 153, wasm-delta 167 (1.79x incr); 50 lobbies incr 693,
  wasm-skip 955, with symbols 841, wasm-delta 1,298 (1.87x incr, 1.36x
  wasm-skip). Instructions (`OL_WASM_VARIANT=p`), 50 lobbies: wasm-skip
  2.34e9, with symbols 1.15e9, wasm-delta 4.13e9: library function 1,
  which symbols all but remove (so the string compare under the merges and
  searches: 2.15e9 against 1.16e9), `PMergeRows` (+249M), `PMinusRows`
  (+110M) and the key test's string equality (+115M), against 76M fewer
  in the binary searches: `olist` and `okey` copy each scanned window and
  merge it with the overlays (all of P and M for `okey`). Direct scans
  (`ocore`) would avoid the copies but cost locals the compiler cannot
  give back. The November 25 run below measures symbols on gend.
- Open, from #304: locals in `GirWasm.cexp` reused once their scope ends
  (the step's locals would follow its nesting, not its size, and the
  direct scans would fit); `fresh` without the quadratic append (both
  change the proved compiler); for many delta states, a
  compaction threshold that keeps P and M small next to keyed windows.

### Delta integration and Friendzi measurements (2026-11-25)

The server and appbench can run the ordinary and kept-page delta
generators on symbol-renamed columns. On Friendzi, all 438 generated
ticks matched the interpreter with and without fusion (20 lobbies, six
players, two rounds).

The table gives total tick time in ms, excluding startup and outcome
checks. Each cell is the median of three separately launched, pinned runs
on a shared host. Each run used eight players per lobby and two rounds.
The runs alternated backend order. Lower is faster.

| Lobbies | Incremental interpreter | Skip | Skip with symbols | Delta | Delta with symbols |
|---:|---:|---:|---:|---:|---:|
| 10 | 52 | 103 | 77 | 99 | 100 |
| 50 | 498 | 719 | 625 | 900 | 788 |

At 50 lobbies, symbols reduced delta tick time by 12%. Delta with symbols
still took 1.58 times the interpreter's tick time. At 10 lobbies the
one-millisecond difference between the delta modes gives no evidence of
a speedup.

At 50 lobbies the instrumented Wasm modules each ran all 1,378 ticks.
Estimated instructions fell from 4.13 billion to 1.82 billion with
symbols. Library function 1 fell from 2.15 billion to 23.8 million.
With symbols, the largest remaining sites included the merge in step
definition 747 (218 million) and the integer-triple row merge primitive
(174 million). These counts come from separate instrumented runs.

For #305, `GirDeltaTagged.delta_tagged_tick` connects both delta
generators' tagged carried tables to the interpreter tick, including the
outputs, added facts and deleted facts. `delta_rep_length` establishes
their carried-table count. Both lemmas are closed under the global
context. The emitted Wasm still needs a proof of the origin of each
returned table reference or fresh allocation, followed by the load,
step and run theorems and the runtime path selecting that exact module.
Feed still pays for the extra carried tables on an unchanged tick.
Sales still needs the step 6 maintained indexes for reads after a write.

The integrated runtime passed 20 app profiles in each of five settings
(unfused, fused, pages disabled, symbols, fused with symbols). The
strict skip path replayed all 18 recorded programs with matching output
digests and zero traps. It compiled 13 programs unfused and 10 fused.
Four unfused refusals had carried list columns: arena (`lines#agg1`),
guestbook (`overall.used#agg2` and `per_name.used#agg1`), pad
(`count#agg1`) and shop (`total#agg1`). The fifth, textproc, needs
proved instances for byte, slice, find, repeat, split and string-list
reverse. Fusing also refused epochs, grid and todo. Refused programs
ran on the interpreter.

### Status of step 4, `genda` (2026-11-20 to 11-24, branch `speed/gendagg`)

Built and proved for `count` and `sum` aggregates (with their zero rule);
`min` and `max` are not served yet, so ledger's reads still recompute.

- Semantics (`GirDeltaAggSem.v`): a served aggregate is a collect rule over
  state relations (`Elab.expand_aggregates`' collect stratum) and its fold
  stratum. `strip` removes both strata; `tick_strip`: the stripped
  program's tick with the fold heads' facts among its inputs is the
  program's. `prs_patch`/`cnt_patch`: the next state's per-group counts and
  sums are the old ones, less the candidates' old pairs, plus their new
  ones, where the candidates are P's removed and added facts and the facts
  a changed fact of a negated relation may reach (`crit_link`, `xrule`).
- Code (`GirDeltaAggCode.v`, `GirDeltaAgg.v`): each aggregate keeps two
  flat carried tables, `S` (group, count, sum) and `H` (the fold head's
  rows). `genda` is gendo's code for the stripped program, with every
  global at or above the stores moved up (`vsh`) and each fold head's input
  rows read off its `H`, then one suffix per aggregate (`sgen`): the key
  table `K` of the changed negated facts, the reached facts `X` (`K` joined
  with `P`), the candidates before and after, their pairs through the
  overlays (`pairs_code` under `dsub`), `S` patched by `supd` per pair, and
  `H` rebuilt from `S` when a pair changed. The load (`lgen`) builds `A`'s
  table by the collect rule's code, one `S` row per group (sorted), and `H`.
- Proofs: `GirDeltaAggProof.sgen_ok`; `GirDeltaAggTick.genda_tick_spec`
  and `genda_load_spec`, stated as gendo's with `crepa` (gendo's `crepd` on
  the stripped program, then each store's `sinv`); `GirServer` kind `KA`
  (`gst_tick_spec`, `gst_built_ok` unchanged). All `Print Assumptions`
  closed.
- Runtime before the page composition: with `OL_WASM_SKIP=1 OL_WASM_DELTA=1` the server, girwasm.ml's
  `prepare_server` and appbench's `wasm-delta` run genda's code (KA);
  `OL_WASM_AGG=0` (appbench: `wasm-delta-noagg`) runs gendo's (KD).

Measured (binary da28e33, N=1000, `APPBENCH_TICK_US=1`, per-position
medians of 11 cycles, then the median of 3 benchq launches with the order
of the two Wasm backends alternating, `speed_pin.sh`, outputs checked
against the reference evaluator; shared machine: another agent's builds
and Friendzi runs were going). before = `wasm-delta-noagg` (gendo), after
= `wasm-delta` (genda), incr in the same launch; us per tick:

| Profile | incr | before (gendo) | after (genda) |
|---|---|---|---|
| tally-change | 5.0, 3.8, 5.0, 4.1, 2.1 | 18.8, 76,829, 45,390, 77,156, 45,916 | 3.1, 1.9, 3.1, 1.9, 1.9 |
| ledger-change | 7.9, 11.0, 8.1, 10.0, 2.1, 2.1 | 6.0, 94,224, 65,733, 98,537, 67,455, 21.9 | 114.0, 92,577, 31,779, 96,200, 33,175, 22.2 |
| blog-change | 4.1, 11.0, 2.1, 5.0, 6.0, 6.9, 3.1, 2.9 | 4.1, 110,182, 38,808, 28.8, 74,620, 62,163, 25.0, 6.0 | 45.1, 111,349, 19,139, 67.0, 77,598, 46,258, 28.1, 6.0 |
| sales-change | 4.1, 7.2, 4.1, 7.9, 1.9, 1.9 | 2.1, 65.1, 4.1, 59.1, 1.9, 1.9 | 2.9, 56.0, 4.1, 55.1, 2.1, 1.9 |
| tally-read, ledger-read | 1.0-1.2 | 1.0-1.9 | 1.0-1.9 |

Reclaims (`OL_WASM_PROF=1`, one launch each): tally 52 in 130 steps (30 ms
each) before, 0 in 133,185 steps after; ledger 52 in 156 steps before and
after (59 ms each after): its min and max strata keep genw's list-column
caches. Sales serves no aggregate (its collect is not a count or sum);
blog serves `posts_by` (count), not `latest` (max).

- Tally's reads after a write: 1.9 us, under incr's 3.8-4.1.
- Ledger's reads after a write are unchanged (92-96 ms): min and max are
  recomputed; the ticks after them halve (66 to 32 ms) since two of the four
  strata are served. Its writes are slower, 6.0 to 114 us, and blog's
  publish 4.1 to 45 us: `supd` filters, subtracts and merges the whole `S`
  per pair, and `H` is rebuilt from `S` (decoding and encoding every row)
  when any pair changed, so a write costs O(groups) (1,000 accounts).
- Not done: min and max stores; patching `S` and `H` per changed group.

As of November 25, `gendak` composes aggregate stores with ordered pages.
With `OL_WASM_SKIP=1 OL_WASM_DELTA=1`, the server and appbench prefer the
aggregate generator when it can serve a count or sum. They use `KAK`
(`gendak`) with pages enabled and `KA` (`genda`) with
`OL_WASM_PAGE=0`. When aggregates are disabled (`OL_WASM_AGG=0`) or the
aggregate generator declines, they try `KK` (`gendko`) if pages are
enabled, then `KD` (`gendo`). Blog can now keep both its page and its
author counts. A server regression test exercises all four settings
through publish, author, page and retract ticks.

### Status of step 5, kept ordered lists: `gendk` (2026-11-24, branch `speed/gendpage`, #282)

Built and proved, opt-in with gend: `OL_WASM_SKIP=1 OL_WASM_DELTA=1` runs
`GirDeltaPage.gendko` (gendo's program) unless `OL_WASM_PAGE=0`, in
appbench (backends `wasm-delta`, `wasm-delta-fused`; `wasm-delta-nopage`,
`wasm-delta-fused-nopage` run gendo), girwasm.ml's `prepare_server` and
server.ml (GirServer kind `KK`, falling back to `KD` when gendko does not
cover the program).

- What is kept (`theories/GirDeltaPage.v`): a page (`pspec`) is a
  singleton collect stratum `hc(rv, collect(T)) :- I(.., rv, ..), S(xs)`
  over a state `S` with flat columns, keyed by one column of an input `I`,
  whose tuple `T` is a nest of leaves (a column, or a constant minus an
  integer column) covering every column of `S`, and the only rule reading
  `hc`, a singleton window `hw(..) :- I(ws), hc(rv, xs), %el in
  enumerate(xs), binds, lo <= k, k < hi` (feed's and blog's
  `newest`/`entry`). Its kept list is the leaves of `S`'s rows as a sorted
  table, carried after gend's tables as a base and two overlays. The
  collect's head is never built (`kcoll`); the window (`kwin`) reads, per
  request row, the base's first `min(|B|, hi + |M|)` rows less `M` merged
  with `P`, then the positions between the bounds: O(window + overlays);
  at the step's end (`knext`) the kept list takes its source's delta (the
  step's own adds and dels of `S`, mapped and sorted) as `cgd_upd` does,
  compacting at gend's threshold. A tick whose inputs carry facts of `S`
  itself bails (the server falls back), as the window's check says.
- Proof: `crepdk` is `crepd` on gend's tables plus, for each page, `krep`:
  the kept base and overlays stand for the leaves of `S`'s rows, sorted.
  Since the leaves cover every column, a kept row determines its row
  (`kvals_inj`), so the kept list is a set and the delta algebra of the
  overlays (`ovl_update`) carries it; `TopK.sc_patch_list` was not needed.
  The window's facts are `GirDeltaPageSem.win_cons` (each request row's
  positions of the canonical list between its bounds, enumerate's slice)
  and `GirDeltaPageWin.kwin_row_ok` (one request row's code returns exactly
  those rows, from `prefix_oview`). `kstrata_ok` (each stratum of
  `kstrata`: a page's collect, its window, or `wstratum`'s), `knext_ok`,
  `gendk_load_spec` and `gendk_tick_spec` (`GirDeltaPageTick.v`:
  `gend_tick_spec`'s proof with the kept lists' invariant `KQ` through the
  strata and `knexts_ok` after the step); `gendko_load_spec` and
  `gendko_tick_spec` on gendo's program. `GirServer.gst_tick_spec` covers
  `KK`. All closed under the global context. The Wasm composition is #305's,
  as for gend's code: the kept lists are three more flat carried tables,
  read and written with primitives that already have instances.
- Measured, N=1000 (100,000 posts), us per tick, per-position medians of
  11 cycles, median of 3 benchq launches with the backend order rotated,
  `speed_pin.sh`, outputs checked against the reference; shared machine
  (other agents' benchmarks and this branch's test run alongside),
  incr / gendo (`wasm-delta-nopage`) / gendko (`wasm-delta`):

| Tick | incr | gendo | gendko |
|---|---:|---:|---:|
| feed pages 0, 1, 2, last | 5.0, 5.0, 5.0, 1.9 | 23,302, 21,414, 22,608, 23,087 | 2.9, 3.1, 3.1, 1.2 |
| feed publish, page, retract, page | 1.9, 6.0, 3.1, 6.0 | 4.1, 24,246, 21.9, 24,654 | 1.9, 3.1, 2.1, 3.1 |
| blog pages 0, 1, 2, last | 6.0, 6.0, 6.0, 2.1 | 29,393, 27,670, 29,337, 29,145 | 4.1, 3.1, 5.0, 1.9 |
| blog page after a publish | 10.0 | 105,687 | 112,182 |

  N=10k (1,000,000 posts), same method:

| Tick | incr | gendo | gendko |
|---|---:|---:|---:|
| feed pages 0, 1, 2, last | 5.0, 4.1, 5.0, 1.9 | 357,588, 320,516, 366,641, 368,757 | 4.1, 5.0, 5.0, 1.9 |
| feed publish, page, retract, page | 2.1, 6.0, 3.1, 6.0 | 3.1, 322,863, 20.0, 325,643 | 1.9, 4.1, 2.9, 3.1 |

  Blog at N=10k does not run on gend, with or without the kept lists: its
  first step traps (`unreachable`, at the default 1 GiB Wasm memory, about
  90 ms in) and still bails at 3.5 GiB (`OL_WASM_MAX_MEMORY`), so
  appbench reports "Wasm tick bailed (no fallback)" for both gendo and
  gendko; incr runs it (blog-read pages 6.0, 6.0, 6.0, 1.2).

  Blog's page after a publish is not the page: it recomputes `posts_by`
  (count) and `latest` (max) over every post (about 100 ms), and the next
  tick reclaims by host dump and load (`OL_WASM_PROF=1`: 52 reclaims in 208
  blog-change steps, 70 ms each; feed-change none). Both go with the
  aggregate stores of step 4 (#281).

### Friendzi on the proved skip path (2026-11-20, branch `speed/fzcover`, #291)

**Both proved compositions compile Friendzi** (`OL_WASM_FUSE_DIAG=1`:
"wasm_compile_w compiles; ... wasm_compile_wf compiles"; the two modules
differ, fusion rewrites definitions 511 and 603). What they lacked was
primitive instances only; `OL_WASM_FUSE_DIAG=1` now lists, for a
composition that refuses, every instance `proved_lib_st` lacks for its code (the compile continued with `mixed_lib`'s, as
`bench/wasmcover` does). Each is in `WasmLib.st_inst` now, with `inst_ok`,
`inst_okF` and `inst_okR` (`proved_lib_st_ok`, `_okF`, `_okR` closed):

| Instance | Proof | Code |
|---|---|---|
| `PUn chars [str]` | `WasmPrimChars` (`chars_inst`, `chars_instF`) | one allocation of 16 bytes a byte; each cell's string points into the argument |
| `PUn lower [str]` | `WasmPrimLower` (`lower_inst`, `lower_instF`) | a fresh string, filled from the last byte down |
| `PBin eq [list<bot>; list<bot>]`, `[list<te>; list<bot>]` and mirror | `WasmPrimListEq` (`listeq_st_ok`, `_okF`; `WasmLibStRAll.listeq_st_okR`) | the constant 1, or whether the other head pointer is 0 |
| `PSortRows ts [list<(str, list<bot>)>]` | `WasmPrimSortW` (`sortw_inst`, `sortw_instF`; `WasmLibStRAll.sortw_instR`) | the proved sort of list-column rows at the head's schema `map ty_gty ts` |
| `PCmp [str; str]` (the fused code only) | `WasmPrimCmpStr` (`cmp_ss_inst`) | the library's `f_strcmp`, sign-extended |

The sort at the schema also removes the merge `PMergeRows [vec<(str,
list<int>)>; vec<(str, list<bot>)>]` (#220): a collect column built from
`nil` only is typed `list<bot>` (`cexp` types `XNil` so), a value laid out
at a type is laid out at every join above it (`rflat_join`, `fsY_join`,
`fsR_join`), so the sort's argument widens to the schema and its result is
a vector of the schema, the type the merge's other side has.
`GirWasmCarriedStateAlloc.proved_st_sort_inst` and `sortrows_compile_inv`
state their list-column case without the argument's row type (their users
read only the column flags).

The "`glet` refused even with every primitive typed by `prim_rt`" of step
definition 443 was the list equality: the diagnostic's search did not
descend into `glet` (it does now); inside, a fold over `chars(v0)` compares
its accumulator's list with `nil`, at `list<bot>` in the first round and
`list<str>` after the join, and `prim_rt` types `eq` only on equal types.
No construct of the compiler refused it.

Checked: the Rocq build (all of #257's end-to-end files; extraction
changed by additions and moved definitions), dune `@check` and the whole
runtime, `dune runtest`; Friendzi agreement (`OL_GEN=check FZ_INCR=check
fzprof friendzi.ol 20 6 2`, `OL_WASM_SKIP=1 OL_WASM_RETAIN=0`, unfused and
fused): 438 of 438 ticks through the module at `OL_WASM_LIB=proved_ins`
and at the default library, each equal to `tick` and to `ist_tick`; at
each of the two the proved and the default library's modules are byte for
byte the same (every instance Friendzi's skip code asks for is now
answered by `proved_inst`/`st_inst`, which `mixed_lib` asks first).
`bench/apps/docker.sh check`: `wasm`, `wasm-skip` and `wasm-skip-fused`
checked on all 20 profiles; `wasm-proved` checked 9 and refused 11
(inbox, jobs, acl, tally, join: not compared with a run before #291, but the library only
gained instances, every old one answered as before, so the proved profile
accepts a superset of what it accepted).

Friendzi, unfused, instruction counts (`OL_WASM_VARIANT=p`, the module's
instructions over `fzprof friendzi.ol L 8 2`; repeated runs give the same
count): the proved library and the default one now compile the same module,
so the comparison is with the default library before #291 (bench `chars`,
`lower`, list `eq` and the bench sort and merge of `list<bot>` rows):

| Lobbies | before | after (proved = default) | after/before |
|---:|---:|---:|---:|
| 10 | 136,647,080 | 136,332,271 | 0.9977 |
| 50 | 2,350,064,840 | 2,347,688,178 | 0.9990 |

Where (50 lobbies): `lower` 22,820,392 to 21,937,074, `alloc` 25,693,438
to 24,654,160 (`chars` allocates once per string), the sort of the
`list<bot>` rows 18,382,172 to 18,485,623 (the proved sort compares the
empty list column); `f_strcmp` alone is 1.16 billion of the 2.35 (49%)
either way. `bench/wasmcover` on Friendzi (genh's code, the proved
profile): "proved yes; missing []".

Tick time per event (count-weighted mean over the event kinds, `fzprof
friendzi.ol L 8 2`, the binary before #291 at the default library against
the binary after at `proved_ins`; six benchq launches of three interleaved
reps each, order alternated per launch, pinned by `speed_pin.sh`, on a
shared machine with builds running): medians over the launches 0.179
against 0.195 ms at 10 lobbies, 0.415 against 0.459 at 50; per-launch
after/before 0.94-1.34 (median 1.068) and 0.89-1.16 (median 1.051). The
noise control, the same binary at `proved_ins` against the default library
(byte-identical modules, three launches), gave 0.938-1.067 (median 0.962)
and 0.922-1.053 (median 0.963). So the medians put the proved module
5-7% slower, inside a per-launch spread twice the control's, while the
deterministic counts have it executing 0.1-0.2% fewer instructions and
the module-only step time (`OL_WASM_PROF=1`, 50 lobbies, four pairs) went
both ways (after/before 1.017, 1.062, 0.863, 1.080; 5 reclaims each); a
real slowdown, if any, is not located by these measurements. Every run ran
all its ticks through the module (280 and 1,378).

Scripts: `scratch/fzcover/` (`repro.sh`, `fz_check.sh`, `fz_instr_all.sh`,
`fz_run.sh`, `fz_bench.sh`, `fz_ctrl.sh`, `fzsum.py`, `fzlaunch2.py`, `combo4.sh`).

### The skip path runs the proved composition's module (2026-11-24, branch `speed/runproved`, #295, #286)

**Status.** With `OL_WASM_SKIP=1` (still opt-in) and `OL_WASM_LIB` unset,
the skip path runs exactly the module of `GirWasmEndToEndW.wasm_compile_w
fuel (ord_prog p)` (with `OL_WASM_FUSE=1`, `GirWasmSkipWFused.wasm_compile_wf`)
whenever that compiles the program: 14 of the 20 app profiles and
Friendzi. The module is the one `GirWasmOrdHost` proves the run theorem
for (the reclaim appended and `ctop` exported, ticks and reclaims
interleaved, for `tick fuel p`), given #257's open prefix obligation.
Elsewhere the skip path falls back to genwo's code at the mixed library,
as before, and says why. On every program measured the proved module is
byte for byte the mixed library's, so running only proved code costs
nothing.

**What runs on each Wasm path** (`girwasm.ml`'s `prepare_server`,
appbench's `wasm` engine, `server.ml`'s `gen_mode`):

| Path (env) | Code | Library | Rewrites | Module | Theorem |
|---|---|---|---|---|---|
| `wasm` (`OL_GEN_KIND=w`) | `genh_checked` (KH) | `mixed_lib` (+ `Desktop_prims`, A/B knobs) | `OL_WASM_FUSE` passes, then `GirRetain.retain_prog` | `compile_carried`, or `Structured_codegen` when a row result has a list column; reclaim appended (or `genw_reclaim_drop`); `ctop` | none for the whole (components only) |
| `wasm-proved` (`OL_WASM_LIB=proved`) | `genh_checked` | `proved_lib_st` | none | `GirWasmEntry.wasm_compile` + `with_reclaim` + `ctop` | `GirWasmEndToEnd`, `GirWasmEndToEndReclaim.wasm_run_sound_r` |
| `wasm-skip` (`OL_WASM_SKIP=1`) | `GirOrder.genwo` (KW) | `proved_lib_st` | none | `skip_host (wasm_compile_w fuel (ord_prog p))`: + reclaim + `ctop` | `GirWasmOrdHost.skip_load_run_sound_wo`, `host_fresh`; the host's side `GirWasmHostGlue.glue_life_sound_wo` (#149); given #257's `step_prefix_tables_w` |
| `OL_WASM_SKIP=proved` (#149) | as `wasm-skip` | `proved_lib_st` | none | as `wasm-skip`; where the composition refuses, or a setting below is set: no module, the interpreter | as `wasm-skip` |
| `wasm-skip-fused` (`OL_WASM_FUSE=1`) | `fuse_gc` of genwo's, `fshape_ok` checked | `proved_lib_st` | `fuse_lines true` | `skip_host (wasm_compile_wf fuel (ord_prog p))` | `skip_load_run_sound_wfo`; given `step_prefix_tables_wf` |
| skip fallback (the composition refuses, or a setting below) | genwo's | `OL_WASM_LIB`'s, `mixed_lib` by default | `retain_prog` | as before #295 | none |
| `wasm-delta` (`OL_WASM_DELTA=1`) | `GirDeltaOrder.gendo` (KD) | `mixed_lib` | `retain_prog` | `compile_carried_v` (or `Structured_codegen`) | GIR side only (`gendo_tick_spec`); Wasm side is #305 |
| symbols (`OL_WASM_SYMBOLS=1`) | `SymbolsGir.gens` of genwo's | `mixed_lib` | renaming | as the skip fallback | `SymbolsWasm` relative to #257 |

**The runtime change** (`prepare_skip`, `skip_proved`, `skip_env_refusal`,
`skip_comp_prog`, `w_refusal` in `girwasm.ml`). `prepare_skip` applies the
composition to `ord_prog p` and, when it compiles, builds the module with
`theorem_module` (the proved profile's: `add_reclaim`, then the `ctop`
export). Before running it, it checks that the composition's code is the
code the server's hooks are registered under (genwo's; fused, `fuse_gc` of
it) and that the row results are flat, and it runs the module on the proved
profile's host side (`instantiate_carried ~proved`: no `Structured_codegen`
layouts; an input relation with a non-flat column is passed only empty).
`OL_WASM_DIAG` (any value) prints `wasm skip: proved wasm_compile_w (at
ord_prog p)` or `wasm skip: fallback: <why>`. appbench always prints the
same as `APPBENCH_SKIP_MODULE`, and `ol run` adds it to its startup line.
These settings fall back, and the line names them: `OL_WASM_LIB` set
(`mixed` is the A/B control, run.sh backends `wasm-skip-mixed` and
`wasm-skip-fused-mixed`), a mixed-library knob (`OL_WASM_GROUP`, `_GFOLD`,
`_TABFOLD`, `_APPEND`, `_CLOSURE`), `OL_WASM_FUSE` other than 0 or 1 (the
reach cache's `rc` included), `OL_WASM_FUSE_ONLY`/`_EXP`,
`OL_WASM_RETAIN=1`, `OL_WASM_KEEPVIEW=0`, `OL_WASM_OUTLINE=1`,
`OL_WASM_VARIANT=a`. `OL_WASM_VARIANT=c`/`p` instrument the proved module
(counters only), and the line says so. `GirRetain.retain_prog` is not
applied to the proved module, because no composition covers it (it
rewrote nothing on any program measured on this path); the fallback keeps
it. When #296 restates `wasm_compile_w` for genwo, `skip_comp_prog`
becomes the identity (one line; the module bytes stay the same).

**The theorems.**
- `GirWasmOrdRun` (3ff3e99): `wasm_run_sound_wo`, `wasm_load_run_sound_wo`
  (and fused `_wfo`) are `wasm_compile_w fuel (ord_prog p)`'s run
  theorems, stated for `tick fuel p` (`ticks_agree_ord`, from
  `GirOrder.tick_ord_prog`).
- `GirWasmOrdHost` (new): the module as the host runs it, `skip_host W =
  add_export (wp_module (with_reclaim W)) ("ctop", EGlobal 1)`. It is
  `theorem_module`'s module, so the bytes run are its encoding.
  - For any composition whose module is `compile_carried_v`'s, given its
    load and step theorems: `host_export` (every other export is `W`'s,
    with the same invocations: `invoke_add_export`, `invoke_add_func`,
    `export_below_v`); `host_reclaim` (a reclaim keeps the state held:
    `add_reclaim_sound`); `host_instantiate` and `host_fresh` (instantiation
    gives an instance `load` may be called on: `fresh_v`, `wasm_fresh` for
    `compile_carried_v`); `holds_w_loadable` (an instance that holds a state
    may be loaded again); `host_run_sound` and `host_load_run_sound` (any
    run of ticks with in-module reclaims between them, `host_run`, agrees
    with `tick`).
  - At `wasm_compile_w` and `wasm_compile_wf` of `ord_prog p`:
    `skip_run_sound_wo`, `skip_load_run_sound_wo`, `skip_run_sound_wfo`,
    `skip_load_run_sound_wfo`, for `tick fuel p`.
  - `Print Assumptions` of all eight headline statements: closed under the
    global context. The run theorems take #257's `step_prefix_tables_w`
    (`_wf`) as an explicit hypothesis, as `wasm_step_sound_w` does. #296's
    genwo composition can reuse the generic part as it is.

**Which programs run the proved module** (`APPBENCH_SKIP_MODULE`, the same
unfused and fused):

| Program | Module | Why |
|---|---|---|
| inbox, sales, stock, jobs, acl, feed, join-good, join-bad (14 profiles) | proved | |
| tally (2 profiles) | fallback | `wasm_compile_w` refuses: 2 of 10 carried schemas not flat (genw's list-column caches, #290) |
| ledger (2) | fallback | 4 of 13 carried schemas not flat |
| blog (2) | fallback | 2 of 10 carried schemas not flat |
| Friendzi | proved | |

On every program that compiles, the proved composition's module is byte
for byte the module the mixed library compiles for the same code. This was
checked with `OL_WASM_SAVE`: on the 14 app profiles (`modcmp.sh`, each run
checked), on Friendzi (`fz_check.sh`), and on `runtime/test/wasm_skip.ml`'s
program. The reason is that `mixed_lib` asks `proved_inst`/`st_inst` first,
and every instance these programs ask for is proved (#291). Fused =
unfused on the 20 app profiles.

**#286.** The counters of `OL_WASM_VARIANT=c` and `p` were i64 cells at
`0x0F000000` in the memory, which the arena overwrote once it passed 240
MiB. They are now mutable i64 globals appended after the module's own
(`add_counters`), read at exit through an added export that stores them
past the memory's end (`read_counters`). The module still reserves 4096
pages up front, so counts compare with earlier records. `appbench wasm
tally-change 1000 --check` with `OL_WASM_VARIANT=p` on the skip path
(`v286.sh`):
- this branch's base (bedc5b2): fails its state check ("cycle=1 step=1:
  backend state"), and the count it prints is garbage (735,547,533,204,325);
- this branch: checked, 8,306,740,797 instructions.

At N=100 (inbox-change, stock-change, join-bad) the base and this branch
count the same, to the instruction.

**Checked.**
- The Rocq build: `build.sh`, all of `_CoqProject`. `GirWasmOrdHost.v` is
  new, and `Print Assumptions` of its headline statements is closed.
- dune build and `dune runtest`, including the new `wasm_skip` test; then
  `examples/check.py --fresh` (34 sources, 0 failed).
  `scripts/check-repository.py` fails, but only on a missing link in
  `runtime/olr/README.md` that is already on perf/speed.
- `bench/apps/docker.sh check` on `wasm`, `wasm-skip`, `wasm-skip-fused`,
  `wasm-proved` and `wasm-delta`, all 20 profiles at scale 3: 89 checked.
  `wasm-proved` refused 11 (inbox, jobs, acl, tally, join: "the proved Wasm
  profile refuses this program", as in #291's run). `ol check --strict
  --fresh` of the apps: no failure.
- Friendzi (`OL_GEN=check FZ_INCR=check fzprof friendzi.ol 20 6 2`,
  `OL_WASM_SKIP=1`), unfused and fused: the proved module (`wasm_compile_w`,
  `wasm_compile_wf`). 438 of 438 ticks ran through it, each equal to `tick`.

**Cost of running only proved code** (proved library against mixed, the
same binary, `OL_WASM_LIB` unset against `OL_WASM_LIB=mixed`). Instruction
counts (`OL_WASM_VARIANT=p`, the module's instructions over the run;
deterministic), N=1000, every profile, `--check` (the fixed check cycles),
unfused: equal to the instruction on all 20 profiles. That is expected,
since the modules are the same bytes; the 6 fallback profiles run the
mixed path either way. All 40 runs were checked; ledger and blog ended
with 440-582 MiB of memory, past the old counters' address. Friendzi
(`fzprof friendzi.ol 10 8 2`, unfused): 136,332,271 instructions with the
proved module and with the mixed library. That is #291's record to the
instruction, so moving the counters (#286) changed no count. The two
instrumented modules are the same bytes.

Timings: trace average (us), N=1000, unfused, `wasm-skip` against
`wasm-skip-mixed`, the same binary in the same launch. Five benchq
launches per profile group (`-Kind headless -Cores 2`, pinned by
`speed_pin.sh`), the backends' order alternated per round, every case and
timed output checked. The machine was shared: other agents' Rocq builds,
and this branch's own instruction-count run during round 1. The 6
fallback profiles run the same configuration on both sides, so they are
the noise control:

| Profile | Module | wasm-skip | wasm-skip-mixed | same-launch ratio: median (per launch) |
|---|---|---:|---:|---|
| acl-read | proved | 6.97 | 7.63 | 0.99 (0.86-1.06) |
| acl-revoke | proved | 8.34 | 9.57 | 0.94 (0.79-1.03) |
| feed-change | proved | 9,800 | 9,804 | 1.07 (0.97-1.16) |
| feed-read | proved | 21,221 | 27,296 | 1.02 (0.72-1.05) |
| inbox-change | proved | 34.98 | 36.32 | 0.88 (0.74-1.15) |
| inbox-read | proved | 4.83 | 4.36 | 0.97 (0.84-1.20) |
| jobs-claim | proved | 5.40 | 5.02 | 1.02 (0.90-1.08) |
| jobs-idle | proved | 9.15 | 9.11 | 1.01 (0.94-1.10) |
| jobs-ready | proved | 8.21 | 8.11 | 1.00 (0.86-1.10) |
| join-bad | proved | 2.09 | 2.04 | 0.97 (0.95-1.18) |
| join-good | proved | 1.81 | 1.84 | 0.97 (0.94-1.04) |
| sales-change | proved | 342 | 291 | 1.04 (0.90-1.32) |
| sales-read | proved | 54.94 | 61.85 | 0.97 (0.87-1.02) |
| stock-change | proved | 51.63 | 46.87 | 1.03 (1.01-1.14) |
| blog-change | fallback | 46,779 | 41,826 | 0.89 (0.75-1.18) |
| blog-read | fallback | 16,060 | 13,238 | 1.19 (0.80-1.37) |
| ledger-change | fallback | 55,815 | 63,497 | 0.94 (0.86-1.09) |
| ledger-read | fallback | 1.98 | 1.82 | 1.07 (0.86-1.15) |
| tally-change | fallback | 42,954 | 50,385 | 0.94 (0.81-1.06) |
| tally-read | fallback | 1.40 | 1.64 | 1.02 (0.73-1.12) |

The proved profiles' median ratios are 0.88-1.07. The noise control's are
0.89-1.19, with single launches from 0.73 to 1.37. The modules are the
same bytes, and on the host side the proved path differs only by the
non-flat-input check. So running only proved code costs nothing that
these measurements can see.

**What #118 (the skip path by default) still needs.** (Updated by #149,
branch `speed/hostglue`; "The skip path's host glue, proved", below.)

*Proved, on the programs the composition compiles:* the module run is
`skip_host (wasm_compile_w fuel (ord_prog p))` (fused: `wasm_compile_wf`),
and the bytes are `theorem_module`'s encoding of it. A fresh instance may be
loaded (`host_fresh`). The load holds the state (`wasm_load_sound_w`,
closed). Any run of ticks and in-module reclaims after it agrees with
`tick fuel p` (`skip_load_run_sound_wo`, `_wfo`). The host's side
(#149, `GirWasmHostGlue`): `clear` and `reset` around the load
(`glue_clear`, `glue_reset`), the images the host writes (`host_put`: at or
above global 1 they are the run theorems' `host_writes`), reclaims at any
threshold with any normal return, and an instance's whole life of loads and
runs (`glue_life_sound_wo`, `_wfo`); the runtime reloads into a new
instance after a trap. The GIR side: `GirOrder.genwo_tick_spec` and
`GirServer`'s `KW` (`gst_tick_spec`; `kw_step_arg`: the step gets the
inputs the theorems encode). All of it is closed except #257's
`step_prefix_tables_w` (`_wf`).

*Trusted on that path:*
1. The encoder (`encode0`), Wasmtime against `WasmSub`'s semantics, and
   extraction, as for the proved profile. That includes the three host
   operations `host_put` models: `Wasmrt.mem_reserve` grows the memory (to
   at most the limit, never shrinking it), `Wasmrt.write` and `Wasmio`'s
   writers write bytes at an address, `Wasmrt.global_set`/`global_get`
   write and read a global (the step's base is global 1 as read).
2. `prepare_skip`'s run-time checks: the composition's code equals the
   code the hooks are registered under, and the row results are flat.
3. The markers (a step or dump runs only on the tables of the current
   instance's last load or step, `current` in `instantiate_one`). They are
   how the extracted `ir_step`'s tables (`Extract Constant ir_step`, a
   trusted mapping) are the instance's state: what `glue_run` assumes when
   it starts from `holds_w W s`. Inherent at the extraction boundary.
4. `instantiate_one`'s `loadable` bookkeeping: that it is false after
   every call `glue_life` does not model (a trap, a failed write or load,
   rows that did not decode, a dump), so that such an instance is never
   loaded again. Small; `wasm_skip.ml` and `gen_server.ml` exercise it.
5. The codec's byte loops (`Wasmio`, #139): the inputs' and the state's
   images are `encode_rels`' bytes, and `decode` is `decode_rels`.
   `decode_reusing`'s long-string reuse is no longer used on the proved
   module (#149: measured no gain on feed; see below).

*Closed by #149* (formerly item 3, "the host sequence"): `load_facts`'
clear and reset; the step's base and the inputs past a gap; the inputs'
`ix_strip` (`kw_step_arg`; their encoding stays item 5); the reclaim
threshold; the fallback reclaim after the module's reclaim (removed: any
normal return keeps the tables; the dump-and-load reclaim remains only for
modules without an in-module reclaim, none of them the proved module as
built); the reload after a trap (a new instance).

*Still falls back (genwo's code at the mixed library, no theorem; with
`OL_WASM_SKIP=proved`, the interpreter):*
- tally, ledger, blog (list-column caches, #290);
- any setting listed above that no composition covers;
- symbols (`OL_WASM_SYMBOLS`), gend (`OL_WASM_DELTA`, #305), appbench's
  `OL_WASM_IX=all`;
- a program needing an instance `proved_lib_st` lacks.

*Steps, in order:*
1. #257: close `step_prefix_tables_w`, and `_wf`, the same statement for
   the fused generator (the fusion section above asks one change of #257
   so the two close together).
2. #296: state `wasm_compile_w` for genwo. `skip_comp_prog` then becomes
   the identity, and the `_wo` theorems hold directly (`GirWasmOrdHost`'s
   and `GirWasmHostGlue`'s generic parts serve as they are).
3. #290 (or W4's flat aggregate stores), so tally, ledger and blog
   compile on the proved path.
4. Done (#149): `clear`/`reset` in `load_facts` proved, a new instance
   after a trap, no dump after the module's reclaim.
5. Done (#149): `decode_reusing` is off on the proved module.
6. Make `w` mean the skip path by default (`OL_GEN_KIND=w`): the path is
   `OL_WASM_SKIP=proved` (#149). Before that:
   - done (#149): `OL_GEN=check` over the suite, `gen_server`, the corpus
     and Friendzi on that path, and `ol run` falling back to the
     interpreter when the composition refuses or a step bails;
   - a quiet-machine benchmark table, and `bench/par.sh`;
   - apply the drafts for `docs/language.md` "What is trusted" and
     `docs/hosting-runtime.md` (in #149's report).
7. The owner's sign-off.

Scripts: `scratch/runproved/` (`modcmp.sh`, `instr.sh`, `v286.sh`,
`fz_check.sh`, `checks.sh`, `rocq_gate.sh`, `gate.sh`, `ab_skip.sh`,
`ab_skip.py`).

### The skip path's host glue, proved (2026-11-24, branch `speed/hostglue`, #149)

**Status.** The host's side of the skip path's proved module is proved,
except what "What #118 still needs" (above) lists as trusted: chiefly the
markers, the codec's byte loops, Wasmtime's memory and global operations,
and the host's bookkeeping of which instance may be loaded again. The runtime
was changed so that what it does is what the new theorems describe: a
reload after a trap goes to a new instance, and the module's reclaim is
never followed by a dump and a load.

**The theorems** (`theories/GirWasmHostGlue.v`, for any composition whose
module is `compile_carried_v`'s, then at `wasm_compile_w` and
`wasm_compile_wf` of `ord_prog p` for `tick fuel p`):
- `host_put g m pages a img`: the host's write of an image as `write_in`
  does it (the memory grown to `pages`, the bytes at `a`, global 0 set to
  `a + |img|`). `host_put_writes`: at or above global 1 it is one of the
  run theorems' `host_writes`, and `wc_agrees` holds of the bytes written;
  `host_put_loadable`: at or above an instance's limit, the instance stays
  `loadable_at`. The reclaim's room is `host_put` of the empty image.
- `glue_clear`: "clear" on any loadable instance (a fresh one,
  `host_fresh`; one that holds a state, `holds_w_loadable`) returns the
  static data's end `T` and leaves an instance loadable at `T`.
  `glue_reset`: "reset" keeps the state held.
- `glue_load` (clear, the image at clear's result, load, reset: exactly
  `load_facts`) and `glue_run` (ticks whose inputs are written at or above
  global 1, reclaims with any normal return, positive or 0, resets, in any
  order, so at any threshold): `glue_run_sound`, `glue_load_run_sound`.
- `glue_life`: an instance's life from its instantiation, a sequence of
  loads each followed by a run, each load from whatever the previous run
  left; `glue_life_sound`: every run agrees with `tick` from its load.
- `kw_step_arg`, `kw_load_arg`: GirServer's `KW` tick hands the step
  `split_rels (gk_rels g) (norm (ix_strip inputs))`, the value the
  theorems encode, and a load `split_rels (gk_states g) s` of a state
  `loadable` accepted (`loadable_spec`: sorted, state relations only).
- Headline: `glue_load_run_sound_wo`, `glue_life_sound_wo` (fused `_wfo`).
  `Print Assumptions` of these and of `host_put_writes`,
  `host_put_loadable`, `glue_clear`, `glue_reset`, `kw_step_arg`: closed
  under the global context; the `_wo`/`_wfo` ones take #257's
  `step_prefix_tables_w` (`_wf`) as an explicit hypothesis.

**The runtime** (`girwasm.ml`: `instantiate_one`, `instantiate_carried`,
`maybe_reclaim`, `load_facts`, `prepare_skip`, `prepare_server`;
`server.ml`: `wasm_skip`):
- An instance is used for a load only while every call into it since it
  was made returned normally and was one `glue_life` models (`loadable`).
  A trap (step, reclaim, load), a failed load or input write, rows that do
  not decode, a step failed by `OL_WASM_FAULT`, or a dump (tests and
  appbench's checks only; the server never dumps) end its life: the next
  load drops it and instantiates the compiled module again
  (`instantiate_carried`; `Girwasm.fresh_instances`, `t_fresh`).
  Wasmtime's memory is outside the OCaml heap, which does not see its
  size, so the host counts the memory of the instances it dropped and
  collects them (`Gc.full_major`) once that passes `OL_WASM_FRESH_GC`
  bytes (64 MiB by default; 0: at every reload). Markers of the old
  instance are not the new one's, so a step given them bails.
  `OL_WASM_FRESH=0` reloads in the same instance, as before (A/B only).
- The module's reclaim: any normal return keeps the tables
  (`host_reclaim`), so a 0 result (the region did not shrink: copy 2 did
  not fit) no longer dumps and loads; the new top is read from global 1
  (the result is not proved to be it) and becomes the live size, so the
  next attempt waits for the region to double. When the room cannot be
  reserved nothing is called. The dump-and-load reclaim remains only for
  modules without an in-module reclaim (`OL_WASM_RECLAIM_MODE=host`, the
  reach cache, schemas `add_reclaim` refuses), none of them the proved
  module as the skip path builds it.
- The proved module's rows are decoded with the plain `Wasmio.decode`,
  not `decode_reusing` (below); `OL_WASM_OUT_REUSE=1` for A/B.
- `OL_WASM_SKIP=proved` (`skip_strict`): the skip path with the proved
  composition's module only. Where it does not compile the program, or a
  setting selects anything else (`OL_WASM_LIB`, the mixed-library knobs,
  symbols, gend), `register_server` refuses, nothing is registered, and
  `ol run` (and `fzprof`, `corpus`) tick on the interpreter. A step that
  bails falls back to the interpreter for that tick (GirServer's
  `gst_tick`), then the next tick reloads.

**decode_reusing: off on the proved module.** `Wasmio.decode_reusing`
returns the previous decode's string for a long string (1 KiB or more)
whose bytes are equal, instead of a copy; the values are the same, so it
only adds trust (its bookkeeping and `Wasmrt.view_eq`). Measured
`wasm-skip` (reuse) against `wasm-skip-noreuse` (`OL_WASM_OUT_REUSE=0`), the
same binary in the same launch, N=1000, unfused, three benchq launches
(`-Kind headless -Cores 2`, `speed_pin.sh`), the order alternated, every
case and timed output checked (`reuse_ab.sh`). Trace average, us per tick
(median of the three; same-launch ratio reuse/noreuse per launch):

| Profile | Module | reuse | noreuse | ratios |
|---|---|---:|---:|---|
| feed-read | proved | 24,033 | 24,966 | 1.04, 0.96, 0.99 |
| feed-change | proved | 9,388 | 9,002 | 1.04, 0.93, 1.06 |
| blog-read | fallback | 13,336 | 14,302 | 0.95, 0.91, 1.02 |
| blog-change | fallback | 39,894 | 39,063 | 0.94, 0.86, 1.33 |

No gain on feed, the proved path; on blog (not on it) about 5%, inside the
noise. So the proved module (`instantiate_one`'s `proved`: the skip path's
proved module and the proved profile) decodes with the plain `decode`,
which the proved profile already used; the fallback keeps the reuse.
`OL_WASM_OUT_REUSE=1` turns it on for the proved module (backend
`wasm-skip-reuse`), `=0` off everywhere. Re-measure blog when #290 brings
it onto the proved path. The machine was shared (other agents' builds).

**What a reload into a new instance costs.** Friendzi (`fzprof
friendzi.ol 20 6 2`, the skip path's proved module, unfused) with
`OL_WASM_FAULT=after_insert`, which fails every other step that grew a
table in place as a trap would: 195 reloads. Three benchq launches, the
order alternated (`fresh_ab.sh`), each run against `OL_WASM_FRESH=0`
(reload in the same instance, as before), setup plus rounds in seconds:
- collecting at every replacement (`Gc.full_major`, the first version):
  8.1-9.6 ms per reload; 3.34, 2.87, 2.83 s against 1.28, 1.27, 1.32 s.

The collection was nearly all of it, so the host now collects the dropped
instances only once their memory passes `OL_WASM_FRESH_GC` (64 MiB by
default). Three more launches (`fresh_ab2.sh`, the three variants in each,
the order reversed every other launch):

| Variant | per reload into a new instance | collections | setup + rounds (s) |
|---|---|---|---|
| new instance, collect past 64 MiB (default) | 376, 312, 350 us | 0 | 1.21, 1.19, 1.28 |
| new instance, collect every time (`OL_WASM_FRESH_GC=0`) | 8,264, 7,677, 8,460 us (of which the collection 7,945, 7,388, 8,109) | 195 | 2.86, 2.66, 2.98 |
| same instance (`OL_WASM_FRESH=0`, as before) | - | - | 1.02, 0.97, 1.20 |

So a reload into a new instance (instantiation, clear, the load) costs
about a third of a millisecond on Friendzi, and the run with 195 of them
0.08-0.22 s more than reloading in place: 0.4-1.1 ms per reload, timed on
a shared machine, single runs per variant per launch. Friendzi's
instances are small: the 195 dropped ones stayed under 64 MiB together,
so none was collected by the host.

Without fault injection no reload into a new instance happened on any
measured program: Friendzi on the proved module, 438 of 438 ticks through
it, no trap; the 20 app profiles (appbench has no fallback; a trap would
fail it).

**The module's reclaim never returned 0 on the measured programs.**
`OL_WASM_PROF=1`, N=1000, `--check`, every profile, this branch against
its base (`reclaim_counts.sh`, 40 runs, all checked): the proved profiles'
reclaims (sales-change 1, stock-change 3, feed-change 1) are all in the
module, none returned 0, none lacked room, before or after. tally, ledger
and blog (fallback modules: list-column caches, no in-module reclaim) do
6 dump-and-load reclaims each, as before. So removing the dump after a 0
return changes no measured run.

**Checked** (`scratch/hostglue/`):
- Rocq: `GirWasmHostGlue.v` (`check-proof.sh`, then `build.sh -j2` over
  `_CoqProject`: up to date, rc 0); `Print Assumptions` closed for the nine
  statements listed above.
- `dune build`; `dune runtest` at f78aa77 (all pass; `wasm_skip` under
  `OL_WASM_SKIP=1` and `=proved`, with the trapping program: 8 of 40 steps
  trap, each reload in a new instance, the other 32 ticks equal to
  `ist_tick`); `examples/check.py --fresh` (34 sources, 0 failed).
  `scripts/check-repository.py` fails only on the missing link in
  `runtime/olr/README.md` already on perf/speed.
- `bench/apps/docker.sh check` on `wasm`, `wasm-skip`, `wasm-skip-fused`,
  `wasm-delta`: 80 of 80 checked (at 394eeea); again on `wasm-skip` and
  `wasm-skip-fused` at the last runtime commit (f78aa77, plain decoding on
  the proved module): 40 of 40, 28 of them on the proved module.
- `OL_GEN=check` with `OL_WASM_SKIP=proved` (`strict_checks.sh`,
  `corpus_strict.sh`):
  - `gen_server`: todo, rooms, timers, the trapping program and its fault
    injection all on the proved module (`wasm_compile_w`), every tick
    agrees (39 steps trapped, 89 failed after an in-place insertion;
    rollbacks and put-back states reloaded);
  - the suite (`suite.exe bench`, `OL_INCR=genh`, `OL_SUITE_CHECK_ONLY=1`),
    all 8 benchmarks, reloading and chained (`OL_WASM_NORELOAD=1`): all on
    the proved module, every check passed;
  - Friendzi (`OL_GEN=check FZ_INCR=check fzprof friendzi.ol 20 6 2`),
    unfused and fused: the proved module, 438 of 438 ticks through it, all
    equal to `tick`;
  - the corpus (18 of 19 programs recorded; `range` is not a web
    program): unfused, 13 run every event through the proved module
    (bookmarks, epochs, grid, inventory, notes, notes_server, polls, ports,
    reservations, tickets, todo, todo_live, voxel), all checked, 0 failed;
    5 are refused and tick on the interpreter (arena, guestbook, pad,
    shop: list-column caches; textproc: an instance `proved_lib_st`
    lacks); fused, 10 (`wasm_compile_wf` also refuses epochs, grid,
    todo). Every run's output digest equals the default kind's. (The
    corpus' `h_check`, `ol gen code`, fails with "Unbound value
    Oc_core.parse_int", as on other branches: unrelated.)
  - The same with `OL_WASM_SKIP=1`: gen_server, the suite and Friendzi
    agree (gen_server again at f78aa77, both settings).

Scripts: `scratch/hostglue/` (`gate.sh`, `checks.sh`, `strict_checks.sh`,
`corpus_strict.sh`, `reclaim_counts.sh`, `reuse_ab.sh`, `fresh_ab.sh`,
`fresh_ab2.sh`, `fresh_ab_inner.sh`).

## In-place insertion: what the suffix obligation still needs (2026-11-16, branch `speed/insert`, #224)

Read this before the section below: its plan for `suffix_save_obligation
proved_lib_ins` missed three things, found while starting step 2. The
obligation as it stood was false (1, fixed); the frame contract lacked
the rows' origins (3, fixed); payload provenance through table views (2)
needs new footprint machinery and is open, as is the suffix run (5); the
semantic half of the insertions (4) is proved. Tickets are named in the
#224 report.

1. **Fixed: the low-water fact `lwf2` was false for insertion tables.**
   `suffix_bound` asked every string of every row below a table's fourth
   header word to start strictly below global 1. That fails (a) after a
   grown insertion: f_insrows's grow path publishes the merge in a fresh
   buffer and leaves the fourth word at the old count
   (`WasmInsRowsCode.ins_grow_stores`, "low-water stays unchanged"), so rows
   below it may be inserted rows whose strings are in the input image (at or
   above the base, so at or above global 1); (b) for an empty string whose
   pointer is global 1 itself: `keep_str` moves an empty string to the
   cursor without advancing it, so an empty string moved last points at the
   next step's global 1. The keep needs neither: it moves a buffer at or
   above global 1 and zeroes the word (or keeps the whole arena), and it only
   skips the rows below the word, which is safe when their strings end at or
   below global 1. `GirWasmCarriedKeepRun.lwf2` now reads: when the buffer is
   below global 1, each such string starts below global 1 or ends at or
   below it (`move_scan_wp` takes that; array tables are unaffected). For an
   in-place insertion it follows from the old rows (`pins_post` keeps the
   rows below the new word, and `ctab` at global 1 bounds their strings); a
   grown buffer is above global 1, so nothing is asked.
2. **Open, the main gap: payload provenance through table views.**
   `pins_pre` needs the inserted list `gI` (and `suffix_bound` needs every
   output and array table) to avoid insertion table j's capacity
   `C_j = [cbuf, cend)`, string payloads included. The region footprint
   simulation (`simF`/`sime_f`, `GirWasmFoot*`) cannot give that: its
   environment premise `fenv a b` covers every global, and with
   `(a, b) = C_j` it fails at the carried global `nr + j` (its rows are in
   `C_j`) and at the relation's current-table definition, genh's
   `XMatchL (XGlob i) (XGlob c) (XPrim PArr [...])`, which for a relation
   with no input rows is the carried table coerced to a `YA` view
   (`GirWasm.coerce`) of the rows in `C_j`. Rule bodies scan that view
   (`cg_plan`'s `GScan`/`GNot`: an `XRange` over it, `PGet` rows pointing
   into `C_j`, `XProj` of their columns) and `not_in`'s `mem_row` reads the
   carried global; in the todo app `items` and the POST rule's
   `not todo(rid, _, _)` do. A region footprint cannot tell "reads the rows"
   from "points a string at them", and `inst_okF` says nothing when an
   argument is such a view, so no choice of region helps (everything avoids
   the unused part of `C_j`; nothing that reads the table avoids the used
   part). Needed: a footprint that tracks taint. Environment entries that
   alias `C_j` (rows in `C_j`, payloads outside it, as `row_relocatable`)
   are allowed only as arguments of the table reads genh emits (`PLen`,
   `PGet`, `PBsearch`, `PRBsearch`, `PRowCmp`, `PToList`, `XProj` of a
   `PGet` row, the coerce of `XMatchL`); every other value is clean (`fsY`
   against `C_j`). Plan: (i) congruence of `cexp`/`geval`/`minv` under
   replacing unused environment entries by `(YU, GU)`, so clean subterms
   reuse `sime_f`; (ii) a static taint check the compiler runs (refusing
   otherwise), and the taint simulation by induction over checked
   expressions (`XGlob`/`XVar` of a tainted entry; `XLet`, `XWith`, `XIf`,
   `XRange`, `XFoldR`, `XWhile`, `XGLet` under a tainted environment; the
   table reads; `XProj`); (iii) the facts per insertion table at the
   prefix's end. Item 3 also needs that no string of `gI` straddles global
   1, which no region avoidance expresses (carried strings may end at it,
   the image may start at it); so the payload half of the taint simulation
   is best stated for any predicate on payload ranges closed under
   sub-ranges (avoiding `C_j`; ending at or below global 1 or starting at or
   above it), true of the carried rows, the static data, the input image
   and fresh memory. Separately, the array tables' provenance (`prefix_tables`)
   is proved only for all-array layouts (`proved_st_replacement_layout`);
   the mixed layout (not_in definitions between replacement definitions,
   outputs `dec_rows (XGlob gI)` and `XNil`) needs its own layout lemma.
3. **Contract fixed: `lwf1` of an in-place table when there is no gap.**
   With global 1 equal to the base, `lwf1x` needs `lwf1` (no string of the
   merged table straddles global 1) for a buffer below global 1. `pins_post`
   and `pins_foot_post` give only the merged value and region footprints,
   and no region excludes straddling. `WasmInsRowsRun.f_insrows_frame`
   already proved `ins_result_copies` (each merged row is a byte copy of an
   old row or of an inserted row at its source); `pinsrows_frameF` now
   carries it (definitions moved to `GirWasmCarriedInsCopy`), so the suffix
   can carry `lwf1` from the old rows (their strings end at or below global
   1) and the inserted rows (whose strings come from the image, fresh
   memory, static data or carried payloads: that is provenance, 2).
4. **Semantic half done: every insertion evaluates.**
   `GirInPlaceIns.genh_ins_eval_tagged`: for a step genh generates, on
   carried tables that stand for a state, once the step's definitions have
   evaluated (on the `GRef` tables the Wasm step runs on), each insertion's
   inserted list is strictly sorted and has no row of the carried table, so
   `prim_sem (PInsRows _)` succeeds (the copy case of `cgh_next_ok`, which
   only describes a next table that evaluates, on its own; then
   `run_defs_erase`). That is `pins_pre`'s `prim_sem` and order conjuncts
   and `ir_step`'s success at the insertion tables.
5. **Open: the suffix run itself** (step 3 below), on top of 2.
## Strata skipping on the Wasm step (2026-11-16, branch `speed/wasmincr`, #237/#117)

**Problem.** The Wasm step compiles `genh_checked`'s code, which runs every
stratum and rebuilds every state table without a copy rule on every tick,
and the epilogue then moves each rebuilt table into the gap (O(table)
copies, and the carried region grows by the whole table: feed's 13
reclaims). So a tick that changes nothing costs O(state)
(`bench/apps/shapes-2026-11-16.md`: tally read 45 ms, ledger read 86 ms,
rejected feed command 7.9 ms at 100k rows; incr 1-16 us).

**Target.** A tick costs its inputs plus the strata they reach, as on incr:
a tick that changes nothing costs O(inputs + relations + carried tables),
independent of the rows.

**Design: `GirSkipW.genw`, genm's skipping in a carried shape the Wasm
compiler takes.** genm (`GirSkip`, proved: `genm_tick_spec`) already skips
a stratum whose relations' flags are clear and keeps the next table of a
state relation whose next rules read nothing flagged. It cannot be compiled
by `compile_carried` as it stands: its carried values include `n + 1`
booleans (the compiler carries only tables), its skip branches return the
carried tables (`YRef`) in a tuple whose other branch has arrays (`join`
refuses `YA`/`YRef` inside a tuple; `jc` coerces only at the top of a
branch), its load returns `PArr [XNil]` (type `YA YBot`, not the declared
row type `tab_type_ok` wants), and `PTabEq` has no library instance.
`genw` keeps genm's stratum and next-state code (`skip_strata` /
`skip_stratum` / `skip_next` / `cgk_one`, reused unchanged with their
proofs) and changes only the frame around them:
- every carried value is a table: the k state tables, the m tables of the
  cached heads, and one flags table holding a single row of `n + 1`
  booleans (each relation's flag, then "the head tables are from a tick");
  the codec's `gk_states` lists them as relations (`%h.<head>`, `%flags`,
  names no program can declare), so `genc_load`/`genc_tick`/the host see
  `k + m + 1` ordinary carried tables whose added and removed rows are
  always empty (`XNil`), and the dump gives no facts for them;
- each carried table is first read through a view definition
  `XIf true (XGlob c) (PArr [XNil])` (in Wasm a `YA` view of the header,
  `coerce`; in GIR the carried value), and genm's code gets the views where
  it had the carried globals, so both branches of its tuples are arrays;
- a stratum is cached when its heads have flat columns, or columns that
  are lists of flat values or of right-nested pairs of them and it reads
  no input (an aggregate's collect, `h#aggN(..., xs)`, which every
  aggregate expands to; first measured without this, tally and ledger
  reads stayed O(rows) because those collects ran every tick); the others
  run every tick but flag their heads with the stratum's dirty flag
  (`plain_stratum`: a stratum whose relations kept their facts computes the
  same heads, `saturate_ref_frame`), so their readers are still skipped.
  A cache table with a list column has its added/removed rows given no
  columns (they are always empty; the row results stay flat), and when the
  step rewrites it the epilogue keeps the whole arena (`deep_keep`: the
  flat epilogue copies strings, not list cells); the host takes the carried
  size after the first step following a load as the live size, so that
  step's kept arena does not trigger a reclaim (and another load) at once;
- the load builds every table from its input rows (`PArr [enc_rows i ts]`,
  correctly typed; the host passes no rows for the cache tables) and the
  flags row all set, not from a tick: after a load or a reclaim the first
  tick runs every stratum;
- `PTabEq` (does a recomputed head equal the cached one; stops change
  cascading) gets an instance in the default library (proved since
  2026-11-20: `WasmPrimTabEq.tabeq_st`, #258).
The cost of a tick that changes nothing: n flag reads from one row, one
`any_flag` per stratum and per state relation, the strata the inputs
reach, the flags row rebuilt, and the epilogue's O(1) per carried table
(see the next point for string tables).

**Epilogue.** An unchanged table comes back as a `YA` view of its own
carried rows. `cstep`'s epilogue sets the low-water word of every `YA`
result to 0, so `keep_tab` walks every row of a table with a string column
(O(rows) reads, no copies). `GirWasmKeepView.compile_carried_v` (opt-in
copy of `compile_carried`, on with `OL_WASM_SKIP=1`; its step theorem is
proved for genh's code, not yet for genw's: see the status below) saves each
header's row pointer first thing in the step (into locals allocated after
every other, so the rest of the code is `cstep`'s) and, before the keep
(`keep_lows`), sets the low-water word of a `YA` result whose pointer is
the saved one and whose count is at most the word to its count (those
rows were not written in the step, so their strings are below global 1
already), else to 0 as before; the keep is then `cstep`'s on the result
types with no array left (`map no_ya`), after `deep_keep`, which keeps the
arena for a rewritten table with a list column. The `PTabEq` instance
answers at once for two views of the same rows (`head_flag` compares
every cached head with itself when its stratum is skipped).

**Status (2026-11-17, `speed/wasmincr` 0b7e58c).** Built and measured
([bench/apps/wasm-skip-2026-11-16.md](../../../bench/apps/wasm-skip-2026-11-16.md)):
on the skip path the four no-change ticks (tally read, ledger read, a
rejected feed command, join-good's unknown customer) cost 1-3 us at 1k,
10k and 100k rows (genh's code: up to 58 ms at 100k); a rejected retract
right after a page grows 1.2 to 16.9 us (incr 4.1 to 14.8). Friendzi:
0.94 times incr at 10 lobbies, 1.17 times at 50 (genh's code: 1.46 and
2.13); string comparison is half the instructions there and an event's
stratum still runs for every lobby. Proved and closed: `genw_load_spec`,
`genw_tick_spec`, `plain_stratum_ok`, `wstrata_ok`, `GirServer` with `KW`;
`GirWasmEndToEnd` unchanged and closed. Not proved (tickets): the Wasm
composition for genw (#257), the `PTabEq` instance (#258), the keep-view
epilogue (#259). Equality lookups (#117's second half) not started.

**Status (2026-11-20, `speed/wasmproof`).** Tickets #258 and #259 done;
#257 (the genw composition) not started beyond the plan below:
- #258 done: `WasmPrimTabEq` proves the `PTabEq` instances
  (`tabeq_rows_inst` for rows of `cmp_row` columns, `tabeq_counts_inst_l`/
  `_r` when one side is `YA YBot`, `tabeq_st_ok`/`tabeq_st_okF`), in
  `WasmLib.st_inst`, so in `mixed_lib`, `proved_lib_st` and `proved_ins`;
  the unproved OCaml instance in `girwasm.ml` is gone (same code: the
  skip path's modules are byte for byte the same). The answer for two
  views of the same rows is proved by running the comparison block twice
  from one state (`same_addr_row`), not by a decoding uniqueness lemma.
- #259 done: the step theorem for `compile_carried_v`, closed at the
  proved library on genh's code and flat schemas:
  `GirWasmEndToEndV.step_tick_sound_st_v`/`step_gst_sound_st_v` (the
  analogues of `GirWasmEndToEnd.step_tick_sound_st` and
  `step_gst_sound_proved_st`), and `wasm_step_sound_v`/`wasm_run_sound_v`/
  `wasm_step_gst_v` for `wasm_compile_v` (`wasm_compile` with
  `compile_carried_v`, the dump on the carried schemas). How:
  - code: `cstep_v`'s saved-pointer loads moved from the prologue
    (`counts_pro_v`) to the function's first instructions (`saves`), the
    locals still after `kq`; from the input code to the row results the
    function is `cstep`'s, instruction for instruction and local for local.
  - `GirWasmCarriedStep` covers both compilers: the step input names one
    (`si_v`; `step_pre` has `compile_var`, `plan_code` `cstep_var` and
    `fresh_kq` for the locals after `kq`, `plan_static` the body
    `save_code ++ ip ++ prefix ++ suffix ++ cp_epi`), and `step_reached`
    runs from `entry_state` (the call's locals after the saves). The input,
    prefix, suffix and provenance theorems are shared unchanged in their
    statements; `step_sound`/`step_tick_sound`/`step_gst_sound` (cstep's
    keep) take `si_v q = false`.
  - `GirWasmCarriedStepV`: the saved locals survive to the epilogue (the
    code before it writes only locals up to `kq`: `plan_wbelow`,
    `kps_kept`); the step's frame (below `si_hp` and outside the headers
    no byte changes, each header's fourth word ends as its step-start
    count: `prefix_mem_frame` from the run, the suffix's part a Section
    hypothesis); (a) `lwfY_of_frame`: `lwfY` from that frame and the
    carried invariant at the step's start; (b) `step_keep_facts_v`
    through `keep_view_wp` and `keep_results` at `lows_mem m0`, the facts
    moved back to `m0` (`lows_cbuf`/`lows_cend`); `step_sound_v`,
    `step_tick_sound_v`, `step_gst_sound_v`. The Section hypothesis
    (`step_suffix_save_v`: the suffix's boundary and `suffix_frame`) is
    `GirWasmCarriedSuffixTab.step_suffix_save_tab_fr` at the proved
    library (`tabs_out_w12_wp`: the table headers' code writes their first
    three words only).
  - Excluded: the load of the `compile_carried_v` module (its `load` is
    `cload`'s, as `compile_carried`'s, but `GirWasmCarriedLoad`/`LoadClose`
    and `load_pre` are stated for `compile_carried`: generalize them like
    `step_pre`, with `compile_var`); list-column caches (`deep_keeps` is
    empty on flat schemas only); genw's code (#257).
- #257 (the genw composition), what is left, in order. Step (1) of the
  earlier plan (abstract `step_pre` from `genh_checked`) is not useful on
  its own: genw's step does not have genh's shape, so the suffix theorem
  must change first.
  1. genw's main is `XTup (outs ++ adds ++ dels ++ tables)` with the
     tables `map XGlob nexts ++ map XGlob hT ++ [one_row flags]`: the
     flags table is a `PArr` built in the suffix, not `carried_tail_expr`
     (`tables_globs` refuses it), and a next table may be `XGlob` of a
     view `XIf true (XGlob c) (PArr [XNil])` of the carried table at its
     own index, whose rows are the carried buffer, not an array allocated
     in the step (`prefix_tables` fails: `si_hp <= pt`). So
     `step_suffix_save_tab_fr` needs a version whose tables are either a
     fresh array (as now), a view of their own carried table (rows and
     buffer unchanged: their footprints and the capacity facts come from
     the carried invariant and the frame, `ownF`/`lwf1x` from the start
     state), or the flags row (one fresh row, flat). The keep side is done
     (`lwfY` covers the views).
  2. the prefix fragment: genw's definitions use `XGLet` (in `okA`) and
     `PTabEq` (an `inst_okF` instance since #258); check `okA` and
     `no_ins` on genw's defs (`genh_checked_okA`/`_no_ins` analogues), and
     the provenance facts of `GirWasmCarriedState*` (genh-specific) for
     genw's fresh tables.
  3. then abstract `step_pre`'s generator to those shape facts, with the
     GIR tick theorem as a parameter (`genh_inplace_spec` for genh,
     `genwx_tick_spec`/`crepw` for genw), as planned.
  4. caches with list columns: extend the keep for `deep_keep` (its table
     sets the flag: the whole arena is kept).
  5. `wasm_compile_w` (genwx, `compile_carried_v proved_lib_st`) with
     `wasm_step_sound_w` and `wasm_load_sound_w` (after the load
     generalization above). Flipping `OL_WASM_SKIP` needs this closed for
     the library the skip path uses (owner's call, #118).
- #257 progress (2026-11-21, `speed/wasmproof` after 7ca8b4b; all closed):
  - (1) done. `GirWasmCarriedSuffixView.step_suffix_save_view_fr`:
    `step_suffix_save_tab_fr`'s statement (boundary and `suffix_frame`)
    with each next table fresh or a view of its own carried rows:
    `tab_src q k pt ct` (at or above `si_hp`, or `pt`/`ct` are header
    `k`'s row pointer and count at the step's start) in
    `prefix_tables_v`, otherwise `prefix_tables`. A view's facts come from
    the carried invariant at the step's start and `prefix_mem_frame`:
    its capacity inside the step-start one, so below global 1, outside
    the headers and apart from the static data (`view_cap`,
    `caps_apart`), and `lwf1` for its rows (`view_lwf1`; the keep needs
    it when there is no gap). `prefix_tables_v_of`: the old hypothesis
    gives the new one, so it closes on genh's code too
    (`proved_st_suffix_save_view`). The flags row: genw now builds it as
    the step's last definition (the main reads `XGlob (gs_ng s2)`), and
    the load's as the load's last definition (load main
    `XTup (map XGlob (seq nc nc))`, genh's load shape); `genw_load_spec`
    and `genw_tick_spec` re-proved. So every table of genw's step is a
    global, and the flags row a fresh `PArr` array. Same values; the
    skip path's modules change, not their speed (benchq A/B, medians of
    three alternating launches, us/tick old/new at 100 and 1000 rows:
    tally-read 1.19/1.19, 1.24/1.28; ledger-read 1.62/1.66, 1.71/1.69;
    join-good 1.73/1.68, 1.74/1.79; feed-change 526/506, 10874/10307;
    shared machine; the app check passes on wasm-skip and
    wasm-skip-fused).
  - (2) started. `GirWasmSkipWShape`: `genw_okN` (step, load and dump
    definitions and mains `okA` and `no_ins`; genw has no insertion),
    `genw_okA_no_ins`, `genwx_okN`, `genw_tables_globs` (main
    `XTup (es ++ map XGlob gl)`, one global per carried table).
  - Next, in order:
    a. abstract `step_pre` over the generator: `step_pre_by gen rep L q`
       (genh's conjunction with `gen` for `genh_checked` and `rep` for
       `crep`; `step_pre := step_pre_by genh_checked crep`, so positional
       destructs still work) and restate the generic theorems over it
       (`step_input_wp`, `step_prefix_wp`, `prefix_frame_tab`,
       `prefix_mem_frame`, `step_suffix_save_view_fr`, StepV's
       `step_sound_v`); genh-only ones (`plan_no_ins`,
       `step_generated_plan`, `step_tick_sound*`) keep `step_pre`.
       Then `step_generated_plan_w` from `genw_okA_no_ins` and
       `genw_tables_globs` (as `step_generated_plan` from genh's facts).
    b. `step_tables_arrays` for genw: every next table compiles to `YA`
       (`tab_type_ok` leaves `YA` or `YRef`; a state table is
       `XProj 3 0` of `XIf gd (glets ds (XTup [gN; ad; dl]))
       (XTup [view; XNil; XNil])`, a cached head `XProj nh j` of
       `XIf gd (glets ds run) (XTup (map XGlob Cs))`, the views
       `XIf true (XGlob c) (PArr [XNil])`: no tuple component is a carried
       global, so no `YRef`). Needs `cexp` typing lemmas for `XIf`'s join
       and `XProj` (GirWasmCarriedStateShape's `compiled_array_slot` is
       the genh analogue).
    c. `prefix_tables_v` for genw (the hard part): each next table's
       descriptor at the prefix's end is fresh or header `k`'s step-start
       pointer and count, and the separations (apart, other values and
       outputs outside it, own payloads). genh's version is
       GirWasmCarriedState{Alloc,Trace,Foot,Origin,Outputs} (definition
       events, born vectors); genw's tables flow through `XIf`, `glets`,
       `XTup` and `XProj`, so it needs a descriptor-provenance invariant
       over all YA locals of the prefix (fresh, or the view of carried
       `j` read by the prologue).
    d. the GIR side for `ir_step` on `tagged rows` (genw_tick_spec is
       stated for `genc_tick` on `GA` rows; genh has `genh_inplace_spec`).
    Then items 3 to 5 above (load with `compile_var` and genw's load
    defs: `PArr [enc_rows]`, `PArr [PSortRows [XNil]]`, the flags row;
    `deep_keep`; `wasm_compile_w`).

- #257 progress, part 3 (2026-11-20, `speed/wasmproof` after a30185b;
  all closed, the one open obligation an explicit hypothesis):
  - (a) done: the step theorems are generic over the generator.
    `GirWasmCarriedStep.step_pre_by gen rep L q` is `step_pre`'s
    conjunction with the generator `gen` and what the tables stand for
    (`rep fuel prog`) as parameters; `step_pre := step_pre_by
    genh_checked (fun _ => crep)`, so positional destructs still work.
    `plan_ni q p` (the prefix applies no insertion) and
    `step_generated_plan_of` (any generator's plan from its code's shape:
    main `XTup (es ++ tables)`, one carried-tail expression per schema,
    `okA`/`no_ins` of the definitions, the outputs, the load and the
    dump; genh's `step_generated_plan` is now a use of it). Generic over
    `gen`/`rep`: `step_input_wp`, `step_prefix_wp_by` (takes `plan_ni`;
    `step_prefix_wp` is genh's), `input_local0`, `prefix_frame_tab`,
    `input_mem`, `prefix_mem_frame`, `step_suffix_save_view_fr` (Section
    variables), and StepV's Section `AssemblyV` (variables `gen`, `rep`,
    hypotheses `gen_plan`, `gen_ni`, the suffix): `step_sound_v` and its
    lemmas. genh's `step_tick_sound_v`/`step_gst_sound_v` are in Section
    `AssemblyVH`, with the same arguments as before.
    `GirWasmSkipWStep`: `step_pre_w := step_pre_by genwx_checked crepwr`,
    `step_generated_plan_w` (every next table a global), `step_plan_w`,
    `plan_ni_w`.
  - (b) done: `GirWasmSkipWTables.step_tables_arrays_w` (at any library
    whose `PArr` instances give arrays, so at `proved_lib_st`): every next
    table compiles to `YA`. genw's next tables are slots
    (`genw_tables_slots`): the flags row a `PArr` (`array_slot`), the
    others `XProj` of an `XIf` whose else branch is a tuple of views
    (`proj_slot`); a view (`XIf true (XGlob c) (PArr [XNil])`) compiles to
    `YA` (`jc` of anything and an array), so the tuple's component does
    (`jc`, then `join` componentwise: `proj_slot_type`). A cached head's
    table is the one its stratum set: a later stratum sets only its own
    heads' tables (`cg_stratum_tab_frame`) and no later stratum has the
    head (`strata_sep`; `wstrata_slots`).
  - (d) done: `GirSkipWTagged.genwx_tagged_tick_spec`, the GIR side on
    `tagged rows`, as `genh_inplace_spec`: `run_prog_erase` needs the
    step's constants ref-free, which `genwx_checked` checks (as
    `genh_checked` does; genw's constants are booleans, integers, strings
    and units; `gen_agrees` now checks genwx's step passes on its suite
    programs); `crepwr` is `crepw` on `ix_prog` with ref-free tables
    (`erase` gives them).
  - composed: `GirWasmEndToEndW`: `wasm_compile_w` (genwx_checked's code,
    `compile_carried_v proved_lib_st`, `genwx_sts` schemas, flat schemas
    only), `step_sound_w`, `step_tick_sound_w` and `wasm_step_sound_w`
    (`wasm_step_sound_v`'s statement, host inputs `ix_strip`ped), closed
    but for the Section hypothesis `step_prefix_tables_w` (= (c)), an
    explicit argument after the Section.
  - Decided for item 4 (list-column caches): the proved composition
    refuses them (`step_pre_by` and `wasm_compile_w` require flat schemas,
    so `deep_keeps` is empty); tally's and ledger's aggregate caches are
    list-column caches, so they stay on the unproved path until the keep
    handles `deep_keep`.
  - Next, in order:
    c. `prefix_tables_v` for genw (`step_prefix_tables_w`). Fresh arrays
       go as genh's do (GirWasmCarriedState*: definition events, born
       vectors), but genw's tables flow through `XIf`/`XMatchL` coerces,
       `glets`, `mk_record` and `XProj`, so the descriptor provenance
       (fresh, or header `k`'s step-start pointer and count) needs an
       invariant over every `YA` local and record field of the prefix.
       Suggested: let the GIR value carry it. On `tagged` rows a view
       evaluates to `GRef j l` and a `PArr` to a `GA`, and the forms the
       tables flow through move values unchanged, so strengthen the
       value relation at `YA` (a `GRef j` value's descriptor is header
       `j`'s step-start pointer and count; a `GA` value's is at or above
       `si_hp`): new proofs only at `coerce` (`YRef` to `YA`), `PArr` and
       the instances that return arrays; then prove on the GIR side that
       genw's next table `k` is a `GA` or `GRef k` (genh has it from
       `frame_ok`, `GirFrame.frame_spec`; genw needs it from its views).
       The view half is the harder one: "every other value and output
       avoids the view's capacity `C_k`" cannot come from the region
       footprint simulation, whose environment premise fails at the
       carried global and the views (their rows are in `C_k`), while
       values read from a view (`PToList`, `PMergeRows`, `PGet` rows)
       point their strings at carried payloads, outside `C_k` by
       `ins_payloads_out`. This is the payload-provenance ("taint")
       simulation of #224's item 2 (see the in-place insertion section at
       the top: values aliasing `C_k` only as arguments of table reads,
       payload ranges in image/data/carried payloads/fresh memory); build
       it once for both.
    e. the load (item 5 below): `load_pre`, `load_genh_boundary`,
       `load_copies`/`load_arrays` are genh's; genw's load also builds
       `PArr [PSortRows ts [XNil]]` and the flags row `one_row`, and is
       compiled by `compile_carried_v` (generalize with `compile_var`).
    f. `deep_keep` for list-column caches (item 4 above).
    Flipping `OL_WASM_SKIP` (#118, owner's call) needs c and e closed
    (then `wasm_run_sound_w` as `wasm_run_sound_v`), f for the aggregate
    caches, the runtime calling `genwx_checked` (the same code whenever
    its check passes), and the fused variant (`wasm-skip-fused`) is not
    covered at all.

- #257 progress, part 4 (2026-11-20, `speed/wasmproof` after 94c886f;
  all closed; `step_prefix_tables_w` still the explicit hypothesis):
  - Route chosen for (c), and why. Neither suggested route closes alone.
    Route A ("the GIR value carries provenance": a `GRef j` value's
    descriptor is header `j`'s, a `GA` value's is fresh) is false as a
    uniform invariant: `PToList` of a view gives a `GL` that still aliases
    the carried rows, `PArr` of it a `GA` that does, and the merges
    `f_nil_l`/`f_nil_r` (an empty side) return their other argument
    unchanged; and it says nothing about the view half. A static taint
    check (#224's plan (ii)) would have to be typed (whether a merge
    copies or returns an argument depends on the instance its argument
    types select), and its simulation needs a tainted environment in
    every construct (rule bodies scan views inside loops). Chosen instead:
    a footprint that needs no taint at all. `GirWasmRFoot.fsR a b` is
    `fsY a b` except that the rows of an array, a vector or a carried
    table of flat rows, and a flat row held by its pointer, may lie
    anywhere; their strings' payloads may not (`rrow`). Against a table's
    capacity, its own view, its rows and its vectors are `fsR` (the
    carried invariant puts their payloads outside), every other value is
    (`fsY_fsR`), and no construct makes a value whose non-exempt reads
    enter the region: `XCons` and the record builder copy a row inline
    (`rrow_reloc`), `XProj` of a flat row loads a field whose payload is
    outside (`load_at_wpR_fld`). Where `fsR` and `fsY` agree they are
    equal, in particular for the step's outputs (`YL (YRaw _)`), so
    outputs avoiding a capacity come straight out of it; for an array of
    flat rows it gives the payload half of `prefix_tables_v`, and the
    rows' own place is a fact about where the array was allocated.
  - Done: the `fsR` companion of the whole simulation, by porting
    GirWasmFoot* (scratch/wasmproof5/conv.pl renames, then the
    definition-dependent cases by hand): GirWasmRFoot (definitions,
    `fsR_rflat`/`_mono`/`_below`, `fsY_fsR`), GirWasmRFoot{Sim, Mem, Cons,
    Match, Loop, FoldL, FoldTail, Map, Cases, Chain, All} and
    GirWasmR{Lib, Concat, Prim, Tab}Foot. Headline:
    `GirWasmRFootAll.sime_r_all : lib_ok alloc L -> lib_okR alloc L ->
    okA e = true -> sime_r L db e` (closed). `lib_okR` is `lib_okF` with
    `fsR` (GirWasmRLibFoot). This is the piece #233 also needs: for the
    insertion table `j`, `fsR` against `[cbuf, cend)` holds of the
    carried global and its views (payloads outside by
    `ins_payloads_out`), so `gI` and the outputs get their payloads (and,
    for lists, their cells) outside the capacity.
  - Also done, toward `lib_okR alloc proved_lib_st`: WasmLibRFoot (the
    bridges: `inst_okR_of_F` for arguments where `fsR` is `fsY`, the
    `transparent` predicate and `fsR_fsY_tr`; `inst_okR_rflat_only` for a
    result whose `fsR` is its `rflat`, e.g. arrays of string-free flat
    rows (`rflat_only_arr`); `inst_okR_scalar` is in GirWasmRLibFoot) and
    WasmLibStRFoot (`arr_id_instR`, `tolist_instR`,
    `nil_{l,r,ll,rl}_instR`, and the copying merges `mergev_instR`,
    `mergevl_instR`, `mergelv_instR`: the run lemmas take any origin, so
    with `origin := relt ...` each result row is a byte copy of an exempt
    source row, `rrow_copy`, and `copied_array_fsR` gives the result).
  - Stopping point: `lib_okR alloc proved_lib_st` itself is not
    assembled yet. Next, in order:
    a. `proved_lib_st_okR` (by `proved_inst_st`'s cases, as
       `proved_lib_st_okF`): a scalar result (`is_scalar rt`) or
       transparent arguments go generically (`proved_lib_st_okF`
       supplies the F proof); the rest are the lemmas above, plus:
       `PClosure` (`inst_okR_rflat_only`, `rflat_only_arr`);
       `f_tabfold_p` (as `tabfold_instF`: its call lemma reads the
       argument only through `rflat`, so `fsRs_rflats` replaces
       `fsYs_rflats`); the transparency side conditions from the
       `*_ready` specs (`inline_tree`, `cmp_col`, `flat_val` imply
       `tr_in`; for the list-column merges and sorts, `ml_ready` false
       with `mll_ready` true gives a non-flat row); `PArr` on a list of
       `ptr_tree` records whose list fields hold flat-row arrays is the
       one case `tr_in` misses: prove it as `arr_ptr_instF` with
       `origin := rR` (`rY_ptr_reloc`'s R version) or refuse such
       element types in `arr_ptr_ready`'s R use.
    b. Descriptor provenance and births for genw (the GirWasmCarriedState*
       analogue): each next table is the view of its own carried table
       (descriptor = header at the step's start) or an array born at a
       known site: `enc_c`'s merge (a state relation's current table),
       `cgk_one`'s `full`, `cg_head`'s merge in a cached stratum's glets,
       `round_tup`'s merges in a recursive cached stratum (born in the
       loop's last round: prove a loop invariant that the state's arrays
       are disjoint fresh blocks whose payloads are older than all of
       them), `one_row`. Values before a birth are below it (age, as
       genh's `proved_st_earlier_table_below`); values after it are `fsR`
       against it by `sime_r_all` (the region is then below the top);
       inside a birth definition, split the glets at the birth
       (GirWasmCarriedStateTrace's definition events, generalized to
       glets). Apartness of two fresh next tables: different births.
    c. compose `prefix_tables_v` for genw: `tab_src` from b; the
       separations from `fsR` (payloads, outputs) and b (rows); then
       `step_prefix_tables_w` and drop the Section hypothesis of
       GirWasmEndToEndW, and its copy in GirWasmEndToEndWLoad
       (`speed/wasmload`: `wasm_run_sound_w`, `wasm_load_run_sound_w`
       take the same hypothesis), so that `wasm_run_sound_w` closes.

- #257 progress, load (2026-11-20, `speed/wasmload` after 7543389; all
  closed, `Print Assumptions` of every theorem below):
  - (e) done. The load proofs read a module only through
    `GirWasmCarriedLoad.load_shape` (its load and dump as `cload`/`cdump`
    compile them, its functions, data and load export);
    `compile_carried_load_shape` and `GirWasmCarriedLoadReady.compile_var_load_shape`
    (the keep-view module's load is `cload`'s too). Stated for the shape:
    `load_sound_boundary_sh`, `load_genh_boundary_sh`, `load_exec_lib`
    (the old `compile_carried` statements are wrappers).
    `load_pre_by gen v L q` (generator, compiler variant `compile_var`);
    `load_pre := load_pre_by genh false`; `load_genh_ready` takes the
    variant, `load_genh_ready_lib_v v` (`load_genh_ready_lib` is `false`).
  - `GirWasmEndToEndV.wasm_load_sound_v`: `wasm_load_sound` for
    `wasm_compile_v` (genh's code, keep-view module, `proved_lib_st`).
  - genw's load: after the state tables' `PArr [enc_rows j tys]` it
    builds tables from nothing (`GirWasmCarriedLoadX.xdef`): a cached
    head's, empty (`XDHead`: `f_nil_vec`, an empty vector at the arena's
    top, then `f_arr_id`), and the flags row (`XDRow`: `f_arr_list` of a
    one-cell list; the list is run through the expression simulation in
    the empty environment, `cexp_xrow_closed`). `load_exec_x` is
    `load_exec_lib` for that shape (each header a fresh array below the
    final top, in allocation order: `load_xdef_run`, `load_xdefs_run`).
    It repeats `load_exec_lib`'s whole-function argument rather than
    making genh's the `xs = []` instance, so that LoadClose and its 24
    dependents did not change again; merging the two is a cleanup.
  - Ownership (`GirWasmSkipWLoad`): the flags row is no byte copy of the
    host's rows, so `load_copies` does not hold; `load_copies_x` allows a
    table of scalar columns instead (no payload to alias: its rows'
    footprint is its array's, `scalar_array_fsY`), and
    `load_copies_x_cown`/`load_copies_x_payloads`/`load_ready_certificate_x`
    give `carried_ready` from it. `genw_load_x` (genw's load in the
    `load_exec_x` shape, `genwx_sts` = state, head and flags schemas),
    `load_prog_rows_x` (the GIR rows), `load_genw_ready` (a normal return
    of the load gives `crepwr`, from `genwx_load_spec` and ref-free rows,
    and `carried_ready`). `loaded_strings` (genh's extra load output) is
    not proved for genw; nothing reads it.
  - `GirWasmEndToEndWLoad`: `wasm_load_sound_w` (`wasm_compile_w`,
    closed); `wasm_run_w` (each tick's inputs encoded `ix_strip`ped, as
    `wasm_step_sound_w` has them), `wasm_run_sound_w` and
    `wasm_load_run_sound_w` (a load, then any number of ticks agree with
    `tick`), closed but for the Section hypothesis `step_prefix_tables_w`
    (an explicit argument, as for `wasm_step_sound_w`).
  - Stopping point: the skip path's load and its composition with the
    step are done; what is left for `OL_WASM_SKIP` is (c)
    `step_prefix_tables_w` (taint provenance, speed/wasmproof) and (f)
    `deep_keep`, then the runtime/fusion items above. Generated code is
    unchanged: proof only (no runtime, extraction or bench diff; the
    extraction build.sh regenerates is identical), and the skip path's
    saved modules (`OL_GEN_KIND=w OL_WASM_SKIP=1 OL_WASM_IX=1`, fused and
    not) are byte-identical to those of the verified speed/wasmproof
    build (36 of 36 compared).

- #257 progress, part 5 (2026-11-20, `speed/wasmproof` after 95f27e8,
  with perf/speed 6598b13 and speed/wasmload b1fe8af merged; all closed;
  `step_prefix_tables_w` is still the explicit hypothesis of
  GirWasmEndToEndW and GirWasmEndToEndWLoad, now reduced to the
  definitions):
  - (a) done. `WasmLibStRAll.proved_lib_st_okR : lib_okR alloc
    proved_lib_st` (closed), by `proved_inst_st`'s cases:
    `proved_lib_okR_st` (the `proved_inst` half) and `st_inst_okR` (the
    `st_inst` half, given `proved_inst`'s refusal). Scalar results by
    `inst_okR_scalar`; transparent arguments by `inst_okR_of_F` with the
    `inst_okF` of `proved_lib_st_okF`, the side conditions from the gates
    (`tr_inline`, `tr_flat_val`, `tr_cmp_col`; a list-column merge or
    vector merge that `st_inst` answers has a column that is not flat:
    `ml_nonflat` from `ml_ready`'s refusal, `vv_nonflat` from
    `proved_inst`'s); the identity-like instances and the copying merges
    from WasmLibStRFoot; `PArr` of a list of `ptr_tree` rows needs no
    refusal: `arr_ptr_instR`, the rows relocated by `rR_ptr_reloc` (the
    `rR` version of `rY_ptr_reloc`, `copied_array_fsR_ptr`); the string
    builder and the table group fold read their arguments only through
    `rflat` (`append_instR`, `tabfold_instR`, `tabfold_st_okR`);
    `gfold_st_okR` (transparent argument), `tabeq_st_okR` (a boolean);
    the closure's string-free result (`inst_okR_rflat_only`,
    `rflat_only_arr`).
  - (c), the generic half, done: `GirWasmSkipWProv` (closed).
    `cdefs_simR` (`fpreR` kept across definitions: the `fsR` companion of
    `cdefs_sim`), `fsR_tab_fsY` (an `fsR` table of flat rows whose rows lie
    outside the region is `fsY`), `fsR_tab_payloads` (an `fsR` table
    against its own capacity has `arr_payloads_out`),
    `step_output_run_by` (`step_output_run` for any generator: the
    definitions end in `sd`, top `hd`, and the outputs' code runs from
    there), `prefix_tables_v_of_prov`, and for genw
    `step_prefix_tables_w_of_prov`: `step_prefix_tables_w` follows from
    `defs_prov_w q p G sd hd s` at the end of the definitions, which is
    (H1) `forallb transparent (cp_ts p)` (the outputs' types), (H2) for
    each next table `k` (`tab_arr`, descriptor `pt, ct`) `defs_prov`:
    `tab_src q k pt ct` and `fpreR` against `[pt, cap_hi tk pt ct)` at
    `sd` (the definitions' whole environment `fsR` against the table's
    capacity, the capacity below `hd`, the static data outside it), and
    (H3) the next tables' arrays pairwise apart. The rest of
    `prefix_tables_v` (other tables' values `fsY`, own payloads, outputs)
    is derived.
  - Next, in order (the open part is all in H1 to H3):
    1. H1: genw's outputs are `dec_table` (`XRange` of `XCons`),
       `dec_rows` (`XFoldR` of `XCons`), `XNil`, and the add and delete
       globals (projections of a state's stratum tuple, `XIf` of
       `XTup [XGlob gN; ad; dl]` and `XTup [XGlob c; XNil; XNil]`): show
       by `cexp` inversion that their types are lists (`YL (YRaw _)`,
       `YL YBot`). `rows_epi`'s `out_ok` alone also allows
       `YV (YRaw _)`, which is not transparent.
    2. H2 for a view (`pt < si_hp`): `cdefs_simR` from `fpreR` at the
       start of the definitions, against `[cbuf k, cbuf k + size * count)`.
       The start needs the inputs and carried globals `fsR` against it:
       carried `j <> k` from `cown`'s `ctabF`; carried `k` has flat rows
       (exempt) and its payloads outside by `ins_payloads_out`; the
       inputs need a fact that they lie in the image at or above `base`
       (`carried_prologue_wp` gives them only outside
       `[tab_base, heap_base)` and `[g1, gap)`). The prologue rewrites
       each header's word at +12 (the count copy), not +0/+4, so
       `tab_src`'s step-start pointer and count are still the header's.
       The `tab_src` half (that `pt < si_hp` only for the view of carried
       `k`) needs the descriptor chain below.
    3. H2 for a fresh table: the births. Values before a birth are below
       it (rflat at a top at most `pt`: `fsR_below`, `fsR_mono`); values
       after it by `cdefs_simR`; the straddling definition by its chain to
       the birth call, as genh's `compiled_pipeline_born` /
       `born_vector` (GirWasmCarriedStateAlloc) do for merge chains. The
       chains in genw's code (top-level definition, then down to the
       call):
       - `enc_c` (a state's current table): `XMatchL` to `PArr` of
         `PMergeRows [PToList c; enc_rows]` (`f_mergevl`); a non-state's
         `PArr [enc_rows]` (`f_arr_list`).
       - a state's next table (`skip_next`'s stratum definition):
         `XIf (XGlob gd) (glets ds (XTup [XGlob gN; ad; dl])) views`, `gN`
         the last definition of `ds`: the enc table `T` (born earlier),
         `cgk_one`'s `XMatchL`s to `full`
         (`PArr [PMergeRows [PMinusRows [PToList T; gR]; gG]]`),
         `cgc_next`'s `XMatchL` to `PArr [PMergeRows [PToList T; gA]]`,
         or `cg_head` (a `cg_merge` chain under `PArr`; no rules:
         `typed_empty_rows`, `f_nil_vec`, empty).
       - a cached head (`skip_stratum`'s definition):
         `XIf (XGlob gd) (glets ds run) (XTup views)`, `ds` from
         `cg_heads` (`cg_head` from `PToList` of the enc table) or
         `cg_rec` (`round1` and the `XWhile` loop's `round_tup` merges:
         the loop invariant that the state's arrays are disjoint fresh
         blocks with older payloads).
       - the flags row `one_row`: string-free rows, so `fsR` against any
         region (`rflat_only_arr`); a top-level definition.
       Each straddler: its value `fsR` against the born capacity (rows
       byte copies of rows below the call's top: the merges' origin run
       lemmas with `origin := rmem`), the glets' earlier definitions
       below, the tuple's other components by `sime_r_all`.
    4. H3: two births are different allocations; a fresh array is at or
       above `si_hp`, above every carried capacity; two views by `cown`.
    5. Then replace the Section hypothesis by
       `step_prefix_tables_w_of_prov` in GirWasmEndToEndW and
       GirWasmEndToEndWLoad, so that `wasm_step_sound_w`,
       `wasm_run_sound_w` and `wasm_load_run_sound_w` close.
    6. The server runs `GirOrder.genwo` (`genwx` on `ord_prog p`, merged
       from perf/speed d626ad4) on `OL_WASM_SKIP=1`: once 1 to 5 close for
       genwx, add the genwo version (`wasm_compile_w` on `genwo fuel p`,
       `ix_prog (ord_prog p)` for `ix_prog p`); the order only permutes
       rule bodies, so genw's shape facts (`genw_okN`, `genw_tables_globs`,
       the tables' slots) apply to `ix_prog (ord_prog p)` as they are.
       GirWasmSkipWProv's reduction is generic but for `step_pre_w`.
  - Proof only: no generated code, runtime or extraction change (the
    extraction build.sh regenerates is identical).
- #257 progress, part 6 (2026-11-24, `speed/wasmproof`; **#257 closed**):
  the skip path's step is proved. `step_prefix_tables_w` is no longer a
  hypothesis: `GirWasmSkipWDefs.step_prefix_tables_w_proved` (closed), and
  `wasm_step_sound_w`, `wasm_run_sound_w`, `wasm_load_run_sound_w`
  (GirWasmEndToEndW/WLoad) and `SymbolsWasm.wasm_run_sound_sym` /
  `wasm_load_run_sound_sym` print "Closed under the global context".
  - H1 (fcd6b9c) and H2/H3's semantic lemmas (GirWasmSkipWOuter, -Rec,
    -Apart, GirWasmBornLoop, -BornApart; parts 1-5 and the commits after
    95f27e8) are composed with genw's syntax:
    - `GirWasmSkipWGen.genw_prov_shape`: each next table's shape
      (`st_shape`: skip_next's skip tuple, its view, cgk_one's table
      pipeline over the state's encoded table or cg_head from nothing;
      `hd_shape`: skip_stratum's skip tuple, its views, cg_heads' pipelines
      over the head's encoded table or cg_rec's `rec_ds`; `fl_shape`: the
      last definition), the encoded tables at definitions `[0, n)`, one
      relation per table (`rf` injective), the load's empty head tables.
    - `GirWasmSkipWTy`: the encoded tables' types (`enc_rows_ty` exact;
      `enc_st_ty` the carried table's type, the merge returning its first
      argument's; `enc_hd_ty`; `load_tab_ty`/`load_head_ty`: the load's
      checked table types tie a head's declared columns to its carried
      schema, so the head's encoded table has the carried type).
    - `GirWasmSkipWDefs`, over Section Outer's definitions run:
      `st_tout`, `hd_tout`, `fl_tout` (each table's `tout`: carried rows,
      or born in its skip tuple or encoded table, or the flags row's own
      definition), `tab_fpre` (`tab_src` and `fpreR` at the end),
      `tab_owner`, `heads_same` (two heads of one skip tuple: `heads_pair`
      with `heads_then_pair` / `rec_then_pair`; their encoded tables apart
      by `tout_apart`) and `tabs_apart` (tables of different owners by
      `tout_apart`; one skip tuple's two tables are heads, by the tuples'
      injectivity). `step_prefix_tables_w_proved` splits the step's run
      (inputs, prologue, definitions, outputs), takes the carried headers
      at the definitions' end from the step's start (the definitions write
      above the start's top, the prologue only the count copies) and their
      separation from `cown`, and composes with `prefix_tables_v_of_prov`.
  - Not closed: the fused step's copy of the premise
    (`GirWasmSkipWFused.step_prefix_tables_wf`). Fusion rewrites the step's
    definitions; the proof above reads genw's skip tuples, encoded tables
    and `cg_head` chains, so the fused code needs its own shapes (follow-up).
  - #296: `GirWasmOrdRun.wasm_compile_wo` (genwo's module:
    `wasm_compile_w fuel (ord_prog p)`, its code `genwo fuel p`, its
    representation `crepw fuel (ix_prog (ord_prog p))`), with
    `wasm_step_sound_wo`, `wasm_load_sound_wo`, `wasm_run_sound_wo`,
    `wasm_load_run_sound_wo` about `tick fuel p`, closed (3ff3e99's file,
    adapted).

**Proof plan.**
- Stays inside existing theorems: genm's per-stratum and next-state
  theorems (`skip_stratum_ok`, `skip_strata_ok`, `skip_next_ok`,
  `cgk_one_ok`), the compiler (`compile_carried` unchanged), the library
  instances, `GirWasmEndToEnd` (untouched: the proved profile still
  compiles `genh_checked`).
- New, proved in this branch: `GirSkipW.genw_load_spec`/`genw_tick_spec`
  (genw's code refines `tick`, invariant `crepw`), `plain_stratum_ok`, and
  the server kind `KW` (`GirServer.gst_tick_spec` covers it).
- New and NOT proved yet (opt-in, `OL_WASM_SKIP=1`): that the Wasm module
  of genw's code computes `genc_tick` (`GirWasmCarriedStep` and the load are
  stated for `genh_checked`; they need the generator abstracted to its
  shape facts, then genw's shape: views of carried tables as `YA` results
  in the suffix, `XGLet` and `PTabEq` in the footprint fragment), the
  `PTabEq` instance's contract (proved 2026-11-20, #258), and `cstep_v`'s
  epilogue (its run proved 2026-11-20, `keep_view_wp`; its step theorem
  for genh's code proved 2026-11-20, `GirWasmEndToEndV`, #259).

**Equality lookups (#117 second half, 2026-11-19, branch `speed/wasmeq`).**
A join on a non-first column scanned (join-good: 117 us at 100k on the
skip path). Done as a program rewrite, not a code-generator change, so no
generator or Wasm proof is touched: `GirIndex.ix_prog` gives an atom
whose first column is not known when it is reached but another column
`c` is (a constant or a variable bound earlier), on a state relation `r`
with flat columns that the program never changes (`ix_static`: its next
rules only copy it; `ix_prog_by true` drops that condition, and
`OL_WASM_IX=all` measures it), a derived relation `!r.c` (`'!'` is not a name
character) holding `r`'s rows with column `c` first, computed by one rule
`!r.c(x_c, x_0, ...) :- r(x_0, ...)` in its own stratum before every
other, and reads the atom from it with its patterns permuted (`ixperm`).
The moved pattern is known, so the atom binds the same variables in the
same order; `sel0` then finds the rows by binary search. On genw's code
each index is a cached head (flat columns), so it is rebuilt (scan, sort)
only on a tick after `r` changed. Next rules are rewritten too.
- Proved, closed: `tick_ix_prog` (the rewritten program's tick, on the
  inputs without facts named like an index (`ix_strip`), is the
  program's; the core is `ix_body_iff`: same solutions, as a set, from a
  database with the index facts), `genwx_load_spec`/`genwx_tick_spec`
  (`genwx = genw` on the rewritten program). `GirServer`'s `KW` is
  `genwx` and strips such facts from a tick's inputs (`pre_in`), so
  `gst_tick_spec` stays unconditional.
- Not proved (unchanged): the Wasm module of genw's code (#257, #258,
  #259), so all of it stays behind `OL_WASM_SKIP=1`.
- Cost: an index is rebuilt in O(rows log rows) on a tick after its
  relation changed, where a maintained index would cost the change; that
  is why the default indexes only relations the program never changes
  (sales' purchases, which price writes change, get none). Maintaining
  an index from the relation's delta needs the delta carried into the
  next tick (a change to genw's frame and its proof).
- Measured ([bench/apps/wasm-eq-2026-11-19.md](../../../bench/apps/wasm-eq-2026-11-19.md)):
  join-good's lookup 1.9-3.1 us at 1k, 10k and 100k purchases (was 3, 13,
  120 us; incr 2-3 us, and 1.4-4.9 ms at 100k); inbox reads 3-4 us at
  100k-row scale (was 41-44); jobs polls 8-10 us (was 47-53; incr 1-2:
  each queue's jobs are still checked against the deadline). Friendzi
  gets no index.

## In-place insertion: library congruence and the remaining suffix (2026-11-16, branch `speed/insert`, #221/#147)

**Done (#221).** The carried step's assembly and the load now hold for a
library with the in-place insertion instance, whose `PInsRows` case meets
its own frame contract (`pinsrows_frame`/`pinsrows_frameF`) and never
`inst_ok` (`call_spec_ref_length`).

- `theories/GirWasmLibCongr.v`: `no_ins e` (no `PInsRows` node);
  `cexp_lib_congr` (two libraries with the same functions whose instances
  agree off insertion compile every insertion-free expression to the same
  code; `cexps`/`cdefs`/`cload`/`cdump` versions); `no_ins_lib L` (L with
  the insertion instances removed); `lib_ok_ni`/`lib_okF_ni` (the
  contracts for every instance but an insertion's) and `lib_ok_ni_lib`
  (they give `lib_ok`/`lib_okF` of `no_ins_lib L`).
- `theories/GirWasmNoIns.v`: `genh_no_ins` (genh's step definitions, every
  main-tuple field but the last k, and the load and dump apply no
  insertion; same proof shape as `genh_okA`); `tables_ext` (next-table
  expressions extend the compile state at any library);
  `compile_carried_step_context_ni`; `sime_f_ni` (the footprint
  simulation at L for insertion-free `okA` expressions, through the
  congruence: the simulations read L only through `pl_funcs`).
- `GirWasmCarriedStep`'s Section now assumes `lib_ok_ni`/`lib_okF_ni`
  (weaker; `lib_ok_ni_of` supplies them from `lib_ok`); `plan_no_ins`;
  `step_generated_plan`/`step_prefix_wp` go through `no_ins_lib L`.
  `GirWasmCarriedLoadReady`/`LoadClose` likewise (`load_exec_lib` takes
  "the dump applies no insertion, or the library has no insertion
  instance", which genh's dump and `proved_lib` meet).
- `theories/WasmLibIns.v`: `proved_lib_ins` = `proved_lib_st` plus
  `PInsRows` on `[YRef (YT ts); YL t | YV t]` with `t = YT ts` exactly
  (`f_insrows`; other types refused, since the frame contract is stated
  for the table's row type). `GirWasmCarriedInsStep.v`:
  `proved_lib_ins_ok/okF`, `ins_pinsrows_frame/F` (from
  `WasmInsRowsRun.f_insrows_frame`), and `step_tick_sound_ins`,
  `step_gst_sound_ins`: the assembly at `proved_lib_ins` with ONLY
  `step_suffix_save` open (Print Assumptions closed).
- `theories/GirWasmEntryIns.v` (`wasm_compile_ins`) and
  `theories/GirWasmEndToEndIns.v`: `wasm_fresh_ins`,
  `wasm_load_sound_ins`, `wasm_step_sound_ins`, `wasm_run_sound_ins`,
  `wasm_step_gst_ins` in a Section whose one hypothesis is
  `suffix_save_ins : suffix_save_obligation proved_lib_ins`. The load at
  `proved_lib_ins` is closed (`load_genh_ready_ins`).
  `extraction/WasmBackendAssumptions.v` prints them.

**Left (#147 step 2, ticket #224; #222 waits on it): `suffix_save_obligation proved_lib_ins`.** The
suffix `cc ++ mk ++ [kr; kf] ++ epi ++ te` where `cc` now contains, for a
copy-rule state k, `PInsRows ts [XGlob (nr + k); XGlob gI]`: push
`V32 (tab_hdr k)` and the inserted list's words, `ICall` f_insrows
(`GirWasmCarriedTail.pins_call_wp`), leaving `V32 (tab_hdr k)`; the record
field is that pointer (`fb_indep (YRef _) = true`); `tab_out` for `YRef`
only checks the pointer and sets kf. Plan (mirrors
`GirWasmCarriedSuffixTab`, whose array-only proof needs `no_insertion`
only through `tables_globs`/`cexp_ins_bot`):
1. Static (DONE, `GirWasmCarriedInsShape.ins_tables_shape`, closed): each
   next table j is `arr_table` (`XGlob i`, `Gs[i] = (YA (tab_ty tk), k)`,
   typed `YA`) or `ins_table` (`PInsRows ts [XGlob (|ins| + j); XGlob
   gI]`, the carried global typed `YRef (tab_ty tk)`, `Gs[gI] = (tl, kI)`
   with `tl = YL`/`YV (tab_ty tk)`, and the instance equation selecting
   `f_insrows tl`; typed `YRef`), from `genh_next_sources`, `frame_ok`,
   `tab_type_ok` and `ins_inst_inv`.
2. Provenance at the prefix's end (as `prefix_tables`, which
   `GirWasmCarriedStateOutputs.proved_st_prefix_tables` proves for arrays
   at `proved_lib_st`; restate at `proved_lib_ins`, the prefix is the same
   code by `cexp_lib_congr`): for each insertion table k, `pins_pre`:
   `fsY2 (tab_hdr k) (tab_hdr k + 16) (cbuf k) (cend k)` of the inserted
   list (its cells and rows are fresh arena memory above `si_hp`; its
   string payloads may lie in the carried region but never in a capacity
   or a header: the payload-only provenance), `ins_payloads_out` and the
   capacity's placement from `carried_ready` (the prefix writes nothing
   below `si_hp`), the low-water word `<= |old|` from `counts_pro`,
   `StronglySorted` old (crep) and ins, and `prim_sem` success
   (`gsorted` and disjointness: the semantic layer,
   `GirInPlace.cgh_next_ok`/`next_entry_h`, since `prim_sem (PInsRows)`
   checks both; `next_entry_h` assumes the entry evaluates, so success
   itself comes from the copy case's `not_in_ok` result, the rows of the
   merge not in the table, in order, with `merge_rows_ok`'s sortedness;
   the step runs on `GRef` tables, related to `GA` by GirFrame's
   `erase`), the count bounds (`2 (|old|+|ins|) msize < 2^32` from
   the memory limit). Plus: every output, every array table and every
   later insertion's list avoid header k and capacity k (so they survive
   insertion k's writes, `same_below_except`).
3. The run: thread `pins_post` through the insertions in order (later
   insertions' `pins_pre` transported across earlier ones: disjoint
   headers/capacities, `same_below_except`), then `SuffixTab`'s record /
   `rows_epi` / `tabs_out` argument with a `YRef` case in `TabK`/`TabF`/
   `TabG`: `ctab` from `pins_post`, footprints from
   `pinsrows_frameF`'s `pins_foot_post` (regions: headers, gap, every
   other capacity), `ins_payloads_out` from `pinsrows_frameF`;
   `suffix_bound`: capacity kept in place (below `si_top`, apart by
   `carried_ready`) or a fresh buffer at or above the call's `hp`; `lwf2`
   from `counts_pro`'s low-water marks and `pins_post`'s count bound.
4. Then: instantiate `GirWasmEndToEndIns`, make `wasm_compile` (or
   girwasm.ml under `OL_WASM_LIB=proved`) use `proved_lib_ins`, export
   `wasm_compile_ins` in `extraction/Extract.v`, rerun wasmcover (expect
   23/29), `wasm_proved_stateful` and `gen_server` with `OL_GEN=check`,
   docs.

## End-to-end theorem for the proved profile (2026-11-16, branch `speed/e2e`)

This section records the state after ticket #97's first pass; it supersedes
"no blanket end-to-end proof" for the proved profile only.

**What is proved.** `GirWasmEntry.wasm_compile fuel p` is the proved
profile's compiler: `genh_checked`, the declared column types,
`compile_carried` at `WasmLib.proved_lib_st`, no rewrite of the step.
`theories/GirWasmEndToEnd.v`, all closed under the global context
(`extraction/WasmBackendAssumptions.v` prints them in every build):

- `wasm_fresh`: `WasmSub.instantiate` of the module gives a loadable
  instance (`loadable_at`: arena inside the memory, static data intact).
- `wasm_load_sound`: a normal return of `load` on the image of a state,
  written at or above the static data, gives `holds W s`.
- `wasm_step_sound`: from `holds W s`, after any `host_writes` (bytes at or
  above global 1, global 0 anywhere at or above it), a normal return of
  `step` on the image of the inputs gives `tick fuel p s inputs = Some (s',
  outputs)`, `holds W s'`, and any rows the host decodes at the returned
  header are `outputs`, `fresh s' s` and `fresh s s'` by relation.
- `wasm_run_sound`: the same for a list of ticks; `wasm_step_gst`: the
  step as `GirServer.gst_tick`'s in-place branch.

`holds W s g m` is `crep` of some rows with `carried_ready` on the
instance. Pieces added for the composition: the load theorem generic in
the library (`GirWasmCarriedLoadClose.load_genh_ready_lib`; it was closed
for `proved_lib` only, which compiles no stateful step);
`GirWasmCarriedHost.carried_ready_host` (the host's writes keep the
invariant; `step_pre` states it on the memory that already holds the
inputs); the list-column sort/merge/compare instances of the unmerged
`wasm-plib2` branch (5eb56ce), with the carried step proof's instance
inversions given a flatness hypothesis that `step_pre` supplies.

**Runtime.** `OL_WASM_LIB=proved` with `OL_WASM_FUSE` unset is the proved
profile: `Girwasm.prepare_server` calls the extracted `wasm_compile`, and
the retain rewrite is off under it (it is not in the theorem).
`runtime/bench/wasmcover.exe FILE...` says which programs compile under
`proved`, `proved` plus insertion, and `mixed`, and which instances are
missing.

**What it does not cover** (tickets): a state relation with a pure copy
rule (in-place insertion, #147: the suffix proof for `YRef` tables); fusion
and retain (#148); a trapped step followed by a reload in the same
instance and the reclaim's dump and reload (#149, host glue; the `ctop`
export the host adds is covered: `GirWasmExport.invoke_add_export`); the default `mixed_lib` with its bench fallbacks and the
structured-row adapter. Trusted as before: `WasmSubEncode.encode`,
Wasmtime against `WasmSub`, the codec realizations, the `ir_step` hooks.

**Coverage** (`wasmcover` on 29 programs: the suite, `bench/apps`, the
example corpus, the five `bench/llm` references, Friendzi; all 29 compile
under `mixed`). Accepted by the proved profile (13): `bench/suite/reach.ol`,
`bench/suite/report.ol`, `bench/apps/sales.ol`, `bench/apps/stock.ol`,
`examples/notes/notes.ol` and `server.ol`, `examples/range/nearby.ol`,
`examples/todo_live/todo_live.ol`, `examples/voxel/voxel.ol`, and the
`bench/llm` references bookmarks, inventory, reservations and tickets. With
`PInsRows` added (`proved_ins`, no theorem) 10 more (23): `bench/app.ol`,
`bench/fusionvar/rk/suite/report.ol`, `bench/apps/inbox.ol`, `jobs.ol`,
`permissions.ol`, `examples/guestbook`, `arena`, `ports/words.ol`,
`grid/board.ol`, `bench/llm` polls. What the others miss, by how many
programs ask for it:

- `PInsRows` (11; #147);
- `chars` (4), `lower`, list equality and collect rows at the untyped empty
  list (`list<bot>`), rows of no columns,
  `byte`/`slice`/`find`/`repeat`/`split`/`rev` (one program each; #158).

Collect rows whose list elements hold strings or right-nested tuples of
flat columns, and `PSortPairs` with such a value, are proved (#157): the
sort and merge kernels take the comparison fuel as a parameter
(`WasmCmpFuel`; `WasmRowsList.cfL` is about twice the memory limit, since
an element's string comparison runs inside the cell loop), and
`WasmPairs.vcode` compares a nested value field by field at its offsets.
`join` of the empty list is in `proved_lib_st` (`WasmPrimJoinNil`).

Before this branch `proved_lib_st` compiled none of the suite and the load
theorem covered no stateful program.

**Measured** (2026-11-16, `runtime/bench/suite.ml`, medians of three
benchq rounds, headless 2 cores, container pinned to CPU 3, order rotated;
the machine was running several Rocq and dune builds, so absolute times
are about three times the quiet-machine ones in
`bench/rust-comparison-2026-11-11.md`; every timed tick's response hash
was checked). Microseconds per tick. `incr` is the default interpreter
(`OL_INCR=ist`); the Wasm columns are `OL_INCR=genh OL_GEN=1
OL_GEN_KIND=w`, todo GET chained (`OL_WASM_NORELOAD=1`), the others
reloading; `fused` is `OL_WASM_FUSE=1` with `mixed_lib`; `unfused` is
`OL_WASM_FUSE=0 OL_WASM_RETAIN=0`; `proved` is `unfused` with
`OL_WASM_LIB=proved` (the theorem's module); `guarded` is `unfused`,
`mixed_lib`, on the todo app with its copy rule given a guard literal
(`next todo(id, t, d) :- todo(id, t, d), not never(id).`), so the table is
replaced each tick instead of inserted into.

| workload | incr | mixed fused | mixed unfused | proved | mixed unfused, guarded copy |
|---|---:|---:|---:|---:|---:|
| todo-get-10 | 9.4 | 8.0 | 10.8 | refused | 12.7 |
| todo-get-100 | 108.0 | 28.9 | 46.3 | refused | 48.3 |
| todo-get-1000 | 2162.2 | 224.0 | 456.0 | refused | 494.2 |
| todo-post-1000 | 208.9 | 87.1 | 67.0 | refused | 115.8 |
| reach-200 | 547.5 | 154.8 | 121.8 | 122.9 | (same program) 126.1 |
| report-300x1500 | 1681.9 | 301.7 | 583.2 | refused | (same program) 553.5 |

So where the proved profile compiles (reach) it costs nothing against the
mixed library without fusion (122.9 against 121.8, inside the noise) and is
4.5 times faster than the interpreter; unfused Wasm is 3.5 to 4.7 times
faster than the interpreter on the large workloads, which is what the
proved profile would give todo and report once #157 and #147 are closed.
Replacing the todo table instead of inserting into it costs 8% on
todo-get-1000 and 73% on todo-post-1000.

After #157 (same setup, heavier load: times about twice the table's) the
proved profile compiles report-300x1500 (same response hash as the
evaluator), and `mixed_lib` now takes the proved list-row instances where
it used bench fallbacks. Paired runs of the binary before and after,
alternating, 20 pairs each, default library unfused: after/before median
ratio 0.98 on report-300x1500, 0.96 on todo-get-1000, 1.02 on
todo-post-1000, all inside the noise; fastest runs 396 against 377 µs,
299 against 298 µs and 36 against 38 µs. The proved profile's fastest
report run was 274 µs against the mixed library's 278 µs in the same rounds.

## Reach closure and bounded memoization (2026-11-10)

`OL_WASM_FUSE=rc` composes the existing `fuse_lines` pass with the recovered
and checked `GirFuseReach` rewrite. A matching single-head linear recursive
loop, `H(k,z) :- H(k,y), E(y,z)`, over two integer columns becomes one
`PClosure`. Other schemas retain the original loop. Its experimental Wasm
implementation uses adjacency runs, a queue and a visited byte per node,
then emits sorted rows. It replaces the rounds' repeated sorts, minus,
merge and array copies. The original benchmark source is unchanged.

Add `OL_WASM_REACH_CACHE=1` to memoize that closure across requests. The
cache belongs to one Wasm instance. It compares the complete ordered edge
table and the ordered node columns of the initial table and delta. For
single-key inputs it leaves the key (often the request ID) out of the memo
and constructs fresh result rows with the current key on a hit. Multiple
keys still use BFS. Reuse requires at least the successful call's fuel;
smaller budgets run the primitive again. `ClosureCore.cl_go_morefuel`
states the corresponding value-level property.

Storage is bounded to 576 KiB: one graph page and eight FIFO entry pages.
The graph fits up to 4,092 edges; an entry fits 8,188 node IDs in total
across its table, delta and result. Larger inputs/results bypass the memo.
Graph contents are compared exactly, including same-size edits; no hash
or pointer identity can produce a hit. A graph change invalidates entries
before publishing its new snapshot. Entry validity is published last.

The host reserves the cache below the carried region's top, outside all
future input and scratch arenas. Loads, rollback reloads and reclamation
discard entries. Failed reservation disables the cache while retaining
BFS. A failed step invalidates the instance until reload. Sparse integer
ID ranges can still make the dense BFS bail; the server's existing
interpreter fallback supplies the result. That path is tested.

**Proof scope:** the GIR rewrite and the value-level closure lemmas are
proved. The BFS machine implementation and memo wrapper are experimental,
not proved `inst_ok`/`inst_okF` instances. Both remain opt-in and are
excluded from `OL_WASM_LIB=proved` and `proved_ins`. The established
stateful soundness theorem and proved library are not weakened.

`runtime/test/wasm_reach.ml` checks 4,248 primitive cases per configuration
and 94 generated/server ticks. The five configurations (cache off/on,
forced reclamation, zero input gap and insufficient cache memory) pass:
21,240 primitive comparisons and 470 ticks in total. Coverage includes
cycles, empty graphs, independent keys, large signed IDs, fuel exhaustion,
eight cached seed sets, eviction, bounded-storage bypass, changed request
IDs, edge deletion/replacement/insertion, reloads and injected failures.
A separate check confirms the proved-only library excludes the primitive.
Logs: `scratch/wasm-recovery/reach-runtime.log` in the main checkout.

The full registered Rocq build passes, including the closed
`step_gst_sound_proved_st` theorem. Broader regressions pass: 536
proved-library stateful ticks, 336 carried ticks, 2,400 randomized native
generator comparisons and 7,002 server agreement ticks. All six suite
programs pass with baseline fusion, closure and closure+memo, as do the
three retained-state workloads. The final host change avoids reserving
cache storage for modules without a matching closure; the new tests and
all six suite programs pass after that change too. Logs are
`reach-proofs.log`, `reach-verify.log` and `reach-final-runtime.log` beside
the runtime log.

`runtime/bench/reachcachebench.ml` retains the graph and changes the request
ID on every tick. Its `single`, `eight` and `many` workloads cycle through
1, 8 and 32 source nodes, checking every response. The existing suite is
still the cold/reload measurement. `OL_SUITE_CHECK_ONLY=1` runs either
harness's correctness checks without timing; measured runs go through
benchq using `scratch/wasm-recovery/reach-bench-{host,linux}.sh`.

### Measured reach results at `cb62732`

Five interleaved rounds after all builds/tests finished, benchq headless
two cores, Docker Linux CPU 3, `ol-dev:wasmrt`, OCaml 5.3.0+flambda,
`OL_WASM_LIB=mixed`. Baseline is `OL_WASM_FUSE=1`; BFS is `rc`; memo is
`rc` with `OL_WASM_REACH_CACHE=1`. Every one of the 60 runs passed its
response checks. Units are microseconds. Module columns are medians of
the five profiler means; tick columns are medians of the five harness
sample medians. Tick time includes host input/output and response checks
(plus load/reset for cold), but no HTTP. Module means can exceed a
full-tick median because they include all calls and outliers.

| Workload | Baseline module | BFS module | Memo module | Baseline tick | BFS tick | Memo tick |
|---|---:|---:|---:|---:|---:|---:|
| cold/reload reach-200 | 42.9 | 15.9 | 16.1 | 56.703 | 31.102 | 31.795 |
| retained, repeated source | 35.5 | 10.2 | 8.3 | 34.954 | 11.035 | 8.766 |
| retained, eight sources | 45.4 | 10.6 | 8.3 | 45.389 | 11.550 | 8.887 |
| retained, 32 sources | 46.1 | 11.2 | 11.6 | 46.734 | 11.899 | 12.230 |

Cold BFS is 2.70x faster inside Wasm and 1.82x faster per full tick.
Memoized full ticks improve 3.99x for repeated requests and 5.11x for
eight rotating sources, each against the corresponding retained-state
baseline. The cache contributes a further 20.6% and 23.1% reduction in
full-tick time beyond BFS in those two workloads.

Cache counters across the five runs: cold 0 hits / 4,997 misses; repeated
source 16,635 / 5; eight sources 16,635 / 40; 32 sources 0 / 16,795. Thus
the cold improvement is independent of cache reuse. Cycling through 32
sources exceeds the eight-entry cache; its full-tick median was 0.331 us
(2.8%) above BFS alone. The cache remains optional. Cold memo's module
means ranged from 15.6 to 19.6 us; that outlier is retained.

Raw logs, all per-run values (`samples.csv`) and aggregate values
(`summary.json`) are in the main checkout's
`scratch/wasm-recovery/bench-reach-cb62732-20261110T172754Z/`.

### Keyed seed, counted response, one-pass closure (2026-11-16, `speed/reach`)

An instruction-count profile of the retained reach tick
(`OL_WASM_VARIANT=p`, reach-200, one source) put a third of the module's
work in the closure; the rest was the seed rule (a `show` and a string
comparison per edge per request) and the response (a pair, a cell and a
group tuple per reached node, a sort, the group code, then two folds).
Three changes, each with an A/B switch:

- `ShowKey` (proved; on in the elaborator, `OL_SHOWKEY=0` turns it off):
  `R(x, ps), s == show(x)` becomes `x = parse_int(s), s == show(x),
  R(x, ps)`, so the scan is a keyed lookup (the interpreter's first-key
  index, the generated binary search). `parse_show`: `parse_int` inverts
  `show_int`, so only the canonical decimal form matches ("01", "-0", "+1"
  match nothing, as before). `key_tick`: the rewritten program's ticks are
  the program's for every program, state and input; `key_prog_checked`
  keeps it only when it changes a rule and the result is `wf_prog`, and
  leaves rules that read their own stratum alone unless they already
  created values. It helps every backend, the interpreter included.
- `GirFuseCount` (proved refinement; `OL_WASM_FUSE=rc`, and `=ct` without
  the reach pass): a view collected only to be counted and summed is read
  from its table: a backward pass checks the rows are strictly increasing
  integer pairs (else a bail), then per group a binary search for its
  start, the count as a difference, the sum by a loop, and the response
  row. `crw_ok`, `fuse_count_ok`, `fuse_count_step_ok`. `=rc0` is the
  previous `=rc`.
- `WasmClosure2.f_closure2` (proved: `WasmClosureInst.closure_inst` and
  `closure_instF`, the edges an array or a carried table; the closure
  instance under `=rc`, `OL_WASM_CLOSURE=1` selects the unproved
  `WasmClosure.f_closure`): one pass over the edges (order check, id range,
  runs) instead of four. It is `WasmLib.st_inst`'s `PClosure` instance, so
  `OL_WASM_LIB=proved` has it; the bounded memo (`Reachcache.wrap`,
  `OL_WASM_REACH_CACHE=1`) stays outside the proved library.

`ClosureSet` proves the value level of the BFS (`cl_go_is_depth`: the
result is the sorted list of the table's rows and the reached rows, and the
fuel needed is the deepest level plus two, whatever order the search visits
nodes in). The machine-code proof of `f_closure2` is done (#201, #223,
2026-11-16; `f_closure2` itself unchanged): `theories/WasmClosure*.v`
prove the scans, the edge range and run index, the setup
(`WasmClosureSetupAll.setup_ok`), the search (edge, queue and level
loops: marked = `creach`, depth bounded by the levels), the marking,
queueing, key choice and emit loops, the key loop (`WasmClosureMain`:
`key_body_ok`, `keys_ok`, `main_ok`, the emitted keys contiguous at the
arena top, with the value-level invariant `WasmClosureKeys.KINV`), and the
instance (`WasmClosureInst`: the result is `cl_go`'s by
`ClosureSet.cl_go_is_depth`, fresh above the arena top). Open: a
sparse-id representation (#202), the fused reach step under
`GirWasmEndToEnd`'s theorem profile (#240), and #203, the quiet-machine
comparison with Node. Proofs in these files check membership of local
numbers by computation (`in_b`, `incl_b`): `tauto` in their large
contexts runs for many minutes.

Reach-200 with the graph kept (`OL_WASM_FUSE=rc`, 2026-11-17, shared
machine, medians of three alternating benchq launches, every response
checked): `OL_WASM_LIB=proved` still refuses it, for one instance only,
`PInsRows` on `[ref<(int, int)>; list<(int, int)>]` (the in-place insertion
of the kept edges, proved under its own frame contract, #221/#224);
`OL_WASM_LIB=proved_ins` (proved instances only, that insertion included)
runs it as fast as the mixed library: 3.60 against 3.48 us a request
(reachcachebench single), 3.73 against 3.83 us (suite, `OL_SUITE_RETAIN=1`).

Wasm instructions per retained tick (reach-200, one source,
`OL_WASM_VARIANT=p` over 33 ticks, an estimate that counts each executed
sequence's length): `=rc` 235K before; 145K with the keyed seed alone
(`=rc0`); 106K adding the count pass (`OL_WASM_CLOSURE=1`); 85K with all
three (closure 51K, count pass 26K, the rest 8K). Default fusion (`=1`):
734K before, 664K with the keyed seed. `=ct` (proved code only, no
closure): 605K.

Timings: benchq headless, two cores, Docker pinned to CPU 3, three
launches alternating the baseline binary (`perf/speed` at 59d9955) and
the new one, every response checked. The machine was heavily loaded by
other builds: the baseline's `=rc` retained tick measured 24.9 us here
against 11.0 us on 2026-11-10, so read the ratios, not the absolutes.
Microseconds; median of the three launches' medians (min over all samples
in brackets); module is `OL_WASM_PROF=1`'s mean step time.

| Workload | Baseline `=rc` | New `=rc` | New `=rc` + memo | Baseline `=1` | New `=1` |
|---|---:|---:|---:|---:|---:|
| retained, one source | 24.9 (15.0), module 18.5 | 10.9 (5.7), module 6.5 | 8.4 (7.0) | 83.8 | 58.2 |
| retained, eight sources | 27.0 (19.2), module 22.0 | 9.5 (6.9), module 6.0 | 8.8 (6.3) | 76.0 | 75.0 |
| retained, 32 sources | 22.8 (14.7), module 18.9 | 12.1 (8.1), module 7.5 | 16.2 (10.7) | 90.5 | 79.6 |
| suite reach-200, cold (reload per tick) | 78.2 | 54.2 | | | |
| suite reach-200, retained (`OL_SUITE_RETAIN=1`) | | 12.8 (7.9) | 10.2 (6.8) | | |

The todo and report programs' modules are byte-identical between the two
binaries (`OL_WASM_SAVE`), so their suite timings (which swung up to 2x
between launches) carry no code change. Interpreter paths on reach-200
(suite, medians of three): the reference tick 640 -> 443 us, generated
OCaml (`OL_INCR=genh`) 111 -> 82 us, `OL_INCR=ist` 558 -> 532 us.

After that, the step call was 3.0 us of a 5.3 us retained tick, and
writing the inputs 1.9 us (`OL_WASM_PROF=2`): reach's inputs include the
`found` view's `list<int>` column, so every tick went through
`Structured_codec.encode` (a zeroed 4 KiB buffer, every layout recomputed,
an intermediate string) for four flat facts. `Wasmio.Structured` now takes
the flat writer when no relation with a structured column has facts (the
same bytes; `wasm_codec_agrees` checks it against the structured encoder).
Six more launches (`scratch/reach/k1`-`k6`, still loaded; median of the
per-launch minimums, baseline `=rc` -> before the codec change -> after):
one source 13.7 -> 5.6 -> 3.6 us, eight 13.1 -> 5.6 -> 3.6, 32 sources
13.9 -> 6.7 -> 4.4; the memo 2.4, 2.4, 5.3. todo-get-10 also gains
(4.7 -> 2.7 us by the same statistic): its inputs include a view with a
list column too.

Node, in the same benchq session, interleaved, each run in its own
container on CPU 3 (`scratch/reach/n1`; Node 24 in `node:24-bookworm-slim`
running `bench/jsref/suite.mjs reach-200`, OL with `OL_WASM_FUSE=rc`,
responses checked on both sides): Node 6.57, 6.91, 6.32 us (min 4.55); OL
`reachcachebench single` 3.88, 3.70, 6.05 us (min 3.42), the suite's
retained mode 4.45, 4.48, 3.91 us; with `OL_WASM_REACH_CACHE=1` 2.3-2.8 us.
OL's tick includes encoding the request's facts, checking and indexing the
400 edges, the search, the count and sum, the response string and decoding
it; Node's times its `reach(adj)` over a prebuilt adjacency list. So on
reach-200 with the graph kept, OL's Wasm path passes Node by about 1.7x
(medians) without the memo, under `OL_WASM_FUSE=rc`, with the closure
instance unproved. After merging `perf/speed` at 518b160 (`scratch/reach/n2`,
same method): OL 4.21, 4.69, 3.88 us (min 3.70), the suite's retained mode
4.22, 4.90, 4.10, the memo 2.5-3.3; Node was disturbed in that session
(38.7, 38.3, 11.1 us). Logs: `scratch/reach/r2`-`r7`, `s1`-`s3`, `c1`,
`k1`-`k6`, `n1` and `n2` in the `speed-reach` worktree.

## Fix 2026-11-10: empty replacement tables compile

Commit `a77607a` restores the standard reach and report benchmarks.
The diagnostic confirmed the cause: a state relation without `next`
rules generated `PArr [XNil]`, inferred as `arr<bot>`, while the carried
header requires its declared row schema (for example `arr<(int, int)>`).
The table-type and row-size checks in `GirWasm.v` remain unchanged.

`GirGen.typed_empty_rows` preserves the value of the generated expression
and annotates a syntactically empty replacement with `PSortRows ts`.
The new proved `WasmPrimNil.f_nil_vec` instance returns an empty vector
with that schema, the current arena top and zero capacity. It takes
constant work and satisfies the existing allocation-provenance invariant.
The generator correctness and allocation proofs were updated; the final
`step_gst_sound_proved_st` statement still has both obligations supplied,
and `Print Assumptions` remains closed under the global context.

Validation passed: the full registered Rocq project; **536 proved-library
stateful ticks**, including the new two-table/no-next-rules regression
with strings, zero/small/normal gaps and reclamation; **336 carried ticks**;
**2400 randomized generated-code comparisons**; and **7002 server agreement
ticks**, including the existing trap/rollback cases. All six suite cases
also pass with fusion off/on and the supported reload/chained checks.
The suite check script now propagates a failed command's exit status;
previously its output filter could print a refusal but report success.
Runtime diagnostics now print each next table's inferred/expected type.

Fresh timing results at `a77607a`: microseconds, five interleaved rounds,
the same benchq/Docker/CPU configuration as the baseline below, after all
builds and checks finished. Wasm uses the mixed library. Module columns
are medians of per-run profiler means; full-tick columns include host
handling and reloading the initial state, and use medians of the harness
sample medians. All 35 timing runs completed and passed response checks.

| Case | Unfused module | Fused module (range) | Fused full tick | OCaml genh full tick |
|---|---:|---:|---:|---:|
| reach-200 | 46.0 | 42.5 (41.0-67.1) | 59.254 | 56.174 |
| report-300x1500, standard state deletion | 187.2 | 45.2 (42.9-46.3) | 148.505 | 220.567 |
| report variant retaining state | not measured | 19.1 (18.7-20.4) | 73.589 | not measured |

The reach run had one large outlier, retained in the reported range.
The standard report and retained-state variant remain distinct workloads.
Logs and sample/summary files are in the main checkout's
`scratch/wasm-recovery/bench-a77607a-refusal-fix/`; runtime verification is
`scratch/wasm-recovery/refusal-verify.log`, and the original type diagnostic
is `scratch/wasm-recovery/refusal-before.log`. Reproduction scripts are
`refusal-verify.sh` and `refusal-bench-{host,linux}.sh` in that directory's
parent; timing runs use benchq inside the shared Docker lock.

## Benchmark baseline 2026-11-10 (before the refusal fix)

Fresh measurements at `3cc17943b8271224ad9592b478631e98766ae14c`, after
closing the two stateful STEP obligations, before `a77607a`. The fix and
measurements above supersede this checkpoint's refusal statuses. The
proof completion itself did not change executable compiler/runtime code.

Five rounds, rotating the order of OCaml genh, unfused Wasm and fused
Wasm, through `benchq -Kind headless -Cores 2` and the shared Docker lock.
Docker ran on Linux CPU 3 in `ol-dev:wasmrt`, OCaml `5.3.0+flambda`.
The benchmark executable was rebuilt before timing; no builds ran in this
worktree during measurement. These are local-machine measurements, not
a controlled cross-machine comparison. Wasm used `OL_INCR=genh`,
`OL_GEN=1`, `OL_GEN_KIND=w`, `OL_WASM_LIB=mixed`, `OL_WASM_PROF=1` and
`OL_WASM_FUSE=0` or `1`. In particular, these are mixed-library timings,
not coverage or performance claims for the proved-only library.

Module-only step time, microseconds, median of five per-run profiler
means. The standard suite reloads the original state before each tick;
that reload and host-side input/output handling are outside this column.

| Case | Unfused Wasm | Fused Wasm | Fused range | Unfused / fused |
|---|---:|---:|---:|---:|
| todo-get-10 | 2.3 | 0.9 | 0.9-1.0 | 2.6x |
| todo-get-100 | 18.5 | 4.7 | 4.7-5.6 | 3.9x |
| todo-get-1000 | 177.9 | 47.2 | 46.4-49.1 | 3.8x |
| todo-post-1000 | 3.2 | 3.1 | 3.0-3.4 | 1.0x |
| reach-200 | REFUSED | REFUSED | | |
| report-300x1500 | REFUSED | REFUSED | | |
| report variant retaining state (`bench/fusionvar/rk`) | not measured | 19.7 | 18.8-20.9 | |

**Coverage regression at this checkpoint:** the standard reach and report cases refuse to
compile in all five rounds, with fusion both off and on. The old timings
for those cases are therefore not results for this checkpoint. The retained
report variant changes the next-state semantics and must stay a separate
row. The refusal's cause has not been established by this measurement;
the recovered `5d8d1c0` table-type/row-size checks are a candidate to
investigate, especially for empty next-state tables. No checks were
bypassed to obtain a timing.

Full harness tick times, microseconds, median of five runs' sample
medians. The reload column includes resetting/loading state before every
tick. Chained Wasm uses `OL_WASM_NORELOAD=1`, keeps state across requests,
and was measured in a separate five-round pass. No HTTP is included.

| Case | OCaml genh | Fused Wasm, reload | Fused Wasm, chained |
|---|---:|---:|---:|
| todo-get-10 | 2.084 | 2.563 | 2.008 |
| todo-get-100 | 21.635 | 16.516 | 13.770 |
| todo-get-1000 | 228.256 | 158.936 | 124.186 |
| todo-post-1000 | 0.577 | 32.421 | 13.828 |
| reach-200 | 56.747 | REFUSED | not applicable |
| report-300x1500 | 214.607 | REFUSED | not applicable |
| report variant retaining state | not measured | 68.843 | not measured |

The chained POST case grows the table on each request (6657 Wasm steps
per run); its module-only mean is 11.6 us, versus 3.1 us for the fixed
1000-row reload case. It is not a constant-size 1000-row insertion
measurement, and adaptive iteration counts differ from native genh.
All successful runs passed the harness's interpreter agreement and
response-hash checks; refusals were recorded as failures, not fallback
timings. There were no reclaims in the Wasm timing runs.

Raw logs, `samples.csv`, `summary.json` and chained results are under the
main checkout's `scratch/wasm-recovery/bench-3cc1794-20261110/`.
Reproduction scripts are `scratch/wasm-recovery/bench-3cc1794-{host,linux}.sh`;
run the host script through the build lock and benchq with arguments
`1` through `5`, then `chained`. Image ID:
`sha256:805f1f7a3518773a6f9ea8a8787790b806c2b828d8338e1b4dd3d46e0e2289c5`.

## Update 2026-11-10: both stateful STEP obligations are closed

`GirWasmCarriedStateShape.proved_st_tables_arrays` proves the generated
next-table types, and
`GirWasmCarriedStateOutputs.proved_st_prefix_tables` proves the complete
allocation-provenance obligation for the actual compiled prefix.
`GirWasmCarriedStateOutputs.step_gst_sound_proved_st` supplies both to
the stateful STEP assembly for `proved_lib_st`. Its type retains the
ordinary compilation, initial-state, server-state and normally returning
execution preconditions; it takes no table-shape or allocation-provenance
proof from the caller and imposes no state-free restriction.

The proof follows the existing generated program and concrete execution:

- `GirGenStateScope` and `GirWasmCarriedStateLayout` recover each
  replacement definition, its common earlier global context, and the
  generated added/removed-row outputs. `GirWasmGlobalFrame` proves that
  unused globals do not affect compilation or the relevant footprint.
- `GirWasmCarriedStateOrigin`, `GirWasmCarriedStateAlloc` and
  `GirWasmCarriedStateTrace` track actual sort/merge calls and intermediate
  definition executions. Each replacement table has fresh capacity and
  row-copy origins whose indirect payloads avoid its own buffer.
- `GirWasmCarriedStateFoot` proves pairwise separation of table buffers
  and inter-table value footprints, using the earlier global context at
  each actual intermediate memory.
- `GirWasmCarriedRowRelocate`, `GirWasmFootFoldTail`,
  `GirWasmCarriedDecode`, `GirWasmCarriedOutputOperands` and
  `GirWasmCarriedDeltaMerge` carry those footprints through both delta
  operands, the allocating minus call, and the generated row decoder.
- `GirWasmOutputTrace` composes the actual output executions.
  `GirWasmCarriedStateOutputs.proved_st_output_footprints` instantiates
  that composition for declared outputs and both generated delta
  directions, completing `prefix_tables` and the final STEP theorem.

No `Admitted` or new axioms are used. This proof completion adds no
compiler restrictions, runtime checks or fallback. Production compiler
and runtime code have not changed since the verified recovery checkpoint.
Default-on rollout and performance review are separate work.

Validation: the full registered Rocq project builds in `ol-dev:par`.
`Print Assumptions` reports the final provenance and STEP theorems closed
under the global context; the printed STEP type also confirms that both
obligation arguments have been supplied. The proof log is in the main
checkout's `scratch/wasm-recovery/proofs-check.log`.

The runtime checkpoint was previously verified in `ol-dev:wasmrt`:
**520 proved-library stateful ticks**, all **336 existing carried ticks**,
and **7002 server agreement ticks** passed, including 39 pre-insertion
traps and 53 failures after insertion. The stateful cases cover integer
and string replacement, two tables sharing strings, generated strings,
retained rows, empty transitions, zero/9-byte/normal gaps, and reclamation
after every step. Dune sets `OL_GEN=check` and `OL_WASM_LIB=proved` for
that test; direct invocation must set both. A build without Wasmtime
explicitly skips execution. These runtime suites predate the final
proof-only changes; their logs are `scratch/wasm-recovery/verify.log`
and `stateful-runtime.log` in the main checkout.

## Recovery 2026-11-09 (Codex, `codex/wasm-resume-20261109`)

This section records the recovery checkpoint. The update above supersedes
its open-proof status and earlier runtime coverage counts.

The Claude conversation **Outcome lang evaluation** stopped at its usage
limit after integration commit `5972a77`. Its final integration build
completed successfully after the coordinator stopped. This recovery uses
that integration commit, not main's older Wasm handoff. Main also has
independent application/runtime work; it has not been merged here.

All five interrupted pieces have local recovery snapshots in the main
checkout's `scratch/wasm-recovery/`: `cstep.zip`, `plib2.zip`,
`gproof.zip`, `cperf.zip`, `reach.zip`, and `manifest.json`. The snapshots
contain dirty file contents, binary working/index patches, and base
commits. The manifest records the compiler piece's unfinished merge of
`e552523` as well. Original worktrees are untouched.

This branch merges cstep's `ffbd15f` (the keep-boundary invariant fix)
and `5d8d1c0` (table-type and row-size compiler checks), and recovers
`GirWasmCarriedSuffixTab.v` plus its detailed handoff below. The last
Claude compile of that file failed at line 1299: `Y is already used`.
The colliding binder has been renamed. A second failure in the final
static-data frame argument is fixed by explicitly deriving each byte's
lower bound from the data segment's start. The statement and its premises
are unchanged. The recovered proof and `GirWasmCarriedStateful.v` are
registered in `_CoqProject`; the full Rocq build passes against the
integration dependencies, and the new module's assumption checks are closed.

New library facts in `GirWasmCarriedStateful.v`, `proved_lib_st_no_insertion` and
`proved_lib_st_arr_type` discharge the no-insertion instance condition
and establish that every accepted PArr instance returns an array.
`step_gst_sound_st_from_prefix` supplies the stateful library's proved
value and footprint contracts to the suffix assembly. It still takes
**both** `step_tables_arrays` and `step_prefix_tables` as explicit
arguments. These are generator/table-shape and allocation-provenance
obligations; the PArr instance fact alone does not prove them.
`Print Assumptions` being closed is not evidence that those arguments
have been supplied. The unconditional stateful theorem and default-on
review remain unfinished.

The new `runtime/test/wasm_proved_stateful.ml` checks actual generated
load/step/dump code for integer and string replacement-state programs.
Both have a state relation and compile using `proved_lib_st` alone;
neither can pass by being state-free or by selecting a mixed library.
This is compilation coverage, not the missing provenance proof.

Validation: full Rocq build and assumption checks pass; both stateful
compilation cases pass; `wasm_carried` passes all 336 ticks (small/zero
gaps, forced reclamation, generated strings, deletions); `gen_server`
passes native and Wasmtime agreement, including rollback/reload, 39
pre-insertion traps and 53 failures after insertion. Runtime checks used
`ol-dev:wasmrt`, OCaml 5.3.0+flambda and `OL_GEN=check`; the plain
`ol-dev:par` image skips Wasmtime tests and is not sufficient. Commands
and the final log are in the main checkout's
`scratch/wasm-recovery/verify.sh` and `verify.log`. `git diff --check`
also passes.

Next: finish the generated next-table shape using `cgh_next`/`cg_head`
and the PArr instance fact, then establish the prefix provenance as
described in the fourth STEP holder's handoff. Resume plib2's list-column
comparison/regression work, group instance proofs, the compiler merge,
and reach from their separate snapshots/worktrees. No new benchmark
numbers have been measured in this recovery.

# RESUME HERE (written 2026-11-08, end of the first build session)

This is the entry point for continuing the proved WebAssembly backend. Read
this section, then the per-piece status sections it points to. Everything
below is on branch `main` after the merge of `wasm-backend`; the per-piece
branches (`wasm-simA`, `wasm-tick`, `wasm-carried`, `wasm-footA`, `wasm-footB`,
`wasm-prims`, `wasm-fusion`, `wasm-server`, `wasm-parith`) are fully merged
and can be deleted or reused.

## Update 2026-11-09 (second session, coordinator; integration branch `wasm-backend`)

Read this block first; the sections below it are the 2026-11-08 state and
the per-piece status sections hold the details.

- Carried-state theorem: `step_gst_sound` is assembled and every named
  premise except `step_suffix_save` is closed (load obligations closed on
  `wasm-cload`, merged; `step_generated_plan`, `step_keep_control`,
  `step_keep_values`, `step_keep_outputs`, `step_retained_bound` merged at
  d803dc0; `step_keep_ownership` closed on branch `wasm-cstep`, not yet
  merged). Two statement changes were made and accepted: the invariant
  gained `caps_apart` (capacities pairwise apart) and `step_suffix_save`'s
  postcondition is `suffix_ready /\ suffix_bound`. The instantiation at
  `proved_lib` (`step_gst_sound_proved_library`) takes one argument.
  FINDING (wasm-cstep, "Tick and carried theorems: status"): `proved_lib`
  cannot compile the generator's step for a program with a state relation
  (no `PToList` instance; `PArr [XNil]` and `PMergeRows [XNil; _]` have no
  instance at `YL YBot`), so at `proved_lib` the theorem would cover only
  state-free programs. Piece `wasm-plib` (started 2026-11-09) adds those
  instances, proved, as a SUPERSET library `WasmLib.proved_lib_st`
  (`proved_lib` itself is unchanged, so the stateless route below keeps
  compiling; `mixed_lib` falls back through it; handoff section "Proved
  library: stateful steps"). LANDED at bfe2e60: `proved_lib_st` with
  `proved_lib_st_ok`/`proved_lib_st_okF` closed. Two caveats: (a) no suite
  step compiles under it yet, because the collect views' rows have list
  columns and row comparison (`WasmRows.cmpb`) is flat-only; (b) the
  default path regressed with the new proved instances (todo-get-1000
  fused 46.6 vs 41.2 us with `OL_WASM_LIB=mixed_old`; report 135 vs 130).
  Round 2 (live, `wasm-plib2`): remove the regression (the default must
  not get slower), list-column row comparison proved and the sort/merge
  gates widened, full corpus and Friendzi runs.
  Third STEP holder, merged at bcf5a40: `step_keep_ownership` closed for any
  library; `step_gst_sound_proved` (GirWasmCarriedProvedSuffix.v) is
  `step_gst_sound` at `proved_lib` with NO premise, "Closed under the
  global context", but through `proved_step_stateless` (at `proved_lib`
  every step input has no tables), so it covers state-free programs only.
  Round 4 (live, `wasm-cstep`): the lwf1 fix, the tabled `step_suffix_save`
  for a general library modulo named instance hypotheses, then the
  instantiation at `proved_lib_st` (`step_gst_sound_proved_st`), then the
  `proved_lib_ins` restriction plan.
- Fusion (third holder, merged at f2cc736): the two page copies are gone,
  LIGHT is unboxed, and rewrite 7 (`PGroupFold`, GIR side proved, Wasm
  instance `WasmGroupFold.f_groupfold` NOT proved) is wired as
  `OL_WASM_FUSE=1`; `=rs` is the previous all-proved-Wasm variant.
  todo-get-1000 module-only 42.3 us = the design-shape reference `fd`
  (41.5-43.1 in the same runs); NOTE `fd` is the design's target GIR shape
  compiled by our compiler, not the handwritten module (16.7 us): the
  remaining todo gap is the compiled loop's per-row cost (checked `PGet`,
  checked index subtractions, the `PAppend` call with its end-of-arena
  test, digits, escape), i.e. the compiler perf queue, item 4 below.
  report-300x1500 135.3 us (unfused 207; ceiling 7.4): the pairs list is
  still built; the design's full rewrite 7 scans the order table directly.
  Fourth holder (merged at f893af3): full rewrite 7 reads the order table
  (`Gir.PGroupFoldT`, pass `GirFuseTab.fuse_tab` = `OL_WASM_FUSE=1`, `=gf`
  the previous one; GIR side proved; Wasm instance `WasmTabFold.f_tabfold`
  NOT proved, routed to `wasm-gproof`): report-300x1500 ~92 us. FINDING:
  ~43 of those us are the step deleting report's whole state each tick
  (the suite's report.ol has no `next` rules, so 1800 deletions cross the
  boundary every step); with the state kept (`bench/fusionvar/rk`) the
  step is 49.5 us, which is the number comparable to the handwritten 7.4
  (the handwritten module keeps its tables). Report's own 49.5 by parts:
  `PGroupFoldT` + copy 13-17, per-customer line 19-24 (two binary searches
  8-10), collect + response 15-18; each line materialised three times.
  Fifth holder (merged at 942b05f): the lines are written straight into
  the body (`GirFuseLines.fuse_lines` = `OL_WASM_FUSE=1`, `=tb` the
  previous one, `=ln` without the alignment check) and the customer lookup
  skips the binary searches when customers and sums are aligned (run-time
  check `achk`, `bs_aligned`); 11 theorems closed, no new primitive or
  instance. report with state kept 35.7 us under heavy load (from 49.5;
  by parts: `PGroupFoldT` + copy ~19, checks 1-3, loop + row ~5); what
  remains is the `PGroupFoldT` instance (gproof piece, ~12-14), `PAppend`
  + decimal inlined (cperf piece, ~1.5), one merged check pass (~0.5-1),
  the step baseline ~2 (carried piece). For report.ol itself, deleting the
  whole state every tick (~45 us) still dominates: the boundary proposals
  P1-P3 (lazy delta), item 7. The fusion worktree is free.
- Pieces live on 2026-11-09 evening: `wasm-cstep` (close `step_suffix_save`,
  closed `step_gst_sound_proved_library`, then `proved_lib_ins` statement);
  `wasm-plib` (proved `PToList`/`PArr [YL YBot]`/merge-at-nil instances,
  `OL_WASM_LIB=proved` diagnostic, stateful steps compile under
  `proved_lib`); `wasm-fuse` round 4 (report: full rewrite 7 over the order
  table, remaining per-row work; `OL_WASM_FUSE=rs` stays all-proved);
  `wasm-gproof` (prove `f_groupv` and `f_groupfold` against `GroupCore`,
  move them into `proved_inst`); `wasm-cperf` (compiler per-row piece for
  todo, started after the third STEP holder landed: attribution by parts,
  the scan compile case, `PAppend` inlined, then the parked PArith
  constant-leaf + Barrett branch `wasm-simA-parith-wip`; it must not touch
  `compile_carried`'s wrapper); `wasm-reach` (started on the user's go,
  2026-11-09 evening: attribution of reach-200's ~50 us, then a closure
  primitive for the transitive-closure shape of linear recursive rules,
  GIR rewrite proved as a refinement in GirFuseReach.v, BFS Wasm instance
  with a seen byte per node, then its proof; handoff section "Reach
  piece"). Worktrees: ../outcome-lang-wasm-{cstep,plib,fuse,gproof,cperf,reach}.
- Numbers (module-only step, carried kind, benchq headless 2 cores,
  interleaved medians, other agents' builds running): todo-get-1000 unfused
  190.6, fused 42.3, `fd` 41.5-43.1, handwritten 16.7; report-300x1500
  unfused 207-234, `rs` 194-218, `gf` 135-146, `=1` (`fuse_tab`) ~92,
  state kept (`rk`) 49.5, handwritten 7.4; reach-200 unchanged (~50,
  handwritten 0.65; the `wasm-reach` piece).
- Still true: everything opt-in (`OL_GEN_KIND=w`, `OL_WASM_FUSE=1`),
  LANGUAGE.md says "unproved until further notice", nothing pushed since
  origin/main 9f4dbd4 (2026-11-08); the default-on review (item 6) waits
  for the carried theorem closed at a library that compiles the real
  programs, the group instances proved, and the user's sign-off.

## What exists and is proved (all closed under the global context, no Admitted)

- `theories/WasmSub.v`: the Wasm subset and its big-step semantics, frozen;
  differentially tested against wasmtime 37 on 20,000 random programs
  (`runtime/test/wasmsub_agrees.ml`); encoder `WasmSubEncode.v` (trusted,
  table-driven).
- `theories/GirWasm.v`: the compiler (typed flat layout, arena, alloc,
  `compile_tick`, `compile_carried` with load/step/dump and the in-place
  carried tables, PArith modular path, inline bump allocation, concat
  chains, map-to-array for scalar elements).
- Expression-level simulation: `GirWasmSimAll.sim_all_ok` /
  `compile_value_sound_all` over `okA` = every construct and primitive.
- THE TICK THEOREM: `GirWasmTickGen.compile_tick_tick_okA`: for any program,
  encode inputs (WasmCodec) -> invoke the entry -> decode outputs = `tick`'s
  outputs. Soundness only (a trap is a fallback to the proved interpreter).
- Carried state, partial: `GirWasmCarried*.v`: `cinv` (tables at their
  headers below global 1), `cinv_reset`/`cinv_write`, `compile_carried_inv`,
  `dump_sound`; round 2 proves `GirWasmCarriedLoad.load_sound` and
  `GirWasmCarriedGen.load_genh_sound`. `cload` now checks each result's
  row type against its state schema, discharging the old `load_types`
  hypothesis. NOT proved: `step_sound` (the epilogue: keep_str/move_tab/
  keep_tab/counts_pro; the union frame and strengthened output invariant
  are now in `GirWasmFootUnion.v`/`GirWasmFootOut.v`, still to be integrated;
  also needs `lib_okF`, a stronger carried layout invariant, and a named
  PInsRows frame and footprint hypotheses) and the composition into
  GirServer's gst form.
- Footprint companion (needed by load/step): `GirWasmFoot.v` (fsY, fenv,
  simF, sime_f, fsY_write, fsY_fsafe) and the cases for every data construct
  (`GirWasmFootSim/Cons/Match.v`), all loops and scalar maps
  (`GirWasmFootLoop/FootFoldL/FootMap/FootCases.v`),
  XPrim (`GirWasmTabFoot.prim_simF`) and concat (`GirWasmConcatFoot.v`), the
  library obligation `inst_okF`/`lib_okF` (`GirWasmLibFoot.v`) proved for
  the whole `proved_lib` (`WasmLibFoot.proved_lib_okF`, primitives round 8;
  `foot_lib` is now an alias).
  `GirWasmFootAll.sime_f_all` is closed (all `okA`, assuming `lib_ok` and
  `lib_okF`), with footprint companions for heads and concat chains.
- Proved library for stateful steps (`wasm-plib`, 2026-11-09):
  `WasmLib.proved_lib_st` (superset of `proved_lib`: PToList, the typed-nil
  PArr/merges, vector-list merges, PArr on rows with list columns) with
  `proved_lib_st_ok` (lib_ok) and `WasmLibStFoot.proved_lib_st_okF`
  (lib_okF), closed; `OL_WASM_LIB=proved` selects it. Still refused in
  every suite program: sort/merge of rows with a list column (collect
  views). Section "Proved library: stateful steps".
- Primitives (`WasmPrims*.v`, `WasmSort*.v`, `WasmMergeV.v`, `WasmPairs.v`,
  `WasmLib.v`): 16+ proved and bridged; the proved/mixed library is the
  module's DEFAULT (`OL_WASM_LIB=bench` restores the stand-in); the stand-in
  `GirWasmBench.v` still serves: PGet, PToList, PArr on unsupported YL layouts,
  PCmp, PTabEq, YL-argument merge/minus, PAppend, PGroupFold, and
  the remaining corpus primitives (ORev, OByte, OSlice, OFind, ORepeat,
  OSplit). `WasmGroup.GroupCore` value level proved; the Wasm hash grouping
  `WasmGroupV.f_groupv` is written, extracted and tested (OL_WASM_GROUP=1,
  measurement only, unproved) but measured only ~4% faster than the proved
  plain sort on report, so its proof is low priority. OEscape and OJoin are
  proved and default; PSortPairs covers pair-valued collects (`flat_val`),
  so report's collects run the proved sort. OParseInt, OPrefix and OCharLen
  are proved and bridged (primitives round 9), including both GIR integer
  endpoints and arbitrary-byte character counting.
  Round 11 adds proved list PArr for inline nonzero word layouts and
  closes both insertion contracts for the default mixed library:
  `WasmInsRowsRun.mixed_pinsrows_frame` / `mixed_pinsrows_frameF`.
  Insertion merges through fresh scratch and copies back into the owned
  capacity, or publishes a fresh doubled buffer on growth. See the
  primitives round-11 status for limits.
- Runtime: `runtime/wasmrt/` (wasmtime 37.0.3 bindings, time and memory
  limits, module cache), proved codec `WasmCodec.v` with fast realizations
  (agreement-tested), carried kind `OL_GEN_KIND=w` in the server through the
  KH machinery with rollback by reload, host boundary 0.37 us/step,
  corpus runner `bench/corpus.sh` (18/18 web programs compile and agree
  after the round-11 bottom-condition compiler fix), Friendzi
  438/438 ticks with no traps. LANGUAGE.md documents the kind (opt-in,
  "unproved until further notice": update when carried state is proved).
- Fusion pass (`GirFuse.v`, `GirFuseGroup.v`, behind `OL_WASM_FUSE=1`):
  render fusion with `PAppend`, seed rewrite, group fusion with equal keys,
  all proved as refinements; no suite benchmark bails; Friendzi agrees.
  todo-get-1000 module-only at 0.44x of unfused (~80 us loaded).
  `GirFuseView.v` (sixth holder): a view read by exactly one definition is
  moved into its reader (proved refinement, NOT wired into girwasm.ml/
  Extract.v yet). The sixth holder found that the written plan for parts
  (iii)-(iv) would make todo-get-1000 SLOWER (both readers would rebuild the
  per-row strings): the corrected plan is a light emptiness test for R2 and
  the page built straight from the emissions in ascending index order for
  R1 (the hand-built target shape, OL_WASM_FUSE_EXP=fd, measured 37 us).
  NOT done: that corrected (iii)-(iv), rewrite 7 (`PGroupFold` for report),
  the `vstep` equal-values skip.

## Numbers (module alone, carried, us; loaded machine; ceiling = bench/wasmceiling;
JS = idiomatic JavaScript on Node 24, bench/jsref/suite.mjs, same hashes)

| benchmark | interpreter | OCaml genh | Wasm unfused | Wasm fused | JS | suite Rust | ceiling |
|---|---|---|---|---|---|---|---|
| todo-get-1000 | 640 | 219 | 183 | ~80 | 275-333 | 65 | 16.7 |
| todo-post-1000 | 21 | 0.5 | 0.5 | 0.5 | 0.008 (no boundary) | 0.025 | 0.015 |
| reach-200 | 231 | 53 | ~52 | ~50 | 4.5-6.5 | 6.8 | 0.65 |
| report-300x1500 | 640 | 194 | ~200 | ~200 | 40-80 | 28 | 7.4 |

Server (requests/s, 1000 todos, 0% / 10% POST): default 906/758, genh
2942/1743, w 2894/1687 (within genh's spread). Friendzi all ticks: incr 359
ms, genh 610, genm 192, w 705 before the proved library and mod_form
(both measured faster per event since; rerun needed).

## What is left, in priority order

1. CARRIED-STATE THEOREM (critical path to default-on): consume the closed
   `GirWasmFootAll.sime_f_all` (F1 handoff in "Footprint companion:
   status") and `WasmLibFoot.proved_lib_okF`; the separate row/string
   provenance companions are closed (primitives round 8, F2 request); then
   `step_sound` (`load_sound` and its genh composition are now proved;
   carried handoff in "Tick and carried theorems: status"), then compose
   into GirServer's gst form; PInsRows
   proved (frame proposal in the primitives section) closes the last
   hypothesis.
2. FUSION: done for the todo render and report's computation (2026-11-16,
   "Twelfth holder" in "Implementation status (fusion piece)"): full tick
   todo-get-1000 ~40 us loaded, report-kept ~15; what is left there is
   proving the `PAppend`/`PGroupFoldT` instances and report.ol's per-tick
   deletion of its whole state.
3. PRIMITIVES: PInsRows nonempty insertion paths (round 9 closed the empty
   paths and value/frame prerequisites); accessors; GroupCore Wasm side
   + PSortPairs through it. Escape/join/parse/prefix/charlen are bridged.
4. COMPILER PERF (queue in "Proof handoff"): parked branch
   `wasm-simA-parith-wip` (constant leaves + Barrett, 5 steps listed); the
   scan compile case; PAppend inlined; representation round (b): distinct
   cell addresses -> list length bound.
5. TERMINATION (decided, deferred): `pl_fuel` bound in prim_lib, `gcost`
   over geval, total `sim` via the wpx_*_total lemmas ("Proof B: status").
6. DEFAULT-ON REVIEW: once 1 is closed: OL_GEN=check over suite, gen_server,
   corpus, Friendzi; quiet-machine benchmark table; par.sh; then the user's
   sign-off per the proved-before-core rule; update LANGUAGE.md's
   "unproved until further notice".
7. Later: visited-set strategy for linear recursion (reach), boundary
   proposals P1-P3, hash grouping for PSortPairs everywhere, strata
   skipping (genm's algorithm) on the Wasm path.

## How the work was run (keep doing this)

- One agent per piece, each in its own worktree/branch off the integration
  branch; the coordinator verifies (whole-tree `bash build.sh -j4`, Print
  Assumptions closed, agreement checks) and merges; agents merge the
  integration branch before every commit they report and name any other
  agent's file their change breaks.
- Every Docker build/test/benchmark through a 2-slot lock script (the VM
  died under more): scratchpad `ol_build_lock.sh` in this session; recreate
  it (mkdir-based slots, reads the owner file's first line only).
- Container-side `timeout 1200` on every proof check (looping `nia` hung
  containers); `zl` instead of `nia`; explicit `proj1` terms instead of
  `apply ... in` on hypotheses mentioning `sime` (14 GB memory trap);
  `cbn beta in H` before `destruct ... eqn:`; keep `NoDup` folded for lia.
- Write Coq text with Write/Edit, never shell heredocs (backslashes and
  quotes get mangled); bash scripts with LF endings.
- Benchmarks only through benchq (`-Kind headless -Cores 2`), medians,
  alternating A/B, say what else was running.
- Agents run out of context after ~400-600k tokens: each stops at a commit
  boundary and writes a handoff in its status section; the next holder
  reads only that section and greps for names.


Status (2026-11-07): design and work split. Nothing built yet. Integration
branch `wasm-backend` (worktree `../outcome-lang-wasm`); each piece is made on
its own branch `wasm-<piece>` in its own worktree and merged here after
verification. Nothing on a default path changes until the whole chain is
proved and measured; the backend is opt-in (`OL_GEN_KIND=w`) until then.

## Why

The OCaml target caps the generated code at 4-8x from Rust: GC, materialized
lists, immutable strings (research_notes/compiled_evaluation.md, codegen.md).
Hand-written Wasm in wasmtime equals Rust written with flat tables
(bench/wasmceiling/README.md): todo-get-1000 16.7 µs against genh's 219,
report 7.4 against 194, reach 0.65 against 53. A proved translation from GIR to
Wasm keeps [proved before core]: what runs is what was proved, compiled by a
trusted compiler of a specified language (wasmtime for Wasm, as the OCaml
compiler is for OCaml today).

## Architecture

```
ol program --(GirGen, proved)--> GIR program
    --(GirWasm.compile, proved against WasmSub)--> Wasm module (WasmSub AST)
    --(binary encoder for the subset, written in Rocq, trusted)--> bytes
       [WasmSub's extracted interpreter is differentially tested against
        wasmtime on random subset programs: that is the check that the
        semantics means what the engine executes]
    --(wasmtime, trusted)--> native code; runtime/wasmrt drives it from OCaml
```

One proof layer and one validation layer (decided 2026-11-07: WasmCert-Coq is
not used; the user wants the backend to be ours end to end, and the subset is
small enough that its semantics is checked by testing against the engine, as
the repo checks every other trusted realization):

1. **WasmSub** (`theories/WasmSub.v`): the subset of Wasm the compiler emits, as
   its own inductive AST with a *big-step, fuel-indexed, functional* semantics
   over a byte memory. Everything the compiler proves is against this
   semantics, with Print Assumptions closed. It depends only on Stdlib. It is
   the specification of the target: the trusted claim is that it agrees with
   the Wasm specification on the subset.
2. **Differential validation** (`runtime/test/wasmsub_agrees.ml`): WasmSub's
   extracted interpreter against wasmtime on thousands of random subset
   programs, stressing numerics edges, address arithmetic, memory.grow,
   fill/copy overlap and nested labels, comparing results, traps and final
   memory. Part of `dune test`.

WasmSub.v is owned by the compiler piece and must be committed first and kept
stable (any later change to its syntax or semantics is announced to the
coordinator the same day).

### WasmSub, the subset

wasm32, one linear memory, no tables beyond what direct calls need, no
imports except the host's `bail` signal (or a returned flag), no SIMD, no
threads, no floats. Instructions: `i32`/`i64` const, add/sub/mul/div_s/rem_s,
and/or/xor/shl/shr_s/shr_u, eq/ne/lt_s/le_s/gt_s/ge_s/eqz, extend/wrap,
local.get/set/tee, global.get/set, i32/i64 load/store with offset (all
widths: load8_u, load16_u, store8, store16, i64.load/store), `block`, `loop`,
`br`, `br_if`, `if`/`else`, `return`, `call`, `memory.size`, `memory.grow`,
`memory.fill`, `memory.copy`, `unreachable` (a bail). Functions have typed
params, locals and at most one result. Structured control is the only
control. The big-step semantics: `exec (fuel) (module) (frame) (instrs) (stack) (mem) : outcome`
with outcomes Normal / Branch n / Return / Trap / OutOfFuel; a trap is a bail
(the caller falls back to the proved interpreter, as today's `None`).
Overflow: GIR integers are in `[-2^62, 2^62-1]` (`Gir.in_range`); i64
arithmetic on them cannot wrap, and the compiler range-checks results as the
OCaml printer does (`PArith` falls back by bailing to the host's `ceval`).

### Memory layout (owned by the compiler piece, documented in GirWasm.v)

- Linear memory = [static data | carried tables region | scratch arena]. The
  arena is a bump allocator reset at the start of every tick; nothing
  allocated in a tick survives it except what `PInsRows` writes into carried
  tables.
- Native representations of `gv`: `GI` as i64; `GB` as i32 0/1; `GU` as
  nothing; `GS` as (ptr, len) with bytes in memory, immutable once written;
  `GT` as a fixed-layout record of its fields' representations (field offsets
  from the column types `ty`); `GInl`/`GInr` as a tag word plus payload; `GL`
  and `GA` as (ptr, count) over contiguous rows of the element layout (lists
  are built by appending to the arena, `XFoldR` iterates downward); `GRef loc
  l` as a table header {ptr, count, capacity} at a fixed address per `loc`,
  rows contiguous, growable (capacity doubling by `memory.grow` or
  reallocation inside the tables region); `GRaw` never exists inside the
  module: boxed values are decoded at the host boundary by `PRowEnc`/`PRowDec`
  (the host codec piece), so a program whose GIR keeps a `GRaw` past the
  boundary is not compiled (compile returns None, as today's printer refuses
  what it cannot print).
- A representation relation `repr : ty -> gv -> mem -> ptr/val -> Prop` and
  a layout invariant over the whole memory (arena pointer, tables region,
  static data) are the backbone of the simulation proof. Strings and rows
  are immutable; only table headers, table rows (via `PInsRows`) and the
  arena pointer change.

### Compiler (`theories/GirWasm.v`, `GirWasmProof.v`)

`compile : gprog -> option wmodule`, structurally recursive on `ge`, in a
compile-time environment mapping GIR locals and globals to Wasm locals,
globals or memory. `XLet`/`XWith` are locals; `XIf`/`XCase`/`XMatchL` are
`if`; `XFoldR`/`XRange`/`XWhile` are `loop`s with a counter (the fuel of
`XWhile` is a literal bound); `XBail` is `unreachable`; `XPrim p` calls the
runtime function for `p` (the primitives piece), monomorphized by its type
arguments (`ts`), with `PUn`/`PBin` compiled inline for the operators the
piece supports and refused otherwise. Entry points: `tick(inputs_ptr) ->
outputs_ptr` plus `load`/`dump`/`step` for carried state, mirroring
`GirGen.ir_exec`/`ir_step`/`ir_load`/`ir_dump` so `runtime/girhook/gir_hook.ml`
can dispatch to it as a fourth kind.

Theorem shape (the only one the backend needs):
```
compile p = Some M ->
repr_inputs inputs mem0 ->
run_prog p inputs = Some v ->
exists fuel mem' r, exec fuel M (entry) ... mem0 = Normal /\ repr v mem' r
```
and its carried-state forms (`genh`-style, in place) stated the way
`GirInPlace.genh_tick_spec` and `GirFrame.genh_inplace_spec` are. When
`run_prog` is `None` the module may trap or return anything: the host treats
a trap as the bail and falls back; a non-trapping result when GIR bails
would be a soundness bug, so the theorem is stated in both directions where
GIR's bail is decidable at the boundary, or the host runs the proved
interpreter on `None`. Prove against WasmSub's big-step semantics with a
simulation that is *equational*, in the style of GirProof.v, not against
small-step reduction.

### Primitives (`theories/WasmPrims.v`, in WasmSub)

Each `prim` the compiler calls is a WasmSub function (or family by `ts`):
sort rows (merge sort over rows in the arena), merge, minus, row compare,
row equality, binary searches, table equality, insert rows in place,
`PArr`/`PToList`/`PLen`/`PGet` (identity or header reads under the layout),
and the `unop`/`binop` operators the suite and Friendzi use: `OConcat`,
`OEscape`, `OShow` (decimal printing), string length, string compare,
equality, the integer operators. Each has a theorem `exec ... = Normal /\
repr (prim_sem p args) ...` under the layout invariant. Written as WasmSub
AST terms in Rocq (not WAT), so they are proved once and emitted by the
compiler as module functions. The hand-written WAT in bench/wasmceiling is
the performance target and the idiom guide (byte-class table for escape,
inline stores for short constants, backward digit loop, used-slot clearing).

### Host boundary (`theories/WasmCodec.v`, `runtime/wasmrt/`)

Facts in: the tick's input facts are encoded by the OCaml host into the
module's input region as rows under the same layout (the codec is proved
against `repr`: `encode_inputs` writes bytes such that `repr_inputs`
holds, in the Protocol.v style, extracted). Outputs out: the module returns
pointers to output relations' rows; `decode_outputs` (proved inverse under
`repr`) reads them. Carried tables stay in the module's memory between
ticks; `load`/`dump` move them to and from the OCaml state for SQLite and
rollback. Rollback of a bailed in-place tick: an undo log (table headers and
overwritten rows recorded before change, replayed on bail) or copy-on-tick
of touched tables; proved as `GirServer`'s `owns`/reload does today.

`runtime/wasmrt/`: OCaml bindings to wasmtime's C API (`libwasmtime`, static,
in a `docker/wasmrt` image on top of `ol-dev:par`), dune foreign stubs, an
engine per process, a module per (program, kind) cached on disk beside the
program like `ol gen code` does, instance per server, `OL_GEN_KIND=w`.
Trusted: the bindings, the binary encoder (table-driven, written in Rocq for
exactly the subset, checked against `wasm-tools validate` and by the
differential test), wasmtime, and WasmSub.v as the specification of Wasm.

### Runtime piece: status (branch wasm-runtime)

Usable now (`./wasmrt.sh '<command>'` runs a command in `ol-dev:wasmrt` with
the OCaml 5.3 switch; `OL_SWITCH=4.14.2+flambda` for 4.14):

- **Image** `docker/wasmrt/Dockerfile`, tag `ol-dev:wasmrt`: `ol-dev:par` plus
  wasmtime **37.0.3**'s C API (`wasmtime-v37.0.3-x86_64-linux-c-api.tar.xz`,
  sha256 `06ec412929b84c41671e89bc88745936367c8f87cc95266a43aed930ba1cf7e5`;
  only `include/` and the static `lib/libwasmtime.a` kept, in `/opt/wasmtime`)
  and wasm-tools **1.263.0** (sha256
  `21c036c1740a0552124c79c6e2170cb61c5b016005671a6d5bc06cf642165431`).
  37.0.3 is the version the Rust host in bench/wasmceiling uses. `ENV
  WASMTIME_DIR=/opt/wasmtime` is what turns the bindings on.
- **Bindings** `runtime/wasmrt/` (library `wasmrt`): one engine per process
  (Cranelift, opt-level speed), `compile ?cache_dir bytes` (validates and
  compiles; with a cache directory the native artifact is kept as
  `<md5(version, config, bytes)>.cwasm`, reused, and recompiled if it fails to
  load), `instantiate` (own store, no imports, export `memory`), `func i name
  sig` (the export's type checked once against `sig`, e.g. `":i"`, `"iI:I"`),
  `call f args : int option` (`None` = trap or failure = bail), `mem_size`,
  `get_byte`, `read`, `write` (bounds-checked). Built outside `ol-dev:wasmrt`
  (no `WASMTIME_DIR`), the stubs compile without wasmtime and every call
  fails, so `ol-dev:par` builds and `dune test` are unchanged. Builds with
  both switches (the repo's test matrix builds the runtime with 4.14 too).
- **CLI for differential tests** `runtime/wasmrt/wasmrun.exe` (usable now):
  `wasmrun FILE.wasm --call NAME SIG ARGS... --writehex ADDR HEX --write ADDR
  FILE --dump ADDR LEN --dumpfile ADDR LEN FILE --memsize`, steps in order on
  one instance; prints `call NAME = R` or `call NAME trap MESSAGE`, `dump ADDR
  LEN HEX`. Build: `./wasmrt.sh 'cd runtime && dune build wasmrt/wasmrun.exe'`.
  From OCaml, link `wasmrt` and call `Wasmrt.compile/instantiate/func/call/read`
  directly.
- **Codec** `theories/WasmCodec.v` (proved, extracted into `oc_core`) and
  `runtime/wasmrt/wasmio.ml` (library `wasmio`: `write_rels`, `read_rels` on an
  instance's memory, read in place through a view, no copy). The host calls
  `encode_rels_n`/`decode_rels_n`, defined as the proved `encode_rels_s` and
  `decode_rels` and realized natively (trusted surface below). 1000 rows (int,
  str, bool; 42 KB image), benchq headless 2 cores: encode **22.6 µs**, decode
  **38.2 µs** (the extracted definitions: 7.6 ms and 2.9 ms). Inside the
  suite's full tick (`OL_INCR=gen OL_GEN=1 OL_GEN_KIND=w OL_WASM_PROF=1
  suite.exe`, benchq headless 2): todo-post-1000 encode 33 µs, decode 113 µs;
  todo-get-1000 encode 30 µs, decode 166 µs (1000 state rows plus a 70 KB
  page); report-300x1500 encode 66 µs (1800 rows), decode 2 µs. Decoding
  inside the server costs about three times the isolated figure because the
  decoded facts become the new state: the allocation and promotion of 1000
  rows of OCaml values, not the codec's loops. Carried state (below) decodes
  only the tick's adds and deletes.
- **Limits** (bindings, default on): every call into an instance traps after
  `OL_WASM_TIMEOUT_MS` (default 5000 ms; epoch interruption, a 10 ms ticker
  thread; `Wasmrt.set_timeout` per instance), and an instance's memory cannot
  grow past `OL_WASM_MAX_MEMORY` bytes (default 1 GiB; `memory.grow` returns
  -1, so the module's allocator bails). Both are bails (`None`), and the
  instance keeps working (test: `wasm_codec_agrees`, a `loop` with no exit
  stops after 0.2 s with a 0.2 s limit; growth stops at a 16 MiB limit).
- **`ol run` through Wasm** (opt-in): `OL_GEN=1 OL_GEN_KIND=w ol run FILE`
  compiles the program's tick (Genwasm, Girwasm: the extracted compiler, the
  unproved benchmark primitives library) and runs full ticks through it
  (`Server.wasm_full`: `gen_run` through the module, then `gst_set` on its new
  state; `GirProof.gen_run_spec` makes that `tick`'s result, a bail falls back
  to `gst_tick`). `ol gen wasm FILE [OUT.wasm]` writes the module.
  Superseded for servers by the carried kind ("Server piece: status"
  below): `ol run` with `OL_GEN_KIND=w` now registers only the carried
  module (if it is refused, ticks run as usual); full ticks through Wasm
  remain in `suite.exe` (`OL_INCR=gen`) and `ol gen wasm`.
- Default path unchanged: A/B of suite.exe (wasm-backend a2f5c14 against this
  branch, benchq headless 2 cores, 3 alternating runs, medians): geomean
  new/base 0.999; `dune test` under `OL_GEN=check` passes in `ol-dev:par`.
- **Bench** `runtime/bench/wasmbench.ml`: bench/wasmceiling's modules through
  the bindings, outputs checked against the Rust suite's FNV hashes, timed with
  the suite's method; numbers in bench/wasmceiling/README.md.

#### Through the server (bench/par.sh, bench/app.ol, SQLite, 16 clients, 4 s, serial server)

benchq headless 8 cores (server on 4, load generator on 4, as bench/par.sh
pins them), `--workers 1`, medians of 3 alternating runs, requests/s (p50
latency); every reply 200 or 303. `default`: the incremental interpreter;
`genh`/`genm`: OL_GEN=1 with `ol gen code`'s plugin, carried tables updated in
place / strata skipped; `w`: OL_GEN=1 OL_GEN_KIND=w, full ticks through the
Wasm module (the unproved benchmark primitives). Other agents' work was on the
machine (run-to-run spread up to 20%).

| todos | POST | default | genh | genm | w (full ticks) |
|---|---|---|---|---|---|
| 1000 | 0% | 830 (17.2 ms) | 2582 (5.8 ms) | 2014 (7.4 ms) | 869 (16.9 ms) |
| 1000 | 10% | 659 (22.7 ms) | 1501 (9.9 ms) | 1174 (12.6 ms) | 818 (18.6 ms) |
| 100 | 0% | 5674 (2.5 ms) | 9639 (1.1 ms) | 8943 (1.2 ms) | 7349 (1.8 ms) |
| 100 | 10% | 1443 (10.3 ms) | 2166 (7.0 ms) | 2077 (7.2 ms) | 1546 (9.6 ms) |

Full ticks through Wasm are at or a little above the default and well below
genh: each tick encodes the whole state in (todo-get-1000: 30 µs), the module
recomputes everything from it (440 µs in the suite), the whole next state is
decoded (110-170 µs) and `gst_set` rebuilds the interpreter's carried state
from it. The carried-state sequence below removes all three per-state costs
(tables stay in the module, only the delta crosses), which is where genh gets
its 3x.

#### Carried state through Wasm: the host sequence

What the server piece's host side should do once the compiler exports
`load`, `step` and `dump` (`GirGen.genh_checked`'s in-place code), mirroring
`Server.Cur` with `KH` today (`GirServer.gst_tick`, `owns`):

1. **One instance per server**, made at start (`Wasmrt.instantiate` with the
   limits above). Carried tables live in a tables region of its memory that
   `reset` does not touch; the arena is reset per call.
2. **Load** (`Cur.make`, `Cur.set`, and any state that does not own the
   tables): `b = reset()`, write `encode_rels (state relations) (facts) b`,
   `alloc(len)`, `load(b) -> 0`. A trap is a bail: the state runs without
   tables (`gs_tabs = None`, `gst_tick` falls back to `cst_tick`), as a `None`
   from `genc_load` does today.
3. **Tick** (`Cur.tick`, state owns the tables): clear `owns` first (as `KH`
   does), then `b = reset()`, write the inputs, `alloc(len)`, `h = step(b)`.
   The result header lists the outputs, then for each state relation its
   added and its deleted rows (`genc_tick`'s `(t', adds, dels, outs)`), so the
   host decodes only the delta, never the whole state, and builds the step
   from it (adds and dels as `fresh` gives them: `GirServer.gen_tick_ok`). The
   new state owns the tables.
4. **Trap during `step`** (a bail, including a time or memory limit): the
   tables may be half updated. Nothing in OCaml changed; the old state's
   `owns` is already false, so its next tick reloads (step 2) from its facts,
   which `gst_tick_spec` covers for `own = false`. The tick itself falls back
   to `cst_tick`. No undo log is needed for correctness; one would only save
   the reload.
5. **Rollback after a successful `step`** (a key check fails, a group commit
   fails, `--dev` time travel): the server puts an older `Cur.t` back. It does
   not own the tables (they hold the newer state), so its next tick reloads
   them, exactly as with `KH`.
6. **SQLite**: persistence writes each step's adds and dels (already decoded
   in step 3); `dump()` is not on the tick path. `dump() -> h` (the state
   relations as a header of relations) is for `OL_GEN=check` (compare the
   tables with the state's facts after each tick), for snapshots and for
   debugging.
7. **Calls per tick**: originally `reset`, `alloc`, `step` (three calls,
   about 18 ns each from OCaml), the input encode and the delta decode;
   since the server piece's boundary work (see "The host boundary per
   step") only `step` is called: the host reads global 1 ("ctop"), sets
   global 0 ("hp") and writes the inputs into the memory itself. Workers
   (`--workers` > 1) do not use the instance: one store is not shared across
   domains; parallel batches keep running through the interpreter.

Exports the compiler should provide for this (names as in the Entry ABI):
`load(inputs: i32) -> i32` (0, or trap), `step(inputs: i32) -> i32` (header:
outputs, then adds and dels per state relation in `gc_states` order),
`dump() -> i32` (header of the state relations), plus `reset`, `alloc`,
`memory`. The codec already reads and writes every one of these headers.

### Server piece: status (branch wasm-server)

`OL_GEN=1 OL_GEN_KIND=w` runs a server's ticks through the **carried**
Wasm module: `Girwasm.register_server` compiles `GirGen.genh_checked`'s
load, step and dump (`GirWasm.compile_carried`, the unproved benchmark
primitives) and registers them with `Gir_hook` as a printed `h` module
does, so `Server.Cur` treats it as kind `KH` (`GirServer.gst_tick_spec`,
`owns`, reload on any bail). `ol run`, `fzprof` and `suite.exe`
(`OL_INCR=genh`) take it. `OL_WASM_DIAG=1` says why a program's carried
module is refused: the primitives the step asks for and whether the library
has them, the first step definition that does not type, and its smallest
refused subexpression with its parts' types.

- **Markers.** The OCaml side of a load is one fresh marker per table
  (`Gir_hook.wrap (ref j)`), new at every load. A step or dump runs only
  when handed exactly the markers of the last load (physical equality,
  element by element): the tables the instance holds are then the ones
  that state's facts were loaded into and every step since applied to. Any
  other tables (an older state put back by a rollback, a dev time travel)
  give `None`, a bail, and the server reloads from the facts. A step that
  traps leaves the tables undefined: the hook marks them invalid, and every
  later step or dump bails until the next load.
- **The gap.** The host writes a step's inputs `OL_WASM_GAP` bytes above
  global 1 (default: twice the carried region after the last load, at
  least 64 KiB); the step moves new row buffers and the strings of new rows
  there (the carried-state invariant under "Entry ABI"). A step whose moved
  bytes do not fit keeps its whole arena instead.
- **Reclaim** (`OL_WASM_RECLAIM`): garbage below global 1 only grows
  (strings of rows deleted later; whole arenas kept when a table is
  replaced or outgrows its buffer). After a step, when the carried region
  (static data's end to global 1) passes the threshold (`OL_WASM_RECLAIM`
  bytes, else twice the region after the last load, at least 4 MiB), the
  host dumps the tables, clears and loads them again (same state, same
  markers). Counted in `Girwasm.reclaims` and in `OL_WASM_PROF`'s line. A
  failure there leaves no valid tables (the next tick reloads).
- **Bench library additions** (GirWasmBench, unproved, for Friendzi):
  `lower` (ASCII), `chars` (one-byte strings pointing into the source
  string), and equality of lists whose element types join (`[]` against a
  list of strings). `ins_fn` also lowers the header's fourth word to the
  lowest row it wrote.

Tests (all pass, `./wasmrt.sh`, OCaml 5.3; no longer gated on
`GEN_SERVER_WASM`, skipped only without wasmtime):

- `runtime/test/wasm_carried.ml`: the module's tables against `ist_tick`
  fact by fact after every tick (outputs, adds, dels and the tables' dump):
  the minimal `titles` program (6 ticks, then 60 ticks with rows inserted
  at the front), the same with a 9-byte gap (some ticks keep the whole
  arena), with no gap, with a reclaim after every step (60 reclaims), two
  string columns made in the step's scratch over two state relations (40
  ticks, rows at random positions), and deletions (the next table is a new
  array, 50 ticks).
- `runtime/test/gen_server.ml`, Wasm kind: todo, rooms and timers through
  `Server.Cur` with the module registered (2 x 150-200 ticks each, every
  tick checked against the run without generated code and against
  `ist_tick`; rollbacks and states put back included). Plus
  `gen_server_trap.ol`: a POST whose response overflows the native integer
  range traps the step (39 of 300 ticks), the tick falls back, the tables
  are reloaded, and every tick agrees. Those traps come before the
  insertion: genh's step inserts in place last (the tables close its result
  tuple; `OL_WASM_DIAG=2` prints the step's shape), so a real trap after
  `PInsRows` can only come from the epilogue (an allocation past
  `OL_WASM_MAX_MEMORY`, the time limit). The same program is then run with
  the glue's fault injection (`register_server ~fault:true`, or
  `OL_WASM_FAULT=after_insert`), which fails every other step that
  returned with a table grown in place, exactly as such a trap would: 53
  of 300 steps fail after an insertion, the tables are reloaded, every tick
  agrees.
- `suite.exe`, `OL_INCR=genh OL_GEN=check OL_GEN_KIND=w`: all six
  benchmarks, reloading before every timed tick, and with
  `OL_WASM_NORELOAD=1` the todo benchmarks chained on the module's tables
  (todo-post-1000 inserts a row in place every tick: hundreds of ticks,
  each response's hash and each tick against `ist_tick`): all agree.
- Friendzi (`fzprof friendzi.ol 20 6 2`, `OL_GEN=check OL_GEN_KIND=w
  FZ_INCR=check`): 438 ticks, all equal to `tick`; 397 through the module,
  41 steps trap and fall back (host 20, start 20, clock 1). All three trap
  at the same kind of instruction (`fzprof` with `FZ_TRAPS=1` prints the
  offset; `OL_WASM_SAVE=FILE` writes the module for `wasm-tools print
  --print-offsets`): `int_op OMul`'s overflow check, in std/text.ol's
  `mix`. The clock tick is a timed round change in a royale lobby
  (`deal_seed(l, t) :- now(t), due(l), ...`), which deals with `mix` as
  `start` does. See "Wide products in PArith" below.
- `ol run examples/todo/todo.ol --db F.sqlite` under `OL_GEN=check
  OL_GEN_KIND=w`: adds (one title with a two-byte character), a toggle and
  a delete, restarted twice; the page is byte-identical across each
  restart and every tick is checked against `ist_tick` (a shell script in
  the server agent's scratch, not in the repo).

#### Measured (benchq; other agents' work on the machine)

Module-only step (`OL_WASM_PROF`, the `step` call alone) and the suite's
timed tick (host encode + step + decode, in the reload mode also the
`clear` + `load` before each tick), `OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w`,
benchq headless 2 cores, medians of 3 runs, µs:

| benchmark | step (reload) | tick (reload) | step (no reload) | tick (no reload) |
|---|---|---|---|---|
| todo-get-10 | 2.5 | 5.0 | 2.2 | 3.8 |
| todo-get-100 | 18.4 | 33.4 | 18.2 | 28.7 |
| todo-get-1000 | 183 | 314 | 183 | 270 |
| todo-post-1000 | 9.1 | 50.0 | 0.5 | 1.6 |
| reach-200 | 63.6 | 97.0 | (reloads) | |
| report-300x1500 | 219 | 449 | (reloads) | |

(After `move_tab`, 447ebf9. Before it, 2c83e29, with reloads: 2.2 / 4.3,
18.5 / 31.9, 195 / 324, 8.6 / 51.9, 79.8 / 108, 230 / 441; chained
todo-post 0.5 / 1.7.)

todo-post-1000 chained is the server's case: the row goes in place and its
one string is copied into the gap (0.5 µs; before the string fix 0.6-0.7
µs, with the strings left in the arena). With a reload before each tick
the loaded table has no spare capacity, so the insertion moves it to a
doubled buffer, which the epilogue copies into the gap (9.1 µs; before
`move_tab` it kept the whole arena instead, 8.6 µs). Before the scan
started at the lowest written row it scanned the whole table: 5.7 µs
chained.

#### The host boundary per step (`OL_WASM_PROF=2`)

`OL_WASM_PROF=2` times each phase of a step's host side with
`Unix.gettimeofday` (each phase includes one clock read, about 20-40 ns)
and prints the mean per step at exit. Chained suite ticks
(`OL_WASM_NORELOAD=1 OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w`), benchq
headless 2 cores, 3 runs each (ns per step; the timed suite tick in µs):

| benchmark | reset | inputs (encode, alloc, write) | step call | decode results | reclaim check | outside the call | suite tick |
|---|---|---|---|---|---|---|---|
| todo-post-1000 | 40-46 | 410-564 | 514-600 | 309-385 | 52-59 | 811-1053 | 1.77-1.90 |
| todo-get-10 | 41-44 | 449-603 | 2182-2432 | 361-421 | 49-67 | 900-1123 | 3.91-4.04 |
| todo-get-1000 | 73-121 | 874-1727 | 179000-222000 | 36400-74200 | 170-405 | 37600-76500 | 264-283 |

Around a 0.5 µs step the host spends about 0.8-1.0 µs, against a target
of 150 ns. Where it goes, and what would remove it:

- inputs (~0.45 µs): `encode_rels_n` builds the image in an OCaml string,
  then `alloc` (a call) and `Wasmrt.write` copy it. Writing straight into
  the memory view, with the size computed first, removes the string, the
  copy, and (with the gap fixed for the instance) the `alloc` call: the
  step's argument is `global 1 + gap` and the host can bump global 0
  itself through the "hp" export, or the step can do it.
- decode (~0.3-0.4 µs for post, 36-74 µs for get-1000, the 70 KB page):
  every output, added and removed row becomes OCaml values at once. The
  response could be decoded eagerly and adds and dels left as a view that
  the commit path reads; for get-1000 most of the cost is the page string
  copy, which a view (a bigarray slice) would avoid until the socket write.
- reset (~40 ns) and the reclaim check (~50 ns, a second `reset` call to
  read global 0): one call each; the reclaim check can read the "hp"
  global instead of calling, and reset can be folded into the step (it
  only sets global 0 := global 1).
- the step call itself: `Wasmrt.call` allocates its argument array and
  an option per call; a dedicated `call1_i32` stub without the array and
  with the result unboxed removes those.

##### Done (server piece, fourth holder), and what it gave

Commits on wasm-server, in the plan's order, each with
`wasm_codec_agrees`, `wasm_carried` and `gen_server` (Wasm kind,
`OL_GEN=check`) passing:

1. e628396, inputs: `Wasmio.prepare` (each relation's layout once per
   schema list), `image_size` and `write_image` write the image straight
   into the memory view (no OCaml string, no `Wasmrt.write` copy); global
   0 is set by the host through the "hp" export and the memory grown by
   `Wasmrt.mem_reserve` (what `alloc(gap + len)` did, without the call).
2. 9bffa3d, decode: `Wasmio.decode` on the cached view with the layouts
   prepared once. The lifetime rule (stated in `register_carried`): the
   rows a call leaves in memory are read right after it returns and before
   any other call into the instance; every string is copied, so nothing
   decoded refers to the memory afterwards. The view itself is reused
   across calls only while `Wasmrt.view_ok` says the memory did not grow
   or move (tested: a view taken before a growth is refused).
   Adds and dels are **not** left as a lazy view: they are consumed in the
   same tick by extracted, proved code (`GirServer.gst_tick` ->
   `cst_after` -> `ist_after`/`ix_upd`, `tick_views`, `tick_kok`, all
   strict), so the step hook must hand over `value list list list`. A lazy
   delta would need `cst_after` to take a delta abstraction (a theories
   change in GirServer/Carried); proposal, not done. The page stays one
   copy: a `VStr` must hold an OCaml string, so the response cannot be a
   bigarray slice without a new value constructor; the copy is a single
   `memcpy` (`Wasmrt.view_sub`), and most of get-1000's decode time is the
   70 KB string's allocation in the major heap (strings past 256 words
   skip the minor heap), not the copy (not separated further here).
3. faaa0b8, reclaim check: global 1 read through a "ctop" export instead
   of a second `reset` call. `compile_carried` does not export global 1;
   the host appends `("ctop", EGlobal 1)` to the module's exports before
   encoding it (an export changes no code).
4. 5fdc95b, reset: no call at all. The step's base is global 1 and the
   host sets global 0 itself (step 1), so `reset` + `alloc` became one
   global write; no change to the step's prologue was needed.
5. f337003, the call: `Wasmrt.call1_i32`, a `[@@noalloc]` stub for
   (i32) -> i32 with no argument array and no option (-1 is a trap, still
   a bail; the result is the header's address, unsigned).

Then, from `OL_WASM_PROF=4` (below): 7592c3f writes the inputs in one
pass (`Wasmio.write_view`: no size pass while the memory has room, -2
sends the host to the sized path), makes the codec loops top-level
functions (no closures, refs or local exceptions per call; Zarith's
immediate ints read directly), and removes the per-step closures of the
hook; dda8a17 reads global 1 once per step (the reclaim check's value is
the next step's base, forgotten on any load, reclaim or trap) and
precomputes the non-flat-inputs guard.

New measurement modes: `OL_WASM_PROF=3` times the hook as a whole minus
the step call (four clock reads per step; the clock's cost is measured
at exit and two reads subtracted); `OL_WASM_PROF=4` times each boundary
operation over 200 back-to-back repetitions every 16th step (inputs
rewritten with the same bytes, results decoded again, globals read) and
prints the boundary's shape (todo-post: 7 input relations, 3 facts, a
136-byte image; 4 row results, 2 rows).

Measured 2026-11-07/08 on a heavily loaded machine (other agents' Rocq
builds and benchmarks; the base step call took 0.89 µs against 0.51-0.60
µs in the table above, so absolute numbers run about 1.5x high). Chained
ticks, `OL_WASM_PROF=2`, benchq headless 2 cores, the six binaries
alternating, medians of 3 runs (ns per step; suite tick µs; base is
8f6c076). The first column is the `reset` call up to commit 3 and the
read of global 1 from commit 4 on. The
`OL_WASM_PROF=2` columns each include one clock read (22-46 ns here); a
binary of commit 3 alone was not measured (its copy was damaged when the
Docker VM restarted).

todo-post-1000:

| build | reset / base | inputs | step call | decode | reclaim check | outside the call | suite tick |
|---|---|---|---|---|---|---|---|
| base | 62 | 983 | 889 | 678 | 86 | 1808 | 3.49 |
| 1 inputs | 92 | 499 | 1082 | 882 | 118 | 1621 | 3.50 |
| 2 decode | 65 | 329 | 838 | 163 | 73 | 630 | 1.99 |
| 4 no reset | 52 | 308 | 798 | 144 | 62 | 566 | 2.14 |
| 5 call1_i32 | 62 | 333 | 934 | 202 | 70 | 691 | 1.99 |
| one pass, once (dda8a17) | 33 | 182 | 668 | 104 | 46 | 366 | 1.49 |

todo-get-10: base 61 / 1124 / 2778 / 653 / 92, outside 1904, tick 5.30;
dda8a17 32 / 201 / 2776 / 280 / 69, outside 587, tick 4.18.
todo-get-1000: base 161 / 1960 / 212388 / 53113 / 372, outside 55606,
tick 308; dda8a17 77 / 876 / 242415 / 49693 / 565, outside 50874, tick
351 (the tick is the step's 210-260 µs plus the page; within noise).

`OL_WASM_PROF=3` (the hook minus the step call, less two clock reads),
medians of 3: todo-post-1000 478 ns at commit 5, **374 ns** (358-477) at
dda8a17; todo-get-10 666 and 514 ns; todo-get-1000 44 and 50 µs (the
page).

`OL_WASM_PROF=4`, dda8a17, todo-post-1000, ns per operation: guard
(current tables, flat inputs) 15; `write_view` 115 (the sized path:
`image_size` 47 + `write_image` 121); `view_ok` 7; `mem_reserve` 6;
global read 14; global read + write 29; decode of the row results 84.
todo-get-1000's decode: 18-32 µs per decode back to back.

So the boundary around todo-post's step went from about 1.8 µs to about
0.37 µs on this machine (perhaps 0.25 µs on a quiet one: the base's 0.8-1.0
µs above was measured quiet), not yet the 150 ns target. What is left:
writing the 136-byte image (~100 ns: seven relations, zeroing, three
facts), decoding the results into OCaml values (~85 ns: allocation the
proved consumer needs), two global accesses (~30 ns), the guard and the
hook's own work. The server piece stops here; what would go further needs
a change outside the host, written up as proposals:

- **P1, the step sets global 0 (compiler, Entry ABI).** `step(inputs,
  len)`: a second i32 parameter, the image's length; the prologue sets
  global 0 := `inputs + len` (with `alloc`'s check against the memory's
  size and growth), so the host writes no global before the call (~15
  ns). Together with exporting global 1 as "ctop" from `compile_carried`
  itself (today appended by the host), the host's only module accesses per
  step are the image write, the call and one read of global 1. Proof
  impact: none on the proved tick; `compile_carried` is unproved.
- **P2, a lazy delta in `cst_after` (theories: Carried, GirServer).**
  Today the step's adds and dels are `db`s that `cst_after` consumes at
  once (`ist_after`/`ix_upd`, `tick_views`, `tick_kok`), so the host must
  decode them into OCaml values inside the step hook. A delta abstraction
  (a record of the delta's relations with an accessor per relation, its
  meaning `rows_of r adds`) would let the commit path read only the
  relations it touches (the index update and the views of the relations
  that changed; SQLite persistence later), and the host hand over a view
  valid until the next step (the lifetime rule already stated). The
  theorems (`cst_after_spec`, `gst_tick_spec`) would be restated over the
  accessor; the decode would then cost what is read.
- **P3, a byte-slice value (theories: the value type).** A `VStr` holds an
  OCaml string, so a 70 KB page is copied out of the memory (and
  allocated in the major heap) before the socket write. A value
  constructor for an immutable byte slice (equal to `VStr` of its bytes in
  every semantics) would let the response body stay in the instance's
  memory until written, under the same lifetime rule (it must be written
  or copied before the next step). Every primitive on strings would need a
  case for it, or a normalisation at the boundary of the proved code; the
  cheapest form is a server-only response path that recognises the slice
  and is otherwise invisible to the semantics.

After these changes (b2e174f), same loaded machine. Module-only step
(`OL_WASM_PROF=1`) and the suite's timed tick, benchq headless 2 cores,
medians of 3 runs, µs:

| benchmark | step (reload) | tick (reload) | step (no reload) | tick (no reload) |
|---|---|---|---|---|
| todo-get-10 | 3.0 | 4.8 | 2.8 | 3.8 |
| todo-get-100 | 23.0 | 38.7 | 22.8 | 30.5 |
| todo-get-1000 | 279 | 449 | 261 | 358 |
| todo-post-1000 | 13.0 | 50.5 | 0.7 | 1.5 |
| reach-200 | 94.3 | 118 | (reloads) | |
| report-300x1500 | 283 | 434 | (reloads) | |

The module steps run 25-50% slower than the quiet table above (the
machine, not the module: the step code is unchanged); chained
todo-post-1000's tick minus its step is 0.8 µs here against 1.1 µs quiet
before.

bench/par.sh (bench/app.ol, SQLite, 16 clients, 4 s, `--workers 1`,
benchq headless 8 cores, 3 alternating runs, medians, requests/s and p50;
no bad replies; the default column is 30-60% below the quiet tables
above, so compare within a row):

| todos | POST | default | genh | genm | w (carried) |
|---|---|---|---|---|---|
| 1000 | 0% | 633 (23.2 ms) | 2078 (7.1 ms) | 1492 (10.0 ms) | 2231 (6.7 ms) |
| 1000 | 10% | 600 (24.9 ms) | 1248 (11.7 ms) | 954 (15.9 ms) | 1104 (13.6 ms) |
| 100 | 0% | 4034 (3.4 ms) | 5969 (2.0 ms) | 7459 (1.7 ms) | 6282 (1.6 ms) |
| 100 | 10% | 1018 (15.1 ms) | 1358 (11.2 ms) | 1437 (10.6 ms) | 1577 (9.8 ms) |

Runs: 1000/0%: w 2120, 2231, 2357; genh 1685, 2283, 2078. 1000/10%: w
1070, 1373, 1104; genh 1020, 1385, 1248. 100/0%: w 6282, 7171, 5709; genm
7471, 7459, 4630. `w` is within genh's spread in every cell (above it in
three of four medians); the server's request handling, SQLite and the
socket dominate a request, so a sub-µs boundary does not show here.
Agreement after the changes (b2e174f's code): the suite under
`OL_GEN=check` (all six reloading, the four todo benchmarks chained) and
Friendzi (`fzprof friendzi.ol 20 6 2`, `OL_GEN=check OL_GEN_KIND=w
FZ_INCR=check`: 438 ticks equal to `tick`, 397 through the module, 41
trapping steps falling back as before). The default path is untouched
(only runtime/wasmrt and the codec test changed).

Through the server (bench/par.sh, bench/app.ol, SQLite, 16 clients, 4 s,
`--workers 1`, benchq headless 8 cores, medians of 3 alternating runs,
requests/s and p50 latency; no bad replies). `w` is now the carried kind
(tables in place); the full-tick figures are in the runtime piece's table
above.

| todos | POST | default | genh | genm | w (carried) |
|---|---|---|---|---|---|
| 1000 | 0% | 1065 (14.3 ms) | 3251 (4.6 ms) | 2745 (5.5 ms) | 3515 (4.2 ms) |
| 1000 | 10% | 813 (18.4 ms) | 1979 (7.8 ms) | 1776 (8.5 ms) | 2014 (7.6 ms) |
| 100 | 0% | 7569 (1.8 ms) | 9674 (0.9 ms) | 10111 (1.0 ms) | 8132 (0.9 ms) |
| 100 | 10% | 1645 (9.6 ms) | 2638 (5.8 ms) | 2595 (5.9 ms) | 2751 (5.7 ms) |

Runs: 1000/0%: w 3515, 3589, 3210; genh 3180, 3291, 3251. 100/0%: w
10624, 8132, 6625 (the widest spread of the table). At 1000 todos the
module is at or above genh; at 100 todos within noise of it.

Again after `move_tab` (e93a2f9, same method; the machine was busier, the
default column 15% lower than above):

| todos | POST | default | genh | genm | w (carried) |
|---|---|---|---|---|---|
| 1000 | 0% | 906 (16.2 ms) | 2942 (5.1 ms) | 2332 (6.5 ms) | 2894 (5.1 ms) |
| 1000 | 10% | 758 (20.0 ms) | 1743 (8.6 ms) | 1573 (9.7 ms) | 1687 (8.8 ms) |
| 100 | 0% | 5715 (2.1 ms) | 9237 (1.2 ms) | 5790 (1.2 ms) | 8017 (1.2 ms) |
| 100 | 10% | 1447 (10.4 ms) | 2241 (6.7 ms) | 2279 (6.7 ms) | 2348 (6.5 ms) |

Runs: 1000/0%: w 3232, 2894, 2406; genh 2933, 3127, 2942. 100/0%: w
10517, 5008, 8017; genh 10408, 4795, 9237. `w` and genh are within each
other's spread in every cell; `move_tab` changes nothing on this program
(its table is only inserted into, in place).

Friendzi (`fzprof friendzi.ol 50 8 2`, benchq headless 2 cores, medians of
3 runs, tick ms per event; `incr`, `m` and `w` alternating, `h` in a
separate block of 3 right after; `m` and `h` through `ol gen code`'s
plugin):

| event | count | incr | h | m | w |
|---|---|---|---|---|---|
| start | 50 | 0.309 | 0.807 | 0.171 | 1.392 (traps, falls back) |
| report | 320 | 0.170 | 0.737 | 0.106 | 0.944 |
| open | 450 | 0.510 | 0.303 | 0.209 | 0.377 |
| add_game | 100 | 0.157 | 0.645 | 0.077 | 0.743 |
| join | 400 | 0.145 | 0.358 | 0.089 | 0.471 |
| clock | 8 | 0.565 | 0.967 | 0.289 | 1.739 |
| host | 50 | 0.072 | 0.108 | 0.104 | 0.414 (traps, falls back) |
| all 1378 ticks | | 381 ms | 638 ms | 187 ms | 844 ms |

That was before `move_tab` (2c83e29): Friendzi's tables are mostly
replaced by new arrays, not inserted into, so most steps kept their whole
arena, and 248 reclaims followed at about 380 µs each. With new tables
moved into the gap (ce86a5b; all four alternating, 3 runs each):

| event | count | incr | h | m | w |
|---|---|---|---|---|---|
| start | 50 | 0.307 | 0.800 | 0.171 | 1.274 (traps, falls back) |
| report | 320 | 0.159 | 0.701 | 0.099 | 0.699 |
| open | 450 | 0.483 | 0.295 | 0.209 | 0.349 |
| add_game | 100 | 0.140 | 0.602 | 0.080 | 0.588 |
| join | 400 | 0.130 | 0.346 | 0.088 | 0.419 |
| clock | 8 | 0.536 | 0.905 | 0.286 | 1.534 |
| host | 50 | 0.077 | 0.121 | 0.121 | 0.403 (traps, falls back) |
| all 1378 ticks | | 359 ms | 610 ms | 192 ms | 705 ms |

Reclaims 248 -> 15 per run (about 320 µs each); the module step averages
about 400 µs. `w` runs genh's step (every stratum every tick), so its peer
is `h`, which it now trails by 16%; much of the rest is the 101 trapping
steps (host, start, one clock), each paying for the trap, the fallback and
a reload. Strata skipping (`m`) is not compiled to Wasm.

Default path: suite.exe built from 659d8cd against this branch, no
`OL_*` settings, benchq headless 2 cores, 3 alternating runs, medians:
geomean new/base 0.970 (per benchmark 0.91-1.03; the code on the default
path is unchanged, so this is the noise band).

#### Where Friendzi's module step goes (instruction counts)

`OL_WASM_VARIANT=p` (measurement only) adds to every instruction sequence
of the carried module (function body, block, loop body, if arm) a counter
of its length, per module function and, inside the step function, per
construct that compiled the code (prologue, each step definition, the main
expression, the epilogue). Counts are executed-instruction estimates (a
branch out of a sequence still counts it whole; `memory.copy` counts as one
instruction whatever its length), so they rank work, not time. Friendzi
50x8, 2 rounds, `OL_GEN=1 OL_GEN_KIND=w FZ_INCR=1`, 1.03e10 instructions
over the run, all steps (the trapping ones up to their trap):

| share | instructions | where |
|---|---|---|
| 12.21% | 1.262e9 | `PMinusRows [vec<(str, int, str)>; vec<(str, int, str)>]` |
| 9.29% | 9.60e8 | `PBsearch [arr<(str, int, list<int>)>; str]` |
| 7.86% | 8.12e8 | `PBin OEq [str; str]` |
| 6.40% | 6.61e8 | `PBsearch [arr<(str, bool)>; str]` |
| 4.04% | 4.18e8 | `PSortRows [list<(str, int, str)>]` |
| 3.98% | 4.11e8 | `PSortPairs [list<((str), int)>]` |
| 3.92% | 4.05e8 | `PSortRows [list<(str, int)>]` |
| 3.54% | 3.66e8 | `PMinusRows [vec<(str, int, int)>; ...]` |
| 3.49% | 3.60e8 | `PSortRows [list<(str, int, int)>]` |
| 3.32% | 3.43e8 | `PBsearch [arr<(str, int, int, int)>; str]` |
| 3.23% | 3.34e8 | `PSortRows [list<(str, str)>]` |
| 2.31% | 2.39e8 | step def 156 (a merge of a table and sorted new rows, inline code) |
| 2.06% | 2.13e8 | `PMinusRows [vec<(int, str, int)>; ...]` |
| 1.89% | 1.95e8 | `PMinusRows [vec<(int, str)>; ...]` |
| 1.60% | 1.65e8 | `PBsearch [arr<(str)>; str]` |
| 1.36% | 1.41e8 | `PMinusRows [vec<(str, int, int, int)>; ...]` |
| 1.28% | 1.32e8 | `PRowEq [(str); (str)]` |
| 1.20% | 1.25e8 | `PSortRows [list<(str, int, int, int)>]` |
| 1.0-1.15% each | | step defs 269, 283, 179, 170, 257 (inline merge code) |
| 0.95% | 9.8e7 | `PUn OLower [str]` |
| 0.52% | 5.4e7 | step epilogue (`move_tab`, `keep_tab`) |
| 0.46% | 4.8e7 | `alloc` |

By primitive: `PMinusRows` about 23%, sorting (`PSortRows`,
`PSortPairs`) about 22%, the binary searches about 21%, string equality
(`PBin OEq [str; str]`, `PRowEq` on strings) about 9%; the inline step
code about 15%. Almost all of it compares rows whose first column is a
string (Friendzi keys most relations by a lobby code): the generic
comparison (`cmp_code`, `str_cmp_code`) walks strings a byte at a time
from memory for each comparison. Priority for the primitives agent, in
order: a word-at-a-time string compare and equality (it is under all four
families), `PMinusRows` on `YV` (one pass, like the bench `merge_arr_fn`,
now unproved), the binary searches (`PBsearch` with a string key: blocked
on `inst_ok` today, see above), then sorting (a merge sort that compares
row addresses through the generic compare).

#### Wide products in PArith (proposal for the compiler piece)

Every Wasm trap on Friendzi is the same: `tmpl_code` compiles a `PArith`
template operator by operator through `int_op`, and each product and sum
is checked against the native range (`OMul` divides back, `range_check`),
while `Gir.prim_sem (PArith t)` evaluates the template in `Z` (`teval`)
and checks only the result's range. std/text.ol's `mix`

    x = (a * 2862933555777941757 + b * 3202034522624059733 + 1013904223) % 4611686018427387847
    y = (x * 3935559000370003845 + 2691343689449507681) % 4611686018427387847
    (y / 7) % 1000000007

has products near 2^124 (a is a time in ms or a request id, about 1.8e12),
so the first `i64.mul` fails its check (offset 0x111138 for `host`,
0x12e428 for `start` and the clock tick, both the `OMul` overflow
`unreachable`). The template's result is in range; only intermediates are
not.

Proposed fix (compiler side, `tmpl_code`/`int_op`; not done here): under a
`CBin OMod e (CConst (VInt m))` with `0 < m < 2^62`, compile the subtree
`e` modulo `m` when it uses only `+`, `-`, `*`, variables and constants.
`Z.modulo` by a positive `m` is a ring morphism onto `[0, m)`, so `e mod m`
equals the result of reducing every leaf mod `m` and every `+`/`-`/`*` mod
`m` (`Z.add_mod`, `Z.sub_mod`, `Z.mul_mod` in the proof). Each operation
then stays in i64: `addmod` is one add (operands below 2^62) and a
conditional subtract; `mulmod` needs the 124-bit product: four 32x32->64
partial products into a (hi, lo) pair, then the remainder of the 128-bit
value by `m`, by shift-subtract (64 rounds) or Barrett with a constant
precomputed for `m` at compile time. A subtree with `/` or `%` inside, or
a non-constant modulus, keeps today's checked path. As primitives this is
`mulmod a b m` and `addmod`, each with a value spec over `Z` and an
`inst_ok` proof; as compiler code it is a new case of `tmpl_code` whose
correctness is the morphism lemma plus the limb arithmetic. Either removes
all 101 fallbacks of a Friendzi run (7% of its ticks).

#### Wide products: as built (branch wasm-parith)

Packaging: a `tmpl_code` case, inline (`GirWasm.mod_tmpl`), not library
primitives: no `prim_lib`/`inst_ok` plumbing, no call, and the proof is one
file of straight-line `wp` lemmas (`theories/GirWasmArith.v`).

The divisor is not a compile-time constant. GirGen's `as_arith` makes
every leaf of a fused template an argument (`mix`'s constants are
`XConst` arguments, the template is `CBin OMod e (CVar 5)`), and `cprim`
sees only the arguments' types. So the shape is `mod_form`: `CBin OMod e
(CVar j)` with `e` made of `+`, `-`, `*` over arguments (`ring_tmpl`) and
at least one `*` (`has_mul`); a template without a product keeps the
checked path, so `x % -3` and `x % 0` don't change. The code:
- `[get m; i64.const 0; i64.le_s; if [unreachable] []]`: a divisor `<= 0`
  traps (falls back). A GIR integer is below `2^62`, so `0 < m < 2^62`.
- a leaf: `i64.rem_s` by `m`, then `neg_fix` (add `m` if negative, by
  `select`): `Z.modulo`, not `rem`. 11 instructions.
- `+`: `i64.add` and `add_fix` (subtract `m` if `>= m`, `select`), 9.
  `-`: `i64.sub` and `neg_fix`, 9.
- `*` (`mul_mod`): both operands below `2^31`: `i64.mul`, `i64.rem_u`
  (17 instructions run). Else bit by bit, unrolled: `r := 0`, then for
  bit `j` = 61 .. 0 of `y`, `r := (2r mod m + x * bit) mod m` (28
  instructions a round, two `add_fix`), all in i64 locals, no memory, no
  range check inside the subtree. 1755 instructions in the module per
  product, 1749 run on the wide path.
- Scratch locals: four i64 per `mod_form` (`kt`, `kx`, `ky`, `kr`).

Why not Barrett/Montgomery with a precomputed constant: there is no
compile-time `m`. Runtime Barrett needs `floor(2^124 / m)`, a 128/64
division (itself 64 shift-subtract rounds) per template run, and
Montgomery needs `R^2 mod m` the same way, plus odd `m`; neither beats the
bit loop for `mix`'s one or two products per template. To reach
handwritten speed the next step is to let constant arguments into the
template: `cexp`'s `XPrim (PArith t) xs` case (agent A's) substitutes each
`XConst (GI n)` argument as a constant leaf (a new `ctree` constructor is
not needed: a `CConst (VInt n)` leaf, with `teval` unchanged, and `tmpl_ok`
over the remaining arguments); then `mod_form` sees `m`, and `mul_mod`
becomes four 32x32 partial products into (hi, lo) and a Barrett reduction
with `mu = floor(2^124 / m)` computed by the compiler (about 40
instructions). The morphism half of the proof (`mod_code_ok`) is unchanged
by that; only `mul_mod_ok` is replaced.

Proof (`theories/GirWasmArith.v`, closed under the global context):
- arithmetic: `rem_mod` (`Z.rem x m mod m = x mod m`), `rem_bound`,
  `shiftr_split`, `round_math` (one round keeps `r = x * (y >> j) mod m`),
  and the morphism by `Z.add_mod`, `Zminus_mod`, `Z.mul_mod` in
  `mod_code_ok`.
- `chg K s s'`: only locals `K` change (types, globals, memory kept).
- i64 steps, each in continuation form (`code ++ rest`):
  `add_fix_ok`, `neg_fix_ok`, `leaf_ok`, `round_ok`, `rounds_ok`
  (induction over the rounds), `mul_mod_ok` (both paths).
- `mod_code_ok`: for `mod_code ks km kt kx ky kr t = Some code`, from a
  state with the arguments in `ks` (`args`), `m` in `km`, scratch i64
  locals distinct from them: `code` pushes `V64 (r mod m)` where
  `teval vs t = Some (VInt r)`, changing only the scratch locals.
- `tsim ks t c code c'` is the statement a proof of `tmpl_code` states per
  subtree (agent A: the induction for the PArith case of `sim_ok`):
  `ext c c'` and, from a state whose locals have `cE`'s types and hold the
  arguments, `wp M run code s st` of: same local types, globals, memory,
  `frame (length (c_locals c))`, and `teval vs t = Some (VInt r)`,
  `in_range r`, `st' = V64 (wrap I64 r) :: st`. `mod_tmpl_tsim` proves it
  for `mod_tmpl`, and `tmpl_code_mod` for `tmpl_code`'s `mod_form` case;
  the remaining cases (`CVar`, the checked `int_op` path) are A's.
- `GirWasmWrites.tmpl_code_wb` follows the new case (`mod_code_wb`,
  `mod_tmpl_wb`, `mul_rounds_wb`).
- `GirWasmTests`: `mix`'s two templates at its real constants, operands
  at `±2^62`, divisor `2^62 - 1`, negative operands (`-5 * 7 mod 3` is 1),
  divisor 1, nested under `/`, and a zero divisor (traps), all against
  `prim_sem` by `vm_compute`.

End to end (eb4011d's extraction):
- Friendzi, `fzprof friendzi.ol 50 8 2` with `OL_GEN=check OL_GEN_KIND=w
  FZ_INCR=check FZ_TRAPS=1`: before, `wasm steps trapped: host 50, clock
  1, start 50` (1277 of 1378 ticks through the module); after, no trap,
  all 1378 ticks through the module, all equal to `tick`.
- `suite.exe bench` with `OL_INCR=genh OL_GEN=check OL_GEN_KIND=w`: all six
  benchmarks agree.
- Timings, `OL_GEN=1 OL_GEN_KIND=w FZ_INCR=1`, benchq headless 2 cores, 3
  alternating runs, medians, tick ms per event. The machine was heavily
  loaded (other agents' builds; Docker restarted twice), so absolute
  numbers are about twice the quiet ones above and runs spread widely:

| event | count | before | after |
|---|---|---|---|
| start | 50 | 3.023 | 2.038 |
| clock | 8 | 3.528 | 1.626 |
| host | 50 | 0.768 | 0.260 |
| all 1378 ticks | | 1632 ms | 1527 ms |

  (all-ticks runs: before 1835, 1177, 1632; after 1527, 2117, 1345.)
  `host` is the cleanest signal (a small tick, now 3x faster without the
  trap, fallback and reload); `start` and `clock` lose the fallback but pay
  the bit-by-bit products. Rerun on a quiet machine before quoting.

#### Trusted surface of the server piece

- `Girwasm.register_carried` (about 150 lines of OCaml): the marker rule
  above (a step or dump runs only on the last load's markers, and not after
  a trap), the gap and the reclaim (dump, clear, load of the same facts),
  and decoding the step's row results. The fault injection (off unless
  asked for) only turns a successful step into a bail. With the module computing genh's
  load, step and dump on the tables in place, this is the in-place code's
  contract that `GirServer` assumes of a registered module. Since the
  boundary work it also: appends the "ctop" export (global 1) to the
  module before encoding it; replaces `reset` + `alloc` by reading global
  1 and setting global 0 past the gap and the image, growing the memory
  first when it lacks room (`mem_reserve`; the same top and the same
  2^32 refusal as `alloc`); keeps global 1's value from one step's
  reclaim check to the next step's base (forgotten on every load, reclaim,
  trap or failed step); keeps the memory view between calls only while
  `view_ok` holds; calls the step through `call1_i32`; reads every row
  result before the next call (the lifetime rule above). The measurement
  modes (`OL_WASM_PROF=2/3/4`) only time; `OL_WASM_PROF=4` also rewrites
  the inputs with the same bytes at the same place and decodes again.
- `Wasmio`'s view realizations (about 200 lines, see the runtime piece's
  list): `prepare`, `image_size`, `write_image`, `write_view`, `decode`.
  (`write_rels_after` is gone: nothing used it after the change.)
- The carried module itself: `compile_carried`'s load, step (including the
  epilogue's `move_tab`/`keep_tab`) and dump are not proved, and the
  benchmark library (`ins_fn` with its header word, `lower`, `chars`, list
  equality) is unproved. The load/dump/step proofs in GirServer style are
  the open part of this piece.

### Layout as implemented by the codec

This is the compiler's layout (typed, flat, as decided 2026-11-07) for the
relations that cross the host boundary; `theories/WasmCodec.v` states it as
one function the compiler imports or restates:

```
row_layout : list ty -> list N * N   (* each column's offset in the row, padded row size *)
row_layout ts = (map N.of_nat (col_offs ts 0), N.of_nat (row_size ts))
```

- Column types: `TInt`, `TBool`, `TStr`, `TUnit` (others: the codec returns
  `None`, the host bails). Size/alignment: `TInt` 8/8 (i64, little-endian two's
  complement, only `Gir.in_range` values); `TBool` 4/4 (i32 0 or 1); `TStr` 8/4
  (i32 ptr then i32 len, the bytes elsewhere, immutable); `TUnit` 0/1.
- A row: columns in declaration order, each at the previous end rounded up to
  its alignment (`wc_up k off = (off + k - 1) / k * k`); the row size is the
  end rounded up to 8. With rows starting 8-aligned every i64 is 8-aligned
  (`row_layout_aligned`). Padding bytes are zero when the host writes them and
  ignored when it reads.
- A relation at `base`: its rows contiguous from `base` (count rows of
  `row_size`), then its strings' bytes, in row then column order, unaligned,
  then zero padding to a multiple of 8. The module sees (ptr, count) =
  (`base`, number of rows).
- A list of relations at `base` (a tick's inputs, and what a module returns
  for its outputs): a header of one (ptr i32, count i32) pair per relation,
  8 bytes each, then the relations' images one after another. The decoder only
  follows the header and the string pointers, so a module may place output rows
  and strings anywhere in its memory (arena, tables) and return a header for
  them.
- Proved: `decode_encode` (relation) and `decode_rels_encode` (header + list),
  for every memory that holds the image (whatever is elsewhere: the decoder
  reads only the image), `encode_facts_bounds`/`encode_rels_bounds` (image a
  multiple of 8 bytes, below 2^32, pointers and counts fit i32),
  `encode_facts_typed` (only rows `Gir.row_enc` accepts are encoded),
  `dec_cols_offs` (the decoder reads column i at offset i of `col_offs`),
  `row_size_mod8`, `col_offs_aligned`. Print Assumptions closed.
- Not yet: `TProd`/`TSum`/`TList` columns (inline records and tagged payloads
  per the compiler's `repr`, when the compiler needs them at the boundary); a
  theorem tying the codec to `repr` itself (once `repr` exists in GirWasm.v:
  `encode_rels ... = Some img -> holds mem base img -> repr_inputs ...`).

### Trusted surface of the runtime piece

- `runtime/wasmrt/wasmrt_stubs.c` (about 400 lines): engine creation (with
  epoch interruption and its 10 ms ticker thread), module
  compile/serialize/deserialize, instantiate (memory limit through the store
  limiter, per-call deadline), export lookup with a type check,
  `wasmtime_func_call_unchecked` with the recorded kinds (sound only because
  the type was checked at lookup), bounds-checked memory access, a bigarray
  view of the memory (valid until the next call: its users read it at once),
  error and trap messages. Traps (including time and memory limits) map to
  `None`. Added for the carried step's fast path (about 150 lines, all
  without OCaml allocation except the lookups and `view_sub`):
  `call1_i32` (the recorded type checked again on every call: only
  (i32) -> i32; -1 for a trap or error, else the unsigned result),
  `global`/`global_get`/`global_set` (an exported mutable i32 global, its
  type checked at lookup), `mem_reserve` (grows the memory by whole pages
  to hold an address, under the store limiter; refuses 2^32),
  `view_ok` (the view's address and size are still the memory's),
  `view_blit` and `view_sub` (bounds-checked copies into and out of any
  byte bigarray). Tested in `wasm_codec_agrees.ml` (results, traps,
  unsigned values, a wrong signature refused, growth by one page, a view
  refused after growth).
- `runtime/wasmrt/wasmrt.ml` (about 70 lines): the module cache and the limit
  defaults. A cached artifact is native code wasmtime loads without checking
  it; the cache directory is trusted like the build tree.
- **The codec's realizations** (`extraction/Extract.v`, `encode_rels_n` and
  `decode_rels_n`, about 100 lines of OCaml): byte loops computing the same
  image and the same facts as the proved `encode_rels_s` and `decode_rels`,
  with the same refusals. The decoder reads through three readers of one
  memory view that the definition models by the byte reader alone: `getw`
  (u32) and `gets` (bulk string) must agree with `getb`, which
  `runtime/wasmrt/wasmio.ml` guarantees by building all three from one view
  with the same bounds. Checked by `runtime/test/wasm_codec_agrees.ml` against
  the extracted definitions: 20000 random relation lists (refusals included)
  for encode, about 13500 random memories (images, junk, flipped bytes,
  truncated memories) for decode.
- `runtime/wasmrt/wasmio.ml` (about 40 lines): writes exactly
  `encode_rels_n`'s string, reads through `decode_rels_n`.
- `runtime/wasmrt/wasmio.ml`'s view realizations (about 200 lines; the
  carried step's path since the server piece's boundary work):
  `prepare` (the layout of `row_layout`, once per schema list),
  `image_size` (`encode_rels_n`'s total), `write_image` (the image into a
  view, zeroed first) and `write_view` (the same in one pass, zeroing each
  relation's rows and padding as it goes; -2 when the view is too short,
  then nothing outside it is written), and `decode` (`decode_rels_n` on a
  view, rows read from the last down; ints read as Zarith immediates
  first, else through Zarith). Agreement-tested in `wasm_codec_agrees.ml`
  against the extracted `encode_rels_s` and `decode_rels` on the same
  20000 random inputs and about 13000 memories: the same refusals, every
  byte of the image (padding included) written into a junk-filled view and
  none outside it, a too-short view refused, the same facts decoded.
- (Removed in adb83bb, when `OL_GEN_KIND=w` became the carried kind; its
  trusted surface is under "Server piece: status".) `Server.wasm_full` and
  `Cur.tick`'s full-tick branch (about 10 lines,
  opt-in with `OL_GEN_KIND=w`): that the registered `gcode` is `gen` of the
  server's program at its fuel (`Genwasm.register` sets it from
  `Oc_core.gen`); the rest is `gen_run_spec` and `gst_set`. The module itself
  is trusted as the compiler piece and the primitives library say.
- wasmtime 37.0.3 (and its signal-based trap handling, installed beside
  OCaml's own handlers in the same process).

### Checks beyond proofs

- `gencheck`-style agreement: every tick of the suite and Friendzi run through
  the Wasm path equals the proved interpreter (`OL_GEN=check`).
- `wasm-tools validate` on every emitted module in `dune test`.
- Differential tests of the codec on random facts.
- Benchmarks only through `benchq` (`-Kind headless -Cores 2`), same-process
  A/B where possible; `bench/wasmceiling/host` is the harness to extend.

## Milestones and who does what

| piece | branch | deliverable | depends on |
|---|---|---|---|
| validation+prims | wasm-agree | binary encoder in Rocq, `runtime/test/wasmsub_agrees.ml` (WasmSub's interpreter against wasmtime), then `theories/WasmPrims.v`, each primitive proved | WasmSub.v (lands first from the compiler piece) |
| compiler | wasm-compiler | `theories/WasmSub.v` (first, within the first day), `GirWasm.v`, `GirWasmProof.v`, extraction of `compile` | — |
| runtime | wasm-runtime | `runtime/wasmrt/`, `docker/wasmrt`, `theories/WasmCodec.v`, `ol gen wasm`, `OL_GEN_KIND=w` dispatch, agreement tests, benchmarks | compiler's entry-point ABI (documented in GirWasm.v); can start with a hand-written module (bench/wasmceiling) |
| server | wasm-server | carried tables in module memory, load/dump/rollback proofs in GirServer style, Friendzi end to end | compiler, prims, runtime |

Rules for every piece: no `Admitted`; no new `Axiom`/`Parameter`;
`Print Assumptions` of every theorem in `theories/` closed; extraction regenerated and `oc_core.ml` committed when it changes;
`bash build.sh -j10` and `dune test` (OCaml 5.3 and 4.14 configs, with
`OL_INCR=0` and `OL_GEN=check`) pass before a merge request; benchmarks via
benchq; each piece commits on its own branch in its own worktree and reports
commit hashes to the coordinator, who verifies and merges into `wasm-backend`.

## Compiler piece: status

Branch `wasm-compiler`. Updated at each commit.

### Done
- `theories/WasmSub.v` (c841f94): the subset and its semantics; `exec_mono`,
  `invoke_mono`. Frozen except for bug fixes from the differential test.
- `theories/GirWasm.v`: GIR types `gty`, the layout, the representation
  (`rmem`, `rflat`), the arena, the allocator, the primitives' interface
  (`prim_lib`, `inst_ok`, `prim_rt`), and the compiler: `cexp` (every GIR
  construct), `cconst`, `cprim`, `cdefs`, `ctick`, `compile_tick` (the
  `ir_exec` shape). Extracted into oc_core (`compile_tick`, `bench_lib`,
  `encode0` = `WasmSubEncode.encode`).
- `theories/GirWasmAlloc.v`: `alloc_spec`, `alloc_fuel`, `straight_fuel`. All
  three are closed under the global context.
- `theories/GirWasmFrag.v`: the first top-level theorem that connects the
  compiler to `run_prog`, for a scalar fragment.
  `compile_value_frag_sound` covers programs whose definitions and main are
  built from:
  - variables and globals;
  - unit, boolean and integer constants;
  - `XLet`, `XIf` and `XBail`;
  - integer `<`, `<=`, `==`, boolean `==`, `&&`, `||` and `not`.

  For such a program, a normal return of the compiled entry
  (`compile_value nolib p`), from any globals, memory and fuel, gives exactly
  `run_prog p []`'s value, laid out at the synthesized type.
  - Supporting lemmas: `frag_ok` (soundness of `cexp` on the fragment, as a
    weakest precondition), `cdefs_ok` (the definitions, in order), `bind_ok`,
    `var_gen`, `cprim_frag2`, `cprim_not`.
  - Print Assumptions on all of them: Closed under the global context.
- `theories/GirWasmProof.v` (in progress): bytes and little-endian loads after
  stores; the representation is preserved by any memory that keeps the bytes
  below its bound (`rmem_mono`, `rflat_mono`); joins keep layouts
  (`join_rmem`, `join_comm`, `join_flat`). The simulation itself is not done
  yet.
- `theories/GirWasmTests.v` (vm_compute): compiled programs run in WasmSub,
  covering lets, folds, ranges, tuples, sums, list matches, `while` and its
  bail, division edge cases, overflow bails and strings. Two full ticks run
  through the boundary: the inputs are written by `WasmCodec.encode_rels` and
  the outputs read by `WasmCodec.decode_rels`.
- `theories/GirWasmBench.v`: an UNPROVED primitives library for benchmarks
  only (see below).
- `runtime/wasmrt/girwasm.ml` (trusted glue): it compiles a program's tick,
  encodes it, instantiates it, and registers it for `GirGen.ir_exec`
  (`Gir_hook.Exec`). `suite.exe` uses it under `OL_INCR=gen` with
  `OL_GEN_KIND=w`; `OL_WASM_DIAG`-style diagnostics print every primitive
  instance asked for when the compiler refuses.

### Types (how GIR gets them)
GIR is untyped, and the layout depends on the type, so `cexp` synthesizes a
`gty` for every expression bottom-up and refuses the program when it cannot.
- What has no type of its own gets the least one, with `YBot` where it says
  nothing: `XNil : YL YBot`, `XInl a : YSum ta YBot`, `XBail : YBot`.
- A construct whose scrutinee has type `YBot` (projection, case, list match,
  fold, a primitive) has type `YBot` and compiles to `unreachable`. It can
  never run, because `YBot` holds no value.
- A value of a type also has every type above it (`join`), with the same
  representation. Branches join.
- Loop accumulators (`XFoldR`/`XRange`/`XWhile`) are iterated up to 4 times to
  a fixpoint, and the result is checked (`sub`).

No separate trusted checker exists: the simulation theorem states the
representation at the synthesized type, and the representation implies the
typing. GirGen's output types as it is: the whole todo app types, and so do
the suite programs. `YRaw tys` is a fact's boxed arguments (`GL (map GRaw
vs)`), laid out as the native row they encode to, so `PRowEnc` and `PRowDec`
are no-ops at run time.

### Proof handoff (where the proof stands, how to continue)
- Proved and closed:
  - `GirWasmAlloc`: `alloc_spec`, `alloc_fuel`, `straight_fuel`,
    `seq_straight_fuel`.
  - `GirWasmProof`: the bytes lemmas, `rmem_mono`/`rflat_mono` (the
    representation survives any memory that keeps the bytes below its bound,
    and larger bounds), `join_rmem`, `join_comm`, `join_flat`, and `wp` with
    `wp_app`/`wp_cons`/`wp_mono`/`wp_trap`/`wp_get_vars`.
  - `GirWasmFrag`: `frag_ok`, `cdefs_ok`, `compile_value_frag_sound`.
  - `GirWasmSim` (branch wasm-simA): the simulation with memory, the shape
    every construct is stated against.
    - `minv L db M cE Gs Rs G rho n hp s`: `mod_ok` (functions are `alloc`,
      `pl_funcs L`, `c_insts cE`, ...), locals typed `c_locals cE`,
      `arena ... hp`, `data_ok db (c_data cE)` (static data below `hp`),
      `menv` for `Gs`/`Rs` (each entry `rflat` below `hp` on the slice
      `lslice ls k (nflat t)`), `mbound n` (entries end below `n`).
    - `mpost G rho e t cF n hp s st s' st'`: locals typed `cF`, and some
      `hp'` with `grown n hp s hp' s'` (frame `n`, `tl` globals kept,
      `arena ... hp'`, `mono` = `same_below hp` and `hp <= hp'`) and
      `geval G rho e = Some v`, `st' = rev ws ++ st`, `rflat m' hp' t ws v`.
    - `sim L db Gs Rs e c t code c'`: `ext c c'` (locals, data, instances
      only grow) and, for all `M F G rho s st hp cE`, `ext c' cE` and
      `minv ... (length (c_locals c)) hp s` give
      `wp M (exec F M) code s st (mpost ... (c_locals cE) (length (c_locals c)) hp s st)`.
    - `psim L p ats c rt cp c'`: a primitive's code on its arguments
      (`rflats`) under `lib_ok`.
    - Proved: `sim_ok` for `ok` expressions (variables, globals, unit/bool/
      int constants, `XLet`, `XIf` with any branch types including the
      `coerce` of a carried table to an array, `XBail`, `XPrim` of `not`
      and `<`, `<=`, `==`, `&&`, `||` on any argument types: inline on
      scalars, else a library call), `lib_call_psim` (inst_ok's `call_spec`
      as a `psim`), `cexps_sim`, `cdefs_sim`, and `compile_value_sound`
      (any library with `lib_ok`, memory holding `wm_data` below the top).
    - Helpers: `wp_set_vars`/`wp_bind` (popping into locals, by nth_error
      facts), `wp_get_slice`, `branch_ok` (coerce, bind, push), `coerce_ok`,
      `rflat_join`, `arr_join`, `wp_load32/64`, `minv_after`, `minv_bind`,
      `minv_bindg`, `grown_trans`, `fresh_at`, `cexp_prim` (with the tactic
      `fold_cexps L db Gs Rs`, which turns `cexp`'s local list fix into
      `cexps`).
  - `GirWasmMem` (agent A, item 2 groundwork), all closed:
    - `alloc_into_wp`: both paths of `alloc_into n kp` (inline bump; call of
      `alloc` via `alloc_spec`): old top `hp` in local `kp`, arena at
      `hp + n`, other globals kept, `same_below hp`. `alloc_into` now emits
      `[unreachable]` for `n >= 2^32` (GirWasm.v, d85a841).
    - `fbytes m t ws`: the bytes `store_at` writes for a flat value
      (`memory.copy` of `msize t` bytes for records). `store_at_wp` (and
      `store1_wp`, `store64_wp`, `store2_wp`, `copy_wp`): post `spost`, i.e.
      only `[a, a + msize t)` changes and holds `fbytes`. `store_at_cont`
      is the continuation form.
    - `rmem_reloc`: inline bytes copied (`Sh m m' a d k`) keep the value;
      `rmem_bytes`: a place holding `fbytes mc t ws` of `rflat mc hp t ws v`
      holds `v` at any bound `lim >= hp` (`lim < 2^32`).
    - `blk_ok`: after `alloc_into`, `[ILocalGet kp; i; IStore I32 None 0] ++
      store_at kp payload t k ++ [ILocalGet kp]` (a sum block or list cell;
      `i` pushes the tag or the next pointer) stores the block.
    - `rmem_anywhere`: a value at an address >= its bound reads nothing.
  - `GirWasmSim` additions: `load_at_wp` (inline value pushed as flat;
    records by wrapped address via `rec_addr`), `mk_sum_ok`, and `sim_ok`
    now covers `XInl`/`XInr` (`ok` extended).
  - Representation changes (minimal, proof-driven): `rflat` YA/YV carry
    `0 <= c < 2^32` (c585fb3); `arr`'s first conjunct is
    `(c = Z.of_nat (length l) /\ c < 2 ^ 32)` (95dbb9e).
  - `GirWasmCons` (agent A, third holder; 4e4fecf), all closed, each case
    over `sime L db e` (= B's `sim_all`, now defined in `GirWasmSim`):
    `mk_cell_ok`, `nil_sim`, `cons_gen`/`cons_sim`, `branch_post` (a
    branch's value into the join's locals, the shape `XIf`/`XCase`/`XMatchL`
    share), `minv_setl`/`minv_raise`/`minv_bind_at`/`minv_bind2`,
    `case_sim`, `matchl_sim` (cells and arrays), `set_all_ok`,
    `store_fields_ok`, `mk_record_ok`, `rec_gen`/`tup_sim`, `proj_sim`,
    `inl_gen`/`inr_gen`, `cconst_sim` (every constant: strings from the data
    segment via `data_ok`, records, sums, cells), `with_sim`, `glet_sim`.
  - `GirWasmSim` refactor (d6bafce): `sim_ok`'s cases are lemmas over
    `sime` (`var_simx`, `glob_simx`, `let_sim`, `if_sim`, `prim_simx`,
    `bail_simx`); `cdefs_sim`/`compile_value_sound` take any fragment `P`
    with `P e = true -> sime L db e` (`compile_value_sound_ok` is the old
    statement for `ok`).
  - `GirWasmSimAll` (d6bafce): `sim_all_ok : lib_ok alloc L -> okA e = true
    -> sime L db e`, one induction over every construct, with B's
    `while_sim`, `range_sim_nomap`, `foldl_sim`, `foldv_sim_nomap`,
    `foldr_bot_sim` (via `fold_sim`, by the list's type); and
    `compile_value_sound_all`. `okA` leaves out: the map shapes of
    `XRange`/`XFoldR` (`is_map`), `PBin OConcat`, and every primitive but
    `not` and `fop`'s operators (inline `PLen`/`PGet`, `int_op`, `PArith`,
    library calls). Adding a construct = proving its `sime` lemma and a
    case in `sim_all_ok`.
  - `GirWasmPrim` (agent A): `range_check_wp` (on `wrap I64 z`, `z` a
    signed 64-bit number: a trap unless `in_range z`, else the value; the
    elision of the check for a statically bounded template is exactly its
    continuation with `in_range z` discharged), `neg_psim`, `int_psim`
    (`OAdd`/`OSub`/`OMul`; the product by dividing back, `quot_back`),
    `cprim_psim` for `prim_ok` primitives (inline or `lib_call_psim`),
    `prim_gen` (any `p <> OConcat` whose `cprim` code is a `psim`),
    `prim_sim`; `okA` covers `XPrim p es` for `prim_ok p`. Left in item 3:
    `view_args` (table reads: `PLen`/`PGet`/`PToList`/searches on carried
    tables; `coerce_ok` does one argument), inline `PLen`/`PGet`, `ODiv`/
    `OMod` (quot/rem with the sign fix-up: bit-level `BXor` sign facts),
    `PArith` (`tmpl_code` = `int_op` chains: needs `ODiv`/`OMod`), the row
    conversions (`PRowEnc`/`PRowDec` no-ops: `flds_ty` vs `flds` of
    `map ty_gty`), and concat (`alloc_dyn` needs an `alloc_into_wp`
    twin; the operand chain needs an induction predicate stronger than
    `sime`: `sime e /\ chain e`'s locals hold the strings).
  - Map shapes (agent A, fourth holder). Compiler change (GirWasm.v,
    proof-driven, coordinator's decision): `map_code` is emitted only for a
    scalar element type (`is_scalar`: `YU`/`YB`/`YI`, values that read no
    memory); any other element type compiles as the general fold to cells
    (the result type is then `YL th`, not `YV th`). The unused accumulator
    of the map body is typed `YU` instead of `YBot` (same zero locals, same
    code): `minv` cannot hold an entry of type `YBot` (`rflat` at `YBot` is
    False), and `GU` at `YU` is what the body is simulated with.
    `theories/GirWasmMap.v`:
    - `alloc_dyn_wp` (`alloc_dyn`, the twin of `alloc_into_wp`; concat
      needs it too);
    - `geval_agree` (an expression's value depends only on the variables it
      `uses`), `geval_unused1`;
    - `map_loop`: `map_code` for a scalar element (size check, allocation,
      `wp_up_loop` with the invariant: images so far in the slots, `grown`
      from the state before the allocation with `same_below d` so the
      stores into the slots are allowed, the environment below `d`);
      `pre` is abstract (the element into the body's variable 0);
    - `range_map_gen`, `foldv_map_gen` (the two instances, from the pieces),
      `range_go_map`/`foldr_go_map` (GIR's value of the shapes);
    - `range_sim`, `foldv_sim`: every shape from `cexp`'s result, with
      `hd_sim` (the simulation of the body's head `h`, which the map shape
      compiles alone). `GirWasmSimAll.sim_all_ok'` carries `hd_ok` (for
      `XCons h _`, `sime h`) through the induction; `okA` no longer
      excludes the map shapes.
  - `theories/GirWasmTab.v`: `len_psim`, `get_psim` (inline `PLen` on
    `YA te`, `PGet` on `[YA te; YI]` with its bounds check); `view_args`
    (agent A, fifth holder): `coerce_ref_ok`/`coerce_view` (a `YRef`
    argument becomes its (ptr, count) view from the header), `view_push`
    (each argument from its locals, as its view, only locals from the
    view's counter change), `fresh_many_types`, `view_psim` (`view_args`
    then any `psim` of `cprim0` on `map as_arr ats`), `cprim0_reads_psim`.
  - `theories/GirWasmIntOp.v` (fifth holder): `div_fix`/`mod_fix`
    (`Z.div`/`Z.modulo` from `quot`/`rem`: one less, or `r + y`, when
    `r <> 0` and the signs differ), `xor_sign` (the sign bit of `wrap r
    xor wrap y` by `Z.testbit _ 63`, `Z.lxor_spec`,
    `Z.mod_pow2_bits_low`), `int_op_ok` (every `int_op` operator in
    `chg` shape: only its four scratch locals change; `x / 0 = 0`, `x mod
    0 = x`), `int_op_psim`, `tmpl_code_tsim` (`PArith`'s template in
    `GirWasmArith`'s `tsim` shape: `CVar`, the checked `int_op` node, the
    `mod_form` node), `parith_psim` (`set_all` then the template;
    `args_of_menv`).
  - `theories/GirWasmRow.v` (fifth holder): `talign_eq`, `msize_eq`,
    `rmem_ty_iff`, `flds_ty_iff`, `rmem_ty_dec`/`flds_ty_dec` (`row_enc`
    after `row_dec` on laid-out values), `row_enc_psim`, `row_dec_psim`.
  - `theories/GirWasmPrimAll.v`: `prim_okA` (every primitive but `PBin
    OConcat`), `cprim_psimA`, `prim_simA`.
  - `theories/GirWasmConcat.v` (fifth holder): `cchain` (the chain as a
    function of its own, in a Section so that `cexp_concat` is
    `reflexivity`), `chain_sim`/`chain_ok` (the induction predicate: the
    operands' strings in their locals below the new top, the chain's
    value their `sconcat`), `chain_leaf`, `chain_node`, `sum_ok`,
    `copy_ok`, `concat_code_ok`, `concat_sim`. Compiler change
    (GirWasm.v, proof-driven): `cexp`'s concatenation refuses a chain of
    `2^32` operands or more (`N.of_nat (length (ks ++ ks')) <? 2 ^ 32`),
    so the i64 sum of the lengths (each `< 2^32`) cannot wrap.
    Second change (corpus: examples/epochs): an operand of type `YBot`
    joins the chain as `code ++ [IUnreachable]` (it never has a value),
    instead of refusing the program; `chain_leaf` covers it (vacuous).
    `GirWasmSimAll.sim_all_ok3` carries `chain_ok` through the induction
    (`mk3`, `weak_ih`); `okA` admits `XPrim (PBin OConcat) [a; b]`.
    `okA` now covers every construct and every primitive (a concatenation
    of other arity than two is not admitted; `cexp` never inlines it).
  - Remaining: performance item: `cexp`'s `XPrim (PArith t) xs` passes
    every leaf as an argument, so a modulus is never a compile-time
    constant and `mul_mod` costs ~1750 instructions per product (bit
    loop); substituting `XConst (GI n)` arguments into the template as
    `CConst` leaves would let it become four 32x32 partial products plus
    Barrett with a compiler-computed constant (~40 instructions),
    replacing only `mul_mod_ok` (`tmpl_code_tsim`'s `CVar` case then gets
    a `CConst` sibling). Then item (e): the tick
    theorem (inputs: `in_globals` loads each relation's (ptr, count) from
    the header: `rflat (YV (YRaw tys))` from `WasmCodec.encode_rels`;
    outputs: `out_code`, two loops over the result list (count, then copy
    rows into an array allocated by `call 0`), and the header).
  - Queue for agent A (sixth holder), in order, each a commit with a whole-tree
    build: (6) the PArith constant-leaf change (above; also measure Friendzi's
    start/host events before/after through benchq); (7) the scan compile case
    (fusion section "The scan compile case": one check `0 <= lo && hi <= count`
    before the loop, the body's `PGet` unchecked, the current loop as fallback;
    invariant `lo <= k < hi <= count`) with its sim case; (8) the representation
    round: (a) `fsafe`/footprint so `map_code` is emitted for non-scalar elements
    again, (b) the YL list bound via distinct cell addresses (sort's per-cell
    count check goes); announce new statements here before touching other
    agents' files, never touch the tick agent's files. Fifth holder's state:
    (6)-(8) not started. Sixth holder: reordered by the coordinator to (8a)
    first; (8a) statement and foundation only (above). (6) is nearly done
    on branch `wasm-simA-parith-wip` (commit on top of 3e7ccaa): GirWasm.v
    `tconst`/`pfold` in `cexp`'s `XPrim` (constant integer arguments as
    `CConst` leaves), `mod_code` generic over the leaf code and the product
    code, `cmod_form`/`cmod_tmpl`/`mul_modc`/`mul128`/`barrett`; proofs
    updated and building: GirWasmSim (`cexp_prim` now with `pfold`,
    `pfold_sem`), GirWasmPrim/PrimAll (`prim_gen` over `pfold p es`),
    GirWasmWrites, GirWasmArith (generic `mod_code_ok`, `cleaf_ok`); written,
    not yet built: GirWasmBarrett.v (`mul128_ok`, `barrett_math`,
    `mul_modc_ok`, `cmod_tmpl_tsim`, `tmpl_code_cmod`); left: the
    `CConst`/`cmod_form` cases of `GirWasmIntOp.tmpl_code_tsim` (import
    GirWasmBarrett), GirWasmTests (`t_mod_zero` now takes the checked path
    when the divisor is a constant 0: test the variable-divisor path with
    `XLet (I n) (XVar 0)` arguments), the whole-tree build, the Friendzi
    measurement.
  - Pitfalls added by the fifth holder: weakening an induction hypothesis
    with `apply lemma in IH` or closing goals by `assumption`/`auto` when
    hypotheses mention `sime`/`chain_ok` can make Rocq unfold `cexp` and run
    out of memory (9-14 GB); use explicit `proj1 (IH Hq)` terms
    (`GirWasmSimAll.weak_ih`). Python string literals: `/\` at a line end is a
    line continuation (write Coq text with Write/Edit or files). `destruct x
    eqn:E` does not rewrite hypotheses holding beta-redexes: `cbn beta in H`
    first. `Set Default Timeout 20.` before a slow proof finds the slow sentence.
  - Infrastructure note: the shared `ol_build_lock.sh` dies when a slot's
    owner line holds a multi-line command (`awk '{print $2}'` prints two
    lines into `$(( ))`); `scratchpad/wasm-simA5/lock.sh` is a copy that
    reads only the first line (same slots, same protocol).
  - Elisions (the user's performance target; nothing elided yet):
    - range checks: `range_check_wp`'s continuation is the obligation (see
      above); `in_range_bounds`/`in_range_iff` give the arithmetic.
    - bounds checks of `PGet` inside a loop over the same array: B's loop
      invariants (`wp_up_loop`, `wp_down_loop`) carry the index `j < n` and
      `elems_nth`/`wp_elem_addr` give the element at `p + j * sz`; an
      unchecked `PGet` lemma would take `0 <= i < n` from that invariant.
    - one allocation per loop: `alloc_into_wp` is stated for any size `n`
      (`< 2^32`): the arena's `hp + n` with `same_below hp`, so a loop can
      allocate `n * sz` once and store into slots (what `map_code` does),
      given the footprint argument below.
  - Requested by the primitives side, not done: a length bound on `YL`
    lists (`length l < 2^32`) so a proved sort need not check counts per
    cell. A bare bound in `rmem`/`rflat` at `YL` is not maintainable by
    `XCons`/`mk_cell` (the tail may already have length `2^32 - 1`: `cells`
    allows a cyclic chain of any length). What is maintainable: the cell
    addresses are distinct (`NoDup` of the chain's addresses; `mk_cell`
    puts the new cell at the old top, above every tail cell), from which
    `length l <= 2^32 / 8` follows (each cell has `inb lim p 8`, `lim <
    2^32`). That changes `cells` (and so `cells_mono`, `join_rmem`,
    `rmem_bytes`, `rmem_reloc`, B's `GirWasmFoldL` pointer stack, the
    library's `call_spec` results); it needs a coordinated change.
  - Next (agent A, in order): the footprint companion for `map_code`
    (see "Footprint plan" below), item 3 (concat, `PLen`/`PGet`,
    `int_op`/`range_check`, `PArith`; library calls are `lib_call_psim`),
    item 5 (`compile_tick`, `compile_carried`).
  - Footprint, item (8a) (agent A, sixth holder): statement chosen, foundation
    proved, the per-construct companion NOT started. Announcement:
    - `theories/GirWasmFoot.v` (closed): `agree_out a b lim m m'` (equal below
      `lim` outside `[a, b)`), `fsafe a b m lim t ws v := forall m',
      agree_out a b lim m m' -> rflat m' lim t ws v`; `fsafe_rflat`,
      `fsafe_below` (laid out below `a`), `fsafe_mono` (any `mono` growth),
      `fsafe_write` (any write inside `[a, b)` or at or above the bound keeps
      it: what the carried step's writes need), `fsafe_sub`.
    - Gap `[g1, b)`: plain `fsafe` suffices. Every environment entry of the
      step is `fsafe g1 b` (inputs above local 0 >= b, carried rows/strings
      below g1, headers and data below `heap_base`), so the companion "env
      entries `fsafe a b` => result `fsafe a b`" gives the results.
    - Header region `[tab_base, heap_base nt)`: plain `fsafe` is NOT enough:
      a `YRef` entry reads its own header, so it is never `fsafe` there, and
      nothing derived from a table (a `PGet` row, a `coerce`d view) could be
      shown header-free. Needed: the typed form `fsY a b m lim t ws v`:
      `YRef te`: `ws = [V32 h]`, `h = tab_hdr loc`, and the rows view
      `(ld m h 4, ld m (h+4) 4)` is `fsafe a b` at `YA te` (the header words
      themselves unconstrained); `YT ts`: componentwise on the slices; a type
      with no `YRef` inside: `fsafe`; a `YRef` under `YSum`/`YL`/`YA`:
      refused (the companion is stated for `okA` expressions whose types put
      `YRef` only at the top or in a tuple; check `GirGen` produces nothing
      else, else add the cases).
    - Companion statement (proposed; sim, sime, mpost, minv, rflat unchanged
      so the tick files keep building): `simF L db Gs Rs e c t code c' :=
      forall M F G rho s st hp cE a b, ext c' cE -> minv ... hp s -> (b <= hp)
      -> fenv a b (mem s) hp (s_locals s) Gs G /\ fenv ... Rs rho -> wp M
      (exec F M) code s st (fun s' st' => forall hp' v ws, grown ... hp s hp'
      s' -> st' = rev ws ++ st -> geval G rho e = Some v -> rflat .. hp' t ws v
      -> fsY a b (mem s') hp' t ws v)` with `fenv` = `fsY` per entry; combined
      with `sim` by `wp` conjunction (`wp` is a match on one deterministic
      run). `sime_f e := sime e /\ forall Gs Rs .., cexp .. = Some .. -> simF ..`.
      Note `grown` fixes `hp'` up to the arena, so the universally quantified
      `hp'`/`ws` are the run's.
    - Scope (why it is not done): every construct lemma needs its `simF`
      case (GirWasmSim/Cons/Map/FoldL/LoopSim/Concat/Prim/Tab/Row/IntOp:
      scalars trivial, since `rflat` at `YU`/`YB`/`YI` reads no memory;
      blocks built in `[hp, hp')` need `rmem`-level lemmas per representation:
      the block's own bytes are above `b`, its pointers' targets `fsafe` by
      the operands), and every library primitive needs it from `call_spec`
      (`inst_ok`'s `call_spec` must return `fsY` results for `fsY`
      arguments: a change to WasmLib and every primitive's proof, the
      validation piece). Proposed split: one agent per file group; the
      carried-state agent can state load/step against `simF` as a
      hypothesis (`forall e, okA e = true -> sime_f L db e`) now.
  - Footprint plan (not started): what `map_code` needs is that the
    body's value at round `j` reads no byte of slots `j+1 ..` (allocated
    before the loop, so below the round's top). A semantic form avoids a
    footprint function: `fsafe a b m lim t ws v := forall m', (forall x, x
    < lim -> x < a \/ b <= x -> m' x = m x) -> rflat m' lim t ws v`. A value
    laid out at a bound `<= a` is `fsafe a b` (by `rflat_mono`), and
    `fsafe` survives `mono` growth. `mpost` would add: for every `[a, b)`
    with `b <= hp` whose environment entries are all `fsafe a b`, the
    result is `fsafe a b` at the new top. Every construct (and B's loop
    invariants) must then carry it: variables trivially; blocks built at
    `[hp, hp')` need `rmem`-level `fsafe` lemmas per representation
    (`sumb`, `cells`, `arr`/`elems`, `flds`, `hdr`, strings, `rmem_ty`);
    library calls need it from `call_spec` (a change to `inst_ok`, for the
    validation piece). Scalar element types (`YU`, `YB`, `YI`) read no
    memory, so `map_code` with a scalar `th` is provable now without it.
- Technique that worked:
  - Read code through `wp M run code s st Post`: a match on
    `seq (step M run) code s st` giving Post on `ONormal`, True on trap or
    out of fuel, False on branch or return. Compose it with `wp_app` and
    `wp_mono`.
  - Each construct's lemma takes the compiler's result
    (`cexp ... = Some (t, code, c')`) and returns a static part (type facts,
    `grows c c'` on the locals) plus `forall M run G rho s st cF`, the
    invariants, and `wp ... (post ...)`.
  - The invariants:
    - `map typeof (s_locals s) = cF`, the final local types, with
      `grows c' (mk_cst cF [] [])`;
    - `senv`, locals holding the GIR environment;
    - `sbound`, the environment below the compiler's local counter;
    - `frame n`, locals below `n` unchanged.
  - Fresh locals are handled by `bind_ok` (pop into local `k`) and
    `var_gen` (push).
  - To unfold `cexp` in a hypothesis: `cbn [cexp] in Hc`, then `destruct`
    each sub-call with `eqn:`, then `unfold fresh in Hc; cbn [fst snd] in Hc`.
    Use `cbn -[cprim]` so the primitive stays folded. Where `cbn` cannot
    expose the nested `cexps` fix, prove an equation lemma first, as
    `cexp_prim2` does.
  - Primitive code: `destruct` the argument types, `cbn in Hc`, `injection`;
    then step with `apply wp_cons; cbn` and finish with `all:` tactic blocks
    (see `cprim_frag2`).
- Next, in order (item 2's invariant change is done in `GirWasmSim`; agent
  A: allocation, constants, concat, arithmetic, compile_tick/carried; agent
  B: termination, loops in `GirWasmTerm`/`GirWasmLoop` against `sim`):
  1. Termination for the fragment: show frag code is `straight`
     (`forallb straight code = true`, by the same induction), then use
     `seq_straight_fuel` with `F = 1` in `invoke`.
  2. Allocation: replace `sval` (scalars, no memory) by
     `rflat (mem_bytes (s_mem s)) hp`, and add to `post`:
     - `arena (s_globals s') (s_mem s') hp'` with `hp <= hp'`;
     - `same_below hp`;
     - the environment kept by `rflat_mono` (`mono`).

     `alloc_into` has two paths: the inline fast path, where global 0 is
     bumped and memory is unchanged, and the slow path, through
     `alloc_spec`. `alloc_spec` is stated on `step M (exec F M) (ICall 0)`,
     so in `wp` take `run := exec F' M`.

     Stores need `ld_write`, `ld_write_out`, `read_write_same` (`GirWasmProof`).
     Then `mk_record`, `mk_sum`, `mk_cell`, `cconst`.
  3. Loops: a `wp_loop` lemma for `IBlock None [ILoop None body]` with
     `run = exec F M`, by induction on `F`. The body runs on an empty stack.
     It returns `OBranch 0` to keep looping (invariant) and `OBranch 1` to
     exit (postcondition). Then `map_code`, the `XFoldR` forms (YL via the
     pointer stack, YV), `XRange`, `XWhile`.
  4. `concat_code`, the inline `PGet`/`PLen`, `int_op`/`range_check`
     (`wrap_signed64` helps), and `PArith`.
  5. Calls: `lib_call` under `inst_ok` (`call_spec` already has the form
     `wp` needs).
  6. `compile_tick`, with the boundary relation of `WasmCodec.encode_rels`.
     Then `compile_carried`.
- Pitfalls:
  - Python edits: a `/\` at the end of a line in a non-raw Python string
    becomes a line continuation, so write such text with the Write tool or
    use raw strings.
  - Bash heredocs that contain `'` patterns sometimes fail in this harness.
  - `seq` is `WasmSub.seq` (use `List.seq`). Importing String makes
    `length` mean `String.length`.
  - With Z scope open, a numeral passed to a `nat`-typed `let`-lambda needs
    `%nat`.
  - Pattern variables named `tt` or `Gt` clash with constructors.
  - In an `all:` (or `;`) tactic, terms that name hypotheses or variables
    (`p`, `lim`) are not found: use pattern variables or a helper lemma.
    A `-` bullet followed by `all:` lines focuses only that bullet's goal;
    use `{ }` for the first cases. `eapply` leaves evars that `lia` cannot
    see through: solve the goal that instantiates them first.
  - Python on Windows writes CRLF: open files with `newline=''`.
  - The `do '` notation is `Local` to each file.

### Footprint companion: status
**F1 round 3 (2026-11-08, branch `codex-wasm-footA`, worktree
`outcome-lang-codex-footA`):**

- Item 1: the five generator companions are proved and individually
  checked: `while_gen_simF`/`foldv_gen_simF` in `GirWasmFootLoop.v`,
  `foldl_gen_simF` in `GirWasmFootFoldL.v`, and
  `range_map_genF`/`foldv_map_genF` in `GirWasmFootMap.v`. Like the
  earlier range companion, they take the original `sim` hypotheses
  (for compilation extensions) plus `simFull` hypotheses, and conclude
  `simFull`. New helpers: `wp_load_atF`, `elems_scalar_aboveF`, `gfl_YU`,
  `map_loopF`. Each new theorem's `Print Assumptions` is closed.
- `GirWasmFootCases.v` contains the compiler-case wrappers:
  `while_simF` and `range_simF` conclude `sime_f`;
  `foldv_simF`, `foldl_simF`, and `foldr_bot_simF` conclude `simFull`
  for the appropriate compiled input type (`YV`, `YL`, `YBot`).
  `hd_simF` retains the head's `sime_f` for the optimized map shape.
  All wrappers and generator companions are closed under the global
  context. Item 1 is complete in `fd95fd3`. After `git merge wasm-backend` (up to date),
  the whole Rocq tree passed the locked Docker `build.sh -j4` check.
- Item 2 COMPLETE in `f70f260` (closed at 12:44 America/Guatemala, 2026-11-08):
  `GirWasmFootAll.sime_f_all : forall L db e, lib_ok alloc L ->
  lib_okF alloc L -> okA e = true -> sime_f L db e`.
  The stronger `sime_f_all3` concludes
  `(sime_f L db e /\ hd_okF L db e) /\ chain_okF L db e`.
  `hd_okF_sim`, `fold_simF`, `mk3F`, and `all_sime_f` are also closed.
  The induction uses only explicit projections of induction hypotheses,
  avoiding proof-search weakening of `sime_f`/chain hypotheses.
- `GirWasmFootChain.v`: `strs_inF` puts `fsY` on every stored operand;
  `chain_simFull` has `fpre` and returns `strs_inF` with the original
  extension/local-bound/growth facts. `chain_okF` conjoins the ordinary
  `chain_ok` and this full companion. `strs_liftF`, `chain_leafF`, and
  `chain_nodeF` are proved. The all-expression induction uses
  `prim_simF L Hlib HlibF db p es` for ordinary primitives and
  `concat_sime_f` with the ordinary projections of the chain hypotheses.
  All new `Print Assumptions` results, including `sime_f_all`, say
  "Closed under the global context". The whole tree passed again after
  `git merge wasm-backend` (up to date), through the shared Docker lock.
- Item 3 COMPLETE: `GirWasmFootUnion.v` defines `agree_union a b c d lim`
  (memory agrees below `lim` outside BOTH intervals) and `fsY2`
  (`fsY a b /\ fsY c d`, in the same memory/type/words/value).
  `fsY_union : yfree t = true -> agree_union ... m m' ->
  fsY2 ... m lim t ws v -> fsY2 ... m' lim t ws v` preserves both
  positional footprints across writes in either region or above the bound.
  The intervals may be disjoint or overlap; the gap between disjoint
  regions is not excluded. `fsY_union_rflat` gives the resulting ordinary
  representation. Supporting lemmas: `ld_union`, `str_at_union`,
  `elems_zipF`, `arr_zipF`, `cells_union_left`, `rty_union_left`,
  `fldsty_union_left`, `raw_row_uniqueF`, `rY_union_left`,
  `fsY_union_left`, and `agree_union_swap`; all closed.
- `GirWasmFootOut.v` is a separate companion, with no tick-file edits.
  `out_atF a b c d` reads an output descriptor normally and gives its
  `YV (YRaw ts)` rows both footprints plus the unboxing result.
  `out_atF_out_at` projects the existing guarantee;
  `out_atF_union_write` preserves it across a union write when its own
  descriptor is kept. `oinvF` strengthens `oinv`'s universal output frame
  to `out_atF`, retaining the existing placement/bound assumptions.
  Proved: `oinvF_frame`, `oinvF_snoc`, `oinvF_oinv`, `oinvF_empty`,
  `oinvF_output`. Every new `Print Assumptions` is closed, and the whole
  tree passed the locked build after merging `wasm-backend` (up to date).
- NEXT (carried integration): use `sime_f_all` for the header region and
  the gap, combine the result footprints as `fsY2`, and use `fsY_union`
  for the table-free output/row values during the epilogue writes.
  Supply the strengthened output facts to `oinvF_snoc`; `oinvF_empty`
  starts the output pass and `oinvF_output` retrieves completed outputs.
  This supplies the requested companion lemmas; `keep_str`/`move_tab`/
  `keep_tab`/`counts_pro`, `step_sound`, library obligations and the
  carried-program composition remain the respective other pieces' work.
  No changes to `GirWasm.v`, `WasmSub.v`, tick proofs, or runtime defaults.
- Pitfalls: the scalar helper's final `split` needs parentheses under
  the constructor-distributing semicolons. The map mirror must import
  `GirWasmPrim` for `in_range_bounds`/`in_range_iff`. The wrappers' large
  constructor-dispatch sentences and large `Qed` checks need `Timeout 180`;
  other new sentences retain `Set Default Timeout 20`, with the file build
  capped at 1200s.
  The list pointer stack uses the original fresh-allocation frame; the
  scalar map's result gets its footprint from `elems_scalar_aboveF`.

Earlier F1/F2 handoffs (the current F1 state above supersedes their pending
loop and induction items):

Agent F1 (constructs), branch `wasm-footA` (worktree
`../outcome-lang-wasm-footA`); agent F2 (primitives, `call_spec`) in
`wasm-footB`. Shared definitions in `theories/GirWasmFoot.v`:

- Decision: `fsY` is POSITIONAL, not the semantic `fsafe` the 8a note
  proposed for YRef-free types. Reason: a semantic frame ("`rmem` holds in
  every memory agreeing outside `[a, b)`") cannot be pushed through a load:
  it does not say the loaded words lie outside `[a, b)` (a zero-length
  string's pointer, or a pointer that happens to land on another valid
  list, satisfy it), so projections, case payloads, list and array
  elements would have no footprint. `rY a b m lim t p v` is `rmem` with
  `outs a b p k` ("the k bytes from p are outside `[a, b)`", vacuous for
  k = 0) added at every direct read: scalars, a string's descriptor and
  bytes, a sum's pointer and tag, a list's pointer and cell links
  (`cellsO`), array descriptors (elements by their own `rY`), record
  fields by theirs, `YRaw` rows by `rtyO`/`fldstyO`. `fsY` is `rflat` with
  `rY` for `rmem` and the same `outs` on its direct reads.
- The header exemption: a table header (`hdr`, at `YRef`, at ANY depth) is
  read without `outs`; the rows it points to are `rY`. So no type is
  refused (`YRef` under `YSum`/`YL`/`YA` is fine), and at `YRef te` what
  `fsY` says is the note's "rows view at `YA te`", read through the
  header in the current memory.
- `fenv a b m lim ls Es vs`: every entry `fsY` (`Forall2`, as `menv`).
- `simF L db Gs Rs e c t code c'`: as the note, with ONE added
  hypothesis: `outs a b db (length (c_data cE))` (constants are read from
  the data segment; in the tick, data starts at `heap_base nt`, above the
  headers and below the gap). Post: `forall hp' v ws, grown .. hp s hp' s'
  -> st' = rev ws ++ st -> geval G rho e = Some v -> rflat .. hp' t ws v ->
  fsY a b (mem s') hp' t ws v`. `sime_f e := sime e /\ forall .., cexp ..
  = Some .. -> simF ..`. `wp_and` conjoins it with `sim`.
- Proved in GirWasmFoot.v (closed): `fsY_rflat` (fsY implies rflat, every
  type), `fsY_mono`, `rY_mono`, `fenv_mono`, `rY_rmem`, `wp_and`,
  `outs_below/above/sub`, `fsY_below` (laid out below `a`: every type),
  `fsY_write` (a `yfree` value survives any write inside `[a, b)` or above
  the bound: `agree_out`) and `fsY_fsafe` (`yfree`: it is `fsafe`).
- Construct companion (closed, all `sime_f L db e` = `sime` and `simF`):
  - GirWasmFootMem.v: `rY_reloc` (copies), `rY_bytes` (what `store_at`
    writes, from `fsY` words, at a place outside `[a, b)`), `rY_anywhere`,
    `load_at_wpF`.
  - GirWasmFootSim.v: the working form `simFull` (pre `fpre` = `minv`, `b
    <= hp`, data outside, `fenv` of both environments; post `mpostF` =
    `mpost` with an `fsY` result); `sim_full` (from `sim` and `simF`, by
    `wp_and`), `full_simF` (back to `simF`: `grown` fixes the top by
    `arena_top`, the stack the words), `sime_f_full`; `fpre_after/bind`,
    `fsY_join`, `coerce_okF`, `branch_okF`; cases `var_simF`, `glob_simF`,
    `bail_simF`, `let_simF`, `if_simF`.
  - GirWasmFootCons.v: `blk_okF`, `mk_sum_okF`, `mk_cell_okF` (blocks at
    the old top `hp >= b`, payload `rY` by `rY_bytes`), `store_fields_okF`,
    `mk_record_okF`, `cexps_simF` (`fsYs`), `set_all_okF`; cases
    `nil_simF`, `cons_simF` (`cons_genF`), `case_simF`, `inl_simF`,
    `inr_simF` (`sum_genF`), `tup_simF` (`rec_genF`), `proj_simF`,
    `const_simF` (strings by the data hypothesis), `with_simF`,
    `glet_simF`.
  - GirWasmFootMatch.v: `matchl_simF` (cells and arrays).
- GirWasmFootLoop.v (second holder, closed): helpers `gfl` (`gloc` with
  `fsY`), `gfl_gloc`, `fsY_sub`, `rflat_fsY_YI`/`_YB`, `gfl_YI`,
  `gfl_frame`, `gfl_after`, `fpre_cons` (as `minv_cons`; 10 args before
  `n`), `full_run0`/`full_run` (as `sim_run0`/`sim_run`, from `simFull`),
  `wp_get_endF`, `wp_store_accF`; `range_gen_simF` (hypotheses: the
  original's `sim` plus `simFull` for lo, hi, i, b; conclusion `simFull`).
  Recipe for the rest (mechanical): copy the original proof, name the
  region `a0 b0`, `sim_run0`/`sim_run` -> `full_run0`/`full_run` with the
  `simFull` hypothesis, scalar results `apply fsY_rflat in R` then as
  before, accumulator results `fsY_sub`, `minv_after` -> `fpre_after`,
  `minv_cons` -> `fpre_cons`, `gloc*` -> `gfl*`, `wp_store_acc` ->
  `wp_store_accF`, `wp_get_end` -> `wp_get_endF`, `proj2 Sb M F' ..` ->
  `Fb M F' .. a0 b0 ..`. NEXT: `while_gen_simF` (not yet in the file;
  write it with Write/Edit, a bash heredoc breaks on the primes), then
  `foldv_gen_simF` in the same file.
- Not done (next holder, in order): the rest of the loops, mirroring each `*_gen_sim`
  with `fpre`/`mpostF`/`fsY`: GirWasmLoopSim (`range_gen_sim`,
  `while_gen_sim`, `foldv_gen_sim`; loop invariants carry `fenv` for the
  accumulator and the environment), GirWasmFoldL (`foldl_gen_sim`: the
  pointer stack is at `[hp, ..)`, so above `b`), GirWasmMap
  (`range_map_gen`, `foldv_map_gen`: scalar elements stored above `hp`,
  `rY` of a scalar is `rmem` plus `outs_above`), GirWasmLoopCases; then
  XPrim and concatenation against F2's `lib_okF` (WasmLibFoot.v, branch
  wasm-footB); then `sime_f_all`, the induction of `sim_all_ok3` (with
  `hd_ok`/`chain_ok` carried as `sime_f` versions; weaken induction
  hypotheses with explicit `proj1` terms, never `apply .. in`).
- Pitfalls met: `arr_mono`/`arr` do not mention the memory, so give it
  (`arr_mono _ _ m m`) and solve the `exact` goal before an `eauto` goal
  (else `eauto` instantiates the element predicate by the target);
  `apply Ht` on an induction hypothesis over `a b` leaves evars (use the
  term `Ht _ _ _ _ _ _ Hx` or `eapply`); after `destruct t` the `YRaw`
  goal is LAST; `cbn` before `lia` unfolds `ld` (use plain `lia`).
- F2 (primitives and library, branch `wasm-footB`):
  - `theories/GirWasmLibFoot.v` (closed): the library obligation beside
    `inst_ok` (no `GirWasm.v` change): `inst_okF alloc L p ats rt f` = a
    call with `fsYs a b` arguments (`b <= hp`) has, on a normal return, an
    `fsY a b` result at the new top (`call_specF`); `lib_okF`. Generic:
    `inst_okF_scalar` (any instance with a `YU`/`YB`/`YI` result),
    `fsY_str_fresh` (a string at or above `b`), `call_specF_same` (the
    arguments' own words, state untouched), `call_specF_fuel`,
    `inst_ok_funcs`/`inst_okF_funcs`. `fsYs` is F1's
    (`GirWasmFootCons`, imported).
  - `theories/WasmLibFoot.v` (closed): `concat_instF`, `show_instF` (fresh
    strings at or above the old top), `arr_id_instF`, scalar instances;
    `foot_lib` = `proved_lib` without `PMergeRows`, `PMinusRows`,
    `PSortRows`, `PSortPairs`; `foot_lib_ok`, `foot_lib_okF`.
  - `theories/GirWasmPrimFoot.v` (closed): `psimF` (the companion of
    `psim`; post: `forall hp' v res, arena s' hp' -> st' = rev res ++ st ->
    prim_sem p vs = Some v -> rflat .. -> fsY ..`, no `grown`, so it
    composes), `psimF_scalar` (from `psim`), `psimF_trap`,
    `lib_call_psimF` (from `lib_okF`), `rY_ty`/`rY_flds_ty` (`rY` at
    `ty_gty t` is `rmem_ty` with `rtyO`), `row_enc_psimF`, `row_dec_psimF`.
  - `theories/GirWasmTabFoot.v` (closed): `fenv_frame`, `coerce_refF`,
    `coerce_viewF`, `view_pushF`, `view_psimF` (a carried table's view:
    header exempt, rows `rY`), `get_psimF` (by `load_at_wpF`),
    `cprim0_reads_psimF`, `cprim_psimF` (every `prim_okA` primitive), and
    THE `XPrim` CASE: `prim_simF : lib_ok alloc L -> lib_okF alloc L ->
    prim_okA p = true -> Forall (sime_f L db) es -> sime_f L db (XPrim p
    es)` (from `cexps_simF` and `cprim_psimF`).
  - `theories/GirWasmConcatFoot.v` (closed): `concat_simF`,
    `concat_sime_f : chain_ok x -> chain_ok y -> sime_f (XPrim (PBin
    OConcat) [x; y])` (the result is a fresh string at the old top whatever
    the operands; `GirWasmConcat.concat_code_ok` now also gives its result
    words `[V32 hp; V32 n]`, `concat_sim` adjusted).
  - For `sime_f_all`: `prim_simF` needs `lib_okF` of the library; proved
    for `WasmLibFoot.foot_lib` (`foot_lib_ok`, `foot_lib_okF`), not yet
    for `proved_lib`/`mixed_lib` (the row primitives below).
  - Handoff (F2 stopped at cba11ec, whole tree builds, all closed). Next,
    in order: (1) once `wasm-prims` adds the extra conclusion below, prove
    `inst_okF` for `mergev`/`sortrows`/`sortpairs` in `WasmLibFoot.v`
    (`rY` of each copied row: inline fields by `outs_above`, string
    fields from the argument row's `rY` via `same_below`) and
    `lib_okF GirWasm.alloc proved_lib` (then `mixed_lib` is moot: it is
    not `lib_ok`); (2) `sime_f_all` (F1's next holder) uses `prim_simF`
    for `XPrim p es` (`prim_okA p`) and `concat_sime_f` for concatenation
    (it needs `chain_ok` operands, as `sim_all_ok3` builds them).
  - REQUEST to the primitives side (`wasm-prims`): the four row primitives
    are out of `foot_lib` because their call theorems
    (`WasmMergeV.mergev_inst`'s run, `WasmSortCall.sortv_run`,
    `WasmPairs` via `sortv_run`) conclude only `rflat (mem m') hp' (YV
    (YT ts)) [V32 p; V32 cnt] (GL l')`, which does not say where a result
    row's string field points (`fsY` needs its bytes outside `[a, b)`).
    Extra conclusion needed, on the normal return with result `[V32 p;
    V32 cnt]` (rows of size `sz`, `l'` the result rows), input memory `m`,
    old top `hp`:
    (1) `hp <= Z.to_N p` (mergev already has `p = hp`);
    (2) every result row is a byte copy of an argument row: `forall j x,
    nth_error l' j = Some x -> exists src, (src is the address of an
    element of an argument holding x: an array element `pa + i * sz` with
    `nth_error a i = Some x`, or a list cell's payload) /\ forall i, i <
    sz -> m' (Z.to_N p + j * sz + i) = m (src + i)`.
    From (1), (2), `same_below hp m m'` and the arguments' `rY`, F2 gets
    the result's `fsY` (inline fields above `b`; a string field's pointer
    and length are the argument row's, whose bytes `rY` puts outside
    `[a, b)` and which lie below `hp`, unchanged).

Round 8 update to F2's request (codex-wasm-prims):
`WasmLibFoot.proved_lib_okF : lib_okF GirWasm.alloc proved_lib` is closed,
and `foot_lib` is a compatibility alias of `proved_lib`. The separate
`WasmMergeOrigin` / `WasmRowOrigin` companions retain argument provenance;
`WasmRowFoot.rY_inline_reloc` uses equality of all source bytes below `hp`,
which includes every field read. Full equality including list-row padding
requires an extra row-bounds premise (`WasmOrigin.good_full_copy`), since
`cells` itself does not bound that padding. See the eighth primitives
holder's handoff for exact lemmas and validation.

### Proof B: status
Branch `wasm-simB` (worktree `../outcome-lang-wasm-simB`): termination and
loops, beside agent A's `GirWasmSim.v`. Updated at each commit.
- `theories/GirWasmTerm.v` (closed under the global context):
  - `frag_straight`, `cdefs_straight`: the fragment's code (any `Gs`, `Rs`)
    is `forallb straight` (no loop, no call; `cprim nolib` gives `IUnreachable`
    or one inline instruction on the fragment's operators, at any argument
    types).
  - `compile_value_entry`: how `invoke (S F)` runs the entry of
    `compile_value nolib p` (a `call_out` of the body `cd ++ cm` from default
    locals).
  - `compile_value_frag_fuel`: with any nonzero fuel the entry `ends`
    (returns normally or traps; never out of fuel, a branch or a return).
  - `compile_value_frag_correct`: with `run_prog p [] = Some v` and fuel
    `F <> 0`, `invoke` is `OTrap` or `ONormal s st` with `sval rt (rev st) v`.
- `theories/GirWasmLoop.v` (closed; independent of `post` and of the memory
  representation), for `loop body := IBlock None [ILoop None body]`:
  - `wpx oof M run code s st P B`: `wp` that also reads branches out of a
    sequence (`B n s' st'` for `OBranch n`), `OReturn` is False, `OTrap`
    True, `OOutOfFuel` is `oof` (True: partial, as `wp`; False: total).
    `wp_wpx`/`wpx_wp`, `wpx_app`, `wpx_cons`, `wpx_mono`, `wpx_br`,
    `wpx_brif`, `wpx_trap`, `wpx_wp_app` (a `wp` prefix, then `wpx`),
    `wpx_straight`/`wp_straight_total` (straight code never runs out).
  - Iteration readings: `lnormal Q` (the body falls off the end: with an
    empty stack, `Q`), `lb I Q` (`br 0`: `I`; `br 1`: `Q`; deeper: False).
    `br 0` drops the operand stack, so everything a loop carries is in
    locals: the invariant is on states.
  - `wp_loop`: if from every state with `I`, at every fuel, the body
    (empty stack) satisfies `wpx True ... (lnormal Q) (lb I Q)`, then
    `wp M (exec F M) (loop body :: rest) s st P` from `I s`, given
    `Q s' -> wp ... rest s' st P` (the loop keeps the stack `st`).
    `wp_loop_only`: postcondition `st' = st /\ Q s'`.
  - `wpx_loop_total`: with a measure `mu` that each `br 0` decreases (`lbm`)
    and a body that does not run out of fuel from `K` on (`wpx False` for
    `F' >= K`), the loop does not run out at `F >= K + mu s`.
    `loop_fuel`: with `mu <= n` on the invariant, fuel `K + n` suffices.
    `loop_total_ends`: the construct's outcome is `ONormal s' st` with
    `Q s'`, or a trap.
  - Indexed invariants: `wpx_loop_total_idx` (`R m s`, `m` the re-entries
    left, `br 0` to some `m' < m`), `wp_loop_count` / `wpx_loop_total_count`
    (`R j s` after `j` iterations, `br 0` to `R (S j)` only when `j < N`;
    fuel `K + (N - j)`). These are the forms for GIR's loops (iterations
    done for `XRange`/`XWhile`, suffix left for `XFoldR`).
  - Guarded loops (every loop `cexp` emits): body `guard ++ IBrIf 1 :: mid
    ++ [IBr 0]`, the guard leaving one i32 (`gpost Q cont`: zero runs `mid`
    to the next index, nonzero leaves with `Q`). `wp_guarded_loop`,
    `wpx_guarded_loop_total`. `wpt` = `wpx False` with no branch out;
    `wpt_app`, `wpt_wp`, `wpx_wpt_app`, `wpx_fuel_mono`/`wpt_fuel_mono`
    (more fuel keeps a total result, by `step_mono`).
  - Locals: `lv s k v` (local `k` holds `v`), `setl s k v`, `lv_setl_same`,
    `lv_setl_other`; `wrap_wrap`, `wrap_sub_l/r`, `wrap_add_l/r`,
    `in_range_between`. Instruction groups: `wp_le64` (`kk <= klo` on GIR
    integers), `wp_dec64`, `wp_dec32`, `wp_inc32`, `wp_eqz32`, `wp_eq32`,
    `wp_pos64` (`XWhile`'s bound check: trap unless positive).
  - The four counter loops of `cexp`, each partial (`wp_*`, any fuel) and
    total (`wpx_*_total`, fuel `K + rounds`), with the program-dependent part
    of the body as `body_rest` under a hypothesis on states and an invariant
    `A j s` after `j` rounds chosen by the caller:
    - `wp_range_loop`: `XRange`'s general loop, `kk` from `h` down to `l`;
      round `j` runs `body_rest` from `setl s kk (h - (j+1))` (GIR's
      `go (S j)` index); exit with `A (Z.to_nat (h - l))`.
    - `wp_down_loop`: `XFoldR`'s loops over a `YV` array and over the
      pointer stack of a `YL` list: `kn` (i32) from `n` down to 0; round `j`
      from `setl s kn (n - (j+1))`; exit with `A n`.
    - `wp_up_loop`: `map_code`'s loop, `ki` from 0 up to `n` (`kn`); the
      body's post gives `A (S j)` of the state after `ki := j + 1`.
    - `wp_while_loop`: `XWhile`, `kn` (i64) = `Kb - j` rounds left, the
      bound check, the condition `cc` (leaving a bool and, when false,
      `E j s`), `body_rest`, the decrement; exit with some `E j` (`j <
      Z.to_nat Kb`).
    The loop bodies are stated as `cexp` emits them except for list
    association: `cb ++ set_vars ka .. ++ [IBr 0]` in `cexp` is
    `body_rest ++ [IBr 0]` here with `body_rest := cb ++ set_vars ka ..`
    after `rewrite <- app_assoc` (and the fixed instructions before
    `body_rest` are one literal list, as in `cexp`).
  - GIR's loops named: `foldr_go`, `range_go`, `while_go` with
    `geval_foldr`, `geval_range`, `geval_while` (`geval` of the construct is
    the named loop), `foldr_go_skipn` (the suffix from `k` from the suffix
    from `k + 1`), `foldr_go_all`.
- Locals above the counter (`GirWasmLoop.v`, last section): `wbelow n i`
  (every `local.set`/`local.tee` in `i`, nested, targets a local below
  `n`), `above n s s'` (the locals from `n` on are equal), `exec_keeps`
  (at any fuel, code whose writes are below `n` keeps the locals from `n`
  on in every normal, branch or return outcome; callees have their own
  locals), `wp_above` (adds `above n s s'` to a `wp` postcondition at
  `run := exec F M`), `wbelow_mono`, `set_val_other`.
- Locals a loop sets between operands (`clo ++ [ILocalSet klo] ++ chi`,
  `cl ++ [ILocalSet kn; ILocalSet kp] ++ ci`, `cn ++ [ILocalSet kn] ++
  cs`): `sim` keeps only the locals below the counter at the start, so the
  later operand is also asked to write only below its own final counter.
  `theories/GirWasmWrites.v`: `cexp_wbelow : cexp L db Gs Rs e c = Some (t,
  code, c') -> length (c_locals c) <= length (c_locals c') /\ forallb
  (wbelow (length (c_locals c'))) code = true`, by induction over every
  construct (any library). `wp_above` then adds `above` to the operand's
  `mpost`.
- `theories/GirWasmLoopSim.v` (closed): the loops as `sim` statements over
  the pieces `cexp` produces (the sub-expressions' `sim`, the operands'
  `wbelow`, the locals' layout, the `sub` checks):
  - `range_gen_sim`: `XRange`'s general loop (`wp_range_loop`; invariant:
    `range_go ... j = Some acc`, locals typed, `grown` from the start, the
    accumulator's `gloc` at `ka`; the body's environment `(YI, kk) :: (ta,
    ka) :: Rs` built by `minv_cons`).
  - `while_gen_sim`: `XWhile` (`wp_while_loop`; invariant: GIR's remaining
    `while_go (N - j) acc` equals the whole loop's `while_go N s0`; the
    condition false at round `j` gives the value; the bound running out is
    the trap).
  - `foldv_gen_sim`: `XFoldR` over an input array (`wp_down_loop`; element
    `k = n - (j+1)` by `wp_elem_addr` and `wp_load_at`; invariant:
    `foldr_go ... (skipn (n - j) xs) = Some acc`, the array's `rflat`
    carried at the growing top, `kp` kept).
  - Helpers: `sim_run0`/`sim_run` (run an operand, with `above`),
    `wp_store_acc` (pop into fresh locals, as `gloc`), `wp_get_end`,
    `minv_cons`, `loc_at`/`slice_at` (local types from the compiler's
    state), `grown_then_setl`/`grown_then_locals`, `gloc_frame`/`gloc_after`,
    `rflat_sub`, `wp_load_at` (`load_at` on every type: the pushed values
    are `rflat` of an inline `rmem`), `wp_elem_addr`, `elems_nth`.
- `theories/GirWasmLoopCases.v` (closed): the same, from `cexp`'s result,
  in the shape of `sim_ok`'s cases, with `sim_all L db e` (= `forall Gs Rs
  c t code c', cexp ... e c = Some (t, code, c') -> sim ...`) for each
  sub-expression: `while_sim` (complete), `range_sim_nomap` and
  `foldv_sim_nomap` (every body but the map shape `XNil`/`XCons h (XVar
  1)`, `map_shape`), `foldr_bot_sim` (a `YBot` list). To plug into
  `sim_ok`: weaken the IH `forall db Gs Rs c ..., ok e = true -> ...` to
  `sim_all` with `ok e = true`.
- Open in the representation, found here (for agent A / GirWasm.v):
  - (closed by agent A) the array count: `rflat` of `YV`/`YA` and `arr`
    now carry `c < 2^32`; `count_ok` is gone and `foldv_sim_nomap` has no
    extra hypothesis.
  - `map_code` cannot be proved from the body's `sim` as it stands: it
    allocates the whole array first, then for each element runs the body
    and stores into slot `j`, a region below the current top. `mpost`
    says the body's value is laid out somewhere below the new top, so it
    may be read from bytes in the unwritten slots `j ..` (nothing says
    otherwise), and the store of slot `j` would break it. Every other
    write `cexp` emits is into memory allocated just before with nothing
    computed in between (`mk_record`, `mk_sum`, `mk_cell`, the pointer
    stack of `XFoldR` over `YL`). Two ways out: (a) a footprint in the
    representation (a value laid out below `hp` reads only bytes outside
    the regions allocated after some mark), or (b) change `map_code` to
    compute every element first (e.g. into the pointer-stack scheme of the
    `YL` fold, or a scratch region allocated after each element) and copy
    into the array allocated last. The map paths of `XRange` and `XFoldR`
    stay unproved until then.
- `theories/GirWasmFoldL.v` (closed): `XFoldR` over a list of cells.
  `cptr m p i` (cell `i`'s address), `cells_skip`, `cells_at`, `cells_end`,
  `cptr_same` (addresses only read the cells' bytes), `cptr_range`.
  `wp_push_loop`: the first loop on agent A's `alloc_into_wp` (invariant
  `push_inv`: after `j` rounds `kn = j`, `kq` = cell `j`, top `hp0 + 4j`,
  slot `i < j` at `hp0 + 4i` holds cell `i`, only `kq kn kc`, global 0 and
  bytes from `hp0` changed). `foldl_gen_sim`: then `wp_down_loop` over the
  slots (`wp_slot_load`, `wp_load_at` at `payload`), the cells and slots
  kept by `mono` from the end of the pushes. `foldl_sim`: from `cexp`'s
  result (`sim_all` hypotheses, the list's type `YL te`). With
  `foldv_sim_nomap` and `foldr_bot_sim`, `XFoldR` is covered except the map
  shape over `YV`.
- Termination: decided (coordinator, 2026-11-07), deferred. Option (a):
  `prim_lib` gets `pl_fuel : prim -> list gv -> nat`, and `inst_ok`'s
  fuel clause becomes "does not run out of fuel at `F >= pl_fuel p vs`".
  Then `gcost G rho e : option nat` is a function along `geval`: the max
  of the operands' costs for sequential code, `max_j (body at round j) + N`
  for a loop of `N` rounds (fuel is depth: `exec (S F)` runs a sequence
  with `exec F` for loop re-entries and calls), 1 for an allocation
  (`alloc_fuel`), `pl_fuel p vs` for a library call. The total `sim` is
  `F >= gcost G rho e -> wpt M (exec F M) code s st (mpost ...)`, proved
  by the same induction as `sim_ok`. The loop cases reuse
  `wpx_range_loop_total`, `wpx_down_loop_total`, `wpx_up_loop_total` and
  `wpx_while_loop_total` (a body total from `K` on gives the loop total
  from `K + N` on), with the invariants of `range_gen_sim`,
  `while_gen_sim`, `foldv_gen_sim`, `foldl_gen_sim` (and `wp_push_loop`
  through `wpx_loop_total_count`). Why deferred: soundness is what the
  server's correctness rests on (a trap or a timeout falls back);
  termination only rules out spurious timeouts. It comes after
  `compile_tick`/`compile_carried` soundness, when the primitives' bridged
  proofs can supply their `pl_fuel` bounds in the same pass.
- Handoff (agent B stopped here, d7c4eb8 merged): open for a later agent:
  termination as above; the map paths of `XRange` and `XFoldR` over `YV`
  (`map_code`) after agent A's footprint work (`rfoot`) or the
  fold-to-cells plus list-to-array fallback.

### Tick and carried theorems: status
- STEP obligations (`wasm-cstep`, FOURTH holder, 2026-11-09 evening):
  item 1 DONE; a compiler check DONE (forced); item 2: the tabled suffix
  run is PROVED for any library without an insertion instance, modulo ONE
  named prefix obligation (`step_prefix_tables`, the provenance) and one
  static fact (`step_tables_arrays`); items 3 and 4 NOT done (plib has not
  landed; no budget left for item 4).
  - Item 1 (ffbd15f). `GirWasmCarriedKeepRun.lwf1x g1 b m k tk n := lwf1
    g1 m k tk n \/ (g1 = b /\ b <= cbuf m k /\ cbuf m k < cend m k tk)`.
    suffix_bound's low-water conjunct is `lwf1x (si_top q) (N.of_nat
    (si_base q)) m k tk |rk| /\ lwf2 ...`; KeepRun's oth/tabI/keep_all_wp
    carry lwf1x; `wrk` carries `(flag 0 -> lwf1)`; move_scan_wp takes
    lwf1x and gets lwf1 back in the two flag-0 cases (move: the fit test
    `cap*rs <= b - d` with d >= g1 = b contradicts a nonempty capacity;
    rows below g1: cbuf < g1 = b <= cbuf). step_gst_sound, step_sound,
    step_tick_sound, step_gst_sound_proved: statements unchanged.
  - Compiler check (5d8d1c0, GirWasm.v; minimal; forced by the proof).
    `cstep`'s existing `if` now also requires `forallb tab_type_ok
    (combine (skipn |outs| ts) sts)` (exactly cload's check) and `forallb
    row_size_ok sts` (`msize (YT (map ty_gty tys)) < 2^32`). Why: the
    theorem claims the next tables are `ctab` at `tab_ty tys`; tabs_out
    writes the header from whatever array the program computed, and GIR
    values are untyped, so an array of another element type (nonempty)
    would make the claim false; and suffix_bound's `msize < 2^32` is not
    derivable for an empty table of an absurd schema. Programs whose table
    types mismatch now fall back (a state relation with NO next rule and
    no copy rule compiles `PArr [XNil]`, type `YA YBot` at a library that
    has that instance: it now falls back; none of the suite's programs
    hit it as far as the runtime tests show). cstep_split_code returns
    both checks (new conjuncts before `fn = ...`); cstep_body_prefix,
    cstep_main_length, step_generated_plan's pattern updated. Extraction
    regenerated (oc_core.ml/mli: tab_type_ok moved, row_size_ok new).
    Runtime: `dune build` and `OL_GEN=check dune test` pass; the
    gen_server Wasm in-place runs still go through generated code.
  - Item 2 (theories/GirWasmCarriedSuffixTab.v, registered in
    _CoqProject after GirWasmCarriedProvedSuffix.v). Section `TabSuffix`
    over `L`, `library_values`, `library_footprints` and three NAMED
    hypotheses:
    * `insertion_none : no_insertion L` (`forall ts ats, pl_inst L
      (PInsRows ts) ats = None`) -- INSTANCE fact; supplied by proved_lib
      (`proved_lib_no_insertion`, by reflexivity) and by proved_lib_st if
      it adds no PInsRows instance. With it, `pinsrows_frame L` and
      `pinsrows_frameF L` hold vacuously (`ins_frame_none`,
      `ins_frameF_none`), so step_gst_sound_L has no insertion premise.
    * `step_tables_arrays : forall q p, step_pre L q -> plan_static L q p
      -> forallb isYA (cp_tgs p) = true` -- STATIC: every next table is an
      array (not a carried YRef). Supplied by genh's structure (each
      non-copy next table is `XGlob gN` with gN's definition
      `cg_head = XPrim PArr [merge chain]`; needs the invariant `gs_ng s =
      n + k + length (gs_defs s)` through cg_strata/cgh_next, ~100 lines)
      plus the library's PArr instances returning `YA _` (an instance
      fact: `pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te`).
      NOT proved yet for proved_lib_st.
    * `step_prefix_tables` -- the PREFIX PROVENANCE, stated at the
      prefix's end with exactly prefix_ready's data (G, vs, ws, hp, s) as
      `prefix_tables q p G vs ws s hp`: for each table k (`tab_arr`: the
      k-th table expr is `XGlob i`, `Gs[i] = (YA (tab_ty tk), lk)`, locals
      lk/lk+1 = (pt, ct), `G[i] = v`): (a) `si_hp q <= pt` and `cap_hi tk
      pt ct <= hp` (allocated during the step: `mergev_call_origin`-style
      freshness of the PArr/merge result at the call's hp); (b) for k' <> k
      the arrays are apart and table k''s value has `fsY [pt, cap_hi)` (no
      cell or string payload of another table inside array k); (c)
      `arr_payloads_out`: table k's own rows' string payloads avoid
      [pt, cap_hi); (d) the outputs `fsYs [pt, cap_hi) (cp_ts p) ws vs`.
      This is NOT an instance contract: it is what the predecessor called
      "allocation-order freshness + the payload-only footprint simulation"
      of the prefix. It is true of the real code (string payloads are
      never inside an array's row cells) but needs execution provenance.
    THEOREMS (all in the file):
    * `step_suffix_save_tab`: EXACTLY the statement of GirWasmCarriedStep's
      Section hypothesis `step_suffix_save` with `L`. Proof: the run of
      `cc ++ mk ++ [kr; kf] ++ epi ++ te` (tables' words via `globs_wp`;
      the record via `mk_record_wf`, a generalisation of LoadClose's
      mk_record_words to any field whose stored words do not depend on
      memory (`fb_indep`: all but YT/YRaw; outputs are YL/YV, tables YA);
      the outputs' code run (1 + |tables|) times on the same state with
      region pairs (headers, gap) and (headers, array k), conjoined with
      `wp_forall_cond`; `tabs_out_wp`), then suffix_ready (ir_step,
      erasure of flat rows `arr_erase`, saved_outputs carried across the
      header stores by `out_atF_union_write`, ctab) and every suffix_bound
      conjunct (capacities above the base, apart, ownF via `tab_final` =
      LoadOwn.load_array_headerF + `tab_final_payloads`, lwf1x via
      `lwf1_of_gap` or the no-gap alternative, lwf2 vacuous for arrays,
      outsF with one value list per output via `unrows_inj`, dataF).
    * `step_gst_sound_L := step_gst_sound L library_values
      library_footprints (ins_frame_none ..) (ins_frameF_none ..)
      step_suffix_save_tab`. Print Assumptions inside the Section: L,
      library_values, library_footprints, insertion_none,
      step_tables_arrays, step_prefix_tables. After End: Closed under the
      global context.
    * Sanity at proved_lib (no table): `proved_lib_no_insertion`,
      `proved_tables_arrays`, `proved_prefix_tables` (vacuous via
      proved_step_stateless), `step_gst_sound_proved_tab :=
      step_gst_sound_L proved_lib ...` -- Closed (a second closed route
      for the state-free programs; the stateless route is kept).
    Reusable lemmas: plan_tables_checked, tab_type_ok_nth, row_size_nth,
    cexp_ins_bot, tables_globs, prologue_frame, prefix_frame_tab (general
    L: local 0, globals' tail, hp >= si_hp at the prefix end),
    store_fields_wf, mk_record_wf, wfields_app, offsets_app, wfields_rY,
    wfields_rmem, fsYs_split, wp_forall_and/wp_forall_cond, unrows_inj,
    outs_code_offs, out_ok_fb, fsY_ya_rows, flat_row_erase, arr_erase,
    lwf1_of_gap, tab_final, tab_final_payloads, gevals_globs.
  - Item 3 NOT done: wasm-plib had not landed on wasm-backend (its
    WasmLib.v/WasmLibStFoot.v are uncommitted in its worktree). To
    instantiate at proved_lib_st one needs: `proved_lib_st_ok`,
    `proved_lib_st_okF` (lib_ok/lib_okF), `no_insertion proved_lib_st`
    (should be `reflexivity` if it has no PInsRows case), then
    `step_tables_arrays` (genh structure lemma + "PArr instances return
    YA") and `step_prefix_tables` (the provenance). The two last ones are
    NOT plib theorems; they are the remaining proof work. The vm_compute
    check that todo/report steps compile under proved_lib_st must now
    also pass the new cstep check (tab_type_ok/row_size_ok).
  - Item 4 NOT started (plan unchanged from the third holder: restrict
    the Section's library hypotheses to non-insertion instances, a
    syntactic no-insertion fact for genh's defs/es, mixed_pinsrows_frame,
    pins_pre's provenance). Note for it: tables of an insertion are YRef;
    `lwf2` then needs the low-water word <= count, which counts_pro sets
    at the step's start (`mark_counts_lowwater`) and pins_post keeps.
  - Next step for `step_prefix_tables` (the plan I would follow): (1)
    split `carried_prefix_sim` per definition: defs = pre ++ nexts where
    each next table def is `XPrim PArr [m]` (genh); run `pre` with
    cdefs_sim/cdefs_fc as now; for a next def run `m` with sime/simF and
    the PArr call with an instance freshness contract (result at the
    call's hp, rows byte copies of the argument's elements: as
    WasmOrigin.mergev_call_origin / LoadCopy.arr_list_normal_origin);
    (2) for the region of array k, every later def and every output that
    does not read global gN_k avoids it by the existing simF applied to
    an environment where gN_k's entry is replaced by `(YU, lk)`/GU: needs
    an "irrelevant global" lemma for cexp and geval (induction over ge;
    cexp uses Gs only at XGlob, XGLet appends); (3) adds_k/dels_k read
    gN_k only through `PToList`: a dedicated proof with the PToList
    contract (vector view at the array's (ptr, count), no allocation) and
    PMinusRows' origin contract (fresh vector, rows copied from the two
    inputs: payloads inherit (c) and the old table's payloads below g1).
  - Pitfalls: `destruct (seq ..)` in wp_forall_* lemmas: `auto` closes
    the conjunction case (an extra `split` errors "No such goal"); Gir
    and Static both define all_some (use Gir's); GirGen and GirProof both
    define gevals_app (use GirProof.gevals_app); fsY at YA accepts GA and
    GRef (use rows_of / fsY_ya_rows); cexps_globs gives `cx = cp_c2 p`.
- STEP obligations (`wasm-cstep`, third holder), FINAL: **the carried step
  theorem is closed for proved_lib, but proved_lib only compiles
  state-free steps.**
  - `GirWasmCarriedProvedSuffix.step_gst_sound_proved :=
    step_gst_sound_proved_library proved_step_suffix_save` has no premise;
    `Print Assumptions step_gst_sound_proved`: Closed under the global
    context. `proved_step_suffix_save` has exactly the statement of the
    Section hypothesis `step_suffix_save` with L := proved_lib (Closed).
    Inside GirWasmCarriedStep's Section, `step_gst_sound` still lists the
    generic premises step_suffix_save, library_values, library_footprints,
    insertion_frame, insertion_footprints, L (no keep obligation is left).
  - The theorem, in words: for every step input q with `step_pre
    proved_lib q` (the program passes genh_checked to codec gc; the
    proved-library carried module exports the step; memory and globals
    satisfy carried_ready for the carried rows: cinv_owned, self-payload
    separation, capacities apart from the static data; flat schemas; the
    inputs' image encoded at base inside the arena with global 1 <= base;
    the rows represent a database that, with some inputs, gives the
    facts) and every GirServer state c (gst_ok, mode (gc, KH), tables =
    the tagged rows, same fuel/program/facts), a normal return (s, st) of
    invoking the step export on base gives (1) step_result: ir_step on
    the facts and rows yields row results rd and the next tables, st =
    [h], carried_ready holds again for the next rows in s, and the host's
    decode of the header at h is exactly rd (or the decoder's refusal when
    wc_oks fails); and (2) gst_tick c own inputs = Some (sp, outputs) with
    gst_ok (gp_new sp), step_ok (gp_step sp), and the reference `tick` of
    the program maps the database and inputs to the new database and those
    outputs.
  - Caveat (closed lemma `GirWasmCarriedProvedStep.proved_step_stateless`):
    step_pre proved_lib q forces si_sts q = []. Every state relation's
    `encs` entry in genh's step reads its carried table with `PToList`,
    which proved_inst lacks; cg_head's `PArr [XNil]` (YL YBot) and
    `PMergeRows [XNil; _]` lack instances too. So the closed theorem
    covers programs without state relations only. The suffix proof uses
    this (no table: the suffix is the outputs' record and rows_epi only).
  - WHEN `wasm-plib` LANDS (it adds proved PToList on YA/YRef, PArr [YL
    YBot] and PMergeRows/PMinusRows [YL YBot; YV _] to proved_inst): the
    stateless route stops being true, and GirWasmCarriedProvedStep will
    NOT COMPILE (cprim_toList_none's `reflexivity` on the YRef/YA cases,
    hence cexp_state_enc_none, proved_step_stateless, and everything in
    GirWasmCarriedProvedSuffix that uses them: proved_prefix_frame's empty
    prologue, proved_step_suffix_save, step_gst_sound_proved). The merger
    must then either retire the two files' stateless route or replace it
    with the tabled proof (plan (b) below). What survives unchanged and is
    reusable: genh_encs, cdefs_nth, the input local-0 lemmas, rows_epi_inv,
    the scratch-local bookkeeping, GirWasmFootOutCode (outputs with
    footprints), and the whole outputs/record part of the suffix proof
    (the tables add cexps of XGlobs, tabs_out and the bound's table
    conjuncts). The instantiation must re-check: proved_lib_ok /
    proved_lib_okF with the new instances (wasm-plib provides them), and
    that the table expressions compile to YA (the generator's
    `PArr [cg_merge ...]`), which they then do.
  - Pieces: GirWasmCarriedProvedStep (genh_encs, cdefs_nth,
    cexp_state_enc_none, proved_step_stateless); GirWasmFootOutCode
    (outvF_wp, outlF_wp, outs_codeF_wp: the epilogue's output code keeps
    oinvF, footprints of two regions; they also return the locals' types
    and frame); GirWasmCarriedProvedSuffix (encoded_input_local0_wp,
    proved_prefix_frame: local 0, the globals' tail and hp >= si_hp at
    the prefix end; rows_epi_inv, proved_step_suffix_save,
    step_gst_sound_proved).
  - Item (4) (in-place insertion, `proved_lib_ins`) NOT done (plan below);
    until wasm-plib lands it would not help: with only f_insrows added,
    encs' PToList still has no instance, so the step compiles only
    state-free programs and the insertion contracts are never used. Also lib_ok cannot hold for a
    library with an insertion instance (call_spec_ref_length), so the
    Section's `library_values`/`library_footprints` must first be
    restricted to non-insertion instances (sime_f_all, cexp sims).
    Plan, in order: (a) the proved instances genh's step uses (PToList,
    PArr of YL YBot, merges of the typed nil) — being done on `wasm-plib`;
    re-run the vm_compute probe (cexp proved_lib on `PArr [XNil]`,
    `PMergeRows [XNil; PSortRows ...]`, encs' state entry) to confirm they
    compile; also check that cg_strata's heads (PArr of a merge chain
    whose base is `PToList [XGlob T]`) compile; (b)
    then proved_step_stateless no longer holds and step_suffix_save
    needs the general (tabled) proof: tables are fresh arrays (PArr of a
    merge chain: mergev_call_origin gives the result at the call's hp),
    so the boundary's capacities are pairwise apart and above base
    (allocation order, as load_fresh_intervals_separate), every other
    value and every payload avoids each array (a footprint simulation
    with the table's own global exempted for row copies: payload-only
    footprint), and lwf1 (see the FINDING below; weaken it in
    suffix_bound and make wrk's lwf1 conditional on flag 0); (c) for the
    insertion path: `proved_lib_ins` = proved_lib with
    `PInsRows _, [YRef (YT ts); (YL _ | YV _) as tl] => Some (YRef (YT
    ts), f_insrows tl ts)` first (mixed_lib's case). lib_ok cannot hold
    for it (call_spec_ref_length), and okA does not exclude PInsRows, so
    state the Section's library hypotheses for non-insertion instances
    only (`forall p ats rt f, (forall ts, p <> PInsRows ts) -> pl_inst L p
    ats = Some (rt, f) -> inst_ok ...`, same for inst_okF) and add a
    syntactic `no_ins` to the defs/es (genh puts PInsRows only in the
    main's table part: a GirWasmCarriedStepObl-style genh lemma), so the
    prefix sims (sime_f_all) only meet non-insertion instances; the
    suffix's insertion calls use pinsrows_frame/pinsrows_frameF
    (mixed_pinsrows_frame/F from the primitives piece), and step_suffix_
    save then needs pins_pre's fsY2 for the inserted list (provenance of
    cg_merge's output cells: a payload-only footprint, as the first
    holder described) plus the tabled boundary of (b).
- STEP obligations (`wasm-cstep`, third holder), ownership checkpoint:
  **CLOSED `step_keep_ownership`** (Lemma with the identical statement in
  GirWasmCarriedStep's Section). `Print Assumptions step_gst_sound` inside
  the Section: step_suffix_save, library_values, library_footprints,
  insertion_frame, insertion_footprints, L. After End: Closed under the
  global context. `step_gst_sound_proved_library` now takes ONE argument
  (step_suffix_save).
  - KeepTrack: `ownF st lo` (start cursor st: tabF's third footprint is
    now (g1, st)); trk keeps (st, lo) existential; own_patch/own_move need
    st <= d; `trk_ctabF`.
  - KeepRun: `plc`/`capF` (a capacity inside its initial one, in a gap
    block, or empty), `finX j u e m` (unreached tables have no footprint
    in the gap; finished ones have placed capacities; pairwise among
    finished: footprints out of each other's capacity, capacities apart),
    carried in oth/tabI; `finX_step`, `finX_finish`, `plc_apart`,
    `ownF_begin`. New Section hypothesis `CapD0` (boundary capacities
    pairwise apart). keep_results returns ins_payloads_out, capF and the
    pairwise facts (at hp and, flag 0, at the kept cursor).
  - suffix_bound gained ONE conjunct (internal interface between this
    holder's two obligations; the composed theorem is unchanged): the
    next tables' capacities are pairwise apart.
  - FINDING (lwf1 when si_top = base): suffix_bound's lwf1 is derivable
    from the gap footprint only when the gap [si_top, base) is nonempty
    (a payload avoiding a nonempty gap and starting below it ends below
    it). With si_top = base nothing excludes a payload straddling global
    1 except provenance. The keep only needs lwf1 while the flag is 0, and
    a table >= global 1 with nonempty capacity cannot move into an empty
    gap (its move sets the flag), so the fix is to weaken lwf1 in
    suffix_bound to `lwf1 \/ (si_top = base /\ base <= cbuf /\ cbuf <
    cend)` and make wrk's lwf1 conditional on flag 0 (not done yet).
  - FINDING (proved_lib cannot compile a stateful step): genh's step
    defs start with `encs`; a state relation's encs entry is `XMatchL
    (XGlob i) (XGlob c) (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList
    [XGlob c]; enc_rows i ts]])`, and proved_inst has NO PToList
    instance (the table global c is a YRef/YA, never YBot), so cdefs
    fails. Likewise cg_head's `PArr [XNil]` (YL YBot: arr_list_ready
    YBot is false) and `PMergeRows [XNil; _]` (no [YL YBot; YV]
    instance) never compile under proved_lib (checked by vm_compute).
    Hence `step_pre proved_lib q` forces si_sts q = [] (|sts| = |rows| =
    |states_of prog| = |gk_states|), and any closure of
    step_gst_sound_proved_library covers only state-free programs. To
    make the proved carried kind meaningful, proved_lib needs a PToList
    instance and merge/array instances accepting the generator's typed
    nil (or the generator must emit a typed empty vector).
- STEP obligations (`wasm-cstep`, second holder), keep checkpoint:
  **CLOSED `step_keep_values`, `step_keep_outputs`, `step_retained_bound`**
  (Lemmas with the identical statements, inside GirWasmCarriedStep's
  Section). FROZEN-STATEMENT CHANGE 2: `step_suffix_save`'s postcondition
  is strengthened to `suffix_ready ... s' /\ suffix_bound q p rd rows h hp s'`.
  - `suffix_bound` (GirWasmCarriedStep.v): local 0 = V32 base; the seven
    keep scratch locals hold i32s and are not local 0; base <= hp; per
    next table: msize < 2^32, capacity below global 1 or at/above base,
    capacity outside the headers; `ownF` (ctabF against the headers, the
    gap [si_top, base), every OTHER table's capacity, plus
    ins_payloads_out); `lwf1` (a payload starting below global 1 ends
    there) and `lwf2` (non-array table: low-water word <= count, rows
    below it start below global 1); `outsF` (each output's descriptor and
    rows outside the headers, the gap and every capacity); `dataF` (static
    data intact below global 1, at/above heap_base, outside every
    capacity). All true of the real code; NOTE msize < 2^32 is only
    derivable for tables with capacity > 0 (a zero-capacity table of an
    absurd 2^29-column schema would violate it: a compile-time arity check
    or a weaker move lemma would remove it). The scratch-local facts are
    static (plan_code's fresh_vt chain) and could be proved instead.
  - `suffix_bound_at` (the strong suffix theorem): wp of cp_ip ++
    cp_prefix ++ cp_suffix from the entry (step_input_wp, step_prefix_wp,
    step_suffix_save) and `suffix_reached` pin the boundary at the keep's
    start; suffix_ready fixes rd/tabs/rows/hp/h.
  - `step_keep_facts`: `GirWasmCarriedKeepRun.keep_all_wp` runs the exact
    cp_keep code from the boundary; `keep_results` reads: every table's
    ctabF at hp, at the kept cursor when kf = 0 (via `ctabF_lim`), outsF,
    dataF. The three obligations follow directly.
  - New closed files: GirWasmFootUnion3 (a third footprint across a write
    in two regions), GirWasmCarriedRowPatch (footprints to smaller
    regions/limits; a table across keep_str's relocation of one string
    field: ctabF_patch; ctabF_lim), GirWasmCarriedKeepMem (moved_ctabF_gen;
    tabF/outF/dataF and their preservation), GirWasmCarriedKeepTrack
    (trk/ownF; own_patch/own_move/own_reset for the worked table),
    GirWasmCarriedKeepRun (oth/wrk invariants; str_step, fields_step,
    scan_wp, keep_tab_any_wp, move_scan_wp, table_wp, keep_tabs_wp,
    keep_all_wp, keep_results). Structure: every keep write touches at
    most two regions among {headers, free gap above the worked table's
    start cursor, the worked table's initial capacity}; every tracked
    value carries a footprint for each, so union3 keeps all its facts.
  - Remaining premises of `step_gst_sound` (Print Assumptions inside the
    Section): step_suffix_save (strengthened), step_keep_ownership,
    library_values, library_footprints, insertion_frame,
    insertion_footprints, L. `step_gst_sound_proved_library` takes exactly
    two: step_suffix_save, step_keep_ownership. All Print Assumptions:
    Closed under the global context.
  - Next for `step_keep_ownership`: keep_results already gives
    ins_payloads_out (ownF tracks it with the current header) and the
    data part of caps_apart (dataF keeps data outside every initial
    capacity; moved capacities lie in the gap above global 1). Missing:
    per table, record whether it moved (capacity = its initial one, or a
    block [st, lo) of the gap, st = cursor when it started, lo = when it
    finished) and use tabF's third footprint (g1, st) (now the trivial
    (g1, g1)) so later tables avoid earlier blocks; then cown at the kept
    top from ctabF_lim.
  - Next for `step_suffix_save`: for proved_lib, pl_inst refuses
    PInsRows, so every next table is an XGlob of a PArr def (YA, fresh in
    the arena) and the suffix has no insertion call; the boundary facts
    need freshness of those PArr buffers and of rows_epi's output arrays
    relative to each other (allocation-order intervals, as
    load_fresh_intervals_separate did for the load).
- STEP obligations (`wasm-cstep`, second holder), FROZEN-STATEMENT CHANGE
  (coordinator decision): the carried invariant is strengthened with the
  capacities' separation from the static data.
  - `GirWasmCarriedStep.caps_apart M sts m`: for every table j and every
    data segment d of the module, every byte of d lies outside
    [cbuf m j, cend m j tys). `carried_ready M sts rows g m` is now
    `cinv_owned /\ (self payloads) /\ caps_apart M sts (mem_bytes m)`
    (third conjunct new). So `step_pre` assumes it and `step_result`
    (hence step_sound/step_tick_sound/step_gst_sound) concludes it.
  - The obligation `step_keep_ownership` gains the matching conjunct
    `caps_apart (si_module q) (si_sts q) (mem_bytes (s_mem s'))` (the
    step must restore it for the next call). No other obligation changed.
  - Load re-established: `load_ready_certificate` takes one new premise,
    every data segment ends at or below the load's arena base hp0
    (`load_genh_ready` derives it from load_pre's data_ok at li_hp);
    `load_caps_apart` proves the conjunct from load_copies' `hp0 <= p j`
    and load_headers. `load_genh_ready_proved` stays closed (no premise).
  - `GirWasmCarriedDataNeed`: the countermodel now states the OLD
    invariant explicitly (`carried_ready_old`), and `dneed_not_apart` /
    `dneed_not_ready` (closed) show the strengthened invariant excludes it.
- STEP obligations (`wasm-cstep`), keep-control checkpoint:
  - **CLOSED `step_keep_control`**: its Section Hypothesis in
    `GirWasmCarriedStep.v` is now a Lemma with the identical statement.
    New file `GirWasmCarriedKeepCtl.v` (imported by GirWasmCarriedStep):
    a syntactic class `kci`/`kcs` (mutual inductive: no call, global
    write, memory growth or return; branches below their nesting; local
    writes only to a scratch list, the cursor kd only right after an i32
    binop). `kc_sound`/`kc_exec`: at ANY fuel, a normal or branching end
    keeps globals, memory pages, local types and every non-scratch local,
    and leaves kd an in-range i32 (no escaping branch/return).
    `keep_tabs_kc` puts every `keep_tabs` in the class, `kc_if_wp` runs
    an arity-0 if, `keep_control_wp` executes the exact cp_keep code, and
    `keep_locals_nodup` derives distinct kp..kq,kf,kh from plan_code's
    fresh_vt/rows_epi equations. It uses no suffix history, value or
    layout fact. All Print Assumptions: Closed under the global context.
  - `Print Assumptions step_gst_sound` inside the Section now lists:
    step_suffix_save, step_retained_bound, step_keep_values,
    step_keep_ownership, step_keep_outputs, library_values,
    library_footprints, insertion_frame, insertion_footprints, L
    (step_keep_control is gone). The theorem stays CONDITIONAL.
  - **FINDING (needs a frozen-statement decision):** the static-data
    conjunct of `step_retained_bound` does not follow from `step_pre` and
    the four library/insertion contracts. `GirWasmCarriedDataNeed.v`,
    `carried_ready_need_data_apart` (Closed): a carried_ready state whose
    one table's spare capacity overlaps the static data at heap_base meets
    pins_pre, and has a successor meeting pins_post, pins_foot_post and
    ins_payloads_out (an insertion of no rows that scribbles in its spare
    capacity), after which NO top satisfies data_ok. carried_ready (cown)
    never separates capacities from wm_data. Proposed fix: add to cown
    (or carried_ready) that every table's [cbuf, cend) is disjoint from
    every wm_data segment; restore it in step (in-place insertion keeps
    the capacity; grown buffers and new arrays are above the arena base;
    moved buffers go into the gap above global 1; all past the data) and
    establish it at load (tables are built in the arena above the data).
  - Why the other five still resist (all need the execution history;
    suffix_ready is too weak by design): (1) `step_suffix_save`: every
    PInsRows call needs pins_pre, whose fsY2 must keep the inserted list
    away from table j's header AND its capacity [cbuf j, cend j). The
    prefix footprint simulation only yields intervals the whole input
    environment avoids, and table j's own global reads its buffer, so
    fenv for [cbuf j, cend j) cannot even be initialized. Needed:
    provenance that the inserted list (def global gs_ng from cg_merge) is
    fresh cells whose rows' string payloads avoid that capacity (old rows'
    payloads do, by ins_payloads_out); either a payload-only footprint
    predicate with its own simulation (row copies drop the buffer) or a
    GIR-level freshness lemma for cg_merge outputs plus a per-interval
    simulation with table j's global exempted for copying primitives. (2)
    the four keep obligations need a STRONG suffix invariant at the keep
    boundary, which only a strong suffix theorem (wp of cp_ip ++ cp_prefix
    ++ cp_suffix from the entry; suffix_reached then fixes s because seq
    is a function) can give: local 0 = V32 base; per table header in
    bounds, count <= cap, ptr < global 1 or ptr >= base, low-water word <=
    count with every string payload of rows below it under global 1;
    ctabF of the NEXT rows against the headers and against the gap;
    each table's representation outside every other table's scanned row
    region (and capacity, for ownership); each output's out_atF outside
    every scanned region (keep_tab_outputs_sound's premise); static data
    intact (needs the fix above); next-state cown pieces and
    ins_payloads_out for fresh arrays and grown buffers. Then a
    multi-table keep theorem lifts move_tab_values_wp,
    keep_tab_outputs_sound, keep_str_value_wp and keep_str_retained_wp
    over keep_tabs (per-table state functions move_tab_state /
    keep_row_state exist; the cross-table footprint bookkeeping does not).
  - Merged wasm-backend 9579612 (load obligations closed, conflict
    markers of af853b4 resolved there; both sides kept here too).
  - Validation: single-file checks with container `timeout 1200` through
    the shared lock; whole tree built through the lock. No Admitted,
    Axiom or Parameter; WasmSub.v, GirWasm.v and GirWasmCarriedLoadObl.v
    unchanged. No runtime tests or benchmarks (proof-only change).
- Carried LOAD obligations CLOSED for proved_lib (`wasm-cload`, 2026-11-09):
  - New file `theories/GirWasmCarriedLoadClose.v` (registered after
    `GirWasmCarriedLoadObl.v`). `load_copy_provenance_proved` and
    `load_buffer_separation_proved` have EXACTLY the statements of the two
    Section hypotheses of `GirWasmCarriedLoadReady.load_genh_ready`, with
    `L := proved_lib` (`load_pre proved_lib q -> load_trace q F s st rows top
    m3 p c -> load_copies ...` / `load_buffers_separate ...`).
    `load_genh_ready_proved := load_genh_ready proved_lib proved_lib_ok
    proved_lib_okF load_copy_provenance_proved load_buffer_separation_proved`:
    the executable load establishes `carried_ready` and `loaded_strings`
    with NO remaining premise; Print Assumptions: `Closed under the global
    context`. Every new lemma prints the same.
  - Why only proved_lib: for an arbitrary library the two hypotheses are
    not consequences of lib_ok/lib_okF (a list-PArr instance may copy
    string payloads, so no byte origin in the host image). The generic
    Section keeps them as premises; the concrete instantiation discharges
    them. No Hypothesis was weakened or restated; load_pre/load_trace,
    GirWasm.v, WasmSub.v and every existing proof file are unchanged.
  - Proof route (all in the new file): `load_defs_run` executes the
    generated `cdefs` of `XPrim PArr [enc_rows j tys]` definitions in run
    style (`load_enc_array_normal` per definition, `set_vars` into fresh
    locals) and keeps, per table, the descriptor locals, a `load_slot`
    certificate (fresh start >= the definition's start top, extent <= the
    current top, rflat, elems RowOrigin.good against the host snapshot,
    Forall2 row_enc of the host facts), framed across later definitions,
    plus the chronological order `ptr i + msize*cnt i <= ptr j` (i < j).
    `load_main_run` executes `XTup (map XGlob ...)`: `set_all_ids`,
    `store_fields_words`, `mk_record_words` give the record's stored WORDS
    (not only its values), so each field holds exactly the descriptor
    pair. `load_exec_proved` is load_sound_boundary's wp chain specialised
    to proved_lib and the genh load shape: the value-level sims only rule
    out escaping branches (`wp_with_run` pairs them with the actual run),
    then tabs_out_wp's tabs_eff transports the record words into the
    headers. `load_prog_rows`/`enc_def_enc` give the GIR rows of
    `genc_load` as Forall2 row_enc of the same host facts, and
    `row_enc_rows_unique` identifies them with the executed rows.
    `load_trace_descriptors` matches the trace's arbitrary p/c/m3 with the
    actual ones through the headers (load_headers) and agree_out.
  - Shrinking assumption lists: inside its Section, `load_genh_ready` still
    lists `load_copy_provenance`, `load_buffer_separation`,
    `load_library_values`, `load_library_footprints`, `L`;
    `load_genh_ready_proved` lists NOTHING (all five supplied). Inside its
    Section `step_gst_sound` lists `step_suffix_save`, `step_keep_control`,
    `step_keep_values`, `step_keep_outputs`, `step_retained_bound`,
    `step_keep_ownership`, `library_values`, `library_footprints`,
    `insertion_frame`, `insertion_footprints`, `L`; for proved_lib
    (`step_gst_sound_proved_library`) the four library/insertion contracts
    are supplied, so the remaining premises are exactly the SIX step
    obligations (owned by the sibling STEP run). The two load obligations
    are no longer open for proved_lib. Audit run after the final build
    (scratch file importing LoadReady/Step/LoadObl/LoadClose): exported
    `load_genh_ready`, `load_genh_ready_proved`, `step_gst_sound`,
    `step_gst_sound_proved_library` all print `Closed under the global
    context`; only `load_genh_ready_proved` has no generalized premise, and
    `step_gst_sound_proved_library`'s type still takes the six step
    obligations as arguments (suffix_save, keep_control, keep_values,
    keep_outputs, retained_bound, keep_ownership, in that order).
  - Commits: `618faa2` (resolved the merge markers committed in
    `_CoqProject` and this file at `af853b4`; both sides kept),
    `3613f12`/`8b254b6` (execution lemmas), `e8564d6` (obligation 1),
    `f082ac1` (obligation 2 and `load_genh_ready_proved`). Each obligation
    commit followed a whole-tree build through the shared lock (exit 0,
    every `.vo` present); wasm-backend was already merged. No runtime
    tests or benchmarks (proof-only). No other agent's file was touched;
    nothing they own broke.
  - Pitfalls met: `WasmSub.seq` shadows `List.seq` (write `List.seq`);
    `WasmCodec.le_bytes` shadows `WasmSub.le_bytes`; `wrap_small` resolves
    to WasmPrims' (use `GirWasmAlloc.wrap_small`); `cl_Forall2_nth` yields
    beta-redexes (`cbv beta in`); `injection` on a concrete `proved_lib`
    compile equation computes `inst_base` (state the equation explicitly);
    the final state carries `with_globals` (cbn it before `set`).
- Carried LOAD obligations, FINAL compiler/call checkpoint
  (`codex-wasm-carried`, successor to round 9):
  - **Exact requested status:** load_copy_provenance OPEN;
    load_buffer_separation OPEN. Neither Hypothesis was replaced. The
    stronger load_genh_ready specialization is NOT yet unconditional.
    No new Section premise, load_pre/load_trace strengthening, or weakened
    obligation statement was used. Backend defaults remain opt-in.
  - All new proofs are in `GirWasmCarriedLoadObl.v`. CLOSED executable
    bridge: `load_enc_array_normal`. Given the successful proved_lib
    compilation of `XPrim PArr [enc_rows i tys]`, its actual normal seq,
    mod_ok/ext/types/arena, and a bounded header-safe host source array
    whose ptr/count are in the input global's locals, it proves:
    tys = input schema, rt = YA (tab_ty tys), and exists call_top hp' ptr
    cnt with hp <= call_top <= Z.to_N ptr, full count-sized extent <= hp',
    grown, exact result stack, rflat array, and elems RowOrigin.good in
    the ORIGINAL host snapshot. It derives arr_list_ready and the actual
    f_arr_list function lookup from the successful proved_lib compilation.
    `load_rows_array_normal` is the same execution bridge with an explicit
    concrete call; `load_arr_list_call` derives its semantic cells premise
    from the origin invariant via load_cells_origin_values.
  - CLOSED static/setup bridge: `load_rows_compile` gives the exact
    enc_rows compiler equation; `load_rows_compile_inv` also recovers the
    matching input schema, output YL type, code, and final compiler state.
    `load_rows_compile_mismatch` proves failure for unequal schemas.
    `load_rows_code_origin_wp` executes descriptor setup, nil setup, and
    the loop from the preceding checkpoint. `load_raw_array_sources`
    converts a host YRaw array to tuple sources at the SAME addresses,
    retaining Forall2 row_enc facts and length. `load_raw_tuple_size`
    proves their strides equal for every schema, not just flat schemas.
    Further closed helpers: load_join_self, load_cell_origin_value,
    load_cells_origin_values. Every named theorem/lemma in the new file
    has Print Assumptions output `Closed under the global context`.
  - Remaining integration, in order: (1) strengthen the generated cdefs
    execution to retain each array descriptor, rows, host origins, and
    its chronological call_top/hp'; load_enc_array_normal now supplies
    these facts for each actual expression; preserve older arrays with
    load_array_copy_frame. (2) Carry descriptor identity through the
    generated XTup of XGlobs, mk_record/store_fields, and tabs_out. Their
    existing value-only posts do not identify array pointers. (3) Recover
    the exact load_trace m3/p/c via its header equations and agree_out;
    preserve bytes outside the headers. (4) Apply
    load_fresh_intervals_separate to the retained chronological bounds,
    then discharge the TWO original load obligations and instantiate
    load_genh_ready with them. Per-expression freshness is not yet a
    proof of pairwise separation at the final load boundary.
  - Concrete library audit: load_genh_sound_proved,
    load_sound_foot_proved, load_sound_boundary_proved,
    load_genh_boundary_proved, dump_sound_proved each prints exactly
    `Closed under the global context`, with library contracts supplied.
    These are ordinary load/boundary/dump correctness, not the still-open
    recurrent load-ready theorem. proved_inst refuses PInsRows; the new
    proved_pinsrows_frame/F are explicitly vacuous. The seven remaining
    arguments of step_gst_sound_proved_library are step_generated_plan,
    step_suffix_save, step_keep_control, step_keep_values,
    step_keep_outputs, step_retained_bound, step_keep_ownership.
  - Validation: all targeted checks used container timeout 1200 and the
    shared Docker lock; final whole-tree build after merging wasm-backend.
    No Admitted/Axiom/Parameter added. Only the new owned proof file,
    its single _CoqProject line, and this status were changed in the run.
    No existing GirWasmCarried*.v, other agent's proof file, WasmSub.v,
    GirWasm.v, frozen statement, runtime, or default path changed. No
    runtime tests or benchmarks (proof-only work).
  - Compiler proof pitfall: cbn alone did not normalize the nested fresh
    states and body function. load_rows_compile uses explicitly scoped
    cbv beta/iota/zeta plus six type equations before reducing the final
    code. Do not unfold join recursively before using load_join_self.
- Carried LOAD obligations, cell-loop checkpoint (`codex-wasm-carried`):
  - In `GirWasmCarriedLoadObl.v`, `load_cell_origin` is precisely
    RowOrigin.good with the header-safe host rY origin, conjoined with the
    source row's COMPLETE inline extent below the current top.
  - CLOSED: `load_cells_origin_frame`; `blk_row_origin_wp` (actual tag and
    tuple payload stores retain byte origins); `mk_cell_row_origin_wp`
    (actual allocator and stores, exact new cell address = old hp);
    `mk_cell_host_cells_wp` (cons preserves the tail's cell origins).
  - CLOSED: `load_rows_loop_origin`, executing the actual reverse raw-row
    address / PRowEnc / mk_cell loop body. Given host tuple rows in a
    bounded inline array, initialized ptr/count/nil locals, ordered scratch
    locals, types, arena and host frame, it returns cells of those rows
    satisfying load_cell_origin, together with types, grown, stack, and
    the returned pointer's i32 range. Its invariant uses
    skipn (length rows - iterations) rows; the source address comes from
    the loop counter, not from semantic value equality.
    Each theorem's Print Assumptions is `Closed under the global context`.
  - STILL OPEN: the EXACT load_copy_provenance and load_buffer_separation
    premises. Next connect the loop to the successful enc_rows compiler
    equation (including scratch locals and nil setup), convert the host
    YRaw array via row_enc, compose with arr_list_host_origin, thread the
    results and chronological tops through generated cdefs, and transport
    to load_trace's m3/p/c. No new Section hypothesis or strengthened
    load_pre/load_trace was introduced; no obligation was replaced.
  - Pitfalls: concrete tab_ty reduction unfolds set_vars and store_at;
    refold the code with change before wp_app in mk_cell_row_origin_wp.
    Use explicit grown_trans's intermediate local bound. cells_mono plus
    load_origin_frame needs full source extent, not only rmem's field
    bounds. Avoid inferring byte origins from value equality.
  - Validation: container-timeout targeted check and whole-tree build
    through the lock after merging wasm-backend. Only the owned new proof
    file and this status changed in this checkpoint; no runtime/bench run.
- Carried LOAD obligations, library checkpoint (`codex-wasm-carried`):
  - All new code is in `GirWasmCarriedLoadObl.v`. The concrete
    `proved_arr_list_instance` and its inverse prove the exact f_arr_list
    selection and recover arr_list_ready from successful lookup.
  - `load_sound_boundary_proved` and `load_genh_boundary_proved` instantiate
    the execution-boundary theorems with proved_lib_ok/proved_lib_okF via
    proved_sime_f. Together with the existing `load_genh_sound_proved`,
    `load_sound_foot_proved`, and `dump_sound_proved`, their exact
    Print Assumptions output is `Closed under the global context`.
  - Confirmed: proved_inst still has NO PInsRows entry. The new
    `proved_pinsrows_frame` / `proved_pinsrows_frameF` are closed by that
    absent-instance equation, explicitly vacuous. They do not derive a
    mixed-library value contract or prove mixed insertion correctness.
    `step_gst_sound_proved_library` supplies all four library contracts;
    its seven explicit remaining premises are step_generated_plan,
    step_suffix_save, step_keep_control, step_keep_values,
    step_keep_outputs, step_retained_bound, step_keep_ownership. Its
    exported Print Assumptions is Closed, with those premises generalized.
  - The two load obligations remain OPEN at this checkpoint. No Hypothesis
    was replaced and no precondition was strengthened. The next work is
    the origin-and-full-extent invariant through actual mk_cell/enc_rows
    execution, then the chronological per-table allocation trace.
  - Validation: targeted Docker check (container timeout 1200) and whole
    Rocq tree through the shared build lock, after merging wasm-backend.
    No existing GirWasmCarried*.v, compiler, runtime, frozen statement, or
    other agent's proof file changed. No runtime tests or benchmarks.
- STEP obligations (`codex-wasm-carried2`), generated-plan checkpoint:
  - Obligation 1, `step_generated_plan`, is now a proved lemma. It derives
    `exists p, plan_static L q p` from the unchanged `step_pre L q` and
    existing `library_values`; no compiler check, new premise, or compiler
    change was needed. The semantic `crep` and `cinv` lengths align the
    generated state suffix with the supplied state schemas.
  - New owned file `GirWasmCarriedStepObl.v`: `genh_okA` and
    `genh_checked_okA` prove `okA` for all definitions and main expressions
    of generated step/load/dump programs. `cstep_split_code` exposes the
    exact prefix/suffix/keep/finish body and all scratch-local equations;
    `cstep_main_length` supplies the output split length.
    `compile_carried_step_context` proves export lookup, `mod_ok`, the
    data lower bound, and the final module's static-data-prefix witness.
    `cdefs_ext_okA`, `cexps_ext_okA`, `cload_static_growth`, `rows_epi_ext`,
    `fresh_vt_ext`, and `in_globals_plan_static` supply the remaining
    compiler-state and input-environment facts. All their assumption
    reports are `Closed under the global context` (library contracts,
    where needed, are explicit arguments).
  - Exact remaining STEP list after obligation 1: `step_suffix_save`,
    `step_keep_control`, `step_keep_values`, `step_keep_outputs`,
    `step_retained_bound`, `step_keep_ownership`. Inside the assembly,
    `Print Assumptions step_gst_sound` lists these SIX names, the existing
    four library/insertion contracts, and L. The exported theorem remains
    Closed with those premises generalized; carried correctness is still
    CONDITIONAL. The two LOAD obligations are owned by the sibling run.
  - Next: compose the actual suffix, including the insertion calls,
    record construction, rows epilogue, and tabs_out; then execute the
    keep branches and lift the existing per-string/per-table results.
    `cinv_owned_keep_all` consumes cown rather than deriving it for fresh
    arrays; `cinv_owned_grown` preserves the old rows, not next-state rows.
    Ownership of replacement arrays still needs an execution derivation.
  - Per-item continuation (2--7 are NOT discharged):
    2. `step_suffix_save`: `oinvF_saved_outputs` only converts an already
       established oinvF. `GirWasmFootOut.v` provides its empty/snoc/frame
       rules but no executable `outs_code_wp` footprint companion; the
       existing `GirWasmTickOut.outs_code_wp` returns oinv. Build that
       companion and compose it with the mutation-aware tail and
       `tabs_out_wp`, deriving each `pins_pre` from the actual history.
    3. `step_keep_control`: `keep_tabs_unchanged_wp` is restricted to
       `map (fun tys => YRef (tab_ty tys)) sts`, pointers below global 1,
       and count <= low-water. Active scans and moves still need the
       full control/local initialization and cursor invariant. The Wasm
       `set_val` operation checks types, so a generic local-type/frame
       lemma is a possible alternative; cursor nonnegativity and absence
       of escaping branches still need proof.
    4. `step_keep_values`: lift `move_tab_values_wp` and
       `keep_str_value_wp` through fields/rows/tables, preserving other
       fields' payloads and subsequent tables' headers and capacities.
    5. `step_keep_outputs`: `keep_tab_outputs_sound` requires output
       footprints against the WHOLE scanned buffer plus the gap, while
       `suffix_ready` records only headers plus gap. Recover the extra
       footprints by replaying the actual prefix/suffix history; they
       do not follow by strengthening the saved_outputs intervals.
    6. `step_retained_bound`: lift the retained-string theorem, retaining
       the descriptor-below-cursor and whole-old-payload-below-global-1
       facts, then transport static data and capacities to the final top.
    7. `step_keep_ownership`: derive separation for newly returned arrays
       and insertion growth, then transport cown/self-payload exclusion
       through moves and scans. Neither cited ownership lemma creates
       the required next-state ownership certificate.
  - Only existing carried file changed: `GirWasmCarriedStep.v` imports
    the new file and replaces the generated-plan Hypothesis with its
    proof. No other carried file, GirWasm.v, WasmSub.v, frozen statement,
    runtime, or opt-in default changed. Targeted checks used the shared
    lock and container-side timeout 1200. Merged `wasm-backend` (already
    up to date at `5da87fd`), then built the WHOLE Rocq tree through the
    lock; final native exit code 0. No runtime tests or benchmarks ran.
    Stopped at this obligation-1 commit boundary; items 2--7 remain open
    exactly as listed above, with no new hypotheses or strengthened pre.
- Carried state, round 9 (`codex-wasm-carried`), load-origin checkpoint:
  - Merged `wasm-backend` at `4b6e4a2` before starting. The primitive update
    supplies `arr_list_run`, `arr_list_inst`/`arr_list_instF`, and
    `WasmInsRowsRun.mixed_pinsrows_frame`/`mixed_pinsrows_frameF`.
    **Correction to the round-9 brief:** there is NO `lib_ok alloc mixed_lib`
    or `lib_okF alloc mixed_lib` theorem in this merged tree. `WasmLib.v`
    explicitly says mixed_lib is not lib_ok; its remaining bench instances
    are unproved, and insertion requires a separate mutation contract.
    `proved_lib_ok` and `proved_lib_okF` are for **proved_lib**, which refuses
    PInsRows. `GirWasmCarriedLib.call_spec_ref_length` proves why ordinary
    call_spec cannot describe a normal insertion changing the row count.
    Merely substituting mixed_lib in step_gst_sound cannot close this gap.
  - No one of the nine named obligations is discharged at this checkpoint.
    Exact open list (unchanged): `load_copy_provenance`,
    `load_buffer_separation`, `step_generated_plan`, `step_suffix_save`,
    `step_keep_control`, `step_keep_values`, `step_keep_outputs`,
    `step_retained_bound`, `step_keep_ownership`. No new Section hypothesis
    or stronger load_pre/step_pre was introduced to hide one of these gaps.
  - New owned file `GirWasmCarriedLoadCopy.v` provides the concrete PArr
    bridge and byte-copy composition needed for obligation 1:
    - `load_raw_row_origin`: a header-safe YRaw host row and its row_enc
      equation give RowOrigin.good at the SAME address as tab_ty.
    - `store_row_origin_wp`: the actual store_at of a tuple preserves its
      host RowOrigin.good at the destination, together with the complete
      spost. It uses the byte-copy postcondition, including padding.
    - `load_origin_compose`: compose host -> list-cell -> array copies;
      the intermediate source's FULL inline extent must be below its top.
    - `load_origin_frame` and `load_array_copy_frame`: preserve row/array
      copy evidence across later same_below allocations.
    - `arr_list_normal_origin`: any actual normal ICall to f_arr_list at
      ANY fuel yields unchanged caller locals/global tail, exact result
      stack, arena/growth/frame, YA value, fresh start, count-sized extent,
      and elems RowOrigin.good. Uses step_mono and arr_list_run; no lib_ok.
    - `mixed_arr_list_instance`: arr_list_ready te = true selects exactly
      (YA te, f_arr_list te) in mixed_lib; no global mixed-library contract.
    - `arr_list_host_origin`: actual PArr call plus list-cell host origins
      and their full bounds gives fresh array origins in the HOST snapshot,
      not just in the newer list-cell memory. The cell-origin premise is
      a local execution invariant still to prove for generated enc_rows.
    - `load_fresh_intervals_separate`: per-call fresh starts and full
      extents, ordered by chronological arena tops, imply the exact
      load_buffers_separate predicate. Those tops still need extraction
      from the generated load trace; this is NOT obligation 2 discharged.
  - Exact next step: strengthen the mk_cell/enc_rows fold execution with
    `cells (fun src v => RowOrigin.good (origin := rY headers host hp0 te)
      te host hp0 current src v /\ src + msize te <= hp) current hp ptr rows`.
    `load_raw_row_origin` seeds it; `store_row_origin_wp` proves the payload
    copy; thread it through the generated load's cdefs and apply
    `arr_list_host_origin` at each actual PArr call. Preserve prior arrays
    with `load_array_copy_frame`, retain chronological arena tops, and
    transport the resulting descriptors to load_genh_boundary's m3/p/c.
    Only then replace load_copy_provenance and load_buffer_separation.
    Value/footprint simulation alone cannot supply the byte origins.
    The concrete PArr companion requires arr_list_ready (inline, nonzero,
    word-sized, below 2^31); mixed_lib can still fall back to bench_inst
    outside that gate. Do not infer readiness from successful mixed
    compilation without proving the relevant generated-layout condition.
  - Final concrete-library work additionally needs a contract for ordinary
    expressions that admits the required mixed instances while treating
    PInsRows separately; the existing unconditional lib_ok premise cannot
    be justified by the new insertion-frame theorems. Do not claim closure
    from exported Print Assumptions while the named premises are generalized.
  - Assumption audit: all nine new supporting lemmas print `Closed under
    the global context`. Rebuilt `step_gst_sound` still reports the seven
    named step obligations, `library_values`, `library_footprints`,
    `insertion_frame`, `insertion_footprints`, and L inside its Section;
    the exported theorem prints Closed because these are generalized
    premises. `load_genh_ready` still has the two named load obligations,
    its two library contracts, and L. The list has NOT shrunk this round.
  - Validation: targeted check under the shared build lock with container
    `timeout 1200`; whole Rocq tree green after merging wasm-backend.
    Changes are this handoff, `_CoqProject`, and the new owned proof file.
    No other agent's proof file, frozen statement, compiler, runtime, or
    opt-in default was edited. No runtime tests or benchmarks were run.
- Carried state, round 8 (`codex-wasm-carried`), TOP-DOWN checkpoint:
  - FINAL ROUND-8 HANDOFF (current exact open named obligations):
    load: `load_copy_provenance`, `load_buffer_separation`;
    step: `step_generated_plan`, `step_suffix_save`, `step_keep_control`,
    `step_keep_values`, `step_keep_outputs`, `step_retained_bound`,
    `step_keep_ownership`. The library premises stay parametric:
    `library_values`/`load_library_values : lib_ok alloc L`,
    `library_footprints`/`load_library_footprints : lib_okF alloc L`,
    `insertion_frame : pinsrows_frame L`, and `insertion_footprints :
    pinsrows_frameF L`. No concrete insertion or list-PArr instance was
    claimed. The complete carried theorem is STILL CONDITIONAL.
  - The top-down assembly and gst/tick composition are in commit
    `2c75eb3`; load-to-recurrent-invariant assembly in `42963c7`;
    executable input obligation discharge in `c4e41e7`.
  - Retained-bound checkpoint: `GirWasmCarriedRetain.v` closes
    `string_bound_shrink`, `keep_str_retained_value`, and
    `keep_str_retained_wp`. The last theorem executes the actual keep_str
    and returns the SAME string represented at `kept_top` read from the
    resulting cursor/fallback locals, not just at hp. It covers copies,
    skipped old strings, and insufficient-gap fallback. It requires the
    descriptor to be below the initial cursor and, when pointer < g1,
    the WHOLE old payload extent below g1. Both conditions are explicit.
    This closes the single-field shrinking sub-fact of
    `step_retained_bound`; lifting across flat rows and tables remains
    part of that existing named obligation. All three assumption reports
    are Closed under the global context. No new hypothesis was added.
  - Exact next steps within the existing obligation list: obtain the
    fresh copy trace and disjoint capacities at the m3/p/c returned by
    `load_genh_boundary` (not a value-only guessed boundary); instantiate
    `plan_static`/`plan_code` for the generated function; execute the
    mutation/output-saving suffix using the named insertion contracts;
    instantiate the existing scan rules to establish the five keep
    obligations. `suffix_reached` retains the actual history required
    to recover low-water provenance and initialized locals.
  - Pitfalls: `plan_static` has a final static-data-prefix witness used by
    `step_input_wp`; do not drop it on the grounds that mod_ok supplies
    data (mod_ok only describes functions). `carried_ready` includes
    self-payload exclusion as well as cown. `keep_str_retained_wp` requires
    whole-payload old bounds, not just an old pointer. All conditional
    theorem premises are generalized after End; exported Closed reports
    must not be reported as unconditional carried correctness.
  - Final validation: whole Rocq tree green through the shared lock after
    `git merge wasm-backend`; targeted checks used container timeout 1200.
    All new lemma/theorem assumption reports are emitted in source.
    Only four new owned proof files, `_CoqProject`, and this status changed
    during round 8. No other agent's proof file, GirWasm.v, WasmSub.v,
    frozen statement, runtime, or opt-in default was changed. No benchmarks
    or runtime tests were run for these proof-only changes.
  - Entry discharge: `GirWasmCarriedInput.encoded_input_wp` is CLOSED.
    It executes in_globals on the actual call_locals, derives the typed
    locals, exact unchanged globals/memory, and fenv for any protected
    interval ending at/below the encoded input base. `step_input_wp` is
    CLOSED and instantiates it twice for the headers and gap, using the
    actual cstep locals and the module's static-data prefix. Consequently
    `step_entry_setup` is now a LEMMA, not a Hypothesis. Its sole remaining
    premise is the narrower `step_generated_plan` (compiler equations,
    generated okA, ext/mod_ok, and static-data prefix; no execution WP or
    environment postcondition). The other six step obligations are unchanged.
    The overall entry gap is reduced, not fully discharged or renamed as
    a completed item. `encoded_input_wp` and `step_input_wp` print Closed
    under the global context without any Section obligations.
  - Load-to-step checkpoint: `GirWasmCarriedLoadReady.v` closes
    `load_ready_certificate`, assembling `load_install_certificate` and
    `load_copies_payloads` into the exact recurrent `carried_ready` plus
    `loaded_strings`. No additional self-payload hypothesis remains.
    `load_genh_ready` consumes actual `load_genh_boundary` descriptors and
    proves the initialized invariant modulo exactly `load_copy_provenance`
    and `load_buffer_separation`, plus lib_ok/lib_okF. Both obligations
    include `load_pre` and the actual invoke/boundary `load_trace`; neither
    is inferred from library value/footprint contracts. They remain OPEN:
    the arbitrary library needs a list-PArr fresh copy companion.
    Inside the Section Print Assumptions lists exactly those two names,
    the two library contracts, and L. Both exported load theorems are
    closed under the global context with these premises generalized.
  - `GirWasmCarriedStep.v` now states and proves `step_sound`,
    `step_tick_sound`, and `step_gst_sound` modulo seven precise Section
    hypotheses: `step_entry_setup`, `step_suffix_save`,
    `step_keep_control`, `step_keep_values`, `step_keep_outputs`,
    `step_retained_bound`, and `step_keep_ownership`. Each has a one-line
    derivation target above its declaration. This is conditional assembly,
    NOT closure of carried correctness or authorization to enable it.
  - `step_sound`: an encoded-input normal exported invocation returns
    `ir_step`'s relations and tables, the matching erased rows, the result
    handle and exact conditional `decode_rels`, and `carried_ready` for
    those next rows. `carried_ready` is `cinv_owned` plus the self-payload
    separation already required by `pins_pre`; it is restored, not assumed
    afresh at the next tick. The input also supplies a semantic `crep`
    witness and normalized input relations.
  - `step_prefix_wp` directly consumes `carried_prologue_prefix_wp`;
    `step_sound` uses `invoke_prefix_normal`, `keep_finish_wp`,
    `cinv_keep_top`, and `saved_outputs_decode`. `plan_code` fixes the
    actual compiler equations and scratch locals. `step_reached` and
    `suffix_reached` retain actual normal execution histories, so semantic
    values alone are never used to guess pointers or initialized locals.
  - `step_tick_sound` composes with `genh_inplace_spec`: outputs, adds,
    dels, next `crep`, KH `gtabs_ok`, and exact `tick` equation.
    `step_gst_sound` connects the actual KH branch of `gst_tick` and
    `gst_tick_spec`, including next `gst_ok` and `step_ok`.
  - Assumption audit inside the Section: exactly the seven names above,
    `library_values : lib_ok alloc L`, `library_footprints : lib_okF alloc L`,
    `insertion_frame : pinsrows_frame L`, `insertion_footprints :
    pinsrows_frameF L`, and the parameter `L`. After Section generalization
    all three `Print Assumptions` say `Closed under the global context`:
    the gaps are explicit theorem premises, not discharged obligations.
  - Next work remains in the requested order: executable load copy origins
    and separation; generated input/static instantiation; active scan
    values, retained bounds, and ownership. The mutation suffix/output
    saving obligation is now explicit rather than hidden between phases.
  - Validation: targeted Docker build with container-side timeout 1200;
    whole-tree locked build before commit. Changes only this new file,
    `_CoqProject`, and this status; no compiler/frozen/runtime/default edits.
- Carried state, round 7 (`codex-wasm-carried`), executable load boundary:
  - `GirWasmCarriedLoad.load_sound_boundary` strengthens the execution
    proof behind `load_sound_foot`; the old statements remain available
    unchanged as wrappers. A normal actual load call now exposes the
    pre-installation memory, typed result tuple, exact `tabs_eff`,
    `same_below` from the host memory, and the header installation frame.
  - `GirWasmCarriedLoadTrace.v`: `load_boundary_arrays` extracts the
    actual array descriptors when the semantic result is `map GA rows`;
    `load_genh_boundary` obtains these descriptors from an actual genh
    load call together with `genc_load`, `crep`, `cinv`, and global 1.
    `load_install_certificate` combines `load_copies_string_origin` with
    ownership restoration, returning `cinv_owned` and `loaded_strings`.
  - Item (1) is PARTIAL, not closed: the actual boundary is now exposed,
    but its `load_arrays` must still be strengthened to `load_copies`
    (fresh start plus `RowOrigin.good`) and `load_buffers_separate`.
    `lib_ok`/`lib_okF` specify semantic values and footprints, not fresh
    allocation or identical source pointers. The list-PArr implementation
    needs an explicit copy/freshness companion and enc_rows needs to
    transport the host-row origin through its list cells. Do not claim
    those obligations follow from a mere `pl_inst` equation.
  - Entry checkpoint: `GirWasmCarriedEntry.v` proves nine closed results:
    `fresh_i32s_static`, `counts_state_types`, `counts_state_frame`,
    `fenv_menv`, `counts_input_fenv`, `carried_prologue_wp`,
    `carried_prologue_prefix_wp`, `invoke_prefix_normal`, and
    `cstep_body_prefix`. The table/count prologue now establishes minv,
    both footprint environments, cinv_owned, and exact low-water marks
    from input environments before that prologue. The combined theorem
    executes that prologue followed by the definitions/tuple prefix.
    `invoke_prefix_normal` extracts an actual normal prefix boundary;
    `cstep_body_prefix` exposes that entry's compiled pieces.
  - Item (2) is PARTIAL: instantiate the input environments from encoded
    host inputs plus in_globals, prove the needed ext/mod_ok and generated
    okA facts, and plug the syntactic prefix into invoke_prefix_normal.
    The prologue no longer assumes its post-minv/fpre as a premise.
    Inputs use the YRef-free union frame; live tables are reconstructed
    from cinv_owned_counts, never passed through that frame rule.
    Targeted and whole-tree builds passed through the shared lock before
    the entry checkpoint commit. No other agent's proof file changed.
  - Active scan checkpoint: `GirWasmCarriedScanValue.v` proves nine
    closed results: `oinvF_saved_outputs`, `saved_outputs_decode`,
    `saved_outputs_frame`, `keep_str_union_frame`,
    `keep_fields_union_frame`, `keep_str_value`, `local32_setl_other`,
    `keep_tab_outputs_sound`, and `keep_str_value_wp`.
    `keep_tab_outputs_sound` executes the ACTIVE keep_tab branch with
    arbitrary flat string offsets, lo < count, all rows from lo to count,
    copies and insufficient-gap branches. It preserves saved_outputs
    and the exact decode_rels result, from a footprint excluding the
    scanned buffer [a,b) and the full gap [g1,input), with descriptor
    disjointness. It does not assume the loop's execution or its invariant
    transition: the proof instantiates keep_tab_wp's K itself.
    `keep_str_value_wp` proves the pointed string's actual value survives
    the executable keep_str, under separation of its descriptor and gap.
  - The key scan invariant is `saved_outputs`, which retains out_atF,
    list length and memory bound but deliberately drops oinvF's
    same_below hp0 assertion: patching old pointer fields invalidates
    that byte equality. `oinvF_saved_outputs` supplies the initial
    invariant. The full-buffer output footprint is an explicit premise;
    deriving it from the actual saved views is still necessary.
  - FINAL ROUND-7 HANDOFF: (1) actual load boundary/descriptors and the
    ownership+string certificate consumer DONE; executable genh load's
    fresh copy origins and separation OPEN. (2) table/count prologue and
    prologue+ordinary-prefix execution DONE; input loader, generated okA,
    and complete actual-module instantiation OPEN. (3) full active scan's
    saved decoded outputs and individual keep_str value preservation
    DONE; next-table row values, shrinking retained bound, and cown for
    all tables after keep_tabs OPEN. (4) step_sound OPEN, including the
    requested restricted unchanged-or-moved case: no theorem with that
    name or a disguised step-correctness hypothesis was added. (5)
    GirServer-style gst/tick composition OPEN. No insertion contract was
    discharged or replaced by ordinary lib_ok/lib_okF.
  - Next: lift keep_str_value through flat row fields and elems, using
    ins_payloads_out to exclude every patched field from other payloads;
    transport header and remaining-gap footprints and capacity ownership.
    Combine this with move_tab_values_wp and the active scan output
    theorem. The low-water prefix below lo needs its original payload
    provenance/bounds; pointer < g1 alone does not bound a whole string.
    For entry integration use cstep_body_prefix, cexps_app_inv,
    carried_prologue_prefix_wp, then invoke_prefix_normal. For the load
    use the exact m3/p/c from load_genh_boundary, not guessed descriptors.
  - Validation of the scan checkpoint: targeted timeout 1200 build and
    whole-tree build through the shared lock after merging wasm-backend;
    all nine Print Assumptions reports are closed. Source edits only the
    new scan file, _CoqProject and this status; no runtime tests or
    benchmarks for these proof-only changes.
  - Validation: all four new theorem assumption reports are closed;
    targeted builds use container `timeout 1200` and the shared lock;
    whole-tree build after merging wasm-backend before commit. Edits:
    our existing GirWasmCarriedLoad.v, new GirWasmCarriedLoadTrace.v,
    _CoqProject and this status. No compiler, frozen statements, runtime,
    defaults, or other agent's proof source changed.
- Carried state, round 6 (`codex-wasm-carried`), load string provenance:
  - `GirWasmCarriedLoadOrigin.v`: `copied_row_string_origin` and
    `load_copies_string_origin` are closed under the global context.
    From the round-5 `load_copies` trace, the ordinary arena frame and
    header installation, each string field has an original source row
    in the host snapshot, an unchanged payload pointer, the same length,
    and `str_at` for the SAME string in both the host memory at hp0 and
    the installed memory at hp (load's new global 1). Its payload also
    excludes the header region. This strengthens the old payload-bound
    result to actual source-byte/value provenance.
  - Item (1)'s semantic certificate consumer is done; acquiring the
    certificate from the actual genh load remains open. This file does
    not assume a list-PArr instance has been proved, or specialize to
    proved_lib. No compiler or frozen statement changes.
  - Items (2)-(5) remain open at this checkpoint. Next: establish the
    carried globals' header/gap footprints, then combine cdefs_fc with
    sime_f_all for the prefix. Validation: targeted compile printed both
    closed reports; whole-tree build through the shared lock before
    commit. Only this new proof file, _CoqProject and this status edited.
  - Prefix checkpoint: `GirWasmCarriedPrefix.v` adds six closed results:
    `tab_fenv_at`, `carried_live_fenv`, `cinv_owned_grown`,
    `cexps_app_inv`, `cexps_simF2`, `carried_prefix_sim`.
    `carried_live_fenv` derives both header and gap footprints for actual
    live `YRef` handles in locals at an arbitrary base, from cinv_owned.
    `carried_prefix_sim` runs `cd ++ ce`, where cd compiles definitions
    and ce compiles a list of tuple slots, under lib_ok/lib_okF for L and
    okA for those expressions. Its postcondition gives run_defs/gevals,
    the exact value words, minv and fenv for the computed globals, fsYs
    for BOTH regions, grown, and cinv_owned for the original tables.
    `cexps_app_inv` identifies such a prefix inside the complete tuple
    compilation without requiring a simulation of the suffix.
  - Item (2)'s parametric prefix/live-view execution rule is DONE.
    Integration with the complete genh entry is OPEN: instantiate the
    host-input fenv/minv after the prologue, prove generated prefix okA,
    and handle the mutation-aware suffix. The generic library hypotheses
    remain explicit; this does not prove lib_ok of an insertion library.
    Items (3)-(5) remain open. All six Print Assumptions reports closed.
    Target compile and whole-tree build use the shared lock; no compiler,
    runtime, frozen definition, default, or other agent's proof changed.
  - Semantic epilogue checkpoint: `GirWasmCarriedEpilogue.v` adds eight
    closed results: `oinvF_decode_union`, `moved_bytes_union`,
    `oinvF_move_decode`, `oinvF_patch_decode`, `oinvF_counts_decode`,
    `move_tab_below_wp`, `keep_tabs_unchanged_wp`,
    `carried_keep_unchanged_sound`. The first five preserve actual
    decode_rels values through union-framed writes, concrete row moves,
    concrete string patches, and counts_state. The patch rule explicitly
    requires the pointer FIELD footprint, not just header/gap footprints.
  - `carried_keep_unchanged_sound` executes keep_tabs plus the final
    global-1 store and output-handle return. It permits nonempty state
    lists and strings, assuming next tables are the same YRef handles,
    each buffer pointer is strictly below global 1, and low-water >=
    count. It preserves cinv_owned and decodes the outputs from oinvF.
    `keep_tabs_unchanged_wp` proves the loop skips all moves/scans and
    changes only kp; it does not assume loop execution as a premise.
    Empty buffers with pointer = global 1 are explicitly outside this
    subcase. The count prologue supplies the low-water equality when
    table headers have not subsequently changed.
  - Item (3) is PARTIAL: output semantic frames and the unchanged-table
    epilogue are done; relocating/patching the represented next tables
    through an active scan, and establishing the needed saved-output
    field footprints after insertion, remain open. This is NOT
    step_sound or a full keep_all branch proof. Items (4)-(5) are open.
    All eight Print Assumptions reports closed. Whole-tree validation
    after merging wasm-backend, through the shared lock, before commit.
  - Active move checkpoint: `GirWasmCarriedMoveValue.v` adds four closed
    results: `moved_ctabF`, `moved_ctab_values`, `move_tab_state_values`,
    `move_tab_values_wp`. This now proves preservation of the next
    table's actual row/string VALUES by move_tab, including its successful
    copy branch and both no-copy branches. The preconditions are flat
    schema, header and unused-gap footprints, a source buffer either
    strictly below global 1 or at/above the input base, and the ordinary
    cursor/u32 bounds. The result retains the table's header footprint
    at the arena top. It does not yet shrink its bound to global 1,
    establish ownership of all new capacities, or execute keep_str.
  - Move proof technique: first use the union frame to retain the OLD
    source rows in the post-copy memory; then use rY_inline_reloc_out
    within that SAME memory, with exact destination/source byte equality.
    This avoids the false requirement that moving into the gap preserve
    all bytes below the old arena top. Capacity fit uses Z2N.inj_mul and
    linear arithmetic; no nia, unbounded tactics, or new axioms.
  - FINAL ROUND-6 HANDOFF (largest checked execution results are
    carried_prefix_sim, carried_keep_unchanged_sound, and
    move_tab_values_wp; no full step_sound):
    (1) host-string semantics from load_copies DONE, executable genh-load
    certificate acquisition OPEN; (2) dual-footprint prefix/live-view
    rule DONE, entry-prologue and genh instantiation OPEN; (3) decoded
    outputs through union-framed effects, unchanged-table keep execution,
    and semantic move_tab DONE, active keep_str/keep_tab all-table
    invariant and ownership restoration OPEN; (4) step_sound OPEN;
    (5) gst/tick composition OPEN. No named insertion hypothesis is
    discharged or silently replaced by lib_ok/lib_okF.
  - Next concrete proof: instantiate keep_scan_wp's K with row values,
    output values, capacity ownership, and a shrinking unused gap.
    str_patch_string handles the changed field; untouched fields/rows
    require union frames excluding BOTH that field and the remaining
    gap. Derive these from ins_payloads_out/pinsrows_frameF and the
    saved views' provenance. Then carry this across keep_tabs and use
    keep_finish_wp/cinv_owned_keep_all. For the prefix, combine the
    actual tab_globals locals equations with carried_live_fenv, and
    cexps_app_inv with genh_step_parts. Do not apply ordinary sime to
    the in-place insertion suffix; pins_call_wp still needs its own
    continuation and both named insertion contracts.
  - Round-6 validation: all 20 Print Assumptions reports across four
    new proof files are "Closed under the global context". Each checkpoint
    merged wasm-backend and built the whole Rocq tree through the shared
    lock; targeted compiles used container timeout 1200. No runtime tests
    or benchmarks (proof-only work). Source edits: the four new files,
    shared _CoqProject, and this status section. No other agent's proof
    file, GirWasm.v, WasmSub.v, frozen theorem statement, runtime, or
    default changed. Coordinator additions were merged, not edited.
- Carried state, round 5 (`codex-wasm-carried`), load-provenance checkpoint:
  - `GirWasmCarriedLoadOwn.v` adds eight closed lemmas/theorems:
    `fields_reloc_out`, `rY_inline_reloc_out`, `copied_array_fsY_out`,
    `tab_ty_inline`, `load_array_headerF`, `load_headers_meta`,
    `load_copies_cown`, and `cinv_owned_load_copies`. All eight
    `Print Assumptions` reports say "Closed under the global context".
  - `rY_inline_reloc_out` generalizes the row-copy footprint rule to a
    destination buffer on either side of the protected interval (via
    `outs`), rather than only above it. `copied_array_fsY_out` lifts this
    to count-sized `YA` arrays, retaining `RowOrigin.good` source facts.
    The proof handles zero-size and empty buffers, and adds no `nia`.
  - `load_copies_cown` establishes actual `cown` after header stores from
    (1) array result representations and byte-copy origins in a common
    input snapshot, (2) fresh, pairwise separated result buffers, (3) the
    header-store equations and frame. `load_copies`,
    `load_buffers_separate`, and `load_headers` name these exact facts.
    Headers are not required to frame themselves. Shared input string
    payloads are allowed; every other table's entire reserved buffer is
    excluded. `cinv_owned_load_copies` composes this with the existing
    `cinv` conclusion of `load_sound`; it still explicitly requires the
    copy/separation trace certificate. It is NOT a proved
    `load_genh_owned` theorem.
  - Remaining item (1): acquire that certificate from the actual generated
    load. Important library boundary: genh's `enc_rows` folds to tuple
    rows (not `is_scalar`), hence uses the general list-producing fold;
    its surrounding `PArr` is the `YL` case. `proved_inst` only supplies
    `PArr [YV te]` (identity); `GirWasmBench.arr_fn` supplies the list case.
    Value/footprint correctness alone does not supply exclusive allocation
    or source-byte provenance. Next: prove the selected list-PArr's
    ordinary/footprint contracts plus fresh-buffer/copy-origin facts,
    and track each generated load definition back to its original input
    row. `RowOrigin.good_copy` is the transitive byte-copy helper.
  - Round-5 items (2)-(6) remain OPEN, as does completion of (1). The
    round-4 `pinsrows_frameF` is a companion of `pinsrows_frame`, not a
    replacement: the mutation-aware suffix needs both. No step_sound,
    semantic epilogue, carried gst kind, or Wasm tick claim is made.
    Frozen definitions, compiler, runtime and default paths are unchanged.
    Only this new proof file, `_CoqProject`, and these notes are edited.
    Target validation used the shared lock and container timeout 1200.
    Merged coordinator head `741dd96`; the whole Rocq tree then built
    green through the shared lock. No runtime changes/tests or benchmarks.
  - Follow-up in the same file: `row_string_field`,
    `copied_row_payloads`, and `load_copies_payloads` are also closed.
    The copy certificate now supplies `ins_payloads_out mf j tys
    (length rows_j)` after header installation. It proves each string's
    bytes lie below the original input top and outside the header region;
    each fresh writable buffer starts at or above that original top.
    This discharges the OWN-buffer string exclusion that `cown` itself
    intentionally does not assert. All eleven printed reports are closed.
    Acquisition of the generated-load certificate is still OPEN.
  - Compiler-boundary checkpoint: `GirWasmCarriedLoadPath.v` adds seven
    closed results: `acc_fix_list`, `enc_rows_list`,
    `proved_lib_no_arr_list`, `enc_array_proved_none`,
    `enc_array_no_input`, `cload_genh_proved_no_states`, and
    `compile_carried_genh_proved_no_states`. The last theorem states
    `genh fuel pr = Some gc -> compile_carried proved_lib (gk_step gc)
    (gk_load gc) (gk_dump gc) ins sts outs = Some M -> gk_states gc = []`.
    Thus the missing list-PArr path is a checked compiler obstruction,
    not merely an unproved allocation fact. `enc_rows_list` allows
    different source/target schemas: any successful compilation from
    `YV (YRaw its)` has result `YL u`; schema mismatch fails. The
    `is_scalar` map branch cannot handle tuple rows, including empty ones.
    A stateful theorem specialized solely to the current `proved_lib`
    would be vacuous. The actual mixed-library load needs the list-PArr
    instance and its source-copy/fresh-buffer proof, separately from the
    insertion contracts. No library/compiler behavior was changed here.
  - Exact final round-5 state: (1) the header-installation ownership and
    own-payload bridge is DONE, acquisition from genh's executable load
    is OPEN with the compiler obstruction above; (2) prefix/live-view
    simulation OPEN; (3) semantic epilogue OPEN; (4) step_sound OPEN;
    (5) carried gst/tick composition OPEN; (6) nonempty insertion
    contracts/instance OPEN (coordinator merge supplies the primitives
    agent's empty-input results in WasmInsRows; this round did not edit
    that file). Eighteen printed results across the two new files are
    closed, with no Admitted/Axiom/Parameter or frozen-statement edits.
    Next concrete work is a checked list-PArr implementation/contract
    with count/size overflow bounds, exclusive fresh allocation, and
    transitive RowOrigin.good provenance. Then retain that certificate
    through the load definitions and tuple and apply load_copies_cown
    and load_copies_payloads. Do not substitute lib_okF for this origin
    certificate or assume lib_ok for the insertion-capable mixed library.
    Final validation: merged wasm-backend before each finished checkpoint;
    the whole Rocq tree is green after all three checkpoints. All builds
    used the shared lock; single-file checks used container timeout 1200.
    Final source changes are only GirWasmCarriedLoadOwn.v,
    GirWasmCarriedLoadPath.v, shared _CoqProject, and this status section.
    No other agent's proof file, runtime file, benchmark, or default changed.
- Carried state, round 4 (`codex-wasm-carried`), ownership checkpoint:
  - `GirWasmCarriedOwn.v` adds `cown sts rows m lim` and `cinv_owned`.
    The old `cinv` and all frozen simulation statements are unchanged.
    `cown` includes `cfoot`, every reserved capacity avoiding the header
    region, pairwise-disjoint reserved capacities, and each other table's
    `ctabF` excluding the entire writable capacity. Shared read-only string
    payloads are allowed. The inserting table's own payload exclusion is
    still the separate `ins_payloads_out` premise of `pins_pre`.
  - Closed: `ctab_header_bound`, `ctab_buffer_bound`, `cbuf_same`,
    `cend_same`, `cown_mono`, `cinv_owned_write`, `cinv_owned_reset`,
    `cinv_owned_keep_all`, `ctabF_union_write`, `tab_ty_yfree`,
    `pins_post_other_table`, `cown_counts`, `cinv_owned_counts`.
    All 13 `Print Assumptions` reports say "Closed under the global
    context". `pins_post_other_table` takes the named `pins_post` effect,
    `cown` at old hp, flat schemas, and distinct valid indices; it produces
    the same other-table rows at the post-call arena bound. It does NOT
    assert ownership of the newly inserted table or saved output views.
  - `cinv_owned_keep_all` preserves ownership supplied at hp when global 1
    becomes hp. It does not manufacture disjointness from old `cinv`.
    Generic `cload` can install a duplicated array result in two headers;
    `load_sound_foot` establishes the header footprint only. Establishing
    `cown` for the particular `genh` load still requires allocation/view
    provenance for its separate `PArr` results. This is an open subitem of
    (a), not a claimed load-ownership theorem.
  - Next: mutation-aware tuple simulation
    and value-preserving epilogue. Items (c)-(e) remain open: no
    `step_sound`, carried Wasm gst kind, or Wasm tick composition yet.
    The insertion instance remains a named obligation, not an axiom.
    No compiler, runtime, default, frozen theorem, or other agent's proof
    file changed; shared edits are `_CoqProject` and these notes.
  - String-scan checkpoint: `GirWasmCarriedScan.v` proves
    `keep_fields_wp` for the exact recursive `keep_fields_state` and
    `keep_scan_wp` for the pointer loop from any low-water index to count.
    `keep_str_ctrl`/`keep_fields_ctrl` preserve the input base, current row,
    end pointer, global 1, scratch-local types, and the cursor bound
    `0 <= kd <= input_base`; globals/pages are unchanged. `str_offs_bound`
    proves every string field's offset+8 fits the padded row size.
    `GirWasmCarriedTab.v.keep_tab_wp` covers the active scan including its
    exact pointer/end initialization; `keep_tab_skip_wp` and
    `keep_tab_nostr_wp` cover the other branches. All 15 printed results
    across these two files are closed under the global context.
  - The loop theorem is an invariant rule, not yet the semantic epilogue:
    its client supplies `K i s`, end-of-buffer memory bounds, and
    preservation of K by `keep_row_state` (the explicit string-copy fold
    followed by the row-pointer increment). It concludes K at count.
    No hypothesis assumes execution of the loop itself. Next for (b)/(d):
    instantiate K with all carried table values, saved output values,
    ownership, and the low-water prefix's strings below global 1. Use
    `str_patch_string` for the changed field and union frames for disjoint
    reads. The rules assume a nonzero u32 row size in the active branch;
    `str_offs_bound` proves positivity whenever the offset list is nonempty.
    There is no semantic `keep_tabs` preservation or `step_sound` claim.
  - Scan pitfalls: preserve `NoDup` folded; `NoDup_remove_1` removes ke
    for `keep_str_wp`. Rewrite `wrap_wrap` before reducing wrapped sums
    and products; attempting the outer `wrap32_small` first leaves an
    unprovable arithmetic side condition. Explicitly instantiate lo/count
    when applying the scan rule. No `nia` or unbounded tactics added.
  - Insertion-contract checkpoint: `GirWasmCarriedInsFoot.v` proves
    `pins_post_need_footprint`, a concrete countermodel of the round-3
    contract. Table 0 has one string row, value `"("`, with header at 8,
    capacity-one buffer at 40, and payload at 64. Initial `cown` and
    `pins_pre` hold, with low-water 1 and no inserted rows. A post-memory
    changes only the string pointer at 40 to 8 and low-water at 20 to 0.
    The header's first byte is also `"("`, so ALL of `pins_post` holds
    (including the sorted merge, count, capacity, and prefix frame), but
    `cfoot` fails. `alias_keep_tab_no_repair` checks a NORMAL execution of
    the actual `keep_tab` with distinct typed locals: the bad pointer is
    skipped because 8 < global 1, and memory remains that post-memory.
    All nine printed lemmas in this file are closed. This is a contract
    countermodel, NOT a demonstrated bug in `GirWasmBench.ins_fn`.
  - Therefore the requested ownership-preserving step proof cannot use
    the round-3 `pins_post` alone as its primitive abstraction. The old
    `pinsrows_frame` is unchanged. New Prop definitions `pins_foot_post`
    and `pinsrows_frameF` state the missing companion precisely: any
    interval below old hp avoided by the old reserved buffer, old table
    reads, and inserted-row reads is still avoided by the result table;
    the result's own string payloads also avoid its header/new capacity.
    The latter re-establishes the next call's `ins_payloads_out` premise.
    These definitions are specifications, not assumptions/axioms or proved
    instances. Item (f): the primitives piece must prove BOTH
    `pinsrows_frame` and `pinsrows_frameF` for its insertion-capable library
    (the bench entry selects `ins_fn tl (tab_ty tys)`); only the first
    contract was specified in round 3. No bench primitive proof is claimed.
  - Suffix checkpoint: `GirWasmCarriedTail.cgh_next_tail` proves that
    cgh_next appends exactly one state expression per state slot; each is
    an `XGlob` or `PInsRows` of two globals. `genh_step_parts` and
    `genh_checked_step_parts` expose `XTup (outputs ++ adds ++ dels ++
    tables)`, with `length tables = length gk_states` and equal-length
    adds/dels. `call_no_escape` rules out escaping branch/return outcomes
    of ICall. `pins_call_wp` is the mutation-aware ICall rule: the named
    `pinsrows_frame L`, actual selected instance/module function,
    arena, and `pins_pre` imply a continuation over the same returned
    handle and `pins_post`, without ordinary `grown`/`mpost`. All five
    print closed. This is syntax plus a call rule, NOT a compiled tuple
    simulation or a claim that its prefix is memory-independent.
  - Exact round-4 remaining state: (a) ownership definition and
    reset/write/counts/fallback preservation done, load establishing it
    OPEN; (b) the field fold and all keep_tab execution branches DONE as
    invariant rules, semantic all-table/output epilogue OPEN; (c) suffix
    shape and insertion-call rule DONE, ordinary-prefix simulation and
    mutation-aware compiled tuple OPEN; (d) `step_sound` OPEN;
    (e) Wasm gst load/step/dump/tick composition OPEN; (f) exact primitive
    value/frame AND footprint obligations SPECIFIED, ins_fn proof OPEN.
    The new countermodel requires the footprint companion (or equivalent
    stronger source-provenance facts about ins_fn) before claiming
    ownership re-establishment from the named primitive abstraction.
  - Next proof work: specialize allocation/view provenance to genh load;
    prove absence of PInsRows in generated definitions and output/add/del
    expressions; transfer their compilation from the ordinary library to
    the insertion-capable library so `sime_f_all` applies there; prove
    saved output and insertion-source views survive each earlier
    insertion; use `pins_call_wp` on the suffix and instantiate the scan's
    K with table/output values and ownership. The generic `lib_ok` on an
    insertion-capable library remains inappropriate (see the existing
    `call_spec_ref_length` theorem). Also still connect cstep's state
    result types to sts; its length check alone does not supply that.
  - Validation/handoff: whole Rocq tree green after merging wasm-backend
    before each checkpoint. All 42 new printed theorem/lemma reports are
    "Closed under the global context". No Admitted/Axiom/Parameter,
    GirWasm.v/WasmSub.v/frozen statement edits, runtime edits, benchmark,
    default-path changes, or edits to another agent's proof file.
    New files: CarriedOwn, CarriedScan, CarriedTab, CarriedInsFoot,
    CarriedTail (all prefixed `GirWasm`); shared `_CoqProject` and this
    document only. Target builds used container-side timeout 1200 and
    every build used the shared two-slot lock. No runtime tests were
    needed for these proof-only additions. Stop at a clean commit boundary.
- Carried state, round 3 (`codex-wasm-carried`), first checkpoint:
  - Added the pre-existing untracked `GirWasmCarriedCounts.v` draft to
    `_CoqProject` and checked it. `counts_pro_wp` is an exact operational
    specification via `counts_state`; `mark_counts_lowwater` proves word
    4 equals the original count; `counts_state_local` additionally proves
    each distinct saved local contains its original table count. Header
    words 0/4/8, globals, memory pages, and other locals have frame lemmas.
    Every printed assumption report is closed under the global context.
  - `GirWasmCarriedLayout.v`: `ctabF` is `fsY` at the carried header;
    `cfoot sts rows m lim` says every table's rows and string payloads
    avoid `[tab_base, heap_base (length sts))`. `ctabF_write` separately
    preserves ordinary header words (headers are exempt from `fsY`).
    `cfoot_counts` preserves this footprint; `cinv_counts` preserves
    `cinv` under `cfoot`, flat state schemas, the saved-local count, and
    module data beginning at or above `heap_base`. `cfoot_mono` covers
    host writes above the carried bound; `cfoot_reset` composes with the
    existing `cinv_reset`. All print closed. This is only the header
    footprint: disjoint table capacities and non-aliasing string payloads
    still need an ownership invariant for insertion/pointer patching.
  - Checked counterexamples `counts_need_layout` and
    `cinv_counts_need_layout` (closed): a one-integer row at address 20
    satisfies old `cinv`, but table 0's fourth-word store changes 7 to 1.
    Thus preservation from old `cinv` alone is false, before insertion.
  - Contract boundary confirmed in source: `WasmLib.proved_lib` returns
    `None` for every `PInsRows` instance. The runtime's `mixed_lib` uses
    `GirWasmBench.ins_fn`. `sime_f_all` includes ordinary `sime`, whose
    `grown`/`call_spec` require `same_below hp`; an in-place insertion
    cannot satisfy that contract when its old header/rows change. Adding
    a frame hypothesis beside `lib_ok` does not replace this requirement.
    A separate effect-aware simulation and caller live-view obligation
    are needed; the two proved-lib theorems alone do not supply them.
  - Fourth checkpoint: `GirWasmCarriedLib.proved_sime_f` instantiates
    `sime_f_all` with BOTH `WasmLib.proved_lib_ok` and
    `WasmLibFoot.proved_lib_okF`. `load_genh_sound_proved`,
    `load_sound_foot_proved`, and `dump_sound_proved` are closed theorem
    specializations with no library/simulation hypotheses left.
    `proved_lib_no_ins` proves `pl_inst proved_lib (PInsRows ts) ats =
    None` for every schema/argument list. `call_spec_ref_length` proves
    that a normal return satisfying ordinary `call_spec` on a carried
    table has the SAME row count as before (via `ctab_same_below_length`).
    All print "Closed under the global context". This formally rules out
    using ordinary `sime` to justify an insertion that grows the count.
  - `GirWasmCarriedIns.pinsrows_frame L` is the precise NAMED primitive
    obligation, a Definition of Prop, NOT a proof/axiom/parameter. See the
    updated PInsRows design section below for its pre/postconditions.
    No step/server theorem has been asserted under it. Item 3's
    specification alternative is supplied; an instance for `ins_fn` is
    still unproved. `same_below_except_empty` is proved and prints closed.
  - Second checkpoint: `GirWasmCarriedKeep.v` proves `keep_str_wp` for
    all three branches against exact `keep_str_state`: below global 1
    (skip), enough room (copy, patch, advance kd by the string length),
    insufficient room (set kf). `keep_str_cursor`/`_bound` make the cursor
    update and remaining-gap bound explicit; globals/pages are unchanged.
    `str_patch_pointer`, `_bytes`, `_string` prove the patched string's
    value; `_out`, `_union`, `_fsY`, `_output` prove the exact write frame
    and use `fsY_union`/`out_atF_union_write`. All print closed.
    `keep_str` itself does NOT raise global 1: cstep's final conditional
    assigns global 1 from kd or hp. Its write set is the destination gap
    PLUS the row's four-byte pointer slot. Header+gap footprints alone do
    not cover pointer patches. `_output` needs an output footprint for
    that pointer slot too; shared row views need value-preserving framing
    (starting with `_string`), not an assumed byte-agreement proof.
  - Third checkpoint: `GirWasmCarriedLoad.load_sound_foot` strengthens
    load with `exists top, nth_error globals 1 = Some (V32 (Z.of_N top))
    /\ cfoot sts (map rows_of tabs) memory top`. `ctabF_arr`/`ctabF_ref`
    retain the row footprint through header installation. The original
    `load_sound`, `ctab_arr`, and `ctab_ref` statements are unchanged
    wrappers. Thus load now establishes the header part of the layout
    invariant; it still does not establish disjoint reserved capacities.
    All of these print closed; existing load/genh clients still build.
  - `GirWasmCarriedMove.move_tab_wp` gives exact `move_tab_state` for all
    branches, including the i64 capacity-size check. It assumes the usual
    u32 addresses/row size and count <= capacity; source/destination
    out-of-bounds copies may trap. `move_tab_cursor` reserves capacity
    bytes, not just count bytes. `move_tab_state_mem` connects the state
    effect to `moved_bytes`; `_out`, `_rows`, `_header` prove its write
    frame, row bytes, pointer/count/capacity/zero-low-water results when
    destination and header are disjoint. Globals/pages stay unchanged.
    All print closed. Value-level preservation of every carried table
    across these writes still needs the shared layout/ownership invariant.
  - `GirWasmCarriedFinish.keep_finish_wp` proves cstep's final global-1
    conditional exactly. `cinv_keep_top` assembles cinv from table and
    data representations below the chosen top; `cinv_keep_all` specializes
    to the whole-arena fallback. All print closed. In the actual compiler,
    `keep_tab` names the string-scanning loop, NOT the fallback.
  - Still open: load establishing disjoint capacities/payload ownership,
    keep_tab's loop and the combined value-preserving step epilogue,
    `step_sound`, and Wasm-to-`gst_tick` composition. No claim that a
    generic step theorem is now proved. The next epilogue step is an
    induction over rows from low-water to count, then over string offsets,
    using `keep_str_wp`, `_cursor_bound`, and `str_patch_string`. Preserve
    table/header/data/output values after each pointer patch; a bare
    header+gap byte frame is insufficient. Counts, reset, buffer moves,
    and the final top assignment now have checked operational lemmas.
    For simulation, a narrower alternative to general mutation-aware
    `sime` is to prove a special cstep main-tuple theorem: establish that
    genh's definitions/output prefix are read-only, use existing
    `sime_f_all` there, and handle the trailing per-table insertion calls
    with `pinsrows_frame`. Prove that saved outputs and other tables are
    unaffected. `frame_ok` only checks the shapes/owners of final table
    expressions; it is not a memory-view liveness or non-aliasing check.
    The state-result schema also needs to be connected to sts: unlike
    cload, cstep currently checks result count, not `tab_type_ok`.
  - Deliverables at handoff: item 1 PARTIAL (helpers above, no
    `step_sound`); item 2 OPEN (load specialization and Wasm-to-GIR dump
    specialization only, no Wasm carried gst kind or server/tick
    composition); item 3 SPECIFIED, not discharged. No changes to
    GirWasm.v, WasmSub.v, sim/sime/minv/mpost/rflat/okA, runtime code,
    defaults, or another agent's proof files. Shared edits are
    `_CoqProject` and this status/design document. Whole Rocq tree green
    before each checkpoint; extraction produced no tracked runtime diff.
    Builds used the shared lock, target builds used container-side
    `ROCQ=timeout 1200 rocq`; no benchmarks or runtime changes/tests.
  - Pitfalls: include a new file in `_CoqProject` before target builds;
    an old `.vo` otherwise lets make report "nothing to be done" without
    checking the new source. Use explicit conjunction construction for
    `hdr`: `repeat split` unfolds `arr` and leaves stray goals. Keep the
    fourth header word in the insertion write set (16 header bytes,
    superseding the older 12-byte proposal).
Branch `wasm-tick` (worktree `../outcome-lang-wasm-tick`). Updated at each commit.
- `theories/GirWasmTick.v` and `theories/GirWasmTickOut.v` (closed under the
  global context; split because the epilogue proof is long):
  - The boundary in: `getm m` is the host's byte reader on a module memory
    (the codec's `get`; the runtime's `byte_get` of its byte view).
    `enc_rels_rflat`: if the memory holds `encode_rels ins facts b`'s image
    at `b` (`wc_agrees (getm m) b img`) below `lim`, the header's word pairs
    are relation `i`'s (ptr, count) and each relation is
    `rflat m lim (YV (YRaw tys)) [V32 p; V32 c] (raw_rel rows)`: the boxed
    facts `GL (map (fun vs => GL (map GRaw vs)) rows)` that
    `GirGen.ir_exec_ref` passes. Pieces: `enc_field_rmem`, `enc_cols_flds`,
    `enc_rows_elems`, `encode_facts_rflat`; the layouts agree on flat
    columns (`up_nat`, `ty_end_cols`, `msize_raw`: `msize (YRaw ts) =
    row_size ts`).
  - The boundary out: `decode_outs`: a header at `h` whose slot `j` holds an
    output's (ptr, count) with rows laid out by `rmem` (`out_at`) decodes
    with `WasmCodec.decode_rels` to the rows the boxed values stand for,
    exactly when the codec accepts them (`wc_oks`: a relation of rows
    without bytes has at most one row; else the decoder refuses, `None`).
    Pieces: `rmem_ty_dec`, `flds_dec`, `elems_dec`, `out_at_dec`.
  - `cells_len`: a list's cells are fewer than `2^32` (the addresses before
    the chain's end are distinct, nonzero and below `lim < 2^32`): the
    epilogue's i64 count is exact.
  - The prologue: `in_globals_static`, `in_globals_wp`.
  - The epilogue: `count_loop_wp`, `copy_loop_wp` (each row's bytes copied:
    `Sh mc m' src dst rs` with `mc` the memory at that round, which agrees
    with the main's memory below its top), `outv_wp` (an output already an
    array), `outl_wp` (`out_code`: count, size check, `alloc`, copy, header
    slot), `outs_code_wp`. Their invariant `oinv` states each finished
    output for every memory that keeps its bytes (below the main's top, its
    header slot, its rows), so later writes elsewhere keep it (a semantic
    footprint for the copied rows only; no change to `rmem`). The row size
    is bounded by a row actually laid out (`flds_ty_end`), so the wraps of
    `rs * count` are exact.
  - `compile_tick_sound` (any fragment `P` with `forall e db, P e = true ->
    sime L db e`): for `compile_tick L nt p ins outs = Some M`, an arena at
    `hp` with the module's data below it, the inputs' image at `b` below
    `hp`, a normal return `invoke F M (entry_index M) [V32 b] g m = ONormal
    s st` gives `run_prog p (map raw_rel facts) = Some v`, `tick_rows v =
    Some rows`, `st = [V32 h]` and `decode_rels (getm (s_mem s)) outs
    (Z.to_nat h) = if wc_oks outs rows then Some rows else None`.
- `theories/GirWasmTickGen.v` (closed): `compile_tick_ir_exec` (the decode is
  `GirGen.ir_exec p facts`), `compile_tick_tick` (composed with
  `GirProof.gen_run_spec`: for `gen fuel pr = Some gc`, a sorted state, the
  inputs encoded as `split_rels (gc_rels gc) (add_facts inputs state)`, a
  normal return decoding to `rows` gives `tick fuel pr state inputs = Some
  (run_of gc rows)`), and `compile_tick_tick_okA` (the fragment `okA`, any
  `lib_ok` library). Since agent A's 7216989 (merged here), `okA` admits
  every construct and primitive (concatenation in its inline shape; a chain
  of `>= 2^32` operands is refused by `cexp`), so this is the whole
  language under `lib_ok`.
- Pitfalls found here: `lia` with many `x <> y` facts on locals in context
  splits on each (a `NoDup` of 8 locals unfolded made one `lia` run for
  minutes): keep the `NoDup` folded and prove disequalities with `dk`
  (GirWasmTickOut.v). `WasmCodec` and `WasmSub` both define `le_bytes`
  (and `le_bytes_length`): qualify after importing both.
- Carried state, round 2 (`codex-wasm-carried`, worktree
  `outcome-lang-codex-carried`; supersedes the load draft below):
  - **Item 1 proved:** `GirWasmCarriedLoad.load_sound` is now checked. Its
    statement takes `forall e db, P e = true -> sime_f L db e`, the load
    and dump fragment checks, successful compilation, the encoded input
    image above `heap_base`, and a normal invocation of the load export.
    It gives `run_prog load (map raw_rel facts) = Some (GT tabs)`, return
    `[V32 0]`, the table count, and `cinv` for `map rows_of tabs`.
    `Print Assumptions load_sound`: **Closed under the global context**.
  - Proof-forced minimal compiler change: `GirWasm.tab_type_ok` and an
    additional `forallb` check in `cload` require each field to be
    `YA (YT (map ty_gty tys))` or `YRef` of that row type. `cload_inv`
    returns the corresponding `Forall2`, proved by `tab_type_ok_spec`;
    `load_types_nth` extracts individual fields. The unproved universal
    `load_types` hypothesis is removed. All these lemmas are closed.
  - `GirWasmCarriedGen.load_genh_sound` composes with
    `GirInPlace.genh_load_spec`: for a sorted source state supported on
    `states_of`, normal Wasm load gives `genc_load gc state = Some
    (map GA rows)`, `crep pr (map GA rows) state`, and `cinv M sts rows`.
    `crep_rows_of` proves `map GA (map rows_of tabs) = tabs` from `crep`.
    Both print **Closed under the global context**.
    After merging F1 through `7de6a62`, `load_genh_sound_okA` instantiates
    the expression hypothesis by name with `GirWasmFootAll.sime_f_all`,
    under `lib_ok alloc L` and `lib_okF alloc L`; it also prints closed.
    The post-merge whole tree passed, and both extracted OCaml file hashes
    match the versions that passed the runtime suite.
  - Draft repairs: the globals tail after setting global 1 must be the
    original tail after global 1 (do not retain its old value); qualify
    `GirWasmFoot.outs` under the output-schema binder; simplify the
    local-slice equation as well as its goal; `Forall2_nth_iff` in
    GirProof is only an introduction lemma despite its name; supply the
    positive byte count explicitly to `outs_side`; unfold `with_globals`
    before rewriting memory pages; rewrite the static-data equality only
    on its RHS, not inside its own length.
  - Build detail: this Rocq makefile uses `ROCQ`, not `COQC`. Use
    `bash <lock> bash build.sh -j4 'ROCQ=timeout 1200 rocq' <target>`
    for timed target checks; a `COQC=...` override does not add a timeout.
    The whole tree passed after an isolated retry of `CostAgg.v` (its
    existing 120-second `nia` timeout fired under load; no source change
    was needed). Extraction changes only the new load check in
    `runtime/core/oc_core.ml` and its generated interface. The current
    runtime image needs `opam install --switch=5.3.0+flambda -y digestif`
    in the same disposable container as the build/tests; installing in
    opam's default switch does not make it available to the runtime.
    `dune build -j4` and the complete `OL_GEN=check dune test -j4` passed
    (exit 0), including all `wasm_carried` cases (small/no gap, reclaim,
    constructed strings, deletions) and `gen_server`'s Wasm in-place,
    ownership reload, rollback, and failed-after-insertion cases.
  - Items 2/3 remain open. In particular, `cinv` permits table rows to
    overlap the headers; the low-water prologue can then corrupt a row
    before any `PInsRows` call. The step needs a stronger layout invariant
    in addition to the insertion frame. The current load proof's `fsY`
    information is a starting point, but is discarded by `cinv`.
- Earlier carried state (branch `wasm-carried`, worktree `../outcome-lang-wasm-carried`;
  stopped at the 2026-11-08 wrap-up). All files below are closed (no
  Admitted/Axiom) unless said otherwise:
  - `theories/GirWasmCarried.v` (merged to wasm-backend as 63cf334):
    `cinv M sts rows g m` (globals `V32 hp :: V32 g1 :: _`, `arena` at hp,
    `heap_base nt <= g1 <= hp`, the module's data below g1, and each table
    `j` is `ctab m g1 j tys l` = `rflat m g1 (YRef (tab_ty tys)) [V32
    (tab_hdr j)] (GRef j l)`, i.e. header at `tab_hdr j`, rows and their
    string bytes below g1); `cinv_write` (any write at or above g1 and any
    new arena top >= g1 keep it: the host's input writes), `cinv_reset`
    (`reset_carried` gives global 0 := g1, memory unchanged, cinv kept);
    `tab_globals_static/_wp` (the dump/step prologue), `compile_carried_inv`
    (the three entries, funcs, data, export indices), `cdump_inv`, and
    **`dump_sound`** (under `sime` of the dump program: a normal return of
    the "dump" export gives `run_prog dump (tagged rows) = Some v`,
    `tick_rows v = Some res`, the header decodes to `res` (as the tick's,
    up to `wc_oks`), and `cinv` still holds). Sortedness is not in `cinv`:
    it comes from `crep` on the GIR side (`genh_load_spec`/`genh_inplace_spec`).
  - `theories/GirWasmCarriedFoot.v`: uses F1's `fsY`/`fenv`/`simF`/`sime_f`
    (GirWasmFoot.v). `cdefs_fc` (the definitions' values are `fsY`, from
    `sime_f` of each definition; the `cdefs` analogue F1 may also want),
    `fenv_after`, `arena_top`/`grown_top`, `rY_agree_row` / `elems_impl` /
    `tab_ty_row` (rows of flat columns read by `rY` survive any write inside
    the region: the frame for header writes; F1's planned `fsY_write`
    would subsume it).
  - `theories/GirWasmCarriedHdr.v`: `tabs_out_wp` (the header writes of
    `tabs_out`: memory changed only in headers `[tab_hdr j, tab_hdr (j+n))`,
    each header as `tabs_eff` says: an array's (ptr, count, count) from its
    record slot, a carried table's slot checked equal to its own header,
    which is unchanged), with `tab_out_arr_wp`, `tab_out_ref_wp`,
    `wp_copy4`, `wp_flag'`, `tabs_eff_base`, `lset_twice`.
  - `theories/GirWasmCarriedImg.v`: `enc_rels_fsY` (the host's input image
    at b is, besides `rflat`, `fsY a bb` for any region with `bb <= b`;
    positional proof over the codec's encoding: `enc_field_O`,
    `enc_cols_O`, `enc_rows_O`, `encode_facts_fsY`). Needed by load and by
    step (the gap is below the inputs).
  - `theories/GirWasmCarriedLoad.v`: `cload_inv`, `cdump_grows` (dump's
    compile state extends load's: `mod_ok` for load's cE), `data_ok_prefix`,
    `outs_side`, `tabs_eff_nth`, `ctab_arr` / `ctab_ref` (an `fsY` record
    field written into header j, or the carried table checked at header j,
    gives `ctab` in the final memory). **`load_sound` is written but NOT
    type-checked**: it is at the end of the file inside a comment (DRAFT).
    Statement: under `sime_f` for the load and dump programs (any fragment
    `P`), `load_types` (the load's result types are `YA (tab_ty tys)` or
    `YRef (tab_ty tys)`: `cload` does not check this; either add the check
    to `cload` as a proof-driven change, after confirming with
    `./wasmrt.sh wasm_carried` that genh's loads pass, or prove it for
    genh's load program), the image at `b >= heap_base nt`, data below hp;
    a normal return of "load" gives `run_prog load (map raw_rel facts) =
    Some (GT tabs)`, result `[V32 0]`, and `cinv M sts (map rows_of tabs)`
    with global 1 = global 0 = the arena top after the main. Next: uncomment,
    compile, fix (expect the usual small tactic fixes; structure follows
    `compile_tick_sound` + `dump_sound`), then compose with
    `GirInPlace.genh_load_spec` (crep gives GA tables, `map GA (map rows_of
    tabs) = tabs`).
  - Not started: `step_sound` and the composition with
    `genh_inplace_spec`/`GirServer`. What step needs:
    - from F1: `sime_f` for the step program; but the step writes BOTH the
      header region `[tab_base, heap_base nt)` (`tabs_out`, `move_tab`,
      `counts_pro`'s fourth word, `keep_tab`) AND the gap `[g1, b)`
      (`keep_str`, `move_tab`), and `keep_str` also patches string pointers
      inside table row buffers (below g1, rows at or above the fourth word).
      `fsY` for one interval at a time does not compose to the union (a
      value positional for each interval separately is positional for the
      union only if `rY` is: it is, since `outs` is per byte, so `fsY a b`
      and `fsY c d` should give `outs` for both; check: a lemma `fsY_union`
      from two `fsY` to "every read outside both" would do, and the frame
      then needs the agreement outside both intervals).
    - from F2: `lib_okF` (`inst_okF`, WasmLibFoot.v) for library calls in
      the step; plus the PInsRows in-place frame (design section "PInsRows
      in place"): today `call_spec` keeps every byte below hp, so a
      `lib_ok` PInsRows on a `YRef` cannot change the header; the in-place
      step needs a generalized `call_spec` with a write footprint and the
      "no live view of table loc across the call" obligation. State
      `step_sound` against a named hypothesis for it.
    - the epilogue helpers, each to prove on its own against `cinv`:
      `counts_pro` (fourth word := count), `rows_epi` (reuse
      `outs_code_wp`; but the copied outputs' strings must survive the later
      gap/header writes, so `oinv`'s "every memory that keeps its bytes"
      must be strengthened with `fsY` of the outputs), `tabs_out`
      (`tabs_out_wp`, done), `move_tab` (memory.copy of rows into the gap,
      header ptr := kd, word 4 := 0), `keep_str`/`keep_tab` (loop over rows
      from word 4: copy string bytes at or above g1 into the gap, patch the
      ptr), the `kf` fallback (global 1 := global 0 keeps every byte).
  - Pitfalls found: `cbn` unfolds `set` variables (use `remember`, or keep
    terms explicit and rewrite with `mem_with`/`pages_with`); `cbn in H`
    on compiled code unfolds `tab_hdr` into binary arithmetic (use `cbv
    beta iota zeta delta [tab_out]`); `cbv delta [c_locals]` turns
    projections of a variable into matches (use `cbv delta [fresh_vt]` then
    `cbn [c_locals ..]`); a binder named `step` shadows `WasmSub.step` in
    `cbn [step]`; `inst_base L` is unfolded by `cbn [step]` (keep the
    export index opaque, `injection Hk as Ek'`).
  - Earlier handoff (kept):
  - `dump` is within reach of the tick proof: its prologue is
    `tab_globals` (each table's header address, `rflat (YRef te)`, i.e.
    `hdr` at `tab_hdr j`), its epilogue `rows_epi` is the tick's
    (`alloc_into` + `outs_code`, reuse `outs_code_wp`), and it writes only
    above the arena top. The carried invariant to state: for each state
    relation `j`, `hdr (rmem m g1 (YT (map ty_gty tys))) (msize ..) m g1
    (tab_hdr j) (GRef j rows_j)` with `g1` global 1; `reset_carried` keeps
    memory and global 1 and sets global 0 to global 1, so the invariant
    survives it (`rmem_mono`).
  - `load` and `step` write the tables' headers (`tab_out`, `move_tab`,
    `counts_pro`'s fourth word) and the gap (`keep_str`, `move_tab`):
    memory *below* the arena top. Every value the program computed is
    `rflat` below the top, but `rmem` says nothing about which bytes below
    the top it reads, so those writes cannot be shown to keep the results
    (the same obstacle as the "Footprint plan" above). Needed: the
    footprint companion (`fsafe a b`) for the header region `[tab_base,
    heap_base nt)` and for the gap `[g1, b)`, carried by `mpost` (agent A's
    representation work) or an equivalent hypothesis; then `load` is
    `tab_out` on top of the tick proof and `step` adds the epilogue
    (`counts_pro`, `move_tab`, `keep_tab`, the low-water word) under an
    `inst_ok`-style hypothesis for `PInsRows` in place.

### Layout
Records follow `WasmCodec.row_layout` on flat columns: ints are 8-aligned,
bools and strings 4-aligned, unit takes no space, and records are padded to 8.

| type | flat (stack, locals, params, results) | inline (`msize`, `galign`) |
|---|---|---|
| `YU`, `YBot` | nothing | 0, align 1 |
| `YB` | i32 0/1 | 4, align 4 |
| `YI` | i64 | 8, align 8 |
| `YS` | i32 ptr, i32 len | ptr, len: 8, align 4 |
| `YT ts`, `YRaw tys` | i32 ptr to the record | fields aligned, size padded to 8, align 8 |
| `YSum a b` | i32 ptr to a block {i32 tag (0 inl, 1 inr), payload at +8} | the ptr: 4 |
| `YL t` | i32 ptr to a cell {i32 next (0 = end), element at +8}; 0 is nil | the ptr: 4 |
| `YA t` | i32 ptr, i32 count; elements `msize t` apart | 8 |
| `YV t` | a GIR list held as (ptr, count) over contiguous elements: the input relations | 8 |
| `YRef t` | i32 ptr to the header at `tab_hdr loc` = 8 + 16·loc {ptr, count, cap} | the ptr: 4 |

Memory layout, in order:
- [0,8) is unused, so address 0 is never a cell.
- The carried-table headers.
- Static data (string constants), at `heap_base nt`.
- The arena, from `round8(data end)`, whose top is global 0.

Strings, cells, records and sum blocks are never written after they are made.

### Arena and allocator (for the primitives)
- Global 0 (`hp`, i32, mutable, exported as "hp") is the arena top.
  `arena g m hp` says global 0 holds `hp`, `8 <= hp <= mem_size m`,
  `hp < 2^32`, and the memory has at most 65536 pages.
- Function 0, `alloc (n : i32) -> i32` (exported as "alloc"), returns the old
  top and raises it by `n`, with no alignment. It grows the memory by just
  enough pages when needed and checks memory.grow's result: -1 means
  `unreachable`, which is a bail. It traps too when the new top would reach
  2^32.
- `GirWasmAlloc.alloc_spec`: on any module whose function 0 is `alloc`, from
  any caller state with `arena` and `0 <= n < 2^32`, a normal return gives:
  - `V32 hp` on top of the caller's stack;
  - the caller's locals unchanged;
  - `arena` at `hp + n`;
  - the other globals unchanged;
  - every byte below the old memory size unchanged, and the memory no smaller.

  Otherwise it traps or runs out of fuel. `alloc_fuel`: with nonzero fuel it
  never runs out of fuel.
- Growth is incremental: each `alloc` grows only what it needs. Growing the
  arena in large steps at tick start is an open performance item.

### Entry ABI (for the runtime and server pieces)
Exports: "tick", "reset", "alloc", "hp" (global 0), "memory".
- `reset() -> i32` empties the arena (the top goes back to its initial value)
  and returns that address.
- `tick(inputs : i32) -> i32`: `inputs` is the address of a header of one
  (ptr i32, count i32) pair per input relation (`gc_rels` order), each a
  relation's rows in `row_layout`, exactly as `WasmCodec.encode_rels` writes
  them. The result is the address of the same kind of header for the outputs
  (`gc_outs ++ gc_states`), whose rows the entry copies into fresh arrays.
  Read it with `WasmCodec.decode_rels`. A trap is a bail.
- Host sequence per tick (`girwasm.ml`):
  1. `b = reset()`.
  2. Write `encode_rels ins facts b` at `b`.
  3. `alloc(len)`.
  4. `h = tick(b)`.
  5. `decode_rels outs h`.
- Output columns must be flat (int, bool, str, unit), or the compiler refuses
  the program. Input relations may have any columns, but the host can pass a
  non-flat one only empty (as a relation of no columns). Views are among
  `gc_rels` and are always empty.
- Carried state (`GirWasm.compile_carried`, from `GirGen.genh`'s step, load and
  dump programs). The globals are global 0, the arena top ("hp"), and
  global 1, the carried region's top. Table `j`'s header {ptr, count,
  capacity} is at `tab_hdr j` = 8 + 16·j. Its rows lie below global 1, where
  `reset` cannot reach them.
  - Exports:
    - `clear() -> i32`: empties both regions and returns the base.
    - `reset() -> i32`: puts the arena back to global 1 and returns it.
    - `alloc`.
    - `load(inputs) -> i32`: from the state relations' facts (a header like
      `tick`'s), builds the tables and writes their headers. It keeps
      everything it allocated (global 1 := global 0) and returns 0.
      The compiler checks each result field is an array or reference with
      the corresponding state relation's row type (`tab_type_ok`).
    - `step(inputs) -> i32`: inputs are all relations, as for `tick`. It
      returns the header of the row results: outputs, then each state
      relation's added rows, then its removed rows. The carried tables are
      globals `nr ..` of the step program, each the constant address of its
      header (type `YRef`).
    - `dump() -> i32`: the state relations' facts, as a header.
  - How `step` leaves each next table `j`, by its kind:
    - The carried table itself (`PInsRows` in place): its header address
      must be `tab_hdr j`, else trap.
    - A new array: its (ptr, count, count) goes into the header.

    **Invariant after a normal return of `step`: every byte a carried
    table's rows reference (row buffers and string bytes) lies below
    global 1.** Two rules give it (`cstep`'s epilogue):
    - When any table's row buffer ends up at or above global 1 (a new
      array, or an insertion that outgrew its capacity), its rows are
      copied into the gap (below), with room for its capacity, the header's
      ptr moved there and its fourth word set to 0 (`move_tab`); an array
      result's fourth word is always 0 (it may be a view of another
      table's rows). Only when the gap is too small does the step keep
      everything it allocated (global 1 := global 0).
    - Then, for each table whose fourth word is below its count (the
      prologue sets the word to the count; only `PInsRows` changes a
      carried table in place, only by adding rows, and it lowers the word;
      a moved or array table has 0), every string column whose bytes lie at or
      above global 1 (only rows new in this step can have such: `PInsRows`
      copies a row's (ptr, len), and the bytes stay in the tick's inputs or
      the step's scratch) is copied into the *gap* the host leaves between
      global 1 and the inputs (`step`'s argument), and the row's pointer
      patched (`keep_tabs`/`keep_tab`/`keep_str` in GirWasm.v). Global 1
      then rises by the copied bytes only. If the gap is too small (or the
      inputs are below global 1), the first rule applies instead. Found by
      `runtime/test/wasm_carried.ml` (before the fix, a row inserted in
      place read back with the next tick's bytes as its title).
    - The scan starts at the lowest row an in-place insertion wrote: the
      header's fourth word (offset 12), which the prologue sets to the
      count and `GirWasmBench.ins_fn` lowers (its merge from the end leaves
      the rows below that index as they were). Appending one row scans one
      row, not the table.
  - Memory reclaim: garbage below global 1 grows by the old buffers of
    replaced or moved tables, kept strings of rows deleted later, and
    whole arenas kept when the gap was too small.
    The host reclaims it by dump + clear + load when the carried region
    passes a threshold, and reloads after a trap, since a trapped step
    leaves the tables undefined.
  - Host sequences (`runtime/wasmrt/girwasm.ml`):
    - load: `clear`, write the state facts' image at its result (straight
      into the memory view), global 0 := past them, `load`, `reset` (its
      result is the live size).
    - step: `b` = global 1 (read through the "ctop" export, which the
      host adds to `compile_carried`'s exports; kept from the previous
      step's reclaim check), write the inputs' image at `b + gap` straight
      into the memory view (memory grown first only when it lacks room),
      global 0 := `b + gap + len` (what `reset` then `alloc(gap + len)`
      did), `step(b + gap)` through `Wasmrt.call1_i32`, decode the row
      results (`Wasmio.decode`), read global 1 for the reclaim check.
      Proposal for the compiler piece: export global 1 as "ctop" from
      `compile_carried` itself (an export changes no code); the step's
      prologue needs no change.
    - dump: `reset`, `dump`, `decode_rels`.
  - Carried tables can also be read as arrays. A branch join of a carried
    table and an array (`jc`) gives an array view: ptr and count from the
    header. The read-only table primitives (`PToList`, `PLen`, `PGet`, the
    searches, `PTabEq`) receive views, and `rmem`/`rflat` at `YA` accept
    `GRef` values. Only `PInsRows` takes the table itself.
  - Measured, module only, on the bench library (benchq headless, 2 cores,
    2 runs; before the string fix above, so the post figure did not copy
    the new row's strings; re-measured in "Server piece: status" under
    the runtime section):
    - todo-post-1000 step: 0.6–0.7 µs, against 162 µs for the full tick; the
      new row is appended in place.
    - todo-get-1000 step: 153–171 µs, against 229 µs for the full tick.
    - OCaml genh, whole path: 0.5 µs and 221–279 µs.
  - Harness issue, fixed (server piece): the suite's `OL_INCR=genh` loop
    reused the first tick's tables (immutable OCaml arrays), but the
    module's tables are the state, so for reach and report, whose state
    relations have no next rule, the second step saw the emptied state.
    `suite.exe` under `OL_GEN_KIND=w` now loads the state before every
    timed tick and checks each response; `OL_WASM_NORELOAD=1` chains the
    todo benchmarks' ticks on the module's tables instead (their state is
    kept), each response checked, and each tick compared with `ist_tick`
    under `OL_GEN=check`.

### Calling convention for primitives
- The compiler takes a `prim_lib`, with these function indices:
  - `alloc` is function 0;
  - the library's own functions `pl_funcs` are 1, 2, ...;
  - then one function per instance the program uses, in call order (not
    deduplicated yet);
  - then `reset`, then `tick`.
- `pl_inst L p ats = Some (rt, f)` gives primitive `p` on argument types
  `ats`:
  - its result type `rt` (what it must be is `prim_rt p ats`);
  - its function `f`, whose parameters are `flat_map flat ats` and whose
    results are `flat rt`.
  - `None` means the compiler refuses the program.
  Instances are found by primitive and argument types, not by name.
- The obligation is `inst_ok alloc L p ats rt f`, stated as WasmPrims states
  its theorems. In any module whose functions start with `alloc` and
  `pl_funcs L`, take `f` as function `k`. Call it with
  `step M (exec F M) (ICall k) s (rev ws ++ st)` from any state `s` whose
  arena top is `hp`, with the arguments `ws` laid out (`rflats`) below `hp`
  for the values `vs`. Then the outcome satisfies `call_spec`; a normal return
  must:
  - leave `rev res ++ st` on the stack;
  - keep the caller's locals and every global but global 0;
  - raise the arena to `hp' >= hp`;
  - keep every byte below `hp`;
  - lay out `prim_sem p vs = Some v` at `rt` below `hp'` (`rflat ... res v`).

  It may also trap or run out of fuel. When `prim_sem p vs` has a value, some
  fuel makes it not run out.
- Compiled inline, not through the library:
  - `PUn ONot`/`ONeg`;
  - `PBin` `OAdd`/`OSub`/`OMul`/`ODiv`/`OMod`/`OLt`/`OLe`/`OAnd`/`OOr`, and
    `OEq` on `YI` or `YB`;
  - `PArith`;
  - `PRowEnc`/`PRowDec`.
  Integer results are range-checked (`range_check`). `OMul` is checked by
  dividing back. `ODiv`/`OMod` are `Z.div`/`Z.modulo` built from
  div_s/rem_s, with x/0 = 0 and x mod 0 = x.
- What the suite programs ask of the library: `PArr` (list to array),
  `PToList`, `PLen`, `PGet`, `PBsearch` (first column), `PSortRows`,
  `PSortPairs`, `PMergeRows`, `PMinusRows`, `PRowEq`, `OEq` on strings,
  `OConcat`, `OShow`, `OEscape`, `OJoin` (also on `YL YBot`).
- `PInsRows` writes carried tables in place, below `hp`; its spec needs a
  frame over the tables region (not yet in `inst_ok`).

### Performance study (2026-11-07, module-only tick, OL_WASM_TICK_ONLY)
Variants are cumulative, measured with benchq (headless, 2 cores, docker
pinned to core 3, other agents active), 2 interleaved runs each, mean in µs:

| variant | todo-get-1000 | report-300x1500 | reach-200 | kind |
|---|---|---|---|---|
| base (17632dc) | 383 | 317 | 111 | |
| + inline arena bump (`alloc_into`), library allocs inline | 357 | 312 | 112 | compiler (+ library) |
| + fused concat chains, inline `PLen`/`PGet`, sorted-input fast path in sort | 274 | 281 | 104 | compiler (+ library) |
| + maps into arrays (`XFoldR`/`XRange` cons-only bodies give `YV`; outputs need no copy) | 229 | 263 | ~110 (noisy) | compiler |
| + sort/merge/minus into arrays, `PToList` = identity (library) | 274 | 264 | 99 | library: worse on already-sorted input (copies) |

For comparison, bench/wasmceiling is 16.7 (todo-get-1000) and 7.4 (report).
The compiler-level changes are adopted (d90078f): inline bump, concat
fusion, inline `PLen`/`PGet`, maps into arrays.

Where the remaining gap is: not in per-operation code quality but in the
shape of the GIR the full tick runs.
- The tick recomputes and copies every state relation: on each tick the
  `next` rules re-derive the state, and the rows are sorted (checked sorted),
  merged and turned into an array again. todo-post-1000, which renders
  nothing, costs about 160 µs per tick, about half of todo-get-1000. The
  carried in-place form (`genh`: load/step/dump, tables kept in module memory)
  removes this; it is the next compiler entry point.
- Rendering goes through many passes over the rows, each allocating, before
  the response string exists: a string per row (show, escape, concatenation),
  the collect pairs, a sort check, `group_code`'s tuples and cells,
  `rows_of_groups`, a fold to a list of strings, and finally the join. The
  ceiling writes each row once into the output buffer. Closing this needs
  either GIR-level fusion in GirGen (collect/group/fold/join) or a string
  calling convention in which a concat chain or join measures its operands
  and the string primitives write straight into the destination (`escape`
  and `show` as length + write-into pairs). Both are design decisions above
  the instruction level.

Library-quality items (for the primitives piece):
- allocate inline (bump global 0, call `alloc` only past the memory's end);
- `sort_dedup`: check strict sortedness first and return the input unchanged
  (cells), and do not copy into an array then;
- merge/minus: write the output in one pass; array outputs pay off only when
  the consumer is `PArr`;
- `show`/`escape`: write digits and escapes straight into the final buffer
  (two-phase measure + write);
- monomorphic comparisons per row type (the bench library already generates
  them per type); string equality through memcmp-style word compares;
- `join`: one length pass and one copy pass (already the case).

### The benchmark library (UNPROVED)
`theories/GirWasmBench.v` (`bench_lib`) provides WasmSub code for the
primitives above, so the backend runs end to end before WasmPrims lands. It
is not proved, no theorem uses it, and it is opt-in only (`OL_GEN_KIND=w`).
Every suite tick is checked against the interpreter (`OL_GEN=check`).
Comparison is generic over a type: it compares inline values at two
addresses, walking lists and arrays, with no recursion. Sorting is a
bottom-up merge sort on element addresses.

### Refused by `compile`
- Constants holding `GRaw`, `GRef` or `GA`.
- Integer constants outside the native range, and strings of 2^31 bytes or
  more.
- Any expression without a type: lists mixing element types, `XProj` of a
  non-tuple, a branch join that fails, an accumulator that does not reach a
  fixpoint in 4 rounds.
- A main that is not a tuple of row lists of the output types.
- Non-flat output columns.
- Any primitive the library has no instance for.
- `XCons` onto an input relation (`YV`): there is no join with cell lists.

## Validation and primitives piece: status

Branch `wasm-agree` (worktree `../outcome-lang-wasm-agree`).

- 2026-11-07: scope changed from a WasmCert agreement proof to differential
  validation plus primitives; nothing of WasmCert remains on the branch.
- Encoder `theories/WasmSubEncode.v` (trusted, table-driven: LEB128, opcode
  tables, natural alignment; `None` for offsets or data offsets >= 2^32,
  memory limits > 65536 pages, `i32.load32`/`i32.store32`). Standalone
  extraction `extraction/ExtractWasmSub.v` -> `runtime/wasmsub/wasmsub_core.ml`.
- `runtime/test/wasmsub_agrees.ml` (in `dune test`): random typed programs,
  run through runtime/wasmrt (wasmtime 37.0.3) in ol-dev:wasmrt; each module
  exports `run : () -> ()` which calls the generated entry and stores its
  results and globals in memory, so the outcome is compared through memory;
  `wasm-tools validate` when on PATH; each part skipped with a notice when its
  tool is missing (plain ol-dev:par).
- 15,000 random programs (3 seeds x 5,000) agree with wasmtime 37 and pass
  `wasm-tools validate`; deliberate mutations of the semantics (shr_s, load
  sign extension) and of the encoder (extend_s opcode) are each caught.
  Corner raised: memory.grow may fail in a real engine at any time; WasmSub
  stays deterministic and no theorem may depend on a grow succeeding.
- `theories/WasmPrims.v`: `f_strcmp` (byte loop), `strcmp_call`/`strcmp_str`:
  calling it on two strings in memory returns `Order.str_cmp` as -1/0/1;
  Print Assumptions closed. Convention used: `(ptr, len)` i32 pairs,
  `bytes_at m p bs` (in bounds, ending below 2^32).
- `f_rowcmp kstr ks` / `rowcmp_call`: rows of int (8 bytes), bool (4) and
  string (ptr, len: 8) columns inline at two i32 pointers; returns
  `rows_cmp` (= `Rules.vals_cmp` on the column values) as an i64 -1/0/1;
  unrolled per column, strings through `f_strcmp`. Provisional column
  relation `fval_at`/`row_at` over explicit column offsets (WasmCodec's
  `row_layout` gives them); to be bridged to GirWasm's `rmem` once final.
- `f_rbsearch krow rs` / `rbsearch_call` (PRBsearch): table `(p, n)` of
  `rs`-byte rows, key row pointer; returns `rbs` (the same halving as
  `Gir.gbs` with `row_below`, mid = lo + (hi - lo)/2, no wrap) as an i64,
  calling `f_rowcmp`. Fuel: halvings + longest string + 2.
- `f_tabeq krow rs` / `tabeq_call` (PTabEq): two `(ptr, count)` tables;
  returns `tabs_eqv` (= `Gir.tabs_eqb` by row comparison) as an i32 0/1.
- All four call theorems (`strcmp_str`, `rowcmp_call`, `rbsearch_call`,
  `tabeq_call`): Print Assumptions closed. `bash build.sh -j4` passes.
- Next, waiting on GirWasm.v's committed `alloc` spec and list-cell layout:
  merge/minus of sorted row lists, sort rows/pairs, PInsRows, and the string
  operators (OConcat, OEscape, OShow), which all allocate in the arena; then
  bridge `fval_at`/`row_at` to GirWasm's `rmem`/`rflat` and state each
  primitive as `inst_ok`. PBsearch (first-column search with `upper`) is the
  same loop as `f_rbsearch` with a one-column compare.
- PBsearch (`theories/WasmPrimsSearch.v`): `pbsearch_FI`/`_FB`/`_FS` for int,
  bool and string keys, `upper` or not; a generic halving function
  `f_bsearch_gen` with a per-kind row test and entry points `f_pbs_*` with
  the primitive's own parameters. Closed.
- Arena primitives (`theories/WasmArena.v`, `WasmShow.v`): OConcat
  (`concat_call`, overflow of la+lb traps) and OShow (`show_call`, bytes of
  `Expr.show_int`), stated against `alloc_ok M ka`, which
  `theories/WasmArenaAlloc.v` discharges from `GirWasmAlloc.alloc_spec` for
  function 0 = `GirWasm.alloc` (`alloc_ok_0`); `concat_call_alloc` and
  `show_call_alloc` carry no hypothesis, Print Assumptions closed.
  `f_concat 0` and `f_show 0` have the bench library's signatures
  (`concat_fn`, `show_fn`: alloc at function 0, same params and results), so
  they can replace those entries directly.
- `theories/WasmLib.v` (branch wasm-prims): the proved library
  `proved_lib` (`pl_funcs = [f_strcmp]`, so `f_strcmp` is module function
  1) and `proved_lib_ok : lib_ok GirWasm.alloc proved_lib`, Print
  Assumptions closed. Instances not listed as bridged below answer `None`.
  Bridging lemmas: `call_spec_fuel` (a `call_spec` from some fuel on holds
  for all fuel, by `step_mono`), `str_at_bytes`/`bytes_str_at`
  (`GirWasm.str_at` <-> `WasmPrims.bytes_at`), `rflats1`/`rflats2`,
  `rflat_YS`/`rflat_YI` (argument shapes), `arena_after`.
  `WasmArena.alloc_res` (and `concat_call`/`show_call`) now also give
  `hp' <= mem_size m'` and `mem_pages m' <= max_pages`, which the result's
  `arena` needs.
- Instances calling helpers: an instance cannot call another instance (its
  index depends on the program), so a helper must be in `pl_funcs` (fixed,
  type-independent) or inline. Row comparisons depend on the row type, so
  they are inlined into each instance that needs them (search, table
  equality, merge, sort); only `f_strcmp` is a library function.

Per primitive (proved = against the value spec; bridged = `inst_ok` in
`proved_lib`; replaces = the `bench_inst` entry can be dropped for these
argument types):

| primitive | argument types | proved | bridged | replaces bench |
|---|---|---|---|---|
| `PBin OConcat` | `YS; YS` | yes (`concat_call`) | yes (`concat_inst`) | yes (same signature; still calls `alloc` instead of the inline bump) |
| `PUn OShow` | `YI` | yes (`show_call`) | yes (`show_inst`) | yes (same; digit loop not yet split from the allocation) |
| `PBin OEq` | `YS; YS` | yes (`f_streq`: unequal lengths answer 0 at once, else `f_strcmp` = 0) | yes (`streq_inst`) | yes for `YS` (`f_strcmp` word at a time since 2026-11-08) |
| `PRowCmp` | `YT ts; YT ts`, flat `ts` | yes (`WasmRows.cmpb_spec`, inline block) | yes (`rowcmp_inst`) | yes for flat rows |
| `PRowEq` | `YT ts; YT ts`, flat `ts` | yes (`cmpb` then eqz) | yes (`roweq_inst`) | yes for flat rows |
| `PLen` | `YA te`, `msize te > 0` | yes | yes (`len_inst`) | yes (now compiled inline anyway) |
| `PArr` | `YV te` | yes (identity) | yes (`arr_id_inst`) | yes |
| `PUn OStrLen` | `YS` | yes | yes (`strlen_inst`) | yes |
| `PRBsearch` | `YA (YT ts); YT ts`, flat `ts`, `msize > 0` | yes (`WasmSearch`, on `Gir.gbs` itself) | yes (`rbs_inst`, `f_rbs`) | yes for these types (table may be a carried view, `GRef`) |
| `PBsearch` | `YA (YT (t0 :: _)); t0`, `t0` in int/bool/str, `msize > 0` | yes (`WasmSearch.kcmpb`: first column against the key in locals, no allocation) | yes (`pbs_inst`, `f_pbs`) | yes for these types |
| `PTabEq` | `YA (YT ts); YA (YT ts)`, `cmp_row` columns; or one side `YA YBot` | yes (`WasmPrimTabEq`, 2026-11-20: counts, the same rows pointer at once, else a loop with the inline `cmpbL`; the value of a row against itself by two runs of one block) | yes (`tabeq_st` in `st_inst`: `tabeq_rows_inst`, `tabeq_counts_inst_l`/`_r`, `tabeq_st_okF`) | no bench entry (replaced the unproved OCaml instance of `girwasm.ml`) |
| `PMergeRows`, `PMinusRows` | `YV (YT ts); YV (YT ts)`, flat `ts`, `0 < msize < 2^32` | yes (`WasmMergeV`: one pass into one allocation of `ca + cb` rows, rows copied by `copy_row_w` (i64 load/store pairs, since the sixth holder), the rest of an input in one `memory.copy`; a trap when the output is 2^32 bytes or more) | yes (`mergev_inst`, `f_mergev`; result `YV (YT ts)`) | yes for `[YV; YV]` (the bench entry's `YL` argument cases are not covered; the older two-pass `YL` design in `WasmMerge` is superseded) |
| `PSortRows` | `YL (YT ts)` -> `YV (YT ts)`, flat `ts`, `0 < msize < 2^31` | yes (`WasmSortV` + `WasmSortCall`: the count/sortedness pass `ph1_loop`, the copy pass `ph2_loop`, the call `sortv_run` (sorted input: X returned; otherwise `outer_loop`, then `sort_dedup_eq`), all generic in the element type and its comparison block) | yes (`sortrows_inst`, `f_sortrows ts = f_sortv (YT ts) (cmpb 1 0 2 8 ts)`) | yes for flat rows (the bench entry's generic compare and bottom-up sort on addresses replaced); rows copied by `copy_row_w` in the copy pass and the merge steps (sixth holder); the per-cell count check stays until the list length bound lands |
| `PSortPairs` | `YL (YT [YT kts; vt])`, flat `kts`, `vt` flat or a pair of flat columns (`WasmPairs.flat_val`, since the seventh holder), `0 < msize < 2^31` | yes, as a plain sort (`WasmPairs`: `pcmpb` = key columns then the value; `pair_cmp` a strict order on `good_pair`; `sortpairs_inst` through `sortv_run`) | yes (`sortpairs_inst`, `f_sortpairs`) | yes for these types; the hash grouping: its value-level core is `theories/WasmGroup.v`, section `GroupCore` (`gkeys`, `grp`, `gemit_ok`: grouping, then sorting the keys and each group, is `sort_dedup pair_cmp`), the Wasm hashing side not yet written (plan in the sixth holder's notes below) |
| `PUn OEscape` | `YS` | yes (`WasmEscape.escape_call`: a counting pass, the argument itself when nothing needs escaping, else one allocation and a pass of byte or entity stores; `escape_bytes`: the bytes are `flat_map esc_b`) | yes (`WasmStrInst.escape_inst`, `f_escape 0`) | yes |
| `PUn OJoin` | `YL YS` | yes (`WasmJoin.join_call`: one length pass (a trap past 2^32 - 1), one allocation, one `memory.copy` per string) | yes (`join_inst`, `f_join 0`) | yes for `YL YS` (not `YL YBot`) |
| `PUn OParseInt` | `YS` | yes (`WasmParse.parse_call`, optional minus, leading digits, zero if none; overflow traps; includes `int_min`) | yes (`parse_inst`) | yes |
| `PBin OPrefix` | `YS; YS` | yes (`f_prefix`, length guard then `f_strcmp` on the first argument's length) | yes (`prefix_inst`) | yes |
| `PUn OCharLen` | `YS` | yes (`WasmCharLen.charlen_call`, counts non-continuation bytes exactly as `Expr.char_count`) | yes (`charlen_inst`) | yes |
| others (`PGet`, `PToList`, `PArr` on `YL`, `PCmp`, `PInsRows`) | | no | no | no |
| `PUn OLower` (server piece, for Friendzi) | `YS` | no | no | no (bench only: `lower_fn`) |
| `PUn OChars` (server piece, for Friendzi) | `YS` | no | no | no (bench only: `chars_fn`, cells of one-byte strings pointing into the source) |
| `PBin OEq` on lists whose element types join (server piece) | `YL a; YL b` | no | no | no (bench only: `cmp2_fn (YL (join a b))`; the result type is the bench entry's own, `prim_rt` refuses unequal types) |
| `PUn OParseInt` (server piece, corpus) | `YS` | no | no | no (bench only: `parse_int_fn`; traps past [0, 2^62 - 1] before the sign) |
| `PUn OCharLen` (server piece, corpus) | `YS` | no | no | no (bench only: `char_len_fn`) |
| `PUn ORev` (server piece, corpus) | `YL te` | no | no | no (bench only: `rev_fn te`, new cells, elements copied) |
| `PBin OPrefix` (server piece, corpus) | `YS; YS` | no | no | no (bench only: `prefix_fn`) |
| `PBin OByte` (server piece, corpus) | `YS; YI` | no | no | no (bench only: `byte_fn`) |
| `PBin OSlice` (server piece, corpus) | `YS; YT [YI; YI]` | no | no | no (bench only: `slice_fn`, a view of the argument's bytes) |
| `PBin OFind` (server piece, corpus) | `YS; YT [YS; YI]` | no | no | no (bench only: `find_fn`) |
| `PBin ORepeat` (server piece, corpus) | `YS; YI` | no | no | no (bench only: `repeat_fn`; traps past 2^31 bytes) |
| `PBin OSplit` (server piece, corpus) | `YS; YS` | no | no | no (bench only: `split_fn`, pieces are views of the argument's bytes) |
| `PInsRows`'s header word (server piece) | `YRef r; YL/YV` | no | no | no (bench `ins_fn` also lowers the header's word at offset 12 to the lowest row it wrote) |

Primitives piece, 2026-11-08 (branch wasm-prims, fifth holder):
- `f_strcmp` (the library's function 1, under every string comparison:
  `cmpb`, `kcmpb`, merge/minus, search, sort, `f_streq`) is word at a time:
  `word_loop` compares the two 8-byte words at the index while both strings
  have 8 more bytes (`la - i < 8` as the exit test, so no wrap), skips them
  when equal, and leaves the rest to the byte loop from that index
  (`word_loop_spec`; `le_Z_inj` turns equal words into equal bytes;
  `bytes_cmp_app` drops the equal prefix). Unaligned `i64.load`s are
  allowed in WasmSub and in wasm. Per 8 equal bytes: 25 instructions
  instead of 8 x 30. `strcmp_call`'s statement is unchanged, so no client
  proof moved. `f_streq` first answers 0 when the lengths differ.
- The module did not use the proved library: the runtime compiles with
  `GirWasmBench.bench_lib`. `WasmLib.mixed_lib` (extracted) answers every
  instance `proved_inst` has with the proved function and the others with
  the bench entries (they call only `alloc`, so the extra library function
  `f_strcmp` at index 1 does not disturb them). `OL_WASM_LIB=proved`
  selects it in `girwasm.ml` (`blib`); the default is still the bench
  library until the A/B timings are in.
- `WasmSortV`'s comparison hypothesis `Hcmp` now asks for
  `N.to_nat lim + 1 < F` (it was `lim < F`, which `cmpb_spec`, needing
  `exec (S F)` with `lim < F` for `f_strcmp`, cannot meet; found when
  instantiating it for rows).
- `theories/WasmCopy.v`: `copy_words d s k off`, `k` pairs of
  `i64.load`/`i64.store` at constant offsets, has the effect of
  `memory.copy` of `8 k` bytes on disjoint regions (`copy_words_run`,
  pointwise: memories are functions, so the result is stated as
  `forall x, mem_bytes m' x = copy_bytes ...`). Rows have sizes that are
  multiples of 8; replacing `copy_row`'s `memory.copy` (a call into the
  engine in wasmtime) in the merge and sort steps by it is the next step:
  `WasmMergeV.iter` and `WasmSortV.iterg`/`push_row` need their invariants
  restated up to pointwise-equal memories.
- Hash grouping core for `PSortPairs` and the fusion piece's
  `PGroupFold`: reserved as `theories/WasmGroup.v`, section `GroupCore`
  (Fibonacci hash over the key row's words, linear probing over slots in
  the arena, a used-slot list, the distinct keys sorted with
  `WasmSortV`'s generic passes); not written yet. `PSortPairs` is proved
  meanwhile as a plain sort (`WasmPairs`).
- Checks (2026-11-08, `OL_WASM_LIB=proved`, every tick compared with the
  interpreter): the suite (todo-get-10/1000, todo-post-1000, reach-200,
  report-300x1500, carried kind) agrees, and Friendzi
  (`fzprof friendzi.ol 20 6 2`, `OL_GEN=check FZ_INCR=check`) runs its 438
  ticks through the generated code, all equal to `tick`.
- Friendzi A/B (`fzprof friendzi.ol 50 8 2`, `OL_GEN=1 FZ_INCR=1`, benchq
  headless 2 cores, 3 alternating runs, machine loaded; median tick ms per
  event, bench library / `OL_WASM_LIB=proved`): start 1.740 / 1.062,
  report 1.319 / 1.107, open 0.802 / 0.385, add_game 1.291 / 0.722, join
  1.086 / 0.509. Two of the three proved runs were 1.4-2.6x faster on every
  event, the third was slower than its neighbours on both sides (load).
- Handoff (primitives piece, after the fifth holder), in order:
  1. `copy_row` -> `WasmCopy.copy_words` (no `memory.copy` per row) in
     `WasmMergeV.mv_body` and `WasmSortV.mvg`, and `ph2_body`'s copy:
     restate `iter`/`iterg`/`push_row`/`pre_snoc` for a memory `m'` with
     `forall x, mem_bytes m' x = copy_bytes ...` (the invariants are
     pointwise, so an extensionality lemma per predicate suffices), and
     prove `msize (YT ts) mod 8 = 0` (`msize` is `up 8 _`).
  2. Drop `ph1_body`'s count check (`n = 2^32 - 1` traps) when the list
     length bound lands on wasm-backend.
  3. `WasmGroup.GroupCore` (reserved name) and `PSortPairs` through it.
  4. Flip `blib`'s default in `girwasm.ml` to the proved library once the
     timings agree; then OEscape, OJoin, PGet, PToList, PArr on YL, PCmp,
     PTabEq (value proof in WasmPrims, needs the inline `cmpb`).
  Proof pitfalls met this round: `cbn` never unfolds `with_locals`;
  `try unfold a, b` does nothing when `b` is absent (unfold them
  separately); `destruct (Z.eqb_spec x y)` already replaces `x =? y` in
  the goal; `N.of_nat 8` in a `cbn` list becomes a `Pos.succ` chain that no
  hypothesis matches; a section `Let sz` blocks `rewrite` with lemmas
  stated on its body (`change (Z.of_N (msize te)) with sz in H`);
  `comparison` destructs as Eq, Lt, Gt; keep `left`/`right` until the
  inductive hypothesis has said trap or not; never name a variable `S`.

Primitives piece, 2026-11-08 (branch wasm-prims, sixth holder):
- Rows are copied by `WasmCopy.copy_row_w sz d s ds` (`sz / 8` pairs of
  `i64.load`/`i64.store` at constant offsets, the source `ds` bytes further
  than the destination) instead of `memory.copy` (a call into the engine
  in wasmtime) in `WasmMergeV.mv_body`, `WasmSortV.mvg` (both through
  `copy_row`) and `WasmSortV.ph2_body` (the cell's element at +8). The
  bulk copies (the rest of an input, Y back to X) stay `memory.copy`.
  - `WasmCopy.cwm m Da Sa k off` is the memory after the copy, as a
    function, so the run rewrites (`copy_words_eq`, `copy_row_w_eq`)
    instead of producing an existential; `cwm_row` (disjoint regions:
    pointwise `copy_bytes`), `cwm_lo` (bytes below the destination keep),
    `cwm_in` (a destination byte whose source byte is below the
    destination is that byte: the cell element's padding may reach past
    the arena top, so the sort's copy pass uses this, not disjointness),
    `copy_row_w_trap` (a source word outside the memory traps), and
    `msize_YT_mod8` (`msize (YT ts)` is a multiple of 8).
  - The invariants are pointwise in the memory, so the merge steps use
    `pre_snoc_w`/`push_row_w` (the `copy_bytes` lemmas for any memory equal
    to that copy pointwise). The generic sort sections (`MergeG`, `SortG`,
    `Ph2`, `Call`) take `Hm8 : msize te mod 8 = 0` after `Hszb`;
    `sortv_run`'s callers pass `msize_YT_mod8`.
  - Pitfall: `cbn` leaves `with_locals` folded, so the rewrite of the copy
    needs `unfold with_locals` first (`cpy`/`cpyg` tactics).
- GroupCore (`theories/WasmGroup.v`, section `GroupCore`), the value-level
  core that the hash grouping refines and that the fusion piece's
  `PGroupFold` can use:
  - parameters: `P` (the elements), `key : gv -> gv`, `kc` (a strict total
    order on the keys of `P` elements), `cmp` (a strict total order on
    `P` elements that refines `kc`: `kc (key a) (key b) = Lt -> cmp a b =
    Lt`, hypothesis `Hlex`);
  - `gkeys l = sort_dedup kc (map key l)`: the distinct keys, sorted;
  - `grp k l = filter (key = k) l`: a key's elements in input order (a
    right fold over it runs in descending index order, as `PGroupFold`
    asks);
  - `gemit l = flat_map (fun k => sort_dedup cmp (grp k l)) (gkeys l)`;
  - `gemit_ok : Forall P l -> gemit l = sort_dedup cmp l` (by
    `WasmSortV.sort_dedup_eq`: the emitted list is strictly sorted and has
    the input's elements). For `PSortPairs`: `key (GT [k; v]) = k`,
    `kc = row_cmp`, `cmp = pair_cmp`, `P = good_pair`.
  - Not yet the Wasm side. Plan (for whoever continues): one pass over the
    cells counts them (`ph1`); one allocation of `cap = 2^ceil(log2 2n)`
    i32 slots (zeroed: `memory.fill`), an i32 `next` per element, and the
    key array; per cell, hash the key row's 8-byte words (Fibonacci:
    `h = (h xor w) * 0x9E3779B97F4A7C15`, slot `h >> (64 - log2 cap)`),
    probe linearly comparing keys with `WasmRows.cmpb` on the key columns;
    an empty slot takes the element (its index + 1) and pushes the slot on
    the used list; a match links the element into that key's chain. The
    invariant over the slots: each used slot holds the first element of a
    distinct key, its chain is `grp k l` (reversed while built, so prepend
    gives input order at the end, or append with a tail pointer), and no
    key's element sits past an empty slot of its probe sequence (needed
    only for completeness of the lookup; the proof can avoid it by
    proving: whatever slot the probe ends on, the key found equals the
    element's key, and a key is claimed once because the probe from its
    hash meets its own slot before any empty one). Then sort the used
    slots' keys with `WasmSortV`'s generic passes (`te` = a key reference,
    `cmpi` = `cmpb` through the reference), and for each key in order sort
    its chain's values (`f_sortv` on the value) and emit `(key, value)`
    rows. The refinement is then `gemit_ok`. The hash itself is never
    needed in the proof (any slot choice is correct); only termination of
    the probe (a free slot exists: `cap > n`) is.
- Default flipped: `girwasm.ml`'s `blib` is now `WasmLib.mixed_lib` (the
  proved instances first, the bench library only for instances not proved
  yet); `OL_WASM_LIB=bench` selects the bench library alone for A/B runs.
  Timings: the fifth holder's Friendzi 50x8 A/B (benchq headless, other
  agents' work on the machine, alternating runs) had the proved-first
  library faster on every event (tick ms bench/proved, run 1: start
  2.74/1.06, report 2.05/0.76, open 0.86/0.34, add_game 2.21/0.72, join
  1.20/0.45; run 2: 1.74/0.77, 1.32/1.11, 0.80/0.39, 1.29/0.71,
  1.09/0.51); the suite A/B was within noise either way (todo-get-1000,
  report-300x1500, reach-200). Agreement after the flip, with the
  copy_words change in (2026-11-08, default library, every tick checked):
  - `suite.exe` with `OL_INCR=genh OL_GEN=check OL_GEN_KIND=w`: all six
    benchmarks reloading and chained (`OL_WASM_NORELOAD=1`), no
    difference reported;
  - `gen_server` (`OL_GEN=check`): todo, rooms, timers, carried and in
    place, the trap program (39 steps trap before the insertion) and the
    injected failures after insertion (53): every tick agrees;
  - Friendzi `fzprof friendzi.ol 20 6 2` with `OL_GEN=check
    FZ_INCR=check`: 438 ticks, all equal to `tick`, all 438 through the
    generated code.
- Handoff (primitives piece, after the sixth holder), in order:
  1. GroupCore's Wasm side (plan above) and `PSortPairs` through it,
     bridged as `sortpairs_inst` is now (`gemit_ok` gives the value).
  2. OEscape (256-byte class table, inline entity stores), OJoin (one
     length pass, one copy pass), PGet, PToList, PArr on `YL`, PCmp,
     PTabEq bridged (needs the inline `cmpb`), the `YL`-argument
     merge/minus instances; inline bump allocation in concat/show; show's
     digit loop apart from its allocation.
  3. The corpus piece's nine bench-only entries (OParseInt, OCharLen, ORev
     on `YL te`, OPrefix, OByte, OSlice, OFind, ORepeat, OSplit; rows in
     the table above): parse_int first (six corpus programs), then prefix
     and char_len.
  4. `PInsRows` stays blocked on the compiler-side frame (proposal below);
     the sort's per-cell count check stays until the list length bound
     lands.


Primitives piece, 2026-11-08 (branch wasm-prims, seventh holder):
- `PSortPairs` values may now be an ol pair of flat columns (`YT [a; b]`,
  `WasmPairs.flat_val`, `vcols`): report-300x1500's two collects (values
  `(int, int)` and `(int, str)`) were bench-only before; `pcmpb_spec`
  compares the value's columns (`val_flds`, `vform_cmp`: `vals_cmp` of the
  columns is `value_cmp` of the `VPair`), `val_reloc`, `val_dec`.
- `OEscape` and `OJoin` proved and bridged (table above; `WasmEscape.v`,
  `WasmJoin.v`, `WasmStrInst.v`); both in `proved_inst`, so the default
  library runs them (todo-get uses both). Proof notes: `app1`/`to_app1`/
  `fin_app1` (WasmEscape) wrap a call theorem's `o = OTrap \/ exists ..., o =
  ...` goal so symbolic execution sees one copy of the step; loops in a
  constant `IBlock`/`ILoop` definition (`p1blk`), and `unfold body at 1`
  after `cbn [step]` so the loop's continuation keeps the folded body;
  protect an `ICall` with `remember` before a `cbn [step]`-tactic; the
  byte-table facts are `destruct b; vm_compute` lemmas (256 cases, fast).
- GroupCore's Wasm side: written as code, NOT proved. `WasmGroupV.f_groupv`
  (the hash grouping as planned: count/sortedness and copy as
  `f_sortv`; slots `cap = 2n`, Fibonacci hash, linear probing with a probe
  budget that traps, chains in input order, a used-slot list `K0` of
  (key, slot) rows sorted by `outer_body` on `YT [YT kts; YI]`, the
  chains emitted in key order into Y (a trap if Y overflows), Y copied
  back and sorted by `outer_body`, a single scan when each key's values
  came in order). It is extracted and selectable for measurement only:
  `OL_WASM_GROUP=1` (grouping) / `=2` (the proved plain sort) override the
  library's `PSortPairs` entry in `girwasm.ml` (UNPROVED path, off by
  default). `runtime/test/prims_wasm_agree.ml` (a `dune test`, skipped
  without wasmtime) runs it against `f_sortpairs` and `List.sort_uniq`
  through wasmtime. Measured (benchq headless 2 cores, 5 interleaved runs,
  report-300x1500 module-only step, µs, medians): bench entry ~229, hash
  grouping ~195, proved plain sort ~203. So grouping buys ~4% over the
  plain sort on report; the plain sort with pair values (now proved and
  the default) buys ~11% over the bench entry. Proof plan, simplest found
  (the correctness argument needs no hash facts): the output is sorted by
  the final `outer_loop` whatever the grouping does, so only "the emitted
  pairs are the input's pairs as a set, at most n of them" is needed:
  invariant over the hash pass = every processed index is reachable from
  the slot of some `K0` row along `next` (indices strictly increase along
  a chain), every nonzero slot is in `K0`; `K0` rows are `good` copies of
  key rows plus an int; the key sort is `outer_loop` with
  `m0 :=` the memory after `K0`, `hp0 := K`'s start (so `K0` is copied to
  `K` first); then the emit pass. Locals: the 16 of `SL`, `outer_loop`
  keeps 10, 14 (X) and 15 (n). `PGroupFold` would reuse the hash pass and
  the key sort and replace the emit pass by a per-group fold.
- Checks with this commit (default library, every tick compared):
  `prims_wasm_agree`; suite reload and chained, all six, `OL_GEN=check`;
  `gen_server`; Friendzi `fzprof friendzi.ol 20 6 2` with `OL_GEN=check
  FZ_INCR=check`: 438 ticks, all equal, all through the generated code.
  Not benchmarked after the escape/join change (wrap-up); module-only steps
  seen in the check run (loaded machine): todo-get-1000 175 µs, report
  242 µs.
- Handoff, in order: (1) finish `WasmParse.v.wip` (`pi_loop` and
  `parse_call` written; it failed at `parse_digits_pd`'s
  `nat_of_ascii_byte` step: prove `Z.of_nat (nat_of_ascii c) = Z_of_byte
  (byte_of_ascii c)` by `destruct c as [[] [] [] [] [] [] [] []];
  reflexivity` instead), then `parse_inst` (drafted in this holder's
  history: bridge as `escape_inst`, `prim_sem` is `Some (GI _)` by
  `in_range`), add to `proved_inst`; (2) `OPrefix` (call `f_strcmp` on
  `(pa, la, pb, la)` after `la <= lb`, as `f_streq`), `OCharLen`; (3) the
  footprint conclusion the F2 agent will specify for mergev/sortrows/
  sortpairs (coordinator's note: a separate lemma, existing `inst_ok`
  proofs untouched); (4) GroupCore's proof (plan above) only if the 4%
  is wanted; (5) the rest of the old queue (PGet, PToList, PArr on YL,
  PCmp, PTabEq, YL merge/minus, inline bump in concat/show, ORev, OByte,
  OSlice, OFind, ORepeat, OSplit).

Primitives piece, 2026-11-08 (branch codex-wasm-prims, eighth holder):
- Item 1: separate provenance companions, original call theorems unchanged.
  `WasmMergeOrigin.MergeOrigin.mergev_run_origin` and
  `WasmRowOrigin.RowOrigin.sortv_run` retain a ghost predicate
  `origin : N -> gv -> Prop` at every copied row's original address.
  Their proofs replay the existing copy/merge/sort invariants; the code
  and the old `crow`/`good` definitions are unchanged.
  `WasmOrigin.mergev_call_origin` specializes this to either argument's
  array index and gives full byte equality, `src + msize <= hp`, and a
  result at `hp`. `sortrows_call_origin` / `sortpairs_call_origin` give
  `hp <= Z.to_N p` and each result row's source list cell, its original
  `rmem`, and equality for `i < msize` with `src + i < hp`.
- Padding caveat for F2: the existing `cells` / `rmem` preconditions bound
  links and fields, not trailing row padding (e.g. `YT [YB]` reads four
  bytes but has size eight). Thus the unconditional full-row copy request
  needs a full-row-bounds premise for lists. `WasmOrigin.good_full_copy`
  supplies exactly that corollary. The conditional equality above covers
  every field read, which is sufficient for the footprint obligation.
  `cells_nth_origin` recovers any source row's argument predicate.
- `WasmEscape.escape_call_origin` retains `hp <= q` or
  `q = pa /\ flat_map esc_b A = A`; `WasmJoin.join_call_origin` exposes
  the result's fresh address. All companion call theorems and the source
  lemmas print `Closed under the global context`.
- Footprint bridge infrastructure: `WasmRowFoot.rY_inline_reloc` handles
  inline scalars/strings and nested records (including pair-valued
  collects); `copied_array_fsY` turns fresh arrays of provenance witnesses
  with `origin := rY a b m hp te` into `fsY`. Both closed.
- Validation: `OL_GEN=check dune test` passed, including `gen_server`,
  primitive agreement, and 2,000 Wasm/wasmtime comparisons. All six suite
  cases agree in reload and chained modes (`OL_WASM_FUSE=0`); run the
  suite from the repository root, since it opens `bench/app.ol` there.
  The current external Friendzi source fails its static `pname` length
  property at rule 501 before any tick runs. Its existing `FZ_NOPROVE=1`
  profiling option checked all 438 ticks: all equal, all 438 through
  generated code, no reported traps. The Friendzi checkout is not modified.
  Whole Rocq tree (`-j4`) passed, followed by an explicit assumption audit
  of all new call entry points, both footprint relocation lemmas, and
  `CostAgg.apply_agg_c_le`: all closed. Infrastructure/proof fixes needed:
  first attempt hit a Docker daemon I/O timeout before compilation;
  `CostAgg.apply_agg_c_le` then hit its existing 120-second timeout at X4.
  The X4 `nia` now sees only the abstract numeric variables and `Lg2`
  (`clearbody n Lg; clear - Lg2`); its statement is unchanged. This is the
  only unrelated proof file touched by this item.
  Runtime image `ol-dev:wasmrt` lacks `digestif` required by the merged
  crypto code: `opam install --switch=5.3.0+flambda -y digestif` in the
  temporary container supplies it. No runtime default has changed.
- Item 1 committed as `54e32f3` (whole tree green, checks above).
- Item 2: `WasmLibFoot.escape_instF`, `join_instF`, `mergev_instF`,
  `sortrows_instF`, `sortpairs_instF`, and
  `proved_lib_okF : lib_okF GirWasm.alloc proved_lib` are closed.
  `foot_lib := proved_lib`; compatibility names `foot_ready` (always
  true), `foot_inst`, `foot_lib_ok`, and `foot_lib_okF` remain.
  Merge/sort instantiate the ghost source predicate with the argument's
  `rY`; `copied_array_fsY` gives the result. No `GirWasm.v` or `WasmSub.v`
  changes. Whole tree passed again. The second agreement pass also passed:
  `OL_GEN=check dune test --force` (including `gen_server`), all six suite
  cases reload/chained, and Friendzi 438/438 checked and generated ticks
  with the same documented `FZ_NOPROVE=1` caveat. Commands are in this
  worktree's `scratch/prims_agree.sh`; log `scratch/prims-agree.log`.
  Every command ran through the shared build lock. These are agreement
  runs on a machine also building other pieces, not benchmark results.
- Next: item 3 is unchanged: `WasmParse.v.wip` is still outside the
  project; finish its byte/ascii lemma by bit destruction as in the
  seventh handoff, then `parse_inst`, `OPrefix`, `OCharLen`. Its draft
  conservatively traps on `int_min` (magnitude exceeds `int_max`), so
  decide whether to retain that documented fallback or extend the bound.
  These three new primitives return scalars, so `inst_okF_scalar` already
  covers their footprint side when they enter `proved_inst`.
  Item 4 is untouched. No corpus rerun or performance measurement.

Primitives piece, 2026-11-08 (branch codex-wasm-prims, ninth holder):
- Recovery/item 1: finished the interrupted F1 merge as `60bf981` after
  a whole-tree build. The escape/join footprint instances were already
  committed in `3d70358`: `escape_instF`, `join_instF`, and
  `proved_lib_okF : lib_okF GirWasm.alloc proved_lib` are closed;
  `foot_lib` is only a compatibility alias. The newer carried library
  specializations use `proved_lib` directly. No extra instance is needed.
- Preserved the interrupted parse/prefix/charlen changes separately while
  recovering the merge; their completion and validation follow below.
- Recovery checks: runtime build passed using worktree-local `digestif`
  1.3.1 and `eqaf` 0.10 (`scratch/runtime-deps`, `OCAMLPATH`), because the
  shared runtime image lacks them. `OL_GEN=check dune test` passed after
  rerunning its one failed timing assertion (`delegation_test/impl_checks`)
  with `-j1`; the original parallel run was concurrent with the whole
  Rocq rebuild. `gen_server` and the Wasm agreement tests passed. All six
  suite cases agree in reload and chained modes. Friendzi's normal command
  still fails the existing rule-501 `pname` length property; with its
  documented profiling option `FZ_NOPROVE=1`, all 438 ticks agree with
  `tick` and `ist_tick`, all through generated code. Friendzi was mounted
  read-only for that run. These are agreement checks, not benchmarks.
- Recovery merged the newer carried contracts in `5622c63` after another
  whole-tree build. The footprint/library assumption audit (including the
  carried load/dump specializations) printed `Closed under the global
  context` for all ten checked entry points. `_CoqProject` retains every
  integration entry exactly once, in integration order.
- Item 2: retained and completed the interrupted `WasmParse.v` and
  `WasmCharLen.v` work and the `parse_inst`, `prefix_inst`, `charlen_inst`
  bridges in `WasmLib.v`; all three are selected by `proved_inst`.
  `parse_call` follows `Expr.parse_int`: optional minus, leading decimal
  digits, zero if none; the magnitude bound is `int_max + neg`, so both
  endpoints are accepted and an out-of-range value traps. `prefix_inst`
  guards the lengths then calls `f_strcmp` on `(pa, la, pb, la)`.
  `charlen_call` counts bytes whose top two bits are not `10`, including
  arbitrary byte strings, exactly as `Expr.char_count`. The new scalar
  footprint names are `parse_instF`, `prefix_instF`, `charlen_instF`;
  `proved_lib_okF` continues to cover the whole library. Extraction was
  regenerated, not hand edited.
- Item 2 checks: whole Rocq tree green; explicit assumption audit of the
  byte/value bridges, both loops/calls, all six instances, both library
  theorems and carried load specializations: all 16 closed. Runtime build
  and `OL_GEN=check dune test -j1` passed (including `gen_server`);
  `prims_wasm_agree` now has 2,584 parse/prefix/charlen comparisons with
  `prim_sem`, including integer bounds, all 256 bytes, random strings,
  and prefix lengths across word boundaries. All six suite cases agree
  reload/chained. Friendzi again agrees on 438/438 checked/generated ticks
  with the documented `FZ_NOPROVE=1` caveat. Logs: `scratch/round9-text-agree.log`
  and `scratch/round9-text-assumptions.log`. Corpus results are below.
- Item 2 committed as `4fd5016`. Corpus rerun: 17/18 programs accepted,
  633/633 generated/checked events in each fusion setting, no traps and
  matching outputs. Epochs reaches module validation but fails an i32/i64
  check; the bench-only library reproduces it. The Corpus section records
  the exact result, including fallback coverage and loaded-machine times.
- Item 3 is **partial**, in the new `theories/WasmInsRows.v` (in the
  project after `GirWasmCarriedInsFoot.v`). No runtime insertion code changed:
  - `ins_fn_empty_l_normal` / `ins_fn_empty_v_normal`: any normal call of
    the actual bench `ins_fn` with an empty list/vector returns the original
    state and table handle, for arbitrary row type and scratch locals.
  - `pins_post_nil`, `pinsrows_empty_l`, `pinsrows_empty_v`,
    `pinsrows_empty`: the exact `pins_pre`/`pins_post` contract for empty
    insertion. `bench_ins_fn_selected` / `mixed_ins_fn_selected` identify
    the runtime's instance; `mixed_pinsrows_empty` has the shape of
    `pinsrows_frame mixed_lib` specialized to `ins = []`.
  - `ins_frame_union`: `same_below_except hp (ins_write m j tys) m m'`
    iff agreement outside the two original header/capacity regions.
    `pins_inputs_frame`: from `pins_pre` and that frame, the inserted
    rows retain `fsY2` in `m'` at `hp`; no interval hull is used.
    `ty_gty_yfree` and `tab_ty_yfree` supply the union lemma's type premise.
  - `pins_pre_good_rows` (using `elems_rows_good`): both row lists are
    `Forall good_row`. `pins_result_sorted` proves strict sortedness of
    `gmerge row_cmp old ins`. `pins_pre_apart` proves no cross-input Eq
    comparison from `prim_sem`'s membership guard, and
    `pins_result_length` gives `length (gmerge ...) = length old + length
    ins` (generic helper `gmerge_length_apart`).
  - Merged the carried update through `001a803` while finishing this item.
    It adds `pinsrows_frameF`: `pins_post` alone does not retain pointer
    provenance (checked countermodel in `GirWasmCarriedInsFoot.v`).
    `pinsrows_empty_state` exposes the exact state equality of the actual
    empty-input call, and `mixed_pinsrows_emptyF` discharges this new
    companion for `ins = []`, including `ins_payloads_out` at the result.
    All 21 declarations in `WasmInsRows.v`
    print `Closed under the global context`; no admitted obligations.
- **Next for item 3:** neither `pinsrows_frame` nor `pinsrows_frameF` for
  nonempty insertion is proved. Keep both contracts unchanged. First prove the row-address array
  setup: `A[j]` is an original inserted-row address; initial allocations
  preserve every byte below the original `hp`. Then the backward loop's
  invariant should retain `w = i + j`, untouched old rows below `i`, and
  the merged suffix above `w`. At `j = 0`, set low-water to
  `min old_low w`; `pins_result_length` justifies the final `n + k`
  count. The growing branch needs the forward merged-prefix invariant,
  preservation of the entire old capacity, fresh result pointer, and
  unchanged low-water. `pins_inputs_frame` protects inserted rows across
  all allowed writes; `ins_payloads_out` protects old string payloads.
  Retain source-row witnesses through each copy for `pinsrows_frameF`:
  value equality alone is insufficient. In particular, preserve every
  protected interval requested by `pins_foot_post` and exclude both the
  result header and its new capacity from every resulting string payload.
  The bench `cmp_code` still needs its flat-row correctness proof (or
  replace insertion's comparison with proved `WasmRows.cmpb` and prove
  the replacement instance). Do not claim `lib_ok mixed_lib`: ordinary
  `call_spec` cannot describe this effect (`call_spec_ref_length`).
- Useful local indices for continuing the actual `ins_fn` proof:
  YV parameters are `(header, pointer, count)`; `n,k,A,q,i,j,w,P,x,y`
  are locals 3..12. YL parameters are `(header, cells)` and those locals
  are 2..11. The empty proofs abstract `cmp_code`'s result pair, then
  destruct only the needed prefix of `map default_val (skipn np locals)`;
  remember to normalize `skipn` in its equation before rewriting. This
  avoids expanding the generic comparator. Reduce `wrap I32 0/1`
  explicitly; keep `with_locals` in the simplification list.
- Item 4 (other accessors/comparisons and inline bump allocation) was not
  started. No direct edits to `GirWasm.v`, `WasmSub.v`, or another agent's
  proof files; the recovered merge brought their existing changes in.
  Shared files directly edited: `_CoqProject`, this design document, and
  regenerated `runtime/core/oc_core.ml` / `.mli`. The backend and fusion
  remain opt-in.
- Final boundary: whole Rocq tree green after merging through `001a803`
  and adding `WasmInsRows.v`; all 21 of its assumption prints are closed.
  Runtime build and `OL_GEN=check dune test -j1` passed again (cached
  successes; the insertion additions are proof-only). All six suite
  cases were rerun in reload/chained modes and agreed. Friendzi was rerun
  with the same documented profiling caveat: 438/438 checked/generated
  ticks, all equal. Final runtime log: `scratch/prims-agree.log`.
  Finish nonempty `pinsrows_frame` **and** `pinsrows_frameF` next; neither
  is discharged by the empty-input theorems. The epoch validation issue
  and item 4 remain as recorded above.

### Primitives round 11: insertion contract closed

The last named insertion hypotheses are now discharged for the library
the opt-in module actually selects:
`WasmInsRowsRun.mixed_pinsrows_frame : pinsrows_frame mixed_lib` and
`mixed_pinsrows_frameF : pinsrows_frameF mixed_lib`. Both print **Closed
under the global context**. This does not claim the entire carried-state
theorem: its remaining composition work belongs to the carried piece.

`WasmInsRowsCode.f_insrows` replaces the bench `ins_fn` in `mixed_lib`.
For list input it counts/copies the cells without sorting or deduplication;
for vector input it uses the existing rows. It allocates a fresh merge
scratch array and executes the proved forward `gmerge` loop and tails.
Within capacity it copies the merged rows into the original buffer,
writes the exact merged count and low-water **zero**, and leaves pointer
and capacity unchanged. On growth it reserves the adjacent second half
of the scratch buffer, publishes that fresh pointer with capacity exactly
twice the merged count, and preserves the old low-water word and every
byte of the old reserved buffer. Allocation failure and static layouts
of size >=2^31 trap. Low-water zero in the in-capacity branch is
conservative and can cause more epilogue scans than the bench backward
merge. The normal-result theorem covers both YL and YV under `pins_pre`.

Execution/provenance proof map (all assumption reports closed):

- `WasmInsRowsSetup.ins_list_setup_run`: the exact list count/allocation/
  copy prefix preserves an arbitrary original source predicate and leaves
  the header address in local 11.
- `WasmInsRowsMerge.ins_merge_scratch`: executes allocation, forward merge
  and tails on two arrays of `RowOrigin.good`; produces `gmerge` with the
  original source witnesses, arena growth, and original-arena byte frame.
- `WasmInsRowsFinish.ins_load_run`, `ins_back_run`: exact header loads,
  memory.copy, count/low stores and return. `ins_guard_run` remains as an
  unused proof of the earlier trap-only capacity guard.
- `WasmInsRowsScratch.pins_scratch_post`: an owned copy-back of merged rows
  with original witnesses establishes `pins_post` and `ins_result_copies`.
- `WasmInsRowsGrow.pins_grow_words`, `pins_grow_out`, `pins_grow_post`:
  exact pointer/count/doubled-capacity updates, preserved low-water and
  old buffer, `pins_post`, and original source-copy witnesses.
- `WasmInsRowsGrowRun.ins_choose_run`, `ins_grow_run`,
  `ins_grow_stores_run`: capacity branch, adjacent allocation and header
  publication execution. `ins_merge_scratch` additionally states the
  exact final top (`hp + Z.to_N ((ca+cb)*sz)`) needed for adjacency.
- `WasmInsRowsRun.ins_after_setup`: connects setup output to merge,
  copy-back or growth and the postcondition. `f_insrows_frame` handles both argument
  layouts and any fuel (using fuel monotonicity), returns the original
  handle, `pins_post`, and source-copy witnesses. `mixed_f_insrows_selected`
  ties the proof to actual library dispatch; `mixed_f_insrows_list` and
  `mixed_f_insrows_vec` positively establish that both entries are selected.
  The footprint theorem then
  uses the round-10 `pins_origin_foot_post` and `pins_origin_payloads_out`.

The old empty-input bench proofs remain, but their library specializations
are renamed `bench_lib_ins_fn_selected`, `bench_pinsrows_empty`, and
`bench_pinsrows_emptyF`. They describe `bench_lib`; they cannot describe
the new mixed implementation, which may allocate even for empty input.
No other file used their old mixed names. `WasmSub.v` and the protected
simulation/theorem statements are unchanged.

Other-piece source edits across this round are confined to
`GirWasmCarriedLoadPath.v` (the PArr negative/positive boundary described
below), the one-line compiler `GirWasm.v` fix, and its proof/test companions
`GirWasmSim.v`, `GirWasmFootSim.v`, `GirWasmFrag.v`, `GirWasmTerm.v`, and
`GirWasmTests.v`. Other carried files arrived only through coordinator
merges. Shared project metadata, these notes, extracted OCaml and the
primitive differential test were updated. No runtime opt-in default changed.

Next insertion work, if desired, is an optimization: prove a direct
backward merge to avoid scratch allocation and retain a more
precise low-water mark. It is no longer needed to discharge either named
insertion contract. Optional round-11 item 4 is not started. List PArr's
remaining layout restrictions are recorded below.

Validation caught a real limitation in the initial trap-only growth
implementation: load gives capacity equal to count, so `gen_server` lost
its fault-after-insertion coverage and `todo-post-1000` bailed in both
suite modes. Those assertions were retained. The proved growth path
above was added to resolve this rather than changing the tests. Direct
Wasmtime checks cover 484 YL/YV cases, including empty rows, spare
capacity and doubled growth, string descriptor provenance, exact four
header words, the union write frame, and old-buffer preservation on growth.
All 484 direct cases passed. The full `OL_GEN=check dune test -j1` run,
explicit `gen_server`, and all six suite cases in both reload/chained
modes passed with the rebuilt extraction. `gen_server` exercised **53**
failures after insertion and 12 reloads in that regression; its assertion
is unchanged. Carried title/reclamation, generated-string, and deletion
regressions also passed. Friendzi 20 6 2 passed with **438/438** generated/
checked ticks under `OL_GEN=check OL_GEN_KIND=w FZ_INCR=check FZ_NOPROVE=1`
and a read-only `/fz` mount. The final replay of all 18 corpus recordings
passed with fusion off and on: **674/674** generated/checked events per
configuration, zero failed events or traps, and every digest identical
to the saved default-interpreter run. Logs are
`scratch/round11-growth-agree.log` and `scratch/round11-growth-corpus.log`;
`scratch/round11_corpus_summary.py` checks all 36 replay digests/counts.
All Docker builds/tests used the shared lock. The final replay was an
agreement check only; its incidental timings are not benchmark results.

The first bridge reused `prim_rt`, which refuses the YV insertion form;
the direct tests caught that absence. Dispatch now directly selects the
proved function for both supported shapes. This is why the positive
selection lemmas above accompany the conditional contract theorems.
The final proof audit has **47 closed prints**, including both named
contracts, all new execution lemmas, PArr and its footprint instance,
the compiler cases, the library instances, and the unchanged tick/value
umbrellas (`scratch/round11-final-assumptions.log`). Whole-tree build is
green after merge `fcf5521` through carried commit `2e71c2c`; it was rebuilt
again after the final growth source and extraction changes. The earlier
item commits are header checkpoint `710f6d8`, guarded PArr `cb8c037`, and
minimal bottom-condition compiler fix `093c0df`. Item 1 is now closed;
item 2 is bridged for the stated inline word layouts, with broader
layouts still open; item 3 is complete; optional item 4 remains unstarted.

Proof pitfalls from this completion: symbolic execution needs explicit
`(4%N)` when reducing `N.of_nat 4` in a Z-scoped file; an unscoped 4 silently
left load bounds unreduced. `rewrite` also required unfolding `SL` or a
local alias and normalizing `tab_ty` before matching execution equations.
For arithmetic, clear unrelated invariants before `nia` (even the small
copy-back frame goals timed out with the full context). Use the lock and
container-side timeout for all single-file checks.

Earlier header checkpoint (`710f6d8`): `WasmInsRowsHeader.v` proves the final count
and low-water stores (`pins_header_run`), exact pointer/count/capacity/low
loads (`pins_header_words`), the union frame (`pins_header_frame`), and
preservation of every byte of the reserved row buffer (`pins_header_buffer`).
`pins_header_out` supplies the header-only byte frame. All five assumption
prints are closed. This is a final-store fragment for a replacement
implementation, not yet a proof of the bench `ins_fn` or either named
`pinsrows_frame`/`pinsrows_frameF` contract. The merge execution and setup
remain open; no runtime insertion selection has changed.

Header checkpoint validation: whole Rocq tree green after merging
`wasm-backend`; runtime build and `OL_GEN=check dune test -j1` passed.
Explicit `gen_server`, all six suite cases in reload/chained modes, and
Friendzi 20 6 2 (438/438 checked/generated ticks) passed. The Friendzi
mount was read-only, with `FZ_NOPROVE=1`. Log:
`scratch/round11-header-agree.log`. The runtime uses the already documented
`OCAMLPATH=/work/scratch/runtime-deps/lib` workaround for missing digestif.

List PArr: `WasmArrList.arr_list_run` retains arbitrary source predicates
through count/allocation/copy, with the result exactly the input sequence
(including duplicates). `arr_list_inst` and `arr_list_instF` are closed,
and `proved_inst` now selects `f_arr_list` under `arr_list_ready`: inline
trees, positive size below 2^31, and size divisible by 8. This includes
nonempty flat row layouts and nested inline records. Zero-size layouts,
scalar booleans, and pointer-bearing containers remain on the mixed
library's existing fallback; this is not an unrestricted all-gty adapter.
The implementation reuses `f_sortv` with a constant Lt comparison; its
sorting branch is proved unreachable (`arr_uns`), so no sorting or
deduplication occurs. `arr_inline_reloc` supplies value reconstruction;
`copied_array_fsY` supplies protected interval preservation.

`GirWasmCarriedLoadPath.v` was necessarily edited: its negative theorems
are now generalized to a library with the explicit premise
`forall t, pl_inst L PArr [YL t] = None`, under names
`enc_array_no_arr_list_none`, `cload_genh_no_arr_list_no_states`, and
`compile_carried_genh_no_arr_list_no_states`. They no longer assert the
now-false unconditional obstruction for `proved_lib`. The positive
`enc_array_proved_int` checks that the exact `enc_rows`/PArr boundary
compiles a nonempty integer-row schema. Runtime differential checks add
201 empty/random/duplicate/unsorted input lists against `prim_sem`, and
check that the original cells remain byte-identical.

Array validation: `scratch/round11-arr-agree.log` records runtime build,
the full `OL_GEN=check dune test -j1` suite (including the 201 new PArr
checks), explicit gen_server, all six reload/chained suite cases, and
438/438 Friendzi ticks, all passed with the same dependency/profiling
workarounds. Compiler-fix validation follows separately.
The whole Rocq tree is green after merging carried work through `903c7c2`
in `5a6672a`; the positive load-boundary example also prints closed.

Compiler item 3: the only compiler implementation change is the early
`YBot` branch in `GirWasm.cexp`'s `XIf` case: return the condition's code
followed by `IUnreachable`, with result type `YBot`. The branches need not
compile. `if_sim` and `if_simF` discharge this case using `rflat_bot` and
`fsY_bot`; the scalar fragment and straight-line termination proofs have
the same vacuous case. `if_bottom_condition` is a closed computation
regression. Extraction is rebuilt. The 26-print audit in
`scratch/round11-assumptions.log` is entirely closed, including
`sim_all_ok`, `compile_value_sound_all`, and `compile_tick_tick_okA`.
The latest carried work through `39ffd02` was merged in `c4dcae9`.

Compiler-commit agreement validation: `scratch/round11-final-agree.log` records
the runtime build, full `OL_GEN=check dune test -j1`, explicit gen_server,
six suite cases in both reload and chained modes, and Friendzi 20 6 2
with `OL_GEN=check FZ_INCR=check FZ_NOPROVE=1`: 438/438 generated and checked,
all equal. The complete web corpus is now **18/18**, detailed in the
round-11 Corpus subsection. That compiler commit alone did not close
insertion; the later execution proof at the top of this status does.
Optional item 4 is untouched.

### Primitives round 10: insertion copy/provenance checkpoint

Item 1 remains **partial**: neither `pinsrows_frame mixed_lib` nor
`pinsrows_frameF mixed_lib` has been discharged, and the module still runs
the existing `ins_fn`. The current implementation is a backward merge
within capacity and a forward merge into a doubled buffer on growth,
not a per-row binary-search insertion. No runtime/library selection changed.

New checked prerequisites (23 assumption prints, all closed):

- `WasmInsRowsCopy.v`: `ins_copy_frame` and `ins_cwm_frame` preserve
  `same_below_except hp W` when each destination byte below hp belongs to W;
  the destination need not be fresh. `ins_copy_origin` and
  `ins_cwm_origin` retain `RowOrigin.good` through shifts. The memory.copy
  version allows overlap; the word-copy version requires disjoint ranges.
- `ins_copy_descriptor` preserves both pointer and length at every
  `str_offs` entry from the original source byte witness. It only requires
  the descriptor bytes below hp, not row padding. `pins_post_write_subset`
  shows the result write set below the original hp is a subset of the old
  write set (in-capacity equality, or a fresh grown buffer).
- `ins_source_payloads m hp j tys src` records original descriptor and
  payload bounds and payload exclusion from the header/capacity union.
  `pins_old_source_payloads` derives it from `pins_pre` and an old-row index;
  `pins_input_source_payloads` derives it from the two inserted-row `rY`
  footprints. `pins_copied_payloads_out` derives the actual
  `ins_payloads_out` result from `pins_post` and per-result source witnesses.
- `WasmInsRowsReloc.v`: `ins_row_relocF` relocates a flat record while
  requiring agreement only on its string payloads and `outs` for the
  destination row. This removes both obstacles in `rY_inline_reloc` for
  in-place insertion: agreement on *all* old bytes and a fresh destination.
  `pins_source_fields_keep` supplies that payload agreement from the union
  frame and original source safety; `pins_row_relocF` is its insertion rule.
- `WasmInsRowsOrigin.v`: `ins_origin` is a concrete source witness, either
  an indexed old row or an indexed inserted row at its original YV address
  or YL `cptr + payload`. `ins_input_rY`, `ins_origin_rY`, and
  `ins_origin_safe` derive all source footprints/safety from the existing
  inputs, without strengthening `pins_pre`.
  `ins_result_copies` is `elems (RowOrigin.good (origin := ins_origin ...))`
  at the result buffer for `gmerge row_cmp old ins`.
  `pins_origin_foot_post` and `pins_origin_payloads_out` prove both exact
  components of the existing `pinsrows_frameF` postcondition from
  `pins_pre`, `pins_post`, and `ins_result_copies` (plus the result arena
  for the former). These are conditional memory theorems, **not** proofs
  of execution or of either named library contract.

Next: prove the actual `ins_fn` call establishes `pins_post` and
`ins_result_copies` together. Retain `ins_origin` in the row-address-array
setup and both merge-loop invariants; the new copy lemmas propagate it,
and the final footprint proof is then available. The bench `cmp_code`
correctness, setup, merge-loop execution, and header/low-water updates
are still unproved. No changes to `GirWasm.v`, `WasmSub.v`, the carried
contracts, or another agent's proof files. Shared edits: `_CoqProject`
and this design document.

Checkpoint commits: `6ac79da` adds the insertion prerequisites;
`cbdb3e8` merges the concurrently advanced `wasm-backend` through `d658980`
(the two carried-load files are merge-only, not direct edits). The whole
Rocq tree passed through the shared lock again after that merge. Explicit audit:
all 23 prints say `Closed under the global context`
(`scratch/round10-assumptions.log`). Runtime `dune build` and
`OL_GEN=check dune test -j1` passed (cached test successes); `gen_server`
was also executed explicitly, including its Wasm rollback/reload and
failed-after-insertion paths (`scratch/round10-gen-server.log`). All six
suite cases passed in both reload/chained modes. Friendzi 20 6 2 passed
438/438 generated ticks, all checked, with `OL_GEN=check FZ_INCR=check`
and the documented `FZ_NOPROVE=1` workaround; its mount was read-only.
Agreement log: `scratch/round10-agree.log`. These were agreement checks,
not benchmarks; their incidental timing output is not a measurement.

Round-10 item 2 is diagnosed in the Corpus section below: the rejected
Epochs instruction is in the compiled `step`, not a library instance.
`YBot` has no flat slots; using a bottom-typed variable as an `XIf`
condition emits no value and lets `if` consume an earlier concrete i64.
`cexp` was not edited. Item 3 (accessors/comparisons, inline bump allocation,
and a full corpus rerun) was not started. The final execution obligations
for item 1 remain `pins_post` plus `ins_result_copies` for nonempty calls;
the **last named carried-state hypotheses are still open**. Do not infer
library-contract closure from the new conditional footprint theorems.

Final round-10 validation after the carried merge and Epochs diagnosis:
whole Rocq tree green; runtime build and `OL_GEN=check dune test -j1`
green; explicit `gen_server` rerun green; all six suite cases agree in
reload/chained modes; Friendzi again 438/438 checked/generated ticks with
the same documented workaround. Log: `scratch/round10-final-agree.log`.
All changes are committed on `codex-wasm-prims`; no backend or fusion
default was enabled. Resume item 1 at its execution/copy invariant, not
at the already-closed footprint reconstruction.

Binary searches (`theories/WasmSearch.v`, 2026-11-07): with `Gir.bs_fuel`
now an opaque 64 (`bs_fuel_eq`), `gbs_fuel_some` shows `gbs bs_fuel` never
runs out on a table of fewer than 2^32 rows, so `prim_sem` has a value.
The halving `bs_loop` is generic in the locals holding lo/hi/mid and in an
inline row test that may change scratch locals (`loop_spec`, `bs_call`); it
follows `Gir.gbs` on the `gv` rows directly (the older `WasmPrimsSearch`
value-level proofs are superseded). Instance layout: parameters (ptr, count,
key...), then locals lo, hi, mid, row address, scratch. `PRBsearch`'s test
is `WasmRows.cmpb` against the key record, `< 0`; `PBsearch`'s is `kcmpb`
(the row's first column against the key's flat values in locals), `< 0`,
or `<= 0` for the upper bound. Neither allocates. Not covered: rows of zero
size (all-unit records; count not bounded by memory) and `YRef` table
arguments (the compiler passes carried tables as `YA` views).

### `PInsRows` in place: the frame `inst_ok` needs (proposal for the compiler piece)

Round-4 correction: value correctness plus the round-3 write frame is NOT
enough to preserve carried ownership. The closed counterexample
`GirWasmCarriedInsFoot.pins_post_need_footprint` starts with `cown` and
`pins_pre`, satisfies `pins_post`, and loses the header footprint by
redirecting an equal-valued string to its own header.
`alias_keep_tab_no_repair` checks that the actual scan returns normally
without fixing it. The primitive piece additionally needs the named
`pinsrows_frameF` companion in that file: preserve every protected
interval footprint (`pins_foot_post`), and establish `ins_payloads_out`
for the merged rows and new buffer. The original `pinsrows_frame` remains
unchanged; neither predicate has a proved `ins_fn` instance yet.

Round-3 carried handoff: the precise obligation is now the checked Prop
`GirWasmCarriedIns.pinsrows_frame L` (theories/GirWasmCarriedIns.v). This is
a specification, not a proved fact about `ins_fn`. It supersedes the
12-byte header footprint in the older proposal below with **16 bytes**,
because insertion writes the low-water word at offset 12.

Its shape is: for an instance selected by
`pl_inst L (PInsRows tys) [YRef (tab_ty tys); tl]`, a normal
`step M (exec F M) (ICall k)` on the table handle and inserted-row words
returns that same handle and satisfies `pins_post`. The preconditions
(`pins_pre`) are explicit:

- Flat nonzero-size row schema, tl = YL or YV of that row type, the old
  `ctab`, a full 16-byte header below hp, and header/buffer disjointness.
- Inserted rows satisfy `fsY2` excluding both the header and the old
  reserved buffer. Every old-row string payload excludes the same write
  set (`ins_payloads_out`); inline row fields are intentionally writable.
- Old and inserted rows are strictly sorted, and `prim_sem` accepts the
  insertion (including absence of inserted rows from the old table).
- The initial low-water mark is <= old count; doubled total count,
  doubled total row-buffer bytes, and the inserted-address scratch array
  (4 bytes per inserted row) fit u32. These prevent normal-return
  arithmetic-wrap counterexamples; proving weaker sufficient guards is
  a possible later refinement.

The postcondition (`pins_post`) says: a grown arena, unchanged caller
locals/global tail, the same header representing `gmerge row_cmp old ins`
in strictly sorted order, and `same_below_except hp W` for
`W = [header,header+16) union [oldptr,oldptr+rowsize*oldcap)`.
When total count fits old capacity, pointer/capacity are unchanged, the
new low-water mark is <= the old mark, and all bytes in the row prefix
below the new mark are unchanged. On growth, the new pointer is >= old
hp, the old reserved buffer is entirely unchanged, and the low-water
word stays unchanged (move_tab subsequently resets it to zero). Allocation
above old hp is allowed in both branches, including the address scratch
array. "Every other byte" here means every other byte below old hp.

The primitives piece can discharge this for an insertion-capable library
with `ins_fn`; it cannot discharge it by appealing to ordinary `lib_ok`.
`GirWasmCarriedLib.call_spec_ref_length` formally proves that an ordinary
`call_spec` normal return cannot change a carried table's row count.
`proved_lib_no_ins` confirms that the proved library refuses PInsRows;
the runtime uses mixed_lib for it. The carried/compiler piece must still
prove caller ownership (other tables, static data, saved outputs, and
live views avoid writable rows), the prefix's original strings staying
below global 1, and the epilogue's preservation of shared views during
pointer patching. The named primitive frame alone does not imply those
facts. On a trap, reload/restore is required before reusing the instance;
no success postcondition or rollback theorem is claimed here.

Today `call_spec` makes every instance keep every byte below the arena top
`hp` (`same_below hp`). `PInsRows` on a carried table (`[YRef t; YL t]`, or
`YV t` for the inserted rows) has to write below `hp`: the header at
`tab_hdr loc` (count, and ptr/capacity when it grows) and the rows region
`[ptr, ptr + msize t * cap)` from the old header. Proposed additions to
`GirWasm.v` (the primitives piece does not edit it):

1. **A write footprint per call.** Generalize `call_spec` with a set of
   addresses `W : N -> Prop` the callee may change below `hp`:
   `same_below_exc hp W m m' := forall x, x < hp -> ~ W x -> m' x = m x`.
   `call_spec` is the case `W = fun _ => False`. `inst_ok` gets a parameter
   `ifp : prim -> list gty -> list gv -> mem -> N -> Prop` (the footprint of a
   call on arguments `vs` in memory `m`), `fun _ _ _ _ _ => False` for every
   primitive but `PInsRows`, and for `PInsRows _` on `[YRef t; _]` with
   argument `GRef loc l`: the 12 header bytes from `tab_hdr loc` and
   `[ldN m h, ldN m h + msize t * cap)` with `cap = ld m (h + 8) 4`. The
   rows past the old count are free space, so the written bytes past `count`
   are exactly the capacity the header already reserves.
2. **What stays valid across the call (the simulation side).** The
   compiler's environment invariant must know that no other live value reads
   `W`. A sufficient, checkable rule: `rmem_frame` -- if `m` and `m'` agree
   outside `W`, every value whose representation reads no byte of `W` keeps
   it (`rmem m lim t a v -> disjoint (rfp m t a v) W -> rmem m' lim t a v`,
   with `rfp` the bytes `rmem` reads: inline fields, list cells, array
   elements, string bytes, a header and its rows). Then for `PInsRows`
   the obligation on the caller is that no other live value is (a view of)
   carried table `loc`: arrays read from it (`YA` at `GRef loc`, `coerce`)
   must be dead at the call. GirGen's `genh` output passes each state table
   linearly (read views are consumed before the insertion), so a syntactic
   check in `cexp` (no `YA`-at-`GRef loc` local live across the call) gives
   the disjointness; otherwise the compiler refuses.
3. **Strings of inserted rows must outlive the tick.** A row copied into
   the table's rows region keeps its strings' (ptr, len), and those bytes are
   in the arena, which `reset` empties. Either `PInsRows` copies each string
   payload into the carried region as well (its own bump at global 1, which
   the spec then also lets the callee raise: `arena`-like `carried g m top1`
   with `top1 <= hp`), or the step marks the arena kept (global 1 := global 0
   at the end, as already done when rows move above global 1). The second
   costs nothing per row; the first keeps the arena reclaimable. The spec
   change is the same either way: the result's `rflat` at `YRef t` must hold
   below global 1 at the end of the step, not only below `hp'`.
4. **Growth.** When `count + length ins > cap`, the instance allocates
   `2 * (count + length ins)` rows with `alloc` (above `hp`), merges into
   them, and writes the new (ptr, count, cap) into the header: `W` is then
   only the header, and point 3's "kept arena" rule covers the new rows.
5. **Bail after a write.** A tick that bails after an in-place insertion
   leaves the carried table changed; the server piece's undo log (header and
   overwritten rows recorded before the write) is what restores it. The
   proof obligation for the host: the module's result on a trap is not used,
   and `load`/`step` start again from the restored tables.

The merge itself is `WasmMergeV`'s pass (rows compared with
`WasmRows.cmpb`, copied with `memory.copy`), run from the end backwards so
that it can work in place: the table's rows are moved up by the number of
inserted rows still to place, last first, so no unread row is overwritten.
Lessons for the next primitives: `alloc` via `WasmMerge.alloc_step`
(exact: returns the old top, top + n after); copying a flat row keeps its
representation (`WasmMerge.row_reloc`, footprint = the fields' bytes,
strings below the old top); row comparison is `WasmRows.cmpb` on any three
locals. The coordinator's performance requirements (inline bump with
`alloc` only past the memory end, sort returning a sorted input unchanged,
one-pass merge/minus into `YV`, separate digit/class-table loops, join in
two passes) are not met yet by any proved entry except where noted.

## Fusion pass

Branch `wasm-fusion` (worktree `../outcome-lang-wasm-fusion`). Design
(2026-11-07), for review before any code. Target, as set by the user: the
handwritten modules' times (bench/wasmceiling: todo-get-1000 16.7 µs,
report-300x1500 7.4 µs), not a factor from them. So the pass must leave no
work the handwritten module does not do, except what is listed, with a
reason, under "Residue" below.

### Where it sits

`theories/GirFuse.v`: `fuse : facts -> gprog -> gprog`, a GIR-to-GIR pass
applied to the program GirGen made (`gen`'s tick and `genh`'s step), on the
Wasm path only (`Girwasm` compiles `fuse F p` instead of `p`), opt-in
(`OL_WASM_FUSE=1`) until measured. GirGen, GirProof and every theorem about
`gen`/`genh` stay as they are: the pass's theorem says the fused program
computes what the original does, so `gen_run_spec`, `genh_tick_spec` and
`genh_inplace_spec` carry over unchanged (see "Correctness").

### (a) The shapes GirGen emits

Quoted from GirGen's definitions instantiated on the programs, checked
against `olgen`'s print of `bench/app.ol` and `bench/suite/report.ol`
(`runtime/_build/default/gen/olgen.exe`, run_main / run_step1). Notation:
`T_r` is relation `r`'s table global, `V_r` its row input (empty for views and
outputs), `scan T lo hi acc body` is
`XRange lo hi acc (XLet (XPrim PGet [XGlob T; XVar 0]) body)` (body sees the
row as 0, the index as 1, the accumulator as 2), `++` is `XPrim (PBin OConcat)`.

**`collect` into a view** (`cg_rule`, `ragg = Some e`; app's `items`):
```
items = PArr [PMergeRows ts [PToList [XGlob V_items];
          PSortRows ts [XWith [XNil]
            (XFoldR (rows_of_groups 1 (group_code
                       (PSortPairs [TInt] (TProd TInt TStr) [XWith [XNil] PC])))
                    (XVar 0) (XCons (XVar 0) (XVar 1)))]]]
PC = scan T_request 0 (PLen T_request) (XVar 0)          -- outer: rid, method, path
       (if col1 == "GET" then if col2 == "/" then
          scan T_tick (PBsearch rid) (PBsearch' rid) acc  -- tick(rid), added by Elab.tie_ticks
            (if col0 == rid then
               scan T_todo 0 (PLen T_todo) acc          -- inner: no key, full range
                 (XCons (XTup [XTup [rid]; XTup [id; ROW]]) acc)
             else acc)
        else acc else acc)
ROW = "<li id=\"t" ++ PUn OShow [id] ++ "\" class=\"" ++ (XIf d "done" "open")
      ++ "\">" ++ PUn OEscape [t] ++ "</li>"            -- one cexp concat chain
```
`group_code` (GirGen.v) is an `XFoldR` over the sorted pairs that rebuilds
the head group's tuple and conses one cell per element; `rows_of_groups 1`
turns `(GT [k], vals)` into `GT [k0; GL vals]`; the identity `XFoldR` copies
the rows; `PSortRows`/`PMergeRows`/`PArr` make the table.

**The fold to a list of strings and `join`** (the head of
`response(rid, 200, "text/html", page(rows)) :- items(rid, rows)`):
```
scan T_items 0 (PLen T_items) (XVar 0)
  (XCons (XTup [rid; 200; "text/html";
     "<ul>" ++ PUn OJoin [XFoldR rows XNil (XCons (XProj 2 1 (XVar 0)) (XVar 1))]
            ++ "</ul>"]) acc)
```
and the complementary rule `response(rid, ..., page(nil)) :- request(rid,
"GET", "/"), not items(rid, _)`: the same head with `XNil` for `rows`, under
an `XIf` on an existence scan of `T_items` between two `PBsearch`es on `rid`.
Both rules' rows go through `PSortRows` and `PMergeRows` into `T_response`,
which `dec_table` turns into output rows.

**report** (`spent`, `line`, `lines`, `response`):
```
spent = PArr [... PSortRows [... rows_of_groups 1 (group_code
          (PSortPairs [TInt] (TProd TInt TInt) [XWith [XNil]
             scan T_request ... (if GET && "/report" then
               scan T_order 0 (PLen T_order) acc
                 (XCons (XTup [XTup [c]; XTup [o; a]]) acc) ...)]))]]
line  = PArr [... PSortRows [ scan T_spent 0 (PLen T_spent) (XVar 0)
          (scan T_customer (PBsearch c) (PBsearch' c) acc     -- customer(c, name)
             (if col0 == c then
                XCons (XTup [c; name ++ " " ++ PUn OShow [XFoldR xs 0 (PBin OAdd [t; x.1])]
                            ++ "\n"]) acc else acc))]]
lines = PArr [... rows_of_groups 1 (group_code (PSortPairs ... [
          scan T_request ... (if GET && "/report" then
            scan T_line 0 (PLen T_line) acc
              (XCons (XTup [XTup [rid]; XTup [c; text]]) acc) ...)]))]
response = scan T_lines ... (XCons (XTup [rid; 200; "text/plain";
             PUn OJoin [XFoldR ls XNil (XCons (XProj 2 1 (XVar 0)) (XVar 1))]]) acc)
```
So report's shape is: group by key (`c`, which comes from the *inner*
scan, so the pairs are not sorted by it: `PSortPairs` really sorts), then a
fold within each group (`xs`), then one line per group joined with a second
table (`customer`, found by binary search), then a second `collect` of the
lines per request, then `join`.

### What the handwritten modules do, and the passes ours makes today

todo.wat's tick: one loop over the 24-byte rows, writing `<li id="t`,
the digits, the class literal chosen by `done`, the escaped title (class
table) and `</li>` straight into the output buffer, literals as word stores;
no measuring, no per-row allocation, no checks. report.wat: one pass over
the orders adding `amount` into an open-addressing table keyed by `cid`
(slots cleared from the previous tick's used list), a sort of the occupied
slots by key, then one pass emitting `name total\n` with a binary search
for each name.

Ours (todo-get-1000, module-only step 183 µs, about 180 ns a row against
16.7): per row a `show` string, an `escape` string, the concat chain's
copy, three records and a cell for the pair, the pairs' sorted check
(generic comparison), `group_code`'s record and two cells, the response
fold's pointer stack and cell, `join`'s two passes and copy, and the copy
of the whole page into `"<ul>" ++ _ ++ "</ul>"`. Measured split
(variants of app.ol, see "Measured split" below) attributes these.

### Static facts the pass uses

The pass is driven by facts that hold of the inputs of every run the
theorems are about, and by facts it derives from the shapes it rewrites.
Nothing is checked at run time when a fact is static; where a fact is not
available the pass either leaves the code as it is or emits a run-time
check with the *original code* as the other branch (never a bail), so the
statement stays an equation.

Input facts (`facts`, a record the glue builds from the program and the
checker's result; precondition `facts_ok F inputs`):
- **sorted**: every table global (carried `GRef`/`GA` at the state slots,
  and the encoded inputs) holds strictly `row_cmp`-sorted rows. `crep`
  gives it for the carried tables (`genh_inplace_spec`'s hypothesis), and
  `split_rels` of a sorted database for the row inputs (as `gen_run_spec`
  already assumes `StronglySorted flt state`); merges and sorts the step
  makes keep it (`gmerge` of sorted lists is sorted).
- **empty**: the row input of a view or an output relation is empty (the
  host passes them empty: "Views are among `gc_rels` and are always empty").
- **keys**: for each key `key R(cols)` the checker proved (Static.v's
  `K : list (rel * list nat)`), no two rows of `R`'s table agree on `cols`.
  `Static.reach_keys` gives it for every reachable state; the server
  carries reachability already (it only ever runs ticks from the loaded
  state). This is the one input fact that is new to the Wasm path's
  statement; without it the pass treats the relation as keyless.

Derived facts (`sfact`, computed by the pass over the expression it is
rewriting, with a soundness lemma `sfact_sound : sfact F e = Some o ->
facts_ok F G -> geval G rho e = Some v -> holds o v`):
- **strict order** of a list an expression returns, under `row_cmp` or
  `pair_cmp`: a scan of a sorted table over `[lo, hi)`, emitting at most
  one row per table row, whose emitted row is the table row's columns in
  order with the columns fixed by an equality test (a constant or an outer
  variable) dropped, is strictly sorted ("key-preserving map"). Emitting
  `(k, f(row))` is strictly sorted by `pair_cmp` when the key columns
  `k` are a declared key of the table and a prefix of its column order (or
  `f` itself is a key-preserving map). Nested scans: an outer scan that
  emits strictly increasing outer keys, with inner scans emitting under
  each of them, is strictly sorted lexicographically.
- **grouped by the outer scan**: the group key of a `collect` is bound by
  an outer scan alone (app's `rid`), so each group is exactly one outer
  iteration's inner emissions, in the inner scan's order.
- **dedup is a no-op**: strict order implies it; and an outer scan whose
  variables the emitted pairs do not use (report's `request(_, ...)`) is an
  existence test (`sort_dedup` of `k` copies of one strictly sorted list is
  that list), so it becomes an `XIf` on "some row matches".

For the suite programs as written: `todo` has no declared key, so app's
pairs `(id, row(id, t, d))` are not statically sorted (two todos with the
same id, `("b", true)` after `("a", false)`, render as `"...done...b"` before
`"...open...a"`); `customer` has no key, so report's lines are not either.
`order`'s projection `(o, a)` under a fixed `c` is a key-preserving map
(no key needed). Proposal (a decision for the coordinator/user): add
`key todo(id).`, `key customer(cid).` (and `key order(oid).`) to
bench/app.ol and bench/suite/report.ol. The handwritten modules, the Rust
and the C versions all assume these keys; the outputs do not change. Without
them the pass emits a strictness check (one pass of integer compares over
the scanned range, about 0.5 ns a row) with the unfused code as the
fallback branch.

### (b) The rewrites

Each rewrite is a function on `ge` with its own equation lemma; `fuse`
applies them bottom-up to each definition and then to the program.

1. **Empty merge.** `PMergeRows ts [PToList [XGlob V]; x]` -> `x` when `V`
   is empty (`gmerge row_cmp [] b = b`). Same for `PArr [PToList [x]]`
   pairs that GirGen leaves after it.
2. **Sort elimination.** `PSortRows ts [x]` -> `x` and `PSortPairs ts t [x]`
   -> `x` when `sfact x` is strict order under `row_cmp`/`pair_cmp`
   (`sort_dedup cmp l = l` when `gsorted cmp l = true`, by definition). The
   sort is dropped, not checked. Without the fact: unchanged (the
   library's sorted fast path remains).
3. **Group fusion** (`collect` grouped by an outer scan). With the pairs
   strictly sorted and grouped by the outer scan,
   `rows_of_groups nk (group_code PC)` is the outer scan emitting, per
   iteration whose inner part emits something, the row `key ++ [GL vals]`.
   The pass rewrites it to that outer scan with the inner emissions as the
   value list. Lemma against `GirProof.gfold_spec`'s statement of
   `group_code` on sorted pairs (the same function, now for a pair list
   whose key runs are the outer iterations).
4. **View fusion (left-join collect).** A view `V` defined by one `collect`
   rule after 1-3 (a scan producing `(k, vals)` per outer row), whose only
   readers are
   - a rule `H(k, ..., F(rows)) :- V(k, rows)` (a full scan of `T_V`), and
     optionally
   - a rule `H(k, ..., F(nil)) :- O(k, ...), not V(k, _)` with the same
     outer atom `O` and filters as `V`'s rule, and the same head code with
     `XNil` for `rows` (checked syntactically),

   becomes one scan of the outer table emitting `H(k, ..., F(vals))` for
   every matching outer row (for an outer row with no inner rows `vals` is
   `[]`, and `F([])` is the second rule's head by the syntactic check;
   without a second rule the row is emitted only when the inner part emits).
   Where `V`'s rule has outer atoms the second rule lacks (app: `items`'s
   rule also reads `tick(rid)`, which `Elab.tie_ticks` adds to rules that
   read a request through a view), the fused loop keeps those lookups and
   emits the second rule's row when they fail (one binary search per
   request), so no fact about the host's ticks is needed.
   `T_V` is then read by no one: its definition is replaced by
   `XConst (GA [])`. That keeps the equation only because the original
   definition cannot bail: the replaced definition must be in the *total
   fragment* (`total e = true -> facts_ok F G -> exists v, geval G rho e =
   Some v`: scans of tables with `PGet` inside their own `PLen`/`PBsearch`
   range, projections of rows of the table's arity, strings, comparisons,
   `PSortRows`/`PSortPairs`/`PMergeRows`/`PArr`; no `PArith`, no `XBail`, no
   `PGet` elsewhere). app's `items` is in it; a view whose definition may
   bail is not fused.
5. **Foldr/build.** A scan of a table that is `PArr` of a strictly sorted
   list some definition builds by consing in scan order, read by exactly one
   scan and no other reader (report's `line`, read only by `lines`), is
   replaced by the producer's scan with the consumer's body inside (the
   classic fold fusion: `fold c n (build g) = g c n`, here over the `XRange`
   that conses), and the producer's definition goes as in 4 (total
   fragment).
6. **Render fusion** (the write loop). `p ++ PUn OJoin [XFoldR L XNil
   (XCons h (XVar 1))] ++ s`, where after 3-5 `L`'s elements come from a
   scan, and `h` is a chain of pieces, becomes a scan *in increasing index
   order* that appends each element's pieces to a builder: the accumulator is
   the page so far (a `GS`, starting at `p`), the body
   `PAppend ps [XVar acc; args...]`, and `s` is appended last. Increasing
   order: `XRange` evaluates its body from `hi-1` down to `lo`, so the body
   reads row `lo + hi - 1 - k` (an index computed inline, no allocation), and
   the right fold then appends rows `lo, lo+1, ...` (`String.concat` is
   associative; lemma `join_map_range`). A lone concat chain whose operands
   include `show`/`escape` (report's line text when it is not inside a
   fused loop) becomes `PAppend ps ["" ; args]`, one write.
7. **Aggregate fusion** (report: a fold within a group). A `collect`
   whose only reader folds each group's list with an accumulator of
   integer arithmetic (`fold xs from 0 with (x, t) => t + x.1`) becomes a
   per-key accumulator computed in one scan of the inner table, *in the
   order the original fold applies its steps*: `XFoldR` over a group's
   sorted values applies the step to the last value first, the values are in
   scan order (key-preserving map), and `XRange` scans from the last row
   down, so the accumulation visits each group's values in exactly the
   original order, and every checked addition (`PBin OAdd`'s range check) is the
   same operation on the same operands. Where the original evaluates the
   fold matters too: `line` folds a group only when a `customer` row
   matches. So the grouped accumulator does not bail; a group whose fold
   overflows carries a mark (`GInr GU` in place of `GInl (GI acc)`), and the
   fused emission does `XCase` on it *where the original fold was*, bailing
   there. The bails then coincide, and the equation holds with overflow.
   The groups are found by hashing the key; this is the grouping primitive
   of the primitives piece (see below), whose output is the `(key, acc)`
   rows sorted by key. Then 5 and 6 emit `name total\n` per group in key
   order into the builder, with the `customer` binary search once per
   group.

   Dead definitions in general: a definition no later expression reads is
   replaced by `XConst (GA [])` only when it is in the total fragment
   (app's `items`, report's `spent` and `lines`), or when the rewrite that
   consumed it reproduces each of its failures at the place it consumed
   it (report's `line`: its only possible failure is the fold's overflow,
   reproduced by the mark above; `line` is empty when no request matches,
   and so is the fused emission).

What `fuse` gives on the two benchmarks (target shapes):
```
app, response (both rules, after 1-4, 6):
scan T_request 0 (PLen T_request) acc
  (if method == "GET" then if path == "/" then if tick(rid) then
     XCons (XTup [rid; 200; "text/html";
       PAppend [RLit "</ul>"] [
         XRange 0 (PLen T_todo) (XConst (GS "<ul>"))
           (XLet (PGet [XGlob T_todo; (PLen T_todo) - 1 - XVar 0])
              (PAppend [RLit "<li id=\"t"; RShow 0 0; RLit "\" class=\"";
                        RIf 0 2 [RLit "done\">"] [RLit "open\">"]; REsc 0 1; RLit "</li>"]
                       [XVar 2; XVar 0]))]]) acc
   else acc else acc else acc)
(pieces name arguments after the accumulator: argument 0 is the todo row,
 fields 0 id, 1 title, 2 done; the second rule's rows are these rows for an
 empty todo table, which is what the merge relies on)
items = XConst (GA [])            -- dead (total fragment)
report:
groups = PGroupFold ... over T_order (hash on c, sum of a, backward scan, sorted by c)
response = if some request matches GET "/report" then per such rid:
  XRange 0 (PLen groups) (XConst (GS ""))
    (XLet (PGet [groups; n - 1 - k])
       (scan T_customer (PBsearch c) (PBsearch' c) acc
          (if col0 == c then
             XCase (XProj 2 1 g)                         -- the group's sum, or its overflow mark
               (PAppend [RStr 0 1; RLit " "; RShow 1 0; RLit "\n"] [acc; row; XVar 0])
               XBail                                     -- where the original fold bailed
           else acc)))
spent, line, lines = XConst (GA [])
```

### The new primitive: `PAppend` (one, in Gir.v)

```
Inductive rpiece : Type :=
| RLit (s : string)              (* a constant *)
| RStr (a f : nat)               (* field f of argument a (a string; f = 0 on a non-tuple) *)
| RShow (a f : nat)              (* show of an int field *)
| REsc (a f : nat)               (* escape of a string field *)
| RIf (a f : nat) (t e : list rpiece).   (* on a bool field *)

| PAppend (ps : list rpiece)     (* GS acc :: args  |->  GS (acc ++ render ps args) *)
```
`prim_sem (PAppend ps) (GS acc :: args) = option_map (fun s => GS (acc ++ s))
(render ps args)`, `render` the pieces' strings concatenated with
`Expr.show_int` and `Expr.escape`, `None` on a field of the wrong kind
(never for GirGen's typed code). It is the string builder: the accumulator
is an ordinary `GS`, so no new value, type or construct, and no change to
`geval`, `refree_ge`, `uses` or `cexp`'s cases. Fields of arguments let one
call read the row record (`RStr 0 1` = the title of the row in argument 0)
without projecting first. `PUn OShow`/`OEscape`/`OConcat` stay as they are
for code the pass does not touch.

Coordination: names proposed for the primitives table: `PAppend` (this
piece), and for the primitives piece's hash grouping, an aggregate-taking
form `PGroupFold kcols (t : ctree) (z : gv)`: rows of a table, grouped by
key columns, each group's values folded by `t` in the table's *descending*
index order (the right fold's order), output `(key, GInl acc)` rows (or
`GInr GU` for a group whose fold failed) strictly sorted by key; it never
bails on a fold step. Its `prim_sem` is the composition the pass replaces
(`rows_of_groups`, `group_code`, `PSortPairs`, the fold), so the pass's
lemma is the definition. If the primitives piece's grouping returns
`(key, values)` instead, fusion 7 runs the fold over each group's
`YV` values (no pointer stack: a `YV` fold iterates by index), at the cost
of materializing the values once (1500 records of 16 bytes for report).

### (c) Correctness

```
Theorem fuse_run : forall F p inputs, facts_ok F inputs ->
  run_prog (fuse F p) inputs = run_prog p inputs.
```
from one lemma per rewrite in GirProof's equational style,
`geval G rho (rw e) = geval G rho e` under `genv_ok F G` (the facts, as they
hold of the globals defined so far; each definition the pass leaves or
rewrites keeps `genv_ok` for the next), plus the program-level lemma for
dead definitions (`XConst (GA [])` in place of a total definition no later
expression reads: by a `reads_glob j` check and `total`). It is an equation,
not a refinement: the fused program bails exactly when the original does
(rewrites 1-6 cannot bail differently: the original code they replace is
total or computes the same operations; 7 repeats the original checked
additions in the original order). So the Wasm path's statement is
`compile (fuse F p)` simulating `run_prog (fuse F p)` = `run_prog p`, and
`gen_run_spec` / `genh_inplace_spec` apply as they are, with `facts_ok`
discharged by their own hypotheses (sorted state, `crep`), the host's
empty view and output inputs, and `Static.reach_keys` for keys.

Proof plan, in order of the risk: `sfact_sound` (induction on the scan
shapes, using `GirProof`'s `rows_fold`/`range_go` lemmas); rewrites 1-2
(short); 6 (`join_map_range`, reindexing `range_go`); 3-4 (the largest:
`gfold_spec` on pairs grouped by the outer scan, the left-join merge, the
dead-definition lemma and `total`); 5; 7 (`PGroupFold`'s semantics against
`group_code` on the sorted pairs).

### (d) The Wasm side

- **Compile case.** `PAppend ps` needs no new `cexp` case: `cprim0`'s
  default `lib_call` handles it, and `lib_call_psim` (GirWasmSim) is its sim
  case once its instance meets `inst_ok`. GirWasm.v gains only a
  `prim_rt` line (`PAppend _`, `YS :: _` -> `YS`). For speed the instance
  can later be emitted inline by `cprim` (as `PArith`'s `tmpl_code` is),
  which removes the call; that is a local change to `cprim0`, with its sim
  case by the same instance proof.
- **Instance** (WasmSub, in WasmPrims style; one function per `ps`, as
  instances are per primitive and argument types): parameters `acc (ptr,
  len)` and the arguments' flat values.
  1. Worst-case size `W` = literal lengths + 20 per `RShow` + 6 x length per
     `REsc` + length per `RStr` (an `RIf` takes its longer branch), in i64,
     trap from 2^31.
  2. If `acc.ptr + acc.len = hp` (the page so far ends at the arena top:
     always so from the second row on, because nothing else allocates in the
     fused loop's body), reserve `W` at `hp`; otherwise reserve `acc.len + W`
     and copy `acc` first (the first row, and any use outside a fused loop).
  3. Write the pieces: literals as 8/4/2/1-byte stores of constants
     (adjacent literals and `RIf` branches merged at compile time, as
     todo.wat stores `" class="done">` in three stores); `RShow` digits
     backwards into place from the digit count (no scratch copy); `REsc`
     through a 256-byte class table (the library's data segment; todo.wat's
     idiom, measured faster than a compare chain in `var/todo_cmp.wat`).
  4. Set the arena top to the end actually written (at or above the old
     top, so `call_spec`'s `hp <= hp'` holds; the slack above it is free) and
     return `(acc.ptr, total)`.
  `inst_ok` proof: bytes below the old `hp` unchanged (the extension writes
  only at `hp` and above; the copy path writes only above `hp`), result
  `str_at` from `acc`'s bytes (unchanged) and the written bytes, by
  induction on `ps` with `show_call`/`concat_call`'s lemmas (WasmShow,
  WasmArena) for the pieces; escape's class-table loop is new.
- **Bounds checks.** Inside the fused loop the index is `n - 1 - k` with
  `0 <= k < n = PLen T`, so it is in range by construction. The inline
  `PGet` today checks `0 <= i < count` on every row. Proposal for the
  compiler piece: an `XRange` compile case for the *scan* shape
  `XRange lo hi i (XLet (PGet [T; idx]) b)` with `hi` from `PLen T` or a
  `PBsearch` on `T` (both `<= count`, `gbs`'s bound), `lo >= 0` and `idx`
  either `XVar 0` or `hi' - 1 - XVar 0` with `hi'` the same `PLen T`: check
  `0 <= lo` and `hi <= count` once before the loop and load without a check
  inside. Invariant for its sim case: `lo <= k < hi <= count` at each
  iteration, so `idx` is in `[0, count)`. Until then the check stays (two
  compares and a branch a row, predicted).
- **Growth.** The arena grows through `alloc`'s `memory.grow` when the
  reservation passes the memory's end; reserving `W` per row means one
  comparison a row and a `memory.grow` every 64 KiB of page. A doubling
  reservation (reserve 2x the page so far when the end is near) is a later
  option if the per-row compare shows up.

### (e) Residue against the handwritten modules, and expected numbers

| residue (todo-get-1000) | stays? | why / what removes it |
|---|---|---|
| per-row strings, pairs, cells, group records, the fold's pointer stack, `join`'s passes, the page copy | removed | 3, 4, 6 (with `key todo(id)`; otherwise the strictness pass below) |
| pairs' sort and dedup | removed | `sfact` strict order: key `todo(id)` + scan of a sorted carried table |
| strictness check when `todo` has no key | 1000 integer compares (~0.5 µs) | the key declaration removes it |
| `PGet`'s bounds check per row | until the scan compile case lands | invariant `lo <= k < hi <= count` (above) |
| `PAppend` call per row | until inlined in `cprim` | local `cprim0` case |
| reservation compare per row | stays | memory growth; one predicted branch |
| request scan with two string compares, `redirect`/POST rules scanning the request, the epilogue (`keep_tabs`), output header copy | stays (~0.3-1 µs) | generality: the handwritten module has no routing or other rules; a static bound cannot remove a rule |
| host encode/decode of the request and the 70 KB response | not in module-only time | the boundary; the same for the handwritten module's host |

| residue (report-300x1500) | stays? | why |
|---|---|---|
| pairs `(c, (o, a))`, their sort, groups' records and cells, the per-group lists, `line`/`lines` tables, line strings, `join` | removed | 2, 3, 5, 6, 7 |
| checked addition per order | stays (one compare) | GIR's native range: the original bails on overflow, so must the fused code (7 keeps the original order) |
| hash table clearing | ~1.5 µs (memory.fill of the slots) | the arena is reset per tick, so the slots are not kept between ticks as report.wat keeps them; a used-slot list in the carried region would remove it but needs a frame in `call_spec` like `PInsRows`'s |
| sort of the 300 keys | same as report.wat | |
| strictness check of lines when `customer` has no key | 300 compares | `key customer(cid)` |

Expected module-only step (todo-get-1000, benchq headless 2 cores):
after 1, 2, 6 alone (render fusion on the materialized view): see
"Measured split"; after 3-4 as well: 20-25 µs (per row: the index
arithmetic, the bounds check, the call, the writes); with the scan compile
case and `PAppend` inline: 17-19 µs. report-300x1500: after 7 and the
rest, 9-11 µs, of which ~1.5 µs is the hash clearing. reach-200 (0.65 µs
handwritten, 63.6 today) renders one number: none of this applies; its gap
is the semi-naive loop's tables, not rendering.

Kill criterion: stop (and report) if, after rewrites 1, 2 and 6 with
`PAppend` (the cheap half), todo-get-1000 is not under 90 µs module-only,
or if after 3-4 it is not under 30 µs; and do not enable the pass if any
suite benchmark or the Friendzi run gets slower by more than 5% with it, or
`OL_GEN=check` disagrees anywhere. On the proof side: if the group/view
fusion lemmas (3-4, the largest) do not close in the time of the rest put
together, ship 1, 2, 6 (proved) and report 3-4 as the remaining gap with
its measured size.

### Measured split (todo-get-1000, today, module-only step)

Variants of bench/app.ol (in the worktree, untracked: `bench/fusionvar/v*`,
run by `bench/fusionvar/prof.sh` with a local `OL_SUITE_NOCHECK=1` switch
in suite.ml that skips the response check), `OL_INCR=genh OL_GEN=1
OL_GEN_KIND=w OL_WASM_PROF=1`, benchq headless 2 cores, docker on core 3,
other agents' builds running (noisy: one v2 run of 115 µs dropped), µs:

| variant | runs | step |
|---|---|---|
| v0: app.ol as is | 217, 203 | ~210 |
| v1: `response(..., "x") :- items(rid, rows)` (no fold, join or page) | 184, 172 | ~178 |
| v2: v1 with `collect((id, t))` (no row strings) | 80, 58, 55, 55 | ~56 |
| v3: no `items` view, no GET response | 0.3, 0.2, 0.2 | 0.2 |

So, of ~210 µs: rendering the rows (`show`, `escape`, the concat chain:
about 120 ns a row in the bench library) ~120 µs; collecting 1000 pairs
into the view (pairs, sorted check, `group_code`, the table) and the
response scan ~55 µs; the fold to strings, `join` and the page copy ~32
µs; everything else (request scan, the other rules, the step's epilogue)
0.2 µs. Hence the order of work: `PAppend` with rewrite 6 first (expected
~210 -> 70-80 µs: the rendering becomes ~10-15 ns a row and the join goes),
then 2-4 (-> 20-25 µs), then the bounds-check case and inlining (-> 17-19).

### Implementation status (fusion piece)

Decisions after review (coordinator, 2026-11-07): keys added to the bench
programs; `fuse` takes the checker's proved key list; names `PAppend` and
`PGroupFold kcols t z` (this piece owns `PGroupFold`); order of work 1, 2
and 6 with `PAppend`, then 3-4, then 7, then the bounds-check proposal.

- **Keys in the bench programs.** `key todo(id).` needed one change to
  check: the add rule `next todo(rid, t, false) :- request(rid, "POST",
  "/add"), form(rid, "title", t)` could make a second fact for an id that
  exists; with `not todo(rid, _, _)` added (the checker's own suggested
  fix) `ol check` proves `key todo(id)` (and `key items(rid)`).
  `key customer(cid).` and `key order(oid).` check as they are. No
  benchmark request meets the guard, so the responses are unchanged
  (bench/README.md says so).
- **Where `facts_ok` comes from, for a checked program.** Sortedness of the
  tables: `crep` (the hypothesis of `GirFrame.genh_inplace_spec`) for the
  carried tables, `StronglySorted flt` of the database for the row inputs
  (the hypothesis of `GirProof.gen_run_spec`). Keys of state relations:
  `Static.reach_keys`, first conjunct (every state reachable by
  `reach_ev` from a checked initial state has the keys `Ks`), given the
  checker's `derived_keys_ok` and `state_keys_ok` (which the verified checker
  computes; `ol check` prints them as "proved: key ..."); per tick,
  `Static.tick_keys`. Keys of input relations: `reach_keys`' hypothesis on
  `KI`. The step itself needs no fact for rewrites 6 and the chains, which
  are proved for every program.
- **Stage 1 (done: proved, Print Assumptions closed, full tree builds):**
  - `theories/Gir.v`: `rpiece` (`RLit s | RStr a | RShow a | REsc a | RIf a t
    e`, over the arguments after the accumulator; no field access, and
    `RIf` chooses between two constants, simpler than the design's
    sketch), `piece`, `render`, `PAppend ps` with
    `prim_sem (PAppend ps) (GS acc :: args) = GS (acc ++ s)` when
    `render args ps = Some s`.
  - `theories/GirFuse.v`: `uses`, renaming `ren` with `geval_ren`
    (environments that agree on what an expression reads); `pc` (a chain's
    operands as pieces, flattening nested chains and earlier `PAppend`s)
    with `pc_ok`; `chain_rw` and `chain_eq` (an *equation*: a chain that
    writes a number, an escape or a choice becomes one `PAppend` from `""`);
    `join_rw` and `join_ok` (`join` of a map becomes `join_loop`: the list
    as an array, an `XRange` whose body reads element `len - 1 - k`, so the
    elements are appended in increasing order, `jbody` merging the element's
    chain into the accumulator's `PAppend`); `fz` (bottom-up) and
    `fuse_prog`, `fuse_prog_ok`, `fuse_exec_ok`, `fuse_step_ok`.
    The program statement is a refinement, `run_prog (fuse_prog p) ins =
    Some v -> run_prog p ins = Some v`, because the loop's `PLen` bails on
    a list of 2^62 elements where `join` of the fold does not; that is all
    `gen_run_spec`/`genh_inplace_spec` need (they assume the generated code
    returned). The chain rewrite alone is an equation.
  - `theories/GirFrame.v`: `prim_sem_erase`'s new case (`render_erase`).
  - `theories/GirWasm.v`: one `prim_rt` line. `theories/GirWasmBench.v`:
    `append_fn` (reserve the worst case, extend in place when the
    accumulator ends at the arena top, else copy it; literals byte by byte
    for now, digits backwards, escape by the compare chain; the top set back
    to the end written), registered for `PAppend ps` on `YS :: ats`.
  - `runtime/wasmrt/girwasm.ml`: `OL_WASM_FUSE=1` compiles `fuse_prog` of
    the tick or step program; `runtime/gen/girprint.ml` prints `PAppend`
    (the printed OCaml kinds do not run the pass yet: `olgen` would have to
    print the fused code under the original program's key).
- **Checked**: every suite benchmark agrees through the default path (the
  Rust suite's hashes, with the key declarations) and through the Wasm
  carried kind with `OL_WASM_FUSE=0` and `=1`, both under `OL_GEN=check`,
  reload and chained (`bench/fusionvar/check.sh`). The printed OCaml
  kinds: not run through the pass yet (see above). Friendzi: not yet run
  with `OL_WASM_FUSE=1`.
- **Measured** (`bench/fusionvar/ab.sh`: module-only step, `OL_WASM_FUSE`
  0 against 1 interleaved, benchq headless 2 cores; the machine was loaded,
  so absolute times are 1.3-2x the quiet ones; ratios are the result), µs:

  | benchmark | run 1 off/on | run 2 off/on | run 3 off/on | on/off |
  |---|---|---|---|---|
  | todo-get-1000 | 244 / 179 | 417 / 326 | 310 / 223 | 0.72-0.78 |
  | todo-get-100 | 39.4 / 24.9 | 28.3 / 19.9 | 28.2 / 19.8 | 0.63-0.70 |
  | report-300x1500 | 370 / 375 | 414 / 305 | 449 / 435 | ~1 (noise) |

  So stage 1 takes about a quarter off todo-get (on a quiet machine about
  183 -> ~135 µs), not the expected 70-80 µs: **the kill criterion's first
  bar (under 90 µs after 1, 2 and 6) is not met**. Rewrites 1 and 2 are not
  in yet (they need the `sfact` analysis); the measured split says what is
  left: the collect pass (pairs, sorted check, `group_code`, ~55 µs) is
  untouched, and `PAppend`'s bench instance still does the per-byte work
  the old primitives did (literals byte by byte, escape by a compare chain:
  the rendering's cost was mostly per byte, not the temporaries). report
  does not change: its join is over 300 short lines; its cost is the
  sort and grouping (rewrite 7, `PGroupFold`).
- **PAppend idioms** (bench library only, no proof change): literals as
  8/4/2/1-byte stores of constants (`put_lit`), escape with a one-compare
  fast path for bytes at or above 64 and a 64-bit mask for the rest, the
  entities as word stores. Re-measured (same script, benchq headless 2
  cores, another agent's dune build running alongside), off / on µs:
  todo-get-1000 234/175, 247/174, 230/153 (on/off 0.67-0.75);
  todo-get-100 24.8/18.9, 21.3/18.0, 31.8/20.6; report 289/349, 423/377,
  339/309 (noise). A further few percent on todo-get; the rest of the gap
  is the collect pass, as the split predicted.
- **Friendzi** (`bench/fusionvar/fz.sh`: `fzprof friendzi.ol 20 6 2`,
  `OL_GEN=check OL_GEN_KIND=w FZ_INCR=check`): with `OL_WASM_FUSE=0` and
  `=1`, 438 ticks each, all through the generated code, all equal to
  `tick`. Suite: every benchmark agrees, both settings, reload and chained.
- **Stage 1b: the page's seed (done: proved, closed, full tree builds).**
  The fused page was still `"<ul>" ++ loop ++ "</ul>"`: the loop's text
  copied twice more. `GirFuse.seed_rw`: a chain whose pieces start with a
  constant `p` and then a loop that appends to an accumulator started at
  `""` (`abody`: the body binds a value computed without the accumulator,
  then `PAppend`s to it, reading it nowhere else) becomes the loop started
  at `p`, with the rest of the chain appended by one `PAppend`
  (`seed_rw_ok`, a refinement like the rest; `abody_eq`: such a body's
  text does not depend on the accumulator; `seed_go` by induction on the
  rounds). Gain within the noise of a loaded machine (two copies of 70 KB,
  a few µs). Checked: every suite benchmark agrees with `OL_WASM_FUSE=0`
  and `=1` (`check.sh`, the Rust suite's hashes, reload and chained), and
  Friendzi's 438 ticks, both settings, all through the generated code and
  all equal to `tick` (`fz.sh`).
- **Rewrites 1-2 measured before proving them: no gain.**
  `OL_WASM_FUSE_EXP` (girwasm.ml, measurement only, unsafe) strips, after
  the pass, every `PSortPairs [x]`/`PSortRows [x]` (`s`) and every
  `PMergeRows [PToList [XGlob _]; x]` (`m`): the most rewrites 1 and 2
  could remove. todo-get-1000 agrees under `OL_GEN=check` with either, and
  takes the same time (benchq headless 2 cores, two Rocq builds of other
  agents running, µs, rounds interleaved): on 152/139/166, `s`
  182/141/166, `m` 206/209/156, `sm` 195/156/153. The sorted check of the
  1000 pairs is a monomorphic compare a pair and the merges are of one row
  (items and response have one row per request); what the collect costs
  is building the pairs, `group_code`'s tuples and cells, the per-row
  strings and the view's lists, which only 3-4 remove. So 1-2 were not
  built: their value is as the sortedness facts that 3 needs, and those
  can be checks instead (below).
- **Kill bar 1: not met.** After 6 (with the seed) the step is 0.72 of
  the unfused one (7 interleaved rounds, medians: off 249, on 180 µs,
  same load as above), about 132 µs against the quiet machine's 183; 1-2
  would not change it (above). Per the design: stop and report.
- **Upper bound of 3-4, measured: about 35-37 µs quiet.**
  `OL_WASM_FUSE_EXP=fd` replaces app's step definitions by hand with the
  design's target shape (`exp_app` in girwasm.ml, app-specific, indices
  hard-coded): `response` as one scan of the requests that, for each GET
  "/" request, writes the page in one loop over the todos
  (`XRange 0 (PLen T_todo) "<ul>"` with `PAppend` of the row's pieces,
  then `"</ul>"`), and `items` dead (`PArr [XNil]`); no tick lookup.
  `OL_GEN=check` agrees (todo-get-10 and -1000, `exp1.sh`). Same 7
  rounds: medians off 249, on 180, `fd` 47.6 µs; per-round `fd`/off
  0.11-0.26, median 0.20: about 37 µs quiet. So rewrites 3-4 would take
  todo-get-1000 from ~132 to ~37 µs (3.6x), but by themselves not under
  the second bar (30 µs); the design's 20-25 µs assumed the per-row cost
  of the fused loop at the handwritten module's level. What remains is
  the loop itself (the rest of the step is 0.2 µs, "Measured split"):
  per row the checked `PGet`, two checked subtractions for the index, the
  `PAppend` call (reserve, the end-of-arena test, pieces, digits, escape).
  The profiling variants (`fde` title unescaped, `fdn` no number, `fdg`
  no index arithmetic) were inside the noise (two Rocq builds running);
  they need a quiet machine. The scan compile case (proposal below) and
  `PAppend` inline in `cprim0` are the two items the design names for the
  rest.
- **Rewrite 7 / `PGroupFold`**: the primitives piece's hash grouping has
  not landed on wasm-backend: its core is reserved as
  `theories/WasmGroup.v`, section `GroupCore` (key hash, linear probing,
  used-slot list, sorted keys), meant to be instantiated by `PGroupFold`
  too; `PSortPairs` is proved as a plain sort (`WasmPairs`). Not started
  here, being after the kill bar.
- **Decision (coordinator, 2026-11-08)**: proceed with 3-4 despite bar 1,
  because the hand-built target measured 3.6x; by the plan below (run-time
  checks, `XIf check fast orig`, no facts threaded, no new hypotheses on
  `gen_run_spec`/`genh_inplace_spec`), each part shipped as proved with
  its agreement check and A/B. Then 7 with `PGroupFold` on the primitives
  piece's `WasmGroup.GroupCore` (or a minimal grouping of this piece's,
  swapped later). Rewrites 1-2 stay unbuilt (measured reason above). The
  scan compile case and `PAppend` inlining go to the compiler piece's
  queue.
- **Part (i) done (third holder, 2026-11-08; proved, closed, whole tree
  builds; not yet used by the pass, so no output or timing changes and no
  agreement run was needed).** In `theories/GirFuse.v`, section
  "Emitting in front of an accumulator: foldr/build":
  - `bsub c k e`: the syntactic class `prep` and the substitution in one
    function. It checks that `e`, with the accumulator at local `k`, is
    `XVar k`, `XCons h (XVar k)` (`h` not reading `k`), `XIf a _ _` /
    `XLet a _` (`a` not reading `k`), `XWith es b` with `XVar k` at exactly
    one position `j` of `es` and no other element reading `k` (`wpos`,
    `wpos_evals`; then `b` at local `j`), or `XRange lo hi (XVar k) b`
    (`lo`, `hi`, `b` not reading `k`, resp. `k + 2`; `b` at local 1). It
    replaces each emission `XCons h (XVar k)` by `XWith [h; XVar k] c`, the
    step `c` of a fold seeing exactly the row (0) and the accumulator (1).
    This covers every shape `cg_plan` makes (the dump of app's `items`:
    `with([v3; v0]; range(...))`, `if(...; ...; v2)`, the `PBsearch`
    ranges whose bounds are `let(v1; PBsearch(g13; v0))`).
  - `bsub_ok`: if the substituted expression returns `r` with any value
    `a` at local `k`, then there is a list `E` such that the original puts
    `E` in front of *every* list at local `k` (`GL (E ++ l)`) and
    `foldc G c E a = Some r` (the right fold of the step). So the rows are
    independent of the accumulator (the design's "prep" fact) and the
    fold over them is the substituted code (foldr/build).
  - `bfuse_ok`: `XFoldR (XWith [XNil] e) z c` (how GirGen wraps a rule's
    rows) refines to `XWith [z] (bsub c 0 e)` when `c` reads only locals 0
    and 1 (`fvl 2 c`; `fvl_uses`, `foldc_foldr`).
  - `rsub`/`rsub_ok`: the same with every scan on the way to an emission
    turned around (`XRange lo hi (XVar k) (XLet (rix lo hi) (ren (up S)
    b'))`, round `t` reading index `(hi - 1) - (t - lo)`), so the step sees
    the rows in list order: `foldlc` (left fold). This is what a builder
    needs (the page: `PAppend` of each row's pieces onto the accumulator,
    first row first).
  - Helpers: `geval_upd`/`gevals_upd` (an expression not reading local
    `length pre` does not see what is there), `nth_mid`, `nth_upd`,
    `foldc_app`, `foldlc_app`, `sub_inv`, `sh2_eval`, `skipn_nth`.
- **How to continue with (ii)-(iv), as the third holder sees it** (not
  built; read with the dump in mind: `OL_WASM_FUSE_DUMP=1`, app's step
  definitions 7 = `items` = global 15, 9 = `response` = global 17; inputs
  are globals 0-7, definitions 0-6 = globals 8-14, request = 11, tick = 13,
  todo = 14, items' row input = 9, response's = 12):
  - *Group point.* `items`' pairs come from `pc = XRange 0 (PLen T) (XVar
    0) (XLet (PGet [T; XVar 0]) B)`; `B` (accumulator at 2) is a prefix of
    `XLet`s and `XIf _ _ (XVar acc)` (app: `let(proj0/3(v0); if(GET; if("/";
    ...)))`) ending at a point `S` whose environment holds the group key
    (`rid`). Every emission below `S` has the key `XTup [XVar g]` where
    `g` traces back (through `XWith`/`XLet`/`XRange`, like `wpos` traces
    the accumulator) to one local `g_S` of `S`'s environment: extend
    `bsub` to carry that renaming (it already carries `k`) and to check
    it at each emission. Then the fused per-outer-row code at `S` is
    `XLet (vals) (XIf (vals is []) acc (XCons (XTup [XVar g_S; vals]) acc))`
    with `vals = bsub (XCons (XProj 2 1 (XVar 0)) (XVar 1))` of `S` started
    at `[]` (bind `XNil` with `XLet` and rename `S`'s accumulator onto it:
    `ren`/`geval_ren`, `geval_upd`).
  - *(ii) sortedness without facts.* Under the check, the pairs are
    `concat` over the passing outer rows `i` of `map (pair K_i) V_i`; then
    `gsorted pair_cmp` holds when (a) consecutive values of one group are
    `gcmp`-increasing and (b) the keys of consecutive nonempty groups are
    `row_cmp`-increasing; and `fold_right gstep [] (concat ...) = map
    (fun i => GT [K_i; GL V_i])` of the nonempty groups when `row_eqb
    K_i K_i` and consecutive keys differ (a short induction on `gstep`,
    in `GirProof` terms; `group_code_sim` needs the keys decodable, which
    `PRowEq` in the fused code guarantees). (b) is cheap to check per
    request in the fused loop: `PRowCmp [K_i; k_next] = -1` against the
    head of the accumulator (the next group's row), bailing otherwise —
    a refinement may bail, and on a checked program with `key
    request(rid)` it never does. (a) per row: the coordinator's table
    check (the inner table's key column strictly increasing, `key
    todo(id)`) needs the emitted value's first field traced to that
    column (same renaming as the key) and `value_cmp` on tuples being
    lexicographic; a per-row `PCmp` of the values against the
    accumulator's head is simpler to prove but costs a compare call a
    row and stops working once view fusion stops building the values.
    The trace is the better investment.
  - *(iii) without merging.* `response`'s two rules can stay two sorted
    lists (`PMergeRows (PMergeRows base (PSortRows R1)) (PSortRows R2)`):
    rewrite `R1` (the scan of `items`) into a scan of the requests that
    emits, per passing request with nonempty `vals`, the same head (the
    lists are then equal, so the sorts and merges are untouched), and
    rewrite `R2`'s existence test on `items` (a `PBsearch` range of global
    15 testing `proj0/2 == rid`) into "this request's `vals` is empty"
    (the same per-request code, run for the test; the proof needs the
    binary search's range on `items`, a `PSortRows` result and so strictly
    sorted, to hold exactly the rows with that `rid`: GirProof's
    `cand_range` lemmas). That avoids the
    `gmerge`/`sort_dedup` lemma (iii) needed; the two scans of the
    requests cost per request, not per todo. The page code of `R1`
    (`let(PArr(v0); range(...PAppend(v2; proj1/2(v0))))` after stage 1)
    then becomes `rsub` of `S` with the page step (`PAppend` of the row's
    text onto the accumulator) started at `"<ul>"`, the tuples the value
    and the pair build dropped by a projection-of-tuple rewrite that keeps
    the dropped fields' evaluation as `XLet`s (they are variables), and
    the text's `PAppend("", ps)` merged into the step's (as `jbody`
    does).
  - *(iv) dead `items`.* With `R1` and `R2` no longer reading global 15,
    `items` is replaced by `XIf check (XConst (GA [])) items` with the
    same check as the readers (it reads only inputs, so both evaluate it
    alike); the program lemma needs `items` to return when the check
    holds (`total`, or: the fused readers ran the same per-request code,
    so `items`' code returns on the same data).
- **Part (ii) and the group point (fourth holder, 2026-11-08; proved,
  closed, whole tree builds; commits 66ff4fa, 9f8eae8).** New file
  `theories/GirFuseGroup.v`, after `GirFuse` (no change to `GirFuse.v`):
  - The rewrite (`grw`): `rows_of_groups 1 (group_code (PSortPairs ts t
    [XWith [XNil] pc]))` (matched with `peq`, an equality on the shapes the
    group code is made of; `gbody_ok`/`mbody_ok` tie it to GirGen's
    definitions by `reflexivity`) becomes `XWith [XNil] pc'`: the pairs, the
    sort, `group_code` and the rows' map are gone. `pc'` is `gsub` of `pc`:
    `bsub`'s shapes above the group points, and at each group point (the
    first node, top-down, whose emissions' key is a local it sees: `ekey`
    guesses it, untrusted) `gpt`: the values `V` (the node's code with each
    emission `XCons (XTup [XTup [XVar g']; v]) acc` replaced by `vstep`:
    `v` in front of the accumulator, checked `PCmp v head = -1`; `vsub`
    traces the key local through `XLet`/`XWith`/`XRange` like `wpos`
    traces the accumulator), started at `[]` (`XLet XNil` and the
    accumulator's local renamed onto it, `geval_ren`); if `V` is not empty,
    the row `(key, V)` in front of the rows, checked against the head
    row's key (`PCmp key (proj0 head) = -1`) or, last group, `PRowEq` of the
    key with itself (decodes). Any failed check bails (`XBail`).
  - Proof: `vsub_ok` (the original emits `map (pk K) V` in front of any
    list, `V ++ la` is `gcmp`-sorted), `gp_ok`/`gsub_ok` with the invariant
    `inv nk a P` (the rows `a` are `map rowg (gfold P)`, `P` strictly
    `pair_cmp`-sorted with decodable one-field keys), `gfold_grp` (a sorted
    group in front of `P` is one more group), `sorted_grp`, `gc_ok`
    (`group_code`'s fold on such pairs, without `group_code_sim`'s
    decodable values), `mb_ok`, `grw_ok`; the pass `gz` (bottom-up, at
    every `XFoldR`), `fuse_all = gz_prog o fuse_prog`, `fuse_all_ok`,
    `fuse_all_exec_ok`, `fuse_all_step_ok`: closed.
  - Keys of one field only (`gp` requires `nk = 1`): the compiler types a
    loop's accumulator from `YL YBot` up, and in the first round the head
    row has type `YBot`; a primitive on a `YBot` argument is unreachable
    code (`cprim0`), but `XTup [proj0 head]` has type `YT [YBot]`, and
    `PRowCmp`'s instance refuses two different tuple types. So the key
    field is compared by `PCmp`, which for one field is exact. Several
    fields would need a lexicographic chain of `PCmp`s.
  - Wiring: `OL_WASM_FUSE=1` now compiles `fuse_all`; `OL_WASM_FUSE=s1`
    `fuse_prog` alone (stage 1, for A/B). `bench/fusionvar/abx.sh` takes
    `ABX_FUSE` (default `0 1`).
  - Checked: todo-get-10/100/1000 and todo-post-1000 agree with
    `OL_WASM_FUSE=0` and `=1` under `OL_GEN=check`, reload and chained
    (`check.sh`); Friendzi 438/438 with both (`fz.sh`), all through the
    generated code and equal to `tick`. **reach-200 and report-300x1500
    bail with `OL_WASM_FUSE=1`** ("generated tick (in place) bailed"): their
    group points (reach def 10, report defs 8 and 10) are one row of a
    table whose first column (the key) repeats, so consecutive group points
    have *equal* keys and the key check fails. The proof is right (a
    refinement may bail) but the host treats a bail as fatal, so the pass
    must not stay on by default as it is. Fix (next): when the head row's
    key equals the key (`PCmp = 0`), start `V` from the head row's values
    instead of `[]` (`vstep` then checks the merged run) and replace the
    head row by `(head key, V ++ vs)`; in the proof, `gfold` keeps the
    head group's key (`gfold_run` holds for row-equal keys) and the head
    group's values are `gcmp`-sorted (a lemma from `gsorted pair_cmp P`
    on the leading run). Or check first and fall back (`XIf valid fast
    orig`, the plan's form), at the price of a second run where it fails.
  - Measured (`abx.sh`, `ABX_FUSE='0 s1 1'`, `ABX_ROUNDS=5`, benchq
    headless 2 cores, module-only step, todo-get-1000, µs; other
    agents' Docker builds may have been running): unfused 185-193 (median 191), stage 1 (`s1`)
    124-129 (127), with the group point (`1`) 75.6-78.7 (75.9). So
    0.40 of unfused, 0.60 of stage 1; the hand-built target is 37 µs: what
    is left is `items` itself (the rows and the per-row strings are still
    built, then scanned by `response`), i.e. (iii)-(iv).
- **Equal keys, and where group points are made (fifth holder,
  2026-11-08; proved, closed, whole tree builds).** In `GirFuseGroup.v`:
  - `gpt` now matches on the accumulator of rows first. No row yet: as
    before (`V` from `[]`, `PRowEq` decode check). A head row: `PCmp` of
    the key with the head row's key; `0` (consecutive group points of one
    group): the group's code runs from the head row's values `W`
    (`rk 4 k ev` with `proj1 head` bound), so `vstep` checks the merged
    run, and the head row becomes `(proj0 head, V ++ W)`; `-1`: `V` from
    `[]` and, if not empty, the row `(key, V)` in front (no second key
    check); anything else bails. `rk d k ev` is the renaming
    (accumulator to local 0, the rest `d` deeper), `rk_ok`.
  - Proof: `gfold_hd` (the head group of sorted pairs starts with the
    first pair's value, its key decodes like the first pair's, its values
    are `gcmp`-sorted), `gfold_run2` (values with a row-equal key join the
    head group, which keeps its key), `gfold_app`, `sorted_run`,
    `pair_cmp_pk2`, `eq_z`, `pcmp_zero`; `gp_ok` redone by cases on the
    head row. No change to the invariant `inv` or to `grw_ok`.
  - **Where group points are made (untrusted heuristics, for speed only;
    the run-time checks decide correctness).** Equal keys alone left two
    bails: report def 8 (orders grouped by customer: the key is a
    *second* column of the scanned table, out of order) and Friendzi def
    215 (the values are computed by arithmetic, out of order). A bail is a
    cliff (the host falls back to the interpreter), so `gsub` now carries
    tags of the locals (`tag`: 1/2/3 the outermost scan's index, row, first
    field; 4 the second field of a two-field outermost row; 7/6/5 an inner
    scan's index, row, first field; `top` says whether a scan was entered)
    and `gp` fires only when the key is tagged 3 and every emitted value
    (or its first tuple field) is tagged 4 or 5 (`vgood`/`lead_ok`). The
    proof only threads the arguments (`gsub_ok` holds for every tagging).
    Residual risk, by design: a value tagged 5 comes in order within one
    outer row, so two outer rows with the same key (an outer table without
    a key on that column) and inner values out of order would still bail;
    app's `request(rid)` is keyed. The exact fix is a dedup-tolerant
    `vstep` (equal values skipped, as `sort_dedup` drops them), which needs
    `inv` restated over `sort_dedup pair_cmp E` (WasmSortV's
    `sort_dedup_eq` characterization, with a predicate on which `pair_cmp`
    `Eq` is equality), or the check-then-fall-back form.
  - Checked: `check.sh` over all six suite benchmarks, `OL_WASM_FUSE=0` and
    `=1`, reload and chained: all agree, none bails (reach-200 and
    report-300x1500 included); Friendzi 438/438 with both, all through the
    generated code (`fz.sh`). report's def 8 is now left unfused (it is
    rewrite 7's case), def 10 is fused.
  - Measured (`abx.sh`, `ABX_FUSE='0 s1 1'`, `ABX_ROUNDS=5`, benchq
    headless 2 cores, module-only step, µs, medians of 5; other agents'
    Docker builds may have been running): todo-get-1000 unfused 181.1,
    `s1` 127.2, `1` 79.5 (0.44 of unfused; unchanged by this commit);
    reach-200 unfused 51.6, `s1` 58.4, `1` 50.4 (stage 1 alone is slower
    on reach; the group point brings it back to unfused).
  - Diagnostic: `OL_WASM_FUSE_ONLY=n` (girwasm.ml) takes definition `n`
    from the whole pass and the others from `GirFuse` alone (how def 215
    was found: one `fzprof` run per fused definition).
  - Fifth holder stopped here (context). Deliverables (iii), (iv) and 7
    not started. What (iii) needs that the plan above leaves implicit:
    `response` reads `items` as a *global* (g15), so the rewrite is
    program-level, not per expression: a step of `fuse_prog`'s kind that
    rewrites definition j using definition i < j's code (`run_defs`
    gives `nth_error G i = geval G_i [] d_i` with `G_i` a prefix of `G`;
    a lemma that `geval` only reads globals below its own index, so the
    prefix suffices). Then R1's scan of `PArr(PMergeRows(PToList g9;
    PSortRows(rows)))` needs: `g9` empty (a run-time check `PLen g9 = 0`,
    or the merge with `[]`), `PSortRows` the identity on the group rows
    (strictly sorted by key: from `inv`, `gfold` of strictly sorted pairs
    gives strictly increasing keys), and the scan by index over the array
    equal to a fold over the list.
- **Next for (iii)-(iv)** (not started): as planned above; `items` is now
  `PArr(PMergeRows(PToList g9; PSortRows(with([nil]; foldr(with([nil];
  range over g11 ... gpt ...); v0; cons)))))`, so `R1`'s scan of `items`
  can become the same range over the requests with `R1`'s per-row code in
  place of `gpt`'s row (bfuse/bsub over the `foldr` copy first), and the
  checks of (ii) are already per request.
- **Sixth holder (2026-11-08; stopped early on the coordinator's
  wrap-up): `theories/GirFuseView.v`, proved, closed, NOT wired.**
  - *Why not the plan's (iii)-(iv) as written.* Rewriting `R1` into a scan
    of the requests and `R2`'s existence test into "this request's values
    are empty" makes *both* readers run the group's code (the per-todo
    strings, the dominant cost) for every GET "/" request, and (iv) can
    then only remove `items`' one run: the values `V` are built twice
    where today they are built once, a regression for todo-get-1000. A
    win needs (a) `R2`'s test as a *light* emptiness test (the group's
    code with each emission replaced by "found", no values built; its
    refinement argument comes from `R1`'s full run in the same
    expression, which shows `items`' code returns), and (b) `R1`'s page
    built straight from the emissions (no `V`, no per-row strings). (b)
    has an order problem: the group's code scans the todos with
    `XRange`, which runs the indices *descending* and conses, so `V` is
    ascending; the page appends `V` ascending. Appending at emission time
    needs the inner scan run ascending: the `prep` class of the second
    holder's handoff (a body that only puts its emissions in front of the
    accumulator gives `E_lo ++ ... ++ E_hi-1 ++ init`), with the value
    order check (`vstep`'s `PCmp`) kept on the todo id against the
    previous one (a pair state, or the page's own last id).
  - *What is built (the foundation for that).* A program-level step that
    moves a view read by exactly one definition into that reader:
    `inl ni p q` makes definition `q` `XGLet d_p (gren (vsig c c') d_q)`
    (`c = ni + p` the view's global, `c' = ni + q` the `XGLet`'s) and
    definition `p` `XPrim PArr [XNil]` (not `XConst (GA [])`: `compile`
    refuses `GA` constants). Checks: `p < q`, `d_p`, `d_q` without
    `XGLet` and reading only earlier globals (`gok`), no other definition
    nor the main reads `c` (`rdc`). Lemmas: `geval_exc` (two global
    environments differing only at `c`), `geval_gren` (renaming globals),
    `gren_id`, `run_defs_app`/`_ext`/`_exc`; `inl_ok` (refinement of the
    program, for `length inputs = ni`); `vpick_go` (untrusted: the first
    definition shaped `PArr(PMergeRows(PToList g; PSortRows _))` with a
    single reader and not read by the main); `view_prog`, `fuse_view ni
    = view_prog ni o fuse_all`, `fuse_view_ok`, `fuse_view_step_ok`
    (`ni = length ins + length tabs`): Print Assumptions closed.
    After it, (iii)-(iv) are an expression-level rewrite of `XGLet d_p
    body` (the `refines` framework of `fz`/`gz`), dropping `d_p` once
    `body'` no longer reads global `c'` and its success implies `d_p`'s.
  - *Not done:* wiring (`girwasm.ml`: `C.fuse_view (List.length
    k.C.gk_rels + List.length k.C.gk_states) p` for the step programs
    only, `Extract.v` to export `GirFuseView.fuse_view`; check with
    `OL_WASM_FUSE_DUMP=1` that app picks (7, 9), i.e. ni = 8), so no
    agreement run or A/B was made for it; it is expected to change no
    timing by itself. (iv), rewrite 7, the dedup-tolerant `vstep`: not
    started. todo-get-1000 stays at 79.5 µs (fifth holder's figure).
  - *Tree:* wasm-backend's 63cf334 (carried-state agent) lists
    `theories/GirWasmCarriedFoot.v` in `_CoqProject` without committing
    it, so `build.sh` stops at once on wasm-backend and here; with that
    line filtered out the whole tree builds (this commit included).
- **The view step wired (seventh holder, 2026-11-09; branch `wasm-fuse`).**
  `OL_WASM_FUSE=1` now compiles `GirFuseView.fuse_view ni` for the step
  programs (`ni = List.length gk_rels + List.length gk_states`,
  `fuse_view_step_ok`) and `fuse_all` for the tick programs (their input
  count is not passed); `OL_WASM_FUSE=g` is the step without the view step
  (A/B), `s1` as before. `Extract.v` exports `GirFuseView.fuse_view`.
  `OL_WASM_FUSE_DUMP=2` prints constants and `PAppend`'s pieces.
  - Dump (todo-get-10): app picks `(7, 9)`: definition 7 is `PArr(nil)`,
    definition 9 is `glet(items; response)` with the response reading
    global 17 (the `XGLet`'s own).
  - Checked: `check.sh` (all six suite benchmarks, default path and the
    Wasm carried kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`,
    reload and chained): every hash equal, nothing bails or differs.
    Friendzi (`fz.sh`): 438/438 with both settings, all through the
    generated code and equal to `tick`; it needs `FZ_NOPROVE=1` now: since
    main's merge (bb3d9c1) the checker stops on Friendzi's `always
    pname(...) => len(name) >= 3 ...` (rule at line 501) before any code
    is generated, with either setting.
  - Measured (`abx.sh`, `ABX_FUSE='0 s1 g 1'`, `ABX_ROUNDS=5`, benchq
    headless 2 cores, module-only step, todo-get-1000, µs, medians of 5;
    no other benchmark queued, other agents' builds possible): unfused
    189.1, `s1` 106.0, `g` (group points, no view step) 73.1, `1` (with
    the view step) 76.3: no change beyond the noise, as expected.
  - Tooling: wasm-backend's runtime now needs `digestif` (main's crypto
    merge), which `ol-dev:wasmrt` lacks (`bench/`, `bin/`, `web/`
    stop at "Library digestif.c not found"); the scratch image
    `ol-dev:wasmrt-dg` (`FROM ol-dev:wasmrt`, `opam install
    --switch=5.3.0+flambda -y digestif`) builds them. Rebuilding
    `ol-dev:wasmrt` from the current `ol-dev:par` would do the same.
- **Part (iii), corrected: what is built and the worked-out plan (seventh
  holder, 2026-11-09; `theories/GirFuseResp.v`, proved, closed, NOT
  wired).**
  - *Built.* `psub m c k kc e` (two substitutions of one emitting code
    `e`, accumulator at local `k`, key traced through `kc` as
    `GirFuseGroup.vsub` does, scans turned around as `GirFuse.rsub`):
    `m = true` is the PAGE code, each emission `XCons (XTup [XTup
    (map XVar kc); XTup [a; b]]) acc` becoming `XLet a (pmerge (S k) (ren
    S b))` (`pmerge`: `b`, a `PAppend ps` from `""` under `XLet`s, appended
    to the page at local `k` instead: no string and no tuple allocated, so
    the page stays at the arena top and grows in place); `m = false` is
    the LIGHT code, each emission `XWith [a; acc] c` (the step `c` sees
    only the first field). `psub_ok`: when both return (any accumulators
    `a1`, `a2`), `e` puts `map (pk K) V` in front of *every* list, the page
    is `foldp V a1` (each value `GT [_; GS s]`, `s` appended) and LIGHT is
    `foldlc c (map fst2 V) a2`. One induction for both runs; the scan case
    needs the two runs' outer environments equal, which `psub_uses` (the
    rewritten code reads no local the original does not, besides the
    accumulator) gives through `geval_upd`; `ren_uses`, `pmerge_uses`.
    `lstep` (LIGHT's step: accumulator `GInl GU`, then `GInr (GT [last;
    GI n])`; first value decode-checked by `PRowEq`, each next one `PCmp`
    above the last, `n` counted with checked `PBin OAdd`) and `lstep_ok`:
    the ids are `gcmp`-sorted, decode, and their count is `in_range`.
    `vals_sorted` (plan step (b): with `foldp_shape`, the values `GT [x;
    GS s]` are `gcmp`-sorted and decode when their `x`s are) and
    `range_concat` (the core of step (a): a scan whose round at index
    `nl + j` puts `nth j Es []` in front of any accumulator returns
    `concat Es`, increasing index order).
  - *Why the count.* The original's page loop does `PLen (PArr V)`, which
    bails when `length V` is out of range; the fused code never builds
    `V`, so without a bound the fused code would return where the original
    bails (not a refinement). `lstep`'s checked count is that bound.
  - *Pipeline (decided, not built).* Work on items *before* `gz` (the
    group points): `fuse_resp ni = gz_prog o resp_prog ni o view_prog ni
    o fuse_prog`. `view_prog`'s `vshape` matches items there too; the
    pre-`gz` items has the plain pair emissions `psub` needs (after `gz`
    they are `vstep`s, which read the accumulator). Items there (app):
    `PArr(PMergeRows(PToList(g9); PSortRows(with([nil]; foldr(GRP; v0;
    cons(v0; v1))))))`, `GRP = foldr(foldr(PSortPairs ts t [with([nil];
    pc)]; nil; gbody); nil; mbody 1)`, `pc = range(0; PLen(g11); v0;
    let(PGet(g11; v0); let(proj0/3(v0); S)))`, `S` emitting
    `cons(tup(tup(v_rid); tup(id; let(..PAppend[pieces]("";..)..))); acc)`
    (accumulator local 3, key local 0).
  - *Target of `resp_rw` on `glet(items; response)`* (`OL_WASM_FUSE_DUMP=2`
    gives the exact response: `PArr(PMergeRows(PMergeRows(PToList(g12);
    PSortRows(R1)); PSortRows(R2)))`, `R1` scanning `g17` with the row
    code `F0 = let(proj0/2(v0); let(proj1/2(v1); with([v4; v0; v1];
    cons(tup(v2; 200; "text/html"; let(v1; concat(PAppend[](LOOP);
    "</ul>"))); v0))))`, `LOOP = let(PArr(v0); range(0; PLen(v0); "<ul>";
    let(PGet(v2; sub(sub(PLen(v2); 1); v0)); PAppend[str0](v2;
    proj1/2(v0)))))`; `R2` testing `MEMB = range(let(v1; PBsearch(g17;
    v0)); let(v1; PBsearch(g17; v0)); false; let(PGet(g17; v0);
    if(eq(proj0/2(v0); v4); true; v2)))` per GET "/" request):
    `if(CHK; response'; bail)` with `CHK` = g9 empty and the request
    table's first column strictly increasing and decodable (a loop of
    `PCmp`s, one `PRowEq`); `response'` the response with
    `R1' = with([nil]; range(0; PLen(g11); v0; let(PGet(g11; v0);
    let(proj0/3(v0); let(with([v0; v1; v2; inl(()); nil]; psub false
    lstep 3 [0] S); let(with([v1; v2; v3; "<ul>"; nil]; psub true _ 3 [0]
    S); case(v1; v6; cons(tup(v3; 200; "text/html"; concat(PAppend[](v1);
    "</ul>")); v6))))))))` (the trailing `nil` in the `with`s: `pc`'s `S`
    runs in `rid :: row :: GI t :: acc :: [GL []]`, the `with([nil]; ...)`
    binding last, and `psub_ok`'s universal statement keeps the `post`
    of the run it is given, so the fused runs must have the same `post`;
    PAGE computed even when LIGHT is empty, so `psub_ok` always applies;
    it is the constant "<ul>" then) and `R2'` =
    `R2` with a LIGHT bound after `proj0/3` and `MEMB` replaced by "LIGHT
    is `inr`" (the `with([v3; v0]; ...)` around `MEMB` passes it:
    `with([v4; v1; v0]; ...)`). No `g17` read is left: drop the `glet`.
  - *Proof plan, in order* (each a lemma; statement sketches):
    (a) `pc` returns `concat_t (map (pk [rid_t]) V_t)` (ascending `t`)
    when every round's `S` is universal with `V_t` (from (`psub_ok`) in
    `R1'`'s round `t`); a range induction like `rsub_ok`'s `RO`.
    (b) values sorted: `foldp` success gives each value `GT [x; GS s]`;
    `lstep_ok` gives the `x`s sorted and decodable; `gcmp` of two such
    pairs is `value_cmp` of the `x`s (`VPair`, lexicographic), so `V_t` is
    `gcmp`-sorted and decodable.
    (c) items' value under `CHK`: `sort_dedup pair_cmp E = E` (sorted:
    within a round (b), across rounds the keys by `CHK`); `gc_ok` (keys
    decode) gives `gfold E`; `gfold_grp` repeatedly: one group
    `GT [GT [rid_t]; GL V_t]` per round with `V_t <> []`; `mb_ok`; the
    identity `foldr`; `sort_dedup row_cmp rows = rows` (`rid`s increasing,
    rows decode by (b)); `gmerge [] = id`; so `X = GA [GT [rid_t; GL V_t] |
    V_t <> []]`.
    (d) `R1` over `X` = `map f rows` (range over an array by index, like
    `GirProof.range_go_get`), `f` from `F0` matched against a template
    (`peq` with the constants `200`, `"text/html"`, `"<ul>"`, `"</ul>"`
    pulled out) and evaluated: `LOOP` of `V` = `foldp V "<ul>"` (`PAppend
    [RStr 0]` is `pstep`; `PLen` in range by `lstep_ok`).
    (e) `R1'` = the same list (per round: `case` on LIGHT is `inr` iff
    `V_t <> []`).
    (f) `MEMB` on `X` for request `t` is `V_t <> []`: `GirProof.bsearch_ok`
    (rows of `X` decoded and strictly sorted) bounds the candidates to the
    rows with key `rid_t`; `CHK` makes `rid_t` unique among all requests.
    (g) `resp_prog`: index-aware (the `XGLet`'s value is global `ni + q` =
    `length G`, which `R1`/`R2` read), and the parts of `B` kept in `B'`
    must not read that global (`rdc`).
    (h) wiring: `OL_WASM_FUSE=1` to `fuse_resp` for step programs; check
    with `OL_WASM_FUSE_DUMP=2`, `check.sh`, `fz.sh` (`FZ_NOPROVE=1`), A/B.
  - *Cost expectation.* Per todo row: LIGHT (a `PGet`, projections, a
    `PCmp`, one small tuple and sum) in `R1'` and again in `R2'`, PAGE
    (the pieces appended in place). Perhaps 45-50 µs against `fd`'s 37;
    merging `R1'`/`R2'` (one scan writing every GET "/" page, the empty
    one included; `gmerge` of two sorted lists with disjoint keys) removes
    the second LIGHT.
  - todo-get-1000 now: 76.3 µs (`OL_WASM_FUSE=1`, medians above).
  - Seventh holder stopped here (context). Next: the rest of (a) (from
    `R1'`'s run, each round's `psub_ok` with `pre = [rid; row; GI t]`,
    `post = [GL []]`, `KK = Some [rid]`, then `range_concat` for `pc`),
    then (c)-(h). (iv) is the `glet`'s disappearance in (g) (nothing else
    reads items: `vpick` checked that). Rewrite 7 not started.
- **Parts (iii)-(iv) done, by a light table (eighth holder, 2026-11-09;
  `theories/GirFuseRespProg.v`, proved, Print Assumptions closed, whole tree
  builds; wired: `OL_WASM_FUSE=1` compiles `fuse_resp ni` for the step
  programs).**
  - *Design, changed from the plan (a)-(h) above.* The plan rewrote `R1`
    into a scan of the requests and `R2`'s `MEMB` into a LIGHT run per
    request (two LIGHT runs; deliverable (2) would then merge them with a
    `gmerge` lemma). Built instead: `glet(items; B)` (definition 9 after
    `view_prog`) becomes `if(PLen(g9) = 0; glet(T; B'); bail)` (`rrw`).
    `T`, the *light table*, is one scan of the requests (`pc`'s own range
    and row/id lets) that runs per request LIGHT (`psub false lstep`) and
    PAGE (`psub true`, started at `R1`'s loop's open string `"<ul>"`,
    found by `findo`, untrusted) and, when LIGHT found values, puts the row
    `(rid, page)` in front (`inner`): `PRowEq` decode check when it is the
    last row, else `PCmp` of the id below the next row's (so the ids need
    to increase only among requests with values). `B'` is `B` with `R1`'s
    page loop replaced by the row's page (`rwt`: `R1` matched as the
    template `r1t c m1 m2 cl (loopt o)` by `r1m`, which becomes `r1t ...
    (XVar 0)`); `MEMB` (template `memt`, `mm`) is left as it is: it reads
    only the rows' first columns and binary-searches on them, which are
    the same in `T` and in items' value. Every other read of the view's
    global is refused (`okc`). So LIGHT runs once (deliverable (2)'s aim),
    and neither a merge lemma nor `GirProof.bsearch_ok` is needed.
  - *Proof.* `scan_go` (each round of `T`'s scan: `psub_ok`, `lstep_ok`,
    `vals_sorted`; the row in front or not; the ids sorted and decodable),
    `pc_val` (`range_concat`), `es_props` (pairs sorted, keys decodable,
    `gfold` one group per request with values: `sorted_grp`, `gfold_grp`),
    `grp_val` (as `grw_ok`), `rows_sorted`, `g9_empty`, `items_ok` (items'
    code returns `GA [(rid, V) | V <> []]`), `loop_val` (`LOOP` over `V` is
    the page), `r1_ok`, `mm_eval` (`gbs_same`), `rwt_ok` (congruence over
    `B`: `sel`/`selb` decide each node), `rrw_ok`, `rdefs_ok`,
    `resp_prog_ok`; `fuse_resp ni = gz_prog o resp_prog ni o view_prog ni
    o fuse_prog`, `fuse_resp_ok`, `fuse_resp_step_ok`.
  - Dump (`OL_WASM_FUSE_DUMP=2`, todo-get-10): definition 9 is
    `if(PBin eq(PLen(g9); 0); glet(PArr(with([nil]; range(0; PLen(g11);
    ... LIGHT ... PAGE ... case ...))); B'); bail)`.
  - Checked: `check.sh` (all six suite benchmarks, default path and the
    Wasm carried kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`,
    reload and chained): every hash equal, nothing bails, differs or is
    refused. Friendzi (`fz.sh`, `FZ_NOPROVE=1`): 438/438 with both
    settings, all through the generated code and equal to `tick`.
  - Measured (`abx.sh`, `ABX_FUSE='0 s1 g vw 1'`, `ABX_ROUNDS=5`, benchq
    headless 2 cores, module-only step, todo-get-1000, µs, median (min-max)
    of 5; other agents' builds possible): unfused 188.5 (188.0-222.7),
    `s1` 108.5, `g` 68.4, `vw` (the view step, the previous `=1`) 72.3,
    `1` **61.2 (57.4-63.9)**: 0.32 of unfused, 0.85 of `vw`. Not the
    45-50 hoped. What is left against `fd` (47.6 in the same conditions
    earlier): LIGHT per todo (a `PGet`, projections, `PCmp`, a tuple and an
    `inr` allocated per row, checked add) and two copies of the 70 KB page
    in `B'` (`PAppend[](page)`: the page is no longer at the arena top once
    `T`'s rows are allocated; then the `concat` with `"</ul>"`).
  - Next (not done): append `R1`'s close string (`cl`, `"</ul>"`) to the
    page in place at the end of PAGE (`PAppend [RLit cl]`, the page is then
    at the arena top) and let `B'` take the finished page (`r1t`'s last
    field `XVar 1`; equal to the original by `append_nil_r`): removes both
    copies. Then LIGHT's state unboxed (count and last id as two values).
  - Tools: `OL_WASM_FUSE=vw` is the previous `=1` (view step without the
    light table), `=v` the view step on `fuse_prog` alone (diagnostic, the
    shapes before the group points); the dump prints `PBsearchU` for the
    upper bound. benchq cannot start `./wasmrt.sh` itself: run a wrapper
    (`benchq -- bash wrapper.sh`). Pitfall: `f_equal` on a goal
    `bs_result (gbs bs_fuel ...) = bs_result (gbs bs_fuel ...)` runs for
    many minutes (conversion through the halvings); rewrite with an
    equation instead.
- **The page copies removed (ninth holder, 2026-11-09; proved, Print
  Assumptions closed, whole tree builds).** In `GirFuseRespProg.v`: `findo`
  now returns `R1`'s open *and* close strings (`(o, cl)`, `"<ul>"`,
  `"</ul>"`); `inner o cl L P` binds the page as `PAppend [RLit cl] (with(...;
  PAGE))`, so the close is appended where the page ends, at the arena top
  (in place, no copy); `B'`'s row is `rowexp2` (`tup(rid; 200; "text/html";
  v1)`, the finished page taken as it is) instead of `concat(PAppend[](page);
  "</ul>")` (two copies of the 70 KB page). Proof: `rfact`/`fok` say the
  row's page is `GS (ps ++ cl)` with `foldp V (GS o) = Some (GS ps)`
  (`foldp_gs`, `close_eval`); `r1_round` equates `rowexp2` over it with the
  original's `concat(PAppend[](LOOP); cl)` (`append_sem`, `append_nil_r`,
  `concat_sem`); `r1m` checks the template with `XConst (GS cl)`.
  - Checked: `check.sh` (all six suite benchmarks, default and Wasm carried
    kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`, reload and
    chained): every hash equal, nothing bails, differs or is refused.
    Friendzi (`fz.sh`, `FZ_NOPROVE=1`): 438/438 both settings, all through
    the generated code, equal to `tick`.
  - Measured (`abx.sh`, `ABX_FUSE='0 vw 1'` plus `exp=fd`, `ABX_ROUNDS=7`,
    benchq headless 2 cores, module-only step, todo-get-1000, µs, median
    (min-max) of 7, machine quiet but for other agents' possible builds):
    unfused 190.6 (184.7-206.6), `vw` 73.3, `1` **53.3 (52.8-58.9)**, the
    hand-built target `fd` 41.5 (41.2-44.8). So 0.28 of unfused, 1.28 of
    `fd` (was 61.2 and 1.29 of an `fd` measured on a busier machine; same
    conditions here: `1`/`vw` went from 0.85 to 0.73). What is left against
    `fd`: LIGHT (per todo a `PGet`, three projections, `PCmp`, a tuple and
    an `inr` allocated, a checked add) and the tick lookup per request.
- **LIGHT unboxed (ninth holder, 2026-11-09; proved, closed, whole tree
  builds).** GIR keeps a loop's accumulator in locals only when it is a
  scalar (`YI`/`YB`/`YU`, or `YS` as ptr+len); a tuple or a sum is a heap
  block. So LIGHT keeps only the order check, and the count moves to the
  page:
  - `GirFuseResp`: `pmerge` now requires a nonempty constant among the
    pieces (`nelit`; app's first piece is `"<li id=\"t"`), so each value
    adds at least a byte to the page (`render_ne`, `pmerge_ok`'s new
    conjunct; `psub_ok` returns `Forall (fun v => 0 < slen v) V`, `foldp_len`:
    `length o + length V <= length page`). LIGHT's steps: `lsi` (state the
    last first field, started at `GI int_min`: `PCmp(last, v) = -1` then `v`;
    no allocation; a first field equal to `int_min` bails) and `lsg` (any
    type: `inl ()` then `inr last`, one sum block a value, no tuple, no add);
    `lsi_ok`, `lsg_ok` (sorted and decodable), via `cmp_step`. `lstep` and
    its count are gone.
  - `GirFuseRespProg`: `inner o cl zi L P` runs LIGHT from `zi`, PAGE and
    its close, then `if(PUn strlen(page) = len o + len cl; acc; <row in
    front>)`: the page's length says whether values came (no value: open and
    close only) and, since `strlen` fails out of range, bounds their number
    (`in_range_le`), which the original's `PLen` needed. `lchoose t`
    (untrusted) picks `lsi` when GirGen's pair value type is `TProd TInt _`
    (app's `(id, text)`), else `lsg`; `lchoose_ok` proves both (`lgood`).
    `scan_go` reworked (`strlen_sem`, `eqint_refl`, `eq_z`).
  - Dump (`OL_WASM_FUSE_DUMP=2`, todo-get-10): LIGHT is `with([v3; v0];
    if(PBin eq(PCmp(v1; v0); -1); v0; bail))` from
    `-4611686018427387904`; the round ends `if(PBin eq(PUn strlen(v0); 9);
    v5; matchl(v5; ...))`.
  - Checked: `check.sh` (all six, both settings, reload and chained): every
    hash equal, nothing bails, differs or is refused; Friendzi 438/438 both
    settings, through the generated code, equal to `tick`.
  - Measured (same script and conditions as the bullet above, 7 rounds,
    medians (min-max), µs): unfused 186.8 (177.3-202.1), `vw` 72.4,
    `1` **42.3 (41.3-67.1)**, `fd` 43.1 (41.3-45.8). So todo-get-1000 is at
    the hand-built target (`fd`), 0.23 of unfused. Further gains are the
    target's own costs (per todo the `PAppend` call, the index arithmetic,
    the checked `PGet`; the tick lookup per request): the compiler piece's
    scan case and `PAppend` inlining.
- **Rewrite 7, `PGroupFold` (ninth holder, 2026-11-09; GIR side proved,
  Print Assumptions closed, whole tree builds after merging wasm-backend
  d803dc0; the Wasm instance NOT proved).**
  - *Where.* After `view_prog`, report's definition 9 is `glet(spent;
    line)`: `spent` is the group code over the pairs `((c), (o, a))` of the
    orders (GirFuseRespProg's `itm` shape, `PSortPairs [TInt] (TProd TInt
    TInt)`), `line` scans `spent`'s rows (`r1g`) and reads each row's values
    `xs` only in `foldr(xs; 0; v1 + proj1/2(v0))` (the customer's total).
  - *The primitive* (`theories/Gir.v`): `PGroupFold ts t c z`; its
    `prim_sem` on `[GL l]` is by definition what the group code makes:
    `s = sort_dedup pair_cmp l`, if every pair's key is one decodable field
    (`kdec1`), `GL (map (grefold c z) (sort_dedup row_cmp (map growg (ggroup
    s))))`, where `ggroup`/`growg` are `GirProof.gfold`/`GirFuseGroup.rowg`
    (copies, equal by `reflexivity`) and `grefold c z` replaces a row's
    values by `GInl acc` (`cfold`: the right fold, from `enc z`, of
    `pgf_step c`: decode element and accumulator, `teval c`, `enc`, so each
    step range-checks like GIR's `PBin OAdd`) or by `GInr GU` where a step
    fails. Defining it from the sorted rows (not from sortedness facts) is
    what keeps the rewrite's proof short; the Wasm side may group by hash
    because for well-typed data those rows are the sorted groups.
    `GirFrame.prim_sem_erase` has its case (`ggroup_erase`, `growg_erase`,
    `kdec1_erase`, `cfold_erase`, `cfold_refree`, `grefold_erase`);
    `GirWasm.prim_rt` types it for the integer sum only (`cadd`, `VInt z`:
    `YL (YT (kts ++ [YSum YI YU]))`).
  - *The rewrite* (`theories/GirFuseFold.v`): `frw c (glet(dp; b))` when `dp`
    is `itm` (`ip2`), `b` is the template `linet l1 l2 g11 c (innert g10 n1
    n2 u1 u2 ps (foldF z))` (parameters by `lpar`, untrusted; checked by
    `teq2`, `teq` extended with `XFoldR`/`XCase`/`XBail` and a prim
    equality over `PMergeRows`/`PSortRows`/`PAppend`/...), and `fchoose ts t`
    (untrusted: where the bench instance exists): `if(PLen(g16) = 0;
    glet(PArr(PGroupFold ts t cadd z [with([nil]; pc)]); b'); bail)` with
    `b'` = the template with `caseF = case(v2; v0; bail)` for the sum.
    Proof: `spent_ok` (from the primitive's success: the original `dp`
    returns `GA R`, `R` its rows, each `(k, GL vs)`; `gc_ok`/`mb_ok`,
    `kdec1_kok`, `sort_dedup_in`), `line_ok` (a refinement: `b'` over `map
    grefold R` returns what `b` returns over `R`; `r1g_ok` per view row,
    `inner_ok`/`body_ok`/`tail_ok` per customer, `case_fold`/`cfold_add`/
    `pgf_step_add`: the case's `GInl a` is the original fold's result),
    `frw_ok`; `fold_prog`, `fuse_fold ni = gz_prog o fold_prog ni o
    resp_prog ni o view_prog ni o fuse_prog`, `fuse_fold_ok`,
    `fuse_fold_step_ok`. A refinement: the fused code bails where a step
    of the sum fails (the original bails there too when it reads the row)
    or where `pgf_step` is stricter (an undecodable order id).
  - *The Wasm instance* (`theories/WasmGroupFold.v`, bench library, **not
    proved**): `f_groupfold z` for one `YI` key and `(YI, YI)` values runs
    `WasmGroupV.f_groupv`'s passes (hash grouping, keys sorted, each group's
    values sorted: the pairs' `sort_dedup` in an array) and then one pass
    from the last row down: each run of equal keys is summed from its last
    row to its first with the in-range check after each step (out of range:
    tag 1), and the row `(key, sum block)` is put in front of the output
    list (sum blocks and cells hold their payload at `GirWasm.payload` = 8,
    not 4 as the layout table's prose says). Registered in `girwasm.ml`
    (`PGroupFold (_, _, _, VInt z)` on `[YL (YT [YT [YI]; YT [YI; YI]])]`).
    `GroupCore` (theories/WasmGroup.v) is the value-level core a proof would
    refine; neither `f_groupv` nor this instance is proved, so with
    `OL_WASM_FUSE=1` report's step is no longer all proved code.
  - Wiring: `OL_WASM_FUSE=1` compiles `GirFuseFold.fuse_fold` for step
    programs; `=rs` is `fuse_resp` (the previous `=1`).
  - Dump (`OL_WASM_FUSE_DUMP=2`, report-300x1500): definition 9 is
    `if(PBin eq(PLen(g16); 0); glet(PArr(PGroupFold(with([nil]; range(...
    orders ...)))); PArr(PMergeRows(PToList(g11); PSortRows(... PAppend[str0,"
    ",show1,"\n"](""; v1; case(v2; v0; bail)) ...)))); bail)`; app's
    definitions are unchanged (`frw` does not fire there).
  - Checked: `check.sh` (all six suite benchmarks, default and Wasm carried
    kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`, reload and
    chained): every hash equal, nothing bails, differs or is refused (the
    first instance had the payload at offset 4: `OL_GEN=check` caught it at
    the first tick). Friendzi (`fz.sh`, `FZ_NOPROVE=1`): 438/438 both
    settings, through the generated code, equal to `tick`.
  - Measured (module-only step as `abx.sh` takes it, `ABX_BENCH=report-300x1500
    ABX_FUSE='0 rs 1'`, plus `rs` with `OL_WASM_GROUP=1`, interleaved, 7
    rounds, benchq headless 2 cores, medians (min-max), µs; other agents'
    builds possible):
    report-300x1500 unfused 207.3 (204.3-222.7), `rs` 194.7, `rs` with
    `OL_WASM_GROUP=1` (hash `PSortPairs`, unproved) 183.1, `1` **135.3
    (133.8-162.7)**: 0.65 of unfused, 0.69 of `rs`; the handwritten ceiling
    is 7.4. todo-get-1000 unchanged (`rs` 40.6, `1` 40.7, unfused 190.4).
  - What is left on report (not measured by parts): the pairs are still
    built (three tuples and a cell per order) and passed as a list, the
    view's array of rows, `line`'s customer lookup per row and its
    `PAppend`, `lines`' group point over 300 lines (a `PCmp` and a cell per
    line), the response's join. The design's full rewrite 7 scans the
    order table itself (`PGroupFold` over the table's rows by key columns:
    no pairs), which needs the pair code `pc` proved to emit one pair per
    order row once the request guard holds (a `GirFuse.bsub`-style
    analysis) and `sort_dedup` of duplicates when several requests match.
- **Full rewrite 7: `PGroupFoldT` over the order table (tenth holder,
  2026-11-09; GIR side proved, Print Assumptions closed, whole tree builds;
  the Wasm instance NOT proved).**
  - *The primitive* (`theories/Gir.v`): `PGroupFoldT c z n kc v1 v2`. Its
    `prim_sem` on `[tg]` (an array or a carried table, `tab_rows`) is by
    definition `PGroupFold`'s on the pairs `tpairs n kc v1 v2 rows` (per
    row `GT xs` of `n` fields, `GT [GT [xs.kc]; GT [xs.v1; xs.v2]]`, in
    table order; `None` if a row has another shape), and `None` when the
    row count is not `in_range` (the original's `PLen` fails there).
    `gfold_sem c z l` is `PGroupFold`'s body as a definition (`PGroupFold`'s
    own case is unchanged, so rewrite 7's proofs are untouched). Erase
    case: `GirFrame.gfold_sem_erase`, `tpair_erase`, `tpairs_erase`.
    `GirWasm.prim_rt`: one case, the integer sum over a table, result
    `YL (YT [kt; YSum YI YU])` with `kt` the key field's type.
  - *The rewrite* (`theories/GirFuseTab.v`): after `fuse_fold`, report's
    definition 9 is `if(chk9; glet(PArr(PGroupFold ts t cadd z [with([nil];
    pc)]); B'); bail)` with `pc = outp g14 cs (innp g13 kc v1 v2)`:
    `outp` scans the request table `g14`, each row through the guards `cs`
    (`gtree`: nested `if(c; .; v2)`), and runs `innp` (a scan of the
    3-field table `g13` consing `tup(tup(x.kc); tup(x.v1; x.v2))` per
    row) from the accumulator. `tsub` (parameters by `tpar`, untrusted,
    checked by `teq2`; `tchoose` untrusted: where the instance exists)
    replaces that `PGroupFold` by `tgf` =
    `if(gcond g14 cs; PGroupFoldT cadd z 3 kc v1 v2 [g13]; <the original>)`
    with `gcond` = `PLen(g14) = 1` and the guards true of request row 0
    (evaluated in the very environment `pc`'s one round has:
    `with([0; nil; nil]; let(PGet(g14; v0); gtest cs))`). With several
    matching requests (copies of the pairs) or none, the original runs, so
    no `sort_dedup` reasoning about duplicates is needed.
  - *Lemmas* (all `refines`-shaped, Print Assumptions closed):
    `innp_round` (one round: the row's pair in front), `innp_ok` (`tpairs
    3 kc v1 v2 rows = Some P -> geval G (GL l :: rho) (innp g kc v1 v2) =
    Some (GL (P ++ l))`, by `GirFuseResp.range_concat`), `gtree_ok` (guards
    true: `gtree cs x` is `x`), `tgf_ok` (`geval (tgf ...) = Some v ->
    geval (PGroupFold ts t c z [with([nil]; outp ...)]) = Some v`),
    `tsub_ok`, `trw_ok` (at the definition's `PArr` under rewrite 7's
    guard), `tab_prog_ok`; `fuse_tab ni = tab_prog o fuse_fold ni`,
    `fuse_tab_ok : run_prog (fuse_tab (length inputs) p) inputs = Some v ->
    run_prog p inputs = Some v`, `fuse_tab_step_ok` (the `ir_step_ref`
    corollary, as `fuse_fold_step_ok`).
  - *The Wasm instance* (`theories/WasmTabFold.v`, bench library, **NOT
    proved**, registered in `girwasm.ml` with the UNPROVED comment):
    `f_tabfold z kc v2 byref` for a table of three integer fields (a
    carried table's header, or an array view (ptr, count)), `tchoose`'s
    field orders only. It checks the rows strictly increasing
    (lexicographic, signed; a trap otherwise, the fallback), then scans the
    table from the last row to the first, adding field `v2` to its key's
    slot (open addressing, Fibonacci hash, a flag byte per slot zeroed by
    `memory.fill`; the range check of `enc` after each step, a failed step
    marks the group `GInr GU`), heapsorts the used slots by key and emits
    the cells (key, sum block) from the largest key down, one allocation
    for all. Why that is `prim_sem`'s answer: a strictly sorted integer
    table has distinct pairs (each pair holds the whole row), so the pairs'
    `sort_dedup` only sorts them by (key, v1, v2), and with the key fixed
    the table's order is (v1, v2) order: `cfold`'s right fold over a group
    is the backward scan. A proof would refine `GroupCore` the same way as
    `f_groupfold`'s.
  - Wiring: `OL_WASM_FUSE=1` compiles `GirFuseTab.fuse_tab` for step
    programs; `=gf` is `fuse_fold` (the previous `=1`), `=rs` is
    `fuse_resp` (its Wasm is all proved library code: neither
    `PGroupFold` nor `PGroupFoldT` occurs). Dump (`OL_WASM_FUSE_DUMP=2`):
    def 9 = `if(PBin eq(PLen(g16); 0); glet(PArr(if(if(PBin eq(PLen(g14);
    1); with([0; nil; nil]; let(PGet(g14; v0); if(... "GET"; if(...
    "/report"; true; false); false))); false); PGroupFoldT(g13);
    PGroupFold(...))); ...); bail)`.
  - Measurement tooling: `runtime/bench/suite.ml` now lets
    `OL_SUITE_NOCHECK=1` skip the first tick's comparison with `ist_tick`
    too (before, a variant whose outputs differ stopped after ONE cold
    step, so `OL_WASM_FUSE_EXP` timings of such variants were single cold
    steps: discard any taken that way). `girwasm.ml`'s `exp_report`:
    report's parts by subtraction (`R` response empty, `L` lines empty,
    `P` definition 9 keeps only the grouped sums, `Q` only the pairs, `S`
    definition 9 empty).
  - Measured (`abx.sh`, 7 rounds interleaved, benchq headless 2 cores,
    medians (min-max), µs; my own `check.sh` run and other agents' builds
    in Docker at the same time, so absolute times are high and spread):
    report-300x1500 unfused 234.3 (197.9-294.7), `rs` 218.5, `gf` 146.5
    (130.7-168.5), `1` **92.1 (84.6-132.6)**: 0.63 of `gf`. todo-get-1000
    (5 rounds): unfused 191.3, `rs` 48.0, `1` 51.5 (within the noise of
    `rs`; the rewrite does not fire there).
- **Report's step by parts, after the full rewrite 7 (tenth holder,
  2026-11-09; measurement only, nothing shipped on a numbered mode).**
  - *The finding: half of report's step is not report's computation.*
    `bench/suite/report.ol` has no `next` rules, so by OL's semantics its
    state (300 customers, 1500 orders) is gone after every tick: each step
    deletes the whole state, and the carried kind does that work inside the
    module. `bench/fusionvar/rk/suite/report.ol` (MEASUREMENT VARIANT) is
    the same program with `next customer(c, n) :- customer(c, n).` and
    `next order(o, c, a) :- order(o, c, a).`: the same response, nothing
    deleted. Module-only step, `OL_WASM_FUSE=1`, 7 rounds interleaved,
    benchq headless 2 cores, other agents' builds running, medians (min-max)
    µs (scratch script `wf4_rk.sh`):

    | program | full step | definition 9 empty (`S`: no report work) |
    |---|---|---|
    | report.ol (state deleted every tick) | 100.4 (91.5-136.8) | 43.0 (38.4-53.2) |
    | rk variant (state kept) | **49.5 (46.6-67.3)** | **2.1 (1.9-2.5)** |

    So ~41-47 µs of report-300x1500's step is deleting 1800 state rows
    (the step's deletions and state epilogue: the carried-state compiler,
    not fusion), and report's own work (definitions 9-11) is ~47 µs. The
    handwritten ceiling (7.4 µs, `bench/wasmceiling/report.wat`) keeps its
    tables, so it compares with the rk row: **49.5 against 7.4**. Either
    the suite's report should keep its state (a benchmark-definition
    decision for the coordinator/user: the Rust suite and the JS reference
    should then be checked for which semantics they time), or the carried
    kind's deletion of a whole table should become O(1) (drop the table,
    report "all rows deleted" without encoding each), which is the
    carried-state piece's.
  - *Report's own ~47 µs by parts* (`OL_WASM_FUSE_EXP`, `OL_SUITE_NOCHECK=1`,
    report.ol, 7 rounds, same conditions; subtraction of medians, so
    ±5 µs): full 104.4, `R` (response empty) 116.5 (noise: above full),
    `L` (lines empty) 86.4, `P` (only the grouped sums) 62.8, `S` 46.1.
    Scaled to the ~47 µs: `PGroupFoldT` and the `PArr` of its 300 rows
    ~13-17 µs; `line` (per group: two `PBsearch` over the customers, the
    customer row, a fresh string by `PAppend` (name, " ", the sum's
    digits, "\n"), a tuple and a cell; then `PSortRows`' sorted check,
    `PMergeRows` with the empty `g11`, `PArr`) ~19-24 µs, i.e. ~65-80 ns a
    line; `lines` and the response ~15-18 µs (per line: `PGet`, two
    projections, a tuple, a `PCmp` call (a typed compare, `cmp2_fn`), a
    cell; then the response's `PArr(ls)` and the join's `PAppend` copying
    each line's text into the body).
  - *What pays each remaining µs against 7.4 (rk: 49.5)*, with my
    estimate of what removing it is worth:
    1. The three materialisations of every line (`line`'s string and
       row, `lines`' cell and tuple, the response's array and second
       copy of the text): ~25-30 µs. The design's target is one loop over
       `PGroupFoldT`'s rows writing `name " " sum "\n"` straight into the
       response body (the todo-get `fd` shape). Needs: `view_prog` again
       (`lines` read only by the response: no `XGLet` in either, so
       `inl` applies) and a light-table rewrite of `glet(lines;
       response)` in the style of `GirFuseRespProg.rrw` (the group point
       over `line`'s table proved to give one row `(rid, ls)` with `ls`
       = `line`'s rows in order: `GirFuseResp.psub`/`range_concat`,
       `gc_ok`/`mb_ok` as there), then `line` itself moved into the
       response — but `line`'s table `g11`/`g19` is read through
       `PMergeRows(PToList(g11); ...)`: whether the views' tables are part
       of the carried state (then the strings must be kept anyway) is the
       first thing to settle.
    2. The customer lookup: two binary searches per group (~300 x 2 x 9
       probes, ~8-10 µs); a merge join of the sorted groups with the
       sorted customers is O(300 + 300). A rewrite of `innert`'s
       `range(bsearch; bsearchU; ...)` into a cursor carried in the
       accumulator needs a monotonicity argument (keys increasing).
    3. `PGroupFoldT`'s instance (unproved) ~10 µs where the handwritten
       module does hash + heapsort + render in 7.4 µs total: the sortedness
       check (one pass), the `PArr` copy of its list afterwards (an instance
       producing the array directly would remove the copy and `line`'s
       `PGet` per row), and the heapsort's indirect key loads (sort an
       array of (key, slot) pairs instead).
    4. Not worth a rewrite: `OL_WASM_FUSE_EXP=m` (every
       `PMergeRows(PToList(g); x)` stripped), `s` (every `PSortRows`
       stripped) and `sm` measure 98.3, 98.2, 98.7 against `1` 89.6 µs
       (7 rounds, same conditions): within the noise, so the merges with
       the empty view inputs and the sorted checks cost ~nothing; a
       `PLen(g) = 0`-guarded identity for them was not built.
  - *Measured table (module-only step, µs, medians; loaded machine, see
    above)*: report-300x1500 unfused 234.3, `rs` 218.5, `gf` (rewrite 7 on
    pairs) 146.5 / 140.6, `1` (`fuse_tab`) **92.1 / 104.4 / 89.6** (three
    runs); the rk variant (state kept) `1` 49.5. todo-get-1000 unfused
    191.3, `rs` 48.0, `1` 51.5 (neither `fold_prog` nor `tab_prog` fires
    there, so `1` and `rs` compile the same program: the gap is noise).
  - *Next for this piece, in order of value*: (a) settle the deletion of
    report's state (benchmark definition, or an O(1) whole-table delete in
    the carried kind): ~45 µs; (b) one loop from the groups to the
    response body (item 1): ~25-30 µs, the biggest fusion item, a
    multi-session proof like parts (iii)-(iv) were for app; (c) the merge
    join for the customer lookup (item 2): ~8-10 µs, needs `gbs_spec`
    (GirProof) under a run-time sortedness check of the customer table and
    a cursor in the scan's accumulator; (d) `PGroupFoldT`'s instance
    (item 3, unproved code): a few µs, and its proof against `GroupCore`
    (the sibling `wasm-gproof` piece's method for `f_groupfold`).
- **Report's lines straight into the response body (eleventh holder,
  fusion round 5, 2026-11-09; `theories/GirFuseLines.v`, GIR side
  proved, Print Assumptions closed for every theorem, whole tree builds;
  no new primitive, no Wasm change: the fused code uses `PGroupFoldT`,
  `PAppend`, `PBsearch`, `PGet` and native `OLt`/`OEq`/`OSub`).**
  - *Where it applies.* Before the group points (after
    `GirFuseFold.fold_prog`), report's step has three definitions in a
    row, globals `c`, `c+1`, `c+2` (c = ni + 9): `line` (`d9t`: rewrite
    7's `if(chk9 g16; glet(PArr(PGroupFold(pairs)); LINE); bail)`, LINE
    `linet .. (innert g10 .. caseF)`: per sum row the customers between
    two binary searches, a fresh string `name " " sum "\n"` per line,
    sorted, merged with the view's empty input), `lines` (`itm m1 m2 g12
    ts t (pc10t g14 cs10 g17 n1 n2 c)`: per request passing the guards
    `cs10`, the tick rows with its id (`g17`, two searches), for each the
    scan `scan19` of `line`'s rows putting `((rid), (c, t))` in front) and
    `response` (`d11t`: per `lines` row `(rid, 200, ctype, jloop)`,
    `jloop` GirFuse's join loop). The main and the later definitions read
    neither `line` nor `lines`.
  - *The step* (`blk`, program level): the three become `if C xnil d9;
    if C xnil d10; if C F d11`. `C` (`ct`) = `chk9` of the four views'
    inputs (`g16 g11 g12 g15`), `gcond g14 cs9` (one request, passing
    `spent`'s guards: GirFuseTab's) and `gcond10` (one tick row, request 0
    passes `lines`' guards, the tick row's id equals the request's). Under
    `C` the two views are never computed (the empty array) and the
    response is `F` (`ft`): `glet(PArr(PGroupFoldT(g13)); if(kchk;
    with([0; nil; nil]; let(PGet(g14; 0); let(proj0; let(aloop; fresp))));
    bail))`. `kchk`: the sums' keys strictly increasing (native `OLt`, one
    pass; that makes the lines strictly sorted, so the original's
    `PSortRows` is the identity and `lines`' one group is them in order).
    `aloop`: one `range` over the sums read in increasing index order
    (`len_minus_1_minus`), per sum the original's two searches, at most one
    row between them (else bail), and that customer's line pieces appended
    straight onto the body (`PAppend ps [body; name; case(sum; v0;
    bail)]`, in place: nothing is allocated between two appends). `fresp`:
    no row when the body is empty, else the one row `(rid, 200, ctype,
    body)`. When `C` is false all three run as before.
  - *Lemmas* (each `Print Assumptions`: closed): `blk_ok` (program
    refinement from `bsem c C F d9 d10 d11`: for `G` of length `c` with
    `C` true, `F` returning `w` at `G ++ [GA []; GA []]` gives `d9`,
    `d10`, `d11` returning, the last `w`; the two dead globals by
    `GirFuseView.run_defs_exc`/`geval_exc` twice), `round_ok` (one fused
    round appends what the original's inner customer loop puts in front:
    `lshape` none or one line `(k, t)`, `t` nonempty), `aloop_go`
    (`rfacts` for every sum row, `foldp` of all lines = the body),
    `line_scan`, `kchk_ok`, `keys_lt`, `lines_sorted_go` (by `row_cmp` and
    by key), `d9_ok` (line's value `GA Lr`, via `GirFuseTab.tgf_ok`),
    `scan19_ok`, `tk_ok` (the tick lookup over a one-row table: `gbs1`),
    `lines`' value by `GirFuseRespProg.items_ok` (one request, `rfact` at
    0), `d11_ok`, `lsem_ok` (= `bsem` for the templates), `lrw_ok`
    (parameters parsed untrusted: `d9par`, `d10par`, `d11par`, `lpar2`,
    `GirFuseTab.tpar`; templates checked by `teq2`/`teq3` = `teq2` with
    `OSub`), `lscan_ok`, `lines_prog_ok`, `fuse_lines_ok`,
    `fuse_lines_step_ok` (the `ir_step_ref` corollary).
  - *Wiring*: `fuse_lines ni = tab_prog o gz_prog o lines_prog ni o
    fold_prog ni o resp_prog ni o view_prog ni o fuse_prog`: fuse_tab's
    stages with this step inserted before the group points (`lines`'
    group code has to be `itm`-shaped for `items_ok`; after `gz_prog` it
    is the group-point form, whose success would need a forward proof);
    where it does not fire, it is `fuse_tab`. `OL_WASM_FUSE=1` =
    `fuse_lines`, `=tb` = `fuse_tab` (the previous `=1`), `=pre`
    (diagnostic) = fuse_fold's stages before its group points. Dump
    (`OL_WASM_FUSE_DUMP=2`): defs 9, 10 = `if(C; PArr(nil); ..)`, def 11 =
    `if(C; glet(PArr(PGroupFoldT(g13)); if(range(1; PLen(g21); true;
    if(PBin lt(..); v1; bail)); with([0; nil; nil]; let(PGet(g14; v0);
    let(proj0/3(v0); let(range(0; PLen(g21); ""; ..PAppend..); ..)))); bail));
    ..)`.
  - *Checked*: `check.sh` (six suite benchmarks, default and Wasm carried
    kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`, reload and
    chained): every hash equal to the Rust suite's, nothing bails, differs
    or is refused. Friendzi (`fz.sh`, `FZ_NOPROVE=1`): 438/438 both
    settings, through the generated code, equal to `tick`.
- **The customer lookup without searches when aligned (deliverable 2 of
  round 5; GirFuseLines.v, proved, closed, whole tree builds).** A merge
  join proper needs a cursor carried beside the body, i.e. a tuple
  accumulator, which GIR boxes (a heap block per round, and the body would
  no longer be at the arena top: every `PAppend` would copy); so the
  cursor is replaced by a run-time alignment check instead.
  - `achk cS g10` (one pass, native `OEq`): the customer table has as many
    rows as the sums and row j's first column equals sum j's key. With
    `kchk` (keys strictly increasing) that makes the customers strictly
    increasing, so sum j's searches return exactly j and j + 1
    (`bs_aligned`, by `GirProof.gbs_spec` and `WasmSearch.gbs_some`), and
    the body loop takes customer j directly: `aloopF` (per round two
    `PGet`s, two projections, the `PAppend`; no search, no comparison).
    `bodyx = if(achk; aloopF; aloop)`.
  - Lemmas: `aligned`, `bs_aligned`, `jidx`, `get_tab`, `roundF_ok`,
    `aloopF_go`, `astep_go`, `achk_ok`, and the body interface `bok` (the
    facts `aloop_go` gives) with `aloop_bok`, `bodyx_bok`, `lsel_bok`;
    `ft` and `lsem_ok` now take any body `bd` with `bok`. `lsel al`
    picks `bodyx` when `al` and the searches are the lower/upper pair
    (`u1 = false`, `u2 = true`), else `aloop`.
  - Wiring: `fuse_lines al ni`; `OL_WASM_FUSE=1` = `fuse_lines true`,
    `=ln` = `fuse_lines false` (deliverable 1 alone).
  - Statement shapes (GirFuseLines.v, all closed): `blk_ok : bcond (|inputs|
    + |pre|) C post m = true -> bsem (|inputs| + |pre|) C F d9 d10 d11 ->
    run_prog (pre ++ blk C F d9 d10 d11 ++ post, m) inputs = Some v ->
    run_prog (pre ++ [d9; d10; d11] ++ post, m) inputs = Some v`;
    `bok c g10 n1 n2 u1 u2 ps bd` = for `G` of length `c`, sums `X` in
    range with keys pairwise `gcmp`-increasing, `bd` returning `w` in
    `(G ++ [GA []; GA []]) ++ [GA X]` gives lines `Ls` (one per sum) with
    `foldp (concat Ls) "" = Some w` and `rfacts (G ++ [GA X]) .. X j (nth
    j Ls [])` for each `j`; `bs_aligned : aligned T X -> in_range |T| ->
    j < |X| -> keys increasing -> forall u, bs_result (gbs bs_fuel
    (first_below u (key2 X[j])) T 0 |T|) = Some (GI (if u then j+1 else
    j))`; `lsem_ok : .. -> bok c g10 n1 n2 u1 u2 ps bd -> .. -> bsem c (ct
    ..) (ft c z kc v1 v2 g13 g14 bd m1 m2) (d9t ..) (itm .. (pc10t ..))
    (d11t .. (S c) m1 m2)`; `lrw_ok : lrw al c d9 d10 d11 = Some (C, F) ->
    bsem c C F d9 d10 d11`; `fuse_lines_ok : run_prog (fuse_lines al
    |inputs| p) inputs = Some v -> run_prog p inputs = Some v`;
    `fuse_lines_step_ok : ir_step_ref (fuse_lines al (|ins| + |tabs|) p)
    ins tabs = Some r -> ir_step_ref p ins tabs = Some r`.
  - Checked (as deliverable 1): `check.sh` every hash equal, nothing
    bails, differs or is refused; Friendzi 438/438 both settings;
    `OL_GEN=check dune test` passes. todo-get-1000 and reach-200: the
    rewrite does not fire, and the fused step programs under `=tb` and
    `=1` are identical (dumps compared), so they cannot regress.
- **Measured, round 5 (module-only step, µs, medians of 7 interleaved
  rounds (todo/reach 5), benchq headless 2 cores; LOADED machine: two
  other agents' Docker builds ran throughout, so every number is high and
  spread; compare within a row).**

  | program | `tb` (fuse_tab, round 4's `=1`) | `ln` (deliverable 1) | `1` (deliverables 1 + 2) |
  |---|---|---|---|
  | report-300x1500, report.ol (state deleted each tick) | 143.0 (125.6-157.7) | 125.7 (112.9-157.0) | 109.5 (90.1-205.8) |
  | report-300x1500, rk variant (state kept) | 75.8 (66.3-90.1) | 58.5 (49.4-66.9) | **35.7 (29.2-42.1)** |
  | todo-get-1000 | 63.9 (57.4-77.8) | | 72.3 (57.9-77.9), same program |
  | reach-200 | 89.9 (67.1-105.9) | | 83.2 (70.1-132.8), same program |

  The rk row is report's own work plus the ~2-3 µs step baseline: 0.47 of
  `tb` in the same runs (round 4 measured `tb` = 49.5 on a quieter
  machine; scaled, `1` would be ~23 there). Report's response by parts on
  the rk variant (`OL_WASM_FUSE_EXP`, `=1`, 7 rounds, same conditions,
  medians; subtraction, so ±3): full 30.3, `R` (response empty) 2.9, `G`
  (only `PArr(PGroupFoldT)`) 21.8, `K` (+ `kchk`) 25.1, `A` (aligned loop
  without `achk`) 30.1. So of report's ~27 µs: `PGroupFoldT`'s instance
  and the `PArr` copy ~19, the two checks ~1-3 (`achk` within the noise),
  the body loop (300 `PAppend`s with a decimal each) and the one row ~5.
- **What remains against the handwritten 7.4 µs (rk variant; round-5
  estimates, quiet-machine scale ~0.65 of the loaded numbers above):**
  1. `PGroupFoldT`'s instance (`WasmTabFold.f_tabfold`, unproved; the
     `wasm-gproof` piece's file): ~12-14 µs quiet, where the handwritten
     module spends ~5 on the same grouping. Its 1500-row sortedness pass,
     the open-addressing table with a flag byte per slot, the heapsort's
     indirect loads and the list it emits (then copied by `PArr`): an
     instance emitting the array directly and sorting (key, slot) pairs
     would leave ~5-6. Not this piece's file.
  2. The body loop ~3 µs quiet: per line a `PGet`, two projections, the
     `case`, and the `PAppend` call (render: string, literal, decimal,
     literal, end-of-arena test). Inlining `PAppend` and its decimal (the
     `wasm-cperf` piece's queue) would leave ~1-1.5.
  3. The checks ~1-2 µs quiet: `kchk` and `achk` are two passes over the
     sums; one pass doing both (keys increasing and aligned) is a small
     proof change (the `bok` interface already isolates the body; `ft`
     would branch on the merged check before `kchk`) worth ~0.5-1.
  4. The step baseline ~2 µs (input encoding, the state deltas in the
     main): the carried-state piece's.
  5. For the suite's report.ol (no `next` rules) the deletion of the whole
     state each tick (~45 µs, round 4's finding) dominates everything
     above: a benchmark-definition decision or an O(1) whole-table delete
     in the carried kind.
  Deliverable 3 ("collect/response"): after deliverable 1 nothing of the
  old collect/response remains (no line strings, no lists, no join copy);
  what is left of building the response is item 2 (the loop itself) and
  the one row (~0.1 µs). No further rewrite was made for it.
- **Unproved on the Wasm side under `OL_WASM_FUSE=1` (unchanged by round
  5):** only `PGroupFoldT`'s instance (`WasmTabFold.f_tabfold`, registered
  in `girwasm.ml` with the UNPROVED comment by round 4). Round 5 adds no
  primitive and no instance: the fused response uses `PAppend`, `PGet`,
  `PLen`, `PArr`, `PBsearch`, `PBin` (`OEq`, `OLt`, `OSub`, `OAdd`),
  `PUn OStrLen`, all already in the libraries. `OL_WASM_FUSE=rs` is still
  all proved library code.
- **Tooling and pitfalls (round 5).** The build lock had ~10 waiters
  (other agents' whole-tree builds of 15-20 min each); a single-file
  compile could wait 30-60 min. `wf5_compile_raw.sh`/`wf5_srv2.sh` (scratch,
  `wasm-fuse-5/`) hold ONE slot for at most 25 minutes and serve requests
  (`c FILE`, `all`, `rt CMD`, `bq CMD` = benchq headless 2 cores, `quit`),
  exiting after 7 idle minutes; release with `quit`. Do not `TaskStop` a
  job waiting in the lock: its waiter is orphaned and later runs the
  command anyway. Coq pitfalls met: `destruct (f x) eqn:E` also rewrites
  the hypotheses that mention `f x` (an `IH` premise becomes `Some a =
  Some a`: pass `eq_refl`); `cbn [geval]` unfolds every `geval` on a
  constructor, including branches to be rewritten later (use `prim2_eval`
  with explicit environments, or `cbn [gevals]` only); `nth_indep`'s
  `n d d'` are implicit (use `change` on the `nth` term).
- **Next for this piece**, in order of value: (a) the state deletion of
  report.ol (benchmark or carried kind, not fusion); (b) `PGroupFoldT`'s
  instance emitting the array (item 1; with the `wasm-gproof` piece,
  whose file it is); (c) the merged check pass (item 3, small, here);
  (d) `PAppend` inlining (item 2, `wasm-cperf`).
- **Twelfth holder (2026-11-16, branch `speed/fusion` off `perf/speed`;
  tickets #114, #115).** Where the time went at the start (the perf/speed
  baseline binary, `OL_WASM_VARIANT=p`, todo-get-1000): 70% of the fused
  step's instructions were `PAppend`'s bench instance, 22% the step's own
  page loop; report: half `PGroupFoldT`'s heapsort. The full tick (the
  suite's `median_us`) was dominated by the host, not the module: the
  harness hashed every 70 kB response (~70 us) and the step's results
  were copied out into a fresh major-heap string each tick (~20 us plus
  collector work). Parts (iii)-(iv) were already in `OL_WASM_FUSE=1`
  (`fuse_resp`'s light table builds the page straight from the emissions;
  `GirFuseView.view_prog` is wired): the ticket's "not wired" was stale.
  - *Proved (GirFuseResp.v, closed)*: LIGHT's integer step `lsi` uses the
    native `PBin OLt` (`lt_step`) instead of a `PCmp` call; the page
    scan's reversed index `rixp` drops a checked subtraction when the scan
    starts at 0 (`rixp_eval`, `rixp_uses`). `fuse_resp`/`fuse_lines`'
    statements unchanged.
  - *Bench instances (UNPROVED, mixed library only, as the ones they
    replace)*: `WasmAppendFast.f_append_fast` (decimals without division,
    escape eight bytes at a time, short pieces without `memory.copy`, no
    allocator call when extending in place; `OL_WASM_APPEND=old` for the
    old one) and `WasmTabFoldDense.f_tabfold_dense` (a slot per key value
    when the keys span < 4n+16: no hash, no sort; one pass with a row
    pointer for the order check; `OL_WASM_TABFOLD=old`). Tests:
    `runtime/test/append_wasm_agree.ml`, `tabfold_wasm_agree.ml`, both
    instances of each against `prim_sem`.
  - *Host boundary (trusted glue)*: an empty structured view input is
    written by the flat codec in one pass (`OL_WASM_EMPTY_FAST=0` for the
    old path); `Wasmio.decode_reusing` returns a long result string whose
    bytes equal the previous step's as that same string
    (`OL_WASM_OUT_REUSE=0`). `wasm_codec_agrees` checks both.
  - *Harness*: `suite.ml` checks every timed Wasm response by bytes
    against the hash-verified first one (`OL_SUITE_HASH_EACH=1`: hash
    each); `report-kept-300x1500` (`bench/suite/report_kept.ol`: report.ol
    with next rules keeping its tables, as Rust/JS/Python do).
  - *Measured* (suite `median_us`, the full tick: input encoding, the
    step, decoding the results, the response check; flags of
    bench/rust-comparison-2026-11-11; benchq headless 2 cores, Docker on
    CPU 3; a SHARED, LOADED machine: other agents' builds and test runs
    throughout, the baseline's todo-get-1000 ran at 120-230 us here
    against 133 us in the quiet 2026-11-11 record), us, medians of 5
    launches rotating the order of: the baseline binary (perf/speed
    59d9955), this branch after merging perf/speed 518b160 (3068e31) with
    every new path switched off (`OL_WASM_APPEND=old OL_WASM_TABFOLD=old
    OL_WASM_OUT_REUSE=0 OL_WASM_EMPTY_FAST=0 OL_SUITE_HASH_EACH=1`: 518b160
    plus only the proved LIGHT/rixp change) and as it is; every timed
    response checked; ratios are the median of the per-launch ratios:

    | workload | baseline | all new off | this branch | / baseline | / all off |
    |---|---|---|---|---|---|
    | todo-get-10 | 5.49 | 5.76 | 2.70 | 0.49 | 0.44 |
    | todo-get-100 | 19.4 | 23.4 | 4.56 | 0.23 | 0.22 |
    | todo-get-1000 | 196.9 | 169.4 | **39.5** | 0.22 | 0.24 |
    | todo-post-1000 | 50.2 | 48.7 | 44.3 | 0.87 | 1.01 |
    | reach-200 | 85.7 | 83.8 | 82.9 | 0.97 | 0.99 |
    | report-300x1500 | 252 | 243 | 180 | 0.78 | 0.82 |
    | report-kept-300x1500 | (cannot run it) | 37.6 | **14.6** | | 0.44 |

    Before the merge (f145d66, separate runs of 3, 7 and 15 launches) the
    same picture: todo-get-1000 43.6 against 186.4, report-kept 16.8
    against 35.1, todo-post-1000 0.84 and reach-200 0.97 of the baseline.
    Module-only step (`OL_WASM_PROF=1`, means): todo-get-1000 34 us (43.7
    with the old `PAppend` instance; the hand-built `fd` target was 37-42),
    report-kept 17.4 (26.1 with the old group fold). Without the result
    reuse (`OL_WASM_OUT_REUSE=0`) todo-get-1000's tick is 83 us in the same
    runs: copying the 70 kB page out and collecting it costs ~40 us on this
    machine, more than the module's step.
  - *Checked* (after merging perf/speed 518b160, commit 3068e31): the
    whole Rocq tree builds, Print Assumptions closed for `lt_step`,
    `lsi_ok`, `rixp_eval`, `psub_ok`, `fuse_resp_ok`/`_step_ok`,
    `fuse_lines_ok`/`_step_ok` (and the end-to-end theorems of
    WasmBackendAssumptions.v); `check.sh` (six suite workloads, default
    and Wasm carried kind with `OL_WASM_FUSE=0` and `=1`, `OL_GEN=check`,
    reload and chained): every hash equal; report-kept on every path;
    Friendzi 438/438 both settings through the generated code; the corpus
    (bench/corpus/one.sh, 17 programs with recorded events): every event
    through the generated Wasm code, checked, digests equal to the default
    kind, with fusion off and on, none failed or trapped (the printed
    OCaml kind could not be checked: `ol gen code` fails on perf/speed
    already, #212); append_wasm_agree, tabfold_wasm_agree,
    wasm_codec_agrees, prims_wasm_agree pass; `dune runtest` passes in
    ol-dev:wasmrt.
  - *Why report-300x1500 stays far from 20 us*: report.ol has no next
    rules, so each tick deletes all 1,800 state facts; the carried step
    returns them as its delta (decoded on the host every tick) and the
    suite reloads them before every tick. Those are the deletion
    semantics, not fusion; report-kept (the same response from kept
    tables) is the comparable workload.
  - *What the generated OCaml kinds and the interpreter get*: nothing; the
    fusion pass, the instances and the boundary are the Wasm path's only.
  - *Next* (tickets): the merged `kchk`/`achk` pass, ~1.5 us of
    report-kept (#194); proving the two instances, since neither primitive
    has a proved instance and `OL_WASM_LIB=proved` refuses the fused todo
    and report steps, before this round as after it (#195); report.ol's
    per-tick deletion of its whole state (#196).
- **#195, PAppend proved (2026-11-16, branch `speed/append`).**
  `WasmAppendP.f_append_p` is `f_append_fast` with a byte-at-a-time
  escape (one test per byte) and `memory.copy` for every string piece;
  same reservation, in-place extension, constant-store literals and
  division-free decimals below 2^31 (`magic_div`; an i64 division above).
  Proved: `WasmAppendPCall.append_inst` (`inst_ok`) and `append_instF`
  (`inst_okF`), closed; pieces in `WasmAppendPRun`/`WasmAppendPShow`
  (locals as `P ++ SL ...`, the `ap_red` tactic, writes as `wrote`). Also
  `WasmPrimCmp.cmp_ii_inst` (`PCmp` on two integers). Both are in
  `WasmLib.st_inst`, so `OL_WASM_LIB=proved` has them, and the mixed
  library now runs `f_append_p` too (`OL_WASM_APPEND=fast` for the bench
  one: todo-get-1000 tick +4%, module step +15%, medians of 5 launches,
  shared machine; `=old` for `append_fn`). With them, the fused todo
  step compiles and agrees (`OL_GEN=check`, todo-get-10/100/1000) under
  `OL_WASM_LIB=proved_ins`; plain `proved` lacks only the in-place
  `PInsRows` (separate contract, `WasmInsRowsRun`). `OL_WASM_DIAG=1` now
  analyzes the fused step; for report it lists `PGroupFoldT` (#218) and
  five more instances (#219).
- **#218/#219, PGroupFoldT and two more proved (2026-11-16, branch
  `speed/groupfold`).** `WasmTabFoldP.f_tabfold_p` is
  `f_tabfold_dense`'s dense path (order check, density test, zeroed
  slots, backward scan, emit) with a trap where that one hashes (sparse
  keys or 2^24 rows) and the empty list for no rows. Proved:
  `WasmTabFoldPCall.tabfold_inst`/`tabfold_instF` (array view and carried
  header), closed; the value level is `WasmTabFoldPV.tfp_sem` (on a
  strictly sorted table, `sort_dedup pair_cmp` only sorts and each key's
  rows are in table order), the loops are in `WasmTabFoldPCheck`,
  `WasmTabFoldPScan`, `WasmTabFoldPEmit`. Also `WasmPrimCmpRow`
  (`PCmp` on two-column rows is `PRowCmp`, so `f_rowcmpL`) and
  `WasmPrimArrPtr.ptr_tree` admitting sum fields (`PArr` on
  `list<(int, sum(int, unit))>`). All three are in `WasmLib.st_inst`;
  the mixed library now takes `f_tabfold_p` too (`OL_WASM_TABFOLD=dense`
  / `=old` for A/B; on report-kept-300x1500 the two measured the same
  within a very noisy shared machine). Under `OL_WASM_LIB=proved` the
  fused report steps now lack only `PGroupFold` (#232), and
  report-kept also the in-place `PInsRows` (`proved_ins`).
- **#232, PGroupFold proved (2026-11-16, branch `speed/pgroupfold`).**
  `WasmGroupFoldP.f_gfold_p` (in `WasmLib.st_inst` through
  `WasmGroupFoldPCall.gfold_st`) is `PGroupFold` of the integer sum over
  any `list<((int), (int, int))>`: `f_sortv`'s body inline (an instance
  cannot call another; `WasmGroupFoldPSort.sortv_body` is `sortv_run` for
  the body run in place), one allocation of 40 bytes per sorted row, a
  scan from the last row down (current key, its sum, a range flag; a cell
  where the key changes, `WasmTabFoldPEmit`'s layout). Proved:
  `gfold_inst`/`gfold_instF`, closed; value level
  `WasmGroupFoldPV.gfold_pairs`. Report's fused step reaches it only in
  step definition 9 when the one-request check fails (no request, another
  path, several requests): no suite tick does. With it the fused report
  steps compile under `OL_WASM_LIB=proved` (report-300x1500) and
  `proved_ins` (report-kept-300x1500) and agree with `OL_GEN=check`. The
  mixed library takes `f_gfold_p` too (#256: on report-multi-300x1500, 2
  and 4 report requests a tick, its module step measured 7-11% slower
  than the bench `f_groupfold`, which `OL_WASM_GFOLD=bench` keeps for
  A/B).
- **Next (handoff, second holder)**: rewrite 3 is not started (the second holder stopped
  at this commit boundary for context). How to continue:
  - 3-4 with run-time checks instead of `facts_ok`: the fused definition
    is `XIf check fast orig`, `check` a loop of integer compares that the
    inner scan's key column is strictly increasing over its table and the
    outer scan's group key strictly increasing over its passing rows
    (O(rows), ~0.5 ns a row). Then no hypothesis is added to
    `gen_run_spec`/`genh_inplace_spec`, no facts are threaded per global
    and `Static.reach_keys` is not needed; the proof is `check = true ->
    fast` refines `orig`. Its pieces: (i) a syntactic class `prep k e`
    (with the accumulator at local `k`, `e` returns its emissions in front
    of the accumulator, independent of it: `XVar k`, `XCons h t`, `XIf`,
    `XLet`, `XWith` passing local `k` through, `XRange lo hi (XVar k) b`
    with `prep 1 b`), so a scan's emissions are the concatenation of each
    round's in index order (the `abody_eq`/`seed_go` pattern of stage 1b
    generalized from strings to lists); (ii) under `check`, the pairs are
    strictly `pair_cmp`-sorted, so `sort_dedup` is the identity and
    `GirProof.gfold_spec` gives one group per passing outer row; (iii) the
    view's two readers (the `items` scan and the anti-join `not items`)
    merged by `gmerge` of two sorted lists with disjoint keys equal the
    fused scan in request order; (iv) the dead definition: `items` in the
    total fragment.
  - Where: `theories/GirFuse.v`. `fz` applies `rw` at each primitive node
    bottom-up; new rewrites go in `rw` (or in a pass before `fz` that
    needs the globals' facts, for 1-2: `fuse_prog` then threads a list of
    per-global facts through the definitions, and `fz_ok` gets a
    `genv_ok F G` hypothesis).
  - Statement style: `refines e' e` (fused `Some v` gives original
    `Some v`), composed by `fz_ok`; per-rewrite lemmas in the style of
    `join_ok`/`chain_eq`.
  - Proof technique that worked: views (`app_parts`, `join_parts`, `lit`)
    with a generic `repeat match ... is_var x; destruct x` proof, rather
    than big intro patterns; lemmas `prim1_eval`/`prim2_eval`/`let_some`/
    `range_some` with explicit arguments instead of `cbn` on `geval`;
    `cbv beta iota` before rewriting inside a match; after `destruct ...
    eqn:E`, hypotheses that mentioned the term are rewritten too (so pass
    `eq_refl`, not `E`).
  - Tools: `bench/fusionvar/check.sh` (agreement), `ab.sh` (A/B timing),
    `fz.sh` (Friendzi), `prof.sh` (the split).

### The scan compile case (proposal for the compiler piece, agent A)

Not built: `cexp` is the compiler piece's. Every scan GirGen makes, and
every loop the fusion pass makes, reads a table row by row with an inline
`PGet` (GirWasm.v, `cprim0`'s `PGet, [YA te; YI]` case) that checks
`0 <= i < count` on every row, and the fused loops compute the index
`count - 1 - k` with two checked subtractions (`int_op OSub`: a range check
each). Inside such a loop the index is in range by construction, so the
checks can go to the loop's head.

**Shape** (all three occur: GirGen's `cg_plan` scans, `GirFuse.join_loop`,
the design's fused response):
```
XRange lo hi i (XLet (XPrim PGet [t; idx]) b)
  t   = XGlob g, or XVar (S (S j)) where the range's own environment has the
        table at XVar j (join_loop: the array bound just outside, XVar 2
        in the body)
  hi  = XPrim PLen [t0]                 (t0 = t seen from outside the range)
      | XLet k (XPrim (PBsearch n u) [t0; XVar 0])   (cand_range's bounds)
  lo  = XConst (GI z) with 0 <= z       | the same PBsearch form
  idx = XVar 0                                              (forward scan)
      | PBin OSub [PBin OSub [XPrim PLen [t]; XConst (GI 1)]; XVar 0]
                                                            (backward scan)
  b   contains no PInsRows (the table is not updated in place in the loop)
```
**Code.** Before the loop: evaluate `t0` once into (ptr, count) (`coerce`
for a carried table, as `view_args` does), evaluate `lo` and `hi` as
today, and test `0 <= lo && hi <= count` (`hi = PLen t0` needs only the
first test, a constant `lo` neither). If the test holds, run the loop
with the body's `PGet` compiled as `ptr + idx * msize te` and a load
(`load_at`), with `idx` as `k` or `count - 1 - k` in plain i64 arithmetic;
otherwise run the loop as it is compiled today (the general case: it bails
where the GIR does). Code size: the body twice; restricting the fast form
to bodies under a size bound keeps that small.

**Proof (sim case).** The loop invariant adds `lo <= k < hi <= count <=
2^31` to the general case's: so `idx` is in `[0, count)`, `nth_error`
of the table at `idx` exists (`get_psim`'s value), and `count - 1 - k` is
in range, so `int_op OSub`'s two checks never fail (`in_range` of a value
in `[0, 2^31)`) and equal the plain subtraction. `gbs`'s result is at most
the table's length (both `PBsearch` forms), which gives `hi <= count`.
The general branch is today's code with today's proof.

**Expected gain**: two compares, a branch and two range checks a row,
about 1-3 ns: 1-3 µs of todo-get-1000's fused loop (1000 rows), more on
GirGen's nested scans (each inner row of every scan).

## Corpus

Is the Wasm kind general enough for web apps beyond the three suite
programs and Friendzi? `bench/corpus.sh OUT` (scripts in `bench/corpus/`,
replay tool `runtime/bench/corpus.ml`) answers per program:

- **Request sequences.** Each program runs under `ol run --dev --record`
  and is driven over HTTP: the five `llm_eval/tasks/*/reference.ol` by
  their hidden tests' own request sequences (`test.py` unchanged, through
  `bench/corpus/testlib.py`, which sends to the running server instead of
  checking and starting it: 22-32 requests, every hidden check passes), the
  `examples/*/` programs by `bench/corpus/crawl.py` (40 requests, seeded: GET
  `/`, the links and forms of each page with sample values that vary, the
  program's literal paths with each method, ids appended to paths ending in
  `/`, an unknown path, wrong methods).
- **Replay.** `corpus.exe FILE REC` replays the recording through the
  server's own tick path (`Server.run_tick`: incremental tick, generated
  code when registered, declared outcomes, commit) from the initial state,
  in the default kind; through the printed OCaml in-place code (`ol gen
  code`, kind h); and through the carried Wasm module (kind w) with
  `OL_WASM_FUSE=0` and `=1`. The generated kinds run under `OL_GEN=check`
  (every tick compared with `ist_tick`, the replay stops on a difference),
  and every replay prints a digest of all the outputs it answered: "agree"
  below means no difference under `OL_GEN=check` **and** the same digest as
  the default kind. `OL_WASM_DIAG=1` gives a refusal's reason.
- **Timing.** The recording replayed 5 times per run (the first not timed),
  default, h and w (`OL_WASM_FUSE=1`) alternating, 3 runs, benchq headless 2
  cores, median of the runs' means: microseconds per request for the tick
  and commit, without HTTP. The machine was loaded (other agents' builds and
  benchmarks), and these sequences are short (small states), so the times
  say little about the kinds' relative speed at scale; the suite and
  `bench/par.sh` above do that.

Results (2026-11-08, wasm-server after 28987e3; agree: ticks through
generated code / events):

| program | events | Wasm compiles | check h | check w (fuse 0, 1) | trapped | default µs | genh µs | w µs |
|---|---|---|---|---|---|---|---|---|
| examples/todo | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 19 | 13 | 21 |
| examples/guestbook | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 85 | 59 | 91 |
| examples/notes (notes.ol) | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 22 | 38 | 22 |
| examples/notes (server.ol) | 41 | **no** | agree 41/41 | refused | - | 71 | 68 | (falls back) |
| examples/pad | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 11 | 9 | 10 |
| examples/shop | 41 | **no** | agree 41/41 | refused | - | 16 | 19 | (falls back) |
| examples/arena | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 12 | 11 | 12 |
| examples/textproc | 41 | **no** | agree 41/41 | refused | - | 4 | 5 | (falls back) |
| examples/epochs | 41 | **no** | agree 41/41 | refused | - | 87 | 114 | (falls back) |
| examples/ports (words.ol) | 60 | yes | agree 60/60 | agree 60/60, 60/60 | 0 | 10 | 6 | 8 |
| examples/grid | 41 | **no** | agree 41/41 | refused | - | 40 | 44 | (falls back) |
| examples/todo_live | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 4 | 3 | 6 |
| examples/voxel | 28 | yes | agree 28/28 | agree 28/28, 28/28 | 0 | 5 | 6 | 12 |
| llm_eval bookmarks | 22 | **no** | agree 22/22 | refused | - | 13 | 5 | (falls back) |
| llm_eval inventory | 32 | **no** | agree 32/32 | refused | - | 83 | 81 | (falls back) |
| llm_eval polls | 27 | **no** | agree 27/27 | refused | - | 66 | 56 | (falls back) |
| llm_eval reservations | 31 | **no** | agree 31/31 | refused | - | 90 | 81 | (falls back) |
| llm_eval tickets | 28 | **no** | agree 28/28 | refused | - | 79 | 76 | (falls back) |
| Friendzi (fzprof 20 6 2) | 438 | yes | (h: plugin) | agree 438/438 (fuse 1) | **0** | 178 | 179 | 260 |

- examples/range (`nearby.ol`) is not a web program (no `request`
  input); examples/delegation and examples/egress need their companion
  processes and were not run. The ports example's port handler ran during
  the recording; its replies are recorded events and replay like requests.
  todo_live, pad and voxel are driven only over HTTP here (their WebSocket
  traffic is not exercised).
- Friendzi: all 438 ticks through the module, none trapping (the
  wide-product work merged into wasm-backend removed the 41 trapping
  `mix` steps measured before), every tick equal to `tick`
  (`FZ_INCR=check`) and to `ist_tick` (`OL_GEN=check`). Its time per event
  is the mean over fzprof's event table (default = `FZ_INCR=1`).
- 8 of 18 web programs (plus Friendzi) compile; every generated tick that
  ran agreed; no trap anywhere in the corpus.

**What the refused programs need** (all from `OL_WASM_DIAG`: the step is
refused with the bench library, accepted when every primitive is typed by
`prim_rt` for all but epochs, so a missing primitive *instance* in
`GirWasmBench.bench_lib` is the whole reason; the compiler and the layout
accept these programs):

| missing instance | needed by |
|---|---|
| `PUn parse_int [str]` | grid, inventory, polls, reservations, shop, tickets, notes/server.ol, epochs, textproc |
| `PBin prefix [str; str]` (`starts_with`) | bookmarks |
| `PUn char_len [str]` | notes/server.ol |
| `PBin byte [str; int]`, `PBin slice [str; (int, int)]`, `PBin find [str; (str, int)]`, `PBin repeat [str; int]`, `PBin split [str; str]`, `PUn rev [list<str>]` | textproc |

So `parse_int` alone would bring six programs in (grid, inventory, polls,
reservations, shop, tickets), with `prefix` bookmarks, with `char_len`
notes/server.ol: 16 of 18. Where the refusal sits, as `OL_WASM_DIAG`
prints it: the first refused step definition is the rule body that builds
a state relation's next rows (`PArr(PMergeRows(PToList(T), PSortRows(...)))`),
and the smallest refused subexpression is the primitive applied to a
request's path segment or form value (`PUn parse_int(v1)` with `v1 : str`;
in shop inside a `case` over a sum, `if show(n) = s then inr(parse_int s)
else inl ...`, which the compiler accepts once `parse_int` has an
instance). **epochs** is the exception: with every primitive typed by
`prim_rt` its step is still refused, so it needs `parse_int` and at least
one more construct; `OL_WASM_DIAG` reports only the first refused
definition (the `parse_int` one), so the second is not isolated yet (next
step: make the diagnosis continue past the first refused definition with
the missing primitives typed by `prim_rt`). textproc needs the most:
seven string primitives, the byte-level string library of std/text.ol.

Priority for the primitives piece, by programs unblocked: `parse_int`
(`Expr.parse_int`: an optional '-', the leading digits, 0 if none), then
`prefix`, then `char_len`, then textproc's six.


### Corpus after the bench-library entries (2026-11-08)

The nine missing instances are now in `GirWasmBench.bench_inst`
(unproved, benchmark only, rows in the per-primitive table):
`parse_int_fn`, `char_len_fn`, `rev_fn`, `prefix_fn`, `byte_fn`,
`slice_fn`, `find_fn`, `repeat_fn`, `split_fn` (results of slice and split
are views of the argument's bytes; parse_int traps outside GIR's range,
repeat past 2^31 bytes; a trap is a bail). `OL_WASM_DIAG` now continues
past a step definition refused only for missing primitives (typing them by
`prim_rt`) and says when a definition is refused for a construct.

Rerun (same method; Friendzi not rerun, unchanged above):

| program | events | Wasm compiles | check h | check w (fuse 0, 1) | trapped | default µs | genh µs | w µs |
|---|---|---|---|---|---|---|---|---|
| examples/todo | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 11 | 6 | 4 |
| examples/guestbook | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 63 | 54 | 54 |
| examples/notes (notes.ol) | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 22 | 19 | 20 |
| examples/notes (server.ol) | 41 | **yes** (was no) | agree 41/41 | agree 41/41, 41/41 | 0 | 59 | 52 | 52 |
| examples/pad | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 9 | 8 | 7 |
| examples/shop | 41 | **yes** (was no) | agree 41/41 | agree 41/41, 41/41 | 0 | 14 | 14 | 17 |
| examples/arena | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 8 | 9 | 10 |
| examples/textproc | 41 | **yes** (was no) | agree 41/41 | agree 41/41, 41/41 | 0 | 4 | 2 | 3 |
| examples/epochs | 41 | no | agree 41/41 | refused | - | 48 | 52 | (falls back) |
| examples/ports | 60 | yes | agree 60/60 | agree 60/60, 60/60 | 0 | 10 | 6 | 7 |
| examples/grid | 41 | **yes** (was no) | agree 41/41 | agree 41/41, 41/41 | 0 | 31 | 28 | 28 |
| examples/todo_live | 41 | yes | agree 41/41 | agree 41/41, 41/41 | 0 | 5 | 4 | 3 |
| examples/voxel | 28 | yes | agree 28/28 | agree 28/28, 28/28 | 0 | 7 | 9 | 15 |
| llm_eval bookmarks | 22 | **yes** (was no) | agree 22/22 | agree 22/22, 22/22 | 0 | 15 | 10 | 6 |
| llm_eval inventory | 32 | **yes** (was no) | agree 32/32 | agree 32/32, 32/32 | 0 | 81 | 77 | 79 |
| llm_eval polls | 27 | **yes** (was no) | agree 27/27 | agree 27/27, 27/27 | 0 | 52 | 49 | 56 |
| llm_eval reservations | 31 | **yes** (was no) | agree 31/31 | agree 31/31, 31/31 | 0 | 85 | 82 | 81 |
| llm_eval tickets | 28 | **yes** (was no) | agree 28/28 | agree 28/28, 28/28 | 0 | 72 | 66 | 62 |

**17 of 18 web programs (and Friendzi) now compile for the Wasm kind, and
every tick of every sequence agrees** (`OL_GEN=check`, outputs equal to the
default kind's), with no trap. A caveat on coverage: agreement holds for
the requests that ran; a crawled sequence need not reach every rule (for
instance textproc's split and repeat run only for the requests that use
them), so the new instances are checked only as far as the corpus reaches
them.

**epochs**, the one left, needs a compiler change, not a primitive: its
step definition 40 (the next rows of a state relation) contains
`concat(concat(concat(const, show(...)), const), escape(let(proj0/2(..),
proj1/2(..))))` where the `let` types as `YBot` (the value comes from a
source the compiler types as empty, so the code can never run), `escape`
passes `YBot` through, and `PBin OConcat [YS; YBot]` has no `prim_rt`
type, so the whole definition is refused even with every primitive typed
by `prim_rt`. Proposal for the compiler piece: type a primitive applied to
a `YBot` argument as `YBot` (or as `prim_rt` of its other arguments) and
compile it to `unreachable`, since bottom-typed code cannot be reached;
that is sound for `cexp`'s typing and needs no instance.

### Corpus with proved parse/prefix/charlen (2026-11-08, primitives round 9)

Reran `bench/corpus.sh scratch/corpus-round9` for all 18 web programs,
using the mixed library's newly proved text entries. All five hidden-test
drivers passed. The 17 accepted Wasm programs ran **633/633 events through
generated code and checked every event**, with matching default output
digests and zero traps, both with fusion off and on. The printed OCaml
kind agreed on all 674 events across all 18 programs. Voxel's current
crawl recorded 23 events, so this is a new sequence rather than a timing
comparison against the old 28-event sequence.

Times are microseconds per event: medians of three alternating
default/h/w runs, five replays per run (first excluded), through
`benchq -Kind headless -Cores 2` inside the shared build lock. This was a
loaded machine: our Rocq insertion proof checks ran concurrently, and the
initial corpus runs overlapped the Friendzi agreement run. These small
sequences are coverage checks, not a quiet-machine performance claim.

| program | events | Wasm (both fusion settings) | default us | h us | w us |
|---|---|---|---|---|---|
| arena | 41 | agree, 0 traps | 8 | 8 | 10 |
| bookmarks | 22 | agree, 0 traps | 15 | 5 | 5 |
| epochs | 41 | validator rejects; interpreter fallback | 43 | 31 | - |
| grid | 41 | agree, 0 traps | 30 | 29 | 28 |
| guestbook | 41 | agree, 0 traps | 62 | 53 | 51 |
| inventory | 32 | agree, 0 traps | 80 | 76 | 83 |
| notes | 41 | agree, 0 traps | 21 | 19 | 20 |
| notes/server | 41 | agree, 0 traps | 58 | 51 | 55 |
| pad | 41 | agree, 0 traps | 8 | 7 | 7 |
| polls | 27 | agree, 0 traps | 52 | 55 | 48 |
| ports | 60 | agree, 0 traps | 12 | 5 | 9 |
| reservations | 31 | agree, 0 traps | 84 | 84 | 75 |
| shop | 41 | agree, 0 traps | 16 | 14 | 13 |
| textproc | 41 | agree, 0 traps | 4 | 2 | 2 |
| tickets | 28 | agree, 0 traps | 66 | 68 | 60 |
| todo | 41 | agree, 0 traps | 12 | 4 | 4 |
| todo_live | 41 | agree, 0 traps | 4 | 4 | 4 |
| voxel | 23 | agree, 0 traps | 4 | 4 | 5 |

Epochs is no longer refused at the old `YBot` typing step. Wasmtime now
rejects the module: `expected i32, found i64`, function 846 without fusion
and 674 with fusion. A separate `OL_WASM_LIB=bench` agreement replay
reproduces the same error (function 845), so it is not specific to the
new proved text instances. Its fallback agrees, but **no Wasm event is
checked for epochs**. The existing table parser shows `?` for this
multiline validation error; the row above is taken from `epochs.agree`,
not that parser's placeholder. Logs: `scratch/corpus-round9/` and
`scratch/round9-epochs-bench.log`. No compiler changes were made for it.

Friendzi was checked separately after the primitive change: 438/438
generated ticks, all agreeing under `OL_GEN=check FZ_INCR=check`, with
`FZ_NOPROVE=1` for its existing rule-501 property failure as documented in
the primitives status. No default-on switch was changed.

### Epochs validation diagnosis (2026-11-08, primitives round 10)

**Compiler-piece item: a zero-slot `YBot` condition emits a bare `if` over
an earlier concrete operand.** This is not a library-instance bug. No
change to `GirWasm.v`/`cexp` was made for this diagnosis.

Reproduced with `OL_GEN=check OL_GEN_KIND=w OL_WASM_FUSE=0`, separately
with the mixed and bench libraries. `OL_WASM_DIAG=2` recorded the step
definitions, `OL_WASM_SAVE` saved each actual module, and
`wasm-tools validate` plus `wasm-tools print --print-offsets` located the
first invalid instruction:

| library | exported function | failing instruction offset | preceding instruction |
|---|---|---|---|
| mixed (default) | `step`, function 846 | `0x5cbd4` (379860), `if` | `0x5cbd1`, `i64.load` |
| bench | `step`, function 845 | `0x64bca` (412618), `if` | `0x64bc7`, `i64.load` |

Both validators report `type mismatch: expected i32, found i64`. The
relevant mixed-library WAT is:

```wat
;; An earlier integer term is already on the operand stack.
local.get 11544
local.get 11536
local.set 11546
local.get 11546
i32.const 8
i32.add
local.set 11547
local.get 11547
i64.load               ;; integer accumulator field
if                     ;; 0x5cbd4: no boolean operand was emitted
  i64.const 1
  local.set 11548
else
  i64.const 0
  local.set 11548
end
```

This sequence has the shape of the group-count expression in
`examples/epochs/epochs.ol:322`,
`acc.1.0 + (if fresh then 1 else 0)`, in the `llm_chart` fold. The empty
list specialization emits an unreachable fold body, including several
earlier `unreachable` instructions. Those do **not** make later concrete
values untyped: the subsequent `i64.load` pushes an i64, and `if` must
consume an i32.

The compiler cause is independently reproduced with this tiny GIR term,
with no library instance calls:

```coq
Definition repro := XLet XBail
  (XPrim (PBin OAdd)
    [XConst (GI 1); XIf (XVar 0) (XConst (GI 1)) (XConst (GI 0))]).
Eval vm_compute in
  (match cexp mixed_lib 0 [] [] repro (mk_cst [] [] []) with
   | Some (t, code, c) => Some (t, firstn 4 code, c_locals c)
   | None => None
   end).
(* Some (YI,
   [IUnreachable; IConst I64 1;
    IIf None [IConst I64 1; ILocalSet 0] [IConst I64 0; ILocalSet 0];
    ILocalGet 0], [I64; I64; I64; I64; I64]) *)
```

`flat YBot = []` (`GirWasm.v`, `flat`), so the `XVar` case's
`get_vars k (nflat YBot)` emits `[]`. The `XIf` case accepts it because
`sub YBot YB = true`, then appends `IIf` without producing a boolean or
re-establishing an unreachable stack at that use. Consequently the
previous arithmetic operand becomes its condition. A standalone WAT
reduction of that prefix also fails `wasm-tools validate` at `0x1d` with
the same i32/i64 mismatch. Compiler follow-up: make bottom-typed uses
preserve Wasm stack typing (including under nested operand evaluation),
and add validator regressions for this term and Epochs. An earlier
`unreachable` is insufficient; changing the libraries cannot repair it.

Reproduction artifacts in this worktree: `scratch/round10_diag.sh`,
`scratch/epochs-{mixed,bench}.{diag,wasm,wat,validate}`,
`scratch/EpochsRepro.v`, and `scratch/epochs-ybot-if.{wat,wasm,validate}`.
The real-module command is
`runtime/_build/default/bench/corpus.exe examples/epochs/epochs.ol scratch/corpus-round9/epochs.rec`
with the environment above and `OL_WASM_LIB=mixed` or `bench`; all Docker
commands ran through the shared lock. Each replay has 41 events, zero
failed events, zero generated/checked Wasm events, and interpreter-fallback
digest `910fd9d980eca68b2fed23afa8e9e0b9`. This diagnosis does not change
the corpus acceptance count or claim Wasm agreement for Epochs.

### Corpus after the bottom-condition fix (primitives round 11)

`bench/corpus.sh scratch/corpus-round11` reran the same 18 web programs
as round 9. **18/18 compile and agree**, with `OL_GEN=check`, mixed library,
and fusion both off and on. Every recorded event was generated and
checked; there were zero Wasm traps and all replay digests matched the
default interpreter. Epochs now compiles in both configurations and
agrees on all 41 events (digest `910fd9d980eca68b2fed23afa8e9e0b9`).
The minimal compiler fix emits `cc ++ [IUnreachable]` for an `XIf`
condition compiled at `YBot`, instead of emitting an operandless `IIf`.

Artifacts: `scratch/corpus-round11.log`, `scratch/corpus-round11/table.md`,
and the per-program `.agree`, `.drive`, and timing files in that directory.
The programs were todo, guestbook, notes, notes_server, pad, shop, arena,
textproc, epochs, ports, grid, todo_live, voxel, bookmarks, inventory,
polls, reservations, and tickets. The five hidden-driver results are
bookmarks 33/33, inventory 35/35, polls 32/32, reservations 34/34, and
tickets 32/32. Range and the optional Friendzi corpus entry were excluded
to retain the 18-program comparison; Friendzi was checked separately at
20 6 2 (438/438 ticks).

Timings used the script's three alternating repetitions and medians,
always through `benchq -Kind headless -Cores 2` inside the shared Docker
lock. The full runtime agreement suite/gen_server/suite/Friendzi checks
ran concurrently for part of this corpus run. These are loaded-machine
measurements, not evidence of a performance improvement. The final
Rocq rebuild after merging the latest carried files started after the
corpus had completed. No opt-in environment default changed.

Final validation after selecting the proved insertion with doubled growth:
all 18 saved recordings were replayed with fusion off and on, giving
**36/36** successful compilations/replays and **674/674** generated/checked
events per configuration, zero failed events or traps, and all digests
equal to the `.agree` default-interpreter results. Epochs remains 41/41.
The hidden-driver assertion totals above differ from replay request counts:
bookmarks 22, inventory 32, polls 27, reservations 31, and tickets 28.
Artifacts: `scratch/round11-growth-corpus.log` and the validating
`scratch/round11_corpus_summary.py`. This final pass did not rerun timing
benchmarks; the incidental means printed by `corpus.exe` are ignored.

## Proved library: stateful steps

Piece `wasm-plib` (2026-11-09; worktree ../outcome-lang-wasm-plib, branch
`wasm-plib`, from `wasm-backend` f2cc736, merged `wasm-backend` at b25e901).

**State: items 1-2 done (commits 92ffc66, 59598d2), item 3 partly (one
primitive family still refused, below), item 4 this section.** The
library the step round-4 agent instantiates the tabled theorem at is
**`WasmLib.proved_lib_st`**.

### What was built

- `OL_WASM_LIB=proved` (runtime/wasmrt/girwasm.ml) compiles with
  `C.proved_lib_st` only (every instance proved); the unproved `PGroupFold`
  measurement layer is not added under it. `OL_WASM_LIB=proved_ins`
  (measurement only) adds `mixed_lib`'s `PInsRows` instance (`f_insrows`,
  proved under its separate frame contract `WasmInsRowsRun`) for
  copy-rule states. `extraction/Extract.v` exports `proved_lib` and
  `proved_lib_st`.
- `WasmLib.st_inst` (only the cases the stateful step needs),
  `proved_inst_st p ats = match proved_inst p ats with Some r => Some r |
  None => st_inst p ats end`, `proved_lib_st = mk_prim_lib proved_funcs
  proved_inst_st` (no new library function). `proved_inst`/`proved_lib`
  are UNCHANGED (`GirWasmCarriedProvedStep` proves their refusals by
  reflexivity). `mixed_lib` now answers `proved_inst`, then `st_inst`,
  then `bench_inst` (written out, not through `proved_inst_st`, so that
  `GirWasmCarriedLoadCopy`'s `cbn [mixed_lib pl_inst proved_inst]` still
  unfolds): the default runtime uses the new proved instances.
- Instances, each with `inst_ok` and the footprint `inst_okF`; result
  types as `GirWasmBench.bench_inst` gives them where it has the instance:
  - `WasmPrimToList`: `PToList, [YA te] => (YV te, f_tolist)` (`f_arr_id`'s
    code). Only `YA` is needed: `cprim` views a `YRef` table as `YA` for
    `PToList` (`reads_tables`). `tolist_inst`, `tolist_instF`.
  - `WasmPrimNil` (the generator's `XNil` is typed `YL YBot` and holds only
    the empty list, `rflat_nil`): `PArr, [YL YBot] => (YA YBot, f_nil_arr)`
    ((0, 0)); `PMergeRows`/`PMinusRows` at `[YL YBot; YV t]` (`f_nil_l
    minus`: the second's words, or (0, 0)), `[YV t; YL YBot]` (`f_nil_r`:
    the first's words), `[YL YBot; YL t]` (`f_nil_ll minus`), `[YL t;
    YL YBot]` (`f_nil_rl`, the result stays a list: `cgh_next`'s
    `PMergeRows [enc_rows; XNil]`). Theorems `nil_arr_inst(F)`,
    `nil_l_inst(F)`, `nil_r_inst(F)`, `nil_ll_inst(F)`, `nil_rl_inst(F)`:
    `forall L minus n t, inst_ok alloc L (mv_prim minus n) [..] (..) f`.
  - `WasmPrimMergeL`: `PMergeRows`/`PMinusRows` at `[YV (YT a); YL (YT b)]`
    (genh's `encs`: the carried table merged with the tick's input rows)
    and `[YL (YT a); YV (YT b)]`, gated by `ml_ready a b` (same flat row,
    0 < msize < 2^31): `f_mergevl minus ts` / `f_mergelv minus ts`. The
    list is copied to an array (`l2a`: `f_sortv`'s count/copy passes with
    a constant comparison, as `f_arr_list`), then `WasmMergeV`'s
    allocation, merge step and tails (`mg`), in one function with the
    sort kernel's 16 locals (`SL`). Run lemmas `l2a_run`, `mg_run` (over
    `RowOrigin.mergeg`, which accepts any locals after the merge's own and
    rows that are byte copies of rows of the call's memory), `vl_run`,
    `lv_run` carry a source predicate `origin`: `origin := rmem` gives
    `mergevl_inst`/`mergelv_inst`, `origin := rY a b m hp` gives
    `mergevl_instF`/`mergelv_instF` (via `WasmRowFoot.copied_array_fsY`).
  - `WasmPrimArrPtr`: `PArr, [YL te] => (YA te, f_arr_list te)` when
    `arr_ptr_ready te` (`ptr_tree`: rows of scalars, strings and LIST
    fields; every relation has an `encs` entry `PArr [enc_rows ..]`, and a
    view with a `collect` column has rows like `(int, list<..>)`).
    `f_arr_list` is unchanged; its run is replayed (`arr_ptr_run`) with
    `rY_ptr_reloc` (a list field's pointer is copied and its cells stay
    below the call's arena top: `rY_mono`, `cells_mono`, `cellsO_mono`).
    `arr_ptr_inst`, `arr_ptr_instF`, `inline_ptr`.
- Library theorems: `WasmLib.st_inst_ok`, **`WasmLib.proved_lib_st_ok :
  lib_ok GirWasm.alloc proved_lib_st`** (the first branch from
  `proved_lib_ok` through `GirWasmLibFoot.inst_ok_funcs`),
  `WasmLibStFoot.st_inst_okF`, **`WasmLibStFoot.proved_lib_st_okF :
  lib_okF GirWasm.alloc proved_lib_st`**. Print Assumptions of every
  instance theorem and of these four: "Closed under the global context".
  (WasmLib.v's doc comment above `st_inst` lists ToList/Nil/MergeL; the
  ArrPtr case was added after it was written.)

### Refused instances (OL_GEN_KIND=w OL_WASM_LIB=proved OL_WASM_DIAG=1, all
six suite benchmarks, OL_WASM_FUSE 0 and 1; script `plib_suite_diag.sh`)

Before (`proved_lib`, 92ffc66; a missing `PToList` is typed by `prim_rt` as
a list, so its consumers show as list merges): `PToList` on every carried
table (`arr<(int, str, bool)>`, `arr<(int, str)>`, `arr<(int, int)>`,
`arr<(int, int, int)>`, `arr<(int, list<..>)>`); `PMergeRows
[list<bot>; vec<(int, int)>]`; `PMergeRows [list<T>; list<T>]` and
`[list<(int, str)>; vec<(int, str)>]` (behind `PToList`); `PArr
[list<(int, list<(int, str)>)>]`, `[list<(int, list<int>)>]`,
`[list<(int, list<(int, int)>)>]`; `PSortRows` and `PMergeRows` on rows
with a list column.

After (`proved_lib_st`, 59598d2): ONE family left, in every suite program:
the collect view's rows `(int, list<..>)`: `PSortRows
[list<(int, list<(int, str)>)>]` (todo, all four), `[list<(int,
list<int>)>]` (reach-200), `[list<(int, list<(int, int)>)>]`
(report-300x1500), and the merge of the view's table with those rows
(`PMergeRows [vec<R>; vec<R>]`; printed with a list second argument because
the missing `PSortRows` is typed by `prim_rt`). So no suite step compiles
under `proved_lib_st` yet. Copy-rule states (todo) also need `PInsRows`,
not in `proved_lib_st` (`OL_WASM_LIB=proved_ins` adds it); the diagnostic
stops at the first refused definition, so that was not reached.

**Next (the blocker for item 3)**: row comparison with list columns.
`WasmRows.cmpb` compares flat columns only, and the `PSortRows`,
`PMergeRows`/`PMinusRows` instances (`sortrows_inst`, `mergev_inst`,
`mergevl_inst`) are gated on `forallb flat_col`. The collect rows need
`row_cmp` on a `GL` field (`value_cmp`, lexicographic over the cells;
elements ints or flat rows): a cell-walking comparison block with a
`cmpb_spec`-style lemma, then those gates widened to "flat or list of
flat" (row copies are already pointer-safe: `rY_ptr_reloc`). Then re-run
the diagnostic to find what follows (PInsRows for copy-rule states is the
step agent's `proved_lib_ins`).

### Checks

- Whole Rocq tree green at 92ffc66, at 59598d2 (after merging
  `wasm-backend` b25e901; `GirWasmCarriedProvedStep.v` and
  `GirWasmCarriedProvedSuffix.v` build unchanged) and at 18753e4 (after
  merging `wasm-backend` 5f32c0e, fusion round 4: Extract.v list merged,
  oc_core regenerated; the new unproved `PGroupFoldT` layer is not added
  under `OL_WASM_LIB=proved`). Everything below was rerun at 18753e4 too
  (same refusals, hashes, test result), except the corpus and timings.
- `./wasmrt.sh 'cd runtime && OL_GEN=check dune test'`: passes (default
  library, which now routes through `st_inst`).
- `bench/fusionvar/check.sh` with `OL_WASM_LIB=proved`: every Wasm run
  refused (as above). With the default library (which changed): all six
  benchmarks, `OL_WASM_FUSE=0` and `=1`, reload and no-reload, every hash
  equal to the default path's, nothing refused, wrong or different.
- Corpus (agreement half of `bench/corpus.sh`: scratchpad
  `plib_corpus.sh`, the same `one.sh` per program with `-e OL_WASM_LIB`
  passed into the container, no timings), default library: todo, guestbook, notes agree (41/41 events through the Wasm kind under `OL_GEN=check`, fuse 0 and 1, digests equal to the default kind). NOT DONE for the other 16 programs and Friendzi: the run was stopped after 3 programs in ~1.5 h of build-lock contention (rerun `bash bench/corpus.sh OUT` or the scratchpad `plib_corpus.sh` with `LIB=default`, and with `LIB=proved` to list which corpus programs compile under `proved_lib_st`).
- Measurement: the brief's (todo-get-1000 and report-300x1500 with
  `OL_WASM_LIB=proved` vs default) is not possible yet: neither compiles
  under `proved_lib_st` (collect rows). Measured instead what the change
  does to the DEFAULT path: `OL_WASM_LIB=mixed_old` (girwasm.ml,
  measurement only) is `mixed_lib` as it was before `st_inst` (those
  instances answered by the bench library). Module-only carried step
  (`OL_WASM_PROF=1`), 7 interleaved rounds, benchq headless 2 cores,
  medians µs (two other agents' full Rocq builds and the corpus replay
  running; loaded machine):

  | benchmark | fuse | default (new mixed) | mixed_old |
  |---|---|---|---|
  | todo-post-1000 | 0 / 1 | 3.0 / 3.0 | 2.8 / 2.9 |
  | todo-get-1000 | 0 / 1 | 179.7 / **46.6** | 183.6 / **41.2** |
  | report-300x1500 | 0 / 1 | 206.8 / **135.2** | 205.3 / **129.6** |
  | reach-200 | 0 / 1 | 55.7 / 46.9 | 57.8 / 46.9 |

  So the proved instances cost ~13% on fused todo-get-1000 and ~4% on
  fused report (unfused: within noise). Not yet attributed; the suspects
  are the vector-list merge (`f_mergevl` copies the list to an array
  before merging; the bench `merge_arr_fn` walks the cells directly) and
  `f_arr_list` (count pass, then copy) where the bench `arr_fn` was used
  for rows with list columns. `OL_WASM_VARIANT=p` (instruction counts per
  function) on both settings would say which (one attempt printed nothing; not retried). If it is the
  merge, a direct vector-list merge (cells walked, as `WasmMerge.v`
  began for two lists) avoids the copy; until then `mixed_lib` could
  route `[YV; YL]` merges to the bench instance for speed while
  `proved_lib_st` keeps the proved one. (The notes' older todo-post-1000
  step of 0.5-0.7 µs predates this change: `mixed_old` is 2.8 µs too.)
  For reference, against the all-bench library (`OL_WASM_LIB=bench`,
  5 rounds): todo-post 3.0 vs 10.5, todo-get fused 47 vs 46, report fused
  136 vs 144.

### Pitfalls met

- Section `Let`s (`sz := Z.of_N szN`) are inlined when the section closes:
  a lemma from another section states `Z.of_N (msize (YT ts))`, so
  `change (Z.of_N (msize (YT ts))) with sz in E` before `rewrite E`, or
  keep the goal unfolded. Avoid `set` variables in goals a lemma's
  equation must match (pass explicit terms; use `remember`): lia does not
  see `set` bodies, and a `rewrite` of a hypothesis about a `set` variable
  silently failed inside `gw` (`2^32-1 <? tot1`).
- Section hypotheses are abstracted only when used:
  `WasmRowFoot.fields_relocF` takes `Hlim` but not `Hsame`.
- `proved_inst`'s `PArr, [YL te]` case shadows any later `[YL YBot]` case:
  new cases belong in `st_inst`, reached only when `proved_inst` is None.
- The build lock is contended: single-file checks waited up to 20 min.
