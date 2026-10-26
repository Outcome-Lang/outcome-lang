# Benchmark: one todo app, four implementations

`app.ol` is a todo list: `GET /` renders every todo as HTML (with escaping), `POST /add`
adds one. `c/bench.c`, `rust/src/main.rs` and `runtime/bench/native.ml` implement the same
app by hand. All four produce byte-identical HTML (same FNV-1a hash at every size).

Only the request handler is timed (no HTTP). Each number is the median of 11 samples of
an adaptive batch, one pinned core in Docker, queued through `benchq`. Run with:

```
bash bench/run.sh c|rust|ocaml|ol [N...]
```

The ol numbers time one `tick` of the verified core: compile-time checked, then
interpreted by the extracted, proved evaluator.

## Results (µs per request, median)

| todos | C | Rust | OCaml | ol before | ol now | ol vs Rust |
|---|---|---|---|---|---|---|
| GET 10 | 0.59 | 0.27 | 1.18 | 48.4 | **17.2** | 64× |
| GET 100 | 6.4 | 2.9 | 11.0 | 924 | **320** | 111× |
| GET 1000 | 63 | 30 | 112 | 45,516 | **5,297** | 176× |
| POST 1000 | 0.01 | 0.007 | 0.003 | 15,871 | **1,968** | |

The native versions mutate an array in place for POST; ol computes the whole next state
as a set, so POST is not comparable in kind, only in cost. Timings were taken with other
work running on the machine; ratios are more reliable than absolute numbers.

## What changed (all proved, except where noted)

| change | effect | proof |
|---|---|---|
| duplicate checks through verified red-black sets, indexing only the relations being added | O(n²) to O(n log n) | `add_facts_spec` (Safety.v) |
| strata that read none of their own relations stop after one round | removes the confirmation round | `saturate_least` single-pass case (Semantics.v) |
| `canon` (aggregation order) from the same sets | insertion sort O(n²) to O(n log n) | `canon_in`, `canon_sorted` (Order.v) |
| `escape`, string comparison over character lists | linear instead of quadratic | `escape_no_lt`; order lemmas (Order.v) |
| `join(list<str>)` primitive | linear page building instead of quadratic `++` | `unop_sound` (Expr.v) |
| decimal printing by double-and-add over bits | no binary long division per digit | (no spec; tested against `string_of_int`) |
| ticks start from `add_facts inputs state` | no re-deduplication of the whole state | `tick_state_nodup`, `tick_terminates` (Termination.v) |
| a serial local tick runs on the partitions it may touch, chosen from each partition's remembered quiet tick (`OL_PLOCAL=1`, off by default) | Friendzi, 50 lobbies x 8 players: a report tick 104 → 2.4 ms | `pl_tick_correct` (PLocal.v); the quiet-tick cache it assumes (`cache_ok`) is trusted |
| **trusted:** `str_cmp` runs as OCaml's native string comparison | fast fact and value ordering | same order as the proved one; `runtime/test/str_cmp_agrees.ml` |

## Suite epochs (geometric mean of ol/Rust over six benchmarks)

`bench/suite.sh` runs six benchmarks (todo GET at 10/100/1000 items, todo POST at 1000,
graph reachability over 200 nodes, a 300-customer x 1500-order report) on ol and on
hand-written Rust, median of 3 runs each, one pinned core, queued through `benchq`;
`bench/epoch.sh` records each run in the tracker app (`examples/epochs`). Optimization
stopped after three epochs in a row improved the geometric mean by less than 5%.

| epoch | change | geomean ol/Rust |
|---|---|---|
| 9 | suite introduced | 295.8x |
| 17 | grouping by verified merge sort + runs | 129.8x |
| 19 | integers as Zarith big integers instead of Rocq's bit lists | 82.1x |
| 20 | semi-naive rounds feed only genuinely new facts forward | 79.8x |
| 21 | decimal printing by division (proved equal to double-and-add); constants built once | 76.3x |
| 22 | relation filters decide once per relation, not per fact | 70.6x |
| 23 | `escape` through a buffer-realized character rewrite | 62.4x |
| 24 | join index built in O(n) as a balanced tree of sorted runs | 58.7x |
| 25 | pointer-equality shortcuts for names; interned identifiers | 56.9x |
| 26 | one division per printed digit; 3 MB minor heap | 54.2x |
| 27 | recursive strata merge new facts into their own relations only | **52.7x** |

Latest (epoch 27, ns per request): todo-get-10 5,137 vs 406 (12.7x); todo-get-100
48,421 vs 3,352 (14.4x); todo-get-1000 620,008 vs 32,549 (19.0x); todo-post-1000 47,058
vs 11 (Rust appends to a vector; ol rebuilds the next state); reach-200 247,121 vs 5,469
(45.2x); report 686,228 vs 21,609 (31.8x). Timings were taken with other work running on
the machine.

Proofs for these changes: `show_int_eq` and `escape_eq` (Expr.v); `build_kindex_spec` (was `build_index_spec`),
`sat_loop_eq`, `sat_split_eq`, `saturate_eq`, `filter_rel_eq`, `norm_spec` (Safety.v).
The trusted pieces are listed in LANGUAGE.md ("What is trusted").

## Where the remaining gap is

Each tick still re-derives everything from scratch over immutable sorted lists: it
rebuilds the next state even when one todo changed, and scans relations linearly. A
profile of the remaining time shows no single hotspot: comparisons, allocation and GC,
and per-row expression work (an experiment compiling expressions to closures gained
nothing). Closing most of the rest needs *incremental* evaluation
(keep indexed state between ticks and process only what changed), which can also be
proved against the existing declarative semantics. A first, proved version is below
("Incremental ticks").

## A large program: Friendzi

Friendzi (`friendzi-ol/friendzi.ol`, about 1,000 lines: 106 strata, 246 rules, 56
`next` rules) under `runtime/bench/fzprof.ml` (`FZ_NOSHARE=1 fzprof friendzi.ol L 8 2`:
L lobbies of 8 players, sharing off so only the tick is timed). Tick ms per event,
median of 3 runs alternating old and new binaries, one pinned core, through `benchq`:

| lobbies (state facts) | report, before | report, after | clock, before | clock, after | all events, mean |
|---|---|---|---|---|---|
| 10 (691) | 6.45 | **0.73** | 6.42 | **0.65** | 3.54 → 0.48 |
| 25 (1,729) | 28.4 | **1.92** | 29.2 | **2.05** | 14.5 → 1.18 |
| 50 (3,460) | 101.2 | **3.83** | 99.8 | **4.11** | 49.8 → 2.27 |

The tick was super-linear in the state: every stratum rebuilt its join index from
the whole database, a negated literal scanned the whole database for every
environment (`next secret(l,p,s) :- secret(l,p,s), not out(l,p)` was
O(|secret| x |db|)), and a positive literal with nothing bound scanned the whole
database. Now (all proved, `tick_eq` in Safety.v ties the new `tick` to the
reference one):

| change | proof |
|---|---|
| negated literals and unbound positive literals look up their relation's facts (or, with a bound first argument, the first-key index) instead of scanning the database | `cands_sound`, `cands_complete`, `cands_exists`, `eval_body_ix_iff`, `sols_iff`, `sols_c_iff` |
| indexes are relation maps (verified AVL maps from relation to facts), with first-key indexes built only for relations some rule looks up by first argument | `build_kindex_spec`, `build_rmap_ok`, `rm_index_ok`, `rm_first_spec`, `rm_ix_ok`, `build_index_ok` |
| strata that read none of their own relations run against one relation map of the whole database, kept up to date with each stratum's new facts; the new facts are merged into the database once, after the last stratum (recursive strata still use `saturate`) | `run_strata_p_spec`, `strata_m_spec`, `rm_add_ok`, `flat_out_iff`, `saturate_ref_grow` |
| the next state from the final relation map, rules ordered by head relation so merges mostly prepend; copy rules take their relation's slice | `next_state_m_eq`, `fast_out_iff` |
| `lower`/`upper` work on the character's bits instead of converting through `nat` | `low_char_eq`, `up_char_eq` (Expr.v) |

The suite is unchanged within noise (todo-post-1000 is faster, 46 → 30 µs, since the
next state's copy rule now takes the relation's slice). At 50 lobbies the tick is
now about linear in the state; what remains: building the next state (`next_state_m`,
about a quarter of the tick, mostly copy-like rules such as the one above, which
re-derive every state fact), building first-key indexes for the relations read by
first argument (about a fifth), rule evaluation, and GC (a third of all samples).
Timings were taken with other work running on the machine.

## Incremental ticks

`Incr.itick` (design and proof: [research_notes/incremental_evaluation.md](../research_notes/incremental_evaluation.md))
keeps the state's relation map, its first-key indexes and the previous tick's derived
facts between ticks, re-runs only the strata that read a relation whose facts changed,
and computes the next state as a delta (keep rules `next R(..) :- R(..), not d(..)` lose
only the facts matching a `d` fact, found from `d`'s side). Proved: `itick_spec`
(IncrProof.v) gives exactly `tick`'s next state and outputs, plus the facts added and
removed. The server uses it by default (`OL_INCR=0` turns it off, and so does `OL_PLOCAL`), carrying the state and its
`pstate` together as an `IncrState.ist` (`ist_tick_spec`, `ist_built_ok`: no cache to keep
in sync). Checked against the full tick on every tick of fzprof runs
(`FZ_INCR=check`, 10/25/50 lobbies, 2,616 ticks), random runs of every program in bench/
and examples/ (`runtime/bench/incrcheck.ml`, 22,400 ticks), and the server path
(`runtime/test/incr_agrees.ml`, with rolled-back ticks).

Friendzi, tick ms per event (`FZ_NOSHARE=1 fzprof friendzi.ol L 8 2`; baseline 5a0603a,
new with `FZ_INCR=1`), median of 3 alternating runs, one pinned core, through `benchq`:

| lobbies | report | clock | open | join | all events, mean |
|---|---|---|---|---|---|
| 10 | 0.69 → **0.13** | 0.61 → 0.20 | 0.31 → 0.21 | 0.37 → 0.13 | 0.44 → **0.16** |
| 25 | 1.65 → **0.18** | 1.93 → 0.48 | 0.64 → 0.37 | 0.77 → 0.16 | 0.99 → **0.25** |
| 50 | 3.29 → **0.29** | 3.76 → 0.71 | 1.32 → 0.71 | 1.58 → 0.20 | 1.98 → **0.40** |

Suite (ns, median of 3, alternating with the baseline; GETs and POST on the state as a
previous tick left it, reach and report with no previous tick, since no next rule keeps
their state):

| benchmark | Rust | ol before | ol incremental |
|---|---|---|---|
| todo-get-10 | 414 | 5,434 (13.1x) | 5,224 (12.6x) |
| todo-get-100 | 3,547 | 48,984 (13.8x) | 45,560 (12.8x) |
| todo-get-1000 | 33,271 | 596,464 (17.9x) | 593,245 (17.8x) |
| todo-post-1000 | 12 | 29,966 (2,497x) | **12,840** (1,070x) |
| reach-200 | 6,051 | 250,995 (41.5x) | 252,634 (41.8x) |
| report-300x1500 | 22,700 | 770,271 (33.9x) | 671,506 (29.6x) |
| geometric mean | | 47.4x | **39.5x** |

What is left: a changed relation still costs O(its facts) (entries are sorted lists; that
is most of todo-post-1000), and a dirty stratum is re-run over all its facts (on Friendzi
an `open` re-runs 54 of 106 strata over every lobby; `runtime/bench/incrprobe.ml` lists
the costly ones). The server still turns the next state into a list for key checks,
storage and sharing. Timings were taken with other work running on the machine.

## A large program: Friendzi

Friendzi (`friendzi-ol/friendzi.ol`, about 1,000 lines: 106 strata, 246 rules, 56
`next` rules) under `runtime/bench/fzprof.ml` (`FZ_NOSHARE=1 fzprof friendzi.ol L 8 2`:
L lobbies of 8 players, sharing off so only the tick is timed). Tick ms per event,
median of 3 runs alternating old and new binaries, one pinned core, through `benchq`:

| lobbies (state facts) | report, before | report, after | clock, before | clock, after | all events, mean |
|---|---|---|---|---|---|
| 10 (691) | 6.45 | **0.73** | 6.42 | **0.65** | 3.54 → 0.48 |
| 25 (1,729) | 28.4 | **1.92** | 29.2 | **2.05** | 14.5 → 1.18 |
| 50 (3,460) | 101.2 | **3.83** | 99.8 | **4.11** | 49.8 → 2.27 |

The tick was super-linear in the state: every stratum rebuilt its join index from
the whole database, a negated literal scanned the whole database for every
environment (`next secret(l,p,s) :- secret(l,p,s), not out(l,p)` was
O(|secret| x |db|)), and a positive literal with nothing bound scanned the whole
database. Now (all proved, `tick_eq` in Safety.v ties the new `tick` to the
reference one):

| change | proof |
|---|---|
| negated literals and unbound positive literals look up their relation's facts (or, with a bound first argument, the first-key index) instead of scanning the database | `cands_sound`, `cands_complete`, `cands_exists`, `eval_body_ix_iff`, `sols_iff`, `sols_c_iff` |
| indexes are relation maps (verified AVL maps from relation to facts), with first-key indexes built only for relations some rule looks up by first argument | `build_kindex_spec`, `build_rmap_ok`, `rm_index_ok`, `rm_first_spec`, `rm_ix_ok`, `build_index_ok` |
| strata that read none of their own relations run against one relation map of the whole database, kept up to date with each stratum's new facts; the new facts are merged into the database once, after the last stratum (recursive strata still use `saturate`) | `run_strata_p_spec`, `strata_m_spec`, `rm_add_ok`, `flat_out_iff`, `saturate_ref_grow` |
| the next state from the final relation map, rules ordered by head relation so merges mostly prepend; copy rules take their relation's slice | `next_state_m_eq`, `fast_out_iff` |
| `lower`/`upper` work on the character's bits instead of converting through `nat` | `low_char_eq`, `up_char_eq` (Expr.v) |

The suite is unchanged within noise (todo-post-1000 is faster, 46 → 30 µs, since the
next state's copy rule now takes the relation's slice). At 50 lobbies the tick is
now about linear in the state; what remains: building the next state (`next_state_m`,
about a quarter of the tick, mostly copy-like rules such as the one above, which
re-derive every state fact), building first-key indexes for the relations read by
first argument (about a fifth), rule evaluation, and GC (a third of all samples).
Timings were taken with other work running on the machine.
### Clock ticks

Time enters a program only as input facts: `tick(rid)` on every event and `clock(rid)`
once a second (`Platform.inputs_of`); `now`, deadlines and timers are ordinary rules
and comparisons over them (`eventually ... on clock` is checked statically, `Live.v`,
and does nothing at run time). So a clock tick re-runs the strata that read `clock`
(on Friendzi `due(l) :- clock(t), stage(l, _, _, e), e > 0, t >= e`, `expired`,
`closed`) and those reading `now`, and further strata only if their facts change.
`fzprof` shows where each clock event goes (`FZ_EVENTS=clock`, and `FZ_STRATA=clock`
for the strata and next step, `FZ_NEXT_V=1` per next relation).

On Friendzi (8 clock events per run) the mean clock event is dominated by one event
per round in which every lobby's results timer runs out at once, because the
benchmark starts all lobbies together: at 50 lobbies it changes 1,132 state facts and
its commit (sharing) takes about 28 ms, 85% of all clock commit time. The other
clock events change nothing. Their cost, before the two changes below, was mostly
work over the whole state, not over what was due: listing the next state from the
`pstate` (a full sort, about 1 ms at 100 lobbies) and sharing (about 2.5 ms at 100
lobbies, for no change). The strata that read time are cheap: `due` scans one `stage`
fact per lobby, about 15 µs at 100 lobbies.

Two proved changes: `Incr.rm_facts` lists a relation map in key order, already
sorted (`rm_facts_in`), and `IncrState.ist_tick` takes the next state as the old one
with the tick's delta applied (`apply_delta_spec`), which walks the state only up to
its last changed fact and costs nothing when nothing changed. Tick ms of a clock event
that changes nothing, median of 3 alternating runs (`fzprof friendzi.ol L 8 2`,
`FZ_INCR=1`, sharing on), main 5a6d96d → this branch:

| lobbies | no-op clock tick | its commit (sharing) | report tick | clock event, mean of 8 (tick + commit) |
|---|---|---|---|---|
| 10 | 0.32 → **0.14** | 0.34 → 0.24 | 0.35 → 0.18 | 1.57 → 0.90 |
| 25 | 0.39 → **0.14** | 0.55 → 0.55 | 0.45 → 0.23 | 2.54 → 2.22 |
| 50 | 0.63 → **0.16** | 1.13 → 1.12 | 0.76 → 0.31 | 6.32 → 5.71 |
| 100 | 1.69 → **0.32** | 2.99 → 2.54 | 2.38 → 0.69 | 19.3 → 18.5 |

What remains O(lobbies) in a clock event: sharing (an O(state) scan per shared
relation even when nothing changed, and O(connections × changes) when much changes:
each connection filters the whole diff); in the tick, a few tens of µs at 100 lobbies:
the `due` scan, and next rules whose keep rule has a positive literal (`next setup(..)
:- setup(..), lobby(..), not closing(l)` checks every lobby's fact on every tick). An
ordered index on deadlines would make `due` O(due lobbies), but saves about 0.15 µs
per lobby per second. Timings were taken with other work running on the machine.

## Ticks in parallel

`bench/par.sh` serves `app.ol` over HTTP and loads it with 16 closed-loop clients
(`runtime/bench/parload.ml`; a client sends its next request when the last is
answered), in Docker on 8 pinned CPUs: the server on 4, the clients on the other 4,
4 seconds per run, queued through `benchq`. `--workers 1` is the serial runtime.
Requests per second, median of 3 runs:

| load | workers 1 | workers 2 | workers 4 |
|---|---|---|---|
| GET, 100 todos | 7,313 | 8,504 | **10,369** (1.4x) |
| GET, 1000 todos | 766 | 1,208 | **1,394** (1.8x) |
| 10% POST, 1000 todos, SQLite | 482 | 562 | 578 (1.2x) |
| 10% POST, 1000 todos, in memory | 713 | 899 | **1,087** (1.5x) |
| 10% POST, 100 todos, SQLite | 876 | 913 | 909 |

Reads scale until the main domain's share (sockets, logging, committing in order)
and OCaml 5's stop-the-world minor collections take over: `runtime/bench/parcpu.ml`,
the same GET ticks with no I/O at all, does about 1,400, 2,300 and 3,300 ticks per
second on 1, 2 and 4 domains. Writes serialize, and with SQLite a fully synced commit
takes about 10 ms in a container. With one transaction per tick that bounded every
mixed load; ticks that wait together now share one commit (group commit, up to 64
ticks; `OL_GROUP_COMMIT=0` turns it off). Same build, `bench/par.sh 100 "1 4" "10 50"`,
SQLite, two runs each (requests per second, p50 latency):

| load | workers | one commit per tick | group commit |
|---|---|---|---|
| 10% POST | 1 | 894, 917 (15.5 ms) | 1,145, 1,161 (13.6 ms) |
| 10% POST | 4 | 961, 973 (15.1 ms) | 1,367, 1,327 (11.9 ms) |
| 50% POST | 1 | 220, 233 (71 ms) | 742, 770 (21 ms) |
| 50% POST | 4 | 221, 227 (71 ms) | 711, 678 (22 ms) |

Timings were taken with other work running on the machine.

`bench/par_rooms.sh` does the same for writes to partitioned state: `rooms.ol` over
WebSockets, each message adding a note to the sender's room (`partition ... by
room`), 16 connections, in memory. Messages per second, median of 3 runs:

| rooms | workers 1 | workers 2 | workers 4 | not partitioned, workers 4 |
|---|---|---|---|---|
| 16 rooms, one connection each | 426 | 565 | **738** (1.7x) | 402 |
| 1 room for all 16 | 10,698 | | 7,776 (0.7x) | 6,442 |

With 16 rooms about half of the committed ticks were brought up to date on the room
another tick of their batch had changed, and none had to run again; without the
partition declaration every write ends its batch, and the ticks after it run again
(about 4,000 of them in a run). When every message goes to one room, parallel ticks
only add work: each is run again on that room; the runtime then takes fewer ticks per
batch (0.7x to 0.8x of serial in later runs, against 0.6x to 0.7x with full batches). With SQLite, 16 rooms give 87
messages per second serially and 98 with 4 workers: the synced commit of every write
dominates.

`bench/par_hrooms.sh` is the same over HTTP (`http_rooms.ol`: the reply to `GET
/r/ROOM` reads one room, though a response has no column for it), 16 clients each
reading its own room, 20% of requests adding a note, in memory: 2,950 requests per
second serially, 3,047 with 4 workers, and 2,506 with 4 workers without the
partition declaration. Its ticks are cheap, so the main domain's share (sockets,
logging, committing) bounds it; partitions only keep the writes from making the
other requests run again.

`runtime/bench/parcheck.ml FILE RUNS EVENTS` runs random messages through any
WebSocket program both ways and compares every output and the final state.

Timings were taken with other work running on the machine (another session was
building and testing); repeats of the same run differ by up to 30%.
