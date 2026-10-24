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

Proofs for these changes: `show_int_eq` and `escape_eq` (Expr.v); `build_index_spec`,
`sat_loop_eq`, `sat_split_eq`, `saturate_eq`, `filter_rel_eq`, `norm_spec` (Safety.v).
The trusted pieces are listed in LANGUAGE.md ("What is trusted").

## Where the remaining gap is

Each tick still re-derives everything from scratch over immutable sorted lists: it
rebuilds the next state even when one todo changed, and scans relations linearly. A
profile of the remaining time shows no single hotspot: comparisons, allocation and GC,
and per-row expression work (an experiment compiling expressions to closures gained
nothing). Closing most of the rest needs *incremental* evaluation
(keep indexed state between ticks and process only what changed), which can also be
proved against the existing declarative semantics.
