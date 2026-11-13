# Incremental evaluation in the Wasm backend (experiment, unproved)

2026-11-13. Everything here is in the tested OCaml layer over the extracted
compiler (`runtime/wasmrt/structured_codegen.ml`, `delta_plan.ml`). None of it
is proved, and none of it runs unless its switch is set. The proved flat
entry points are unchanged, with one exception noted at the end.

The workload was the OL HTML renderer (branch `codex/renderer-nativegen`)
replaying recorded input ticks; `runtime/olrwasm/olr_wasm_bench.ml` is the
driver (`export`, `wasm`, `native`, `check`, `defs`, `prof` modes). `check`
compares every tick's outputs and carried state with the reference evaluator.

## Switches

| Switch | Effect |
|---|---|
| `OL_WASM_OUTLINE=1` | Use the outlining (structured) codegen for flat-boundary programs too. Without it a program of the renderer's size does not finish compiling. |
| `OL_WASM_MEMO=1` | Each definition of the carried step keeps its last arguments and result. Unchanged arguments reuse the result; a recomputed but equal result keeps its old pointers, so readers downstream still hit. |
| `OL_WASM_NARROW=1` | Join ranges are narrowed by the later key columns, not only the first. |
| `OL_WASM_COMPACT=2` | Each result owns one block (deep copy), with power-of-two free lists; a superseded block is freed one step later. `1` is an earlier compact-in-place mode. |
| `OL_WASM_HOIST=0` | Turn off moving the step's result-tuple components into memoized definitions. |
| `OL_WASM_DELTA=1` | Keyed re-evaluation (needs NARROW and COMPACT=2). See below. `OL_WASM_DELTA_KMAX` (default 32, measured with 512) bounds the changed keys tracked per relation; `OL_WASM_DELTA_FK=0` and `OL_WASM_DELTA_SPLICE=0` turn parts off. |
| `OL_WASM_CHAIN=n` | With DELTA: a spliced result gets a new row array and keeps pointing into its old string storage, held in a chain of at most n blocks (default 8, 0 off). |
| `OL_WASM_BCACHE=0` | Turn off the per-site range cache and paired search (on by default with MEMO). |
| `OL_WASM_MEMO_PROF=1` | Profiling build: per-definition counters and a "stop before definition N" word. |

The host must not reclaim between steps (`OL_WASM_RECLAIM` set high): a
reclaim reloads the state and starts a new memo epoch.

## Keyed re-evaluation

`Delta_plan.plan` recognises a relation's definition when every rule body
reads other tables only through ranges selected by the driver row's first two
columns (its key), or by a foreign key taken from such rows, never inspects
the accumulator, and uses loop indices only to fetch rows. Each relation read
that way records, below its memo slot, the keys of the rows that changed in
the current step. A reader whose only changed inputs are keyed ones evaluates
itself for the union of their changed keys, against the old tables and
against the new ones. Equal partial results mean its result is unchanged.
Otherwise, when every derived row carries the driver key, the changed rows
are spliced into the old result.

## The search cache

A lookup first finds the range of its first key column by two binary
searches. With keys like `(kind: str, key: int)` that is tens of string
comparisons per lookup for a column with a handful of values. Each lookup
site has a cell holding the range it found last. The cell is used only after
checking against the table that it is exactly the range of the key now asked
for (the rows at both ends hold the key, the rows just outside do not), so a
stale cell is never trusted. One call returns both ends of the range.

The extracted compiler generates the same two first-column searches, so a
string-first key costs the proved path the same way.

## Measurements

Renderer with row windowing, a 305-tick terminol trace of a page with 300
projects, medians of 3 rounds on 2 cores, taken under some load.

| | Memo only | + keyed | + chain, search cache | Generated native |
|---|---|---|---|---|
| Whole trace | 4,533 ms | 2,076 ms | 1,458 ms | 2,792 ms |
| Median tick | 10.4 ms | 2.0 ms | 1.4 ms | 0.6 ms |
| First tick | 180 ms | 186 ms | 137 ms | 209 ms |
| Wasm memory | 138 MB | 141 MB | 164 MB | |

All 305 ticks of the final configuration match the reference evaluator, as do
two shorter traces. Compiling the renderer takes about 120 s and 5 GB.

## The renderer on this branch

`runtime/olr` now holds the renderer (with row windowing), built by this
tree's `ol build` (strict). Eight divisions that the checker could not show
to have a nonzero divisor were rewritten as `div0`/`mod0`, which give what
`/` and `%` give for 0. Replaying the same 305-tick trace with the switches
above (2 cores, medians of 3 rounds):

| | Incremental evaluator | Wasm, all switches |
|---|---|---|
| Whole trace | 13,374 ms | 1,376 ms |
| Median tick | 28.7 ms | 1.3 ms |
| First tick | 563 ms | 134 ms |

Every tick of the Wasm run matches the full reference tick
(`olr_wasm_bench check`), and `olr_checks` passes. The trace itself is not
in the repository.

## Not done

- Nothing is proved. `Delta_plan`'s conditions are the statement a proof
  would need: outside the changed keys, a term's rows are the same before
  and after.
- Aggregates and selections on a constant key have no keyed form.
- A host reclaim drops the memo; there is no policy that keeps it.

## One change outside the switches

`config/compiler_rewrite.ml` makes a variable of the empty type (`YBot`)
compile to `unreachable` in the generated codegen. Before, it compiled to no
instructions, which is invalid Wasm inside an `if` branch; the module was
rejected. The extracted compiler has the same variable case.
