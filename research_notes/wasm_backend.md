# A proved WebAssembly backend for GIR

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
- `theories/WasmSub.v` (c841f94, merged a2f5c14): the subset and its big-step
  semantics; `exec_mono`/`invoke_mono` (fuel monotonicity). Frozen except for
  bug fixes from the differential test.
- `theories/GirWasm.v`, first part: GIR types `gty`, the layout, the
  representation relation, the arena, the allocator (function 0), and the
  primitives' interface (`prim_lib`, `inst_ok`). Nothing proved about them yet.

### Types (how GIR gets them)
GIR is untyped, and the layout depends on the type, so `compile` synthesizes a
`gty` for every expression bottom-up and refuses the program when it cannot.
What has no type of its own gets the least one, with `YBot` where it says
nothing: `XNil : YL YBot`, `XInl a : YSum ta YBot`, `XBail : YBot`. `YBot` holds
no value, so a value of a type also has every type above it (`join`), with the
same representation. Branches join; loop accumulators (`XFoldR`/`XRange`/
`XWhile`) take the join of the initial type and the body's, iterated a few
times by an untrusted type pass (`syn`). `compile` checks the result itself and
refuses if the body's type is not below the accumulator's. GirGen's output
needs no change for this (its `XFoldR .. XNil (XCons ..)` and `XWith [XNil] ..`
forms type through the join). There is no separate trusted checker: the
simulation theorem states the representation at the synthesized type, and the
representation implies the typing.

`YRaw tys` is the type of a fact's boxed arguments at the boundary
(`GL (map GRaw vs)` whose `row_enc tys` succeeds). It is laid out as the
native row it encodes to, so `PRowEnc`/`PRowDec` are no-ops at run time.

### Layout
| type | flat (stack, locals, params, results) | inline in memory (`msize`) |
|---|---|---|
| `YU`, `YBot` | nothing | 0 |
| `YB` | i32 0/1 | i32, 4 |
| `YI` | i64 | i64, 8 |
| `YS` | i32 ptr, i32 len | ptr, len: 8 |
| `YT ts`, `YRaw tys` | i32 ptr to the record | fields inline, in order, no padding |
| `YSum a b` | i32 ptr to a sum block {i32 tag (0 inl, 1 inr), payload inline at +4} | the ptr, 4 |
| `YL t` | i32 ptr to a cell {i32 next (0 = end), element inline at +4}, 0 for nil | the ptr, 4 |
| `YA t` | i32 ptr, i32 count; elements inline, `msize t` apart | ptr, count: 8 |
| `YRef t` | i32 ptr to the header at `tab_hdr loc` = 8 + 12·loc: {ptr, count, cap} | the ptr, 4 |

Integers are little-endian two's complement. Strings, cells, records and sum
blocks are never written after they are made. Memory: [0,8) unused (0 is no
cell); [8, 8+12·nt) carried table headers; static data (string constants);
then the arena, a bump allocator whose top is global 0 (`hp`, i32, exported).
Everything a tick makes lives in the arena; the host resets `hp` between ticks.

### Calling convention for primitives (for the prims piece)
- Function 0 is `alloc (n : i32) -> i32` (`GirWasm.alloc`). It returns the old
  `hp` and raises `hp` by `n`, growing memory as needed. It traps when the new
  top would reach 2^32 or the memory cannot grow. It does not align.
- The library's own functions `pl_funcs L` sit at indices 1, 2, ...
  Instances may call them and `alloc` by those indices.
- `pl_inst L p ats = Some (rt, f)` gives primitive `p` on argument types `ats`:
  its result type and its function. The parameters are the arguments' flat
  values in order (`flat_map flat ats`), and the results are `flat rt`.
  `None` means not supported, and then the compiler refuses the program.
- The obligation is `inst_ok alloc L p ats rt f`, quantified over every module
  whose functions start with `alloc :: pl_funcs L`. The arguments are laid out
  (`rflats`) below the arena top `hp`, with `arena g m hp`. Then:
  - A normal return gives `prim_sem p args = Some v`, laid out at `rt` (`rflat`
    of the results in order) below the new top `hp' >= hp`.
  - Every byte below the old `hp` is kept (`same_below`).
  - It does not run out of fuel when `prim_sem` has a value.
  - A trap is allowed and means a bail.
- Inline in the compiler, not through the library:
  - `PUn ONot`/`ONeg`.
  - `PBin` `OAdd`/`OSub`/`OMul`/`ODiv`/`OMod`/`OLt`/`OLe`/`OAnd`/`OOr`, and
    `OEq` on `YI`/`YB`.
  - `PArith`, and `PRowEnc`/`PRowDec` (no-ops).
  Everything else goes to the library: `OEq` on other types, string
  operators, `PCmp`, sorts, merges, searches, `PArr`/`PToList`/`PLen`/`PGet`,
  `PInsRows`, `PTabEq`.
- Not yet covered by `inst_ok`: `PInsRows` writes carried tables in place,
  below `hp`. Its spec will get a frame over the tables region when the
  carried-state forms are done.

### Refused by `compile`
To be completed with the compiler. So far: constants holding `GRaw`, `GRef` or
`GA`; any expression without a type (a list mixing element types, `XProj` of a
non-tuple, ...); any primitive the library has no instance for.
