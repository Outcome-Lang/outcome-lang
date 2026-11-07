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

## Validation and primitives piece: status

Branch `wasm-agree` (worktree `../outcome-lang-wasm-agree`).

- 2026-11-07: scope changed from a WasmCert agreement proof to differential
  validation plus primitives; nothing of WasmCert remains on the branch.
- Encoder `theories/WasmSubEncode.v` (trusted, table-driven: LEB128, opcode
  tables, natural alignment; `None` for offsets or data offsets >= 2^32,
  memory limits > 65536 pages, `i32.load32`/`i32.store32`). Standalone
  extraction `extraction/ExtractWasmSub.v` -> `runtime/wasmsub/wasmsub_core.ml`.
- `runtime/test/wasmsub_agrees.ml` (in `dune test`): random typed programs;
  engine = external batch runner (`WASMSUB_ENGINE`, default
  `runtime/test/wasmsub_engine.py` when the `wasmtime` Python package is
  importable; to be switched to runtime/wasmrt's bindings when they land);
  `wasm-tools validate` when on PATH; each part skipped with a notice when its
  tool is missing.
- 15,000 random programs (3 seeds x 5,000) agree with wasmtime 37 and pass
  `wasm-tools validate`; deliberate mutations of the semantics (shr_s, load
  sign extension) and of the encoder (extend_s opcode) are each caught.
  Corner raised: memory.grow may fail in a real engine at any time; WasmSub
  stays deterministic and no theorem may depend on a grow succeeding.
- `theories/WasmPrims.v`: `f_strcmp` (byte loop), `strcmp_call`/`strcmp_str`:
  calling it on two strings in memory returns `Order.str_cmp` as -1/0/1;
  Print Assumptions closed. Convention used: `(ptr, len)` i32 pairs,
  `bytes_at m p bs` (in bounds, ending below 2^32).
