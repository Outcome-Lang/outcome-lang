# Implementation and proof map

OL's implementation has three layers: an OCaml surface compiler, executable
Rocq definitions and proofs extracted to OCaml, and host adapters that turn
events into facts and perform effects. The [language reference](language.md) defines accepted source syntax.
Visual companions [OL proof stack](proof-stack.html) and [OL runtime paths](runtime-paths.html)
show how the Rocq layers and execution engines fit together.
This document describes the implementation; it does not introduce a second
core-language notation for users to copy.

## Compilation and a tick

`runtime/lang/lexer.ml` and `parser.ml` produce the surface AST. `elab.ml`
resolves modules, types and names; expands routes, mutations and pages;
chooses strata; and asks the extracted checkers to validate the result.
`runtime/bin/ol.ml` exposes compilation, proof reports and host commands.

A core program has declarations and rules. An expression evaluates in an
environment; a rule joins facts, binds expressions and tests guards. The
current-tick rules reach a stratified fixpoint. Output facts are read from
that result, and next-state rules produce the state carried to the next tick.
Source order is not execution order. Negation and aggregation depend on earlier
strata; recursive rules are restricted so their value universe stays finite.

The mathematical evaluator takes fuel and can return failure when it is
insufficient. The termination theorem establishes that a checked program has
sufficient fuel; it does not mean every arbitrary host fuel limit succeeds.
The host handles input validation, resource limits, commit and external effects.

## Definitions and theorems

Paths below are repository-relative. `_CoqProject` is the complete build list.

| Sources | Responsibility and representative result |
| --- | --- |
| `theories/Types.v`, `Order.v`, `Expr.v` | Values, canonical ordering, expression typing and evaluation; `eval_sound` |
| `theories/Rules.v`, `Safety.v` | Programs, executable well-formedness checker and ticks; `tick_sound` |
| `theories/Semantics.v`, `Termination.v` | Least-model semantics and finite saturation; `tick_correct`, `tick_terminates` |
| `theories/Outcomes.v`, `Props.v`, `Surface.v` | Outcome monitors, property proofs and the translation of surface properties |
| `theories/Static.v`, `Answers.v`, `Temporal.v`, `Live.v` | Keys, coverage, across-tick properties and deadline certificates |
| `theories/Keep.v` | Retention reasoning for keyed state mutations |
| `theories/Cold.v` | Cold relations: a tick on the facts in memory is the tick of the whole state when everything it could have read was loaded (`cold_ok`, `demands`, `cold_tick`, `cold_store`) |
| `theories/ColdOrder.v` | A rule that reads a cold relation before what gives its key or index is reordered; the reordered program has the same ticks (`cold_rule`, `tick_cold_order`) |
| `theories/Platform.v`, `Protocol.v`, `Json.v`, `Flow.v` | Input contracts, typed messages, JSON replies and outbound dependencies |
| `theories/Codec.v` | The byte format of the runtime's files and worker messages, its total decoder and typed conversions; `cd_roundtrip`, `prog_cd`, `db_cd` |
| `theories/Replica.v`, `Parallel.v`, `Partition.v`, `PLocal.v`, `Commutation.v` | Shared-state copies, serial-equivalent scheduling and locality |
| `theories/Cache.v`, `Plan.v`, `Incr*.v`, `Carried.v`, `Ivm*.v`, `Grid*.v` | Proof caching, evaluation plans, carried state, incremental maintenance and range access |
| `theories/Bound.v`, `Cost*.v`, `TickLimit.v`, `DbSize.v` | Symbolic resource bounds and checked host limits |
| `theories/Gir*.v` | Generated intermediate representation, optimizations and compiler proofs |
| `theories/Wasm*.v` | WebAssembly subset, codec, memory model and primitive proofs |
| `theories/Delegation*.v`, `Coordination*.v` | Delegated authority, quotas, protocol, journal and indexed coordinator |

The [server](../tests/rocq/ServerProof.v) and
[proxy](../tests/rocq/ProxyProof.v) proofs are concrete core examples. Their
theorems have explicit input/state premises. The proxy result establishes
prior forwarding for responses; it does not establish arbitrary upstream
availability or exactly-once delivery across a whole run.

## Extraction and trust

[Extract.v](../extraction/Extract.v) generates `runtime/core/oc_core.ml` and
its interface. Separate extraction entry points generate the delegation and
Wasm-subset libraries. Runtime realization overrides, native libraries,
code printers, codecs and hosts each have their own trust boundary; the full
table is in [What is trusted](language.md#what-is-trusted).

The checkers validate the compiler's generated core. This establishes properties
of that translation; it does not prove the entire parser and desugaring pipeline
implements the user's intended meaning. `ol check --show-core` exposes the
translation, and agreement tests cover surface semantics and optimized paths.

Native generated evaluation is opt-in. The Wasm backend is opt-in too
(`OL_GEN_KIND=w`) and has two profiles.

The proved profile (`OL_WASM_LIB=proved`, no fusion) compiles with
`GirWasmEntry.wasm_compile`: the in-place generator's step, load and dump
programs and `GirWasm.compile_carried` at the proved primitive library
`WasmLib.proved_lib_st`, with no rewrite in between. For every program that
function accepts, `theories/GirWasmEndToEnd.v` and `theories/GirWasmEndToEndReclaim.v`
prove that a normally returning `load` on the image of a state leaves an instance
that holds the state (`wasm_load_sound_r`), that a normally returning `step`
leaves an instance that holds `tick`'s next state and rows decoding to `tick`'s
outputs and state deltas (`wasm_step_sound_r`), and that arbitrary sequences of
`step` and `reclaim` calls agree tick-by-tick with `tick` (`wasm_run_sound_r`).
`theories/CarriedArtifactSound.v` composes `wasm_compile_st_r` (`genh_st_checked`) with
`GirWasmExport` (`"ctop"`) and `ArtifactTranslation` to certify cross-tick
carried artifacts (`ol gen wasm`, profile `ol-carried-proved-v1`).
`extraction/CoreAssumptions.v`, `extraction/ArtifactAssumptions.v`,
`extraction/WasmBackendAssumptions.v`, and `extraction/DelegationAssumptions.v`
audit all key theorems and are enforced axiom-free in CI via
`scripts/check-assumptions.py`. The theorems say nothing about a call that traps
or does not return, and the proved profile refuses what it cannot prove (e.g.,
structured non-flat state columns or primitives outside `proved_lib_st`).
Outside a sandbox, refused programs fall back to the verified evaluator.

The default profile is not covered by those theorems. It uses
`WasmLib.mixed_lib`, which falls back to unproved benchmark primitives where
no proved instance exists, the fusion rewrites with their unproved primitive
instances when `OL_WASM_FUSE` asks for them, the retain rewrite, and an OCaml
adapter for rows with structured columns. The default running backend
therefore has no blanket end-to-end proof.

Trusted in both profiles: the binary encoder (`WasmSubEncode.encode`),
Wasmtime agreeing with the `WasmSub` semantics the proofs use, and the host
glue (`runtime/wasmrt`: writing the input image, setting the arena top,
calling the exports in order, decoding the result, discarding the instance's
tables after a trap). `OL_GEN=check` compares generated ticks with the
reference evaluator.
The headless host additionally compares next state and outputs before effects;
its specialization passes and external effects remain trusted/tested.

Deadline liveness assumes a committed trigger tick reaches the deadline.
The OS clock and scheduling of that tick are host responsibilities. Similarly,
storage durability, networking and external process behavior are outside the
pure tick proofs. A theorem's hypotheses and its `Print Assumptions` output
are the authority for what it establishes.

## Working on the implementation

Use the [development commands](development.md) for proofs, extraction, runtime,
browser and editor checks. Add `.v` sources to `_CoqProject`, exercise changed
semantics against the reference evaluator, and update current docs when the
accepted language or host contract changes. Prior designs and one-off audits
are retained under [archive/](archive/) as historical records.
