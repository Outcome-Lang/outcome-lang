# Implementation and proof map

OL's implementation has three layers: an OCaml surface compiler, executable
Rocq definitions and proofs extracted to OCaml, and host adapters that turn
events into facts and perform effects. The [language reference](language.md)
defines accepted source syntax. This document describes the implementation;
it does not introduce a second core-language notation for users to copy.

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
function accepts, `theories/GirWasmEndToEnd.v` proves that a normally returning
`load` on the image of a state leaves an instance that holds the state
(`wasm_load_sound`, from a fresh instance by `wasm_fresh`), and that a normally
returning `step` on such an instance, called on the image of a tick's inputs,
leaves an instance that holds `tick`'s next state and rows that decode to
`tick`'s outputs and to the facts the state gained and lost
(`wasm_step_sound`; `wasm_run_sound` for any number of ticks, `wasm_step_gst`
for the server's carried state). `extraction/WasmBackendAssumptions.v` prints
the statements and `Print Assumptions` in every build. The theorems say
nothing about a call that traps or does not return, and the profile refuses
what it cannot prove: a state relation with a pure copy rule
(`next R(x) :- R(x)`, which the generator compiles to an in-place insertion
whose step proof is open), an output or state column that is not an integer,
string, boolean or unit, and a primitive instance the proved library lacks
(today most often a `collect` view whose elements hold a string or a nested
tuple: its rows are sorted and merged by a comparison proved only for lists of
integers, booleans and pairs of them). Of the 29 programs
`runtime/bench/wasmcover.exe` was run on (the suite, `bench/apps`, the example
corpus, Friendzi) the profile accepts six. Refused programs run on the
evaluator.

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
