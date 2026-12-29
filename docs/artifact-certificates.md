# Independently verified WASM artifacts

`ol gen wasm app.ol app.wasm` writes `app.wasm` and `app.wasm.olcert`.
Every certified artifact uses the **cross-tick carried-state** profile
(`ol-carried-proved-v1`, with `load`, `step`, `dump`, `reclaim`, and `"ctop"`
exports) and can be executed directly across arbitrary ticks in Wasmtime via
`ol run app.ol --sandbox --strict --cert app.wasm`.

The certificate carries the normalized core program, initial state, properties,
next-state properties, input premises, state and derived keys, answers, liveness
certificates, refutation trees for successful proof obligations, and a derivation
of the compiler equations from that core to the complete WASM module. Compilation
refuses to issue a certificate for a declared outcome that remains unproved.

Verify without the OL source, imported files, source compiler, proof cache or
Wasmtime:

```sh
ol verify app.wasm
# Small standalone verifier executable; links neither the source compiler nor Wasmtime:
olverify app.wasm
```

Both commands default to `app.wasm.olcert`. `--cert FILE` selects another
certificate. No paths inside a certificate are followed. The verification
result prints the artifact SHA-256 and a program/contract SHA-256. A deployment
that has approved a particular program and its claims can pin the latter:

```sh
olverify app.wasm --expect-contract APPROVED_SHA256
```

The pin must come from the platform's approved deployment record, not from the
same untrusted upload. Without it, verification accepts any program whose
carried claims check; it does not identify an author or authenticate a tenant.
In particular, an uploader can delete a declared claim and ask for a weaker
contract. An existing deployment's contract pin prevents that substitution.

The result counts the claims; it does not say what they are. `--show-contract`
prints them: the relations, what is assumed of the inputs, what is proved from
that, the limits, the initial state and the rules. Read it before you pin a
contract. Everything proved rests on the input premises, and a host has to
refuse any input that breaks them. A certificate whose premises about an input
contradict each other gets a `WARNING`: no such input can ever be accepted, so
what is proved about a tick with one is true of nothing. (The warning comes from
the verified checker, within a small budget: no warning is no promise that the
premises make sense.)

## What verification establishes

The certificate is untrusted evidence, with no private client signing key.
Verification decodes bounded, typed data, checks the local checker/backend
identity, hashes the supplied WASM, runs the extracted core checkers using
supplied refutation trees instead of case-split search, checks the compiler
derivation, and matches the certified module against the **entire file** without
emitting a second binary.
Changing instructions, data, functions, imports, exports, start behavior or even
adding an inert custom section fails. Recomputing the uploaded hash does not
help: the bytes must still equal the output for the checked core.

Certificates target one fixed profile:

- **`ol-carried-proved-v1`**: cross-tick carried-state module via `genh_st_checked` + `compile_carried` at `proved_lib_st` + in-module `add_reclaim` + the host's `"ctop"` export (global 1), no experimental rewrites, no host imports, 100,000 evaluator rounds, and flat-column state relations. Accepted directly by `ol run --sandbox --strict --cert FILE.wasm` without recompiling Wasm.

In this profile, `OL_WASM_LIB`, `OL_WASM_VARIANT` and experimental fusion/skip settings have no effect. Programs needing primitives outside `proved_lib_st` fail explicitly. Runtime benchmark modes remain available through the existing runtime interfaces.

The identity hashes the extracted core, the relevant serialization and verifier
code, generated equation rules and codecs, and the fixed profile. It is
independent of paths and executable format;
CRLF/LF checkout differences are normalized. A mismatched identity fails closed.

The refutation evidence introduced in version 2 removes repeated **refutation
search**. The client searches and
records successful inference trees; `Props.refutation_ok` checks them, and
`refutation_ok_sound` proves that an accepted tree establishes contradiction
under the actual typed hypotheses. No client key or cached Boolean is trusted.
Failed search branches are absent. Evidence uses deterministic call ordinals
and flat numeric tree tags, with no runtime-object serialization. An ordinal
only selects a candidate: the checker validates it on the actual obligation.
Missing or invalid evidence fails closed; the verifier never falls back to
`refute_go`. Duplicate entries, unused entries, and legacy v1/v2/v3 envelopes are
rejected. Ordinary compilation outside certificate scopes retains its existing
search and diagnostics.

## Compiler derivations (version 4)

The producer carries a bottom-up derivation for core-expression and rule
lowering, and for GIR-expression lowering with its complete type environment,
local allocation state, data and primitive instances. The format is a canonical
acyclic graph of typed data, plus an ordered list of equations and GIR/module
root references. Sharing keeps repeated environments and code fragments from
being duplicated on the wire. Consecutive nodes with the same constructor
write its tag once per group. The verifier counts each entry as a node and
checks its references, constructor arity and expanded weight individually.

Each equation is checked using previously validated child results indexed by
their **complete typed arguments**. Structural equality and table lookup are
proved in Rocq and extracted with the checker. Transport DAG IDs and native
hashes are not equality evidence. A missing or forward dependency returns failure
and cannot certify a successful translation; the checker never compiles a
missing entry. Failed-result rows are rejected. Duplicate equations and unused
transport data are rejected. Redundant successful equations are permitted within
the bounds, but every one must independently pass the proved checker.
The root equations use the actual checked program, fixed fuel and proved
library. They bind it to the entire certified module, including otherwise
unreachable functions and data. The streaming matcher consumes each section and
function body exactly, rejecting additional code, sections and trailing bytes.

The verification path does not call `genh_st_checked`, `cg_expr`, `cg_rule`, `cexp0`,
`compile_carried` or `encode0`. Its generated core view makes the original recursive
compiler entry points and their callers unusable as functions. The original
whole-program backend is in a separate test library for byte-for-byte
differential checks. Binary emission is performed by the client producer.

This is **local equation checking**, not elimination of all compiler work.
The checker still evaluates templates and pure helpers, checks layout and
primitive construction, and assembles expected fragments from certified child
results. It also constructs proof obligations, normalizes terms and checks
arithmetic/congruence leaves. The format is not succinct, constant-time, or a
SNARK. On the nine small differential fixtures, 3.5–11.5 KB of WASM requires
roughly 94–535 KB of translation evidence. The extracted checker took about
6–61 ms versus 1–3 ms for the backend alone in the development container (excluding proof
text parsing and claim checking). These measurements show **no backend-only
speedup**. Larger apps may hit the explicit certificate limits.

### Proved acceptance and cross-tick soundness

For every certified artifact (`ol-carried-proved-v1`), `ArtifactTranslation.carried_artifact_translation_string_sound`,
`CarriedArtifactSound.carried_artifact_load_sound`, `CarriedArtifactSound.carried_artifact_cross_tick_sound`,
`CarriedArtifactSound.carried_artifact_declared_outputs`, and `CarriedArtifactSound.carried_artifact_flow_sound` prove that certificate acceptance + checked program claims imply:

1. The uploaded bytes equal the exact encoded module produced by `genh_st_checked`, `compile_carried proved_lib_st`, `add_reclaim`, and `add_export ("ctop", EGlobal 1)`.
2. Loading any valid initial state into the exact certified module establishes `holds`.
3. Every multi-tick execution of any sequence of `step` and `reclaim` calls on that certified module agrees tick-by-tick with `Rules.tick` (outputs, gained facts, lost facts), emits only declared `Output` relations, and preserves every declared `always` invariant, `always next` cross-tick provenance property, state/derived key, and `answers` obligation across the entire trace.
4. For every certified egress sink validated by `Flow.flow_check`, multi-tick decoded Wasm outputs depend only on the declared public input sources and literals (`Forall2 (sink_same s js)`).

All seven theorems in [ArtifactAssumptions.v](../extraction/ArtifactAssumptions.v) are closed under the global context (`Closed under the global context`, enforced in CI by `scripts/check-assumptions.py`): they
introduce no axioms or admitted obligations. They cover the code shipped in the
verifier through normal Rocq extraction, including structural equality, bounded
position normalization, successful-row validation, table lookup, the compiler
roots, and the complete byte matcher. This proves soundness; completeness of the
producer and global time/memory bounds are not proved. The compiler body equations are refreshed
by `scripts/compiler-equations.py`; the script is untrusted because Rocq checks
their correspondence and refinement against the original compiler. Repository
checks reject stale generated equations.

The relevant proof files are:

- [CompilerEquationsProof.v](../theories/CompilerEquationsProof.v) and
  [CompilerRootProof.v](../theories/CompilerRootProof.v): successful local and
  root equations refine the original compiler (`genh_st_checked`, `compile_carried`), including type iteration.
- [CompilerCertificate.v](../theories/CompilerCertificate.v): lookup and induction
  over accepted rows connect arbitrary submitted evidence to the reference carried module.
- [WasmCertificateBytes.v](../theories/WasmCertificateBytes.v): length-checked
  concatenation trees consume exactly the reference encoder's bytes. The matcher
  builds scalar chunks and concatenation nodes, without emitting a second flat
  binary; the submitted string is converted to a byte list by standard extraction.
- [ArtifactTranslation.v](../theories/ArtifactTranslation.v) and
  [CarriedArtifactSound.v](../theories/CarriedArtifactSound.v): the complete
  multi-tick acceptance and cross-tick semantic theorems.
  [ArtifactAssumptions.v](../extraction/ArtifactAssumptions.v) audits their assumptions during CI and proof builds.

The producer's OCaml AST adapter and the typed transport DAG decoder are outside
the semantic decision: even arbitrary well-typed rows, roots and modules must
pass the extracted checker. The native adapter remains responsible for resource
limits, selecting the fixed library/profile, and passing the actual checked
program and immutable uploaded bytes to that checker. Standard extraction,
existing extraction realizations, OCaml, the runtime and hardware remain trusted.

The theorem establishes exact equality with this repository's compiler and
encoder. It does not prove `WasmSubEncode.encode` correct against the external
WASM specification or add an end-to-end host-isolation theorem. Existing compiler
component proofs and their premises still apply; hosting obligations below are
unchanged. No proof search or recursive compilation is reintroduced on the server.

## Hosting contract

Successful verification certifies a **core tick artifact**, its proved
information-flow (`Flow.flow_check`) claims, its declared `to net` egress
manifest (bound into the contract digest), and (when budgeted) its recomputed
sandbox resource bounds. It does **not** certify external scripts, assets,
native plugins, source-policy compliance, or HTTP routing, and the host
(`olnet.py` / runtime) remains trusted to honor the declared egress URLs,
strip secrets from replies, and isolate instances. Existing sandbox admission
stays in force.

Use the opaque `Artifact_certificate.verified` value returned by the library.
Load `artifact verified`, the immutable bytes already checked, rather than
reopening a tenant-writable path. `program`, `initial`, `input_relations` and
`output_relations` expose the matching core and ABI. The certificate cannot
supply a native cache, a loader path, a callback or an OCaml object.

The generated code's correctness depends on its input premises. A host must:

- Validate every input batch with `inputs_ok` and every restored/carried state
  with `state_ok`, or establish the same premises through a trusted platform
  adapter. Merely printing those premises does not enforce them.
- Maintain per-instance isolation and bounded guest memory/execution, and check
  decoded guest memory before using it. Apply host capabilities and tenant
  authorization to any resulting effects.
- Perform separate resource admission. `prog_bounded` checks expression bounds;
  it does **not** transfer the reference evaluator's `CostCheck.sandbox_tick`
  theorem to WASM. Finite-fuel WASM can fail or trap. This certificate does not
  establish the sandbox's no-secret-dependent-rollback property for executing
  WASM directly. The existing [Wasm-only sandbox runtime](hosting-runtime.md)
  has two ways in: `ol run FILE --sandbox --strict --cert ARTIFACT.wasm` runs the
  certified bytes, after checking the certificate against the source and the
  sandbox's limits, and `--admitted` or `ol instances` run a module compiled from
  source at admission. Neither gets that property from the certificate.

After admission, a platform may sign its own receipt over the artifact and
contract hashes, current policy, runtime, limits, tenant and grant context.
That receipt is a separate platform operation; this change neither distributes
a signing secret to clients nor treats a client signature as proof of safety.

Accept raw WASM through an ordinary validating engine API only. Wasmtime's
serialized native cache and the admission manifest remain trusted
operator-only formats. They are never certificate payloads.

## Sandbox budgets, egress & information-flow (version 6)

`ol gen wasm app.ol app.wasm --sandbox --strict [LIMITS] [--memory-mib N] [--wasm-instr-limit N] [--allow-egress HOST] [--allow-secret NAME=HOST]`
adds a sandbox budget (`sandbox-http-2`) and any `to net` egress declarations +
`Flow.flow_check` proofs to the certificate: the limits it was issued for
(`--input-facts`, `--state-facts`, `--value-size`, `--int-max`), the program's
state limits (`limit r n.`), a checked bound on a tick's reference cost (`W`),
the checked `GirWasmBound` peak linear-memory footprint and Wasm instruction
budget, and a memory ceiling that must cover the checked peak footprint.
`--sandbox` requires `--strict`, refuses native `extern` ports, widgets, browser
clients, clock and socket events, any `to net` egress host not listed with
`--allow-egress`, any header secret not granted with `--allow-secret NAME=HOST`,
a tick bound above `--tick-limit`, a Wasm instruction budget above
`--wasm-instr-limit`, and (in a build with Wasmtime) a host module that does
not start within the memory ceiling.

```sh
ol verify app.wasm --sandbox --state-facts 256 --input-facts 64 --value-size 4096 \
  --int-max 9007199254740991 --tick-limit 1000000000000 --memory-limit-mib 128 \
  --wasm-instr-limit 10000000000 --allow-egress api.example.com \
  --allow-secret API_KEY=api.example.com --show-contract
```

Every `egress` declaration in a certificate is verified to name a declared
`Output` relation with a valid method/URL/headers and to have a verified
`Flow.flow_check` proof covering every column it emits (plus `_stop` for
streams). `--show-contract` prints either `egress: none (zero Wasm host imports;
no outbound network relations)` or every declared destination, its required
secrets, the proved `Flow.flow_check` dependencies, and the recomputed resource
bounds.

`--sandbox` makes the verifier require a budget and hold the artifact to **the
verifier's** limits and egress/secret allowlist (by default zero egress and zero
secrets are permitted); the certificate's own limits and bounds are untrusted
claims. Whether or not `--sandbox` is given, a budget that is present is
recomputed via `Olart.Sandbox_budget.prepare` (`an_ok`, `checkN`, `sandbox_W` /
`routed_W`, `routed_wasm_peak_bytes`, `routed_wasm_instrs`): any claimed bound
below the recomputed result, or a memory ceiling below the checked peak linear
memory footprint, is refused. A larger claim is accepted; it is only looser.
The core program must stay inside the HTTP (plus certified `to net` egress)
profile, and the initial state must fit the quota. Success prints one line to
submit:

```text
deployment claim: contract=<sha256> tick_cost=<W> memory_mib=<N> claim=<sha256>:<W>:<N>
```

The program/contract digest covers all verified claims (including `flows`,
`egress` destinations/headers/secrets, and—when budgeted—the state `limit`s).
A certificate issued without `--sandbox` carries `unbudgeted`. Version 4 and 5
envelopes are rejected.

What this does **not** establish:

- `CostCheck.sandbox_tick` and `CostRoute.routed_sandbox_tick` prove abstract
  step bounds of the reference incremental evaluator. `GirWasmBound` proves that
  the Wasm linear-memory footprint of pre-state, next-state, inputs, and
  derived/output facts fits inside `wasm_pages_needed(peak) * 64 KiB <= memory`
  (`routed_wasm_full_footprint_sound`, `wasm_budget_pages_le`); the Wasm
  instruction figure is a checked static admission budget (`wasm_instr_budget`),
  while actual wall-clock CPU time and intermediate scratch allocations remain
  enforced at runtime by Wasmtime's timeout and linear-memory ceiling.
- `Flow.flow_check_sound` (`carried_artifact_flow_sound`) is
  termination-insensitive and assumes every tick commits from `initial`; the
  host (`olnet.py` / runtime) remains trusted to send outbound requests only to
  the manifest's URLs and strip secrets from replies.
- Division by zero is refused by `--strict` at issuance and is not re-derived
  from the core by the verifier. In WASM such a division traps.
- A host still checks every input batch and every commit against the limits.
  The instance host (`ol instances`) runs its own carried-state module, compiled
  from source at admission; only `ol run --cert` runs the certified artifact.

`ol check app.ol --sandbox --strict --admission [LIMITS] [--memory-mib N]` runs
the same admission from source and prints the same claim line without issuing a
certificate. Use it for programs the certificate cannot cover: the fixed proved
library has no page primitives, and programs importing `std/json.ol` exceed the
compiler-evidence node limit below (the platform's 1.5 KB skill example does).

## Admission resource limits

Certificates are capped at 16 MiB, depth 128, 500,000 syntax nodes, and bounded
atoms, names and numeric indices. WASM files are capped at 64 MiB. Decoding
rejects trailing data, unknown fields/versions, invalid lengths and malformed
constructors. It does not intern rejected upload names in process-global state.

Refutation evidence is capped at 20,000 successful obligations, tree depth
4,096, and the verifier's total proof-node budget (default 1,000,000, adjustable
with `--check-budget`, maximum 10,000,000). Compiler evidence is additionally
capped at 100,000 equations (and at the supplied check budget), 150,000 data
nodes, arity 16, and an expanded weight of 4,000,000 per value. The latter counts
constructors and payload bytes even across shared references, preventing a
small DAG from describing an exponentially expanded value. Syntax-node and wire
limits still apply to the entire envelope. Issuance also uses the check budget
for each proof search. CLI verification
has a 30-second wall deadline (`--timeout`, maximum 300 seconds), including
decoding, equation checking and binary matching. These are not a global work or memory
proof: run admission in a memory/CPU-limited worker. Library callers supply
that isolation and an outer deadline themselves. Use separate workers for
concurrent admissions: both the extracted checker budget and certificate
evidence routing are process-global.

## Research references and provenance

The implementation's direct specification is the OL compiler and encoder in
this repository. The equation bodies are derived from `GirGen.v` and
`GirWasm.v`, the byte matcher is proved against `WasmSubEncode.v`, and carried
refutations are checked by `Props.refutation_ok`. The papers below document the
research foundations and related work for this design; citing them does not
mean that their algorithms or proofs are implemented here. The OL-specific
acceptance theorem and its precise trust boundary are described above.

### Certificates and untrusted producers

- George C. Necula. **Proof-Carrying Code.** POPL, 1997, pp. 106-119.
  [Paper](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf).
  The foundational producer/consumer arrangement: an untrusted producer ships
  evidence that the consumer checks against its own policy. This is the
  conceptual basis for treating the certificate as evidence rather than trusting
  a client signature. OL's theorem concerns its stated compiler relation; it
  does not inherit this paper's machine-code safety results.
- George C. Necula and Peter Lee. **The Design and Implementation of a
  Certifying Compiler.** PLDI, 1998, pp. 333-344.
  [Paper (PostScript)](https://people.eecs.berkeley.edu/~necula/Papers/certcomp_pldi98.ps).
  Related work on generating optimized code together with checkable evidence.
  OL generates its own refutation trees and compiler-equation derivations; it
  does not use the Touchstone compiler or its certification algorithm.

### Translation validation and verified validators

- Amir Pnueli, Michael Siegel and Eli Singerman. **Translation Validation.**
  TACAS, 1998, LNCS 1384, pp. 151-166.
  [Publication and abstract](https://weizmann.esploro.exlibrisgroup.com/esploro/outputs/conferenceProceeding/Translation-validation/993262143603596).
  The per-translation validation approach. OL checks each uploaded artifact
  using supplied evidence; its current relation is exact equality with the
  fixed reference compiler's output, not arbitrary semantic equivalence.
- George C. Necula. **Translation Validation for an Optimizing Compiler.**
  PLDI, 2000, pp. 83-94.
  [Paper](https://people.eecs.berkeley.edu/~necula/Papers/tv_pldi00.pdf).
  Related work on validating optimized compiler results. OL's local equations
  and typed result tables are not this paper's symbolic-evaluation algorithm.
- Jean-Baptiste Tristan and Xavier Leroy. **Formal Verification of Translation
  Validators: A Case Study on Instruction Scheduling Optimizations.** POPL,
  2008, pp. 17-27. [Paper](https://jtristan.github.io/papers/popl08.pdf).
  The relevant methodology is proving the validator's acceptance implication,
  allowing the producer to remain untrusted. OL applies that methodology to its
  own compiler-equation checker and full-file byte matcher; it does not reuse
  the paper's instruction-scheduling validator.

### Mechanized compilation and extraction

- Xavier Leroy. **A Formally Verified Compiler Back-end.** Journal of Automated
  Reasoning 43(4), 2009, pp. 363-446.
  [Paper and publication details](https://arxiv.org/abs/0902.2137).
  Background on compiler correctness proved in Coq and on separating individual
  compiler passes from the overall guarantee. OL does not use CompCert, and its
  artifact theorem proves equality to OL's reference compiler rather than a new
  end-to-end semantic-preservation theorem for external WebAssembly engines.
- Pierre Letouzey. **A New Extraction for Coq.** TYPES 2002, published in
  LNCS 2646, 2003, pp. 200-219.
  [Paper](https://www.irif.fr/~letouzey/download/extraction2002.pdf).
  Background for extracting computational content to functional code. OL uses
  the toolchain's standard extraction to run the proved checker in OCaml; this
  citation does not remove extraction, its realizations or the OCaml runtime
  from the trust assumptions listed above.
