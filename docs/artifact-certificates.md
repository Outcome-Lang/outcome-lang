# Independently verified WASM artifacts

`ol gen wasm app.ol app.wasm` writes `app.wasm` and `app.wasm.olcert`. The
certificate carries the normalized core program, initial state, properties,
next-state properties, input premises, state and derived keys, answers, liveness
certificates, refutation trees for successful proof obligations, and a derivation
of the compiler equations from that core to the complete WASM module. Compilation
refuses to issue a certificate for a declared outcome that remains unproved.

Verify without the OL source, imported files, source compiler, proof cache or
Wasmtime:

```sh
ol verify app.wasm
# Small verifier executable; links neither the source compiler nor Wasmtime:
runtime/_build/default/certificate/olverify.exe app.wasm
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

The fixed `ol-tick-proved-v1` profile uses `proved_lib_st`, no experimental
rewrites, no host imports, and 100,000 evaluator rounds. `OL_WASM_LIB`,
`OL_WASM_VARIANT` and the fusion experiment settings do not affect this profile.
Programs needing primitives outside the proved library fail explicitly. Runtime
benchmark modes remain available through the existing runtime interfaces.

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
being duplicated on the wire. It cannot contain closures or native objects.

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

The verification path does not call `gen`, `cg_expr`, `cg_rule`, `cexp0`,
`compile_tick` or `encode0`. Its generated core view makes the original recursive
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

### Proved acceptance and remaining trust

`ArtifactTranslation.artifact_translation_string_sound` proves:

```text
artifact_translation_string library fuel program rows gir module bytes = true
  -> reference_artifact library fuel program = Some (list_byte_of_string bytes)
```

The theorem and its byte-list form are closed under the global context: they
introduce no axioms or admitted obligations. They cover the code shipped in the
verifier through normal Rocq extraction, including structural equality, bounded
position normalization, successful-row validation, table lookup, both compiler
roots, and the complete byte matcher. This proves soundness; completeness of the
producer and global time/memory bounds are not proved. The compiler body equations are refreshed
by `scripts/compiler-equations.py`; the script is untrusted because Rocq checks
their correspondence and refinement against the original compiler. Repository
checks reject stale generated equations.

The relevant proof files are:

- [CompilerEquationsProof.v](../theories/CompilerEquationsProof.v) and
  [CompilerRootProof.v](../theories/CompilerRootProof.v): successful local and
  root equations refine the original compiler, including type iteration.
- [CompilerCertificate.v](../theories/CompilerCertificate.v): lookup and induction
  over accepted rows connect arbitrary submitted evidence to the reference module.
- [WasmCertificateBytes.v](../theories/WasmCertificateBytes.v): length-checked
  concatenation trees consume exactly the reference encoder's bytes. The matcher
  builds scalar chunks and concatenation nodes, without emitting a second flat
  binary; the submitted string is converted to a byte list by standard extraction.
- [ArtifactTranslation.v](../theories/ArtifactTranslation.v): the complete
  acceptance implication. [ArtifactAssumptions.v](../extraction/ArtifactAssumptions.v)
  prints its assumptions during the normal proof build.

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

Successful verification certifies a **core tick artifact**, not a complete
application deployment. It does not certify external scripts, assets, native
plugins, source-policy compliance, HTTP routing, secret grants or egress
configuration. Those are outside the artifact and must not be implicitly
authorized by its certificate. Existing sandbox admission stays in force.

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
  uses a separate admission and execution path; it does not consume these
  certificates or gain additional sandbox guarantees from them.

After admission, a platform may sign its own receipt over the artifact and
contract hashes, current policy, runtime, limits, tenant and grant context.
That receipt is a separate platform operation; this change neither distributes
a signing secret to clients nor treats a client signature as proof of safety.

Accept raw WASM through an ordinary validating engine API only. Wasmtime's
serialized native cache and OCaml `Marshal` artifacts remain trusted
operator-only formats. They are never certificate payloads.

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
