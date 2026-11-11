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
`refute_go`. Duplicate entries, unused entries, and legacy v1/v2 envelopes are
rejected. Ordinary compilation outside certificate scopes retains its existing
search and diagnostics.

## Compiler derivations (version 3)

The producer carries a bottom-up derivation for core-expression and rule
lowering, and for GIR-expression lowering with its complete type environment,
local allocation state, data and primitive instances. The format is a canonical
acyclic graph of typed data, plus an ordered list of equations and GIR/module
root references. Sharing keeps repeated environments and code fragments from
being duplicated on the wire. It cannot contain closures or native objects.

Each equation is checked using previously validated child results indexed by
their **complete typed arguments**. Hash tables only accelerate lookup; equality
compares exact constructor keys and child IDs. A missing or forward dependency
is an error, never a cached success, a failed-compiler result, or an invitation
to compile it. Duplicate equations and unused equations/data are rejected.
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
roughly 94–535 KB of translation evidence. Checking took about 8–170 ms versus
1–6 ms for the backend alone in the development container (excluding proof
text parsing and claim checking). These measurements show **no backend-only
speedup**. Larger apps may hit the explicit certificate limits.

### Trust and soundness boundary

The equation adapter is generated mechanically from the extracted compiler
using the OCaml AST. Recursive calls become explicit proof-table queries;
helpers that transitively invoke those calls receive the same callbacks. By
induction on accepted rows, each answer equals the corresponding pure compiler
call: children already have the exact answers, and the parent checks the same
defining equation. Expression position functions are represented by their first
`slots` entries; `cg_expr` only observes these entries, including under lifted
binders. The root equations and binary matcher complete the binding to bytes.

That is an implementation soundness argument, **not a new Rocq theorem**.
The AST adapter, typed DAG codec/kernel, position normalization and streaming
matcher are additional trusted OCaml code. Existing compiler component proofs
and the Rocq-proved refutation checker remain in place; they do not formally
verify these new adapters. The matcher also trusts existing scalar/leaf encoder
helpers. The forgery and differential tests exercise this boundary, but do not
replace a machine-checked proof of the new checker.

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
  WASM directly. Keep the current checked-WASM/reference comparison or execute
  the checked core through the existing sandbox evaluator.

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
