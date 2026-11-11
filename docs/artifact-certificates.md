# Independently verified WASM artifacts

`ol gen wasm app.ol app.wasm` writes `app.wasm` and `app.wasm.olcert`. The
certificate carries the normalized core program, initial state, properties,
next-state properties, input premises, state and derived keys, answers, and
liveness certificates. Compilation refuses to issue a certificate for a
declared outcome that remains unproved.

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
identity, hashes the supplied WASM, reruns the extracted core checkers, and
reconstructs the deterministic WASM output. It compares the **entire file**.
Changing instructions, data, functions, imports, exports, start behavior or even
adding an inert custom section fails. Recomputing the uploaded hash does not
help: the bytes must still equal the output for the checked core.

The fixed `ol-tick-proved-v1` profile uses `proved_lib_st`, no experimental
rewrites, no host imports, and 100,000 evaluator rounds. `OL_WASM_LIB`,
`OL_WASM_VARIANT` and the fusion experiment settings do not affect this profile.
Programs needing primitives outside the proved library fail explicitly. Runtime
benchmark modes remain available through the existing runtime interfaces.

The identity hashes the extracted core, the relevant serialization and verifier
code, and the fixed backend. It is independent of paths and executable format;
CRLF/LF checkout differences are normalized. A mismatched identity fails closed.

This is a **replay certificate**. Verification avoids source parsing, module
resolution, desugaring, candidate-lemma inference and liveness-certificate
search. It still runs property/key/answer decision procedures and regenerates
WASM. It is not a succinct proof of compiler execution and makes no claim of
constant-time verification or a measured speedup. A future proof-trace or
cryptographic backend can replace these replay stages without changing the
requirement to bind every executable byte to the verified claim.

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

The verifier owns the proof budget (default 1,000,000 steps per decision
procedure, adjustable with `--check-budget`, maximum 10,000,000). CLI verification
has a 30-second wall deadline (`--timeout`, maximum 300 seconds), including
decoding and backend reconstruction. These are not a global work or memory
proof: run admission in a memory/CPU-limited worker. Library callers supply
that isolation and an outer deadline themselves. Do not run concurrent calls
with different budgets in one process; the existing extracted checker budget
is process-global.
