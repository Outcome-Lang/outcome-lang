# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in Outcome Lang (`ol`, `olverify`, `olcoord`, `ol-desktop`, the Rocq proofs/extraction, or the VS Code extension), please report it privately rather than opening a public issue.

- **Preferred channel**: GitHub Security Advisories on this repository ("Report a vulnerability" in the Security tab).
- **What to include**: A minimal `.ol` program or artifact/certificate reproduction, the `ol --version` output, OS/architecture, and the security property violated (e.g., sandbox escape, proof soundness bypass, request smuggling, memory/tick bound violation, TLS/host flaw).
- **Response target**: We aim to acknowledge reports within 72 hours and coordinate a fix and disclosure timeline with you.

## Security Model & Trusted Computing Base (TCB)

Outcome Lang's compile-time guarantees (`always`, `always next`, `key`, `answers`, `eventually`, data-flow / egress confinement, and sandbox tick/memory bounds) are backed by mechanized Rocq proofs checked with zero `Admitted` lemmas and zero extra axioms (`Closed under the global context` enforced in CI via `scripts/check-assumptions.py`).

To evaluate any security claim honestly, keep the **Trusted Computing Base (TCB)** in mind:

### Inside the proved kernel
- Core relational semantics (`Rules.tick`), stratified Datalog evaluation, and incremental/parallel/partitioned execution equivalence.
- Property (`Props`), temporal (`Temporal`), key (`Static`), answer (`Answers`), liveness (`Live`), egress/data-flow, and sandbox cost (`Cost`) checkers.
- GIR lowering (`GirGen`, `GirCarried`, `GirInPlace`) and WebAssembly code generation (`GirWasm`, `GirWasmReclaim`, `GirWasmExport`) for the proved/certified profiles (`ol-tick-proved-v1` and `ol-carried-proved-v1`).
- End-to-end artifact certificate translation and cross-tick soundness (`ArtifactTranslation`, `CarriedArtifactSound`).

### Outside the proved kernel (trusted)
- **Rocq kernel and OCaml extraction** (`extraction/Extract.v`, `runtime/core/oc_core.ml`).
- **Surface frontend**: lexer, parser, module loader, and elaborator (`runtime/lang/`).
- **Wasm binary encoder and host runtime**: `WasmSubEncode.encode`, Wasmtime C API (`runtime/wasmrt/`), and the OCaml host codec glue (`runtime/wasmrt/wasmio.ml`, `girwasm.ml`).
- **Native host services**:
  - HTTP/1.1 + WebSocket server, TLS layer (dynamically loaded OpenSSL 3 via `runtime/src/ol_tls.c`), SQLite storage (`runtime/src/storage.ml`), and process ports (`runtime/ports/olnet.py`).
  - Delegation coordinator (`runtime/coordinator/olcoord.ml`) and desktop WebView/PTY host (`runtime/desktop/`).
- **OCaml runtime, C toolchain, and OS kernel**.

### Host hardening invariants

- **Sandboxed execution (`--sandbox --strict`)** runs strictly inside Wasmtime with fuel/memory ceilings and never falls back to the native interpreter on traps or hook errors.
- **Artifact certificates (`.olcert`)** are untrusted evidence verified independently without source files, caches, or signing keys (`olverify`). Always pin `--expect-contract <SHA256>` from your deployment control plane to prevent weaker-contract substitution.
- **HTTP request smuggling**: `Transfer-Encoding` is intentionally rejected; requests must specify a valid `Content-Length` within configured limits.
- **Coordinator (`olcoord`)**: listens on loopback only (`127.0.0.1` / `::1`) and requires explicit capability tokens.
- **Network exposure**: `ol run` defaults to `--bind 0.0.0.0` for container compatibility. Pass `--bind 127.0.0.1` or `--bind ::1` for local-only development, or enable `--tls-cert` / `--tls-key` (or a TLS-terminating reverse proxy) when serving external traffic.

See [docs/artifact-certificates.md](docs/artifact-certificates.md) and [docs/proof-stack.html](docs/proof-stack.html) for the complete trust boundary breakdown.
