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
- Core relational semantics (`Rules.tick`, over unbounded exact integers `Z`), stratified Datalog evaluation, and incremental/parallel/partitioned execution equivalence.
- Property (`Props`), temporal (`Temporal`), key (`Static`), answer (`Answers`), liveness (`Live`), egress/data-flow (`Flow`), and reference-evaluator admission cost (`Cost`, `CostCheck.sandbox_tick`) checkers. Note: `CostCheck.sandbox_tick` bounds abstract work units of the reference incremental evaluator, not Wasm instruction counts or host memory; `foreign`, `promise`, `limit`, and `checked` outcomes are enforced by verified runtime monitors rather than static proofs.
- GIR lowering (`GirGen`, `GirCarried`, `GirInPlace`) and WebAssembly code generation (`GirWasm`, `GirWasmReclaim`, `GirWasmExport`) for the certified cross-tick profile (`ol-carried-proved-v1`, flat state columns, `WasmLib.proved_lib_st`).
- End-to-end artifact certificate translation and cross-tick soundness (`ArtifactTranslation`, `CarriedArtifactSound`) for normal returns (partial correctness; GIR/Wasm narrows integers to 62-bit `in_range_62` and traps on overflow, linear-memory exhaustion, or timeout).

### Outside the proved kernel (trusted)
- **Rocq kernel and OCaml extraction** (`extraction/Extract.v`, `runtime/core/oc_core.ml`), including native extraction realizations and `Gir_hook` dispatch.
- **Surface frontend**: lexer, parser, module loader, and elaborator (`runtime/lang/`). (`ol check --show-core` displays the lowered core specification handed to the verified checkers.)
- **Wasm binary encoder, mixed backend, and host runtime**: `WasmSubEncode.encode`, `WasmLib.mixed_lib` (used by default outside `ol-carried-proved-v1` / `OL_WASM_LIB=proved`), `Structured_codegen` / `Local_alloc`, Wasmtime C API (`runtime/wasmrt/`), and the OCaml host codec glue (`runtime/wasmrt/wasmio.ml`, `girwasm.ml`).
- **Native host services**:
  - HTTP/1.1 + WebSocket server, TLS layer (dynamically loaded OpenSSL 3 only via `runtime/src/ol_tls.c`, fail-closed on write/handshake errors), SQLite storage (`runtime/src/storage.ml`), and process ports (`runtime/ports/olnet.py`).
  - Delegation coordinator (`runtime/coordinator/olcoord.ml`) and desktop WebView/PTY host (`runtime/desktop/`).
- **OCaml runtime, C toolchain, and OS kernel**.

### Host hardening invariants

- **Sandboxed execution (`--sandbox --strict`)** runs strictly inside Wasmtime with linear-memory (≤128 MiB) and ~100 ms per-call ceilings and never falls back to the native interpreter on traps or hook errors (a trap terminates the affected instance/server before commit). Note that `ol instances` shares a single OCaml heap/GC/process across warm instances — isolate untrusted tenants across OS containers/processes.
- **Artifact certificates (`.olcert`)** are untrusted evidence verified independently without source files, caches, or signing keys (`olverify`). Always pin `--expect-contract <SHA256>` from your deployment control plane to prevent weaker-contract substitution.
- **Outbound egress (`to net` / `olnet.py`)**: in sandbox mode, hostnames are resolved once per request (failing closed on DNS errors), private/loopback/link-local/CGNAT/IPv4-mapped private addresses are refused, the validated IP is pinned directly onto the outbound socket (preserving HTTP `Host` and TLS SNI to eliminate DNS rebinding TOCTOU), environment HTTP proxies are ignored for pinned sandbox requests, redirects are never followed, and secrets require `https://` plus an explicit per-host `--secret` grant.
- **TLS (`--tls-cert` / `--tls-key`)**: enforces OpenSSL 3 with TLS 1.2 minimum (EOL OpenSSL 1.1 is not loaded), validates C buffer bounds on feed/write, drains memory BIOs completely, and closes connections fail-closed on encryption failure (never truncating or falling back to plaintext).
- **HTTP request smuggling**: `Transfer-Encoding` is intentionally rejected; requests must specify a valid `Content-Length` within configured limits.
- **Coordinator (`olcoord`)**: listens on loopback only (`127.0.0.1` / `::1`) and requires explicit capability tokens.
- **Network exposure**: `ol run` defaults to `--bind 0.0.0.0` for container compatibility. Pass `--bind 127.0.0.1` or `--bind ::1` for local-only development, or enable `--tls-cert` / `--tls-key` (or a TLS-terminating reverse proxy) when serving external traffic.

See [docs/artifact-certificates.md](docs/artifact-certificates.md) and [docs/proof-stack.html](docs/proof-stack.html) for the complete trust boundary breakdown.
