# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in Outcome Lang (`ol`, `olverify`, the Rocq proofs/extraction, or the VS Code extension), please report it privately rather than opening a public issue.

- **Where**: "Report a vulnerability" in the Security tab of the [Outcome-Lang](https://github.com/Outcome-Lang) repository the problem is in (`desktop`, `coordinator`, `headless`, `web`). GitHub offers this only for public repositories, so report a problem in this one (the compiler, the proofs, the server, the Wasm host, the VS Code extension) in any of those four, and say so in the title. Only the maintainers see the report.
- **Fixed versions**: fixes go to the latest commit of `main`; older commits and releases get none.
- **What to include**: A minimal `.ol` program or artifact/certificate reproduction, the `ol --version` output, OS/architecture, and the security property violated (e.g., sandbox escape, proof soundness bypass, request smuggling, memory/tick bound violation, TLS/host flaw).
- **Response target**: We aim to acknowledge reports within 72 hours and coordinate a fix and disclosure timeline with you.

## Security Model & Trusted Computing Base (TCB)

Outcome Lang's compile-time guarantees (`always`, `always next`, `key`, `answers`, `eventually`, data-flow / egress confinement, and sandbox tick/memory bounds) are backed by mechanized Rocq proofs checked with zero `Admitted` lemmas and zero extra axioms (`Closed under the global context` enforced in CI via `scripts/check-assumptions.py`).

To evaluate any security claim honestly, keep the **Trusted Computing Base (TCB)** in mind:

### Inside the proved kernel
- Core relational semantics (`Rules.tick`, over unbounded exact integers `Z`), stratified Datalog evaluation, and incremental/parallel/partitioned execution equivalence.
- Property (`Props`), temporal (`Temporal`), key (`Static`), answer (`Answers`), liveness (`Live`), egress/data-flow (`Flow`), reference-evaluator admission cost (`Cost`, `CostCheck.sandbox_tick`, `CostRoute.routed_sandbox_tick`), and Wasm linear-memory footprint (`WasmCost`, `GirWasmBound.routed_wasm_full_footprint_sound`, `wasm_budget_pages_le`) checkers. Note: `CostCheck.sandbox_tick` / `CostRoute.routed_sandbox_tick` bound abstract work units of the reference incremental evaluator and `GirWasmBound.wasm_instr_budget` is a checked admission budget rather than a proved wall-clock CPU bound; `foreign`, `promise`, `limit`, and `checked` outcomes are enforced by verified runtime monitors rather than static proofs.
- GIR lowering (`GirGen`, `GirCarried`, `GirInPlace`) and WebAssembly code generation (`GirWasm`, `GirWasmReclaim`, `GirWasmExport`) for the certified cross-tick profile (`ol-carried-proved-v1`, flat state columns, `WasmLib.proved_lib_st`).
- End-to-end artifact certificate translation, cross-tick soundness, declared-output confinement, and multi-tick information-flow noninterference (`ArtifactTranslation`, `CarriedArtifactSound.carried_artifact_cross_tick_sound`, `carried_artifact_declared_outputs`, `carried_artifact_flow_sound`) for normal returns (partial correctness; GIR/Wasm narrows integers to 62-bit `in_range_62` and traps on overflow, linear-memory exhaustion, or timeout).

### Outside the proved kernel (trusted)
- **Rocq kernel and OCaml extraction** (`extraction/Extract.v`, `runtime/core/oc_core.ml`), including native extraction realizations and `Gir_hook` dispatch.
- **Surface frontend**: lexer, parser, module loader, and elaborator (`runtime/lang/`). (`ol check --show-core` displays the lowered core specification handed to the verified checkers.)
- **Wasm binary encoder, mixed backend, and host runtime**: `WasmSubEncode.encode`, `WasmLib.mixed_lib` (used by default outside `ol-carried-proved-v1` / `OL_WASM_LIB=proved`), `Structured_codegen` / `Local_alloc`, Wasmtime C API (`runtime/wasmrt/`), and the OCaml host codec glue (`runtime/wasmrt/wasmio.ml`, `girwasm.ml`).
- **Native host services**:
  - HTTP/1.1 + WebSocket server, TLS layer (dynamically loaded OpenSSL 3 only via `runtime/src/ol_tls.c`, fail-closed on write/handshake errors), SQLite storage (`runtime/src/storage.ml`), and process ports (`runtime/ports/olnet.py`).
- **OCaml runtime, C toolchain, and OS kernel**.

### Host hardening invariants

- **Sandboxed execution (`--sandbox --strict`)** runs strictly inside Wasmtime and never falls back to the native interpreter on traps or hook errors (a trap ends the affected instance or server before the commit). A call may compute for about 100 ms of CPU time, and take at most ten times that on a busy machine; its linear memory is at most 128 MiB, which does not count what the host keeps for it. Checking a sandboxed program stops after 300 s (`--check-secs`). A sandboxed program imports only files under its own directory and `std/`.
- **Several programs (`ol instances`)**: each runs in a process of its own, except with `--shared-process` and on Windows. This keeps one program's crash or endless load from the others; it is not a privilege boundary, since all of them run as the host's user. Separate tenants who must not reach each other with containers or users of the operating system.
- **Compiled and admitted files** are native code and stand for proofs: `ol` uses a cache or an admitted folder only if it belongs to you, root or the system and nobody else can write to it (`OL_WASM_CACHE_SHARED=1` turns that off).
- **Artifact certificates (`.olcert`)** are untrusted evidence verified independently without source files, caches, or signing keys (`olverify`). Always pin `--expect-contract <SHA256>` from your deployment control plane to prevent weaker-contract substitution.
- **Outbound egress (`to net` / `olnet.py`)**: in sandbox mode, hostnames are resolved once per request (failing closed on DNS errors), private/loopback/link-local/CGNAT/IPv4-mapped private addresses are refused, the validated IP is pinned directly onto the outbound socket (preserving HTTP `Host` and TLS SNI to eliminate DNS rebinding TOCTOU), environment HTTP proxies are ignored for pinned sandbox requests, redirects are never followed, and secrets require `https://` plus an explicit per-host `--secret` grant. A program's reply cannot set the headers the server sets itself, and a secret is taken out of what a reply brings back.
- **Requests from other sites**: state-changing requests that another site's page sends are refused (`--allow-cross-origin-post` accepts them). The developer pages (`/_ol/debug`, `/_ol/metrics`) answer only this machine, and never through a proxy.
- **Request limits**: the body, the head, form fields, headers and cookies, connections and WebSocket messages all have limits (`docs/cli.md`). `password_hash` is slow on purpose and runs on the server's one thread, so limit how often clients may make a program call it.
- **Stored state (`--db`)**: one server per database, held by a lock on `PATH.lock`; a database that cannot be read whole stops the start instead of losing facts. Damage that SQLite does not report when it reads is not noticed.
- **Port handlers** get the usual environment and what `OL_PORT_ENV` names, not the server's whole environment.
- **TLS (`--tls-cert` / `--tls-key`)**: enforces OpenSSL 3 with TLS 1.2 minimum (EOL OpenSSL 1.1 is not loaded), validates C buffer bounds on feed/write, drains memory BIOs completely, and closes connections fail-closed on encryption failure (never truncating or falling back to plaintext).
- **HTTP request smuggling**: `Transfer-Encoding` is intentionally rejected; requests must specify a valid `Content-Length` within configured limits.
- **Network exposure**: `ol run` defaults to `--bind 0.0.0.0` for container compatibility. Pass `--bind 127.0.0.1` or `--bind ::1` for local-only development, or enable `--tls-cert` / `--tls-key` (or a TLS-terminating reverse proxy) when serving external traffic.

### Settings that take a protection away

Each of these is for a case the default is wrong for. Do not set one to make an error message go away.

| Setting | What it gives up |
|---|---|
| `OL_NET_ALLOW_HTTP_SECRETS=HOST,...` | Secrets go to these hosts unencrypted. Only for names that never cross a network; `1` means every host. |
| `OL_NET_ALLOW_PRIVATE=HOST,...` | A sandboxed program may reach these private addresses; `1` means every one. |
| `OL_ALLOW_CROSS_ORIGIN_POST=1`, `--allow-cross-origin-post` | Other sites' pages can act as a signed-in user of yours. |
| `OL_DB_ACCEPT_LOSS=1`, `--accept-db-loss` | A damaged database is used without the facts that cannot be read. |
| `OL_DB_LOCK=off` | Two servers on one database can overwrite each other's state. |
| `OL_WASM_CACHE_SHARED=1` | Whoever can write the cache or admitted folder can run code as you. |
| `--check-secs 0` | An uploaded program can keep the checker busy for ever. |
| `--shared-process` | One hosted program's crash ends the others'. |

See [docs/artifact-certificates.md](docs/artifact-certificates.md) and [docs/proof-stack.html](docs/proof-stack.html) for the complete trust boundary breakdown.
