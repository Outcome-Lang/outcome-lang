# Roadmap

Outcome Lang **v0.1.0** delivers the verified language core, native cross-platform CLI and runtime (Linux, macOS, Windows), cross-tick certified WebAssembly artifacts, production HTTP/WebSocket/TLS/IPv6 server, interactive browser playground, and VS Code / LSP editor tooling (with optional desktop, coordinator, headless, and web/Cloudflare hosts split into separate repositories under `Outcome-Lang`).

The items below are intentionally deferred past v0.1.0 to keep the initial release focused and well-verified.

## Near-Term (v0.2.x)

### Developer Ergonomics & Tooling
- **`ol fmt`** — Canonical source formatter preserving comments and declarative block layout.
- **`ol test`** — Built-in test runner for `.ol` tick traces, property counterexample regression tests, and HTTP route assertions without custom scripts.
- **Standalone LSP distribution** — Publish `outcome-lang-lsp` to npm and Open VSX / VS Code Marketplace alongside GitHub Releases.
- **Homebrew / Winget / opam repository publishing** — First-class package manager formulas (`brew install outcome-lang`, `winget install`, `opam install outcome-lang`).

### Language & Standard Library
- **User-defined generic functions** — Parametric polymorphism for user `fn` definitions (eliminating the current monomorphic specialization in `std/lists.ol`).
- **Additional scalar types** — Native `bytes` (beyond `list<int>`) and bounded/IEEE `float` (with deterministic Wasm semantics and proof rules).
- **Richer `std/` library** — Date/time formatting, URL parsing, CSV/Markdown helpers, pagination primitives, and structured logging patterns.
- **Improved proof diagnostics & counterexamples** — Clearer minimal counterexample minimization and automated fix suggestions for complex `always next` and `eventually` failures.

## Medium-Term (v0.3.x – v0.5.x)

### Package Management & Modularity
- **Package manager & lockfile (`ol.toml` / `ol.lock`)** — Content-addressed dependency resolution with transitive contract verification across third-party OL packages.
- **Versioned ABI for `.olapp` & `.olcert`** — Forward-compatible certificate evolution and multi-profile migration tools.

### Storage & Scale
- **Paged / out-of-core storage** — Support datasets larger than in-memory linear Wasm RAM by paging cold relations from SQLite/NVMe while preserving tick determinism and proof invariants.
- **Schema migration helpers** — Automatic diffing between two `.ol` revisions to scaffold `from stored` migration rules and verify backward-compatibility.
- **Native ACME / automatic TLS** — Optional Let's Encrypt certificate provisioning and hot certificate reload without restart.

### Distributed & Multi-Tenant Runtime
- **High-availability coordinator** (in [`Outcome-Lang/coordinator`](https://github.com/Outcome-Lang/coordinator)) — Replicated delegation coordinator with persistent Raft/SQLite log and non-loopback mTLS transport for multi-host deployments.
- **Multi-tenant sandbox control plane** — Production HTTP/gRPC admission API wrapping `olverify` + `Instance` lifecycle, rolling upgrades, and Prometheus/OpenTelemetry metrics.

## Long-Term (v1.0.0)

- **Stable v1.0 language & certificate wire format** — Backwards-compatibility guarantees documented in [docs/stability.md](docs/stability.md).
- **Proof-carrying skip/delta/extrema Wasm backend** — Discharge the remaining prefix obligation on the optimized skip/delta Wasm path and expose it as a certified artifact profile.
- **Verified Wasm binary encoder** — Replace the trusted `WasmSubEncode.encode` boundary with a proved encoder/decoder round-trip theorem against the WebAssembly core specification.
- **Public security audit** — External review of the Rocq proof boundary, host runtime, TLS integration, and Wasmtime sandbox host glue.
