# Roadmap

Outcome Lang **v0.1.0** delivers the verified language core, native cross-platform CLI and runtime (Linux, macOS, Windows), cross-tick certified WebAssembly artifacts, production HTTP/WebSocket/TLS/IPv6 server, desktop host, browser playground, and VS Code / LSP editor tooling.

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
- **Cold relations, beyond the first version** — `cold R.` keeps a relation in SQLite and reads its facts by a key or an index (`index R(c).`) when a tick asks for them (`theories/Cold.v`, `ol run --db --cache SIZE`). Next: have the incremental and compiled engines report what they read, so a program with cold relations no longer runs on the reference evaluator, and then make every relation that could be cold (`ol check` lists them) cold without being asked; ordered indexes (the newest N facts of a room) for pagination; parallel ticks; the same for desktop apps, the Cloudflare host and the Wasm hosts; migrations that read a cold table a chunk at a time.
- **Schema migration helpers** — Automatic diffing between two `.ol` revisions to scaffold `from stored` migration rules and verify backward-compatibility.
- **Native ACME / automatic TLS** — Optional Let's Encrypt certificate provisioning and hot certificate reload without restart.

### Distributed & Multi-Tenant Runtime
- **Partition sharding for horizontal scale** — Scale one application across machines by state ownership instead of a shared database: each node owns a set of partitions (`partition R by c.`) with its own SQLite file, requests are routed by partition key, and a tick on the partitions a node holds is the tick of the whole state (building on the proved locality theorems in `Partition.v` and `PLocal.v`). Global state and ticks that cross partitions stay on one sequencing node; `ol check` reports which ticks those are. Each node ships its committed changes to a standby that confirms before replies are sent, so failover keeps the stored-before-sent guarantee.
- **High-availability `olcoord`** — Replicated delegation coordinator with persistent Raft/SQLite log and non-loopback mTLS transport for multi-host deployments.
- **Multi-tenant sandbox control plane** — Production HTTP/gRPC admission API wrapping `olverify` + `Instance` lifecycle, rolling upgrades, and Prometheus/OpenTelemetry metrics.

## Long-Term (v1.0.0)

- **Stable v1.0 language & certificate wire format** — Backwards-compatibility guarantees documented in [docs/stability.md](docs/stability.md).
- **Proof-carrying skip/delta/extrema Wasm backend** — Discharge the remaining prefix obligation on the optimized skip/delta Wasm path and expose it as a certified artifact profile.
- **Verified Wasm binary encoder** — Replace the trusted `WasmSubEncode.encode` boundary with a proved encoder/decoder round-trip theorem against the WebAssembly core specification.
- **Public security audit** — External review of the Rocq proof boundary, host runtime, TLS integration, and Wasmtime sandbox host glue.
