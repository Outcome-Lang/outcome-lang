# Outcome Lang

**Outcome Lang (`ol`)** is a declarative programming language for web services, live reactive apps, and desktop tools where **safety, provenance, uniqueness, response coverage, liveness, and sandbox resource bounds are proved at compile time** against a mechanized Rocq semantics.

Programs are written as typed relations, rules, and contracts. Every external event is a deterministic **tick** from old state and input facts to outputs and next state. The compiler checks every declared contract before your program ever runs — and can emit **independently verifiable WebAssembly artifacts** whose single-tick and cross-tick behavior is bound to the proved compiler by checkable proof certificates.

## Why Outcome Lang?

- **Contracts proved, not just tested**: State invariants (`always`), cross-tick provenance (`always next`), uniqueness (`key`), exhaustive response coverage (`answers`), deadline liveness (`eventually`), and egress data-flow confinement are checked by extracted Rocq verifiers.
- **No accidental hidden state**: Rules describe what holds in a tick; state persists only through explicit `next` / `keep` / `add` / `update` / `delete` transitions and survives restarts in SQLite with proved schema migrations (`from stored`).
- **Single-tick and cross-tick certified WebAssembly**: `ol gen wasm --carried` emits a portable `.wasm` module plus an untrusted `.olcert` proof certificate. Any host can verify the exact Wasm bytes and contract claims offline with `olverify` (no source files, no compiler, no signing keys) and execute them inside Wasmtime (`ol run --sandbox --strict --cert`).
- **Native & cross-platform**: Runs natively on **Linux, macOS, and Windows** — HTTP/1.1 + WebSocket server with IPv6 and TLS 1.2/1.3, browser reactive clients, native desktop apps (`ol-desktop`), and VS Code / LSP editor tooling.

## Quick Start

### 1. Install `ol`

Download a prebuilt archive for Linux, macOS, or Windows from [GitHub Releases](https://github.com/the-rooster/outcome-lang/releases) (extract and put `ol` on your `PATH`), or build from source in minutes — see [docs/install.md](docs/install.md) for all platforms (no Docker required).

Verify your installation:

```sh
ol --version
```

### 2. Check and run your first app

```sh
# Prove every declared invariant, key, provenance rule, and response contract:
ol check examples/todo/todo.ol --strict

# Run the HTTP server with SQLite persistence:
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Open `http://127.0.0.1:8787`. Add, toggle, and clear todos; press `Ctrl+C` for a clean shutdown and restart to see state persist.

### 3. Emit and verify a cross-tick WebAssembly certificate

```sh
# Compile to a carried-state Wasm module + proof certificate:
ol gen wasm examples/migrations/after.ol after.wasm --carried --strict

# Verify independently (no .ol source required):
olverify after.wasm

# Run the verified binary directly in the Wasmtime sandbox:
ol run examples/migrations/after.ol --sandbox --strict --cert after.wasm --port 8787 --db after.sqlite
```

### 4. Production server options

```sh
# Bind IPv6/IPv4 with native TLS 1.2/1.3 (HTTPS + WSS):
ol run app.ol --bind :: --port 8443 --tls-cert fullchain.pem --tls-key privkey.pem --db app.sqlite
```

Health checks are served at `GET /_ol/healthz`. `SIGINT`, `SIGTERM`, and Windows `Ctrl+C` drain in-flight ticks, close WebSockets, checkpoint SQLite WAL, and exit cleanly.

## A Taste of OL

```ol
refine Title = str where value != "" && len(value) <= 200.

state todo(id: int, title: str, done: bool) {
  key id.
  always title != "" && len(title) <= 200.
  always next todo(id, title, _) || form(id, "title", title).
  keep.
  prefer delete.
}

route POST "/add" form(title: Title) {
  add todo(rid, title.value, false) :- form(rid, "title", title.value).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "a title is 1 to 200 bytes").
}
```

If any rule attempts to insert an empty title, overwrite an existing title without matching form input, collide on a key, or leave a route unanswered, `ol check --strict` rejects the program at compile time.

## Formal Verification Summary

Outcome Lang's core semantics, checkers, optimizer passes, and certified WebAssembly backend are mechanized in **Rocq 9.0** (`theories/`, `extraction/`).

- **Zero `Admitted`, zero axioms**: CI verifies every theorem in `extraction/CoreAssumptions.v`, `extraction/ArtifactAssumptions.v`, `extraction/WasmBackendAssumptions.v`, and `extraction/DelegationAssumptions.v` outputs `Closed under the global context` via [`scripts/check-assumptions.py`](scripts/check-assumptions.py).
- **Clear trust boundary**: See [SECURITY.md](SECURITY.md) and [docs/proof-stack.html](docs/proof-stack.html) for exactly what is proved versus trusted (Rocq/extraction, surface parser/elaborator, Wasmtime, OS/TLS/SQLite host).

## Documentation

| Document | Topic |
| --- | --- |
| [docs/install.md](docs/install.md) | Native installation (Linux, macOS, Windows), opam, and source builds |
| [docs/guide.md](docs/guide.md) | Step-by-step first app tutorial |
| [docs/language.md](docs/language.md) | Complete language & contract reference |
| [docs/cli.md](docs/cli.md) | CLI commands (`ol`, `olverify`, `olcoord`, `ol-desktop`) and environment variables |
| [docs/library.md](docs/library.md) | Standard library (`std/*.ol`) |
| [docs/artifact-certificates.md](docs/artifact-certificates.md) | Single-tick and cross-tick Wasm artifact certificates |
| [docs/desktop.md](docs/desktop.md) | Building and packaging native desktop apps (`ol-desktop`) |
| [docs/index.html](docs/index.html) | Interactive browser tour & playground |
| [docs/proof-stack.html](docs/proof-stack.html) | Visual guide to the Rocq proof stack |
| [docs/runtime-paths.html](docs/runtime-paths.html) | Execution paths (interpreters, GIR, Wasmtime, certificates) |
| [docs/internals.md](docs/internals.md) | Architecture, server, storage, and migrations |
| [docs/stability.md](docs/stability.md) | Versioning and compatibility guarantees |
| [docs/troubleshooting.md](docs/troubleshooting.md) | Common issues and FAQ |
| [examples/README.md](examples/README.md) | Guided catalog of 25+ example programs |
| [editors/vscode/README.md](editors/vscode/README.md) | VS Code extension and standalone LSP (Neovim, Helix, Zed) |
| [docs/development.md](docs/development.md) | Repository layout and contributor workflow |
| [ROADMAP.md](ROADMAP.md) | Post-v0.1.0 ecosystem roadmap |
| [SECURITY.md](SECURITY.md) | Security policy & TCB |
| [CHANGELOG.md](CHANGELOG.md) | Release history |

## License

Outcome Lang is licensed under the [MIT License](LICENSE). Third-party dependency notices are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
