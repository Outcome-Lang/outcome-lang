# Changelog

All notable changes to Outcome Lang will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html) (pre-1.0 rules described in [docs/stability.md](docs/stability.md)).

## [0.1.0] - 2026-12-19

First official public release of Outcome Lang.

### Rebuilt on 2026-12-26

The v0.1.0 downloads were replaced with builds of a later commit, which has the fixes below. The macOS download was removed until there is a new build of it. `ol --version` prints `wasmtime: 48.0.12` in the new builds and `37.0.3` in the first ones.

- **Security**
  - Wasmtime moves from 37.0.3 to 48.0.12, a long-term support version.
  - Sandbox: limits on compile time, generated code, memory and time per call. Each program of `ol instances` runs in its own process, and starts again after a failure.
  - Server: posts from other sites are refused; form fields, headers, cookies, connections and unfinished WebSocket messages are limited; one server per database, and a damaged database stops the start.
  - `to net`: contracts cover what a reply repeats, a request has one deadline, and `--secret` names the host a secret may go to.
  - Proof caches, compiled code and admitted folders are used only if nobody else can write to them.
- **Proofs**: a refinement built inside `fold` or `foldl` could be proved from an outer variable of the same name. It is now refused. Names that could stand for two things, and large numbers that wrapped around, are refused too.
- **Added**: `ol fmt`, `ol test`, generic functions, `count0`/`sum0`/`collect0`, `checked_*` arithmetic, `--check-overflow`, a solver for linear integer properties, and `ol check --fix --allow-narrowing`.
- **Changed**
  - `ol gen wasm` writes only `ol-carried-proved-v1` certificates. Those made by the first v0.1.0 are refused: compile the programs again. A host that reads certificates itself must accept the new profile.
  - `ol check --fix` no longer narrows what a rule accepts unless you pass `--allow-narrowing`.
- **Removed from the archives**: `ol-desktop` and `olcoord`, with `std/desktop.ol`, `std/term.ol`, `std/highlight.ol` and `std/headless.ol`, now live in the [`Outcome-Lang`](https://github.com/Outcome-Lang) repositories. `ol-wasm` is gone; `ol gen wasm` does its work.

### Added
- **Licensing & Packaging**
  - MIT License (`LICENSE`, `editors/vscode/LICENSE`), `THIRD_PARTY_NOTICES.md`, canonical `VERSION` (`0.1.0`), `Olart.version`, Dune/opam package metadata (`runtime/dune-project`), and install stanzas for `ol`, `olverify`, `olcoord`, `ol-wasm`, `ol-desktop`, `std/`, `web/`, and `ports/`.
  - `--version` / `-V` and complete `--help` / `-h` flags with strict CLI argument validation across `ol`, `olverify`, `olcoord`, and `ol-desktop`.
- **Cross-Platform Native Runtime (Linux, macOS, Windows)**
  - Native Windows, macOS, and Linux support without Docker (`runtime/src/ol_platform.c`, `runtime/src/ol_ioset.c` with `epoll`, `kqueue`, `WSAPoll` + `PeekNamedPipe`, and `poll` backends).
  - Portable asset discovery (`runtime/src/ol_assets.ml`) with embedded `olnet.py` fallback and multi-layout discovery for `std/`, `web/`, and `ports/`.
  - Pure OCaml certificate identity generator (`runtime/certificate_tools/identity_gen.ml`), removing the Python build-time dependency for compiling `ol`/`olverify`.
- **Production Server & Storage**
  - Binding flags (`--bind` / `--host`) with full IPv4 and IPv6 dual-stack support.
  - Native TLS 1.2/1.3 (`--tls-cert` / `--tls-key`) for both HTTPS and WSS via dynamically loaded OpenSSL 3 (`runtime/src/ol_tls.c`, zero extra opam dependencies).
  - Graceful shutdown on `SIGINT`, `SIGTERM`, and Windows Ctrl+C/Break (drains active ticks, closes WebSockets cleanly, stops child ports, checkpoints SQLite WAL, exits 0).
  - Health endpoint (`GET /_ol/healthz`) and configurable WebSocket ping keepalive (`OL_WS_PING_SECS`).
  - SQLite `busy_timeout`, WAL checkpoint on close, automatic `Server.migrate` wiring on sandbox `Instance.create`, and multi-version `from stored` migrations supporting multiple historical schemas for the same table.
- **Cross-Tick Carried WebAssembly Artifact Certificates (`ol-carried-proved-v1`)**
  - Mechanized Rocq proofs (`theories/CarriedArtifactSound.v`, `theories/ArtifactTranslation.v`, `theories/CompilerCertificate.v`) proving that verified carried-state `.wasm` + `.olcert` artifacts preserve all `always` invariants, `always next` cross-tick properties, keys, and `answers` across arbitrary multi-tick `load` / `step` / `reclaim` executions.
  - `ol gen wasm` emits certified carried-state multi-tick Wasm artifacts (`ol-carried-proved-v1`, backed by `genh_st_checked` + `compile_carried` + `add_reclaim` + `"ctop"`).
  - `ol run --sandbox --strict --cert FILE.wasm` to execute pre-verified carried-state Wasm binaries directly in Wasmtime without recompiling source.
- **Desktop Host Polish**
  - Configurable macOS `Info.plist` metadata (`--bundle-id`, `--app-version`, `--min-macos`).
  - Native file dialogs on macOS (`NSOpenPanel`) and Linux (`GtkFileChooserDialog`), plus Linux notification click callbacks (`notify-send --action`).
- **Verification & CI/CD**
  - Hard CI assumption-closure gate (`scripts/check-assumptions.py`) auditing `CoreAssumptions.v`, `ArtifactAssumptions.v`, `WasmBackendAssumptions.v`, and `DelegationAssumptions.v` for zero `Admitted`/axioms (`Closed under the global context`).
  - Cross-platform GitHub Actions CI (Linux, macOS arm64, Windows x64, Rocq proofs, editor + parity + VSIX), automated GitHub Release workflow (`.github/workflows/release.yml`), production multi-stage Dockerfile (`docker/release/Dockerfile`), and GitHub Pages docs/playground deployment (`.github/workflows/docs.yml`).
- **Documentation**
  - Root `README.md`, `SECURITY.md`, `CONTRIBUTING.md`, `ROADMAP.md`, `CHANGELOG.md`, plus `docs/install.md`, `docs/cli.md`, `docs/desktop.md`, `docs/stability.md`, and `docs/troubleshooting.md`.

### Fixed
- Exposed `sha256`, `hmac_sha256`, and `password_hash` consistently in `runtime/lang/elab.ml` (`builtin_names`, `builtin_un`, `surf`).
- Fixed VS Code extension `olcheck.ts` regex bug and added native `ol` binary detection on `PATH` before falling back to Docker.
- Excluded `.ol-cache` from VS Code extension bundles (`editors/vscode/esbuild.mjs`, `.vscodeignore`) and added `#!/usr/bin/env node` banner for standalone `outcome-lang-lsp` binary usage.
- Aligned TypeScript editor checker parity (`exec_batch`, `exec_batch_done`, `transient` + `from stored`, multi-shape `from stored`, syntax highlighting for `checked always`).
