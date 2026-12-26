# Installing Outcome Lang

Outcome Lang (`ol`) runs **natively on Linux, macOS, and Windows**. Docker is optional and is only needed if you want to build or modify the Rocq proofs without installing Rocq locally.

## Option 1: Prebuilt Release Archives (Recommended)

Download the archive for your platform from the [GitHub Releases](https://github.com/the-rooster/outcome-lang/releases) page and verify its checksum against `SHA256SUMS.txt`:

- **Linux (`x86_64`)**: `outcome-lang-0.1.0-linux-x86_64.tar.gz`
- **macOS (`arm64` / Apple Silicon)**: `outcome-lang-0.1.0-macos-arm64.tar.gz`
- **Windows (`x86_64`)**: `outcome-lang-0.1.0-windows-x86_64.zip`

Each archive is self-contained and includes:
- `bin/ol` (`.exe` on Windows) — compiler, verifier, HTTP/WebSocket server, and Wasm artifact generator
- `bin/olverify` — standalone offline WebAssembly artifact verifier
- `share/outcome-lang/std/` — core standard library modules (`std/*.ol`)
- `share/outcome-lang/ports/` — built-in `%net` port adapter (`olnet.py`)
- Required shared libraries (Windows MinGW/Wasmtime DLLs, macOS `libgmp.10.dylib`) beside the executables

*(Optional satellite hosts — `ol-desktop`, `olcoord`, `olhost`, and `olweb`/Cloudflare — live in dedicated repositories under the `outcome-lang` organization.)*

### Linux & macOS

```sh
tar -xzf outcome-lang-0.1.0-linux-x86_64.tar.gz -C ~/.local
export PATH="$HOME/.local/outcome-lang-0.1.0/bin:$PATH"
ol --version
```

On Linux, native TLS (`--tls-cert` / `--tls-key`) dynamically loads OpenSSL 3 (`libssl.so.3` / `libcrypto.so.3`), which is preinstalled on modern distributions.

### Windows (PowerShell)

```powershell
Expand-Archive outcome-lang-0.1.0-windows-x86_64.zip -DestinationPath "$HOME\outcome-lang"
$env:Path = "$HOME\outcome-lang\bin;$env:Path"
ol.exe --version
```

To add `ol.exe` permanently, add `%USERPROFILE%\outcome-lang\bin` to your User `PATH` environment variable.

For native TLS on Windows, `ol.exe` dynamically loads OpenSSL 3 (`libssl-3-x64.dll` / `libcrypto-3-x64.dll`), automatically checking standard installations such as Git for Windows (`C:\Program Files\Git\mingw64\bin`), OpenSSL for Windows, or the path in `OL_LIBSSL`.

## Option 2: Build From Source (Native OCaml / opam)

The repository includes committed extracted OCaml sources (`runtime/core/`, `runtime/wasmsub/`), so building the compiler and runtime does **not** require Rocq.

### Prerequisites

- **OCaml 5.3+** via [opam](https://opam.ocaml.org/)
- **SQLite3 development headers** (`libsqlite3-dev` on Debian/Ubuntu, `sqlite` via Homebrew on macOS, or MinGW `mingw-w64-x86_64-sqlite3` on Windows)
- **GMP** (`libgmp-dev` on Debian/Ubuntu, `gmp` via Homebrew on macOS)
- **Python 3.11+** (optional, only needed at runtime for `to net` egress ports and test scripts; not needed to compile `ol`)
- **OpenSSL 3 runtime** (optional, dynamically loaded at runtime only when `--tls-cert`/`--tls-key` are passed)

### Linux & macOS

```sh
# Install system prerequisites (Ubuntu/Debian)
sudo apt-get update && sudo apt-get install -y libsqlite3-dev libgmp-dev pkg-config

# Or on macOS with Homebrew
brew install gmp sqlite pkg-config

# Install OCaml dependencies
opam switch create ol 5.3.0
eval $(opam env --switch=ol)
opam install -y dune zarith sqlite3 digestif yojson
# Optional: needed only to compile interactive browser clients (`serve client`)
opam install -y js_of_ocaml-compiler js_of_ocaml zarith_stubs_js

# Build everything
dune build --root runtime
```

Install into your opam prefix (`~/.opam/ol/bin` and `~/.opam/ol/share/outcome-lang`):

```sh
opam install . --working-dir --root runtime
# Or run directly from the build tree:
./runtime/_build/default/bin/ol.exe --version
```

### Native Windows (opam + MinGW-w64)

With opam 2.2+ on Windows (native MinGW-w64 toolchain):

```powershell
opam switch create ol 5.3.0
opam install --switch=ol -y dune zarith sqlite3 digestif yojson

# Build the CLI and verifier
opam exec --switch=ol -- dune build --root runtime bin/ol.exe certificate/olverify.exe
.\runtime\_build\default\bin\ol.exe --version
```

> **Tip**: If you also build inside Linux Docker containers on the same checkout, pass `--build-dir _build_win` on Windows so native Windows build artifacts do not collide with Linux `runtime/_build/`.

### Enabling Wasmtime (Sandbox & Certified Wasm Execution)

By default `ol` compiles cleanly without Wasmtime (linking stub bindings that report Wasmtime unavailable). To enable `--sandbox` execution and `--cert FILE.wasm` execution, point `WASMTIME_DIR` at the pinned Wasmtime C API (v48.0.12):

- **Windows**:
  ```powershell
  $env:WASMTIME_DIR = & .\scripts\setup-wasmtime-windows.ps1
  opam exec --switch=ol -- dune build --root runtime bin/ol.exe certificate/olverify.exe
  ```
- **Linux / macOS**: Download the matching `wasmtime-v48.0.12-<arch>-<os>-c-api.tar.xz` release from Bytecode Alliance, extract it, and set `WASMTIME_DIR=/path/to/wasmtime-v48.0.12-...` before running `dune build --root runtime`.

Wasmtime is the boundary of the sandbox, so keep it at the newest patch release of
its version: 48.0.x is a long-term support version, which gets security fixes
without other changes. The pin is the version and the SHA-256 of each platform's
C API archive, in `docker/wasmrt/Dockerfile`, `docker/release/Dockerfile`,
`scripts/setup-wasmtime-windows.ps1` and above (`git grep 48.0.12` finds them); the
workflows hold the macOS checksum. Compiled-module caches are bound to the version;
admitted artifacts must be made again with the new `ol`.

### Building the Native Desktop Host (`ol-desktop`)

Set `OL_DESKTOP=1` when invoking Dune:

- **Linux**: requires `libwebkit2gtk-4.1-dev` and `libgtk-3-dev`
- **macOS**: uses built-in Cocoa / WebKit frameworks (Xcode Command Line Tools)
- **Windows**: uses MinGW-w64 C++ and WebView2 runtime (built into Windows 10/11)

```sh
OL_DESKTOP=1 dune build --root runtime desktop/ol_desktop.exe
```

## Editor Support (VS Code & Standalone LSP)

- **VS Code**: Download `outcome-lang-0.1.0.vsix` from [GitHub Releases](https://github.com/the-rooster/outcome-lang/releases) and run `code --install-extension outcome-lang-0.1.0.vsix`, or build from `editors/vscode/`.
- **Neovim, Helix, Zed, Emacs**: See [editors/vscode/README.md](../editors/vscode/README.md) for configuring the standalone `outcome-lang-lsp` stdio server.

## Optional: Docker Container

If you prefer a prebuilt container image for CI, servers, or editing Rocq proofs:

- **Production server image**: `docker build -f docker/release/Dockerfile -t outcome-lang:0.1.0 .`
- **Rocq proof development**: See [docs/development.md](development.md) for `docker/Dockerfile` (`ol-dev:1`), `docker/par`, `docker/wasmrt`, and `docker/wasm`.
