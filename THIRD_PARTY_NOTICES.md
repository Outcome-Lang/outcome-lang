# Third-Party Notices

Outcome Lang is licensed under the MIT License (see [LICENSE](LICENSE)).

Source distributions and prebuilt release binaries include or dynamically link the following third-party components:

## Vendored in Source Tree

### Microsoft WebView2 Headers (`runtime/desktop/vendor/WebView2.h`)
* **License:** BSD 3-Clause License
* **Notice:** See [runtime/desktop/vendor/WebView2-LICENSE.txt](runtime/desktop/vendor/WebView2-LICENSE.txt)

### webview (`runtime/desktop/vendor/webview.h`)
* **License:** MIT License
* **Notice:** See [runtime/desktop/vendor/webview-LICENSE](runtime/desktop/vendor/webview-LICENSE)

### Roboto Outlines (`docs/assets/logo.svg`)
* **License:** SIL Open Font License 1.1
* **Notice:** See [docs/assets/Roboto-OFL.txt](docs/assets/Roboto-OFL.txt)

## Linked or Bundled in Release Binaries

### Wasmtime C API (`libwasmtime` / `wasmtime.dll`)
* **Project:** Bytecode Alliance Wasmtime (`https://github.com/bytecodealliance/wasmtime`)
* **License:** Apache License 2.0 with LLVM Exception

### GNU Multiple Precision Arithmetic Library (`libgmp` via Zarith)
* **Project:** GNU GMP (`https://gmplib.org/`)
* **License:** GNU LGPL v3.0 or GNU GPL v2.0 (dual-licensed)
* **Note:** Where `ol-desktop` bundles `libgmp` dynamically (e.g., macOS `.dylib` or Windows `.dll`), users may replace the shared library with a compatible version in accordance with the LGPL.

### SQLite (`libsqlite3`)
* **Project:** SQLite (`https://www.sqlite.org/`)
* **License:** Public Domain

### OpenSSL (`libssl` / `libcrypto`, dynamically loaded at runtime when TLS is enabled)
* **Project:** OpenSSL (`https://www.openssl.org/`)
* **License:** Apache License 2.0

### OCaml Runtime & Libraries
* **Components:** OCaml standard library & runtime (LGPL-2.1 with OCaml linking exception), Zarith (LGPL-2.0 with OCaml linking exception), Digestif (MIT), ocaml-sqlite3 (MIT), js_of_ocaml (LGPL-2.1 with linking exception / MIT), Yojson (BSD-3-Clause).
