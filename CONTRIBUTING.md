# Contributing to Outcome Lang

Contributions are welcome — from bug reports and documentation improvements to runtime features, editor tooling, and Rocq proofs.

## Development Setup

See [docs/development.md](docs/development.md) for the full repository map and native/Docker build instructions.

### Native quickstart (Linux, macOS, Windows)

1. Install OCaml 5.3 via opam and the runtime dependencies:
   ```sh
   opam install -y dune zarith sqlite3 digestif yojson
   # Optional: js_of_ocaml-compiler js_of_ocaml zarith_stubs_js (for browser client compilation)
   ```
2. Build and test the runtime:
   ```sh
   bash scripts/test.sh --native
   ```
   On Windows PowerShell (inside an `opam exec` environment):
   ```powershell
   dune build --root runtime --build-dir _build_win bin/ol.exe certificate/olverify.exe coordinator/olcoord.exe
   ```
3. To build and test the VS Code extension and standalone LSP:
   ```sh
   cd editors/vscode
   npm ci
   npm run typecheck
   npm test
   npm run test:browser
   ```

## Proof & Extraction Rules

- **Never hand-edit extracted files** under `runtime/core/`, `runtime/delegation/`, or `runtime/wasmsub/`. Edit the `.v` files under `theories/` or `extraction/` and re-extract with Rocq 9.0 (`bash build.sh -j2`).
- **Zero axioms, zero `Admitted`**: Every audited theorem in `extraction/*Assumptions.v` must print `Closed under the global context`. Verify with:
  ```sh
  python3 scripts/check-assumptions.py
  ```
- Keep `_CoqProject` in sync whenever adding or removing `.v` files.
- Keep `scripts/compiler-equations.py` and `theories/CompilerEquations.v` in sync if you change any certified compiler equation.

## Code & Hygiene Checks

Before opening a pull request, run:

```sh
python3 scripts/check-repository.py
git diff --check
```

This checks:
- Local documentation links across `*.md` and `*.html`
- `_CoqProject` and `examples/catalog.json` inventories
- Version sync across `VERSION`, `runtime/dune-project`, `runtime/artifact/version.ml`, and `editors/vscode/package.json`
- Static proof hygiene (`Admitted`, `Axiom`, `Parameter`, kernel bypasses)
- Compiler equation consistency (`scripts/compiler-equations.py --check`)

## Commit & PR Guidelines

- Keep PRs focused and include regression tests (in `runtime/test/`, `editors/vscode/test/`, or `tests/rocq/`) for bug fixes and new features.
- Do not commit generated artifacts (`.vo`, `.sqlite`, `.vsix`, `.ol-cache/`, `node_modules/`, `__pycache__/`).
- All contributions are licensed under the [MIT License](LICENSE).
