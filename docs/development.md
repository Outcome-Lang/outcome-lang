# Developing OL

Start with the [first app](guide.md), [language reference](language.md), or
[example catalog](../examples/README.md). This document covers the repository
and its development commands. The [interactive tour](index.html) runs the
compiler in a browser; it needs the generated playground assets below.

## Repository map

| Location | Responsibility |
| --- | --- |
| `theories/` | Rocq definitions, evaluators, compiler passes and soundness proofs |
| `extraction/` | Rocq-to-OCaml extraction entry points and assumption audits |
| `runtime/lang/` | Surface AST, parser, elaboration, diagnostics and proof cache |
| `runtime/bin/` | `ol` command, code generation and deployment artifact builders |
| `runtime/core/`, `runtime/delegation/`, `runtime/wasmsub/` | Committed extracted OCaml, regenerated from Rocq |
| `runtime/src/`, `runtime/artifact/` | HTTP host, storage, scheduling, replay and artifacts |
| `runtime/web/`, `runtime/play/` | Browser runtime and interactive compiler |
| `runtime/desktop/`, `runtime/headless/` | Native desktop host and experimental headless host |
| `runtime/gen/`, `runtime/girhook/`, `runtime/wasmrt/` | Generated-code printing, registration and Wasmtime bindings |
| `runtime/coordinator/` | Delegation coordinator service |
| `runtime/test/`, `runtime/*_test/` | Runtime, compiler, agreement and integration tests |
| `tests/rocq/` | Executable core examples and server/proxy proofs (`OC.Examples`) |
| `std/` | OL modules; see the [library map](library.md) |
| `examples/` | Maintained teaching programs, their adapters and machine-readable catalog |
| `bench/` | Performance harnesses, frozen fixtures and explicitly recorded measurements |
| `bench/llm/` | Language-writability tasks and evaluation harness; generated runs are ignored |
| `editors/vscode/` | VS Code extension and browser language services |
| `docs/` | Current user and contributor documentation, plus the interactive tour |
| `docs/archive/` | Historical research and design records, explicitly non-normative |
| `docker/`, `scripts/`, `.github/workflows/` | Toolchains, development commands and CI |

Keep the existing language boundaries: Rocq modules use `_CoqProject`, OCaml
libraries and tests use Dune, and the editor uses npm. `ol.sh` is the Docker
entry point for the CLI; `build.sh` builds the proofs. No generated checkout,
local database, personal worktree, API transcript or Python bytecode belongs
in the tracked tree. Curated benchmark results should identify their source
revision, workload and environment. Historical results are not current speed claims.

## Build the toolchain

The shell wrappers require Bash and Docker. Run these commands from the
repository root (Git Bash or WSL on Windows):

```sh
docker build -t ol-dev:1 docker
docker build -t ol-dev:par docker/par
bash ol.sh check examples/todo/todo.ol --strict
```

`ol-dev:par` combines Rocq 9.0's toolchain with an OCaml 5.3.0+flambda switch
for the runtime. The runtime requires Dune 3.17 or newer, Zarith, SQLite3,
Digestif, Yojson, js_of_ocaml and zarith_stubs_js. The Dockerfiles specify the
packages. With a native toolchain, run `opam exec -- dune build` in `runtime/`;
the CLI is `runtime/_build/default/bin/ol.exe`. Set `OL_STD` to the absolute
`std/` path when running the compiler outside the checkout.

Committed extracted sources let the runtime build without first rebuilding
Rocq. To change a proved definition, edit its `.v` source and regenerate:

```sh
bash build.sh -j2
bash scripts/check-proof.sh tests/rocq/ServerProof.v
bash scripts/verify-delegation.sh
```

`_CoqProject` is the authoritative proof inventory. Keep the `OC.Examples`
namespace when adding proof examples under `tests/rocq/`. Do not hand-edit
the extracted `.ml` or `.mli` files. Review extraction diffs with the proof
change. The delegation verifier also checks that its extraction is identical
and each audited theorem has a closed global context.

## Check a change

```sh
python3 scripts/check-repository.py       # links, catalogs, inventories; no Docker
bash scripts/test.sh                    # runtime suite and every strict example
bash scripts/test.sh --native           # same checks in the active opam environment
git diff --check
```

The runtime suite includes compiler rejection cases, reference-versus-optimized
agreement, HTTP, storage, replication, input contracts, host effects and terminal
conformance. Tests requiring Wasmtime report their skips in the ordinary image.
Compiler changes should also run the interactive and editor suites:

```sh
bash docs/build.sh
MSYS_NO_PATHCONV=1 docker run --rm -v "$(pwd -W 2>/dev/null || pwd):/work" -w /work/runtime ol-dev:par opam exec --switch=5.3.0+flambda -- dune build @test/browser_load/fixtures
node docs/test.mjs
node --test docs/*.test.mjs
cd editors/vscode
npm ci
npm run typecheck
npm test
npm run test:browser
```

Build `ol-dev:wasm` from `docker/wasm` before `docs/build.sh`. The page can then
be served with `python3 -m http.server -d docs 8000`. The docs build fails if
the compiler build fails; it must never silently publish old compiler assets.
With a native toolchain, build the browser fixtures with
`opam exec -- dune build @test/browser_load/fixtures` in `runtime/`.

Optional integrations have their own toolchains:

```sh
docker build -t ol-dev:wasmrt docker/wasmrt
bash scripts/wasmrt.sh 'cd runtime && dune runtest'
```

The [headless host](../runtime/headless/README.md) requires Wasmtime for execution;
its unit tests also run in the standard runtime suite. The desktop macOS workflow
builds and tests the host on macOS. A Linux headless test cannot validate native
Windows/macOS windows, notifications or clipboard behavior.

## Examples and documentation

Add every `.ol` teaching source to [examples/catalog.json](../examples/catalog.json):
entry point, host, features, and any modules or clients compiled through that entry.
`python3 examples/check.py --list` checks the inventory without a compiler;
`--fresh` reproves all entries. Add meaningful multi-tick behavior tests to
`runtime/test/examples_checks.ml`, especially malformed inputs and state lifetime.
Frozen performance controls live under `bench/`, not in the teaching catalog.

Use small examples with a purpose. Cover the language across the collection;
do not force every construct into each program. Preserve contracts when
simplifying a program. Prefer named records for structured values, explicit
failure cases, and `use "std/..."` for standard modules.

The [feature map](features.md) connects syntax to examples and regression tests.
The [internals map](internals.md) connects implementation layers to proofs.
The reference describes implemented behavior and identifies experimental or
trusted boundaries. New proposals belong in a clearly labeled design document;
completed one-off plans and research notes belong in the archive. Do not turn
old audit prose into a second, contradictory specification.
