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
| `runtime/core/`, `runtime/wasmsub/` | Committed extracted OCaml, regenerated from Rocq |
| `runtime/src/`, `runtime/artifact/` | HTTP host, storage, scheduling, replay and artifacts |
| `runtime/play/` | Interactive browser tour compiler (`olplay`) |
| `runtime/girhook/`, `runtime/wasmrt/` | Wasmtime bindings, carrier dispatch and compiled execution |
| `runtime/certificate/` | Standalone `olverify` certificate verifier |
| `runtime/test/` | Runtime, compiler, agreement and integration tests |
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

Outcome Lang builds **natively on Linux, macOS, and Windows** (OCaml 5.3 via opam;
no Docker required for compiler/runtime development). See [docs/install.md](install.md)
for platform-specific setup including Wasmtime and `ol-desktop`.

```sh
# Native runtime build (Linux / macOS / Windows opam switch)
opam install -y dune zarith sqlite3 digestif yojson
# Optional for interactive browser client bundles (`serve client`):
opam install -y js_of_ocaml-compiler js_of_ocaml zarith_stubs_js

dune build --root runtime
./runtime/_build/default/bin/ol.exe check examples/todo/todo.ol --strict
```

Optional Docker images (`docker/Dockerfile`, `docker/par`, `docker/wasmrt`, `docker/wasm`,
and the self-contained production image `docker/release/Dockerfile`) are also provided
if you prefer containerized Rocq or Wasmtime environments:

```sh
docker build -t ol-dev:1 docker
docker build -t ol-dev:par docker/par
bash ol.sh check examples/todo/todo.ol --strict
```

Committed extracted sources let the runtime build without first rebuilding
Rocq. To change a proved definition, edit its `.v` source and regenerate with Rocq 9.0:

```sh
bash build.sh -j2
python3 scripts/check-assumptions.py
bash scripts/check-proof.sh tests/rocq/ServerProof.v
```

`_CoqProject` is the authoritative proof inventory. Keep the `OC.Examples`
namespace when adding proof examples under `tests/rocq/`. Do not hand-edit
the extracted `.ml` or `.mli` files. Review extraction diffs with the proof
change. `scripts/check-assumptions.py` is enforced in CI and verifies zero
`Admitted`/`Axiom` declarations and `Closed under the global context` for every
audited theorem in `extraction/*Assumptions.v`.

## Check a change

```sh
python3 scripts/check-repository.py       # links, catalogs, inventories; no Docker
bash scripts/test.sh                    # runtime suite and every strict example
bash scripts/test.sh --native           # same checks in the active opam environment
git diff --check
```

The runtime suite includes compiler rejection cases, reference-versus-optimized
agreement, HTTP, storage, the codec, remote workers, input contracts, host effects and terminal
conformance. Tests requiring Wasmtime report their skips in the ordinary image.
Compiler changes should also run the interactive and editor suites:

```sh
bash docs/build.sh
node docs/test.mjs
cd editors/vscode
npm ci
npm run typecheck
npm test
npm run test:browser
```

Build `ol-dev:wasm` from `docker/wasm` before `docs/build.sh`. The page can then
be served with `python3 -m http.server -d docs 8000`. The docs build fails if
the compiler build fails; it must never silently publish old compiler assets.

Optional Wasmtime integration:

```sh
docker build -t ol-dev:wasmrt docker/wasmrt
bash scripts/wasmrt.sh 'cd runtime && dune runtest'
```

Satellite hosts (`desktop`, `coordinator`, `headless`, `web`/Cloudflare) are maintained in separate repositories under the `outcome-lang` organization.
or `ol-wasm --incremental APP.olapp [DIRECTORY]`. Both compile the client and
its optional terminal program ahead of time. Each portable module carries its
relation schemas and incremental store layout. The desktop host reads them
automatically. Run `ol-wasm --prepare --incremental APP.olapp [DIRECTORY]`
on the target platform to verify the selected modules and warm its native cache.

The GUI-independent compiler is `ol-wasm APP.olapp [DIRECTORY]`. Use
`ol-wasm --prepare APP.olapp DIRECTORY` to prepare the native Wasmtime cache on
another platform without regenerating portable modules. Module filenames bind
them to the exact program and fuel. `.native-PLATFORM/` is a trusted native-code
cache, suitable for shipping as part of the application, not for accepting code
from an untrusted cache directory. Each terminal has its own instance; compiled
modules are shared. Speculative page ticks can be discarded and restored.

The desktop extension is part of the mixed backend's **tested, trusted surface**.
It adds structured boundary values (products, sums and lists), `upper`,
`slice_chars`, heterogeneous sum equality, compiler-local representation
optimization, function outlining/deduplication and local lifetime allocation.
These additions are not covered by the existing flat-boundary compiler theorem.
The extracted core and `OL_WASM_LIB=proved` paths retain their existing contracts.
`desktop_wasm_checks` compares instructions with the extracted compiler and tests
local allocation, structured codecs, two independent instances, discarded ticks
and reclamation against the native evaluator. The established codec, primitive,
carried-state and proved-only tests remain separate regression gates.

`bench/tbench.exe APP.olapp` can run either desktop backend over identical
synthetic terminal workloads. It reports process CPU time and peak resident
memory, including Wasmtime allocations; OCaml heap sizes alone omit them.
`TB_CHECK=1` compares every tick with the reference and exits nonzero on mismatch.
These measurements exclude the WebView and child processes.

Structured carried steps retain their scratch arena until reclamation. They
leave no relocation gap, and reclaim after the arena exceeds four times the
last loaded live image (at least 4 MiB); flat carried steps keep their existing
policy. This avoids repeatedly copying large terminal histories on each tick.
Cached native modules are loaded from files without copying their full image
through the OCaml heap. Replace cache files atomically; Windows can refuse to
replace a file while its code is mapped, which the best-effort cache tolerates.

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
