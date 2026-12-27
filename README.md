<p align="center">
  <img src="docs/assets/logo.svg" alt="Outcome Lang (OL)" width="112">
</p>

<h1 align="center">Outcome Lang (<code>ol</code>)</h1>

<p align="center">
  <strong>A language for writing programs with verifiable properties.</strong><br>
  You state what must always be true. The compiler proves it for every possible input, or shows you an input that breaks it.
</p>

<p align="center">
  <a href="https://github.com/the-rooster/outcome-lang/actions/workflows/check.yml"><img src="https://github.com/the-rooster/outcome-lang/actions/workflows/check.yml/badge.svg" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="MIT License"></a>
  <a href="https://the-rooster.github.io/outcome-lang/"><img src="https://img.shields.io/badge/playground-WebAssembly-0e7a6b.svg" alt="Interactive Playground"></a>
  <a href="https://github.com/the-rooster/outcome-lang/releases"><img src="https://img.shields.io/badge/release-v0.1.0-345ddb.svg" alt="v0.1.0"></a>
</p>

---

**[Try it in your browser](https://the-rooster.github.io/outcome-lang/)**: the real compiler and proof checker, running in your tab.

## A program and its properties

Say you are writing a jetpack for a game. It must never push a player harder than 500:

```ol
input use(rid: int, power: int)

output push(rid: int, force: int) {
  always force >= 0 && force <= 500.
}

push(r, power * 10) :- use(r, power).
```

A program reads **input** tables and writes **output** tables. Read `:-` as "is produced when": each `use` produces a `push` ten times as strong. `always` states a property.

This program breaks its property, and `ol check jetpack.ol --strict` refuses it with an example:

```text
jetpack.ol:4:3: cannot prove this property:
    always push(rid, force) => force >= 0 && force <= 500.
  The rule at line 7 produces push facts:
    push(r, power * 10) :- use(r, power).
  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):
    use(1, -1)
  the rule at line 7 makes push(1, -10), which breaks it
  ...
  Suggested fix (with it, the checker proves the property for this rule; narrows this rule's domain — `ol check --fix --allow-narrowing` applies it):
    line 7: add `0 <= (power * 10) && (power * 10) <= 500`
```

Add the condition, or let `ol check jetpack.ol --fix --allow-narrowing` add it:

```ol
push(r, power * 10) :- use(r, power), 0 <= (power * 10) && (power * 10) <= 500.
```

```text
proved for every run:
  4    always push(rid, force) => force >= 0 && force <= 500.   (1 rule)
```

That holds for every input, not only the ones a test tried. With the condition, a use that would push too hard produces nothing. `--fix` makes you ask for that with `--allow-narrowing`, so a request is never dropped quietly. To require an answer to every request, state that too, with `answers`.

## Properties that travel with the program

Compile the jetpack, and you get a small WebAssembly file and a certificate:

```sh
ol gen wasm jetpack.ol jetpack.wasm --strict    # writes jetpack.wasm and jetpack.wasm.olcert
olverify jetpack.wasm --show-contract           # needs neither the source nor the compiler
```

```text
relations:
  input use(int, int)
  output push(int, int)
proved of every tick:
  always push(rid, force) => ((0 <= force) && (force <= 500))
```

Whoever receives the file can check the proof and read the limits before running it. If one byte of the file changes, `olverify` refuses it.

The program cannot open a file, a socket or a clock. The WebAssembly module imports nothing from its host. All it can do is fill its output tables, and the host decides what they mean: `push` moves a player in a game, and `response` answers a request on a server.

So the same language, checker and proofs serve hosts that have little else in common:

- **Game mods and items.** An item states the most it can do. Each game, or each region of one game, compares that with its own limits and lets the item in or keeps it out.
- **Vibe coding platforms.** People and agents write apps that nobody reviews line by line. The author's agent gets a concrete counterexample to fix. The platform checks each upload again, with a bound on what a request can cost, and trusts neither the author nor the agent.
- **Plugins and agent tools.** A customer's extension says what it reads, and which hosts it may send what to (`to net`). You approve that contract instead of the code.
- **Your own apps.** A web app with its routes, pages and database in one program, where a missing reply or a duplicate key is a compile error.

### Where programs run

| Host | How |
| --- | --- |
| HTTP and WebSocket server, with SQLite and TLS | `ol run` |
| Server for programs you don't trust | `ol run --sandbox`, or `ol instances --sandbox` for many |
| Inside your own game, app or service | `ol gen wasm`, and any WebAssembly runtime |
| Browser pages, Cloudflare Workers | [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web) |
| Desktop apps | [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop) |

A program moves between hosts that give it the same tables. A web app and a game item have different ones, so an app does not become a mod, and each host accepts a different part of the language. [Tradeoffs](#tradeoffs--current-status) lists the limits that matter most.

## What you can state and prove

- **Limits and rules** (`always`): bounds on amounts, allowed statuses, who may see what. A solver looks for the proof, and a small checker that is itself proved correct accepts or refuses it.
- **Changes over time** (`always next`, `eventually`): a deleted note stays deleted, and every job finishes or times out by its deadline.
- **One of each, and none missing** (`key`, `answers`): one row per name, and exactly one reply per request.
- **What leaves the program** (`to net`): which hosts it calls, and which data each request may depend on.
- **Cost and overflow** (`--sandbox`, `--check-overflow`): a bound on the work of one step, and arithmetic that stays in range.
- **Changes of format** (`from stored`): a new version takes over the old data, checked against the new version's properties.

It comes with a [standard library](docs/library.md), a formatter (`ol fmt`), a test runner (`ol test`), a VS Code extension and a language server for other editors.

## Other repositories

| Repository | Contents |
| --- | --- |
| [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web) | Browser client, JavaScript server core, and the Cloudflare Workers adapter |
| [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop) | Native desktop host for Windows, macOS and Linux |
| [`Outcome-Lang/coordinator`](https://github.com/Outcome-Lang/coordinator) | Verified service for delegating authority between agents |
| [`Outcome-Lang/headless`](https://github.com/Outcome-Lang/headless) | Experimental runtime for programs that act on the operating system |

## Quick Start

### 1. Install `ol`

On Linux and Windows, download an archive from [GitHub Releases](https://github.com/the-rooster/outcome-lang/releases) and put its `bin/` on your `PATH`. On macOS, build from source for now. Neither needs Docker: see [docs/install.md](docs/install.md).

```sh
ol --version
```

### 2. Check and run the todo web app

The examples are in this repository, not in the release archives:

```sh
git clone https://github.com/the-rooster/outcome-lang && cd outcome-lang
ol check examples/todo/todo.ol --strict
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Open `http://127.0.0.1:8787`. Add, toggle and clear todos. Press `Ctrl+C` and start it again: they are still there.

### 3. Run a certified program

```sh
# Compile it, with a proof of its properties and a bound on its cost:
ol gen wasm examples/migrations/before.ol before.wasm --sandbox --strict

# Check it again, as someone who has only the .wasm and .olcert files:
olverify before.wasm --sandbox

# Serve exactly those verified bytes in the Wasmtime sandbox:
ol run examples/migrations/before.ol --sandbox --strict --cert before.wasm --port 8787 --db before.sqlite
```

### 4. Serve with IPv6 & native TLS 1.2/1.3

```sh
ol run app.ol --bind :: --port 8443 --tls-cert fullchain.pem --tls-key privkey.pem --db app.sqlite
```

`GET /_ol/healthz` reports readiness; `SIGINT`, `SIGTERM`, and Windows `Ctrl+C` drain active ticks, close WebSockets, checkpoint SQLite WAL, and exit cleanly.

## Tradeoffs & Current Status

Outcome Lang is **v0.1.0** — young, ambitious, and moving fast. Be honest with yourself about the tradeoffs and exact proof boundaries before picking it up:

- **Not for floating-point or physics workloads**: `ol`'s checkers reason over discrete atoms and exact integers. Floating-point math is not a good fit (and isn't built in today; see [ROADMAP.md](ROADMAP.md)).
- **Proof-branch blowups can happen**: Checking all possible execution branches at compile time is harder than running a typechecker. Complex rules with many disjunctive branches can slow down proof checking; `ol` warns about slow obligations and caches proofs per obligation in `.ol-cache/`, though structuring rules cleanly still matters.
- **Static proofs vs. runtime monitors**: `always`, `always next`, `key`, `answers`, `eventually`, and `to net` egress contracts are proved statically (with `always` over `state` constrained to a single row's own columns, and folds, strings, lists, and non-linear arithmetic treated as opaque). `foreign ... references`, `promise ... => next`, `limit`, and `checked` outcomes are enforced at runtime by verified monitors rather than static proofs.
- **Wasm & `--sandbox` proof boundaries**:
  - Core semantics and proofs operate over unbounded exact integers (`Z`), while the Wasm backend narrows integers to 62-bit (`in_range_62`) and traps on overflow, linear-memory exhaustion, or per-call timeout. Use `ol check --check-overflow` (and `checked_add`/`checked_sub`/`checked_mul`/`checked_neg`) to prove Wasm 62-bit arithmetic stays in range at compile time. End-to-end Wasm theorems (`GirWasmEndToEnd`, `CarriedArtifactSound`) prove soundness on **normal return** (partial correctness); in `--sandbox`, traps terminate the instance/server before commit.
  - Sandbox admission cost bounds (`CostCheck.sandbox_tick`) bound abstract work units of the **reference incremental evaluator**, not Wasm instruction counts or host RSS; Wasmtime enforces separate runtime linear-memory (≤128 MiB) and ~100 ms per-call ceilings.
  - Default Wasm execution uses `WasmLib.mixed_lib` (with unproved benchmark primitive fallbacks); only `ol gen wasm` / `olverify` (`ol-carried-proved-v1`) and `OL_WASM_LIB=proved` are covered by the end-to-end Wasm proofs, and `ol-carried-proved-v1` requires flat state columns, excludes page primitives, and enforces explicit certificate node caps (large inlined helpers such as `std/json.ol` can exceed them).
- **Not every program can be certified or sandboxed yet**:
  - Certificates (`ol gen wasm`) cover a subset of the language, and larger programs exceed the certificate's size limit: the todo app does. `ol check` still proves the properties of such programs, and `ol run --sandbox` can still run them.
  - A certificate made with `--sandbox` also carries a bound on the worst case of one request, and is refused above a limit. The default is tight: many of the bundled examples need lower fact limits (`--state-facts`, `--input-facts`) or a higher `--tick-limit`.
  - The HTTP sandbox does not accept `checked` input contracts. In a certificate they are premises: a host that embeds the module must enforce them on every call.
- **In-memory single-node state & pre-1.0 stability**: Active state must fit in RAM (SQLite is the durability/WAL sink), and there are no long-term stability promises yet (see [docs/stability.md](docs/stability.md)). Take it for a spin, throw your coding agent at it, break things, and open issues!

## Formal Verification & Trust Boundary

`ol`'s core semantics, checkers, optimizer passes, and certified WebAssembly backend are mechanized in **Rocq 9.0** (`theories/` and `extraction/`, 426 `.v` files).

- **Zero `Admitted`, zero extra axioms**: CI enforces `Closed under the global context` on all audited theorems across `extraction/CoreAssumptions.v`, `extraction/ArtifactAssumptions.v`, and `extraction/WasmBackendAssumptions.v` via [`scripts/check-assumptions.py`](scripts/check-assumptions.py).
- **Explicit TCB**: The surface frontend/elaborator (`runtime/lang/`), Wasm binary encoder (`WasmSubEncode.encode`), default `WasmLib.mixed_lib` fallbacks, Wasmtime, and native HTTP/TLS/SQLite/net-port host glue remain outside the proved kernel. See [SECURITY.md](SECURITY.md) and [docs/proof-stack.html](docs/proof-stack.html) for the full trust boundary.

## Documentation

| Document | Topic |
| --- | --- |
| [docs/install.md](docs/install.md) | Native installation (Linux, macOS, Windows), opam, and source builds |
| [docs/guide.md](docs/guide.md) | Step-by-step first app tutorial |
| [docs/language.md](docs/language.md) | Complete language & contract reference |
| [docs/cli.md](docs/cli.md) | CLI commands (`ol`, `olverify`) and environment variables |
| [docs/library.md](docs/library.md) | Standard library (`std/*.ol`) |
| [docs/artifact-certificates.md](docs/artifact-certificates.md) | Cross-tick Wasm artifact certificates (`ol-carried-proved-v1`) |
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

Outcome Lang is licensed under the [MIT License](LICENSE). Third-party notices are listed in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
