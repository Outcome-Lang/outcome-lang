<p align="center">
  <img src="docs/assets/logo.svg" alt="Outcome Lang (OL)" width="112">
</p>

<h1 align="center">Outcome Lang (<code>ol</code>)</h1>

<p align="center">
  <strong>A verified declarative programming language built for general application development.</strong><br>
  Prolog-inspired syntax, Rust-inspired compiler diagnostics, and a proof checker extracted from Rocq — programs state their invariants and will not compile until every invariant is proved true.
</p>

<p align="center">
  <a href="https://github.com/the-rooster/outcome-lang/actions/workflows/check.yml"><img src="https://github.com/the-rooster/outcome-lang/actions/workflows/check.yml/badge.svg" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="MIT License"></a>
  <a href="https://the-rooster.github.io/outcome-lang/"><img src="https://img.shields.io/badge/playground-WebAssembly-0e7a6b.svg" alt="Interactive Playground"></a>
  <a href="https://github.com/the-rooster/outcome-lang/releases"><img src="https://img.shields.io/badge/release-v0.1.0-345ddb.svg" alt="v0.1.0"></a>
</p>

---

👉 **[Try Outcome Lang live in your browser](https://the-rooster.github.io/outcome-lang/)** — runs the real compiler, verified checkers, and verified core in WebAssembly inside your tab.

## Why Outcome Lang?

Outcome Lang (`ol`) grew out of two observations:

1. **Carving out provable lanes for coding agents.** Left unattended in imperative languages (TypeScript, Go, Rust), coding agents routinely contradict earlier design decisions, duplicate logic, and leave behind state spaces that explode into infinity — no pile of markdown instructions or unit tests truly constrains all reachable states. Rust tamed memory and thread safety with the borrow checker, but still leaves logic bugs and unintended states wide open. `ol` lets you state the invariants your system must uphold so the compiler refuses to build anything that violates them — letting both humans and coding agents move fast inside hard, machine-checked guardrails.
2. **Knowing what untrusted code will do before running it.** In multi-tenant hosting and agentic platforms, it is hugely valuable to inspect a program's invariants, input/output contracts, egress data flow, and reference-model admission cost bounds (paired with Wasmtime memory and per-call timeout ceilings) *before* executing a single request.

Under the hood, `ol`'s semantics, checkers, and code generator are mechanized in **[Rocq 9.0](https://rocq-prover.org/)** and extracted to OCaml and WebAssembly — relying only on Rocq's proof-checking kernel (zero `Admitted`, zero extra axioms).

## How It Works (in 30 Seconds)

An `ol` program processes inputs into outputs in deterministic, transactional **ticks**. Every tick has a unique request id (`rid`), reads the current state and arriving input facts, and derives outputs and next-tick state via declarative rules.

Here is a tiny program that takes an integer `num` and an `instruction` (`"+"` or `"-"`) and emits the result:

```ol
input num(rid: int, n: int)
input instruction(rid: int, instr: str)
output out(rid: int, n: int)

out(r, n + 1) :- num(r, n), instruction(r, i), i == "+".
out(r, n - 1) :- num(r, n), instruction(r, i), i == "-".
```

Read `:-` as *"emit the left side when every condition on the right holds."*

Now constrain the output to `[0, 100]` with an **`always`** invariant:

```ol
input num(rid: int, n: int)
input instruction(rid: int, instr: str)

output out(rid: int, n: int) {
  always n >= 0 && n <= 100.
}

out(r, n + 1) :- num(r, n), instruction(r, i), i == "+".
out(r, n - 1) :- num(r, n), instruction(r, i), i == "-".
```

`ol check step.ol --strict` refuses to compile, gives a concrete counterexample, and suggests a verified fix:

```text
step.ol:5:3: cannot prove this property:
    always out(rid, n) => n >= 0 && n <= 100.
  The rule at line 8 produces out facts:
    out(r, n + 1) :- num(r, n), instruction(r, i), i == "+".
  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):
    num(1, -2)
    instruction(1, "+")
  the rule at line 8 makes out(1, -1), which breaks it
  A whole tick of the program on these input facts does the same: if they can come in one
  event, this is a bug.
  Suggested fix (with it, the checker proves the property for this rule; `ol check --fix` applies it):
    line 8: add `0 <= (n + 1) && (n + 1) <= 100`
  Add a condition to the rule, or state a property of a fact it reads (always ... => ...).
```

Apply the guard (or run `ol check --fix --allow-narrowing`), and the invariant is proved across **every** possible input:

```ol
out(r, n + 1) :- num(r, n), instruction(r, i), i == "+", 0 <= (n + 1), (n + 1) <= 100.
out(r, n - 1) :- num(r, n), instruction(r, i), i == "-", 0 <= (n - 1), (n - 1) <= 100.
```

```text
ok: 3 relations, 2 rules in 1 strata (+0 next rules); verified checker accepted
proved for every run:
  5    always out(rid, n) => n >= 0 && n <= 100.   (2 rules)
```

> **Note on `--fix`:** Adding a guard like `0 <= (n + 1) && (n + 1) <= 100` proves the invariant by narrowing which inputs match (out-of-range inputs produce no `out` fact). By default, `ol check --fix` refuses silent domain-narrowing edits so neither you nor a coding agent accidentally drops requests to satisfy a proof; pass `--allow-narrowing` to opt in explicitly (and `ol check --fix` rolls back any narrowing edit that breaks `answers` totality). Pair guards with `answers` (or `route` blocks) when every request must receive an explicit response or error.

## Beyond Toys: What You Can Build in `ol`

- **Verified linear arithmetic & constructor proofs**: An untrusted exact-rational Simplex + Chvátal-Gomory cut + branch-and-bound solver produces Farkas/cut/split certificates checked in linear time by a Rocq-verified checker (`Props.lia_cert_ok`), alongside symbolic constructor disjointness for enums, `option`, `result`, and lists.
- **Persistent state & proved migrations**: Carry state between ticks in SQLite with WAL durability, and evolve schemas safely using `from stored` migration rules checked against your new invariants.
- **Cross-tick & temporal proofs**: Prove state invariants (`always`), cross-tick provenance (`always next`), uniqueness (`key`), exhaustive HTTP route response coverage (`answers`), static Wasm 62-bit integer overflow bounds (`--check-overflow`), and deadline liveness (`eventually` — e.g., every pending request reaches a result or timeout by its deadline).
- **Transactional HTTP & WebSocket backends**: Build HTTP/WebSocket servers (native IPv4/IPv6 + TLS 1.2/1.3) with typed routes, refinements (including inside `option<T>` / `list<T>`), generic functions (`fn f<T>`), sessions, egress confinement (`to net`), and SQLite WAL persistence.
- **Sandbox admission & certified WebAssembly**: Compute static reference-evaluator tick cost bounds (`CostCheck.sandbox_tick`) alongside Wasmtime linear-memory and per-call timeout ceilings for untrusted code, and emit portable cross-tick `.wasm` + `.olcert` artifacts (`ol-carried-proved-v1`, for flat-column state programs within the proved primitive subset) that any host can verify offline with `olverify` (no `.ol` source, no compiler, no signing keys) and execute inside Wasmtime (`ol run --sandbox --strict --cert`).
- **Standard library, formatter, test runner & editor tooling**: 7 core `std/*.ol` modules (`lists`, `text`, `money`, `ratelimit`, `ws`, `json`, `codestyles`), canonical formatter (`ol fmt`), declarative tick/HTTP test runner (`ol test`), plus a VS Code extension and standalone LSP (`outcome-lang-lsp`) for Neovim, Helix, and Zed.

## Ecosystem Repositories

To keep the core language, verifier, and runtime lean and focused, optional hosts and platform adapters live in dedicated repositories under the `Outcome-Lang` organization:

| Repository | Contents |
| --- | --- |
| [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop) | Native desktop host (`ol-desktop`, WebView2/WKWebView/WebKitGTK, PTY/CLI shims), `std/desktop.ol`, `std/term.ol`, `std/highlight.ol`, desktop fuzzer, and experimental `olr` renderer |
| [`Outcome-Lang/coordinator`](https://github.com/Outcome-Lang/coordinator) | Verified delegation & authority coordinator (`olcoord`), its Rocq proofs, and SQLite/HTTP service |
| [`Outcome-Lang/headless`](https://github.com/Outcome-Lang/headless) | Experimental headless OS-effect runtime (`olhost`), bundle exporter, and `std/headless.ol` |
| [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web) | Reactive browser DOM client (`ol-dom.js`, `olweb`), JS server core (`olserve`), and Cloudflare Workers + Durable Objects adapter |

## Quick Start

### 1. Install `ol` (Linux, macOS, Windows — no Docker needed)

Download a prebuilt archive from [GitHub Releases](https://github.com/the-rooster/outcome-lang/releases) and put `bin/` on your `PATH`, or build from source in minutes — see [docs/install.md](docs/install.md).

```sh
ol --version
```

### 2. Check and run the todo web app

```sh
ol check examples/todo/todo.ol --strict
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Open `http://127.0.0.1:8787`. Add, toggle, and clear todos; press `Ctrl+C` for a clean shutdown and restart to see state persist.

### 3. Emit, verify, and run a cross-tick WebAssembly certificate

```sh
# Emit a carried-state Wasm module + proof certificate:
ol gen wasm examples/migrations/after.ol after.wasm --strict

# Verify independently (no .ol source or compiler needed):
olverify after.wasm

# Run the verified binary directly in the Wasmtime sandbox:
ol run examples/migrations/after.ol --sandbox --strict --cert after.wasm --port 8787 --db after.sqlite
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
- **In-memory single-node state & pre-1.0 stability**: Active state must fit in RAM (SQLite is the durability/WAL sink), and there are no long-term stability promises yet (see [docs/stability.md](docs/stability.md)). Take it for a spin, throw your coding agent at it, break things, and open issues!

## Formal Verification & Trust Boundary

`ol`'s core semantics, checkers, optimizer passes, and certified WebAssembly backend are mechanized in **Rocq 9.0** (`theories/`, `extraction/`, 429 `.v` files).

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
