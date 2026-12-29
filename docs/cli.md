# CLI & Environment Variable Reference

Outcome Lang ships two core executables:

- `ol` — compiler, contract prover, formatter (`ol fmt`), test runner (`ol test`), HTTP/WebSocket server, and Wasm/TS generator
- `olverify` — standalone offline WebAssembly artifact certificate verifier (links neither source compiler nor Wasmtime)

*(Satellite hosts `ol-desktop`, `ol-wasm`, `olcoord`, `olhost`, and the web/Cloudflare adapters live under [`Outcome-Lang`](https://github.com/Outcome-Lang).)*

Every executable supports `--version` (`-V`) and `--help` (`-h`).

---

## `ol` Commands

### `ol check FILE [OPTIONS]`

Parse, elaborate, and check all declared contracts (`always`, `always next`, `key`, `answers`, `eventually`, egress policies, cost bounds). Flags may appear before or after `FILE`.

| Flag | Description |
| --- | --- |
| `--json` | Emit structured JSON diagnostics and proof results (including all recovered errors). |
| `--profile` | Print wall-clock phase timings (parse/elab, proof verification, cost bounds). |
| `--strict` | Fail if any declared state/output outcome remains unproved (left to runtime monitoring). |
| `--check-overflow` | Statically prove every arithmetic operation stays within Wasm 62-bit integer range `[-2^62, 2^62 - 1]` (or use `checked_add`/`checked_sub`/`checked_mul`/`checked_neg`). |
| `--sandbox` | Check untrusted sandbox requirements: cost bounds, HTTP/egress confinement, no ports/widgets, modules only from the program's directory and `std/`, no proof cache reads/writes. |
| `--admission` | Combined with `--sandbox --strict`: verify full HTTP sandbox admission (tick cost bound + Wasm startup memory ceiling) and print the deployment claim (`contract:tick_cost:memory_mib`). |
| `--fresh` | Ignore `.ol-cache/` and re-run all proofs from scratch. Use it in CI, where the source (and any `.ol-cache/` in it) comes from others. |
| `--deterministic` | Disable wall-clock proof timers so results depend strictly on step budgets (ideal for CI). |
| `--report` | Print a structured requirements summary per state relation and route/request. |
| `--show-core` | Print the lowered core rules, properties, keys, answers, and liveness obligations handed to the Rocq checkers. |
| `--bounds` | Print per-rule symbolic cost polynomials. |
| `--tick-bound` | Print the worst-case sandbox tick bound under the configured limits. |
| `--fix` | Apply compiler-suggested fixes (refuses silent domain-narrowing rule guards unless `--allow-narrowing` is passed). |
| `--allow-narrowing` | Used with `--fix`: permit adding narrowing guards to rule bodies (rolls back automatically if narrowing breaks `answers` totality). |
| `--stopgap` | Suggest (or with `--fix`, apply) explicit `checked` input contracts ruling out failing counterexamples. |
| `--check-budget N` | Case-splitter step budget per proof obligation (default `1000000`). |
| `--proof-secs S` | Wall-clock timeout per proof obligation in seconds (default `60`; `0` disables). |
| `--check-secs S` | Wall-clock limit for the whole check (parse, proofs, bounds and, for an admission, the Wasm compile). When it is up the program is refused with exit status 1: nothing is admitted, written or started. Default `300` with `--sandbox`, also with `--deterministic`; otherwise none. `0` disables. Proofs use up to `OL_PROOF_WORKERS` cores, so the CPU time is at most that many times the limit. |
| `--input-facts N` | Sandbox limit: max facts per request (default `256`). |
| `--state-facts N` | Sandbox limit: max total state facts (default `10000`). |
| `--value-size N` | Sandbox limit: max scalar/list value size (default `65536`). |
| `--int-max N` | Sandbox limit: max integer magnitude (default native `max_int`). |
| `--tick-limit N` | Sandbox limit: max admitted tick cost (default `1000000000000`). |
| `--secret NAME=HOST` | Check with a secret `ol run` will grant (below; repeatable). |
| `--memory-mib N` | Sandbox limit: Wasm linear memory ceiling in MiB (`1`–`128`, default `128`). |

### `ol run FILE [OPTIONS]`

Compile, verify, and serve an OL program over HTTP/1.1 and WebSockets.

| Flag | Description |
| --- | --- |
| `--bind ADDR` / `--host ADDR` | Listen address: IPv4 (`127.0.0.1`, `0.0.0.0`) or IPv6 (`::1`, `::`) (default `0.0.0.0`). |
| `--port N` | TCP listen port (default `8080`). |
| `--db FILE.sqlite` | Persist state in a SQLite database (WAL mode, `busy_timeout`, clean checkpoint on shutdown, automatic `from stored` migrations). Without `--db`, state is in-memory only. |
| `--tls-cert FILE` | PEM certificate chain for native TLS 1.2/1.3 (HTTPS + WSS). Must be paired with `--tls-key`. |
| `--tls-key FILE` | PEM private key matching `--tls-cert`. |
| `--strict` | Refuse to start if any declared outcome is unproved. |
| `--sandbox` | Enforce sandbox tick/state/value/memory bounds and run ticks exclusively inside Wasmtime. |
| `--cert FILE.wasm` | Requires `--strict`. Verify `FILE.wasm` + `FILE.wasm.olcert` (carried cross-tick profile `ol-carried-proved-v1`), ensure it matches `FILE`'s core program, and execute its verified Wasm bytes directly in Wasmtime. |
| `--admitted DIR` | Requires `--strict`. Load a pre-admitted program directory (bounds + Wasm cache). |
| `--dev` | Serve immediately while proving in the background; live-reload on file edits; expose dev inspector at `/_ol/debug`. |
| `--workers N` | Parallel tick worker count (default `min(8, cores)`; `1` for serial execution). |
| `--remote-workers H:P,...` | Offload batch ticks to remote `ol worker` processes (requires `--worker-key`). |
| `--worker-key FILE` | Shared secret file authenticating remote worker connections. |
| `--record LOG` | Write the state and every tick event to a new replay log file (it has users' form fields and cookies; a file it creates is readable by you only). |
| `--metrics` | Expose Prometheus metrics at `GET /_ol/metrics` (loopback clients only). |
| `--secret NAME=HOST` | Grant host environment secret `NAME` exclusively to outbound `to net` host `HOST` (or `HOST:PORT`; repeatable). A contract that sends it elsewhere is refused, with `--sandbox` or without; with `--sandbox`, so is one that uses a secret not granted. |
| `--hosts LIST` | Host names the server goes by, separated by commas; a request for any other gets a 421 (as `OL_HOSTS`). |
| `--accept-db-loss` | Start on a damaged `--db` database without the facts that cannot be read (as `OL_DB_ACCEPT_LOSS=1`). |
| `--allow-cross-origin-post` | Accept form posts and other state-changing requests that pages of other sites send (as `OL_ALLOW_CROSS_ORIGIN_POST=1`). |

Built-in endpoints on `ol run`:
- `GET /_ol/healthz` — returns `200 OK` with `{"status":"ok",...}` while the server runs; once it shuts down it accepts no connections.
- `GET /_ol/metrics` — Prometheus text metrics when `--metrics` is enabled (this machine only, and not through a proxy).
- `GET /_ol/debug` — interactive tick inspector & time travel when `--dev` is enabled (likewise).

Graceful shutdown: sending `SIGINT`, `SIGTERM`, or Windows `Ctrl+C`/`Ctrl+Break` stops accepting new connections, finishes in-flight ticks, sends WebSocket close frames, stops child ports, checkpoints and closes SQLite, and exits with status `0`.

### `ol fmt FILE... [--check] [--write]`

Format `.ol` files canonically (preserving `//` comments, raw strings, and `page`/`part` templates). Without flags, prints formatted output to stdout; `--write` (`-w`) updates files in place; `--check` exits non-zero if any file is unformatted.

### `ol test [PATH...]`

Run declarative `test "name" { ... }` blocks (`http`, `tick`, `assert`, `reject`) in `.ol` or `*.test.ol` files against the verified incremental evaluator. Without paths, discovers all `*.test.ol` files under the current directory. Test blocks are stripped from production `ol check` / `ol run` / `ol gen wasm` builds.

### `ol gen ...`

| Subcommand | Description |
| --- | --- |
| `ol gen wasm FILE [OUT.wasm] [--sandbox] [--strict] [--check-overflow] [--wasm-instr-limit N] [--allow-egress HOST] [--allow-secret NAME=HOST] [LIMITS]` | Emit a certified cross-tick WebAssembly module (`ol-carried-proved-v1`, with `load`/`step`/`dump`/`reclaim`/`ctop`) and sidecar certificate `OUT.wasm.olcert` (including verified `Flow.flow_check` egress bounds and Wasm peak memory/instruction budgets), usable with `olverify` and `ol run --cert`. |
| `ol gen ts FILE [OUT.ts]` | Generate a typed TypeScript client for `FILE`'s HTTP routes and WebSocket protocol. |

### `ol verify FILE.wasm [OPTIONS]`

Verify a `.wasm` artifact and its `.olcert` certificate (same flags and offline checks as `olverify`).

### `ol instances MANIFEST --sandbox --strict --key-file FILE [OPTIONS]`

Host many admitted programs over private HTTP ([hosting runtime](hosting-runtime.md)). Takes the sandbox limits the programs were admitted with, and:

| Option | Description |
| --- | --- |
| `--port N`, `--bind HOST` | Where to listen (default `127.0.0.1:8080`). |
| `--key-file FILE` | The operator key every request must carry (at least 32 characters). |
| `--idle-seconds S` | Close an instance not used for that long (default `60`). |
| `--max-warm N` | Programs loaded at once (default `8`), each in a worker process. |
| `--shared-process` | Run every program inside the host process instead: less memory, but one program's slow load or crash is everyone's. Always so on Windows. |
| `--tls-cert FILE`, `--tls-key FILE` | Serve HTTPS. |
| `--hosts LIST`, `--allow-cross-origin-post`, `--accept-db-loss` | As for `ol run`, for every deployment. |

### `ol worker FILE --worker-key FILE [--listen [HOST:]PORT] [--workers N]`

Run a remote tick worker serving an `ol run --remote-workers` coordinator.

### `ol replay FILE LOG [--against OLD.ol]`

Deterministically replay a recorded event log against `FILE` (optionally comparing outputs and final states against `OLD.ol`).

---

## `olverify`

Standalone offline artifact verifier (links neither the OL source parser/elaborator nor Wasmtime):

```sh
olverify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] \
  [--show-contract] [--check-budget N] [--timeout SECONDS] \
  [--sandbox --input-facts N --state-facts N --value-size N --int-max N \
   --tick-limit N --memory-limit-mib N --wasm-instr-limit N \
   --allow-egress HOST --allow-secret NAME=HOST]
```

Verifies cross-tick carried (`ol-carried-proved-v1`, certificate v6) artifacts, including `Flow.flow_check` information-flow proofs, egress manifests, and recomputed Wasm peak memory / instruction budgets. `--show-contract` prints what was proved, egress destinations and allowed data sources, resource bounds, and input premises.

---

## Satellite Ecosystem Tools

The following optional hosts and tools live in dedicated repositories under the `Outcome-Lang` organization:

- **`olcoord`** (verified delegation authority coordinator): [`Outcome-Lang/coordinator`](https://github.com/Outcome-Lang/coordinator)
- **`ol-desktop` / `ol-wasm`** (native WebView2/WebKit/WebKitGTK desktop host & terminal emulator): [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop)
- **`olhost`** (experimental headless OS-effect runtime): [`Outcome-Lang/headless`](https://github.com/Outcome-Lang/headless)
- **`ol-cloudflare`** (writes a program as a Cloudflare Worker), **`ol-dom.js`** and **`olweb`**: [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web)

---

## Environment Variables

| Variable | Effect |
| --- | --- |
| `OL_STD` | Override directory searched for `use "std/..."` imports. |
| `OL_WEB_DIR` | Override directory searched for browser runtime assets (`ol-dom.js`, `olweb.bc.js`, `olserve.bc.js`). |
| `OL_PORTS` | Directory whose `olnet.py` is the `%net` port script, instead of the one that comes with `ol`. |
| `OL_PORT_ENV` | Environment variables port handlers get besides the usual ones: `NAME`, `PORT:NAME` or `*`, separated by commas (`docs/language.md`, Ports). |
| `OL_PORT_RESTARTS` | How many times in a row a failing port handler is started again (default `20`). |
| `OL_MAX_PORT_QUEUE` | Bytes that may wait for a port handler that does not read (default 64 MiB). |
| `OL_NET_ALLOW_PRIVATE` | The loopback/private hosts sandboxed `to net` requests may reach (e.g., a local `olcoord`), as the contracts' URLs have them, separated by commas: `127.0.0.1:8799,db.lan`. `1` allows every one. |
| `OL_NET_REWRITE` | Comma-separated `src=dst` URL prefix rewrites applied by `olnet.py` to `to net` contracts (e.g. `https://api.example.com=http://127.0.0.1:8080` for staging or local mocks), preserving secret grants and URL validation. |
| `OL_NET_ALLOW_HTTP_SECRETS` | The hosts `to net` secrets may go to over plain `http://`, as the contracts' URLs have them, separated by commas (`processor.internal`): private names that never cross a network. `1` allows every one, for local tests. HTTPS is required by default: when a contract is compiled (except to `localhost`, `127.0.0.1` and `[::1]`), and, in a sandbox, for every request that carries one. |
| `OL_ALLOW_CROSS_ORIGIN_POST` | Set to `1` for the effect of `--allow-cross-origin-post`. |
| `OL_DB_LOCK` | `off`: do not lock the `--db` database against a second server. |
| `OL_DB_ACCEPT_LOSS` | `1`: start on a damaged `--db` database without the facts that cannot be read (default: do not start). |
| `OL_SQLITE_BUSY_MS` | How long a write waits for another program that holds the database (default `5000`). |
| `OL_HOSTS` | Host names the server goes by, separated by commas; a request for any other gets a 421 (default: any name). |
| `OL_WS_ALLOW_CROSS_ORIGIN` | Set to `1` to accept WebSockets from pages of other sites (not with `--sandbox`). |
| `OL_PYTHON` | Override Python interpreter used to launch `olnet.py` (`python3` / `python`). |
| `OL_LIBSSL` | Explicit path to OpenSSL 3 `libssl` shared library (`libssl.so.3`, `libssl.3.dylib`, `libssl-3-x64.dll`) for `--tls-cert`/`--tls-key`. |
| `OL_WS_PING_SECS` | WebSocket server ping keepalive interval in seconds (default `30`; `0` disables). |
| `OL_WS_MESSAGE_SECS` | Seconds a WebSocket message has to come whole (default `30`; `0` for no limit). |
| `OL_MAX_FIELDS` | Most form fields, headers or cookies in a request (default `2000`). |
| `OL_MAX_CONNS_PER_ADDR` | Most connections one address may have open (default: no limit; not useful behind a proxy). |
| `OL_MAX_BODY`, `OL_MAX_CONNS`, `OL_MAX_TOTAL_INBUF` | Most bytes in a request's body (8 MiB), open connections (10000, or what `ulimit -n` leaves), and bytes unfinished requests and WebSocket messages hold together (256 MiB). |
| `OL_CODESTYLES` | The source policy (`codestyles.ol`) to check programs against, instead of the nearest one above the entry point. The only policy a `--sandbox` compile runs. |
| `OL_NO_CACHE` | Set to `1` to disable reading/writing `.ol-cache/` proof cache files. |
| `OL_CACHE_KEY_FILE` | File holding the key proof cache files are signed with (default `ol/proofcache.key` in the user's configuration directory, made when missing). Files signed with another key are proved again. |
| `OL_CACHE_KEY` | That key itself (at least 32 characters), for machines that share a cache. |
| `OL_PROOF_WORKERS` | Number of parallel proof worker processes during `ol check`. |
| `OL_PROOF_SECS` | Default per-obligation proof wall-clock timeout in seconds (default `60`). |
| `OL_CHECK_SECS` | The same as `--check-secs`, for every `ol check`, `run`, `gen`, `worker` and `replay`. |
| `OL_WASM_MAX_MEMORY` | Most bytes of memory one Wasm instance may have, outside a sandbox (default 1 GiB). A value that is not a positive number is an error. |
| `OL_WASM_TIMEOUT_MS` | Processor time one Wasm call may take, outside a sandbox (default `5000`; `0`: no limit). A call ends in any case after ten times that. |
| `OL_WASM_CACHE_SHARED` | Set to `1` to read and write compiled modules and admitted artifacts in a directory that others own or can write: whoever can write there can then run code as this user. |
| `OL_LIVE_SECS` | CPU timeout for liveness (`eventually`) certificate search. |
| `OL_DETERMINISTIC` | Set to `1` to disable wall-clock proof timeouts (same as `--deterministic`). |
| `OL_GEN` | Execution backend selector: `0` (interpreter), `1` (compiled/Wasm), `check` (differential check against interpreter). |
| `OL_GEN_KIND` | Compiled backend kind (`w` for Wasmtime). |
| `OL_WASM_LIB` | Wasm primitive library profile (`proved`, `proved_ins`, `bench`). Ignored by `ol gen wasm` / `olverify`. |
| `OL_WASM_SKIP` | Enable skip-path Wasm compilation (`1` or `proved`). |
| `OL_WASM_DELTA` | Enable delta-plan Wasm compilation (`1`). |
| `OL_WASM_EXTREMA` | Enable extrema index optimization (`1`). |
| `OL_WASM_SYMBOLS` | Enable symbol-column involution (`1`). |
| `OL_WASM_RECLAIM` | Enable carried-memory reclamation (`1`). |
| `OL_WASM_RECLAIM_MODE` | Reclaim strategy (`module` or `host`). |
| `OL_WASM_SIMP` | Set to `1` to simplify the generated code before it is compiled to Wasm (`theories/GirSimp.v`). |
| `OL_WASM_LOOKUP` | Set to `1` to search a sorted table once, not twice, for the rows with a key (`theories/GirLookup.v`). |
| `OL_DEMAND` | Set to `1` to evaluate views only for the keys a tick asks about (`theories/Demand.v`). Not used in a sandbox, with `--cert` or with remote workers. |
| `OL_REUSE` | Set to `1` to answer a repeated request from the outputs kept for it while the state is unchanged (`theories/Reuse.v`); `check` also runs the tick and stops the server if they differ. Not used in a sandbox, with `--cert` or in dev mode. |
| `OL_DESKTOP` | Build-time flag (`1`) enabling `ol-desktop` compilation in Dune. |
| `OL_PLAYGROUND` | Build-time flag (`1`) enabling `olplay` browser playground compilation in Dune. |
| `WASMTIME_DIR` | Build-time path to pinned Wasmtime C API headers and library. |
