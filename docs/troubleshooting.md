# Troubleshooting & FAQ

## Installation & Runtime

### `ol: command not found` or `std/... not found`
- Confirm the release `bin/` directory is on your `PATH`, and keep the `share/outcome-lang/` directory intact relative to `bin/` (e.g., `../share/outcome-lang/std`).
- If you run a bare `ol` executable copied out of the build tree, set `OL_STD=/path/to/outcome-lang/std` and `OL_WEB_DIR=/path/to/web-assets`.

### `TLS requested, but OpenSSL (libssl) could not be loaded`
`ol run --tls-cert ... --tls-key ...` dynamically loads OpenSSL 3 at runtime without requiring compile-time OpenSSL opam packages.
- **Linux**: Install `libssl3` (`sudo apt-get install libssl3` / `dnf install openssl-libs`).
- **macOS**: Install OpenSSL 3 (`brew install openssl@3`), or point `OL_LIBSSL=/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib`.
- **Windows**: Install Git for Windows or OpenSSL 3 for Windows, or point `OL_LIBSSL=C:\path\to\libssl-3-x64.dll`. `ol.exe` looks beside itself, in System32, on the `PATH` and in Git's `mingw64\bin`, and not in the directory it runs in.

### Windows: missing `libsqlite3-0.dll`, `libgmp-10.dll`, or `wasmtime.dll`
- Prebuilt Windows release archives include all required DLLs next to `ol.exe` — keep them in the same folder as `ol.exe`.
- If you built from source with opam on Windows, run via `opam exec --switch=ol -- ...` or copy the MinGW DLLs (and `wasmtime.dll` from `$WASMTIME_DIR\lib`) alongside `ol.exe`.

### `wasmtime is not available in this build`
You ran `--sandbox`, `--cert`, or `OL_GEN_KIND=w` with an `ol` binary compiled without `WASMTIME_DIR`.
- Use an official release binary (which ships with Wasmtime linked), or rebuild with `WASMTIME_DIR` set as described in [docs/install.md](install.md).

---

## Compiler & Proofs

### `cannot prove ...` or `strict mode: outcome left to runtime monitoring`
`ol check --strict` fails whenever any declared `always`, `always next`, `key`, `answers`, or `eventually` obligation cannot be proved statically.
1. Inspect the counterexample printed by `ol check` — it gives a concrete assignment of input and state facts that violates the contract.
2. Run `ol check FILE.ol --report` to see which relations and routes are proved vs. runtime-checked.
3. Try `ol check FILE.ol --fix` (or `--stopgap`) to see verified rule or input-contract suggestions.
4. For `always next` provenance proofs, make sure the rule writing the next state retains the witnessing input fact in its body (see [docs/guide.md](guide.md)).

### `proof gave up` or `proof timed out`
- Increase the step budget with `--check-budget 5000000` or wall-clock timeout with `--proof-secs 120`.
- For reproducible CI runs unaffected by machine load, pass `--deterministic` (or `OL_DETERMINISTIC=1`).
- Simplify deeply nested disjunctive expressions or split complex views into helper relations.

### `certified backend: carried state relations must have flat columns`
`ol gen wasm` requires every `state` relation's columns to be flat types (`int`, `bool`, `str`, flat records/enums — not nested `list<...>` columns). Store list-like data normalized as separate keyed state rows instead.

---

## Server, Networking & SQLite

### `address already in use` or IPv6 binding issues
- Change the port with `--port 9090`.
- To bind IPv6 loopback only, pass `--bind ::1`. To listen on all IPv6 and IPv4 interfaces on dual-stack hosts, pass `--bind ::`.
- On Linux/Windows, `ol` sets `IPV6_V6ONLY=0` when binding `::` so IPv4 clients connect seamlessly as IPv4-mapped IPv6 addresses.

### `Transfer-Encoding` requests get `400` / `501`
Outcome Lang intentionally rejects `Transfer-Encoding` (including `chunked`) to eliminate HTTP request-smuggling classes. Send requests with an explicit `Content-Length`, or configure your reverse proxy (Nginx, Caddy, Envoy) to buffer request bodies before proxying.

### Migration refused on startup: `stored table ... has changed shape`
When you change a `state` relation's columns between versions of a program:
1. Declare `input old_name(...) from stored table_name` matching the old column types (you may declare multiple `from stored table_name` inputs with distinct shapes to upgrade directly from multiple historical versions!).
2. Add `always` / `key` premises on the stored input and write `next` rules migrating `old_name` into the new `state` relation.
3. Confirm all contracts prove cleanly with `ol check --strict`.
If existing rows in SQLite violate the stored input's `always` / `key` premises, `ol run` refuses the migration without modifying the database.

### `... is in use by another server`
Another `ol run` has this `--db` open: each keeps the whole state in memory, so two would write over each other's. Stop the other one, or use another file. The lock belongs to the process, so nothing has to be cleaned up after a crash.

### `the table ... cannot be read whole`, `... that cannot be read`, `... is missing`
The database is damaged, and `ol run` does not start on part of the state. It has changed nothing in the file. Restore a backup, or save what can be read into a new file with `sqlite3 state.sqlite .recover | sqlite3 recovered.sqlite` and start on that. To start on the damaged file without the facts that are lost, set `OL_DB_ACCEPT_LOSS=1`.

### `database is locked`
Another program (a backup, a `sqlite3` shell in a transaction) holds the database for longer than a write waits, which is 5 seconds or `OL_SQLITE_BUSY_MS`. The ticks that waited are answered with a 500, and nothing of them is kept.

---

## Certificates (`ol gen wasm` / `olverify`)

### `identity mismatch` when running `olverify`
Every `.olcert` binds the exact verifier/compiler identity (`Artifact_identity.value`). Re-generate the `.wasm` and `.olcert` with the matching version of `ol gen wasm`, and use `--expect-contract <SHA256>` from your deployment control plane to pin the approved contract.

### `--cert FILE.wasm` rejected by `ol run`
- `ol run --cert FILE.wasm` requires `--strict` and a valid `.olcert` certificate generated by `ol gen wasm` (profile `ol-carried-proved-v1`).
- The core program inside `FILE.wasm.olcert` must match the `.ol` source passed to `ol run`.
