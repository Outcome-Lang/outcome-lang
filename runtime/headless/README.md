# Headless OL runtime (experimental)

The headless runtime runs an OL application through the experimental Wasm backend.
Application decisions and protocol handling belong in OL. This library provides
reusable operating-system effects; it contains no model-provider, agent-tool,
conversation, approval, or compaction policy.

Build from runtime/:

    dune build headless/main.exe headless_build/export.exe
    dune exec headless/checks.exe
    OL_STD=../std _build/default/headless_build/export.exe ../examples/headless/echo.ol /tmp/echo
    _build/default/headless/main.exe /tmp/echo.bundle --mount temp=/tmp --

Create the destination directory before exporting. Keep the generated .bundle,
.parts/, and cache/ together. OL_HOST_CACHE overrides the cache directory.
OL_HOST_TRACE=1 logs event kinds and request IDs, without arguments or content.
OL_HOST_METRICS=1 reports tick count, peak Wasm memory, and Linux peak process RSS.

## Execution and verification

std/headless.ol defines tagged events, checked raw input contracts, and effect
outputs. An application emits host_request(rid, id, operation, arguments) with
JSON arguments. The result arrives in a later tick as host_result and JSON
pointer fields in host_field. Compound values are available as JSON text;
strings are decoded strings. The event.emit operation queues an application
event with a fixed kind and a corresponding <kind>_raw input relation.

The exporter folds closed expressions and prunes rules that cannot match each
event kind/request ID. It loads one Wasm module at a time. These two optimization
passes are **not proved compiler passes**. The bundle retains the original,
unspecialized program. Before releasing any effect, the runner compares the
entire next state and output database against the extracted reference evaluator.
A trap, invalid input, exhausted evaluation fuel, or disagreement stops execution.
An exit tick suppresses all OS requests, including ones derived alongside an
error. Equal immutable reference syntax is shared without changing expressions;
the exporter checks structural equality before serializing it.

Use fixed event kinds and request IDs. Unknown event/ID combinations fail closed.
Each application must run ol check --fresh --strict as part of its build.
This verifies its declared and inferred OL properties under the input contracts;
it does not prove the behavior of processes, filesystems, HTTP servers, or SQL.
The Wasm fallback primitives remain experimental. The compiler's memo_body
is identity in Rocq; extraction memoizes pure loop-body compilation by type.

## Effect interface

| Operations | Purpose |
| --- | --- |
| system.info, environment | Process information, mounts, explicitly named environment variables |
| console.read, console.write | Bounded terminal input/output |
| json.decode, json.read | Strict JSON decoding, optional pointer selection and file byte limit |
| file.read, file.write, file.remove, file.stat, file.digest | Bounded files; writes/removals support an expected SHA-256 or missing-file precondition |
| file.list, file.search, file.mkdir | Bounded directory walking and literal search |
| blob.put, blob.capture, blob.restore | Content-addressed snapshots and compare-and-swap restoration |
| lock.acquire, lock.release | Nonblocking OS advisory locks, released on process death |
| db.open, db.query, db.script, db.batch, db.backup, db.close | SQLite with bound parameters, atomic batches, and bounded results |
| process.exec, process.run, process.collect | Shell commands or literal argv; foreground/background execution |
| process.start, socket.listen, stream.write, stream.next, stream.finish, stream.close | JSONL, text-line, or Content-Length streams; Unix sockets |
| http.request, http.start | Bounded HTTP or streamed response lines through curl |
| buffer.append, buffer.take | Bounded byte buffers |
| temp.directory, temp.remove, hash.sha256 | Owned temporary directories and hashing |

ports.ml is the canonical argument schema and bounds for each operation.
Capabilities use mount:relative/path. Traversal, NULs, and symlink components
are refused. Mounts can name existing files as well as directories. Process
execution has the permissions of the host process; capability paths are not an
OS sandbox. Run untrusted applications inside an appropriate OS/container boundary.

## Resource bounds and trusted surface

The host retains at most 8 streams, 8 databases, 8 buffers, 8 owned temporary
directories, 16 locks, and 4 background jobs. A tick has a 16 MiB Wasm memory
ceiling, a 5-second Wasm deadline, and 1,000,000 reference-evaluator fuel units.
State/output limits are 4,096/128 facts; the event queue holds at most 128 events.
Frames are at most 1 MiB; queued frames total at most 2 MiB and 128 entries.
The JSON field image is bounded by 4,096 fields and 2 MiB. Encoding overhead
counts toward these limits. Individual operations may impose smaller limits.

SQLite disables mmap and uses a 512 KiB page cache per database, bounded query
results, and a 256 MiB database ceiling. Process output is capped at 32 KiB and
process groups are cleaned up. Filesystem compare-and-swap checks prevent common
lost updates but are not a proof of atomicity against hostile filesystem races.

The OCaml runtime, extracted evaluator, Wasmtime and C bindings, JSON parser,
SQLite, curl, operating system, and compiled artifacts are trusted. Bundles are
read by the proved codec (theories/Codec.v), but compiled caches use Wasmtime
serialization: load only trusted build artifacts and keep caches outside
model-writable workspaces.

There is no Python runtime or custom Rust host. Wasmtime itself is an upstream
dependency; building its C API may require its own Rust toolchain.

