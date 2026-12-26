# HTTP pages and cached sandbox admission

This extension adds HTTP rendering of `page {}` and `part {}` without a client
program. Declare `output page_response(rid: int, status: int) { key rid. }` and
emit it from a route. The runtime renders that tick's `node`, `text` and `attr`
facts as HTML after the tick commits. The template owns the complete `html`,
`head` and `body` tree. Dynamic text and attribute values are escaped; invalid
graphs, inline scripts, event attributes and active URLs are refused. An external
script must have a local `src`, and sandbox pages cannot emit script elements.
The renderer has independent depth, element-count and response-size bounds.

Anonymous elements inside a shared part are scoped to its expansion site.
`#_[key]` gives an anonymous repeated element a key. Explicit `#name[key]`
identifiers retain their event names for existing browser programs.

Routes normally receive their own required `answers` outcomes. An explicit,
required `answers request(rid)` over exactly the HTTP reply relations already
covers every decoded, malformed and unknown request; the compiler avoids
generating duplicate route outcomes in that case. A `checked` outcome does not
enable this optimization.

## Operator-owned admission artifacts

`ol check FILE --sandbox --strict --fresh --emit-admitted DIRECTORY` writes a
freshly checked server program. `ol run FILE --sandbox --strict --admitted
DIRECTORY` loads it without proving the source again. Supply exactly the same
sandbox limits and secret grants to both commands. Loading verifies the compiler
identity before decoding, the artifact digest, source and imported dependency
digests, policy ancestry, entry path and limit profile. A source policy named by
`OL_CODESTYLES` is checked at admission, and not again when the artifact is loaded.

`program.admitted` is a manifest in the proved codec (`theories/Codec.v`), not a
serialized program: what admission was for, the result of every proof obligation
the admission compile asked the verified checker (keyed by this compiler's
identity, as the proof cache keys them), a digest of what that compile produced,
and the cost data below. Loading parses and elaborates the source again with every
obligation answered from those results, so nothing is proved twice, and fails
closed unless the compile produces exactly what admission produced. No program
value is decoded from the file. Runtime input,
state, response and storage enforcement still runs. Admission also computes and
checks the reference evaluator's cost plan against the tick budget. Its finite
symbol assignment, keys and limits are saved as plain data; native closures are
never serialized. A cold load rebuilds the cheap plan structure and binds those
symbols without repeating static cost analysis. The executable identity and
limit checks cover this cache just like the program and Wasm artifacts.

**The directory is trusted operator input, like the compiler executable.** Its
proof results are trusted as a proof cache is, and it holds Wasmtime's compiled
native code, which Wasmtime loads without checking it. So `ol` reads and writes
`program.admitted` and the compiled files (`.wasm-cd`, `.cwasm`) only in a
directory that belongs to this user or root and that no one else can write; on
Windows its owner and access list decide. `OL_WASM_CACHE_SHARED=1` waives that,
and then you answer for whoever can write there. Each file is read once and
checked against its own SHA-256. The digest
detects corruption; it is not a signature proving who wrote the artifact. Never
accept uploaded artifacts or let a tenant write this directory. The intended
deployment is a fresh isolated admission builder, then an immutable artifact
volume mounted read-only in workers. A cache mismatch fails closed and requires
fresh admission. These artifacts are not portable across compiler binaries.

### Checking before upload, and claims

`ol check FILE --sandbox --strict --admission [LIMITS] [--memory-mib N]` is the
whole admission without writing an artifact: the tick bound under the limits,
the HTTP instance profile the host enforces at wake (no ports, network
contracts, browser clients, clock or socket events; only HTTP reply outputs),
and a host Wasm module that starts within the memory ceiling. Plain
`ol check --sandbox --strict` proves the outcomes but does **not** apply the
tick limit or the instance profile. On success it prints

```text
deployment claim: contract=<sha256> tick_cost=<W> memory_mib=<N> claim=<sha256>:<W>:<N>
```

A client submits that claim with its source. The operator's builder adds
`--admission --expect-contract SHA --claim-tick-cost W --memory-mib N` to its
own `--emit-admitted` command. Admission recomputes the program/contract digest
and the tick bound from the uploaded source and fails with `certificate
mismatch` when the digest differs or the bound is above the claim; nothing in a
claim is used as evidence. The memory ceiling (1–128 MiB, never above the host
cap) is recorded in the admitted artifact, and both `ol run --admitted` and
`ol instances` instantiate that deployment's Wasm store with it. The digest is
the one `ol gen wasm --sandbox` certificates carry
([artifact certificates](artifact-certificates.md)). Admitted artifacts are now
`OL-ADMITTED-4`; earlier ones require fresh admission.

A program that makes outbound requests (`to net`), or has ports or widgets, is
not admitted: neither `--admitted` nor the instance host could start it.

### What an admission may cost

The author of an uploaded program chooses how much there is to check, so both
its time and its size are limited:

- **Time.** With `--sandbox` the whole check, from parsing to the native
  compile, ends after 300 seconds with a refusal and exit status 1.
  `--check-secs S` (or `OL_CHECK_SECS`) changes that; 0 removes it. The largest
  example here takes 2.4 seconds. It is wall time: proofs run on up to
  `OL_PROOF_WORKERS` processors, so limit the builder's processors as well.
- **Size.** Before Cranelift sees a module it may have at most 16 MiB, and one
  function at most 1 MiB, in a sandbox (128 MiB and 8 MiB elsewhere). The largest
  modules among the examples and benchmarks have 0.6 MB, their largest function
  99 KB. Programs whose `fn`s, `let`s or types stand for too much code are refused
  earlier, where they are expanded.
- **Memory.** `--check-mb` limits the compiler's heap, not Cranelift's: give the
  builder a container limit.

## Wasm-only sandbox execution

Sandbox checks keep the OCaml collector's free-space reserve at most 30%
through proof checking, Wasm generation and cost analysis, restoring the
caller's setting afterwards. Large generated instruction trees are collected
before entering Wasmtime, whose native allocations do not trigger OCaml GC.
Wasmtime compiles functions sequentially so admission memory does not scale
with the host's CPU count. These choices change compilation resources, not
proof obligations, generated program behavior or admission quotas.

The proof scheduler builds and checks at most 128 obligations per prefetch
batch. Generated UI keys can involve many thousands of rule pairs; retaining
all their program slices at once consumed much more memory than checking them.
Batching preserves verified results, cache isolation and the shared deadline;
obligations not prefetched are still checked normally when required.

`ol run --sandbox` and `ol instances --sandbox --strict` execute compiled Wasm.
They require a Wasmtime-enabled runtime (included in official release binaries,
or built with `WASMTIME_DIR` set; `ol.sh --sandbox` selects `ol-dev:wasmrt` when
running via Docker).
No `OL_GEN`, `OL_GEN_KIND` or `OL_SANDBOX_WASM` setting is required. Admission
caches both generated Wasm and Wasmtime's compiled module in the admitted
directory; workers reuse that operator-owned, read-only directory. Unsupported
programs fail admission. Each instance has its own Wasm memory, capped at
128 MiB, and about 100 ms of processor time per Wasm call (at most one second in
all, however busy the machine is). The rows a call returns are decoded by the
host, up to 16 MiB of them. A store holds one instance, one memory and no table,
and Wasmtime accepts only the Wasm features the compiler emits.

There is no OCaml reference evaluation or interpreter fallback of a tick on this path,
including when `OL_GEN=check` is inherited from the environment. (A source policy
named by `OL_CODESTYLES` does run in the reference evaluator, when a program is
compiled or admitted, not when an artifact is loaded.) Missing hooks,
load failures, integer overflows and other Wasm traps stop the affected instance
before commit or external effects; a standalone sandbox server exits, and the
instance host starts the instance again (below). Input,
state, outcome and storage checks still run in the host. The reference
evaluators remain available for non-sandbox differential tests and tooling.

The admission cost theorem still describes the reference evaluator's work;
its bound is an admission policy, not a Wasm instruction count, whole-request
deadline or host-memory bound. `GirServer.gst_tick_compiled_agrees` proves that
successful compiled-only dispatch agrees with the existing dispatch. The
mixed Wasm compiler and host glue retain their documented trusted boundaries;
removing the runtime comparison does not add an end-to-end compiler proof.

Cost analysis retains list counts and element shapes through character lists,
enumeration, collection folds and rule iteration. Replacement folds first try
a checked invariant; other supported folds use conservative growth bounds.
Byte lookup, byte construction and slicing have proved operator bounds.
Derived functional dependencies can cap a relation's cardinality only when
the verified plan checker accepts their certificates. Native memoization
preserves the extracted bound expressions and separates cache contexts.
These refinements tighten the reference-cost bound; they do not measure or
predict Wasm wall-clock time.

## Multiple sandbox instances

`Olc.Instance` owns one strictly admitted program, its carried state, quota plan,
SQLite connection, request sequence, generated-code registry and failure state.
Use it from one serialized scheduler. Identical programs get separate Wasm
stores and scoped hook registries; the global registry is restored even when a
call raises. A state-quota failure closes that instance; its owner may create
another from the stored state. No host effects or
connections are dispatched through the process-global standalone server.

The private HTTP host is available as:

```sh
ol instances /config/manifest.tsv \
  --sandbox --strict --key-file /config/key --port 8080 \
  --idle-seconds 60 --max-warm 8
```

Pass the same quota flags used for admission. Each manifest line has five
tab-separated fields: deployment ID, tenant ID, absolute source entry path,
absolute admitted-artifact directory, and a unique absolute SQLite path. The
operator owns this file. Atomic manifest updates add/remove deployments without
restarting neighbors. A manifest that cannot be read or has a mistake in it is not
used: the log says so, and the last good one stays, so to stop a deployment take
its line out (a file with no lines stops all). The host does not start with a bad
one. At most 64 deployments,
64 connections, and the configured number of warm instances are admitted.
When all 64 connections are taken, the oldest that has not shown the operator key
makes way, and the key is checked before a body is read.
Requests select an instance with `X-OL-Deployment`, `X-OL-Tenant` and `X-OL-Key`.
The gateway must authorize the actual end user before sending this private hop.
Selector and key headers, cookies and Authorization are stripped from OL input.
As in `ol run`, a state-changing request that a page of another site sent gets a 403
(`--allow-cross-origin-post` lets them in), a request for a name that is not in
`--hosts LIST` a 421, if you give that list, and one with too many form fields or
headers a 413 or 431. For that the gateway has to pass on the visitor's `Host`,
`Origin` and `Sec-Fetch-Site`. Why a request failed is in the host's log, not in the
reply.

The default bind is loopback. `--bind 0.0.0.0` is for a private worker network,
never an unauthenticated public endpoint. Packages, artifacts and configuration
must be read-only; state is separately writable. Loading a deployment parses and
elaborates its source again, as described above; nothing is proved and no Wasm is
compiled when the admitted directory is complete. Idle/LRU eviction releases the instance and closes its
database; the next request reads durable state again. The evicted deployment's
admitted program, cost plan and native module stay loaded, so that wake only
instantiates the module and runs the boot tick. At most `--max-warm`
deployments are loaded at once, resident or not, and the least recently used
idle one is unloaded first. A removed manifest entry unloads at once, and a replaced `program.admitted` (another modification or change time,
size or inode) is loaded and checked again at the next wake. The status reply
says whether a deployment is `loaded`. The private
`/_ol/instance-status` and HEAD `/_ol/instance-ready` paths support the operator;
the public gateway must reserve them.

### One process per program

The host runs no tenant's code itself. Each loaded deployment has a worker, a
process of the same executable, at most `--max-warm` of them; the host hands it
one request at a time and answers the client. A program that loads for ever,
crashes or fills its heap ends its own process, and the requests of the others go
on meanwhile. A worker that does not answer within 10 seconds (60 when the
program must be loaded first) is killed. At most 16 requests wait for one deployment;
more get 503 `instance busy`.

A small program's worker needs about 10 MB of its own and two threads, beside the
executable's pages, which all share. Its first request took 53 ms in the same
measurement, and a request to a resident instance 0.7 ms instead of 0.3 (small
program, busy machine). Allow for the workers in the container's memory and
process limits. When memory runs out, the system ends a worker before the host.

Workers have the host's user, files and network. They bound faults and time; they
are not a second sandbox for native code that got out of Wasm. So still
run bounded pools in containers, shard them by tenant, and keep the trusted
IdP/control plane in separate processes. Tenants share the processors, so one can
still slow the others down.

`--shared-process` runs every program inside the host, as before workers
existed, for pools whose programs you trust with each other's availability. One
program's slow load or crash then holds up or ends all of them. On Windows the
host always works this way.

### Failures

A tick that fails, by a trap, a deadline, an overflow, a quota or an outcome,
commits nothing. The request gets a 503, the instance is closed, and the next
request starts it again from the last committed state. So a visitor whose request
overflows an integer, or a state that is full, does not take the deployment down:
the requests that fit still work.

A deployment that does not start (its artifact or stored state is refused, or its
worker died) is tried again by the next request, and after that at most every 1,
2, 4, .. 30 seconds, with `Retry-After` on the 503s between. State the program
does not allow is never used: each start checks it and refuses, until the operator
has put it right. The same goes for a damaged database: the log says what is wrong
with it, and nothing in it is changed. A database that another host has open is only
waited for, so two hosts may share a volume while one takes over from the other.
`failed` in the status reply says that the last attempt failed,
and is cleared by the next that does not.

**Why hosted instances may go on after a failed tick.** `ol run --sandbox` stops
at the first one. A program there may send requests to other services, and one
that fails a tick on purpose, depending on a secret, shows the receiving service
by the missing request one bit about that secret; going on would allow one bit
per tick. Hosted instances have no outbound requests, so there is no such
service, and admission refuses a program with a `to net` contract. The one who
sees the 503 is the visitor who made the request, and to visitors the program can
send its whole state in a response anyway. What a hosted program shows to which
visitor is decided by its rules, not by this policy.

This initial HTTP profile excludes external ports, outbound network contracts,
browser socket clients and scheduled clocks. It supports HTTP `page`/`part`
programs and API endpoints.

Acceptance: `runtime/test/instances.ml` interleaves 24 identical programs,
checks private persistence, input/state quota failure isolation, missing and
failed Wasm hooks, arithmetic traps, and failure after an in-place mutation.
`runtime/test/instance_host.py` exercises real HTTP, tenant selectors, eviction,
concurrent cold starts, native page rendering, read-only cache reuse, over-budget
admission rejection and admission invalidation, with workers and with
`--shared-process`. `runtime/test/instance_host_faults.py` checks loads that do not
end, dead and hung workers, back-off, full and refused state, broken manifests,
idle connections, queues and TLS. `runtime/test/cost_analysis_cache.ml`
compares native memoized shape/domain analysis and shared bound evaluation with
the original definitions under different programs, keys, limits and symbol
environments. Native extraction converts nonnegative machine naturals directly
to big integers; iterated increment made large generated DOM identifiers costly.
The Coq analysis still proves the same bounds. Immutable table caches retain only
one program context, and bound memoization is local to one symbol environment.
