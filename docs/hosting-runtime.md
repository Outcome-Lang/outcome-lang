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
native code, which Wasmtime loads without checking it. The digest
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
`OL-ADMITTED-3`; earlier ones require fresh admission.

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
128 MiB, and a roughly 100 ms deadline per Wasm call.

There is no OCaml reference evaluation or interpreter fallback on this path,
including when `OL_GEN=check` is inherited from the environment. Missing hooks,
load failures, integer overflows and other Wasm traps stop the affected instance
before commit or external effects; a standalone sandbox server exits. Input,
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
call raises. A state-quota failure closes that instance. No host effects or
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
restarting neighbors; invalid manifests fail closed. At most 64 deployments,
64 connections, and the configured number of warm instances are admitted.
Requests select an instance with `X-OL-Deployment`, `X-OL-Tenant` and `X-OL-Key`.
The gateway must authorize the actual end user before sending this private hop.
Selector and key headers, cookies and Authorization are stripped from OL input.

The default bind is loopback. `--bind 0.0.0.0` is for a private worker network,
never an unauthenticated public endpoint. Packages, artifacts and configuration
must be read-only; state is separately writable. No source compilation occurs
inside the instance host. Idle/LRU eviction releases the instance and closes its
database; the next request reads durable state again. The evicted deployment's
admitted program, cost plan and native module stay loaded, so that wake only
instantiates the module and runs the boot tick. At most `--max-warm`
deployments are loaded at once, resident or not, and the least recently used
idle one is unloaded first. A terminal failure or a removed manifest entry
unloads at once, and a replaced `program.admitted` (another modification time,
size or inode) is loaded and checked again at the next wake. The status reply
says whether a deployment is `loaded`. The private
`/_ol/instance-status` and HEAD `/_ol/instance-ready` paths support the operator;
the public gateway must reserve them.

This initial HTTP profile excludes external ports, outbound network contracts,
browser socket clients and scheduled clocks. It supports HTTP `page`/`part`
programs and API endpoints. Wasm call deadlines and OL quotas do not create
separate OCaml heaps, GC, CPU scheduling domains or native crash boundaries.
Run bounded pools in containers, shard them by tenant, and keep the trusted
IdP/control plane in separate processes. A hostile instance can still affect
the shared pool's latency or process availability.

Acceptance: `runtime/test/instances.ml` interleaves 24 identical programs,
checks private persistence, input/state quota failure isolation, missing and
failed Wasm hooks, arithmetic traps, and failure after an in-place mutation.
`runtime/test/instance_host.py` exercises real HTTP, tenant selectors, eviction,
concurrent cold starts, native page rendering, read-only cache reuse, over-budget
admission rejection and admission invalidation. `runtime/test/cost_analysis_cache.ml`
compares native memoized shape/domain analysis and shared bound evaluation with
the original definitions under different programs, keys, limits and symbol
environments. Native extraction converts nonnegative machine naturals directly
to big integers; iterated increment made large generated DOM identifiers costly.
The Coq analysis still proves the same bounds. Immutable table caches retain only
one program context, and bound memoization is local to one symbol environment.
