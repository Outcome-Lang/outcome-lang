# Native renderer experiment, 2026-10-27

This is an opt-in experiment on `codex/renderer-nativegen`, based on
`renderer-gen`. It is not the default renderer or the Terminol preview.
The renderer sources and layout checks are copied from `renderer-ivm` at
`f240350`; its compiled-expression evaluator has not been merged into this
branch. The desktop experiment now carries its font cache, Windows painter
and display-list/animation protocol. All 655 recorded renderer ticks agree
with that branch before timing. Chromium parity has not been achieved.

## Making the renderer compile

The original generated renderer was approximately 330 MiB of OCaml text.
Deduplicating typed converters/comparators, emitting only the immutable
carried-state entry points, sharing identical GIR expressions, and factoring
repeated expressions reduced it to approximately 8 MiB. GIR hash-consing
checks structural equality with the original program; helper parameters
include all free local and global variables.

Whole definitions are split into 32 compilation units. The executable
stores intermediate values in an `Obj.t array` to avoid thousands of live
OCaml variables in one function. A generated interface type-checks the
original typed flow in an unevaluated module expression. This catches
inconsistent types in that flow; it does not prove the slot-array lowering.
The printer, splitter, native runtime and lowering remain trusted code.
No Rocq theorem or extraction hook is changed by this experiment.

## Runtime experiments

`--memo-immutable` caches one successful result per definition and result
component, using exact equality of all free global inputs. It rejects
programs containing in-place table insertion and requires `--carried-only
--slots`. Results and input tables must remain immutable. Exceptions do not
populate cache cells; structurally equal new results reuse the old object.

`--indexed-ranges` recognizes a restricted loop body: after loading a row,
its first two actions compare columns 0 and 1 with existing outer variables;
either failed comparison returns the unchanged accumulator. Bodies that
mutate tables are excluded. An index on column 1 skips only those failed
iterations, retains the original body for matches, and visits positions in
the original descending order. No table-sort assumption is needed. Short
ranges (at most 16 positions) use a direct scan. Each generated table slot
has one index cache, identified by the vector's physical identity, column
and mutation stamp. In-place insertion replaces the stamp before changing
the contents. The stamps are fresh unit references, which remain
structurally equal so they do not disturb immutable result equality.
Each cache retains at most one vector and index.

The former global Ephemeron lookup hashed vector contents; similar tables
collided heavily (one hover profile had 1,842 bindings, 1,024 buckets and a
240-entry longest chain). Direct per-slot caches remove that lookup. Closed,
immutable sorted rule results are also memoized, so changing one rule's
inputs need not recompute its unchanged siblings. All free global inputs
form the exact cache key; expressions with free locals or mutations are
excluded. The renderer currently has 1,061 rule caches and 705 index caches.

The native path initially sped up cold renders but recomputed every view
after every small change. Memoization helped, while indexing helped large
tables and initially penalized smaller workloads. These tradeoffs must be
measured across all traces; cold-render gains alone are insufficient.

## Reproduction

The Windows build uses OCaml 5.3 Flambda, Dune's release profile, default
optimization, and no `OCAMLPARAM` override. Build from `runtime`:

```text
OLR_GEN_BUILD=1 dune build --profile release olr/olr_generated.exe olr/olr.olc
OL_GEN=1 OLR_GEN=1 OLR_GEN_REQUIRE_NATIVE=1 olr_generated.exe olr.olc TRACE none
```

Environment assignment syntax depends on the shell. `OLR_GEN_REQUIRE_NATIVE`
rejects missing registrations and native bails, preventing accidental timings
of a fallback evaluator. Startup/generator diagnostics go to stderr.
`GIR_MEMO_PROFILE=1` reports wall time and cache hits/misses by definition,
separating input equality, computation and result canonicalization;
`GIR_MEMO_PROFILE_AFTER=N` excludes the first N calls. With profiling off,
the runtime selects a separate fast path without clocks or statistics.
`OLGEN_LABELS=PATH` writes the matching definition-to-relation labels during
generation. Neither diagnostic mode belongs in final timing runs.

The comparison runner alternates candidates after warmup under `benchq`,
pinned to CPUs 0/1 on an i5-13600KF. The reference is the shipped
`renderer-ivm` executable built with OCaml 4.14 Flambda/O3; this comparison
includes compiler and runtime differences. Recorded traces contain private
page text and remain local. Reports contain only hashes, counts and timings.

Validation includes the existing generated-code/reference tests on eight
programs, repeated and interleaved memoization tests against GIR semantics
and language ticks, 40,000 free-variable/sharing checks, and 50,007 indexed
range/order checks plus insertion invalidation, interleaved vectors,
structural equality and boundary cases.

## Initial cached/indexed checkpoint (d473b31)

Three alternating rounds after one warmup, with all output multisets checked
before timing. These are renderer-engine replay totals, not desktop input
latency or a Chromium comparison.

| Recorded trace | Ticks | Current IVM, ms | Native experiment, ms |
|---|---:|---:|---:|
| Fresh editor, History and Jump | 332 | 4369.8 | 4545.9 |
| Older History, Jump and inputs | 140 | 921.9 | 497.6 |
| Older History with repeated hover | 136 | 1149.3 | 1822.7 |
| Older History with text changes | 47 | 960.5 | 900.6 |

The fresh trace's two History opens improve from 286.4/284.4 ms to
123.7/131.2 ms. Some other updates regress enough to erase those gains in
the total. Hover is a significant regression. The native path therefore
remains experimental. The earlier memo-only variant was faster on the older
text trace (580.4 ms in its own three-round comparison) but much slower on
the fresh trace (8774.3 ms). There is no single blanket speedup claim.

The full Linux Dune test suite passes with OCaml 5.3 Flambda, including all
61 renderer checks. The targeted Windows generated-code, memoization,
sharing and index checks also pass. Desktop screenshot/input comparison has
not yet been run for the native-generated path.

## Direct index caches and rule reuse

Five alternating rounds after one warmup, same two-CPU replay harness and
655 output multisets checked before timing. Native executable SHA-256:
`88354cfa1c967fd71d7ed6dba3d5a34e20f55454020d0b1383cb9cc68dd3c927`.

| Recorded trace | Ticks | Current IVM, ms | Native experiment, ms | Reduction |
|---|---:|---:|---:|---:|
| Fresh editor, History and Jump | 332 | 8007.7 | 4591.8 | 42.7% |
| Older History, Jump and inputs | 140 | 1405.9 | 578.5 | 58.9% |
| Older History with repeated hover | 136 | 1853.6 | 1798.3 | 3.0% |
| Older History with text changes | 47 | 1335.4 | 645.8 | 51.6% |

These are medians of whole-trace sums. Absolute times were higher than the
earlier session, including the unchanged reference; compare candidates
within this run, not milliseconds across the tables. Fresh-trace totals
ranged from 6769.8 to 8467.9 ms for IVM and 4258.1 to 4999.5 ms for native.
The reference uses OCaml 4.14/O3 and native uses OCaml 5.3/default Flambda,
so these remain whole-build comparisons rather than isolated compiler claims.

For the fresh trace, per-tick medians for the two History opens were
562.7/532.6 ms (IVM) and 135.0/165.1 ms (native); Jump was 558.4/680.6 ms
and 151.2/124.2 ms. Cold rendering was 870.5 versus 139.0 ms. Those gains
still mask a steady-hover regression: after the first 20 ticks of the hover
trace, the median of per-tick medians was 8.9 ms for IVM versus 12.8 ms for
native. Hover therefore remains an explicit integration blocker.

The full Linux test suite and targeted Windows generator/memo/index checks
pass after these changes. This is still engine replay, not a measured
Chromium comparison or proof of native printer correctness.

## Opt-in desktop checkpoint

An opt-in desktop build now shares `olr_nativegen` with the replay tool:

```text
OL_DESKTOP=1 OLR_GEN_BUILD=1 dune build --profile release desktop/ol_desktop.exe
OL_GEN=1 OLR_GEN=1 ol_desktop.exe APP.olapp --native
```

Each window carries its own native tables. Codec construction is shared for
the same immutable renderer program, but every load/step/dump must have an
exact native registration. Missing build support, an unsupported mode,
missing `OL_GEN`, an unsupported program or a native bail fails explicitly.
Ordinary desktop builds omit the generated library and keep the IVM path.
Both build configurations and the full Linux test suite pass.

To preserve the existing display behavior, the experimental host imports
`renderer-ivm`'s glyph cache, Windows painter, display-list encoding and
animation/select messages. Editor, project-card, History and Jump images
match the current renderer pixel for pixel at 1280x800, with identical app
state and animation phase. History comparisons must be captured together:
its relative time labels use wall-clock time independently of animation.

One live pilot ran the same 52-step History/Jump/hover/wheel/key/type
sequence on generated native, current IVM and WebView2 156.0.4314.50. Every
native target was found. This snapshot starts at the project home page;
older editor-start measurements are not directly comparable.

| Largest update after app-page computation, ms | Current IVM | Generated native | Chromium |
|---|---:|---:|---:|
| History | 623.0 | 87.1 | 6.1 |
| Jump | 359.2 | 36.5 | 6.1 |

These are medians of the largest update per opening in a single pilot.
Input medians (current IVM / generated / browser) were hover
11.4 / 10.9 / 5.1 ms, wheel 3.1 / 1.6 / 11.2, key 2.1 / 1.4 / 4.0 and
typing 1.9 / 1.3 / 2.3. They do not eliminate the steady-hover replay
regression above. Maximum logged OCaml heap capacity was 661 MB for current
IVM and 468 MB for generated native; these are not process RSS, live memory,
or a browser-memory comparison. Memory and cache lifetimes need dedicated
measurement.

Both hosts run offscreen. Native ends after its paint call; browser timing
starts before DOM patching and ends at the next animation-frame/task. These
are different boundary proxies, not presented-pixel latency. The pilot
supports continued investigation, not a general speedup or parity claim.

## Integration still required

Before this can become a production renderer, preserve the existing IVM
improvements, eliminate representative-workload regressions, and repeat
desktop visual/input tests and the Chromium comparison. GIR currently
consumes the older expression trees; integrating with `renderer-ivm` must
use `Plan.ctree`/`texp` and adapt the corresponding proofs, since `cexpr` on
that branch is now an executable function. Other native desktop features,
including terminal-program page embedding, remain on `renderer-ivm`; this
experiment is not a wholesale host replacement. Memory use and startup also
need separate measurement. The user's preview has not been switched to this
experiment.
