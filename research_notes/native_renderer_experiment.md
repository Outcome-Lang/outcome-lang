# Native renderer experiment, 2026-10-27

This is an opt-in experiment on `codex/renderer-nativegen`, based on
`renderer-gen`. It is not the default renderer or the Terminol preview.
The renderer sources and layout checks are copied from `renderer-ivm` at
`f240350`; its compiled-expression evaluator has not been merged into this
branch. The desktop experiment now carries its font cache, Windows painter
and display-list/animation protocol. All 655 recorded renderer ticks agree
with that branch before timing. Chromium parity has not been achieved.
The IVM comparisons here predate the separate field-slot integration at
`63e2200`; that patch has not been applied to this experiment.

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
The original experiment did not alter Rocq or extraction. The subsequent
proof work below adds separately extracted dependency, memo and array-key
checks; it does not regenerate the reserved core files.

## Runtime experiments

`--memo-immutable` caches one successful result per definition and result
component, using exact equality of all free global inputs. It rejects
programs containing in-place table insertion and requires `--carried-only
--slots`. Results and input tables must remain immutable. Exceptions do not
populate cache cells; structurally equal new results reuse the old object.

`--indexed-ranges` recognizes restricted leading equality guards after
loading a row. Their keys must be existing outer variables or supported
scalar literals, and a failed comparison must return the unchanged
accumulator. The first nonzero column with such a guard gets an index;
preceding column-zero guards must also be total. Bodies that mutate tables
are excluded. The index skips only failed iterations, retains the original
body for matches, and visits positions in the original descending order.
No table-sort assumption is needed. Short ranges (at most 16 positions) use
a direct scan. Each generated table-slot/column pair has one index cache,
identified by the vector's physical identity, column and mutation stamp.
In-place insertion replaces the stamp before changing
the contents. The stamps are fresh unit references, which remain
structurally equal so they do not disturb immutable result equality.
Each cache retains at most one vector and index.

The former global Ephemeron lookup hashed vector contents; similar tables
collided heavily (one hover profile had 1,842 bindings, 1,024 buckets and a
240-entry longest chain). Direct per-slot caches remove that lookup. Closed,
immutable sorted rule results are also memoized, so changing one rule's
inputs need not recompute its unchanged siblings. All free global inputs
form the exact cache key; expressions with free locals or mutations are
excluded. The direct-index checkpoint had 1,061 rule caches and 705 index
caches; shared paint values and broader guards subsequently change those
counts. The current renderer has 717 index caches.

The native path initially sped up cold renders but recomputed every view
after every small change. Memoization helped, while indexing helped large
tables and initially penalized smaller workloads. These tradeoffs must be
measured across all traces; cold-render gains alone are insufficient.

## Reproduction

The initial Windows build used OCaml 5.3 Flambda with Dune's release
profile and default optimization. Later checkpoints explicitly labeled
O3 use `OCAMLPARAM=_,O3=1`. Build from `runtime`:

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

## Shared paint values and O3 checkpoint

Paint properties now feed separate relations, so a background change does
not invalidate the parsers for every other paint property. Solid colors,
gradients and shadow layers are parsed once per distinct value. Gradient
keys include the foreground color used by `currentColor`. These are OL
source changes, with no new trusted runtime hook.

In a five-round, matched default-optimization comparison against `192afd0`,
whole-trace totals changed from 2923.7 to 2848.1 ms (fresh), 411.4 to
391.8 (mixed), 1230.1 to 1056.6 (hover), and 480.6 to 493.1 (text).
Steady hover improved from 8.8 to 7.5 ms. The text trace regressed 2.6%,
so this source-only change is not a universal improvement. Applying the
same source to the shipped IVM engine was mostly neutral: steady hover
remained 5.5 ms and whole-trace changes ranged from -2.1% to +0.6%.
The source has therefore not been ported to `renderer-ivm`.

A separate clean comparison uses the same native source/compiler with and
without `OCAMLPARAM=_,O3=1`. Both native builds use OCaml 5.3 Flambda; the
shipped reference uses OCaml 4.14 Flambda/O3. Five alternating rounds after
one warmup, CPUs 0/1, all 655 output multisets checked before timing:

| Recorded trace | Ticks | Shipped IVM, ms | Native default, ms | Native O3, ms |
|---|---:|---:|---:|---:|
| Fresh editor, History and Jump | 332 | 4737.7 | 3098.2 | 2791.9 |
| Older History, Jump and inputs | 140 | 987.7 | 420.8 | 344.8 |
| Older History with repeated hover | 136 | 1269.9 | 1056.9 | 953.3 |
| Older History with text changes | 47 | 981.5 | 497.7 | 405.5 |

O3 reduces native whole-trace time by 9.8-18.5% in this run. The setting
affects the whole build, not just generated modules. Relative to shipped
IVM, native O3 reduces totals by 24.9-65.1%, but steady hover still regresses:
after 20 ticks, the median of per-tick medians is 5.8 / 7.5 / 6.6 ms for
IVM / default native / O3 native. Cold-start gains must not hide that gap.
One earlier run overlapped trace preparation and was excluded from timing;
only the subsequent isolated run is reported here.

O3 build reproduction (environment assignment syntax depends on shell):

```text
OCAMLPARAM=_,O3=1 OLR_GEN_BUILD=1 dune build --profile release --build-dir _build_gen_o3 olr/olr_generated.exe olr/olr.olc
OCAMLPARAM=_,O3=1 OL_DESKTOP=1 OLR_GEN_BUILD=1 dune build --profile release --build-dir _build_gen_o3 desktop/ol_desktop.exe
```

The native replay O3 executable SHA-256 is
`8d30f809cf5486159bab3c318c22cd082700730ba709f6c2d0ea8fb21a74e599`;
both native builds' renderer artifact is
`71f96abd86ec04af4e99f5a696fd04666fd320ce1bedde4bbbda43a653d2f67e`.
The default optimization setting has not changed in Dune.

All 71 renderer checks pass on both the previous and new renderer sources,
including removing/reintroducing shared values and changing gradient
`currentColor`. The full Linux suite and O3 Windows generator, memoization
and index checks pass. O3 desktop screenshots match shipped IVM pixel for
pixel for editor, cards, History and Jump at the same viewport and state.

A new 52-step live pilot completed on each host without missing targets,
using WebView2 156.0.4314.50. Opening windows include the click and all
following wait steps up to the next interaction; this captures delayed
browser updates that a click-step-only report can miss. Largest render-only
update medians across the two openings were:

| Opening and following wait steps, ms | Shipped IVM | Native O3 | Chromium |
|---|---:|---:|---:|
| History | 640.4 | 149.7 | 14.2 |
| Jump | 388.9 | 34.4 | 6.3 |

Native History openings varied from 219.7 to 79.6 ms in this pilot; this
does not establish an O3 desktop improvement over the earlier pilot.
Input medians (IVM / native O3 / browser) were hover 10.9 / 11.9 / 4.8 ms,
wheel 2.8 / 1.8 / 10.7, key 2.4 / 1.4 / 4.4, and typing 2.3 / 1.2 / 2.3.
The offscreen native paint-call and browser animation-frame/task boundaries
remain different proxies, not presented pixels or a parity claim.

A separate first-History profile now puts selector candidate matching and
layout among the largest costs. Broader indexes for bound selector columns
are a next experiment; no such optimization is included in this checkpoint.

## Secondary-column and literal-guard indexes

The original range matcher required two leading variable comparisons, on
columns zero and one. Class/tag candidate joins instead start with a literal
such as `"class"`, so they missed that optimization. The matcher now accepts
total scalar literals and other secondary columns, while retaining the
original body, failure behavior and descending iteration order. Caches are
separate for each table/column pair to avoid alternating-column rebuilds.
No new GIR operation, language optimization or theorem is introduced; this
extends the trusted printer's existing range lowering.

Five alternating rounds after warmup compare against the shared-paint O3
checkpoint `d9618a8`, with identical OCaml 5.3/O3 settings and renderer
artifact. All 655 output multisets agree before timing:

| Recorded trace | Before, ms | Broader indexes, ms |
|---|---:|---:|
| Fresh editor, History and Jump | 2974.5 | 2917.4 |
| Older History, Jump and inputs | 374.0 | 386.8 |
| Older History with repeated hover | 979.9 | 963.5 |
| Older History with text changes | 432.3 | 426.6 |

These are small and mixed whole-trace changes. Steady hover remains 6.6 ms
on both builds. A separate ten-round alternating follow-up finds 386.4 to
377.0 ms for mixed inputs, with overlapping round ranges (355.8-398.5 ms
before, 346.9-404.1 after). The initial mixed-input slowdown did not repeat;
these data do not establish a precise whole-workload gain.

On the first 41 ticks of the fresh trace, ending at the first History open,
the same ten-round follow-up reduces total time from 677.1 to 616.0 ms.
The History tick's median falls from 112.45 to 103.2 ms. A separate four-run
alternating diagnostic profile puts candidate matching at about 7.0 ms
before and 1.1 ms after. Profiling is disabled for all replay timings.
The improvement is worth retaining in the experiment but does not resolve
the steady-hover integration blocker or the larger Chromium gap.

Validation includes 40,000 additional randomized checks across four index
columns, the existing 50,007 range/order checks, unsafe-guard rejection,
large generated joins with changing carried tables, and generated and memo
comparisons against reference semantics. The full Linux suite and native
Windows desktop build pass. Editor, cards, History and Jump screenshots
again match shipped IVM pixel for pixel. A new live Chromium latency pilot
has not been run for this index-only checkpoint.

Replay executable SHA-256:
`71fe6d36548d83673d14708d0f3617f81f9b4e3f5e594922855c4653b7ba6964`.
The renderer artifact remains
`71f96abd86ec04af4e99f5a696fd04666fd320ce1bedde4bbbda43a653d2f67e`.

## Reusing geometry across visibility changes

Paint geometry, layer membership and hit rectangles now have separate
relations from visibility and opacity. A hover that reveals or fades a box
can reuse its unchanged geometry; paint and hit testing still use the
current visibility. `shown` already requires a positive `alpha_by` value,
so layer and hit joins do not need another opacity lookup.

An initial version did not help steady hover: the language elaborator
unfolded single-rule views into output rules, repeating the stable joins.
That version was discarded. Checked properties for the geometry bounds,
layer membership and shown-box membership now retain those view boundaries
as well as check their invariants. No compiler, generated core source or
proof bypass is changed. The named properties deliberately depend on the
current elaborator's policy of retaining views referenced by properties.

Five alternating rounds after one warmup compare the shipped IVM renderer,
native checkpoint `68bca40`, and this change. Replays use CPUs 0/1, with no
concurrent build or profiling. Native builds use OCaml 5.3 Flambda/O3;
shipped IVM uses 4.14 Flambda/O3. All 655 output multisets agree before
timing:

| Recorded trace | Ticks | Shipped IVM, ms | Native before, ms | Cached geometry, ms |
|---|---:|---:|---:|---:|
| Fresh editor, History and Jump | 332 | 4598.6 | 2666.3 | 2502.9 |
| Older History, Jump and inputs | 140 | 996.3 | 350.5 | 333.9 |
| Older History with repeated hover | 136 | 1255.9 | 940.5 | 847.6 |
| Older History with text changes | 47 | 998.3 | 422.1 | 410.8 |

Native whole-trace totals improve by 2.7-9.9%. After 20 ticks, steady-hover
time (median of per-tick medians) is 5.7 / 6.55 / 5.8 ms for shipped IVM /
native before / cached geometry. This closes most of the native hover
regression, but does not establish parity with either shipped IVM or
Chromium. Steady text changes are 26.8 / 16.5 / 16.3 ms. Native cold-start
time changes from 84.9 to 89.0 ms in this run; the whole-trace improvement
does not imply a cold-start improvement.

All 87 renderer checks pass on the previous and new artifacts, including
16 new assertions for clipping, layer visibility, opacity and hit testing.
These preserve existing renderer semantics, including opacity-zero hit
behavior; they are not a claim of full CSS conformance. The full Linux test
suite and Windows O3 desktop build pass. Editor, cards, History and Jump
screenshots match shipped IVM pixel for pixel at identical state and
viewport.

A new live pilot completes all 52 interactions on each host without
missing native targets. As above, opening windows include the click and
following waits. Medians of the largest render-only update per opening:

| Opening and following wait steps, ms | Native before | Cached geometry | Chromium |
|---|---:|---:|---:|
| History | 86.7 | 98.1 | 14.9 |
| Jump | 38.0 | 25.9 | 5.6 |

The two History openings are 104.3 / 69.1 ms before and 86.7 / 109.4 ms
after. This single pilot is mixed and does not establish a desktop History
improvement. Input medians (before / after / browser) are hover
10.2 / 8.4 / 5.2 ms, wheel 2.4 / 3.0 / 10.1, key 1.4 / 1.3 / 3.8 and
typing 1.6 / 1.1 / 3.8. Offscreen native paint-call and browser
animation-frame/task boundaries remain different proxies, not
presented-pixel latency. The larger Chromium gap remains unresolved.

Artifact SHA-256 values for this checkpoint:

- Replay executable: `976b750b4f564cabd9c8cb494d2381e81375757e89578fa7f5b49774b5a9e460`
- Renderer artifact: `bf12ed9f4772cfe6dbafb530a1c0931804e8c9033b6929a877ed652caa4fe3d8`
- Desktop executable: `63f844d07bf45e22f646618e56a090dab416dbbf83b4b671aade3736475e7d65`

## Keeping custom-property scopes stable during hover

Scope lookup used to be requested by the currently active styles and
dynamic paint overrides. Moving the pointer therefore changed the scope
request relation and repeated ancestor searches, even when custom-property
declarations and the document tree were unchanged. Scopes are now computed
for all box owners. Actual substitutions remain limited to the styles and
overrides that consume them. This trades a larger scope domain on document
changes for reusable ancestor lookups during hover, without changing the
compiler or runtime.

Five alternating rounds after one warmup compare `b256ffd` against this
change, with the same native OCaml 5.3 Flambda/O3 settings and CPUs 0/1.
The shipped IVM reference remains OCaml 4.14 Flambda/O3. All 655 output
multisets agree before timing:

| Recorded trace | Ticks | Shipped IVM, ms | Native before, ms | Stable scopes, ms |
|---|---:|---:|---:|---:|
| Fresh editor, History and Jump | 332 | 4614.9 | 2494.0 | 2491.0 |
| Older History, Jump and inputs | 140 | 963.1 | 336.5 | 334.3 |
| Older History with repeated hover | 136 | 1217.4 | 834.1 | 731.5 |
| Older History with text changes | 47 | 911.0 | 382.0 | 387.3 |

Steady hover after 20 ticks is 5.5 / 5.7 / 5.0 ms for shipped IVM / native
before / stable scopes (median of per-tick medians). The previous native
hover regression is absent in this matched run. Fresh and mixed traces are
nearly unchanged; native History ticks move from 90.4 / 92.3 to
94.3 / 91.4 ms, so this is not a History-transition improvement.

A ten-round alternating follow-up confirms the hover gain: total time
falls from 876.5 to 773.9 ms, with non-overlapping round ranges
(859.3-912.7 before, 739.8-800.9 after); steady hover is 6.2 versus 5.25 ms.
The initial 1.4% whole-text-trace slowdown does not repeat: follow-up totals
are 462.1 versus 462.8 ms with overlapping ranges (399.4-542.5 before,
407.0-519.5 after). Text's median of per-tick medians does increase from
17.1 to 18.5 ms in that follow-up, while the median total for its post-20
segment is 411.9 versus 411.1 ms. These noisy, mixed text measurements do
not establish a general improvement or precise regression bound. Profiling
and builds were separate from timing runs.

All 105 renderer checks pass on both artifacts. The 18 new assertions
exercise identical styles under different scopes, lookup past an unrelated
custom-property declaration, hover inheritance and fallback, removal and
replacement of declarations, and reparenting. The checked renderer build,
full Linux suite and Windows O3 desktop build pass.

Editor, cards, History and Jump screenshots match shipped IVM pixel for
pixel. A fresh 52-interaction pilot completes on both native builds and
Chromium without missing native targets. Opening windows include the click
and all following waits; medians of their largest render-only update are:

| Opening and following wait steps, ms | Native before | Stable scopes | Chromium |
|---|---:|---:|---:|
| History | 85.9 | 85.2 | 11.1 |
| Jump | 34.5 | 25.9 | 6.1 |

History remains effectively unchanged and far behind Chromium. Individual
native openings are 102.4 / 69.4 ms before and 109.3 / 61.0 ms after. Input
medians (before / after / browser) are hover 8.9 / 7.1 / 3.8 ms, wheel
1.6 / 1.6 / 11.6, key 1.2 / 1.4 / 3.2 and typing 1.3 / 1.4 / 5.0. This
single offscreen pilot uses the differing native paint-call and browser
animation-frame/task boundaries described above. It is not a
presented-pixel comparison or evidence of Chromium parity.

Artifact SHA-256 values:

- Replay executable: `c8772183ca46577aee096491aaea2667b7a45501615f0c10592503855ce2a4be`
- Renderer artifact: `516bcaf5bccd3722c0ca76ff906db9fd4405f486e3952281de8a6fcbf9de0b9b`
- Desktop executable: `1d9b7099d0ba7823d1e37d1896dee82c00ad41cf766ccbb425bc1bdf05f0dcd5`

## Next phase: rendering cost and proof coverage

The next target is to approach the necessary work for each update and then
prove the optimized execution path preserves OL semantics. Dense arrays,
fused transforms and reuse of unchanged rows are candidates, not an assumed
optimal representation. A theoretical lower-bound claim requires a stated
workload and cost model: output construction alone requires work
proportional to the output that must be produced. Cold pages, transitions,
hover and text updates must remain separate measurements, including
allocation, retained memory and startup rather than timing alone.

`GIR_MEMO_PROFILE_ALLOC=1` enables the definition profiler and adds allocated
bytes by definition. `OLR_GC_PROFILE=1` reports allocations, promotion,
collection counts and heap capacity per replay tick. These are diagnostic
runs; neither option belongs in a latency benchmark. Heap capacity is not
live memory or process RSS. The ordinary memoization path remains separate
from the profiling implementation.

The proof work must cover the transformations actually used by the final
executable. Existing GIR theorems and passing regressions do not discharge
the following obligations:

| Optimization or boundary | Required correctness argument | Current status |
|---|---|---|
| Shared expressions and extracted helpers | Preserve evaluation, free-variable binding, strictness and failure | Dependency covers proved and checked during generation; native emission remains unproved |
| Immutable definition and rule memoization | Exact dependency keys; immutable inputs/results; hits equal reevaluation; failures never cached | Dependency covers and pure cache transition proved and extracted; native equality/representation, mutation and exception adapter obligations remain |
| Secondary-column indexed iteration | Same selected positions, descending order, bounds and failure behavior as the original loop | Key-preserving index reuse proved and extracted; original index construction, guard recognition and native array adapter remain unproved |
| Slot arrays and split OCaml modules | Typed representation relation and preservation of each binding/load/store across modules | Type-checked and tested; not proved |
| Native primitives and OCaml emission | Simulate GIR operations, including integer overflow, conversions and bails | Tested; trusted implementation |
| Renderer source refactors | Preserve applicable declared invariants; prove intended equivalences to the reference renderer, not only sampled agreement | Invariants checked; equivalences tested |
| Fused array transforms | Preserve element order, deduplication, aliasing discipline, bounds and observable results | Prototypes rejected and removed after regressions |

Proofs or verified translation validation must connect these stages to
`Gir.geval` and the OL tick semantics; a theorem about an unused model is
insufficient. The normal proof checker, extraction toolchain, OCaml
compiler/runtime and platform remain trusted. Equivalence to OL semantics
does not by itself establish complete browser CSS/HTML conformance.

### Array experiments rejected, 2026-10-28

Allocation diagnostics for 520c625 show 125.290 MiB allocated on the first
History tick and 6.642 MiB per steady hover tick. The first History tick
promotes 20.976 MiB; heap capacity is 668.808 MiB, not a live-memory measure.
Allocation is distributed among many relations and is not just sorting.

Three trials all matched the 655 replay outputs but were slower. Each used
five alternating rounds after one warm-up, under benchq on two cores, with
profiling disabled. Entries below are median trace totals in milliseconds;
each trial has its own matched baseline, so compare within a row pair.

| Trial | Fresh, 332 ticks | Mixed, 140 | Hover, 136 | Text, 47 |
|---|---:|---:|---:|---:|
| Array-sort baseline | 2265.3 | 299.8 | 658.8 | 370.7 |
| Array sort at 64+ rows | 2349.3 | 315.6 | 697.9 | 392.6 |
| Fused-builder baseline | 2272.4 | 295.9 | 650.8 | 372.7 |
| Fused rule arrays and merges | 2463.6 | 325.0 | 702.2 | 414.2 |
| Revised-builder baseline | 2223.8 | 291.5 | 635.5 | 372.0 |
| Smaller buffers, shared empty merges | 2357.9 | 314.5 | 681.1 | 406.1 |

Array sorting reduced first-History allocation to 119.361 MiB but lost
latency. The first fused builder allocated 125.814 MiB on that tick, almost
unchanged, and triggered 579 minor collections versus 192 in the baseline
diagnostic. These observations reject the implementations tested; they do
not rule out more selective array transforms. None is enabled or retained
in the compiler. None of these three prototypes provides a renderer speedup.

### Dependency proof connected to generation

`theories/GirDeps.v` proves `covers_sound` and `captured_inputs_sound` against
`Gir.geval`, including failure, local binding, environment reset, bounded
loops and global extension. Captured values determine the result when the
two global environments have the same length. The covers may contain
extra indices. Both theorems are closed under the global context, and
`rocqchk` independently accepts the compiled module and its dependencies.

`extraction/ExtractGirDeps.v` extracts `covers` to `runtime/gen/girdeps.ml`
and `.mli`, consuming `Oc_core.ge` directly. It does not regenerate the
protected core files. `Girshare.validate_dependencies` checks metadata
before the printer uses it for helper arguments or definition/rule memo
keys; rejected covers stop generation. Validation runs during generation,
not during renderer ticks. The standard extraction mapping of natural
indices to OCaml ints and the explicit constructor mapping remain trusted.

The native test suite exercises 40,000 changed-environment cases and
rejects deliberately incomplete covers. Generated and memoized program
tests pass on Windows O3; the full Linux suite and the GIR proof chain
through `GirFrame.v` pass. This proves the GIR dependency obligation, not
the whole cache implementation, mutable alias discipline, slot lowering,
OCaml printer, or equivalence of the earlier renderer source refactors.
The renderer generated with the validator also matches all 655 replay
outputs. Its single timing round is only a smoke check, not a speedup claim.

The proof can be rebuilt without extracting the protected core:

```sh
rocq makefile -f _CoqProject -o Makefile.rocq
make -f Makefile.rocq theories/GirDeps.vo extraction/ExtractGirDeps.vo
rocqchk -Q theories OC OC.GirDeps
```

### Extracted memo control and index reuse

`GirMemo.v` defines the pure cache transition now used by both ordinary
and profiled `Rt.memo` calls. `memo_update_sound` proves that successful
transitions return the function's current result and preserve the cache
invariant, assuming a valid previous entry, a correct miss computation,
and sound key/result equality. `memo_update_hit` proves reuse on a matching
key. `ExtractGirMemo.v` produces the actual `girmemo.ml` implementation;
there is no separate handwritten transition in `Rt`. Boxing is a separate
callback, evaluated only on a miss.

The small native adapter still supplies representation equality, boxes
results, and writes the returned cache cell. It writes only after the
extracted transition returns; tests check that a raised miss preserves the
previous cell, hits never evaluate a miss, equal results retain identity,
and interleaved keys work. The pure theorem does not itself prove OCaml
exceptions, mutable storage, `Obj.t` representation, or input immutability.

An index can survive a changed table if its indexed keys remain equal at
every position. `GirIndexReuse.v` proves this criterion preserves selected
positions, including their order and duplicates. `same_keys_sound` and
`same_keys_complete` specify the check. Its extracted `same_keys` function
is called directly by `Rt.fold_index`; the cache retains a key snapshot
and reuses positions only after the check passes. Bodies still read the
current table's rows. Key edits, insertions, changed lengths and column
changes invalidate reuse.

In the stated cost model of one unit per key comparison, the check makes
at most N comparisons and exactly N when it succeeds. These bounds are
proved in `key_comparisons_bound` and `equal_keys_comparisons`. They do not
establish a lower bound for the renderer, nor include string-comparison
costs, allocation, the compiler or garbage collection.

`exact_check_linear_lower_bound` supplies the matching lower bound for a
specific model: a terminating deterministic decision tree learns only
whether a queried position has equal keys. A correct exact check must
query every position on the all-equal input. The scan therefore attains
the N-comparison bound in this model. It does not cover stored certificates,
version stamps, delta-maintained indexes, hashing assumptions or whole
renderer work; those can avoid doing this check in the first place.

Memo input equality uses the extracted `same_array`, proved equivalent to
`same_keys` by `same_array_keys`. It takes arrays and an accessor directly,
avoiding the captured recursive closure in `Array.for_all2`. The isolated
Windows O3 diagnostic measured 5,600,096 allocated bytes for 100,000 hits
with the old loop. The final four-key test allocates just 96 bytes of
measurement overhead. The same final result holds with Linux Flambda's
default release settings.
The test preallocates the inputs and computation; it excludes construction
of a caller's key array or computation closure.
The standard extracted natural-number eliminator needed explicit OCaml
inlining hints for its callbacks; without them that Linux build allocated
per scanned key. This
is a compiler-dependent allocation observation, not a Rocq heap theorem.
The extraction mapping otherwise keeps the standard integer realization.

Both new modules are closed under the global context and pass `rocqchk`.
Their theorem premises remain explicit obligations of the native adapter;
absence of added axioms is not a proof that the entire native path is
correct. All six dependency/memo/index extracted files reproduce byte for
byte from their extractors. Extraction uses only the new files and leaves
the reserved core files unchanged. The targeted rebuild is:

```sh
make -f Makefile.rocq theories/GirMemo.vo extraction/ExtractGirMemo.vo \
  theories/GirIndexReuse.vo extraction/ExtractGirIndexReuse.vo
rocqchk -Q theories OC OC.GirMemo OC.GirIndexReuse
```

### Static selector requirements

Candidate/condition joins are cached separately from changing matches.
The selector checks are then partitioned into those that read hover,
active, focus or focus-within state and the remaining checks. The latter
no longer rebuild when only pointer/focus state changes. The partition is
by condition occurrence, and the varying side checks both static and
dynamic matches; it does not assume condition indices are unique.

The checked OL invariants pass, as do 114 renderer checks on both the old
and new artifacts. Nine new assertions exercise positive/negated hover,
changed classes and attributes, and stylesheet replacement/removal. The
full Linux suite, Windows generated-program tests, and over 90,000 index
range/order/invalidation cases pass. All 655 replay outputs agree. The
source refactor's equivalence is still tested, not formally proved.

Separate allocation diagnostics show steady hover falling from 6.642 to
approximately 5.992 MiB per tick for the final combined changes (6.127 MiB
before replacing the memo input comparison). A separate
Windows replay memory diagnostic, preceding the memo-loop change, reports
peak working sets of 843.69 MiB before and 839.61 MiB for the index-reuse
build (private commit 843.75 / 839.59 MiB). This is
one process-level observation including startup and all replay state, not
evidence of a meaningful memory reduction or a live-heap measurement.

A three-round GC screen used the same executable with 2, 8 and 32 MiB
minor heaps, with the existing space-overhead setting unchanged. The
larger heaps lost on every whole-trace median. They were rejected; the
runtime's GC settings are unchanged.

### Combined checkpoint, 2026-10-28

The final executable combines extracted memo control, key-preserving
index reuse, the allocation-free memo comparison loop and static selector
requirements. Its matched baseline is `1786c59` with the existing scopes
renderer. Both use Windows OCaml 5.3 Flambda/O3. Five alternating rounds
after one warm-up run on CPUs 0/1 under benchq, with no builds or profiling
running during timing. All 655 output multisets agree before timing.

| Trace | Ticks | Before median, ms | Candidate median, ms | Change | Before range | Candidate range |
|---|---:|---:|---:|---:|---:|---:|
| Fresh editor, History, Jump | 332 | 2274.1 | 2216.4 | -2.5% | 2220.6–2339.9 | 2165.2–2245.6 |
| Mixed interactions | 140 | 299.0 | 290.3 | -2.9% | 287.2–311.5 | 283.0–299.1 |
| Repeated hover | 136 | 666.2 | 597.4 | -10.3% | 659.1–693.7 | 589.3–648.3 |
| Text changes | 47 | 365.7 | 361.0 | -1.3% | 363.7–382.1 | 355.6–369.1 |

The smaller gains have overlapping observed ranges. The preceding
ten-round run, before adding equivalent extraction inlining hints for
Linux, measured 2302.85→2203.3 / 298.7→291.95 / 649.2→610.7 /
380.05→369.95 ms. These are separate matched runs, not samples to pool.
Hover improvements are repeatable; their magnitude varies. The final
fresh trace's cold tick is 82.5→83.1 ms and its History ticks are
88.2→89.5 and 84.8→86.1 ms: those costs have not improved.

The desktop pilot executes all 52 interactions in each of four runs,
before/after then after/before. Editor, cards, History and Jump screenshots
match the reference pixel for pixel. Medians below are per pilot:

| Desktop measurement, ms | Pilot 1 before | Pilot 1 candidate | Reverse pilot before | Reverse pilot candidate |
|---|---:|---:|---:|---:|
| Hover input handling | 7.3 | 6.8 | 8.1 | 6.9 |
| History opening render work | 44.7 | 43.65 | 53.7 | 46.1 |
| Jump opening render work | 24.4 | 25.1 | 23.85 | 25.6 |

Jump opening regresses by 0.7–1.75 ms. History's baseline is variable, so
these samples do not establish a reliable percentage improvement there.
The earlier same-session Chromium reference was 8.4 ms for History and
5.3 ms for Jump; Chromium was not rerun in these two final pilots. Native
paint-call and browser DOM-update/frame timing remain different proxies.
This checkpoint does not establish Chromium parity or improve every
interaction, and remains opt-in.

Local report: `nativegen-keyloop.json`. Final artifact SHA-256 values:

```text
e3054e817d05612c6ec39d195023d9feb2712988a6ee23f7fd92267a959353ca  nativegen-keyloop-o3.exe
b2e162b9651ec3113cc9a889b1b76ed1f77c693a12bb01b9a47960dbc3076a65  generated_keyloop_o3_desktop.exe
bcc872644583b9a55a7634cb8061d58a0b79b6702953acb70fe26b91c1ebd8cc  nativegen-selector-split.olc
```

The next substantial opportunities are avoiding caller key-array
construction on cache hits and avoiding whole-table recomputation after
small changes. In the diagnostic, `pqdecl`, `no_drag`, `gfill` and
`borderprop` repeatedly recompute equal results. Better invalidation or
maintained deltas can eliminate that work; converting all intermediates
to arrays did not. These changes still need implementation, measurement
and proofs connected to the native path.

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

### Projected memo keys, 2026-10-28

Native definition memo calls now compare selected environment slots directly.
They allocate the dependency snapshot only on a miss. The actual runtime uses
extracted `memo_projected` and `same_selected`; their soundness and hit lemmas
are closed under the global context. Independent `rocqchk` succeeds for
GirDeps, GirMemo and GirIndexReuse, and extraction reproduces all four changed
ML/interface files byte for byte. The native printer, Obj representation and
immutable-heap discipline remain trusted, as before.

Five alternating Windows O3 replay rounds against `52391d4`, one warm-up,
CPUs 0/1, no profiler or concurrent builds: all 655 outputs agree.

| Trace | Before median, ms | Candidate median, ms | Before range | Candidate range |
|---|---:|---:|---:|---:|
| Fresh | 2181.4 | 2142.7 | 2154.0-2223.7 | 2138.1-2157.6 |
| Mixed | 288.4 | 282.2 | 285.9-327.3 | 266.1-293.1 |
| Hover | 609.7 | 597.0 | 597.4-627.8 | 584.0-607.0 |
| Text | 379.6 | 355.8 | 364.2-383.3 | 350.1-369.8 |

These are modest improvements with overlapping ranges, not evidence of a
large incremental-rendering gain. Steady hover remains 4.0 ms. A separate
GC-only diagnostic (without memo profiling overhead) measures 5.375 to
5.319 MiB per steady hover tick. Do not compare these figures directly with
the memo-instrumented allocation numbers above. A production-path test of
100,000 three-key hits measures 3,200,096 to 96 allocated bytes on Windows O3
and Linux Flambda release. The 96 bytes are measurement overhead.

The full Linux test suite and Windows memo/generated-program checks pass,
including repeated and interleaved states, bails, duplicate slots, unused-slot
edits and immutable snapshots. A desktop artifact is built; desktop timings
have not yet been repeated for this checkpoint. Local report:
`nativegen-projected.json`; executable SHA-256:
`d27a3997bceac97aca30968b126360e3728d9fd546a04e4f6e03d14d9f6043d8`.


### Row-cache screens, 2026-10-28 (rejected)

Three prototypes tested whether row reuse pays before building a full
producer-maintained delta pipeline. Each was screened against projected keys
with two alternating rounds and one warm-up; these are rejection screens,
not precision estimates. All 655 replay outputs agreed. The two join-prefix
variants also passed the eight generated-program checks (300 randomized
state/input cases each, repeated/interleaved calls and bails).

| Variant | Fresh before/after ms | Mixed | Hover | Text |
|---|---:|---:|---:|---:|
| Bounded memo of pure row transformations | 2183.5/2099.1 | 266.5/280.1 | 608.3/590.6 | 359.2/361.0 |
| Hash-indexed row join-prefix cache | 2158.3/2921.2 | 278.3/411.0 | 588.5/937.2 | 355.8/488.7 |
| Positional arrays, activated after stable context | 2176.5/2240.2 | 272.1/292.2 | 584.0/616.4 | 356.2/348.6 |

The hash-based prototype reused 2,082,643 row results in the hover diagnostic,
but still missed 1,741,037 and reset context 11,265 times. Per-row hashing,
retained lists, output reconstruction and unchanged whole-table invalidation
outweighed the saved computation. Positional arrays and avoiding cold cache
population reduced the regression but did not produce a general win.

The join prototypes recognized bodies that only prepend to an accumulator,
then reused their prefixes. That recognizer was experimental and unproved;
it was removed with the prototypes. None of these prototypes is shipped or
part of the proof claim. Private patches and reports preserve the experiments.
This does not reject incremental evaluation: it identifies the need to carry
changes and stable indexes between producers and consumers, rather than
reconstructing and scanning every intermediate table around a row cache.


### Two retained query variants, 2026-10-28

Generated definitions retain the two most recent exact input/result pairs.
Returning to the older input promotes its entry. A semantic hit with different
heap representatives refreshes the saved input references, preventing repeated
deep comparisons of equal tables. Misses do not repeat the failed key check.
Rule-expression caches remain single-entry. This is reuse of recurring query
states, not a complete CSS/template specializer or a maintained-delta pipeline.

The runtime calls extracted `memo_bank_update` and `memo_bank_refresh`.
`memo_bank_sound`, the hit lemmas and `memo_bank_refresh_sound` are closed under
the global context. The latter holds for any representative predicate: that
predicate controls allocation, not semantic equality. Kernel checking of
GirDeps, GirMemo and GirIndexReuse and byte-identical extraction pass. Windows
memo/generated checks and the full Linux Flambda release suite pass, including
promotion, eviction, interleaving, failure atomicity, result reuse and reference
refresh. Obj representation, immutable storage, native emission and the host
remain outside the end-to-end proof.

The first two-entry version regressed fresh replays through deep equality on
hits. A miss-streak cutoff and extending retention to rule caches did not fix
it. A high-resolution profile identified the repeated comparisons; refreshing
representatives removed that regression in the final matched median. The
benchmark clock now uses QueryPerformanceCounter on Windows and CLOCK_MONOTONIC
on Unix. Both measured builds include the same timing-only changes; the baseline
is `797a4fd` in an isolated checkout with byte-identical renderer source, including
line endings. Tick output now retains three decimal places.

Five alternating rounds, one warm-up, CPUs 0/1, no concurrent builds or profiling;
all 655 output multisets match:

| Trace | Before median, ms | Candidate median, ms | Change | Before range | Candidate range |
|---|---:|---:|---:|---:|---:|
| Fresh live capture (332 ticks) | 2163.77 | 1988.37 | -8.1% | 2134.66-2199.87 | 1952.04-2372.62 |
| Mixed (140 ticks) | 281.61 | 251.47 | -10.7% | 277.46-300.08 | 244.65-271.91 |
| Repeated hover (136 ticks) | 584.63 | 150.25 | -74.3% | 571.93-595.16 | 143.29-156.50 |
| Text changes (47 ticks) | 358.57 | 231.56 | -35.4% | 352.85-365.86 | 224.20-249.94 |

**Scope of the large gain:** mixed, hover and text traces contain no `anow`
facts. They exercise recurring states without advancing animation time. The
fresh capture contains 332 distinct animation-time facts. Warm hover after tick
20 falls from 3.92 to 0.21 ms (about 19x); the whole hover replay is 3.9x faster.
Warm text falls from 14.78 to 2.33 ms. These are evaluator timings for those
workloads, not a 19x live UI or whole-renderer speedup. Cold fresh is 80.787 to
82.673 ms; first/repeated History ticks are 88.925/84.467 to 87.198/64.461 ms.
The fresh candidate has a slow outlier; this does not establish a tail-latency
improvement.

Two desktop pilots execute all 52 interactions each, before/after then
candidate/before. The four editor/cards/History/Jump screenshots are pixel
identical to the existing reference. Live desktop hover stays essentially
unchanged: 6.8 to 6.8 ms, then 6.7 to 6.8 ms. History opening is 43.45 to 44.05 ms
in the first pilot; the reverse pilot's baseline includes a 490 ms outlier, so
its 270.25 versus 47.65 ms median is not a credible speedup estimate. Jump is
24.4 to 28.0 ms, then 26.85 to 26.35 ms. Desktop opening gains are not established,
and Jump regresses in one pilot. The previous Chromium reference (8.4 ms History,
5.3 ms Jump) was not rerun here and uses a different timing boundary. No parity
claim follows from these results.

A separate fresh-replay process-memory observation reports peak working set
841.25 to 833.57 MiB, and private commit 841.84 to 834.07 MiB. This includes startup
and is a single observation, not a live-heap or general memory-reduction claim.
The change remains opt-in; the user's preview has not been switched.

Local reports: `nativegen-clockrefresh.json`, `nativegen-clockrefresh-memory.json`,
`variants-pilot{1,2}-{before,after}.out.log`. Artifact SHA-256 values:

```text
67f75addac6456e7bf3e0d850fff1197ff1732a3aa4f4f502bf4662722c70e8d  nativegen-clockbase-o3.exe
88117ccbdd9f4dad5a6202b97ad2f2fac793a0733547dbe7701683bb578a4d03  nativegen-clockrefresh-o3.exe
98a9dd7e2e1c58dde6df8dbf1ccd4807cb59b4d916dec719cfdc83ac89e5e402  generated_clockrefresh_o3_desktop.exe
```

### Paint reuse and demand screens, 2026-10-28 (rejected)

A bounded per-fact paint-command cache captured the complete layer/offset,
z-layer and grayscale-text context. The cache used extracted `memo_update`.
Unit checks passed on Windows and Linux, and a separate desktop diagnostic
compared cached commands with fresh conversion on every frame throughout all
52 interactions. Two timing pilots, in opposite run orders, completed 52
interactions per executable per pilot. Command conversion on the first hover
frame increased from 0.26 to 0.485 ms, then 0.26 to 0.48 ms. Jump opening rose
from 24.1 to 25.9 ms, then 24.95 to 26.75 ms. History results were mixed. Context
changes and cache administration outweighed reuse. The prototype was removed;
its host dependency projection was not formally proved.

The painter already culls operations outside the damage region, and host
layer clipping already removes fully clipped commands. A second prototype
restricted shared background, gradient and shadow parsing to CSS values used
by boxes in `paintgeom`. It preserved all 655 recorded outputs. Two alternating
rounds with one warm-up measured fresh 2008.47/1957.99 ms, mixed 257.79/253.42 ms,
hover 145.00/140.04 ms and text 232.51/238.00 ms (before/candidate).

A synthetic page with 96 boxes, distinct gradients/shadows, and alternating
small/large viewports also preserved all 48 evaluator outputs. Three rounds
measured cold rendering at 18.337/15.868 ms, but total replay time regressed
from 35.57 to 47.43 ms: revealing content required parsing the newly demanded
values. The before range was 35.39-36.57 ms, candidate 46.64-49.00 ms. This
prototype was removed too. No source-transformation equivalence proof is
claimed for the rejected prototype. Earlier demand alone is insufficient;
retaining parsed values as demand changes and accounting for layout,
scrolling and navigation dependencies remain architectural work.

Private reports and patches: `paintrows-pilot{1,2}-{before,after}.out.log`,
`nativegen-paintrows-rejected.patch`, `nativegen-paintdemand.json`,
`nativegen-paintdemand-offscreen.json`, `nativegen-paintdemand-rejected.patch`.

### Binary-search boundary reuse, 2026-10-28 (rejected runtime)

Four native prototypes cached first-column binary-search boundaries for global
slots, with separate lower/upper maps capped at 1,024 keys each. They retained
boundaries when the ordered first-column keys were unchanged. Misses used the
original `Rt.bsearch`; entries used extracted `memo_update`. All versions
preserved all 655 recorded outputs. These caches have been removed from the
printer and runtime. The standalone proof below is retained for future work.

`GirSearchReuse.gbs_observations` proves that equal predicate observations
preserve the actual GIR search, including failure and fuel exhaustion.
`gbs_first_columns` specializes this to equal ordered first columns of nonempty
rows. Neither theorem assumes sorted input; both are closed under the global
context. Independent kernel checking passes for GirDeps, GirMemo,
GirIndexReuse and GirSearchReuse. This proves the reuse condition, not a
cache implementation or an end-to-end native renderer. Native projection,
representation, storage and stamp validity were adapter obligations in the
prototypes. Reserved Plan and core extraction files remain untouched.

The first prototype copied key columns. The second retained guarded accessors
to whole table snapshots instead. Five alternating rounds with one warm-up on
CPUs 0/1, without concurrent builds or profiling, compared the latter against
`8eff5c5`:

| Trace | Before median, ms | Snapshot cache, ms | Change | Before range | Candidate range |
|---|---:|---:|---:|---:|---:|
| Fresh live capture | 2022.87 | 1811.12 | -10.5% | 2003.64-2053.03 | 1806.04-1819.15 |
| Mixed | 256.29 | 251.15 | -2.0% | 251.14-261.12 | 242.18-258.97 |
| Animation-free hover | 146.08 | 148.06 | +1.4% | 139.61-150.81 | 141.54-148.81 |
| Text changes | 235.28 | 222.07 | -5.6% | 230.72-245.11 | 220.31-229.61 |

Two desktop pilots ran all 52 interactions in opposite executable orders.
Jump opening regressed 27.0/29.8 ms, then 26.4/30.85 ms (before/candidate).
History was mixed at 46.75/56.15 and 46.25/45.25 ms. Four reference scenes
(editor, cards, History and Jump) remained pixel-identical. A separate,
single-process memory observation showed peak working set 833.55/878.79 MiB
and private commit 834.06/883.12 MiB. These include startup and are not live-heap
measurements.

A third version retained only key columns and unique vector stamps, and used
direct search for tables of at most 64 rows. Windows and Linux weak-reference
checks confirmed that old non-key payloads could be collected while cached
results remained available. This did not reduce the measured process peak:
working set was 880.82 MiB and private commit 885.23 MiB. Thus whole-row retention
alone did not explain the higher process-memory observation.

Five alternating replay rounds measured fresh 2020.78/1797.43 ms, mixed
268.38/247.66 ms, hover 143.99/151.18 ms and text 243.32/233.36 ms. Two more
52-interaction desktop pilots still regressed Jump from 25.6 to 30.45 ms and
25.0 to 27.85 ms. History was 48.2/49.4 and 45.8/48.15 ms. All four scene
comparisons remained pixel-identical.

A final version delayed cache construction until the same table had received
16 searches. Its two-round rejection screen measured fresh 1989.38/1796.63 ms,
mixed 248.40/237.93 ms, hover 141.21/149.46 ms and text 226.65/228.95 ms. A paired
52-interaction desktop pilot measured Jump at 25.65/27.50 ms; both openings
were slower. History was 51.0/44.95 ms, with a slower baseline first opening.
The final version passed 71,594 targeted boundary checks, including unsorted
rows, payload edits, insertion, mutation of an old owner and eviction, plus
Windows generated-program checks and the full Linux Flambda release suite.
It was rejected because the replay saving still came with an interactive
regression. No runtime boundary cache from this experiment is shipped.

Private artifacts: `nativegen-bounds{,ref,keys,warm}.json`,
`bounds{ref,keys}-pilot{1,2}-{before,after}.out.log`,
`boundswarm-pilot1-{before,after}.out.log`,
`nativegen-bounds{ref,keys}-memory.json`, and
`nativegen-boundary-admission-rejected.patch`.

### Outcome of this round

The retained runtime gains are the allocation-free projected memo hits and
two recurring query variants with refreshed representatives, through `8eff5c5`.
The large warm-hover gain is specific to animation-free recurring states;
live desktop hover remains around 6.8 ms. Chromium parity and a general 10x
renderer speedup have not been established. Row-transform caches, paint-command
caches, demand-filtered CSS parsing and cached search boundaries did not earn
a place in the runtime on the measured mix of workloads.

Producer-maintained additions/deletions with counted joins, full CSS/template
specialization, a compositor-only animation path and broader offscreen layout
skipping remain unimplemented. The experiments identify costs and useful proof
conditions for that architectural work; they do not substitute for it.

### OL terminal integration, 2026-10-28

Terminol's current terminal elements use `data-term`, with the HTML screen
produced by `std/term.ol`. The native renderer already reported these widgets'
geometry, font metrics, focus and input, but the desktop host only composed
legacy `<ol-term>` screens. Terminal program pages were sent to the web-view
bridge and never embedded into the native page.

The host now attaches the OL page's `(root, 0)` children to their terminal
element, scopes node identities independently for each mount, and invalidates
the retained native page when terminal content changes. Sizing uses the
renderer's content-box/font metrics. Keys, focus, wheel and paste go through
the OL emulator; Windows paste has a distinct event so bracketed-paste mode
can be respected. Legacy terminal composition is retained.

Validation includes a test against the actual compiled `std/term.ol` page,
parent resolution and disjoint mount identities, application-cursor keys and
bracketed paste, plus the existing wheel and status tests. A separate live
two-PTY native fixture displayed both screens, ANSI colors and cursor, and
independently echoed input to each pane. Terminol's project view was also
rendered through the native path. The adapter is tested host code, not a new
end-to-end proof. No comparative reliability or performance claim against
Chromium follows from this integration fix; terminal-content updates now
exercise layout work that was previously missing.

### Native OL terminal execution, 2026-10-28

A dense two-pane PTY stream exposed a separate bottleneck: the terminal
program still used `ist_tick` with `OL_IVM=1`, even when the HTML renderer
used native GIR. Buffered output took roughly 6 seconds per pane and drawing
the terminal's HTML facts another 3 seconds. HTML layout itself was about
100 ms in that trace. Earlier renderer-only benchmarks omitted this cost.

The opt-in desktop build now also compiles `std/term.ol` through the existing
carried-state GIR generator, slot printer, immutable memo and indexed-range
path. Each terminal keeps its own native tables. Load/step/dump registrations
must match the program exactly; custom programs, different fuel, ordinary
builds and `OL_TERM_GEN=0` retain the interpreter. Draw ticks do not commit
state. State is dumped only for persistence or reading terminal text, rather
than rebuilding the interpreted state on each event.

Three serial Windows O3 runs of `termgen_checks` compared the same synthetic
100x40 terminal events, outputs and saved state, with `OL_GEN=1 OL_IVM=1`:

| Operation | Interpreted median, ms | Native median, ms |
|---|---:|---:|
| 32 buffered frames of 45 colored rows | 4426.6 | 104.9 |
| Draw after that backlog | 14305.3 | 3.2 |

The very large draw ratio reflects a pathological retained interpreted state;
reloading that state makes interpreted drawing much faster. These figures
are terminal-emulator timings, not end-to-end latency or a Chromium comparison.
In a live two-PTY stream, ordinary output batches fell to about 1-9 ms and
terminal-page generation to about 2 ms. Dense HTML layout still took about
60-180 ms, which remains a separate responsiveness limit.

Validation compares every output and saved state with `ist_tick`, including
ANSI colors, dense output/scrollback, discarded draws, key/paste modes, wheel,
resize, resume and save/load. It checks that old states and a second terminal
are unchanged and that unregistered programs/fuel fall back. The real two-PTY
desktop fixture displayed both colored screens and independently echoed input.
Terminal page, wheel and status checks and the ordinary-build fallback pass.

This reuses `GirCarried.genc_tick_spec`, `genc_load_spec` and `genc_dump_spec`;
`rocqchk` successfully checks `OC.GirCarried` and its dependencies. The native
printer/runtime and desktop adapter retain their existing trusted-code scope.
No new end-to-end proof is claimed, and the reserved Plan/core files are unchanged.

From `runtime/`, set `OL_STD` to the absolute path of `../std`, then build with
`OL_TERM_GEN_BUILD=1 OLR_GEN_BUILD=1 OL_DESKTOP=1 dune build --profile release
desktop/ol_desktop.exe termgen/termgen_checks.exe`. Run the checker with
`OL_GEN=1 OL_IVM=1`; an optional `.olapp` argument checks that app's embedded
terminal instead of compiling `std/term.ol`. Desktop use still requires
`OL_GEN=1 OLR_GEN=1 --native`. Package the app's `.olapp` sidecar and auxiliary
launch configuration beside a renamed preview executable; Terminol's Claude
command resolves its hooks/settings JSON relative to that executable.

### Narrower text dependencies, 2026-10-28

After native terminal execution removed the emulator stalls, a captured
two-PTY stream exposed repeated work inside the HTML renderer. A profile
showed selector matching, forced-break detection and glyph resolution
recomputing after text edits, even when their results were unchanged.

The renderer now projects nonempty text presence into `has_text`, used by
`:empty`, text-box creation and the fallback drag label. It resolves measured
or fallback widths per distinct font/glyph pair and requests missing metrics
from that shared relation. An explicit key keeps the shared glyph relation
from being unfolded into the output query. Forced-break candidates are
filtered before joining their parent boxes. Intrinsic sizing now carries only
`total`, `min` and `lh`: its functions never read word strings or inter-word
spacing. The separate paint/layout-text path still receives the full text.

Five alternating Windows O3 replay rounds, after one warm-up, ran under the
machine's benchmark queue on CPUs 0/1 against `7c9674e`. Every output multiset
matched on all 746 ticks before timing:

| Trace | Ticks | Before median total, ms | After, ms | Change |
|---|---:|---:|---:|---:|
| Dense two-PTY terminal stream | 91 | 3610.76 | 2861.12 | -20.8% |
| Text edits | 47 | 231.87 | 210.38 | -9.3% |
| Fresh editor, History and Jump | 332 | 1976.33 | 1807.14 | -8.6% |
| Mixed interactions | 140 | 252.57 | 243.56 | -3.6% |
| Animation-free hover | 136 | 141.87 | 143.90 | +1.4% |

The hover ranges overlap (137.40-158.13 / 135.48-146.02 ms); this round does
not establish a hover improvement. After the first three terminal ticks,
the 12 text-only updates have a median tick of 38.51/26.35 ms, and maximum
45.29/30.71 ms. The 38 updates changing node facts have median 57.00/32.81 ms,
but their worst tick is still 165.67/169.94 ms. Thus this reduces recurring
text costs without solving the largest structural-update stalls. Replay
times measure renderer execution, not presented-pixel latency.

All 145 renderer checks pass, including new carried-state cases for static
and hovered `:empty`, insertion/removal of text and children, repeated glyphs
in different fonts, metric arrival/replacement/removal, forced-break edits,
equal-width paint changes and intrinsic-width growth/shrinkage. The live
two-PTY fixture independently echoes input to both panes; its final image is
pixel-identical to the preceding native-terminal build. The compiled OL
program retains its checker-accepted invariants.

`OlrTextDeps.v` proves the set-valued query equivalences for presence,
forced-break filtering, shared glyph widths/requests and projecting metrics
before a consumer. No uniqueness premise is needed for the glyph or metric
rewrites. All six results are closed under the global context and pass
independent kernel checking with `rocqchk`. These are relational rewrite
proofs, not a full old-to-new compiled-program equivalence certificate;
elaboration, native printing and host integration retain their existing
trusted-code scope. The reserved Plan/core files remain untouched.

Private artifacts: `terminal-layout-baseline.ticks`,
`terminal-layout-textmetrics.json`, `terminal-layout-by-change.json`,
`textmetrics-checks.log`, `textmetrics-proof.log`, `textmetrics-kernel.log`,
and `textmetrics-terminal-smoke.png`.
