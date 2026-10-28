# Native renderer experiment, 2026-10-27

This is an opt-in experiment on `codex/renderer-nativegen`, based on
`renderer-gen`. It is not the default renderer or the Terminol preview.
The renderer sources and layout checks are copied from `renderer-ivm` at
`f240350`; its compiled-expression evaluator and desktop font changes have
not been merged into this branch. All 655 recorded renderer ticks agree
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
ranges (at most 16 positions) use a direct scan. Ephemeron caches do not
retain dead vectors, and in-place insertion invalidates a vector's indexes
before changing its contents or hash.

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
`GIR_MEMO_PROFILE=1` reports CPU time and cache hits/misses by definition;
`OLGEN_LABELS=PATH` writes the matching definition-to-relation labels during
generation. Neither diagnostic mode belongs in final timing runs.

The comparison runner alternates candidates after warmup under `benchq`,
pinned to CPUs 0/1 on an i5-13600KF. The reference is the shipped
`renderer-ivm` executable built with OCaml 4.14 Flambda/O3; this comparison
includes compiler and runtime differences. Recorded traces contain private
page text and remain local. Reports contain only hashes, counts and timings.

Validation includes the existing generated-code/reference tests on eight
programs, repeated and interleaved memoization tests against GIR semantics
and language ticks, 40,000 free-variable/sharing checks, and 50,003 indexed
range/order checks plus insertion invalidation and boundary cases.

## Current timings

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

## Integration still required

Before this can become a production renderer, preserve the existing IVM
improvements, eliminate representative-workload regressions, and repeat
desktop visual/input tests and the Chromium comparison. GIR currently
consumes the older expression trees; integrating with `renderer-ivm` must
use `Plan.ctree`/`texp` and adapt the corresponding proofs, since `cexpr` on
that branch is now an executable function. Memory use and startup also need
separate measurement. The current desktop preview remains on `renderer-ivm`.
