# Verified runtime optimizations, 2026-11-10

Recursive indexes now survive incremental ticks, and Wasm can retain an unchanged replacement table's existing storage. Both changes run in the production path and have closed Rocq correctness proofs. The complete measurements, hashes, commands and diagnostic output are in [the accompanying JSON](production-2026-11-10.json).

## Before and after at N=1000

Microseconds per tick, using the median of two independently launched run medians. Each run takes 11 samples of complete traces. These are trace averages, **not p95 latency**. Run order was before, after, after, before. See the JSON for both individual measurements; variation in the larger interpreter workloads is material.

| Profile | Incremental before | Incremental after | Wasm before | Wasm after |
| --- | ---: | ---: | ---: | ---: |
| inbox-read | 304.5 | 393.6 | 612.2 | 392.4 |
| inbox-change | 1,842.7 | 1,931.1 | 562.9 | 402.9 |
| sales-read | 396.8 | 488.2 | 3,448.1 | 1,198.3 |
| sales-change | 3,364.1 | 3,620.2 | 3,190.1 | 2,042.6 |
| stock-change | 5,323.2 | 4,888.6 | 2,053.1 | 1,345.0 |
| jobs-idle | 470.8 | 561.9 | 91.7 | 90.4 |
| jobs-ready | 529.8 | 560.1 | 89.8 | 100.1 |
| jobs-claim | 955.0 | 973.7 | 62.1 | 59.1 |
| acl-read | 3,212.1 | 1,036.8 | 94.3 | 92.1 |
| acl-revoke | 3,258.8 | 1,138.5 | 103.0 | 97.4 |

The gains are concentrated: incremental permission reads improve **3.1x**, permission revocation **2.9x**, Wasm sales reads **2.9x**, and Wasm stock changes **1.5x**. Some nonrecursive interpreter reads regress: inbox reads by 29%, sales reads by 23%, and idle jobs by 19%, each about **90 microseconds**. These programs use the original evaluator directly inside the new carry wrapper; the remaining regression has not been isolated. It is a measured limitation, not a universal speedup claim.

N=1000 means 48,000 inbox facts, 40,000 purchases/SKUs, 40,008 job/lease facts, or 14,000 permission facts. Every measured case passed the output, state and delta preflight and subsequent output/final-state checks. The final binary also completed the full four-backend matrix at N=10, 100 and 1000: **120 successful cases**, plus the repeated before/after comparisons. No successful timing uses an evaluator fallback.

Separate instrumented runs support the mechanisms. Permission-read index preparation falls from 2,655 to 483 microseconds/tick and from 6.91 MB to 1.35 MB allocated/tick; the whole profiled incremental tick falls from 7.53 MB to 1.96 MB allocated. Wasm sales-read reclaim checking/compaction falls from 2,020 to 0.95 microseconds/tick, while its module call falls from 1,372 to 1,242 microseconds. Stock reclaim cost falls from 1,118 to 546 microseconds/tick; actual writes still replace tables. These are instrumented means, distinct from the batch medians above.

## What changed

- [IncrMemo.v](../../theories/IncrMemo.v) carries one index memo per relation, separately from the existing id maps. Reuse requires full fact-list equality. Changed facts rebuild the index; a missing indexed relation evicts its entry. `ist_with` clears carried state. Programs without recursive strata call the original incremental evaluator directly. The proof preserves the exact result and fuel/failure behavior, including index structures, and maintains the cache invariant.
- [GirRetain.v](../../theories/GirRetain.v) compares a generated replacement with the previous table. Equal rows return an array view of the existing buffer through the already supported `PToList`/`PArr` operations. This prevents repeated unchanged tables from growing the carried arena and triggering compaction. Row equality rejects malformed rows; the GIR refinement is unconditional over arbitrary inputs. The production Wasm compiler enables this independently of fusion. `OL_WASM_RETAIN=0` disables it for A/B diagnostics.

The changes do **not** make state maintenance constant time. Wasm still generates the replacement and its delta, and a real change still replaces the table. The interpreter still assembles recursive inputs, checks cache facts, and rebuilds ordinary indexes after sparse writes. Those remaining scans explain the gap to the handwritten controls. The benchmark-only index-reuse prototype from the [investigation](investigation-2026-11-10.md) has a different representation contract and should not be confused with the proved production memo.

## Validation

- Full Rocq project build and extraction, including the updated carried-state and cost proofs; both new top-level proofs report `Closed under the global context`.
- 49 production cache differential ticks plus physical index reuse, eviction, restoration, evaluator isolation and exhausted-fuel checks; a separate 60-tick graph mutation trace also passes.
- GIR retention checks include changed/unchanged, empty, duplicate, unordered and malformed rows.
- Incremental server regressions cover todo, rooms and timers, including rollbacks and restores. Wasm carried-state checks cover strings, deletions, tiny/zero gaps and forced reclamation. Eighty unchanged replacement ticks trigger no compactions at a 64 KiB threshold; subsequent same-size string replacements agree with the interpreter.
- The proved stateful primitive library passes its generated-program checks. Reach tests pass 4,248 primitive cases, generated ticks, cache invalidation, restored state and injected-failure recovery.
- All five benchmark sources pass fresh strict checks; all 40 small smoke cases pass. Repository inventory/link validation and whitespace checks pass.

## Measurement details

Implementation: `4f92fe6`; baseline snapshot: `10a2365`. Both executables were built with OCaml 5.3.0+flambda in `ol-dev:wasmrt`. Timings ran through `benchq` with the proof build paused and no concurrent builds/tests from this task. Docker used Linux CPU 3 and a 6 GiB limit; benchq reserved two Windows cores. Those CPU namespaces differ, so this is not a claim of exclusive physical-core isolation. Reclamation settings stayed at their defaults.

The initial relocated-binary attempt could not locate standard modules and produced no timing. Setting `OL_STD=/work/std` fixed the harness environment; those failed cases and preliminary tuning binaries are excluded from the final comparison. The [initial baseline](baseline-2026-11-10.md) and [profiling investigation](investigation-2026-11-10.md) remain historical records.
