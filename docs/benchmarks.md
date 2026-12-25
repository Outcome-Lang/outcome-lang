# Benchmarks and reproducibility

`bench/` holds workload sources, drivers and selected historical measurements.
`runtime/bench/` holds OCaml benchmark executables. Build and run instructions
for the main tick suite are in [bench/README.md](../bench/README.md). Some older
performance scripts use an external `benchq` scheduler; install/configure that
tool before running them. It is not distributed with OL.

| Harness | Purpose |
| --- | --- |
| `bench/run.sh`, `bench/suite.sh` | Comparable OL, C, OCaml and Rust workloads |
| `bench/corpus.sh` | HTTP task references and larger application workloads |
| [HTTP service holdout](../bench/corpus/http-holdout.md) | End-to-end HTTP p95, throughput and server memory on unchanged services across two Wasm compilers and the incremental interpreter |
| [Common apps](../bench/apps/README.md) | Retained inbox, sales, stock, jobs and permissions; native/incremental/Wasm scaling comparisons |
| `bench/fusionvar/` | Frozen compiler-optimization variants |
| [Wasm ceiling](../bench/wasmceiling/README.md) | Handwritten Wasm controls |
| [language writability](../bench/llm/README.md) | Model tasks, reference solutions and hidden HTTP tests |

*Historical desktop renderer (`bench/renderer/`) and external Terminol (`bench/terminol/`) harnesses moved to [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop).*

Keep teaching programs under `examples/`. Frozen benchmark fixtures intentionally
preserve a workload; update them only when defining a new measurement. Record
the revision, toolchain, hardware, environment flags and sampling method with
results. Tables retained from an experiment describe that experiment, not the
current compiler. API runs require explicitly configured credentials; reference
tests do not. Generated transcripts and source snapshots are ignored.

## Indexed scratch arrays

The [histogram service](../examples/algorithms/histogram.ol) processes eight
data-dependent writes to ten bins, proves a unique response per request, and
returns the count for B. To compare compiler revisions, point each executable
at the same copy of this source and disable proof-cache reuse.

```sh
/usr/bin/time -v "$OL" check examples/algorithms/histogram.ol --strict --fresh
"$OL" gen wasm examples/algorithms/histogram.ol /tmp/histogram.wasm --strict --sandbox \
  --input-facts 1 --state-facts 1 --value-size 64 --int-max 1114112 --memory-mib 16
"$OLVERIFY" /tmp/histogram.wasm --sandbox \
  --input-facts 1 --state-facts 1 --value-size 64 --int-max 1114112 --memory-limit-mib 16
```

The peak RSS from `time` measures the compiler process. The 16 MiB ceiling
in the certificate applies to Wasm linear memory during execution.

On a Core i5-13600KF running the x86-64 Linux build with OCaml 5.3.0,
revision `c9807e3` reached the 3 GiB proof limit after 151 seconds on
the eight-write source. With the indexed scratch changes, five fresh
checks gave the medians below. The sixteen-write case changes only the
loop bound. Both Wasm artifacts passed standalone certificate verification.

| Writes | Source check | Compiler peak RSS | Certified reference steps per tick |
| ---: | ---: | ---: | ---: |
| 8 | 0.07 s | 24.1 MiB | 309,820 |
| 16 | 0.12 s | 25.6 MiB | 653,420 |

## External desktop workload harnesses

The Terminol terminal-emulator benchmarks, native/Wasm renderer experiments,
and `std/term.ol` Unicode width benchmarks now live alongside the desktop host
in [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop).
