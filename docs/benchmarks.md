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
| [renderer](../bench/renderer/README.md) | Historical native/browser renderer experiment, pinned source revision |
| [renderer/Wasm](../bench/renderer/wasm/README.md) | Historical Wasm experiment and traces |
| [language writability](../bench/llm/README.md) | Model tasks, reference solutions and hidden HTTP tests |
| `bench/terminol/` | External Terminol application workloads |

Keep teaching programs under `examples/`. Frozen benchmark fixtures intentionally
preserve a workload; update them only when defining a new measurement. Record
the revision, toolchain, hardware, environment flags and sampling method with
results. Tables retained from an experiment describe that experiment, not the
current compiler. API runs require explicitly configured credentials; reference
tests do not. Generated transcripts and source snapshots are ignored.

## Terminol harness

Terminol is a separate application; its compiled artifact and recorded inputs
are not supplied by this repository. `bench/terminol/tbench_build.ps1` uses
`dune` from the active environment rather than a personal opam installation.
It accepts `-Root`, `-Log`, `-Targets` and `-BuildDir`.

For `tbench_run.sh`, set `TB_APP` to the compiled `.olapp`, `TB_BUILD` to the
Dune `default` output directory containing `bench/tbench.exe`, and `TB_WORK`
to a fixture/output directory (default `scratch/terminol`). It must contain
`tbench_diff_mid.txt`, `tbench_files.txt` and `tbench_log.txt`.

```sh
bash bench/terminol/tbench_run.sh baseline 3 -- startup,idle,typing
```

For the historical native-renderer workload, also set `TB_RENDERER` to a host
from the renderer experiment that supports `--screenshot`, and `TB_STATE` to
a seed `state.olstate`. Supply `tbench_feed_small.txt` under `TB_WORK`.
The current standard desktop host is not claimed to provide that experiment's
renderer options. Both runners preserve existing results and require a new
name for another run. Timing without the old external scheduler is not directly
comparable to its pinned-core historical measurements.
