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

## External desktop workload harness (Terminol)

The scripts under `bench/terminol/` measure an external OL desktop terminal
emulator application (Terminol) whose compiled `.olapp` and recorded session
fixtures are maintained outside this repository. `bench/terminol/tbench_build.ps1`
uses `dune` from the active environment and accepts `-Root`, `-Log`, `-Targets`
and `-BuildDir`.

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

### Unicode width lookup

The immutable byte-table classifier in `std/term.ol` was compared with the
classifier from OL `815eaea`. Both processed all 1,114,112 code points with
the same results as OL's xterm Unicode 11 oracle. The oracle keeps OL's
existing width of one below U+00A0 and for surrogate code points. To check
the installed classifier, set `XTERM_DIR` as described in
`runtime/test/term_conf/xterm_dump.js` and run these commands from the OL checkout.

```sh
node runtime/test/term_conf/widths.js --fixture > width.ol
ol gen wasm width.ol width.wasm
olverify width.wasm
node runtime/test/term_conf/widths.js --check-wasm width.wasm
```

On an i5-13600KF with Node 24.13.1, the median sweep fell from 451 ms to
181 ms across seven alternating runs. This includes encoding an input,
running one Wasm tick and checking its output for each code point. The
standalone module shrank from 65,257 to 11,596 bytes. The new classifier
emitted identical bytes through the desktop primitive library and the
certificate-producing compiler.

For the full-application measurement on the external terminal workload (using the
same compiler and Wasmtime 37.0.3 on Linux x86-64, changing only `std/term.ol`),
the application Wasm was byte-identical and the terminal Wasm shrank from
1,723,535 to 1,547,612 bytes. These are median burst times across five
alternating runs on one logical CPU with warmed incremental Wasm bundles.

| Terminol workload | Previous | Byte tables |
| --- | ---: | ---: |
| 2,400 mixed Unicode and ANSI lines | 152.4 ms | 148.2 ms |
| Stock 20,000-line ASCII compilation log | 1,879.1 ms | 1,882.1 ms |

Run `tbench APP.olapp startup,burst` for each bundle. The stock log uses the
default environment. For the Unicode workload, set `TB_LOG` to a file made
with the following Python code. Keep the default 16,384-byte chunks.

```python
from pathlib import Path
line = "Compiling 端末 日本語 🚀 e\u0301 \x1b[32mready\x1b[0m\n"
Path("unicode-burst.txt").write_bytes((line * 2400).encode("utf-8"))
```

Separate runs with `TB_CHECK=1` and `TB_DIGEST` agreed with reference ticks
and produced identical state and output digests across builds for all 89
Unicode ticks and all 369 ASCII ticks.
