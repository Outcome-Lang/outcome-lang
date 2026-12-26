# Wasm ceiling: hand-written Wasm against hand-written Rust

Measures what a Wasm backend could reach at best: the suite's three programs
(todo GET/POST, reach-200, report-300x1500) hand-written in WAT the way a good
compiler would emit them (flat tables, bump arena per tick, byte-class escape
table, open-addressing hash for grouping, binary search on sorted tables; no
dense indexing by key, no precomputed output), run in wasmtime (Cranelift,
opt-level speed) from a Rust host that also times, in the same process:

- `suite-rust`: the suite's Rust (bench/rust/src/bin/suite.rs, verbatim), the
  yardstick behind every "ol vs Rust" number in bench/README.md;
- `flat-rust`: Rust written the same way as the Wasm, so the remaining gap is
  the engine's.

Outputs are checked byte-equal to the suite's Rust before timing. 2026-11-07,
benchq headless 2 cores, medians of 11 samples, two runs agreeing within 10%:

| benchmark | suite-rust µs | flat-rust µs | wasmtime µs | wasm/suite | wasm/flat |
|---|---|---|---|---|---|
| todo-get-10 | 0.72 | 0.18 | 0.17 | 0.23x | 0.9x |
| todo-get-100 | 5.4 | 1.8 | 1.6 | 0.30x | 0.9x |
| todo-get-1000 | 65 | 18.8 | 16.7 | 0.26x | 0.9x |
| todo-post-1000 | 0.025 | 0.002 | 0.015 | 0.61x | 6x (host-call cost, ~13 ns) |
| reach-200 | 6.8 | 0.34 | 0.65 | 0.10x | 1.9x |
| report-300x1500 | 28 | 7.2 | 7.4 | 0.25x | 1.0x |

## From OCaml (runtime/wasmrt), as the server will call it

The same modules through `runtime/wasmrt` (OCaml bindings to wasmtime's C API,
the same wasmtime, Cranelift speed; 37.0.3 when these were measured, 48.0.12 now) by `runtime/bench/wasmbench.ml`:
outputs checked against the Rust suite's FNV hashes, ticks timed with the
same method (adaptive batch, median of 11, median of 3 runs), plus a *bare
call* (`tick_len`, which only reads a global): the host-to-Wasm call cost,
which the Rust host now also reports. 2026-11-07, benchq headless 2 cores,
two alternating runs per host; the OCaml host runs in Docker (ol-dev:wasmrt,
Linux, WSL2 VM), the Rust host natively on Windows; the machine had other
agents' builds on it, run 2 of the OCaml host was noisier, so its run 1 is
shown (run 2 within 10% except todo-get-1000, 24 µs median / 18.3 min).

| benchmark | Rust host wasmtime µs | OCaml host wasmtime µs | Rust bare call ns | OCaml bare call ns |
|---|---|---|---|---|
| todo-get-10 | 0.166 / 0.180 | 0.172 | 13.2 / 13.6 | 18.3 |
| todo-get-100 | 1.66 / 1.68 | 1.61 | 13.3 / 13.4 | 18.0 |
| todo-get-1000 | 16.9 / 17.0 | 16.8 | 15.6 / 13.5 | 18.0 |
| todo-post-1000 | 0.015 / 0.015 | 0.019 | 13.4 / 14.4 | 18.0 |
| reach-200 | 0.74 / 0.63 | 0.65 | 14.0 / 13.2 | 18.1 |
| report-300x1500 | 9.0 / 7.4 | 7.4 | 13.7 / 13.7 | 18.0 |

So a call from OCaml costs about 18 ns against Rust's 13.5 (about 4.5 ns more:
the C stub, the unchecked-call argument array, the `Some` box); tick times
are the same within noise. For the server the per-tick call overhead is
negligible next to any tick; what will matter is moving facts in and out
(the codec), not the call.

Run: `./scripts/wasmrt.sh 'cd runtime && dune build bench/wasmbench.exe'` then
`benchq -Kind headless -Cores 2 -- bash -c "OL_DOCKER_FLAGS=--cpuset-cpus=3 ./scripts/wasmrt.sh './runtime/_build/default/bench/wasmbench.exe bench/wasmceiling'"`
from the repo root (after `sh build.sh` here, in the image or with wasm-tools).

Build and check: `sh build.sh && node check.mjs` (wasm-tools, node). Time:
`cd host && cargo build --release && benchq -Kind headless -Cores 2 -- ./target/release/wasmhost.exe ..`.
`var/` holds the WAT idiom variants measured (memory.copy vs inline stores,
compare chain vs class table, br_table vs if-chain, full memory.fill vs used-slot clearing).
