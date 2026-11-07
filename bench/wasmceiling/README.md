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

Build and check: `sh build.sh && node check.mjs` (wasm-tools, node). Time:
`cd host && cargo build --release && benchq -Kind headless -Cores 2 -- ./target/release/wasmhost.exe ..`.
`var/` holds the WAT idiom variants measured (memory.copy vs inline stores,
compare chain vs class table, br_table vs if-chain, full memory.fill vs used-slot clearing).
