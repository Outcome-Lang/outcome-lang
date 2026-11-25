# HTTP service holdout, 2026-11-25

The compiler at `677f686` and its parent `a844e3f` emitted **byte-identical Wasm modules for all three services**. Each service therefore provides a comparison between incremental Wasm and the incremental interpreter, and a control for how much timing can vary when the generated code is identical. The ticket and reservation services keep mixed-type rows. Shipping has no state. None of the three uses a maintained page window or the new all-integer secondary index.

## Workloads

The services and traffic mixes were selected before timing. All three OL sources were identical across revisions.

- [Tickets](../llm/tasks/tickets/reference.ol) held 256 tickets with text titles and statuses. Filtering for done returned two tickets. Filtering for open returned 192. Every request checked the complete ordered response.
- [Reservations](../llm/tasks/reservations/reference.ol) held 128 rooms with string keys. Each client booked and cancelled twice, then read the room. Every write changed state. The four clients used disjoint rooms and shared a single durable SQLite database.
- [Shipping](../../examples/shipping/shipping.ol) served stateless quotes across 64 order IDs. The requests covered letter and box prices and a domain error for zero weight.

## HTTP results

Each value is the median of three fresh server launches. Latency is client-observed p95 in milliseconds, measured through receipt of the entire response. Throughput is completed requests per second. RSS is server process resident memory in MiB immediately after the timed traffic. Peak RSS includes compilation and startup. Each column is aggregated independently. [Per-launch measurements and module hashes](results-2026-11-25/http.csv)

| Workload | Backend | p95 ms | Requests/s | End RSS MiB | Peak RSS MiB |
|---|---|---:|---:|---:|---:|
| Tickets, 2 returned | Previous Wasm | 0.375 | 23,465 | 174 | 174 |
| | Current Wasm | 0.375 | 23,332 | 174 | 174 |
| | Interpreter | 0.442 | 19,352 | 29 | 29 |
| Tickets, 192 returned | Previous Wasm | 0.617 | 13,415 | 179 | 179 |
| | Current Wasm | 0.694 | 12,621 | 178 | 178 |
| | Interpreter | 1.088 | 4,846 | 30 | 30 |
| Reservations, 80% writes | Previous Wasm | 9.062 | 767 | 572 | 649 |
| | Current Wasm | 9.141 | 764 | 576 | 647 |
| | Interpreter | 8.992 | 742 | 30.5 | 30.5 |
| Shipping | Previous Wasm | 0.314 | 28,140 | 50 | 71 |
| | Current Wasm | 0.310 | 28,051 | 54 | 56 |
| | Interpreter | 0.331 | 23,469 | 27 | 27 |

On the busy ticket queue, current Wasm handled 2.6 times as many requests per second as the interpreter. Previous Wasm already had that advantage. On reservations, both Wasm versions and the interpreter had about 9 ms p95. Current Wasm's median RSS was already 575 MiB when the service became ready, before admitting benchmark traffic.

A separate reservation run sampled the server's SQLite commit timer before warm-up and after clients finished. Time inside group commit accounted for **90.2% of elapsed wall time** on both Wasm versions and **90.8%** on the interpreter (median of three runs each). This explains why improving rule execution alone has little leverage on this write workload with this disk and durability setting. [Commit measurements](results-2026-11-25/commits.csv)

## Testing the deadline index with a busy queue

As a separate control, the existing Jobs program ran at 40,000 jobs with two deadlines. The ordinary cutoff admitted 32 jobs. The backlog cutoff admitted 30,000. Both traces polled the same four populated queues and one missing queue, using identical rows, leases and OL code. The table shows warm in-process microseconds per poll, averaged across each five-event batch, then aggregated across three launches. [Per-launch control results](results-2026-11-25/jobs.csv)

| Jobs due before filtering leases | Previous Wasm | Current Wasm | Interpreter |
|---|---:|---:|---:|
| 32 of 40,000 | 7.97 | 1.97 | 1.44 |
| 30,000 of 40,000 | 373.66 | 436.16 | 1,080.20 |

The compiler selected the `(queue, due, id)` ordering in both cases. It cut time by 75% at the narrow cutoff and **increased time by 17%** at the broad cutoff relative to the previous compiler. In every backlog launch the updated compiler took longer. The range path restores the original row order by sorting its matches.

## Choosing the range index at request time

The adaptive compiler counts qualifying rows from the index's binary-search positions before copying any matches. For an already keyed scan it compares that count with the size of the requested queue. For an original full-table scan it compares with the size of the table. Both counts include pending insertions and removals. At or below one sixteenth it uses the deadline index. Above that it runs the original scan in row order. Writes still maintain the index for future selective requests.

The cutoff comes from a calibration sweep on 40,000 jobs. With 5% due, the index took 21.45 µs per poll and the original scan took 24.06 µs. With 10% due, the index took 43.48 µs and the scan took 41.37 µs. The fraction is a heuristic. Row width, queue size, and the work a rule does for each matching row can move the crossover.

The following validation used fresh launches and held the cutoff fraction fixed. Times are warm in-process µs per poll, measured over the same five queues as the control above. Each cell is the median of three launches pinned to CPU 2, with the backend order rotated. The scan control used `a844e3f` and the unconditional deadline-index control used `960ff1d`. [All calibration and validation launches](results-2026-11-25/adaptive-jobs.csv)

| Jobs | Deadline order by job ID | Jobs due | Queue scan | Deadline index | Adaptive |
|---:|---|---:|---:|---:|---:|
| 40,000 | Ordered | 32 | 8.03 | 1.96 | 2.28 |
| 40,000 | Ordered | 2,000 | 23.76 | 20.88 | 21.80 |
| 40,000 | Ordered | 10,000 | 100.70 | 113.63 | 101.48 |
| 40,000 | Ordered | 30,000 | 383.66 | 431.23 | 384.47 |
| 40,000 | Shuffled | 32 | 8.08 | 2.04 | 2.17 |
| 40,000 | Shuffled | 2,000 | 25.01 | 28.69 | 29.74 |
| 40,000 | Shuffled | 30,000 | 386.00 | 674.60 | 409.99 |
| 4,000 | Ordered | 3,000 | 25.24 | 31.16 | 26.33 |

At 75% due, dispatch recovered the original queue-scan time to within 1 µs on the ordered 40,000-job dataset. Shuffling which job IDs received each deadline made sorting the matches more expensive. At 5% due on shuffled data, the selector chose the index and took 29.74 µs against 25.01 µs for scanning. Counting also has a measurable cost on small queues. With 320 of 4,000 jobs due, adaptive took 4.97 µs against 4.14 µs for scanning.

Tickets, Reservations and Shipping emitted the same module hashes as in the HTTP holdout. Their queries do not use this new choice.

## Reproduction

Build the committed extracted runtime in each revision with OCaml 5.3.0+flambda and Wasmtime 37.0.3 (`cd runtime && dune build bin/ol.exe`). Run the [HTTP driver](http_holdout.py) on Linux with Python 3.11+, passing the two checkout roots and a fresh CSV path.

```sh
python3 bench/corpus/http_holdout.py /tmp/previous /tmp/current http.csv
python3 bench/corpus/http_holdout.py /tmp/previous /tmp/current commits.csv --commit-probe
```

The runs used Docker on WSL2, an i5-13600KF, one server worker pinned to CPU 2 and four closed-loop HTTP/1.1 clients restricted to CPUs 4, 6, 8 and 10. The host reported separate cores for these five CPU IDs. Both Wasm servers used `OL_GEN=1 OL_GEN_KIND=w OL_WASM_SKIP=1 OL_WASM_DELTA=1 OL_WASM_EXTREMA=1 OL_WASM_FUSE=0`. The interpreter used the current binary with generated code disabled. The stateful servers loaded copies of the same API-seeded SQLite snapshot from the Linux filesystem in WAL mode with full synchronization.

The driver warmed each connection with 20 requests and rotated backend order. It checked every status and body, read back the final state, compared persisted application tables with the seed, and collected the server's generated-tick count on shutdown. The HTTP comparison covered 109,440 timed requests. Both Wasm builds reported compiled execution for every warm-up, timed and final-check tick. These timings cover loopback HTTP and local storage with four clients. TLS, external services and multi-worker deployments require their own measurements.

For the Jobs control, apply this study's `runtime/bench/appbench.ml` diff against `677f686` to both measured checkouts. In each, build `runtime/bench/appbench.exe` with `cd runtime && dune build bench/appbench.exe`. From the checkout root run `runtime/_build/default/bench/appbench.exe wasm jobs-backlog 1000` with the flags above and `OL_STD=$PWD/std`. Repeat with `jobs-ready` and with backend `incr`, pinning all launches to CPU 2. The harness verifies outputs, state, and both directions of the state change before timing.

For the adaptive sweep, copy the current Jobs fixture function and `jobs-backlog` profile registration from `appbench.ml` to each control while preserving its compiler integration. Run `jobs-backlog` at scale 100 or 1000. Set `APPBENCH_JOBS_CUTOFF=0` for zero jobs, `1000` for 32 jobs, or `1000000 + K - 1` evaluated as an integer for K jobs when K is at least 32. Set `APPBENCH_JOBS_SHUFFLE=1` for the shuffled distribution. The fixture uses a fixed seed across all three backends.
