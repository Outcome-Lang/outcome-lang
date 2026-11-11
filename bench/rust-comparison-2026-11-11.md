# OL versus Rust, 2026-11-11

Fresh comparison at `1ec2fc90951cf106b1f69a648d33353316309878`, after the
secondary-index change. The existing todo, reachability and report workloads
and Rust implementations are unchanged. The [measurement record](rust-comparison-2026-11-11.json)
contains all run results, response hashes, source/binary hashes, toolchain
details, correctness logs and runner scripts.

Microseconds per operation, lower is better. Each number is the median of three
independently launched run medians. Each launch uses 11 adaptive batch samples
with a target batch duration of 2 ms. Rust/interpreter/Wasm order rotates across
the three rounds for each workload.

| Workload | Rust | OL interpreter | OL Wasm | Wasm / Rust |
| --- | ---: | ---: | ---: | ---: |
| Todo GET, 10 items | 0.402 | 5.619 | 2.002 | 5.0x |
| Todo GET, 100 items | 3.354 | 49.297 | 14.007 | 4.2x |
| Todo GET, 1,000 items | 32.777 | 660.002 | 133.380 | 4.1x |
| Reachability, 200 nodes | 5.489 | 253.618 | 56.058 | 10.2x |
| Report, 300 customers / 1,500 orders | 21.670 | 663.280 | 152.379 | 7.0x |

The compiled-Wasm gap remains about 4-10x for these workloads. The previous
`cf1c87e` run measured 1.964/13.891/132.814 microseconds for the three Wasm GET
sizes, 57.328 for reach and 143.439 for report. These shared-workstation reruns
do not establish a new speedup from secondary indexes.

Todo GET renders the entire table, reach is recursive and starts cold, and
report groups all orders and uses a first-key customer join. They do not
exercise the repeated account/user equality lookups accelerated in the
[secondary-index experiment](apps/secondary-indexes-2026-11-11.md). The newer
inbox/sales/stock/jobs/ACL fixtures have handwritten OCaml controls, with no Rust
ports yet. Their speedups should not be transferred to this comparison.

POST at 1,000 todos also ran: Rust 0.011, interpreter 68.717, Wasm 32.030
microseconds. It is excluded from the ratio table because Rust appends and pops
one vector element, OL constructs a next state and delta, and the Wasm harness
also reloads the seed state. These are different amounts of state-update work.

## Configuration and checks

- Rust 1.82.0, release optimization level 3, LTO, one codegen unit: the same
  pinned compiler/configuration as the previous comparison, not a claim about
  the newest Rust compiler.
- OL interpreter: `OL_INCR=ist`, OCaml 5.3.0+flambda. Each request starts from
  the same immutable warmed state for todo; reach/report start cold because
  those programs do not retain their state after a tick.
- OL Wasm: `OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE=1`, the default
  mixed primitive library. Todo GET retains module state across requests;
  POST/reach/report reload the seed state inside each measured call. Wasm uses
  fresh request IDs and checks each timed response.
- All 54 timed cases matched response lengths and FNV hashes for their
  workload. Fifteen check-only cases passed before timing, including
  reference/interpreter agreement and Wasm state, delta and output checks.
- All timings ran through `benchq`, reserving two Windows cores. Executables
  ran in the same `ol-dev:wasmrt` environment on Linux CPU 3, limited to 6 GiB.
  No build or test from this task overlapped timing. The workstation is shared;
  Windows/Linux CPU numbering does not establish exclusive physical isolation.
- HTTP, SQLite, disk persistence, source compilation and Wasm compilation are
  excluded. These measure handler/evaluator work, not durable server latency.

The JSON includes the previous revision's medians and changes from them, plus
the exact build, check and measurement scripts. Raw regenerable outputs remain
in ignored scratch directories; this report and its measurement record are the
committed snapshot.
