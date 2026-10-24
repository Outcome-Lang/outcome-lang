#!/usr/bin/env bash
# Runs the benchmark suite on ol and on hand-written Rust (one pinned core each,
# through benchq), REPEATS times each (default 3), checks both produce identical
# output, and prints per-benchmark slowdowns (medians over the repeats) and their
# geometric mean. Writes scratch/suite-latest.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
host="$(pwd -W 2>/dev/null || pwd)"
reps=${REPEATS:-3}
: > scratch/suite-rust.txt
: > scratch/suite-ol.txt
for i in $(seq 1 "$reps"); do
  benchq -Kind headless -Cores 2 -Name "ol-suite-rust-$i" -- bash -c \
    "MSYS_NO_PATHCONV=1 docker run --rm --cpuset-cpus=3 -v '$host':/work -w /work rust:1.82-slim ./bench/rust/target/release/suite </dev/null" \
    >> scratch/suite-rust.txt 2>&1
  benchq -Kind headless -Cores 2 -Name "ol-suite-ol-$i" -- bash -c \
    "MSYS_NO_PATHCONV=1 docker run --rm --cpuset-cpus=3 -v '$host':/work -w /work ol-dev:par ./runtime/_build/default/bench/suite.exe bench </dev/null" \
    >> scratch/suite-ol.txt 2>&1
done
python bench/suite_score.py
