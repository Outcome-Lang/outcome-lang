#!/usr/bin/env bash
# The suite workloads on hand-written Rust, Node and Python and on OL
# (interpreter and compiled Wasm), in one pinned Docker session.
# usage: bash bench/compare.sh OUTDIR [ROUNDS]
#   OUTDIR is new, under ignored scratch/ (for example scratch/compare-1).
# Needs: runtime/_build/default/bench/suite.exe built in ol-dev:wasmrt
#   (bash scripts/wasmrt.sh 'cd runtime && dune build bench/suite.exe');
#   Docker images ol-dev:wasmrt, rust:1.82-slim, node:24-bookworm-slim,
#   python:3.13-slim-bookworm; benchq on PATH (every timed round is queued).
# Each round runs every workload on every implementation, in an order that
# rotates between rounds. Rust runs in each container as the yardstick: its
# numbers should agree across containers. Then bench/compare_summary.py
# writes OUTDIR/summary.md and OUTDIR/results.json.
set -euo pipefail
cd "$(dirname "$0")/.."
out="${1:?usage: bash bench/compare.sh OUTDIR [ROUNDS]}"; rounds="${2:-3}"
host="$(pwd -W 2>/dev/null || pwd)"
mkdir "$out"
git rev-parse HEAD > "$out/revision.txt"; git status --short > "$out/status.txt"
if [ ! -x bench/rust/target/release/suite ] && [ ! -f bench/rust/target/release/suite ]; then
  MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host":/work -w /work rust:1.82-slim \
    bash -c 'rustc -Vv; cargo build --release --manifest-path bench/rust/Cargo.toml --bin suite' > "$out/build-rust.log" 2>&1
fi
flags='--cpuset-cpus=3 --memory=6g --memory-swap=6g'
ol="docker run --rm --init $flags -v '$host':/work -w /work ol-dev:wasmrt opam exec --switch=5.3.0+flambda -- bash bench/compare_inner.sh"
nd="docker run --rm --init $flags -v '$host':/work -w /work node:24-bookworm-slim bash bench/compare_inner.sh"
py="docker run --rm --init $flags -v '$host':/work -w /work python:3.13-slim-bookworm bash bench/compare_inner.sh"
for r in $(seq 1 "$rounds"); do
  d="$out/round-$r"
  case $((r % 3)) in
    1) cmds="$ol $d ol rust incr wasm py </dev/null; $nd $d node rust node </dev/null; $py $d py313 rust py </dev/null" ;;
    2) cmds="$py $d py313 py rust </dev/null; $ol $d ol wasm py incr rust </dev/null; $nd $d node node rust </dev/null" ;;
    0) cmds="$nd $d node rust node </dev/null; $py $d py313 py rust </dev/null; $ol $d ol incr rust py wasm </dev/null" ;;
  esac
  benchq -Kind headless -Cores 2 -Name "ol-compare-$r" -- bash -c "MSYS_NO_PATHCONV=1; export MSYS_NO_PATHCONV; $cmds" > "$out/round-$r.log" 2>&1
done
python bench/compare_summary.py "$out"
