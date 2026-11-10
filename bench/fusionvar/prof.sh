#!/usr/bin/env bash
# MEASUREMENT TOOL (not a benchmark of record): the fusion pass's profiling
# variants of bench/app.ol (docs/archive/research/wasm_backend.md, "Fusion pass",
# "Measured split"). v0 is app.ol as it was then (before the key
# declarations), v1 drops the page's fold/join, v2 also the row strings, v3
# the items view. Prints the module-only Wasm step time of todo-get-1000 for
# each, interleaved. Needs suite.exe's OL_SUITE_NOCHECK=1 (the variants'
# responses differ from the Rust suite's). Run from the repo root, e.g.
#   benchq -Kind headless -Cores 2 -- env OL_DOCKER_FLAGS=--cpuset-cpus=3 ./scripts/wasmrt.sh 'bash bench/fusionvar/prof.sh'
cd /work
for r in 1 2; do for v in v0 v1 v2 v3; do
  echo "== $v round $r"
  OL_SUITE_NOCHECK=1 OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 runtime/_build/default/bench/suite.exe bench/fusionvar/$v todo-get-1000 2>&1 | grep -v "^suite todo-get-1000 \(generated\|:\)" | tail -4
done; done
