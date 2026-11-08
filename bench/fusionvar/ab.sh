#!/usr/bin/env bash
# MEASUREMENT TOOL: module-only Wasm step, OL_WASM_FUSE=0 against 1,
# interleaved, on the suite's rendering benchmarks.
cd /work
S=runtime/_build/default/bench/suite.exe
for r in 1 2 3; do for b in todo-get-1000 report-300x1500 todo-get-100; do for f in 0 1; do
  printf "%s fuse=%s r%s: " $b $f $r
  OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $S bench $b 2>&1 | grep "wasm prof" | sed 's/.*steps, //'
done; done; done
