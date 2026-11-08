#!/usr/bin/env bash
# MEASUREMENT TOOL: agreement checks for the fusion pass. Every suite
# benchmark through the default path (the Rust suite's hashes), and through
# the Wasm carried kind with and without OL_WASM_FUSE=1 under OL_GEN=check.
cd /work
S=runtime/_build/default/bench/suite.exe
for b in todo-get-10 todo-get-100 todo-get-1000 todo-post-1000 reach-200 report-300x1500; do
  echo "== $b default"; timeout 300 $S bench $b 2>&1 | grep -i "hash\|wrong\|rror\|differs\|median"
  for f in 0 1; do
    echo "== $b w fuse=$f"
    OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=check OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $S bench $b 2>&1 | grep -i "hash\|wrong\|rror\|differs\|wasm prof\|refuse"
    OL_WASM_NORELOAD=1 OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=check OL_GEN_KIND=w timeout 300 $S bench $b 2>&1 | grep -i "wrong\|rror\|differs\|refuse"
  done
done
