#!/usr/bin/env bash
# MEASUREMENT TOOL: agreement checks for the fusion pass. Every suite
# benchmark through the default path (the Rust suite's hashes), and through
# the Wasm carried kind with and without OL_WASM_FUSE=1 under OL_GEN=check.
set -euo pipefail
cd /work
S=runtime/_build/default/bench/suite.exe
run_checked() {
  local output status=0
  output=$("$@" 2>&1) || status=$?
  printf '%s\n' "$output" | grep -i 'hash\|wrong\|rror\|differs\|median\|wasm prof\|refuse' || true
  return "$status"
}
for b in todo-get-10 todo-get-100 todo-get-1000 todo-post-1000 reach-200 report-300x1500; do
  echo "== $b default"; run_checked timeout 300 $S bench $b
  for f in 0 1; do
    echo "== $b w fuse=$f"
    run_checked env OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=check OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $S bench $b
    run_checked env OL_WASM_NORELOAD=1 OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=check OL_GEN_KIND=w timeout 300 $S bench $b
  done
done
