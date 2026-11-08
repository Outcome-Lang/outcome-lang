#!/usr/bin/env bash
# MEASUREMENT TOOL: module-only Wasm step of todo-get-1000, OL_WASM_FUSE=0,
# =1, and =1 with each OL_WASM_FUSE_EXP given (unsafe upper bounds of
# rewrites not yet proved; timing only, the responses are not checked:
# exp1.sh checks them), interleaved. Usage: abx.sh [exp ...]
cd /work
S=runtime/_build/default/bench/suite.exe
B=${ABX_BENCH:-todo-get-1000}
for r in $(seq 1 ${ABX_ROUNDS:-3}); do
  for f in ${ABX_FUSE:-0 1}; do
    printf "%s fuse=%s r%s: " $B $f $r
    OL_WASM_FUSE=$f OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $S bench $B 2>&1 | grep "wasm prof" | sed 's/.*steps, //'
  done
  for e in "$@"; do
    printf "%s fuse=1 exp=%s r%s: " $B $e $r
    OL_SUITE_NOCHECK=1 OL_WASM_FUSE_EXP=$e OL_WASM_FUSE=1 OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $S bench $B 2>&1 | grep "wasm prof" | sed 's/.*steps, //'
  done
done
