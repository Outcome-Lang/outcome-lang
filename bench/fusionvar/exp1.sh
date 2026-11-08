#!/usr/bin/env bash
# MEASUREMENT TOOL: the unsafe OL_WASM_FUSE_EXP variants of todo-get, each
# checked against the interpreter (OL_GEN=check) with its module-only step.
cd /work
X=runtime/_build/default/bench/suite.exe
for b in todo-get-10 todo-get-1000; do for e in "$@"; do
  echo "== $b check exp=$e"
  OL_WASM_FUSE_EXP=$e OL_WASM_FUSE=1 OL_INCR=genh OL_GEN=check OL_GEN_KIND=w OL_WASM_PROF=1 timeout 300 $X bench $b 2>&1 | grep -i "hash\|wrong\|rror\|differs\|wasm prof\|refuse"
done; done
