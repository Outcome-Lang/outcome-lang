#!/usr/bin/env bash
# MEASUREMENT TOOL: Friendzi through the Wasm kind with the fusion pass,
# every tick checked (OL_GEN=check, FZ_INCR=check). Needs /fz mounted:
#   OL_DOCKER_FLAGS="-v .../friendzi-ol:/fz" ./scripts/wasmrt.sh 'bash bench/fusionvar/fz.sh'
cd /fz
for f in 0 1; do
  echo "== friendzi OL_WASM_FUSE=$f"
  OL_WASM_FUSE=$f OL_GEN=check OL_GEN_KIND=w FZ_INCR=check timeout 1100 /work/runtime/_build/default/bench/fzprof.exe friendzi.ol 20 6 2 2>&1 | tail -6
done
