#!/usr/bin/env bash
# Host adapter: forwards only the benchmark's documented settings into Docker.
# Example: benchq -Kind headless -Cores 2 -- bash bench/apps/docker.sh measure scratch/apps-1
set -euo pipefail
cd "$(dirname "$0")/../.."
args=(env)
for name in APPBENCH_SCALES APPBENCH_BACKENDS APPBENCH_PROFILES APPBENCH_TIMEOUT APPBENCH_EXE APPBENCH_OL \
  OL_DOCKER_FLAGS OL_STD OL_SECONDARY_INDEX_ROWS APPBENCH_CACHE_DIAGNOSTICS APPBENCH_TICK_US OL_WASM_LIB OL_WASM_RECLAIM OL_WASM_RECLAIM_MODE OL_WASM_GAP OL_WASM_MAX_MEMORY OL_WASM_RETAIN OL_WASM_IX_DIAG OL_WASM_SYMBOLS OL_WASM_SYMBOLS_DIAG OL_WASM_AGG OL_WASM_PROF OL_WASM_PAGE OL_WASM_PAGE_DIAG; do
  if [[ -v "$name" ]]; then args+=("$name=${!name}"); fi
done
if [[ "${1:-}" == profile ]]; then
  shift
  args+=(bash bench/apps/profile.sh "$@")
else
  args+=(bash bench/apps/run.sh "$@")
fi
printf -v command '%q ' "${args[@]}"
bash scripts/wasmrt.sh "$command"
