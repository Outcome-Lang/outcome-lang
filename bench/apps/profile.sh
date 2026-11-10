#!/usr/bin/env bash
# Diagnostic probes, not the benchmark-of-record matrix. Run through benchq.
# Build/check separately first. Called inside Linux, from the repository root.
set -euo pipefail
out="${1:?usage: profile.sh NEW_OUTPUT_DIRECTORY [SCALE]}"
scale="${2:-1000}"
[[ "$scale" =~ ^[1-9][0-9]*$ ]] || { echo 'invalid scale' >&2; exit 2; }
[[ ! -e "$out" ]] || { echo "Output already exists: $out" >&2; exit 2; }
mkdir -p "$out"
exe=runtime/_build/default/bench/appbench.exe
unset APPBENCH_PROFILE_INCR APPBENCH_REUSE_RECURSIVE_INDEX APPBENCH_SOURCE APPBENCH_LOOP_SECONDS
unset OL_WASM_PROF OL_WASM_VARIANT OL_WASM_RECLAIM
export OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE=1 OL_WASM_REACH_CACHE=0
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -c safe.directory="$(pwd)" rev-parse HEAD 2>/dev/null || true
  uname -a
  ocamlc -version
  lscpu || true
  taskset -pc $$ || true
  printf 'scale=%s OL_DOCKER_FLAGS=%s\n' "$scale" "${OL_DOCKER_FLAGS:-unset}"
  printf 'OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE=1 OL_WASM_REACH_CACHE=0\n'
  sha256sum "$exe" runtime/bench/appbench.ml runtime/bench/appincrprof.ml runtime/wasmrt/girwasm.ml \
    bench/apps/*.ol bench/apps/probes/*.ol bench/apps/profile.sh
} > "$out/environment.txt"
run() {
  local name="$1"; shift
  printf '%q ' timeout 180 env "$@" >> "$out/commands.txt"
  printf '\n' >> "$out/commands.txt"
  echo "Probe: $name"
  timeout 180 env "$@" > "$out/$name.log" 2>&1
  cat "$out/$name.log"
}
for profile in sales-read sales-change stock-change acl-read acl-revoke; do
  run "$profile-incr" APPBENCH_PROFILE_INCR=1 "$exe" incr "$profile" "$scale"
done
for profile in sales-read sales-change stock-change acl-read; do
  run "$profile-boundary" OL_WASM_PROF=2 "$exe" wasm "$profile" "$scale"
  run "$profile-reclaims" OL_WASM_PROF=1 "$exe" wasm "$profile" "$scale"
done
for profile in sales-read stock-change; do
  run "$profile-instructions" APPBENCH_LOOP_SECONDS=2 OL_WASM_VARIANT=p "$exe" wasm "$profile" "$scale"
  run "$profile-reclaim64" OL_WASM_PROF=1 OL_WASM_RECLAIM=67108864 "$exe" wasm "$profile" "$scale"
done
run sales-readonly APPBENCH_SOURCE=bench/apps/probes/sales-readonly.ol OL_WASM_PROF=1 "$exe" wasm sales-read "$scale"
# Repeat A/B in reverse order; both include identical instrumentation.
for round in 1 2; do
  if [[ "$round" == 1 ]]; then order='0 1'; else order='1 0'; fi
  for reuse in $order; do
    for profile in acl-read acl-revoke; do
      run "$profile-cache$reuse-round$round" APPBENCH_PROFILE_INCR=1 \
        APPBENCH_REUSE_RECURSIVE_INDEX="$reuse" "$exe" incr "$profile" "$scale"
    done
  done
done
