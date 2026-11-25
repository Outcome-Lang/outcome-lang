#!/usr/bin/env bash
# From the repository root, after building runtime/bench/appbench.exe.
# Queue the *measure* command through benchq; never queue check or build.
set -euo pipefail
mode="${1:?usage: run.sh check|measure NEW_OUTPUT_DIRECTORY}"
out="${2:?a new output directory is required}"
case "$mode" in check|measure) ;; *) echo 'expected check or measure' >&2; exit 2;; esac
exe="${APPBENCH_EXE:-runtime/_build/default/bench/appbench.exe}"
[[ -x "$exe" ]] || { echo "Build $exe first" >&2; exit 2; }
[[ ! -e "$out" ]] || { echo "Output already exists: $out" >&2; exit 2; }
mkdir -p "$out"
failed=0
if [[ "$mode" == check ]]; then
  ol="${APPBENCH_OL:-runtime/_build/default/bin/ol.exe}"
  [[ -x "$ol" ]] || { echo "Build $ol for strict fixture checks" >&2; exit 2; }
  for file in bench/apps/*.ol; do
    "$ol" check "$file" --strict --fresh >> "$out/proofs.log" 2>&1 || failed=1
  done
  cat "$out/proofs.log"
fi
if [[ "$mode" == check ]]; then defaults=3; else defaults='10 100'; fi
read -r -a scales <<< "${APPBENCH_SCALES:-$defaults}"
read -r -a backends <<< "${APPBENCH_BACKENDS:-native incr wasm wasm-rc}"
if [[ -n "${APPBENCH_PROFILES:-}" ]]; then
  read -r -a profiles <<< "$APPBENCH_PROFILES"
else
  mapfile -t profiles < <("$exe" --list)
fi
limit="${APPBENCH_TIMEOUT:-180}"
{
  date -u +'%Y-%m-%dT%H:%M:%SZ'
  git -c safe.directory="$(pwd)" rev-parse HEAD 2>/dev/null || echo 'git revision unavailable; use source hashes below'
  git -c safe.directory="$(pwd)" status --short 2>/dev/null || true
  uname -a
  ocamlc -version
  lscpu || true
  taskset -pc $$ || true
  printf 'mode=%s scales=%s backends=%s profiles=%s timeout_seconds=%s\n' \
    "$mode" "${scales[*]}" "${backends[*]}" "${profiles[*]}" "$limit"
  printf 'OL_DOCKER_FLAGS=%s OL_WASM_LIB=%s OL_WASM_RECLAIM=%s OL_WASM_RECLAIM_MODE=%s OL_WASM_GAP=%s OL_WASM_MAX_MEMORY=%s OL_WASM_RETAIN=%s\n' \
    "${OL_DOCKER_FLAGS:-unset}" "${OL_WASM_LIB:-unset}" "${OL_WASM_RECLAIM:-unset}" "${OL_WASM_RECLAIM_MODE:-module}" \
    "${OL_WASM_GAP:-unset}" "${OL_WASM_MAX_MEMORY:-unset}" "${OL_WASM_RETAIN:-default}"
  printf 'OL_SECONDARY_INDEX_ROWS=%s APPBENCH_CACHE_DIAGNOSTICS=%s APPBENCH_TICK_US=%s\n' \
    "${OL_SECONDARY_INDEX_ROWS:-default}" "${APPBENCH_CACHE_DIAGNOSTICS:-unset}" "${APPBENCH_TICK_US:-unset}"
  sha256sum "$exe" runtime/bench/appbench.ml bench/apps/*.ol bench/apps/run.sh
} > "$out/environment.txt"
printf 'backend\tprofile\tscale\texit_code\tlog\n' > "$out/manifest.tsv"
for n in "${scales[@]}"; do
  [[ "$n" =~ ^[0-9]+$ ]] || { echo 'invalid scale' >&2; exit 2; }
  for profile in "${profiles[@]}"; do
    [[ "$profile" =~ ^[a-z-]+$ ]] || { echo 'invalid profile' >&2; exit 2; }
    for backend in "${backends[@]}"; do
      kind="$backend"; fuse=1; cache=0; lib="${OL_WASM_LIB:-}"; skip=0; ix=1; ord=""; delta=0; agg=""; page=""; reuse=""
      case "$backend" in
        native|ref|incr|wasm) ;;
        wasm-rc) kind=wasm; fuse=rc; cache=1 ;;
        # the proved profile: WasmLib.proved_lib_st, no fusion (GirWasmEndToEnd)
        wasm-proved) kind=wasm; fuse=0; lib=proved ;;
        # GirOrder.genwo's code (static body order, strata skipping and
        # equality indexes), unfused / fused: the proved composition's
        # module where it compiles the program, else genwo's code at the
        # mixed library (the log's APPBENCH_SKIP_MODULE line says which)
        wasm-skip) kind=wasm; fuse=0; skip=1 ;;
        wasm-skip-fused) kind=wasm; fuse=1; skip=1 ;;
        # the same at the mixed library always (the skip path before #295)
        wasm-skip-mixed) kind=wasm; fuse=0; skip=1; lib=mixed ;;
        wasm-skip-fused-mixed) kind=wasm; fuse=1; skip=1; lib=mixed ;;
        # wasm-skip with every string of the row results copied
        # (OL_WASM_OUT_REUSE=0: Wasmio.decode, not decode_reusing; #149),
        # and with the long-string reuse also on the proved module
        # (OL_WASM_OUT_REUSE=1; it is off there by default since #149)
        wasm-skip-noreuse) kind=wasm; fuse=0; skip=1; reuse=0 ;;
        wasm-skip-reuse) kind=wasm; fuse=0; skip=1; reuse=1 ;;
        # GirIndex.genwx's: the same on the bodies as written
        wasm-skip-noord) kind=wasm; fuse=0; skip=1; ord=0 ;;
        wasm-skip-fused-noord) kind=wasm; fuse=1; skip=1; ord=0 ;;
        # the same without the order or the indexes (GirSkipW.genw on the
        # program as written)
        wasm-skip-noix) kind=wasm; fuse=0; skip=1; ix=0 ;;
        wasm-skip-fused-noix) kind=wasm; fuse=1; skip=1; ix=0 ;;
        # indexes on every flat state relation, also ones the program changes
        wasm-skip-ixall) kind=wasm; fuse=0; skip=1; ix=all ;;
        # GirDeltaOrder.gendo's code (speed/gend): delta states as a base and
        # two overlays, on genwo's program with next rules that read this
        # tick's inputs first; unfused / fused
        wasm-delta) kind=wasm; fuse=0; skip=1; delta=1 ;;
        wasm-delta-fused) kind=wasm; fuse=1; skip=1; delta=1 ;;
        # the same without aggregate stores (gendo's code, not GirDeltaAgg.genda's)
        wasm-delta-noagg) kind=wasm; fuse=0; skip=1; delta=1; agg=0 ;;
        wasm-delta-fused-noagg) kind=wasm; fuse=1; skip=1; delta=1; agg=0 ;;
        # the same without the kept page lists (GirDeltaOrder.gendo, not
        # GirDeltaPage.gendko: OL_WASM_PAGE=0)
        wasm-delta-nopage) kind=wasm; fuse=0; skip=1; delta=1; page=0 ;;
        wasm-delta-fused-nopage) kind=wasm; fuse=1; skip=1; delta=1; page=0 ;;
        *) echo "unknown backend: $backend" >&2; exit 2;;
      esac
      args=()
      [[ "$mode" == measure ]] || args+=(--check)
      log="$backend-$profile-$n.log"
      echo "Running $backend $profile scale=$n ($mode)"
      rc=0
      timeout "$limit" env OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE="$fuse" OL_WASM_REACH_CACHE="$cache" OL_WASM_SKIP="$skip" OL_WASM_IX="$ix" ${ord:+OL_WASM_ORDER="$ord"} OL_WASM_DELTA="$delta" ${agg:+OL_WASM_AGG="$agg"} \
        ${page:+OL_WASM_PAGE="$page"} ${lib:+OL_WASM_LIB="$lib"} ${reuse:+OL_WASM_OUT_REUSE="$reuse"} "$exe" "$kind" "$profile" "$n" "${args[@]}" > "$out/$log" 2>&1 || rc=$?
      cat "$out/$log"
      printf '%s\t%s\t%s\t%s\t%s\n' "$backend" "$profile" "$n" "$rc" "$log" >> "$out/manifest.tsv"
      [[ "$rc" == 0 ]] || failed=1
    done
  done
done
python3 bench/apps/summarize.py "$out" | tee "$out/summary.md"
exit "$failed"
