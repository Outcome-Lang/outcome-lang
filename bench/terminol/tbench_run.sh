#!/usr/bin/env bash
# NAME REPS [ENV=VALUE...] -- [PHASES]; see docs/benchmarks.md.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
: "${TB_APP:?Set TB_APP to the compiled Terminol .olapp}"
work=${TB_WORK:-"$repo/scratch/terminol"}
build=${TB_BUILD:-"$repo/runtime/_build/default"}
name=${1:?expected NAME}; reps=${2:?expected REPS}; shift 2
[[ $name =~ ^[a-zA-Z0-9_-]+$ && $reps =~ ^[1-9][0-9]*$ ]] || { echo 'invalid NAME or REPS' >&2; exit 2; }
envs=()
while [ "$#" -gt 0 ] && [ "$1" != -- ]; do envs+=("$1"); shift; done
if [ "${1:-}" = -- ]; then shift; fi
phases=${1:-startup,idle,switch,rerender,typing,burst,diff,rerender_diff,files,idle2}
for file in "$TB_APP" "$build/bench/tbench.exe" "$work/tbench_diff_mid.txt" "$work/tbench_files.txt" "$work/tbench_log.txt"; do
  [ -f "$file" ] || { echo "missing input: $file" >&2; exit 1; }
done
mkdir -p "$work/tbench_out"
for ((r=1; r<=reps; r++)); do
  log="$work/tbench_out/$name.$r.txt"
  [ ! -e "$log" ] || { echo "choose a new NAME; result exists: $log" >&2; exit 1; }
  env TB_DIFF="$work/tbench_diff_mid.txt" TB_FILES="$work/tbench_files.txt" TB_LOG="$work/tbench_log.txt" "${envs[@]}" \
    "$build/bench/tbench.exe" "$TB_APP" "$phases" > "$log" 2>&1
  echo "$name run $r completed"
done
