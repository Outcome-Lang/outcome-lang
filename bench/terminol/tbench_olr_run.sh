#!/usr/bin/env bash
# NAME REPS EVENTS [ENV=VALUE...]; requires a host with --screenshot support.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
: "${TB_APP:?Set TB_APP to the compiled Terminol .olapp}"
: "${TB_STATE:?Set TB_STATE to the seed state.olstate}"
: "${TB_RENDERER:?Set TB_RENDERER to a native-renderer host with --screenshot support}"
work=${TB_WORK:-"$repo/scratch/terminol"}
name=${1:?expected NAME}; reps=${2:?expected REPS}; events=${3:?expected EVENTS}; shift 3
[[ $name =~ ^[a-zA-Z0-9_-]+$ && $reps =~ ^[1-9][0-9]*$ ]] || { echo 'invalid NAME or REPS' >&2; exit 2; }
for file in "$TB_APP" "$TB_STATE" "$TB_RENDERER" "$work/tbench_feed_small.txt"; do
  [ -f "$file" ] || { echo "missing input: $file" >&2; exit 1; }
done
mkdir -p "$work/tbench_olr_out" "$work/tbench_png"
for ((r=1; r<=reps; r++)); do
  log="$work/tbench_olr_out/$name.$r.txt"
  png="$work/tbench_png/$name.$r.png"
  [ ! -e "$log" ] && [ ! -e "$png" ] || { echo "choose a new NAME; result exists" >&2; exit 1; }
  data=$(mktemp -d "$work/tbench-data.XXXXXX")
  cp "$TB_STATE" "$data/state.olstate"
  env OLR_BENCH=1 OLR_BENCH_FEED="$work/tbench_feed_small.txt" OL_ANIM_MS=0 OL_DESKTOP_BACKGROUND=1 "$@" \
    "$TB_RENDERER" "$TB_APP" --data "$data" --screenshot "$png" --size 1400x900 \
    --events "$events" > "$log" 2>&1
  echo "$name run $r completed; data retained at $data"
done
