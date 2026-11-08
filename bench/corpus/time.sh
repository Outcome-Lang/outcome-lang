#!/usr/bin/env bash
# bench/corpus/time.sh NAME APP.ol OUT: the recording OUT/NAME.rec replayed
# CORPUS_REPS times (default 5; the first is not timed) in the default kind,
# through the printed OCaml in-place code (h) and through the carried Wasm
# module (w, OL_WASM_FUSE=1), alternating, inside the ol-dev:wasmrt image
# (bench/corpus.sh runs it under benchq). Output: OUT/NAME.time.
set -u
name=$1; app=$2; out=$3
cx=/work/runtime/_build/default/bench/corpus.exe
dir=$(dirname "$app")
rec="$out/$name.rec"
: > "$out/$name.time"
[ -s "$rec" ] || exit 0
reps=${CORPUS_REPS:-5}
for round in 1 2 3; do
  for k in default h w; do
    case $k in
      default) e="OL_GEN=0" ;;
      h) [ -s "$out/$name.cmxs" ] || continue; e="OL_GEN=1 OL_GEN_KIND=h CORPUS_GEN=$out/$name.cmxs" ;;
      w) e="OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE=1" ;;
    esac
    ( cd "$dir" && env $e CORPUS_REPS=$reps timeout 900 $cx "$(basename "$app")" "$rec" 2>/dev/null ) | sed "s/^/$k $round: /" >> "$out/$name.time"
  done
done
