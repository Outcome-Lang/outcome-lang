#!/usr/bin/env bash
# tbench_olr_run.sh NAME REPS EVENTS [ENV=VAL...]: terminol drawn by olr headlessly (--screenshot), OLR_BENCH timings
. /c/Users/dagga/AppData/Local/Temp/claude/C--Users-dagga-Documents-code-messin-outcome-lang/e487e215-5c78-4cab-af16-d802e0fb43f6/scratchpad/tbench_env.sh
OR=/c/Users/dagga/Documents/code/messin/outcome-lang-olrbench
name=$1; reps=$2; events=$3; shift 3
mkdir -p $S/tbench_olr_out $S/tbench_png
for r in $(seq 1 $reps); do
  rm -rf $S/tbench_olrdata_$name; mkdir -p $S/tbench_olrdata_$name; cp $S/tbench_olrdata/state.olstate $S/tbench_olrdata_$name/
  env OLR_BENCH=1 OLR_BENCH_FEED=$S/tbench_feed_small.txt OL_ANIM_MS=0 OL_DESKTOP_BACKGROUND=1 "$@" \
    benchq -Kind headless -Cores 2 -Name tbench_olr_$name -- $OR/runtime/_build_tbench/default/desktop/ol_desktop.exe \
    $TERM_WT/.ol-cache/tb/terminol-olr.olapp --data $S/tbench_olrdata_$name --screenshot $S/tbench_png/$name.$r.png --size 1400x900 \
    --events "$events" > $S/tbench_olr_out/$name.$r.txt 2>&1
  echo "$name run $r exit $?"
done
