#!/usr/bin/env bash
# tbench_run.sh NAME REPS [ENV=VAL...] -- [PHASES]
. /c/Users/dagga/AppData/Local/Temp/claude/C--Users-dagga-Documents-code-messin-outcome-lang/e487e215-5c78-4cab-af16-d802e0fb43f6/scratchpad/tbench_env.sh
name=$1; reps=$2; shift 2
envs=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do envs+=("$1"); shift; done
[ "${1:-}" = "--" ] && shift
phases=${1:-startup,idle,switch,rerender,typing,burst,diff,rerender_diff,files,idle2}
mkdir -p $S/tbench_out
for r in $(seq 1 $reps); do
  env TB_DIFF=$S/tbench_diff_mid.txt TB_FILES=$S/tbench_files.txt TB_LOG=$S/tbench_log.txt "${envs[@]}" \
    benchq -Kind headless -Cores 2 -Name tbench_$name -- $OLB/bench/tbench.exe $TERM_WT/.ol-cache/tb/terminol.olapp $phases > $S/tbench_out/$name.$r.txt 2>&1
  echo "$name run $r exit $?"
done
