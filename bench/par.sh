#!/usr/bin/env bash
# Parallel ticks (theories/Parallel.v): HTTP throughput of bench/app.ol under a
# closed-loop load, for several --workers settings. Runs in Docker on 8 pinned
# CPUs: the server on 4 of them, the load generator (runtime/bench/parload.ml)
# on the other 4. State is stored in SQLite (in the container, full sync)
# unless PAR_NODB=1. PAR_GEN=1: the server runs ticks through the proved
# generator's compiled code (ol gen code, OL_GEN=1; PAR_GEN=check checks each
# against ist_tick; PAR_GEN_KIND picks the code, as OL_GEN_KIND). Queue it through benchq:
#   benchq -Kind headless -Cores 8 -Name ol-par -- bash bench/par.sh TODOS "WORKERS..." "POST%..." [CLIENTS] [SECONDS]
set -euo pipefail
cd "$(dirname "$0")/.."
host="$(pwd -W 2>/dev/null || pwd)"
todos=${1:-100}; workers=${2:-"1 2 4"}; mixes=${3:-"0 10"}; clients=${4:-16}; secs=${5:-4}
MSYS_NO_PATHCONV=1 docker run --rm ${PAR_GEN:+-e OL_GEN=$PAR_GEN} ${PAR_GEN_KIND:+-e OL_GEN_KIND=$PAR_GEN_KIND} ${PAR_FIXED:+-e OL_PAR_FIXED=1} ${OL_GROUP_COMMIT:+-e OL_GROUP_COMMIT=$OL_GROUP_COMMIT} --cpuset-cpus=12-19 -v "$host":/work -w /work ol-dev:par bash -c '
  set -e
  dbopt="--db /tmp/par_bench.sqlite"; [ "'"${PAR_NODB:-0}"'" = 1 ] && dbopt=""
  ol=./runtime/_build/default/bin/ol.exe; load=./runtime/_build/default/bench/parload.exe
  port=8901
  genopt=""
  if [ -n "${OL_GEN:-}" ]; then
    opam exec --switch=5.3.0+flambda -- $ol gen code bench/app.ol /tmp/par_app.cmxs > /dev/null
    genopt="--gen /tmp/par_app.cmxs"
  fi
  for mix in '"$mixes"'; do
    for w in '"$workers"'; do
      rm -f /tmp/par_bench.sqlite*
      taskset -c 12-15 $ol run bench/app.ol --port $port --workers $w $dbopt $genopt > /tmp/par_srv.log 2>&1 &
      pid=$!
      until (echo > /dev/tcp/127.0.0.1/$port) 2>/dev/null; do sleep 0.1; done
      taskset -c 16-19 $load $port fill '"$todos"'
      printf "todos %s, workers %s: " '"$todos"' $w
      taskset -c 16-19 $load $port '"$clients"' '"$secs"' $mix
      kill $pid; wait $pid 2>/dev/null || true
      grep "batches\|generated code: [0-9]\|OL_GEN_KIND=w" /tmp/par_srv.log | sed "s/^/    server: /" || true
    done
  done' </dev/null
