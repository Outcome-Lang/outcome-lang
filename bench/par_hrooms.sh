#!/usr/bin/env bash
# Partitioned state behind HTTP replies (theories/Partition.v, proj_head):
# requests per second of bench/http_rooms.ol, each client reading its room or
# adding a note to it, for several --workers settings, partitioned by room and
# (for comparison) without the partition declaration. Docker on 8 pinned CPUs:
# the server on 4, the load generator (runtime/bench/parload.ml) on the other 4.
# State is stored in SQLite (in the container, full sync) unless PAR_NODB=1.
#   benchq -Kind headless -Cores 8 -Name ol-hrooms -- bash bench/par_hrooms.sh ROOMS "WORKERS..." POST% [CLIENTS] [SECONDS]
set -euo pipefail
cd "$(dirname "$0")/.."
host="$(pwd -W 2>/dev/null || pwd)"
rooms=${1:-16}; workers=${2:-"1 4"}; post=${3:-20}; clients=${4:-16}; secs=${5:-4}
grep -v '^partition ' bench/http_rooms.ol > bench/http_rooms_unpartitioned.ol
MSYS_NO_PATHCONV=1 docker run --rm ${PAR_FIXED:+-e OL_PAR_FIXED=1} --cpuset-cpus=12-19 -v "$host":/work -w /work ol-dev:par bash -c '
  set -e
  dbopt="--db /tmp/par_hrooms.sqlite"; [ "'"${PAR_NODB:-0}"'" = 1 ] && dbopt=""
  ol=./runtime/_build/default/bin/ol.exe; load=./runtime/_build/default/bench/parload.exe
  port=8903
  for app in http_rooms http_rooms_unpartitioned; do
    for w in '"$workers"'; do
      [ $app = http_rooms_unpartitioned ] && [ $w = 1 ] && continue
      rm -f /tmp/par_hrooms.sqlite*
      taskset -c 12-15 $ol run bench/$app.ol --port $port --workers $w $dbopt > /tmp/par_hrooms.log 2>&1 &
      pid=$!
      until (echo > /dev/tcp/127.0.0.1/$port) 2>/dev/null; do sleep 0.1; done
      printf "%s, workers %s: " $app $w
      taskset -c 16-19 $load $port hrooms '"$clients"' '"$secs"' '"$rooms"' '"$post"'
      kill $pid; wait $pid 2>/dev/null || true
      grep "batches" /tmp/par_hrooms.log | sed "s/^/    server: /" || true
    done
  done' </dev/null
rm -f bench/http_rooms_unpartitioned.ol
