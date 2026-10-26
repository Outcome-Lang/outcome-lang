#!/usr/bin/env bash
# Partitioned state (theories/Partition.v): WebSocket message throughput of
# bench/rooms.ol, each message adding a note to the sender's room, for several
# --workers settings, with the program partitioned by room and (for
# comparison) without the partition declaration. Docker on 8 pinned CPUs: the
# server on 4, the load generator (runtime/bench/parload.ml) on the other 4.
# State is stored in SQLite (in the container, full sync) unless PAR_NODB=1.
# Queue it through benchq:
#   benchq -Kind headless -Cores 8 -Name ol-rooms -- bash bench/par_rooms.sh ROOMS "WORKERS..." [CLIENTS] [SECONDS]
set -euo pipefail
cd "$(dirname "$0")/.."
host="$(pwd -W 2>/dev/null || pwd)"
rooms=${1:-16}; workers=${2:-"1 4"}; clients=${3:-16}; secs=${4:-4}
grep -v '^partition ' bench/rooms.ol > bench/rooms_unpartitioned.ol
MSYS_NO_PATHCONV=1 docker run --rm ${PAR_FIXED:+-e OL_PAR_FIXED=1} --cpuset-cpus=12-19 -v "$host":/work -w /work ol-dev:par bash -c '
  set -e
  dbopt="--db /tmp/par_rooms.sqlite"; [ "'"${PAR_NODB:-0}"'" = 1 ] && dbopt=""
  ol=./runtime/_build/default/bin/ol.exe; load=./runtime/_build/default/bench/parload.exe
  port=8902
  for app in rooms rooms_unpartitioned; do
    for w in '"$workers"'; do
      [ $app = rooms_unpartitioned ] && [ $w = 1 ] && continue
      rm -f /tmp/par_rooms.sqlite*
      taskset -c 12-15 $ol run bench/$app.ol --port $port --workers $w $dbopt > /tmp/par_rooms.log 2>&1 &
      pid=$!
      until (echo > /dev/tcp/127.0.0.1/$port) 2>/dev/null; do sleep 0.1; done
      printf "%s, workers %s: " $app $w
      taskset -c 16-19 $load $port rooms '"$clients"' '"$secs"' '"$rooms"'
      kill $pid; wait $pid 2>/dev/null || true
      grep "batches" /tmp/par_rooms.log | sed "s/^/    server: /" || true
    done
  done' </dev/null
rm -f bench/rooms_unpartitioned.ol
