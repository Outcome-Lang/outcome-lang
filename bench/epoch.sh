#!/usr/bin/env bash
# Runs the benchmark suite (ol vs hand-written Rust) and records it as an epoch in
# the tracker app. usage: bench/epoch.sh N "label"   (tracker: $TRACKER, default :8788)
set -euo pipefail
cd "$(dirname "$0")/.."
n=$1; label=$2; tracker=${TRACKER:-http://localhost:8788}
bash bench/suite.sh > /dev/null
res=scratch/suite-latest.txt
grep -q "outputs_match=True" "$res" || { echo "suite outputs differ from Rust:"; cat "$res"; exit 1; }
cat "$res"
ol_ns() { grep "^$1 " "$res" | sed 's/.*ol_ns=\([0-9]*\).*/\1/'; }
curl -s -o /dev/null -X POST --data-urlencode "n=$n" --data-urlencode "label=$label" \
  --data-urlencode "get10=$(ol_ns todo-get-10)" --data-urlencode "get100=$(ol_ns todo-get-100)" \
  --data-urlencode "get1000=$(ol_ns todo-get-1000)" --data-urlencode "post1000=$(ol_ns todo-post-1000)" "$tracker/epoch"
while read -r name o r _; do
  curl -s -o /dev/null -X POST "$tracker/result/$n/$name/${o#ol_ns=}/${r#rust_ns=}"
done < <(grep "ol_ns=" "$res")
geo=$(sed -n 's/^geomean_ratio=\([0-9.]*\).*/\1/p' "$res" | awk '{printf "%d", $1 * 100}')
curl -s -o /dev/null -X POST "$tracker/score/$n/$geo"
curl -s "$tracker/status"
