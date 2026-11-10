#!/usr/bin/env bash
# bench/corpus/one.sh NAME APP.ol DRIVER OUT: one corpus program, inside the
# ol-dev:wasmrt image, from the repo root (bench/corpus.sh runs it).
#  1. record: `ol run APP --dev --record OUT/NAME.rec` driven by DRIVER
#     (crawl: bench/corpus/crawl.py; a path to a bench/llm task test.py: that
#     hidden test's request sequence, through bench/corpus/testlib.py);
#  2. agreement: the recording replayed (runtime/bench/corpus.exe) in the
#     default kind, through the printed OCaml in-place code (h), and through
#     the carried Wasm module (w) with OL_WASM_FUSE=0 and =1, the generated
#     kinds under OL_GEN=check; OL_WASM_DIAG=1 says why a module is refused.
# Every step has a container-side timeout. Output: OUT/NAME.agree (the
# summary lines), OUT/NAME.diag (the Wasm diagnostics), OUT/NAME.drive.
set -u
name=$1; app=$2; driver=$3; out=$4
ol=/work/runtime/_build/default/bin/ol.exe
cx=/work/runtime/_build/default/bench/corpus.exe
mkdir -p "$out"
rec="$out/$name.rec"; rm -f "$rec"
port=$((8700 + RANDOM % 200))
dir=$(dirname "$app")
# exec: $srv is the server itself (through timeout), so killing it stops the
# recording (a program with timers or ports would otherwise keep adding events)
( cd "$dir" && exec env OL_GEN=0 timeout 600 $ol run "$(basename "$app")" --dev --port $port --record "$rec" > "$out/$name.server" 2>&1 ) &
srv=$!
up=0
for i in $(seq 1 600); do
  if (echo > /dev/tcp/127.0.0.1/$port) 2>/dev/null; then up=1; break; fi
  if ! kill -0 $srv 2>/dev/null; then break; fi
  sleep 0.2
done
if [ $up = 1 ]; then
  if [ "$driver" = crawl ]; then
    timeout 300 python3 bench/corpus/crawl.py "$app" $port 40 > "$out/$name.drive" 2>&1
  else
    CORPUS_PORT=$port PYTHONPATH=/work/bench/corpus timeout 300 python3 "$driver" "$app" "$out" > "$out/$name.drive" 2>&1
  fi
else
  echo "server did not start" > "$out/$name.drive"
fi
kill $srv 2>/dev/null; wait $srv 2>/dev/null
: > "$out/$name.agree"; : > "$out/$name.diag"
if [ ! -s "$rec" ]; then echo "corpus $app: no recording ($(tail -3 "$out/$name.server" | tr '\n' ' '))" >> "$out/$name.agree"; exit 0; fi
run() { # label, then env assignments
  local label=$1; shift
  echo "== $label" >> "$out/$name.diag"
  ( cd "$dir" && env "$@" timeout 900 $cx "$(basename "$app")" "$rec" 2>> "$out/$name.diag" ) | sed "s/^/$label: /" >> "$out/$name.agree"
  echo "$label: exit ${PIPESTATUS[0]}" >> "$out/$name.agree"
}
run default OL_GEN=0
# the printed OCaml in-place code (ol gen code), as the server's 'h'
if ( cd "$dir" && timeout 900 $ol gen code "$(basename "$app")" "$out/$name.cmxs" > "$out/$name.gen" 2>&1 ); then
  run h_check OL_GEN=check OL_GEN_KIND=h CORPUS_GEN="$out/$name.cmxs"
else
  echo "h_check: ol gen code failed: $(tail -2 "$out/$name.gen" | tr '\n' ' ')" >> "$out/$name.agree"
fi
run w_check OL_GEN=check OL_GEN_KIND=w OL_WASM_FUSE=0 OL_WASM_DIAG=1
run wf_check OL_GEN=check OL_GEN_KIND=w OL_WASM_FUSE=1 OL_WASM_DIAG=1
