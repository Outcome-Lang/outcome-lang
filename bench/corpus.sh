#!/usr/bin/env bash
# The Wasm backend's corpus (docs/archive/research/wasm_backend.md, "Corpus"): for
# each program, whether the carried Wasm kind compiles it (and why not:
# OL_WASM_DIAG), OL_GEN=check agreement over a request sequence, the steps
# that trapped, and the mean time per request in the default kind, the
# printed OCaml in-place code (genh) and the Wasm kind.
#
#   [CORPUS_ONLY="todo polls ..."] [OL_LOCK=lock.sh] bash bench/corpus.sh OUT
#
# Programs: examples/*/ (driven by bench/corpus/crawl.py), the five
# bench/llm/tasks/*/reference.ol (driven by their hidden tests' request
# sequences through bench/corpus/testlib.py), and Friendzi (fzprof, if
# ../friendzi-ol exists). Builds and agreement runs go through OL_LOCK (a
# script that serializes Docker builds, if set) and ./scripts/wasmrt.sh; timings
# through benchq (headless, 2 cores). OUT is a host directory; the table is
# OUT/table.md (bench/corpus/table.py).
set -u
cd "$(dirname "$0")/.."
out=$1; shift
mkdir -p "$out"
outw="$(cd "$out" && (pwd -W 2>/dev/null || pwd))"
lock=${OL_LOCK:-}
progs=(
  "todo examples/todo/todo.ol crawl"
  "guestbook examples/guestbook/guestbook.ol crawl"
  "notes examples/notes/notes.ol crawl"
  "notes_server examples/notes/server.ol crawl"
  "pad examples/pad/pad.ol crawl"
  "shop examples/shop/shop.ol crawl"
  "arena examples/arena/arena.ol crawl"
  "range examples/range/nearby.ol crawl"
  "textproc examples/textproc/csi.ol crawl"
  "epochs examples/epochs/epochs.ol crawl"
  "ports examples/ports/words.ol crawl"
  "grid examples/grid/board.ol crawl"
  "todo_live examples/todo_live/todo_live.ol crawl"
  "voxel examples/voxel/voxel.ol crawl"
  "bookmarks bench/llm/tasks/bookmarks/reference.ol bench/llm/tasks/bookmarks/test.py"
  "inventory bench/llm/tasks/inventory/reference.ol bench/llm/tasks/inventory/test.py"
  "polls bench/llm/tasks/polls/reference.ol bench/llm/tasks/polls/test.py"
  "reservations bench/llm/tasks/reservations/reference.ol bench/llm/tasks/reservations/test.py"
  "tickets bench/llm/tasks/tickets/reference.ol bench/llm/tasks/tickets/test.py"
)
dock() { OL_DOCKER_FLAGS="-v $outw:/out ${OL_DOCKER_FLAGS_EXTRA:-}" $lock ./scripts/wasmrt.sh "$1"; }
dock "cd runtime && DUNE_CACHE=disabled timeout 1800 dune build bin/ol.exe bench/corpus.exe bench/fzprof.exe 2>&1 | head -30"
for spec in "${progs[@]}"; do
  set -- $spec
  name=$1; app=$2; driver=$3
  if [ -n "${CORPUS_ONLY:-}" ] && ! echo " $CORPUS_ONLY " | grep -q " $name "; then continue; fi
  echo "== $name"
  dock "timeout 3000 bash bench/corpus/one.sh $name $app $driver /out"
  $lock benchq -Kind headless -Cores 2 -Name corpus-$name -- bash -c "OL_DOCKER_FLAGS='-v $outw:/out' ./scripts/wasmrt.sh 'timeout 3000 bash bench/corpus/time.sh $name $app /out'"
done
# Friendzi: fzprof's own events (20 lobbies, 6 players, 2 rounds), checked
# (FZ_INCR=check against tick; OL_GEN=check on the Wasm kind) and timed
if [ -d ../friendzi-ol ] && { [ -z "${CORPUS_ONLY:-}" ] || echo " $CORPUS_ONLY " | grep -q " friendzi "; }; then
  fz="$(cd ../friendzi-ol && (pwd -W 2>/dev/null || pwd))"
  OL_DOCKER_FLAGS_EXTRA="-v $fz:/fz" dock "cd /fz && fz=/work/runtime/_build/default/bench/fzprof.exe; ol=/work/runtime/_build/default/bin/ol.exe;
    (OL_GEN=check OL_GEN_KIND=w OL_WASM_FUSE=1 FZ_INCR=check FZ_TRAPS=1 timeout 1800 \$fz friendzi.ol 20 6 2 2>&1 | grep -v '^ \|^[a-z_()]* *[0-9][0-9]* ') > /out/friendzi.agree;
    timeout 900 \$ol gen code friendzi.ol /out/friendzi.cmxs > /out/friendzi.gen 2>&1 || true"
  $lock benchq -Kind headless -Cores 2 -Name corpus-friendzi -- bash -c "OL_DOCKER_FLAGS='-v $outw:/out -v $fz:/fz' ./scripts/wasmrt.sh 'cd /fz && fz=/work/runtime/_build/default/bench/fzprof.exe; : > /out/friendzi.time; for r in 1 2 3; do
      echo \"default \$r\" >> /out/friendzi.time; FZ_INCR=1 timeout 900 \$fz friendzi.ol 20 6 2 2>&1 | tail -20 >> /out/friendzi.time;
      echo \"h \$r\" >> /out/friendzi.time; OL_GEN=1 OL_GEN_KIND=h FZ_GEN=/out/friendzi.cmxs FZ_INCR=1 timeout 900 \$fz friendzi.ol 20 6 2 2>&1 | tail -20 >> /out/friendzi.time;
      echo \"w \$r\" >> /out/friendzi.time; OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE=1 FZ_INCR=1 timeout 900 \$fz friendzi.ol 20 6 2 2>&1 | tail -20 >> /out/friendzi.time; done'"
fi
export PYTHONIOENCODING=utf-8
python3 bench/corpus/table.py "$out" > "$out/table.md" 2>/dev/null || python bench/corpus/table.py "$out" > "$out/table.md"
cat "$out/table.md"
