#!/usr/bin/env bash
# Runs inside a container (see bench/compare.sh): times each suite workload
# with the given implementations, one log per case.
# usage: compare_inner.sh OUTDIR TAG VERSION...   (rust node py incr wasm)
set -uo pipefail
out="$1"; tag="$2"; shift 2
mkdir -p "$out"; chmod 777 "$out" 2>/dev/null || true
export OL_STD=/work/std
unset OL_SUITE_CHECK_ONLY OL_SUITE_NOCHECK OL_WASM_FUSE_EXP OL_LOOP_SECS
{ date -u +'%Y-%m-%dT%H:%M:%SZ'; uname -a; taskset -pc $$ 2>/dev/null
  (node --version; python3 --version; ocamlfind ocamlopt -version) 2>/dev/null
  sha256sum bench/rust/target/release/suite runtime/_build/default/bench/suite.exe 2>/dev/null
} > "$out/env-$tag.txt"
suite=runtime/_build/default/bench/suite.exe
for name in todo-get-10 todo-get-100 todo-get-1000 todo-post-1000 reach-200 report-300x1500; do
  for v in "$@"; do
    case "$v" in
      rust) timeout 180 bench/rust/target/release/suite "$name" ;;
      node) timeout 180 node bench/jsref/suite.mjs "$name" ;;
      py)   timeout 180 python3 bench/pyref/suite.py "$name" ;;
      incr) timeout 180 env OL_INCR=ist "$suite" bench "$name" ;;
      wasm)
        # todo GET keeps the module's state across requests; the others
        # reload the seed state inside each measured call
        reload=0; case "$name" in todo-get-*) reload=1 ;; esac
        timeout 180 env OL_INCR=genh OL_GEN=1 OL_GEN_KIND=w OL_WASM_FUSE="${OL_WASM_FUSE:-1}" \
          OL_WASM_NORELOAD="$reload" "$suite" bench "$name" ;;
    esac > "$out/$name-$tag-$v.log" 2>&1
  done
done
