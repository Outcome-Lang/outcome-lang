#!/usr/bin/env bash
# Runs one implementation of the benchmark app at several sizes, pinned to one CPU
# inside Docker. usage: bench/run.sh c|rust|ocaml|ol [N...]
set -euo pipefail
cd "$(dirname "$0")/.."
host="$(pwd -W 2>/dev/null || pwd)"
impl=$1; shift
sizes="${*:-10 100 1000}"
case $impl in
  c)     image=rust:1.82-slim;       cmd='for n in '"$sizes"'; do ./bench/c/bench $n; done' ;;
  rust)  image=rust:1.82-slim;       cmd='for n in '"$sizes"'; do ./bench/rust/target/release/bench $n; done' ;;
  ocaml) image=ol-dev:par; cmd='for n in '"$sizes"'; do ./runtime/_build/default/bench/native.exe $n; done' ;;
  ol)    image=ol-dev:par; cmd='for n in '"$sizes"'; do ./runtime/_build/default/bench/olbench.exe '"${OL_APP:-bench/app.ol}"' $n; done' ;;
  *) echo "unknown implementation $impl" >&2; exit 2 ;;
esac
MSYS_NO_PATHCONV=1 docker run --rm --cpuset-cpus=3 -v "$host":/work -w /work "$image" bash -c "$cmd" </dev/null
