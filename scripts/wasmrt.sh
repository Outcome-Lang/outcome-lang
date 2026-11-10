#!/usr/bin/env bash
# Runs a command in the ol-dev:wasmrt image (docker/wasmrt: ol-dev:par plus
# wasmtime's C API and wasm-tools) with the OCaml 5.3 switch, from the repo
# root, e.g.
#   ./scripts/wasmrt.sh 'cd runtime && dune build bench/wasmbench.exe'
# OL_SWITCH=4.14.2+flambda uses the image's OCaml 4.14 switch instead.
set -euo pipefail
cd "$(dirname "$0")/.."
host_dir="$(pwd -W 2>/dev/null || pwd)"
switch="${OL_SWITCH:-5.3.0+flambda}"
MSYS_NO_PATHCONV=1 docker run --rm --init ${OL_DOCKER_FLAGS:-} -v "$host_dir":/work -w /work ol-dev:wasmrt \
  opam exec --switch="$switch" -- bash -c "$1" </dev/null
