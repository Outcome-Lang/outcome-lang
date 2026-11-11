#!/usr/bin/env bash
# Builds the runtime (inside the ol-dev Docker image) and runs `ol` with the given arguments.
# OL_IMAGE runs another image (default ol-dev:wasmrt with --sandbox, else ol-dev:par).
# Extra docker flags (e.g. -p 8080:8080) go in OL_DOCKER_FLAGS. Set OL_NO_BUILD=1 to skip
# the build (e.g. when starting several servers at once, so they don't contend for dune's lock).
# The runtime is built with OCaml 5 (domains, for parallel ticks) in the ol-dev:par image
# (docker/par/Dockerfile); the proofs keep building with the image's OCaml 4.14 Rocq.
set -euo pipefail
cd "$(dirname "$0")"
host_dir="$(pwd -W 2>/dev/null || pwd)"
image="${OL_IMAGE:-ol-dev:par}"
for arg in "$@"; do
  if [ "$arg" = --sandbox ]; then image="${OL_IMAGE:-ol-dev:wasmrt}"; break; fi
done
build='cd runtime && dune build --display=quiet 2>&1 && cd .. &&'
[ "${OL_NO_BUILD:-0}" = 1 ] && build=''
MSYS_NO_PATHCONV=1 docker run --rm --init ${OL_DOCKER_FLAGS:-} -v "$host_dir":/work -w /work "$image" \
  opam exec --switch=5.3.0+flambda -- bash -c "$build"' ./runtime/_build/default/bin/ol.exe "$@"' -- "$@" </dev/null
