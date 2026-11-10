#!/usr/bin/env bash
# The default development gate. --native uses the active local opam environment.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ "${1:-}" != --native ]; then
  host_dir="$(pwd -W 2>/dev/null || pwd)"
  exec env MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work \
    "${OL_IMAGE:-ol-dev:par}" opam exec --switch="${OL_SWITCH:-5.3.0+flambda}" -- \
    bash scripts/test.sh --native "$@"
fi
shift
if [ "$#" != 0 ]; then
  echo "usage: bash scripts/test.sh [--native]" >&2
  exit 2
fi
python3 scripts/check-repository.py
(cd runtime && dune build --display=quiet && dune runtest --display=quiet)
python3 examples/check.py --fresh
