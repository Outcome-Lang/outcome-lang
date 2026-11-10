#!/usr/bin/env bash
# Compiles one .v file against the built library and prints its messages (for Show/Print debugging).
set -euo pipefail
cd "$(dirname "$0")/.."
host_dir="$(pwd -W 2>/dev/null || pwd)"
MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work ${OL_IMAGE:-ol-dev:par} \
  rocq compile -Q theories OC -Q tests/rocq OC.Examples -Q extraction OC.Extraction "$1" </dev/null
