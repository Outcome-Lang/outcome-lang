#!/usr/bin/env bash
# Builds the Rocq development inside the official rocq/rocq-prover Docker image.
set -euo pipefail
cd "$(dirname "$0")"
host_dir="$(pwd -W 2>/dev/null || pwd)"
MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work ${OL_IMAGE:-ol-dev:par} \
  bash -c 'rocq makefile -f _CoqProject -o Makefile.rocq && make -f Makefile.rocq "$@"' -- "$@"
