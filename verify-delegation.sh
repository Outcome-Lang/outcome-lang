#!/usr/bin/env bash
# Build the proofs/extraction, audit assumptions, then exercise the real service.
set -euo pipefail
cd "$(dirname "$0")"
host_dir="$(pwd -W 2>/dev/null || pwd)"
MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work ol-dev:par \
  bash -lc 'set -euo pipefail
    rocq makefile -f _CoqProject -o Makefile.rocq
    make -f Makefile.rocq -j2
    rocq compile -Q theories OC -Q examples OC.Examples -Q extraction OC.Extraction extraction/DelegationAssumptions.v
    cd runtime
    opam exec --switch=5.3.0+flambda -- dune build coordinator/olcoord.exe bin/ol.exe
    opam exec --switch=5.3.0+flambda -- dune runtest delegation_test coordinator_test
    python3 test/delegation_http_checks.py _build/default/coordinator/olcoord.exe _build/default/bin/ol.exe'
