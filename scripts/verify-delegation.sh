#!/usr/bin/env bash
# Build the proofs/extraction, audit assumptions, then exercise the real service.
# Fails if any audited theorem depends on an axiom, or if the committed
# extracted implementation differs from what the proofs extract.
set -euo pipefail
cd "$(dirname "$0")/.."
host_dir="$(pwd -W 2>/dev/null || pwd)"
MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work ol-dev:par \
  bash -lc 'set -euo pipefail
    committed=$(mktemp -d)
    cp runtime/delegation/delegation_core.ml runtime/delegation/delegation_core.mli "$committed"/
    rocq makefile -f _CoqProject -o Makefile.rocq
    # Always re-extract, even when the .vo files are up to date.
    rm -f extraction/ExtractDelegation.vo
    make -f Makefile.rocq -j2
    for f in delegation_core.ml delegation_core.mli; do
      if ! cmp -s "$committed/$f" "runtime/delegation/$f"; then
        echo "FAIL: runtime/delegation/$f differs from the extraction of the proofs" >&2
        echo "      (it has been regenerated in place; review and commit it)" >&2
        exit 1
      fi
    done
    audit=$(rocq compile -Q theories OC -Q tests/rocq OC.Examples -Q extraction OC.Extraction \
      extraction/DelegationAssumptions.v 2>&1)
    printf "%s\n" "$audit"
    expected=$(grep -c "^Print Assumptions" extraction/DelegationAssumptions.v)
    closed=$(printf "%s\n" "$audit" | grep -c "^Closed under the global context$" || true)
    if [ "$closed" != "$expected" ]; then
      echo "FAIL: $closed of $expected audited theorems are closed under the global context" >&2
      exit 1
    fi
    echo "assumption audit: all $expected theorems closed under the global context"
    cd runtime
    opam exec --switch=5.3.0+flambda -- dune build coordinator/olcoord.exe bin/ol.exe
    opam exec --switch=5.3.0+flambda -- dune runtest delegation_test coordinator_test
    python3 test/delegation_http_checks.py _build/default/coordinator/olcoord.exe _build/default/bin/ol.exe'
