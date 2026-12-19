#!/usr/bin/env bash
# Build the proofs/extraction, audit assumptions, then exercise the real service.
# Fails if any audited theorem depends on an axiom, or if the committed
# extracted implementation differs from what the proofs extract.
#
# Usage:
#   bash scripts/verify-delegation.sh            # run inside Docker (OL_IMAGE:-ol-dev:par)
#   bash scripts/verify-delegation.sh --native   # run natively (skip Docker; requires rocq + dune + python3)
#   bash scripts/verify-delegation.sh --runtime-only  # run runtime + HTTP integration checks only (native)
set -euo pipefail
cd "$(dirname "$0")/.."

run_proofs() {
  committed=$(mktemp -d)
  trap 'rm -rf "$committed"' RETURN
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
}

run_runtime() {
  local py="${PYTHON:-python3}"
  command -v "$py" >/dev/null 2>&1 || py=python
  (
    cd runtime
    if [ -n "${OL_SWITCH:-}" ]; then
      opam exec --switch="$OL_SWITCH" -- dune build coordinator/olcoord.exe bin/ol.exe
      opam exec --switch="$OL_SWITCH" -- dune runtest delegation_test coordinator_test
    else
      dune build coordinator/olcoord.exe bin/ol.exe
      dune runtest delegation_test coordinator_test
    fi
    "$py" test/delegation_http_checks.py _build/default/coordinator/olcoord.exe _build/default/bin/ol.exe
  )
}

case "${1:-}" in
  --native)
    run_proofs
    run_runtime
    ;;
  --runtime-only)
    run_runtime
    ;;
  "")
    host_dir="$(pwd -W 2>/dev/null || pwd)"
    image="${OL_IMAGE:-ol-dev:par}"
    switch="${OL_SWITCH:-5.3.0+flambda}"
    MSYS_NO_PATHCONV=1 docker run --rm --init -v "$host_dir":/work -w /work -e OL_SWITCH="$switch" "$image" \
      bash scripts/verify-delegation.sh --native
    ;;
  *)
    echo "usage: bash scripts/verify-delegation.sh [--native | --runtime-only]" >&2
    exit 2
    ;;
esac
