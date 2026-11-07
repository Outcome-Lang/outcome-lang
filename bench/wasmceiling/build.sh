#!/bin/sh
# Build and validate the hand-written Wasm modules.
set -e
cd "$(dirname "$0")"
for m in todo reach report; do
  wasm-tools parse "$m.wat" -o "$m.wasm"
  wasm-tools validate --features mvp,bulk-memory,sign-extension "$m.wasm"
  echo "built $m.wasm ($(wc -c < "$m.wasm") bytes)"
done
