#!/usr/bin/env bash
# Run npm ci --prefix docs and build the ol-dev:wasm image first.
# See docs/README.md for prerequisites and hosting instructions.
set -euo pipefail
cd "$(dirname "$0")/.."
node docs/build-runtime.mjs
node docs/build-app.mjs
