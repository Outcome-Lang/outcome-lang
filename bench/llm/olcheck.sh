#!/usr/bin/env bash
# usage: bench/llm/olcheck.sh FILE.ol [ol check flags]: `ol check` in the last-built eval image.
set -euo pipefail
f="$(cd "$(dirname "$1")" && { pwd -W 2>/dev/null || pwd; })/$(basename "$1")"; shift
MSYS_NO_PATHCONV=1 docker run --rm -v "$f":/work/app.ol:ro ${OL_IMAGE:-ol-llm-eval:refs} ol check /work/app.ol "$@"
