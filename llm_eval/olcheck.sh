#!/usr/bin/env bash
# usage: llm_eval/olcheck.sh FILE.ol [ol check flags]: `ol check` in the last-built eval image.
f="$(cd "$(dirname "$1")" && pwd -W)/$(basename "$1")"; shift
MSYS_NO_PATHCONV=1 docker run --rm -v "$f":/work/app.ol:ro ${OL_IMAGE:-ol-llm-eval:refs} ol check /work/app.ol "$@"
