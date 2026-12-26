# ol-dev:par plus wasmtime's C API (static library and headers) for the Wasm
# backend's runtime (runtime/wasmrt), and wasm-tools for `validate` in tests.
# Build with
#   docker build -t ol-dev:wasmrt docker/wasmrt
# wasmtime 48.0.12 is the version bench/wasmceiling/host (the Rust host) uses,
# so both hosts run the same engine. The 48.0.x line gets security fixes: move
# to its newest patch release when one appears (docs/install.md, "Wasmtime"). Only include/ and lib/libwasmtime.a are
# kept (no shared library, no `min` build). WASMTIME_DIR tells
# runtime/wasmrt/dune to build the bindings against it; without it (ol-dev:par)
# the bindings build as stubs that report wasmtime unavailable.
FROM ol-dev:par
USER root
ARG TARGETARCH=amd64
ARG WASMTIME_VERSION=48.0.12
ARG WASMTIME_SHA256=90dc896b79480ac4725cad43cb2a3b9173eaf7501e3bdae919dc1c285723455c
ARG WASMTIME_SHA256_ARM64=2c2407ed739838156898a7b07f66ff79785a50ecf05340e942b3ea5f29057423
ARG WASM_TOOLS_VERSION=1.263.0
ARG WASM_TOOLS_SHA256=21c036c1740a0552124c79c6e2170cb61c5b016005671a6d5bc06cf642165431
ARG WASM_TOOLS_SHA256_ARM64=773b5e6bf957f0d93a9a337c9c5fc4c35509706301a80799f57a76fa367fd1ca
RUN set -eux; \
    case "${TARGETARCH}" in \
      amd64) arch=x86_64; wt_sha="${WASMTIME_SHA256}"; wtools_sha="${WASM_TOOLS_SHA256}" ;; \
      arm64) arch=aarch64; wt_sha="${WASMTIME_SHA256_ARM64}"; wtools_sha="${WASM_TOOLS_SHA256_ARM64}" ;; \
      *) echo "unsupported TARGETARCH=${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    command -v xz >/dev/null || { apt-get update; apt-get install -y --no-install-recommends xz-utils; rm -rf /var/lib/apt/lists/*; }; \
    cd /tmp; \
    d="wasmtime-v${WASMTIME_VERSION}-${arch}-linux-c-api"; \
    curl -fsSL -o wt.tar.xz "https://github.com/bytecodealliance/wasmtime/releases/download/v${WASMTIME_VERSION}/${d}.tar.xz"; \
    echo "${wt_sha}  wt.tar.xz" | sha256sum -c -; \
    tar -xJf wt.tar.xz; \
    mkdir -p /opt/wasmtime/lib; \
    mv "$d/include" /opt/wasmtime/include; \
    mv "$d/lib/libwasmtime.a" /opt/wasmtime/lib/; \
    mv "$d/LICENSE" /opt/wasmtime/LICENSE; \
    echo "${WASMTIME_VERSION}" > /opt/wasmtime/VERSION; \
    rm -rf wt.tar.xz "$d"; \
    wt_dir="wasm-tools-${WASM_TOOLS_VERSION}-${arch}-linux"; \
    curl -fsSL -o wtools.tar.gz "https://github.com/bytecodealliance/wasm-tools/releases/download/v${WASM_TOOLS_VERSION}/${wt_dir}.tar.gz"; \
    echo "${wtools_sha}  wtools.tar.gz" | sha256sum -c -; \
    tar -xzf wtools.tar.gz; \
    mv "${wt_dir}/wasm-tools" /usr/local/bin/; \
    rm -rf wtools.tar.gz "${wt_dir}"
ENV WASMTIME_DIR=/opt/wasmtime
USER rocq
