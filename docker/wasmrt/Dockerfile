# ol-dev:par plus wasmtime's C API (static library and headers) for the Wasm
# backend's runtime (runtime/wasmrt), and wasm-tools for `validate` in tests.
# Build with
#   docker build -t ol-dev:wasmrt docker/wasmrt
# wasmtime 37.0.3 is the version bench/wasmceiling/host (the Rust host) uses,
# so both hosts run the same engine. Only include/ and lib/libwasmtime.a are
# kept (no shared library, no `min` build). WASMTIME_DIR tells
# runtime/wasmrt/dune to build the bindings against it; without it (ol-dev:par)
# the bindings build as stubs that report wasmtime unavailable.
FROM ol-dev:par
USER root
ARG WASMTIME_VERSION=37.0.3
ARG WASMTIME_SHA256=06ec412929b84c41671e89bc88745936367c8f87cc95266a43aed930ba1cf7e5
ARG WASM_TOOLS_VERSION=1.263.0
ARG WASM_TOOLS_SHA256=21c036c1740a0552124c79c6e2170cb61c5b016005671a6d5bc06cf642165431
RUN set -eux; \
    command -v xz >/dev/null || { apt-get update; apt-get install -y --no-install-recommends xz-utils; rm -rf /var/lib/apt/lists/*; }; \
    cd /tmp; \
    curl -fsSL -o wt.tar.xz "https://github.com/bytecodealliance/wasmtime/releases/download/v${WASMTIME_VERSION}/wasmtime-v${WASMTIME_VERSION}-x86_64-linux-c-api.tar.xz"; \
    echo "${WASMTIME_SHA256}  wt.tar.xz" | sha256sum -c -; \
    tar -xJf wt.tar.xz; \
    d="wasmtime-v${WASMTIME_VERSION}-x86_64-linux-c-api"; \
    mkdir -p /opt/wasmtime/lib; \
    mv "$d/include" /opt/wasmtime/include; \
    mv "$d/lib/libwasmtime.a" /opt/wasmtime/lib/; \
    mv "$d/LICENSE" /opt/wasmtime/LICENSE; \
    echo "${WASMTIME_VERSION}" > /opt/wasmtime/VERSION; \
    rm -rf wt.tar.xz "$d"; \
    curl -fsSL -o wtools.tar.gz "https://github.com/bytecodealliance/wasm-tools/releases/download/v${WASM_TOOLS_VERSION}/wasm-tools-${WASM_TOOLS_VERSION}-x86_64-linux.tar.gz"; \
    echo "${WASM_TOOLS_SHA256}  wtools.tar.gz" | sha256sum -c -; \
    tar -xzf wtools.tar.gz; \
    mv "wasm-tools-${WASM_TOOLS_VERSION}-x86_64-linux/wasm-tools" /usr/local/bin/; \
    rm -rf wtools.tar.gz "wasm-tools-${WASM_TOOLS_VERSION}-x86_64-linux"
ENV WASMTIME_DIR=/opt/wasmtime
USER rocq
