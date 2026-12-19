# ol-dev:par plus wasm_of_ocaml (and binaryen, which it needs), for the
# in-browser playground (runtime/play/olplay.ml). Build with
#   docker build -t ol-dev:wasm docker/wasm
FROM ol-dev:par
USER root
ARG TARGETARCH=amd64
ARG BINARYEN_VERSION=123
ARG BINARYEN_SHA256_AMD64=e959f2170af4c20c552e9de3a0253704d6a9d2766e8fdb88e4d6ac4bae9388fe
ARG BINARYEN_SHA256_ARM64=4b6bd61ba6cd3b18c993b4657d93426c782f9b91b74be0d38018cd8be1319376
# wasm_of_ocaml needs binaryen 119 or later; distributions lag, so use the pinned release archive
RUN set -eux; \
    case "${TARGETARCH}" in \
      amd64) arch=x86_64; sha="${BINARYEN_SHA256_AMD64}" ;; \
      arm64) arch=aarch64; sha="${BINARYEN_SHA256_ARM64}" ;; \
      *) echo "unsupported TARGETARCH=${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    cd /tmp; \
    tarball="binaryen-version_${BINARYEN_VERSION}-${arch}-linux.tar.gz"; \
    curl -fsSL -o "${tarball}" "https://github.com/WebAssembly/binaryen/releases/download/version_${BINARYEN_VERSION}/${tarball}"; \
    echo "${sha}  ${tarball}" | sha256sum -c -; \
    tar -xzf "${tarball}" -C /opt; \
    ln -s "/opt/binaryen-version_${BINARYEN_VERSION}/bin/"* /usr/local/bin/; \
    rm -f "${tarball}"
USER rocq
RUN opam install --switch=5.3.0+flambda -y --no-depexts wasm_of_ocaml-compiler.6.4.1
