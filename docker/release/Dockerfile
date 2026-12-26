# Self-contained multi-stage production image for Outcome Lang (ol, olverify +
# std/, ports/). Builds natively from committed extracted OCaml sources with
# the pinned Wasmtime C API linked in.
#
# Build from repository root:
#   docker build -f docker/release/Dockerfile -t outcome-lang:0.1.0 .
# Run:
#   docker run --rm -p 8080:8080 -v "$PWD:/app" outcome-lang:0.1.0 run /app/app.ol --port 8080

FROM ocaml/opam:debian-12-ocaml-5.3 AS builder
USER root
ARG TARGETARCH=amd64
ARG WASMTIME_VERSION=48.0.12
ARG WASMTIME_SHA256_AMD64=90dc896b79480ac4725cad43cb2a3b9173eaf7501e3bdae919dc1c285723455c
ARG WASMTIME_SHA256_ARM64=2c2407ed739838156898a7b07f66ff79785a50ecf05340e942b3ea5f29057423
RUN apt-get update && apt-get install -y --no-install-recommends \
      curl xz-utils libsqlite3-dev libgmp-dev pkg-config m4 \
    && rm -rf /var/lib/apt/lists/*
RUN set -eux; \
    case "${TARGETARCH}" in \
      amd64) arch=x86_64; sha="${WASMTIME_SHA256_AMD64}" ;; \
      arm64) arch=aarch64; sha="${WASMTIME_SHA256_ARM64}" ;; \
      *) echo "unsupported TARGETARCH=${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    cd /tmp; \
    d="wasmtime-v${WASMTIME_VERSION}-${arch}-linux-c-api"; \
    curl -fsSL -o wt.tar.xz "https://github.com/bytecodealliance/wasmtime/releases/download/v${WASMTIME_VERSION}/${d}.tar.xz"; \
    echo "${sha}  wt.tar.xz" | sha256sum -c -; \
    tar -xJf wt.tar.xz; \
    mkdir -p /opt/wasmtime/lib; \
    mv "$d/include" /opt/wasmtime/include; \
    mv "$d/lib/libwasmtime.a" /opt/wasmtime/lib/; \
    mv "$d/LICENSE" /opt/wasmtime/LICENSE; \
    echo "${WASMTIME_VERSION}" > /opt/wasmtime/VERSION; \
    rm -rf wt.tar.xz "$d"
ENV WASMTIME_DIR=/opt/wasmtime

USER opam
WORKDIR /src
RUN opam install -y dune zarith sqlite3 digestif yojson

COPY --chown=opam:opam VERSION LICENSE THIRD_PARTY_NOTICES.md ./
COPY --chown=opam:opam std ./std
COPY --chown=opam:opam runtime ./runtime

RUN opam exec -- dune build --root runtime --profile release \
      bin/ol.exe certificate/olverify.exe

RUN mkdir -p /tmp/stage/bin /tmp/stage/share/outcome-lang/ports \
    && cp runtime/_build/default/bin/ol.exe /tmp/stage/bin/ol \
    && cp runtime/_build/default/certificate/olverify.exe /tmp/stage/bin/olverify \
    && cp -r std /tmp/stage/share/outcome-lang/std \
    && cp runtime/ports/olnet.py /tmp/stage/share/outcome-lang/ports/

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates libsqlite3-0 libssl3 libgmp10 python3 \
    && rm -rf /var/lib/apt/lists/* \
    && useradd --system --create-home --home-dir /home/ol ol
COPY --from=builder /tmp/stage/bin/* /usr/local/bin/
COPY --from=builder /tmp/stage/share/outcome-lang /usr/local/share/outcome-lang
COPY LICENSE THIRD_PARTY_NOTICES.md /usr/local/share/outcome-lang/
ENV OL_STD=/usr/local/share/outcome-lang/std
ENV OL_NET_PORT=/usr/local/share/outcome-lang/ports/olnet.py
USER ol
WORKDIR /work
EXPOSE 8080
ENTRYPOINT ["ol"]
CMD ["--help"]
