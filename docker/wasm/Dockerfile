# ol-dev:par plus wasm_of_ocaml (and binaryen, which it needs), for the
# in-browser playground (runtime/web/olplay.ml). Build with
#   docker build -t ol-dev:wasm docker/wasm
FROM ol-dev:par
USER root
# wasm_of_ocaml needs binaryen 119 or later; distributions lag, so the release build
RUN curl -fsSL https://github.com/WebAssembly/binaryen/releases/download/version_123/binaryen-version_123-x86_64-linux.tar.gz \
      | tar -xz -C /opt \
 && ln -s /opt/binaryen-version_123/bin/* /usr/local/bin/
USER rocq
RUN opam install --switch=5.3.0+flambda -y --no-depexts wasm_of_ocaml-compiler.6.4.1 digestif
