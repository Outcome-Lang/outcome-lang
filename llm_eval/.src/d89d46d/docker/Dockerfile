# Development image: Rocq 9.0 + OCaml toolchain (from the official image)
# plus SQLite and its OCaml binding for the runtime's storage layer.
FROM rocq/rocq-prover:9.0
USER root
RUN apt-get update && apt-get install -y --no-install-recommends libsqlite3-dev pkg-config \
    && rm -rf /var/lib/apt/lists/*
USER rocq
RUN opam install -y sqlite3
# js_of_ocaml compiles the extracted core to JavaScript for the browser runtime;
# zarith_stubs_js provides Zarith's integers there.
RUN opam install -y js_of_ocaml-compiler js_of_ocaml zarith_stubs_js
