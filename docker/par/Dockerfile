# Development image for parallel ticks: ol-dev:1 (Rocq 9.0 on OCaml 4.14,
# which keeps building the proofs and the extraction) plus an OCaml 5 switch
# with the runtime's libraries, for domains. Build with
#   docker build -t ol-dev:par docker/par
FROM ol-dev:1
USER rocq
RUN opam switch create 5.3.0+flambda --packages=ocaml-variants.5.3.0+options,ocaml-option-flambda --no-switch -y
RUN opam install --switch=5.3.0+flambda -y dune zarith sqlite3 js_of_ocaml-compiler js_of_ocaml zarith_stubs_js
# SHA-256, HMAC and PBKDF2 for the crypto operators (theories/Crypto.v): digestif has a C
# implementation for ol and a pure-OCaml one for ol.js (PBKDF2 is a loop over its HMAC).
RUN opam install --switch=5.3.0+flambda -y digestif yojson
