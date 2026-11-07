(** * Standalone extraction of WasmSub's semantics and its binary encoder

    For runtime/test/wasmsub_agrees.ml, the differential test of WasmSub's
    big-step semantics ([WasmSub.exec], through [invoke]) against wasmtime,
    on modules encoded by [WasmSubEncode.encode]. Only the standard
    realizations are used: exact Zarith integers, native strings (and bytes
    as [char]), machine ints for [nat] (fuel, indices and lengths, all
    small). *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt ExtrOcamlNativeString.
From OC Require Import WasmSub WasmSubEncode.

Extraction Language OCaml.
Extraction "runtime/wasmsub/wasmsub_core.ml"
  WasmSub.exec WasmSub.invoke WasmSub.instantiate WasmSub.results WasmSub.mem_size
  WasmSub.signed WasmSub.wrap WasmSub.mkval WasmSub.find_export
  WasmSubEncode.encode WasmSubEncode.uleb WasmSubEncode.sleb.
