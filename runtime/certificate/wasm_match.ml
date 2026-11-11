(* The production decision is extracted from WasmCertificateBytes.v.
   Its soundness theorem binds every accepted byte to WasmSubEncode.encode. *)
let check m bytes =
  Compiler_check_core.wasm_bytes_match m
    (List.init (String.length bytes) (String.get bytes))
