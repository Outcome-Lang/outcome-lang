(* An instance belongs to the OCaml domain that made it: wasmtime's store
   is not safe to enter from two threads, so a use from another domain is
   refused (a bail), never run. Skipped without wasmtime. Needs OCaml 5. *)

let fail s = prerr_endline ("wasm_limits_domain: " ^ s); exit 1
let ok = function Ok x -> x | Error e -> fail e

(* (memory (export "memory") 1) (func (export "f") (result i32) (i32.const 7)) *)
let plain =
  "\x00asm\x01\x00\x00\x00"
  ^ "\x01\x05\x01\x60\x00\x01\x7f"
  ^ "\x03\x02\x01\x00"
  ^ "\x05\x03\x01\x00\x01"
  ^ "\x07\x0e\x02\x06memory\x02\x00\x01f\x00\x00"
  ^ "\x0a\x06\x01\x04\x00\x41\x07\x0b"

let () =
  if not Wasmrt.available then print_endline "wasm_limits_domain: skipped (no wasmtime)"
  else begin
    let m = ok (Wasmrt.compile plain) in
    let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) ~timeout_ms:1000 m) in
    let f = ok (Wasmrt.func i "f" ":i") in
    if Wasmrt.call f [||] <> Some 7 then fail "the owner cannot call its instance";
    let elsewhere =
      Domain.join (Domain.spawn (fun () ->
        (Wasmrt.call f [||], Wasmrt.mem_size i, Wasmrt.read i 0 4, Wasmrt.write i 0 "abcd",
         (match Wasmrt.func i "f" ":i" with Ok _ -> true | Error _ -> false),
         Bigarray.Array1.dim (Wasmrt.view i)))) in
    if elsewhere <> (None, 0, None, false, false, 0) then fail "another domain used the instance";
    (* a module is shared: another domain makes its own instance of it *)
    let other = Domain.join (Domain.spawn (fun () ->
      let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) ~timeout_ms:1000 m) in
      Wasmrt.call (ok (Wasmrt.func i "f" ":i")) [||])) in
    if other <> Some 7 then fail "another domain cannot instantiate the module";
    if Wasmrt.call f [||] <> Some 7 || Wasmrt.mem_size i <> 65536 then fail "the owner lost its instance";
    print_endline "wasm_limits_domain: ok"
  end
