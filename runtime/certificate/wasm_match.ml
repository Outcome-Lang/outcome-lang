(* Check the entire canonical WasmSub binary against a certified module without
   emitting a second binary. Only bounded scalar/leaf encodings use the existing
   trusted encoder helpers. Section and function sizes must consume exactly their
   scopes: extra code, custom sections, imports or trailing bytes cannot hide. *)
module C = Compiler_check_core
exception Mismatch
let check (m : C.wmodule) bytes =
  try
    let pos = ref 0 and bound = ref (String.length bytes) in
    let take () = if !pos >= !bound then raise Mismatch;
      let b = Char.code bytes.[!pos] in incr pos; b in
    let byte b = if take () <> b then raise Mismatch in
    let chars xs = List.iter (fun c -> byte (Char.code c)) xs in
    let text s = String.iter (fun c -> byte (Char.code c)) s in
    let u32 () =
      let start = !pos in
      let rec go shift value =
        if shift >= 35 then raise Mismatch;
        let b = take () in
        if shift = 28 && b > 15 then raise Mismatch;
        let v = value lor ((b land 127) lsl shift) in
        if b land 128 = 0 then (
          if !pos - start > 1 && b = 0 then raise Mismatch; v)
        else go (shift + 7) v
      in go 0 0 in
    let count n = if u32 () <> n then raise Mismatch in
    let sized f =
      let n = u32 () in
      if n > !bound - !pos then raise Mismatch;
      let outer = !bound in bound := !pos + n;
      f (); if !pos <> !bound then raise Mismatch; bound := outer in
    let vec f xs = count (List.length xs); List.iter f xs in
    let vt = function C.I32 -> byte 127 | C.I64 -> byte 126 in
    let blocktype = function None -> byte 64 | Some t -> vt t in
    let rec instruction = function
      | C.IBlock (t,is) -> byte 2; blocktype t; List.iter instruction is; byte 11
      | C.ILoop (t,is) -> byte 3; blocktype t; List.iter instruction is; byte 11
      | C.IIf0 (t,a,b) -> byte 4; blocktype t; List.iter instruction a;
          if b <> [] then (byte 5; List.iter instruction b); byte 11
      | i -> (match C.instr_b i with Some cs -> chars cs | None -> raise Mismatch) in
    let section id f = byte id; sized f in
    text "\000asm\001\000\000\000";
    section 1 (fun () -> vec (fun f -> byte 96; vec vt f.C.fn_params; vec vt f.C.fn_results) m.C.wm_funcs);
    section 3 (fun () -> count (List.length m.C.wm_funcs); List.iteri (fun i _ -> count i) m.C.wm_funcs);
    section 5 (fun () -> count 1; match C.limits_b m.C.wm_mem_min m.C.wm_mem_max with
      | Some cs -> chars cs | None -> raise Mismatch);
    section 6 (fun () -> vec (fun g -> chars (C.global_b g)) m.C.wm_globals);
    section 7 (fun () -> vec (fun (name,d) -> count (String.length name); text name;
      match d with C.EFunc n -> byte 0; count n | C.EMem -> byte 2; count 0 | C.EGlobal n -> byte 3; count n) m.C.wm_exports);
    section 10 (fun () -> vec (fun f -> sized (fun () ->
      vec (fun (n,t) -> count n; vt t) (C.runs0 f.C.fn_locals);
      List.iter instruction f.C.fn_body; byte 11)) m.C.wm_funcs);
    section 11 (fun () -> vec (fun d ->
      if Big_int_Z.sign_big_int d.C.d_offset < 0 || Big_int_Z.ge_big_int d.C.d_offset C.u32_max then raise Mismatch;
      byte 0; chars (C.const_b C.I32 d.C.d_offset); byte 11;
      count (List.length d.C.d_bytes); chars d.C.d_bytes) m.C.wm_data);
    !pos = String.length bytes
  with Mismatch -> false
