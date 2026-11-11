(* Client-side compiler derivation producer. Verification never calls this module. *)
open Compiler_certificate
module C = Oc_core
module S = Cert_codec
module D = Compiler_dag
module K = Compiler_codec
module R = Compiler_rules
module Q = Compiler_schema
open Olart
let issue program =
  let pool = D.create () in
  let enc = K.encoder pool in
  let es = Hashtbl.create 128 and rs = Hashtbl.create 128 and ws = Hashtbl.create 128 in
  let rows = ref [] and count = ref 0 in
  let remember row =
    incr count; require (!count <= max_rows) "compiler equation limit";
    rows := K.encode_row enc row :: !rows in
  let rec expression slots pos term =
    let q = expr_query slots pos term in
    let key = K.encode_expr_query enc q in
    match Hashtbl.find_opt es key with Some answer -> answer | None ->
      let answer = R.equation_cg_expr expression q.slots (position q) q.term in
      remember (Q.Expr (q, answer)); Hashtbl.add es key answer; answer in
  let rule ctx body =
    let q = ctx, body in let key = K.encode_rule_query enc q in
    match Hashtbl.find_opt rs key with Some answer -> answer | None ->
      let answer = R.equation_cg_rule expression ctx body in
      remember (Q.Rule (q, answer)); Hashtbl.add rs key answer; answer in
  let rec wasm l offset globals locals expression before =
    check_library l offset;
    let q = {Q.globals; locals; expression; before} in
    let key = K.encode_wasm_query enc q in
    match Hashtbl.find_opt ws key with Some answer -> answer | None ->
      let answer = R.equation_cexp0 wasm l offset globals locals expression before in
      remember (Q.Wasm (q, answer)); Hashtbl.add ws key answer; answer in
  let g = match R.equation_gen rule Cert_profile.fuel program with
    | Some g -> g | None -> fail "certified backend: GIR generator does not cover this program" in
  let ins, outs = schemas program g in
  let m = match R.equation_compile_tick wasm C.proved_lib_st 0 g.C.gc_prog ins outs with
    | Some m -> m | None -> fail "certified backend: program needs a primitive outside the proved library" in
  let gir = K.encode_gir enc g and wasm = K.encode_wasm enc m in
  let artifact = match C.encode0 m with
    | None -> fail "certified backend: WASM encoder refused the module"
    | Some cs -> let b = Buffer.create (List.length cs) in
        List.iter (Buffer.add_char b) cs; Buffer.contents b in
  let proof = L [A "compiler-equations-1"; D.to_sx pool; S.seq S.num (List.rev !rows); S.num gir; S.num wasm] in
  artifact, proof
