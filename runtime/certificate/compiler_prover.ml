(* Client-side compiler derivation producer. Verification never calls this module. *)
open Compiler_certificate
module C = Oc_core
module S = Cert_codec
module D = Compiler_dag
module K = Compiler_codec
module R = Compiler_rules
module Q = Compiler_schema
open Olart

let encode_wasm_module m =
  match C.encode0 m with
  | None -> fail "certified backend: WASM encoder refused the module"
  | Some cs ->
      let b = Buffer.create (List.length cs) in
      List.iter (Buffer.add_char b) cs;
      Buffer.contents b

let make_recorders expected_db =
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
    check_library_at expected_db l offset;
    let q = {Q.globals; locals; expression; before} in
    let key = K.encode_wasm_query enc q in
    match Hashtbl.find_opt ws key with Some answer -> answer | None ->
      let answer = R.equation_cexp0 wasm l offset globals locals expression before in
      remember (Q.Wasm (q, answer)); Hashtbl.add ws key answer; answer in
  pool, enc, rows, rule, wasm

let issue program =
  let pool, enc, rows, rule, wasm = make_recorders db in
  let g = match R.equation_gen rule Cert_profile.fuel program with
    | Some g -> g | None -> fail "certified backend: GIR generator does not cover this program" in
  let ins, outs = schemas program g in
  let m = match R.equation_compile_tick wasm C.proved_lib_st 0 g.C.gc_prog ins outs with
    | Some m -> m | None -> fail "certified backend: program needs a primitive outside the proved library" in
  let gir = K.encode_gir enc g and wasm_id = K.encode_wasm enc m in
  let artifact = encode_wasm_module m in
  let proof = L [A proof_format; D.to_sx pool; S.seq S.num (List.rev !rows); S.num gir; S.num wasm_id] in
  artifact, proof

let issue_carried program =
  (* Two-phase database offset: first obtain [k] to know [List.length k.gk_states]
     so wasm queries are recorded at [heap_base (List.length sts)]. *)
  let pool0, _, _, rule0, _ = make_recorders db in
  ignore pool0;
  let k0 = match R.equation_genh_checked rule0 Cert_profile.fuel program with
    | Some k -> k | None -> fail "certified carried backend: GIR in-place generator (genh_checked) does not cover this program" in
  let expected_db = C.heap_base (List.length k0.C.gk_states) in
  let pool, enc, rows, rule, wasm = make_recorders expected_db in
  let k = match R.equation_genh_checked rule Cert_profile.fuel program with
    | Some k -> k | None -> fail "certified carried backend: GIR in-place generator (genh_checked) does not cover this program" in
  let ins, sts, outs = carried_schemas program k in
  require (List.for_all (List.for_all C.flat_col) sts)
    "certified carried backend: carried state relations must have flat columns";
  let base_m = match R.equation_compile_carried wasm C.proved_lib_st k.C.gk_step k.C.gk_load k.C.gk_dump ins sts (outs @ sts @ sts) with
    | Some m -> m | None -> fail "certified carried backend: program needs a primitive outside the proved library" in
  let with_r = match C.add_reclaim base_m sts with Some m' -> m' | None -> base_m in
  let final_m = { with_r with C.wm_exports = with_r.C.wm_exports @ [("ctop", C.EGlobal 1)] } in
  let gir = K.encode_gir_carried enc k and wasm_id = K.encode_wasm enc final_m in
  let artifact = encode_wasm_module final_m in
  let proof = L [A proof_format_carried; D.to_sx pool; S.seq S.num (List.rev !rows); S.num gir; S.num wasm_id] in
  artifact, proof
