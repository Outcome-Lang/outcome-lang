(* Bounded transport adapter for the Rocq-extracted checker. The DAG is only
   serialization/sharing: acceptance uses proved structural equality and table
   lookup over typed values, never native node identity as evidence.
   artifact_translation_string_sound (single-tick) and
   carried_artifact_translation_string_sound / carried_artifact_cross_tick_sound
   (carried multi-tick + reclaim) cover the complete admission decision. *)
module C = Compiler_check_core
module S = Cert_codec
module D = Compiler_dag
module K = Compiler_codec
module Q = Compiler_schema
open Olart
let fail = D.fail
let require b s = if not b then fail s
let max_rows = 100_000
let proof_format = "compiler-equations-2"
let proof_format_carried = "compiler-equations-carried-2"
let db = C.heap_base 0
let check_library_at expected_db l offset =
  require (l == C.proved_lib_st && Big_int_Z.eq_big_int offset expected_db)
    "compiler equation changed the fixed library or data base"
let check_library l offset = check_library_at db l offset
let expr_query slots positions term =
  require (slots >= 0 && slots <= 100_000) "compiler expression slot limit";
  {Q.slots; positions = List.init slots positions; term}
let position q =
  require (q.Q.slots >= 0 && q.slots <= 100_000 && List.length q.positions = q.slots)
    "invalid compiler expression environment";
  let a = Array.of_list q.positions in
  fun i -> if i < 0 || i >= Array.length a then fail "compiler position out of scope" else a.(i)

let schemas p g = match Cert_profile.schemas p g.C.gc_rels,
                           Cert_profile.schemas p (g.C.gc_outs @ g.C.gc_states) with
  | Some ins, Some outs -> ins, outs
  | _ -> fail "compiler certificate has a missing relation schema"

let carried_schemas p (k : C.gcodec) =
  match Cert_profile.schemas p k.C.gk_rels,
        Cert_profile.schemas p k.C.gk_states,
        Cert_profile.schemas p k.C.gk_outs with
  | Some ins, Some sts, Some outs -> ins, sts, outs
  | _ -> fail "carried compiler certificate has a missing relation schema"

let decode_rows ~steps pool rows =
  require (List.length rows <= max_rows && List.length rows <= steps) "compiler equation budget";
  let dec = K.decoder pool in K.preload dec;
  let enc = dec.K.enc in
  let seen = Hashtbl.create (List.length rows) in
  let unique kind key =
    require (not (Hashtbl.mem seen (kind,key))) "duplicate compiler equation";
    Hashtbl.add seen (kind,key) () in
  let typed_rows = List.map (fun id -> match K.decode_row dec id with
    | Q.Expr (q,answer) ->
        require (q.slots <= 100_000 && List.length q.positions = q.slots)
          "invalid compiler expression environment";
        unique 0 (K.encode_expr_query enc q);
        C.ExprRow ({C.cq_slots=q.slots; cq_positions=q.positions; cq_term=q.term}, answer)
    | Q.Rule (q,answer) ->
        unique 1 (K.encode_rule_query enc q); C.RuleRow (q,answer)
    | Q.Wasm (q,answer) ->
        unique 2 (K.encode_wasm_query enc q);
        C.WasmRow ({C.cq_globals=q.globals; cq_locals=q.locals;
          cq_expression=q.expression; cq_before=q.before}, answer)) rows in
  dec, typed_rows

let check_pool_used pool roots =
  let values = Array.make pool.D.length false in
  let pending = ref roots in
  while !pending <> [] do match !pending with
    | [] -> () | i :: rest -> pending := rest;
        require (i >= 0 && i < Array.length values) "invalid compiler root reference";
        if not values.(i) then (values.(i) <- true; pending := (D.get pool i).refs @ !pending)
  done;
  require (Array.for_all Fun.id values) "unused compiler value"

let verify ~steps ~program ~artifact proof =
  let pool, rows, gir_id, wasm_id = match proof with
    | L [A version; nodes; rows; g; m] when version = proof_format ->
        D.of_sx nodes, S.list S.nat rows, S.nat g, S.nat m
    | _ -> fail "malformed compiler certificate" in
  let dec, typed_rows = decode_rows ~steps pool rows in
  let g = K.decode_gir dec gir_id and m = K.decode_wasm dec wasm_id in
  check_pool_used pool (gir_id :: wasm_id :: rows);
  require (C.artifact_translation_string C.proved_lib_st Cert_profile.fuel
    program typed_rows g m artifact)
    "compiler derivation or WASM bytes do not match the certified module";
  g.C.gc_rels, g.C.gc_outs @ g.C.gc_states

let verify_carried ~steps ~program ~artifact proof =
  let pool, rows, gir_id, wasm_id = match proof with
    | L [A version; nodes; rows; k; m] when version = proof_format_carried ->
        D.of_sx nodes, S.list S.nat rows, S.nat k, S.nat m
    | _ -> fail "malformed carried compiler certificate" in
  let dec, typed_rows = decode_rows ~steps pool rows in
  let k = K.decode_gir_carried dec gir_id and m = K.decode_wasm dec wasm_id in
  check_pool_used pool (gir_id :: wasm_id :: rows);
  require (C.carried_artifact_translation_string Cert_profile.fuel
    program typed_rows k m artifact)
    "carried compiler derivation or WASM bytes do not match the certified cross-tick module";
  k
