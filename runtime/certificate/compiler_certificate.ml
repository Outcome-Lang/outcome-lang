(* Bounded transport adapter for the Rocq-extracted checker. The DAG is only
   serialization/sharing: acceptance uses proved structural equality and table
   lookup over typed values, never native node identity as evidence.
   artifact_translation_string_sound covers the complete admission decision. *)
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
let db = C.heap_base 0
let check_library l offset =
  require (l == C.proved_lib_st && Big_int_Z.eq_big_int offset db)
    "compiler equation changed the fixed library or data base"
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

let verify ~steps ~program ~artifact proof =
  let pool, rows, gir_id, wasm_id = match proof with
    | L [A version; nodes; rows; g; m] when version = proof_format ->
        D.of_sx nodes, S.list S.nat rows, S.nat g, S.nat m
    | _ -> fail "malformed compiler certificate" in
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
  let g = K.decode_gir dec gir_id and m = K.decode_wasm dec wasm_id in
  let values = Array.make pool.D.length false in
  let pending = ref (gir_id :: wasm_id :: rows) in
  while !pending <> [] do match !pending with
    | [] -> () | i :: rest -> pending := rest;
        require (i >= 0 && i < Array.length values) "invalid compiler root reference";
        if not values.(i) then (values.(i) <- true; pending := (D.get pool i).refs @ !pending)
  done;
  require (Array.for_all Fun.id values) "unused compiler value";
  require (C.artifact_translation_string C.proved_lib_st Cert_profile.fuel
    program typed_rows g m artifact)
    "compiler derivation or WASM bytes do not match the certified module";
  g.C.gc_rels, g.C.gc_outs @ g.C.gc_states
