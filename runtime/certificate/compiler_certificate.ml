(* A bottom-up derivation of the compiler equations. A row is accepted only
   after all compiler calls made by its equation resolve to previously checked
   rows with EXACTLY the same typed arguments. Missing dependencies throw; they
   are never interpreted as a compiler's None result or regenerated.

   Soundness argument: by induction on row order, every answer equals the
   corresponding original pure compiler call. Open-recursion equations are
   mechanically derived from that compiler. The two root equations then bind
   the actual approved core to GIR and the complete module. Wasm_match checks
   the binary representation, including all otherwise-unused code and data.
   This OCaml derivation kernel/adapter, like the binary codec, is trusted code;
   it is not a new Rocq-proved end-to-end translation validator or a SNARK. *)
module C = Compiler_check_core
module S = Cert_codec
module D = Compiler_dag
module K = Compiler_codec
module R = Compiler_rules
module Q = Compiler_schema
open Olart
let fail = D.fail
let require b s = if not b then fail s
let max_rows = 100_000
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
    | L [A "compiler-equations-1"; nodes; rows; g; m] ->
        D.of_sx nodes, S.list S.nat rows, S.nat g, S.nat m
    | _ -> fail "malformed compiler certificate" in
  require (List.length rows <= max_rows && List.length rows <= steps) "compiler equation budget";
  let dec = K.decoder pool in K.preload dec;
  let enc = dec.K.enc in
  let es = Hashtbl.create 128 and rs = Hashtbl.create 128 and ws = Hashtbl.create 128 in
  let used = ref [] in
  let dependencies = Array.make (List.length rows) [] in
  let lookup table key = match Hashtbl.find_opt table key with
    | Some (answer,index) -> used := index :: !used; answer
    | None -> fail "missing or forward compiler proof dependency" in
  let expression slots pos term = lookup es (K.encode_expr_query enc (expr_query slots pos term)) in
  let rule ctx body = lookup rs (K.encode_rule_query enc (ctx,body)) in
  let wasm l offset globals locals expression before =
    check_library l offset;
    lookup ws (K.encode_wasm_query enc {Q.globals; locals; expression; before}) in
  let add table key answer i =
    require (not (Hashtbl.mem table key)) "duplicate compiler equation";
    Hashtbl.add table key (answer,i) in
  List.iteri (fun i row_id ->
    used := [];
    (match K.decode_row dec row_id with
     | Q.Expr (q,answer) ->
         let actual = R.equation_cg_expr expression q.slots (position q) q.term in
         require (K.encode_expr_result enc actual = K.encode_expr_result enc answer) "forged expression translation";
         add es (K.encode_expr_query enc q) answer i
     | Q.Rule ((ctx,body) as q, answer) ->
         let actual = R.equation_cg_rule expression ctx body in
         require (K.encode_rule_result enc actual = K.encode_rule_result enc answer) "forged rule translation";
         add rs (K.encode_rule_query enc q) answer i
     | Q.Wasm (q,answer) ->
         let actual = R.equation_cexp0 wasm C.proved_lib_st db q.globals q.locals q.expression q.before in
         require (K.encode_wasm_result enc actual = K.encode_wasm_result enc answer) "forged WASM translation";
         add ws (K.encode_wasm_query enc q) answer i);
    dependencies.(i) <- !used) rows;
  used := [];
  let g = match R.equation_gen rule Cert_profile.fuel program with
    | Some g -> g | None -> fail "invalid certified GIR root" in
  require (K.encode_gir enc g = gir_id) "GIR root does not match the approved program";
  let ins, outs = schemas program g in
  let m = match R.equation_compile_tick wasm C.proved_lib_st 0 g.C.gc_prog ins outs with
    | Some m -> m | None -> fail "invalid certified WASM root" in
  require (K.encode_wasm enc m = wasm_id) "WASM root does not match the certified GIR";
  let reachable = Array.make (Array.length dependencies) false in
  let pending = ref !used in
  while !pending <> [] do match !pending with
    | [] -> () | i :: rest -> pending := rest;
        if not reachable.(i) then (reachable.(i) <- true; pending := dependencies.(i) @ !pending)
  done;
  require (Array.for_all Fun.id reachable) "unused compiler equation";
  let values = Array.make pool.D.length false in
  let pending = ref (gir_id :: wasm_id :: rows) in
  while !pending <> [] do match !pending with
    | [] -> () | i :: rest -> pending := rest;
        require (i >= 0 && i < Array.length values) "invalid compiler root reference";
        if not values.(i) then (values.(i) <- true; pending := (D.get pool i).refs @ !pending)
  done;
  require (Array.for_all Fun.id values) "unused compiler value";
  require (Wasm_match.check m artifact) "WASM bytes do not match the certified module";
  g.C.gc_rels, g.C.gc_outs @ g.C.gc_states
