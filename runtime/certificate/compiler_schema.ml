(* Only data crosses this boundary. The library and data base are fixed by the
   profile, never supplied as functions or native objects in a certificate. *)
type expr_query = { slots : int; positions : int list; term : Oc_core.ctree }
type expr_result = Oc_core.ge option
type rule_query = Oc_core.cctx * Oc_core.rule
type rule_result = Oc_core.ge option
type wasm_query = {
  globals : (Oc_core.gty * int) list;
  locals : (Oc_core.gty * int) list;
  expression : Oc_core.ge;
  before : Oc_core.cst0;
}
type wasm_result = ((Oc_core.gty * Oc_core.instr list) * Oc_core.cst0) option
type row =
  | Expr of expr_query * expr_result
  | Rule of rule_query * rule_result
  | Wasm of wasm_query * wasm_result
type gir = Oc_core.gcode
type gir_carried = Oc_core.gcodec
type wasm = Oc_core.wmodule
