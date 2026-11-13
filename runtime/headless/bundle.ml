module C = Oc_core
type t = {
  program:C.prog; initial:C.db; schema:C.schema;
  inputs:C.rel list; outputs:C.rel list; states:C.rel list; parts:(string*string)list;
  input_contracts:C.props; input_keys:(string * int list) list;
}

(* A bundle file is [magic], then one tree of the proved codec (Cdio): a node
   holding, in order, the program, the initial facts, the schema, the input,
   output and state relations, the event parts (key, module file), the input
   contracts and the input keys. headless_build/export.ml writes the same
   layout. The program, facts, schema and contracts are decoded by the
   extracted, proved decoders. *)
let magic = "OLHEADLESS3\n"

let of_cd tree =
  let open Cdio in
  match get_node 0 tree with
  | [program; initial; schema; inputs; outputs; states; parts; contracts; keys] ->
      { program = proved "a program" C.prog_of_cd program;
        initial = proved "facts" C.db_of_cd initial;
        schema = proved "a schema" C.schema_of_cd schema;
        inputs = get_list get_str inputs; outputs = get_list get_str outputs;
        states = get_list get_str states;
        parts = get_list (get_pair get_str get_str) parts;
        input_contracts = proved "input contracts" C.props_of_cd contracts;
        input_keys = get_list (get_pair get_str (get_list get_int)) keys }
  | _ -> bad "a headless bundle has nine parts"
