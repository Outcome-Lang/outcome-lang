module C = Oc_core
type t = {
  program:C.prog; initial:C.db; schema:C.schema;
  inputs:C.rel list; outputs:C.rel list; states:C.rel list; parts:(string*string)list;
  input_contracts:C.props; input_keys:(string * int list) list;
}
