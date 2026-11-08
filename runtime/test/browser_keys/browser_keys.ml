(* Browser input keys are an explicit host contract, not an assumption made
   about arbitrary server input relations with the same names. *)
let counter = {|
state count(n: int) { key (). init (0). keep. always n >= 0. }
update count(n + 1) :- click(_, "up", _), count(n).
update count(n - 1) :- click(_, "down", _), count(n), n > 0.
page { <h1>{with count(n)}{show(n)}{/with}</h1> }
|}

let () =
  let p = Elab.compile ~browser:true counter in
  assert (List.mem ("click", []) p.Elab.core_spec.cs_input_keys);
  assert (List.mem ("count", []) p.Elab.core_spec.cs_keys);
  assert (p.Elab.keys = []);
  let ordinary = "input click(rid: int, kind: str, key: int)" in
  let p = Elab.compile ordinary in
  assert (not (List.mem ("click", []) p.Elab.core_spec.cs_input_keys));
  (* An explicit browser compilation must not leak into the next compilation. *)
  let p = Elab.compile ~browser:true ordinary in
  assert (List.mem ("click", []) p.Elab.core_spec.cs_input_keys);
  let p = Elab.compile ordinary in
  assert (not (List.mem ("click", []) p.Elab.core_spec.cs_input_keys));
  print_endline "browser input contracts: exclusive clicks proved; server assumptions unchanged"
