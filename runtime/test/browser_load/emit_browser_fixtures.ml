module C = Oc_core

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let emit ?(checked = false) name source =
  let p = Elab.compile ~browser:true source in
  (* All application keys are proved. The loader must enforce the input
     contracts without relying on a checked outcome or the OLPlay API. *)
  assert (checked || p.Elab.keys = []);
  let inputs = List.filter_map (fun (name, (info : Elab.rel_info)) ->
    if info.Elab.role = Ast.RInput then
      Some (name, List.map (fun (_, ty) -> Elab.core_ty ty) (List.tl info.Elab.cols))
    else None) p.Elab.rels in
  let artifact = { Olart.prog = p.Elab.prog; init = p.Elab.init; inputs; shared = [];
    msgs_in = p.Elab.msgs_in; msgs_out = p.Elab.msgs_out; report = [];
    keys = p.Elab.keys; answers = p.Elab.answers } in
  List.iter (fun key -> assert (List.mem key (Olart.browser_input_keys artifact))) p.Elab.core_spec.cs_input_keys;
  let text = Olart.encode artifact in
  assert (Olart.decode text = artifact);
  write (name ^ ".olc") text;
  write (name ^ ".plan") (Olart.plan_blob text artifact)

let () =
  emit "counter" {|
state count(n: int) { key (). init (0). keep. always n >= 0. }
update count(n + 1) :- click(_, "up", _), count(n).
update count(n - 1) :- click(_, "down", _), count(n), n > 0.
page { <h1>{with count(n)}{show(n)}{/with}</h1> }
|};
  emit "form" {|
input submitted(rid: int, kind: str, key: int)
input field(rid: int, name: str, value: str)
state saved(a: str, b: str) { key (). keep. }
upsert saved(a, b) :- submitted(_, "save", 0), field(_, "a", a), field(_, "b", b).
|};
  emit "messages" {|
from server arrived(value: int).
state received(value: int) { key (). init (0). keep. }
upsert received(value) :- arrived(_, value).
|};
  emit ~checked:true "checked" {|
input num(rid:int, n:int) { checked n > 0 && n < 100. }
state accepted(n:int) { key n. keep. }
add accepted(n) :- num(_, n).
|};
  emit ~checked:true "checked_messages" {|
from server arrived(value:int).
checked arrived(value) => value > 0 && value < 100.
state accepted(n:int) { key n. keep. }
add accepted(n) :- arrived(_, n).
|}
