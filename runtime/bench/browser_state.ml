(* Emits a browser client (/client.olc and its plan) whose state holds N
   facts, for bench/browser/state.mjs: browser_state.exe DIR N...
   writes DIR/state-N.olc and DIR/state-N.plan. The program reads one state
   row by key per poke, and one row of a shared copy (cell) per peek. *)
module C = Oc_core

let source = {|
shared cell(k: int, v: int)
input poke(rid: int, k: int)
input peek(rid: int, k: int)
state item(k: int, v: int) { key k. keep. }
output got(rid: int, v: int)
output seen(rid: int, v: int)
got(r, v) :- poke(r, k), item(k, v).
seen(r, v) :- peek(r, k), cell(k, v).
|}

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let () =
  let dir = Sys.argv.(1) in
  let p = Elab.compile ~browser:true source in
  let rels role = List.filter_map (fun (name, (info : Elab.rel_info)) ->
    if info.Elab.role = role then Some (name, List.map (fun (_, ty) -> Elab.core_ty ty) (List.tl info.Elab.cols)) else None) p.Elab.rels in
  let shared = List.filter_map (fun (name, (info : Elab.rel_info)) ->
    if name = "cell" then Some (name, List.map (fun (_, ty) -> Elab.core_ty ty) info.Elab.cols) else None) p.Elab.rels in
  for i = 2 to Array.length Sys.argv - 1 do
    let n = int_of_string Sys.argv.(i) in
    let init = List.init n (fun k -> ("item", [ C.VInt (Z.of_int k); C.VInt (Z.of_int (k * 7 mod 1000)) ])) in
    let artifact = { Olart.prog = p.Elab.prog; init = p.Elab.init @ init; inputs = rels Ast.RInput; shared;
      msgs_in = p.Elab.msgs_in; msgs_out = p.Elab.msgs_out; report = [];
      keys = p.Elab.keys; answers = p.Elab.answers; input_contracts = p.Elab.input_contracts; input_keys = p.Elab.input_keys } in
    let text = Olart.encode artifact in
    write (Filename.concat dir (Printf.sprintf "state-%d.olc" n)) text;
    write (Filename.concat dir (Printf.sprintf "state-%d.plan" n)) (Olart.plan_blob text artifact)
  done
