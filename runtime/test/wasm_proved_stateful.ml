(* Non-vacuity check for the stateful proved library: actual generated
   load/step/dump programs with state tables must compile without falling
   back to the mixed library. This is a coverage check, not a replacement
   for the remaining carried-prefix provenance proof. *)
module C = Oc_core

let check name source =
  let p = (Elab.compile source).Elab.prog in
  let k = match C.genh_checked 100000 p with
    | Some k -> k
    | None -> failwith (name ^ ": no generated carried program")
  in
  if k.C.gk_states = [] then failwith (name ^ ": expected state tables");
  let schemas names = List.map (fun r ->
    match C.cols p.C.decls r with
    | Some ts -> ts
    | None -> failwith (name ^ ": missing schema for " ^ r)) names
  in
  let ins = schemas k.C.gk_rels
  and sts = schemas k.C.gk_states
  and outs = schemas k.C.gk_outs in
  match C.compile_carried C.proved_lib_st k.C.gk_step k.C.gk_load k.C.gk_dump
    ins sts (outs @ sts @ sts) with
  | None -> failwith (name ^ ": proved_lib_st refused a stateful program")
  | Some _ -> Printf.printf "wasm_proved_stateful: %s: %d state tables compile\n%!"
      name (List.length sts)

let () =
  check "integer replacement"
    "input add(id: int)\n\
     state t(id: int)\n\
     output out(id: int)\n\
     next t(i) :- add(i).\n\
     out(i) :- t(i).\n";
  check "string replacement"
    "input add(id: int, title: str)\n\
     state t(id: int, title: str)\n\
     output out(id: int, title: str)\n\
     next t(i, s) :- add(i, s).\n\
     out(i, s) :- t(i, s).\n"
