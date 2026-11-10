(* Non-vacuity checks for the stateful proved library. Generated programs
   must compile with proved_lib_st alone. With Wasmtime, also compare
   outputs, deltas and dumped state against ist_tick across repeated
   replacements and reclamation, including deletion of every row when
   a state relation has no next rule. *)
module C = Oc_core

let vi n = C.VInt (Zint.z_of_int n)
let vs s = C.VStr s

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
  | Some _ ->
      Printf.printf "wasm_proved_stateful: %s: %d state tables compile\n%!"
        name (List.length sts);
      p, k

let run name p k state events =
  (match Girwasm.register_carried p k with
   | Ok () -> () | Error e -> failwith (name ^ ": " ^ e));
  let state = C.add_facts state [] in
  let tables = ref (match C.genc_load k state with
    | Some t -> t | None -> failwith (name ^ ": load failed")) in
  let reference = ref (C.ist_new 100000 p state) in
  List.iteri (fun tick facts ->
    let facts = C.add_facts facts [] in
    match C.genc_tick k !tables facts, C.ist_tick !reference facts with
    | Some (((next, adds), dels), outs), Some (((expected, adds'), dels'), outs') ->
        let equal = C.db_eqb adds adds' && C.db_eqb dels dels' && C.db_eqb outs outs'
          && (match C.genc_dump k next with
              | Some db -> C.db_eqb db (C.ist_db expected) | None -> false) in
        if not equal then failwith (Printf.sprintf "%s: tick %d disagrees" name tick);
        tables := next; reference := expected
    | _ -> failwith (Printf.sprintf "%s: tick %d failed" name tick)) events;
  Printf.printf "wasm_proved_stateful: %s: %d ticks agree\n%!" name (List.length events)

let () =
  let pe, ke = check "no next rules"
    "input pulse(id: int)\n\
     state t(id: int, title: str)\n\
     state u(id: int)\n\
     output out(id: int, title: str)\n\
     out(i, s) :- t(i, s).\n" in
  let pi, ki = check "integer replacement"
    "input add(id: int)\n\
     state t(id: int)\n\
     output out(id: int)\n\
     next t(i) :- add(i).\n\
     out(i) :- t(i).\n" in
  let ps, ks = check "string replacement"
    "input add(id: int, title: str)\n\
     state t(id: int, title: str)\n\
     output out(id: int, title: str)\n\
     next t(i, s) :- add(i, s).\n\
     out(i, s) :- t(i, s).\n" in
  let pm, km = check "two tables and generated strings"
    "input add(id: int, title: str)\n\
     state t(id: int, title: str)\n\
     state u(id: int, title: str)\n\
     output out(id: int, title: str)\n\
     output names(id: int, title: str)\n\
     next t(i, s ++ \"!\") :- add(i, s).\n\
     next u(i, s) :- add(i, s).\n\
     out(i, s) :- t(i, s).\n\
     names(i, s) :- u(i, s).\n" in
  let pd, kd = check "retained rows and deletions"
    "input add(id: int, title: str)\n\
     input del(id: int)\n\
     state t(id: int, title: str)\n\
     output out(id: int, title: str)\n\
     next t(i, s) :- t(i, s), not del(i).\n\
     next t(i, s) :- add(i, s).\n\
     out(i, s) :- t(i, s).\n" in
  if not Wasmrt.available then
    print_endline "wasm_proved_stateful: Wasmtime unavailable; execution checks skipped"
  else begin
    if Sys.getenv_opt "OL_WASM_LIB" <> Some "proved" || not Gir_hook.enabled then
      failwith "execution checks require OL_WASM_LIB=proved and OL_GEN=check";
    let integers = List.init 40 (fun n -> if n mod 4 = 0 then [] else
      [("add", [vi (n mod 7)]); ("add", [vi ((n + 3) mod 7)])]) in
    let strings = List.init 40 (fun n -> if n mod 4 = 0 then [] else
      let title = if n mod 3 = 0 then "shared" else String.make (1 + n * 11 mod 97) 'x' in
      [("add", [vi (n mod 7); vs title]); ("add", [vi ((n + 3) mod 7); vs title])]) in
    let deletions = List.init 40 (fun n -> if n mod 3 = 0 then
      [("del", [vi (n mod 7)])] else [("add", [vi (n mod 7); vs (string_of_int n)])]) in
    let empty_events = [[("pulse", [vi 1])]; []; [("pulse", [vi 2])]; []] in
    let empty_state = [("t", [vi 99; vs "seed"]); ("u", [vi 7])] in
    List.iter (fun gap ->
      Unix.putenv "OL_WASM_GAP" gap;
      run ("no next rules, gap " ^ gap) pe ke empty_state empty_events;
      run ("integer, gap " ^ gap) pi ki [("t", [vi 99])] integers;
      run ("string, gap " ^ gap) ps ks [("t", [vi 99; vs "seed"])] strings;
      run ("two tables, gap " ^ gap) pm km [] strings;
      run ("deletions, gap " ^ gap) pd kd [] deletions)
      ["0"; "9"; "65536"];
    Unix.putenv "OL_WASM_RECLAIM" "0";
    let before = !Girwasm.reclaims in
    run "two tables, reclaim every step" pm km [] strings;
    if !Girwasm.reclaims - before < List.length strings then
      failwith "expected a reclaim after every stateful step";
    run "no next rules, reclaim every step" pe ke empty_state empty_events
  end
