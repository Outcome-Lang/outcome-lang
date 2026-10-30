(* Exercise the new maintenance operators directly, so the test still reaches
   them when the runtime's size/candidate heuristic chooses recomputation. *)
module C = Oc_core

let source =
  {|state item(g: int, id: int, n: int)
state blocked(g: int)
view grouped(g: int, ns: list<int>)
grouped(g, collect(n + 1)) :- item(g, _, n), not blocked(g).
view computed(n: int)
computed(n * 2) :- item(_, _, n).
view present(n: int)
present(1) :- item(_, _, _).
|}

let z n = C.VInt (Z.of_int n)

let () =
  let p = Elab.compile ~file:"ivm-groups.ol" source in
  let rules = List.concat p.Elab.prog.C.strata in
  let selected = List.filter (fun (r : C.rule) -> List.mem r.C.head ["grouped"; "computed"; "present"]) rules in
  if List.length selected <> 3 then failwith "IVM test rules missing";
  Random.init 981;
  let old = ref [] in
  for round = 0 to 250 do
    (* Empty databases, multiple derivations of one head, computed heads,
       group deletion, and negation becoming true or false. *)
    let count = if round mod 31 = 0 then 0 else 100 + Random.int 60 in
    let fresh =
      C.norm (List.init count (fun i -> ("item", [z (i mod 40); z i; z (Random.int 8)]))
        @ List.init (Random.int 5) (fun _ -> ("blocked", [z (Random.int 40)])))
    in
    let before = C.build_rmap !old and after = C.build_rmap fresh in
    let changed = ["item"; "blocked"] in
    let delta = List.concat_map (C.dl1 before after) changed in
    List.iter (fun (r : C.rule) ->
      let prior = C.rule_out !old r in
      let candidates = C.norm (C.cand_rule_s (C.cUd after (C.dl_map delta changed)) delta changed r) in
      let maintained =
        match r.C.ragg with
        | Some e ->
            if not (C.ivm_agg_ok r) then failwith "aggregate is not maintainable";
            C.ivm_agg_out_cs after r e prior candidates
        | None ->
            if not (C.ivm_ok r) then failwith "computed head is not maintainable";
            C.ivm_out_cs2 after [r] (C.norm prior) candidates
      in
      if C.norm maintained <> C.norm (C.rule_out fresh r) then
        failwith (Printf.sprintf "IVM %s differs on transition %d" r.C.head round))
      selected;
    old := fresh
  done;
  print_endline "IVM: 753 aggregate, computed-head and constant-head transitions equal full evaluation"
