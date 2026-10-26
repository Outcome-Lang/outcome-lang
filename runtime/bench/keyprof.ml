(* How long one key proof of a pair of rules takes ([Oc_core.key_pair]):
   for relation REL of FILE, its first rule with itself and with its second.

     keyprof FILE REL [REPEAT] *)

module C = Oc_core

let () =
  let file = Sys.argv.(1) and rel = Sys.argv.(2) in
  let n = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 5 in
  Elab.proving := false;
  let src = In_channel.with_open_bin file In_channel.input_all in
  let p = Elab.compile ~file src in
  let defs = List.concat p.Elab.prog.C.strata in
  let ws = List.filter (fun (r : C.rule) -> r.C.head = rel) defs in
  let keys = p.Elab.core_spec.Elab.cs_input_keys @ p.Elab.state_keys in
  let time what r1 r2 =
    let t0 = Unix.gettimeofday () in
    let res = ref None in
    for _ = 1 to n do res := C.key_pair p.Elab.prog.C.decls p.Elab.props keys defs [ 0 ] r1 r2 done;
    Printf.printf "%s: %.2f ms (%s)\n%!" what ((Unix.gettimeofday () -. t0) *. 1000. /. float n)
      (if !res = None then "proved" else "not proved")
  in
  Printf.printf "%s: %d rules write %s; %d rules, %d properties\n" file (List.length ws) rel (List.length defs) (List.length p.Elab.props);
  match ws with
  | r1 :: rest -> (
      time "a rule with itself" r1 r1;
      match rest with r2 :: _ -> time "two rules" r1 r2 | [] -> ())
  | [] -> print_endline "no rule writes it"
