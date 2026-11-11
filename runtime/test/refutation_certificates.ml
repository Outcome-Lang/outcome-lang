module C = Oc_core
let require b message = if not b then failwith message
let no_types _ = None

let () =
  (* The search cannot do any work at fuel zero. The proof checker still
     accepts a valid derivation, and cannot turn absence into a proof. *)
  let (answer, evidence) = Ol_proof_hints.collect (fun () -> C.refute 100 no_types [] [C.HF]) in
  require (answer = None && evidence <> []) "producer did not record a proof";
  require (C.refute 0 no_types [] [C.HF] <> None) "zero fuel search fixture";
  require (Ol_proof_hints.check evidence (fun () -> C.refute 0 no_types [] [C.HF]) = None)
    "proof checker attempted search";
  require (Ol_proof_hints.check [] (fun () -> C.refute 100 no_types [] [C.HF]) <> None)
    "missing proof restarted search";
  require (Ol_proof_hints.check evidence (fun () -> C.refute 100 no_types [] [C.HT]) <> None)
    "proof transplanted onto another query";
  let bad = List.map (fun (k, _) -> k, [0]) evidence in
  require (Ol_proof_hints.check bad (fun () -> C.refute 100 no_types [] [C.HF]) <> None)
    "query key used as authority";
  (try Ol_proof_hints.check evidence (fun () -> failwith "abort") with Failure _ -> ());
  require (Ol_proof_hints.next () = Ol_proof_hints.Search) "scope leaked after exception";
  let two_queries () =
    let a = C.refute 100 no_types [] [C.HT] in
    let b = C.refute 100 no_types [] [C.HF] in a, b in
  let answer, later = Ol_proof_hints.collect two_queries in
  require (List.map fst later = [1]) "failed search was recorded as evidence";
  require (Ol_proof_hints.check later two_queries = answer) "failed-call ordinal alignment";
  (match Ol_proof_hints.check [(1, [1])] (fun () -> C.refute 100 no_types [] [C.HT]) with
   | _ -> failwith "unused evidence accepted" | exception Invalid_argument _ -> ());
  (* Enumerated formulas check producer/checker agreement and reject proof
     mutations against satisfiable queries, across every connective. *)
  let rec forms n = if n = 0 then [C.HT; C.HF] else
    let xs = forms (n - 1) in xs @ List.concat_map (fun a ->
      List.concat_map (fun b -> [C.HA (a,b); C.HO (a,b)]) xs) xs in
  List.iter (fun h ->
    let reference = C.refute 10000 no_types [] [h] = None in
    let result, evidence = Ol_proof_hints.collect (fun () -> C.refute 10000 no_types [] [h]) in
    require ((result = None) = reference) "producer/search disagreement";
    require ((Ol_proof_hints.check evidence (fun () -> C.refute 0 no_types [] [h]) = None) = reference)
      "certificate roundtrip disagreement";
    List.iter (fun p ->
      if C.refutation_ok no_types [] [h] p then require reference "forged refutation accepted")
      [C.RFTheory; C.RFFalse; C.RFStep C.RFFalse; C.RFSplit (C.RFFalse,C.RFFalse)]) (forms 2);
  let atom = C.TA (C.AV "x") in
  let number n = C.TC (C.VInt (Big_int_Z.big_int_of_int n)) in
  let eq n = C.HL (C.LTrue (C.TBin (C.OEq, atom, number n))) in
  let ne n = C.HL (C.LFalse (C.TBin (C.OEq, atom, number n))) in
  let int_types _ = Some C.TInt in
  List.iter (fun todo ->
    let answer, evidence = Ol_proof_hints.collect (fun () -> C.refute 10000 int_types [] todo) in
    require (answer = None) "integer fixture was not proved";
    require (Ol_proof_hints.check evidence (fun () -> C.refute 0 int_types [] todo) = None)
      "integer/congruence proof replay failed")
    [[eq 1; ne 1]; [C.HO (eq 1, eq 2); ne 1; ne 2];
     [C.HL (C.LTrue (C.TBin (C.OLe, atom, number 0)));
      C.HL (C.LTrue (C.TBin (C.OLt, number 0, atom)))]];
  print_endline "refutation certificates: no search fallback, checked evidence, scope isolation and formula differential passed"
