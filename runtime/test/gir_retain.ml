(* Exact GIR values, including failures the row comparator must not hide. *)
module C = Oc_core
let gi n = C.GI (Z.of_int n)
let row n s = C.GT1 [gi n; C.GS s]
let check s b = if not b then failwith ("gir_retain: " ^ s)
let () =
  let cases = [[],[]; [row 1 "a"],[row 1 "a"];
    [row 1 "a"],[row 1 "b"]; [row 1 "a"],[row 2 "a"];
    [],[row 1 "a"]; [row 1 "a"],[];
    [row 1 "a";row 1 "a"],[row 1 "a";row 1 "a"];
    [row 2 "b";row 1 "a"],[row 2 "b";row 1 "a"]] in
  List.iter (fun (old,rows) ->
    List.iter (fun table ->
      let e = C.retain_array 0 (C.XConst (C.GL0 rows)) in
      check "replacement value" (C.geval [table] [] e = Some (C.GA0 rows));
      check "row equality" (C.geval [table;C.GA0 rows] []
        (C.same_table (C.XGlob 0) (C.XGlob 1)) = Some (C.GB (old=rows))))
      [C.GA0 old; C.GRef (0,old)]) cases;
  List.iter (fun (a,b) ->
    check "malformed rows bail, never compare equal"
      (C.geval [C.GRef(0,[a])] [] (C.retain_array 0 (C.XConst(C.GL0 [b])))=None))
    [C.GU,gi 1; C.GT1 [C.GRaw(C.VInt(Z.of_int 1))], C.GT1 [gi 1];
     C.GT1 [C.GA0 []], C.GT1 [C.GL0 []]];
  check "failed original remains failed" (C.geval [C.GA0 []] [] (C.retain_array 0 C.XBail)=None);
  print_endline "gir_retain: unchanged, changed, empty, duplicate, unordered and malformed rows passed"
