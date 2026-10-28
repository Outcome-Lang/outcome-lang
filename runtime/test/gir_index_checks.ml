(* The indexed fold must preserve selected positions and descending order,
   including unsorted rows, repeated keys, subranges and vector mutation. *)
module C = Oc_core

let () =
  let cache = Rt.make_range_cache () in
  let original = Rt.vec_of_list (List.init 48 (fun i -> i, i mod 3)) in
  let query v key lo hi =
    let expected = ref [] in
    for i = hi - 1 downto lo do
      if snd (Rt.vget v i) = key then expected := Rt.vget v i :: !expected
    done;
    let actual = Rt.fold_index cache v 1 snd key lo hi [] (fun i xs -> Rt.vget v i :: xs) in
    assert (actual = !expected) in
  query original 1 0 48;
  let index = cache.Rt.cached_index in
  let changed = Rt.vec_of_list (List.init 48 (fun i -> 100+i, i mod 3)) in
  query changed 1 0 48;
  assert (cache.Rt.cached_index == index);
  query changed 2 3 45;
  changed.Rt.data.(37) <- (137, 1);
  changed.Rt.data.(38) <- (138, 1);
  changed.Rt.stamp <- ref ();
  query changed 1 0 48;
  assert (cache.Rt.cached_index != index);
  query changed 2 0 48;
  query changed 1 17 42;
  print_endline "GIR index reuse: non-key edits reuse positions; key edits rebuild; results read current rows"

let () =
  let row body = C.XLet0 (C.XPrim (C.PGet, [C.XGlob 4; C.XVar 0]), body) in
  let guard n col key body = C.XIf0
    (C.XPrim (C.PBin C.OEq, [C.XProj (n, col, C.XVar 0); key]), body, C.XVar 2) in
  let accept name body expected =
    if Girprint.range_index ["outer0"; "outer1"] (row body) <> Some expected then
      failwith ("missing safe secondary index: " ^ name) in
  let reject name body =
    if Girprint.range_index ["outer0"; "outer1"] (row body) <> None then
      failwith ("unsafe secondary index: " ^ name) in
  accept "existing column pair"
    (guard 3 0 (C.XVar 3) (guard 3 1 (C.XVar 4) C.XBail)) (4, 3, 1, C.XVar 1);
  accept "later bound column" (guard 4 3 (C.XVar 3) C.XBail) (4, 4, 3, C.XVar 0);
  let literal = C.XConst (C.GS "class") in
  accept "literal" (guard 4 2 literal C.XBail) (4, 4, 2, literal);
  reject "failing prefix" (C.XIf0 (C.XBail, guard 3 2 literal C.XBail, C.XVar 2));
  reject "failing key" (guard 3 2 C.XBail C.XBail);
  reject "missing local" (guard 3 2 (C.XVar 5) C.XBail);
  reject "accumulator key" (guard 3 2 (C.XVar 2) C.XBail);
  reject "nontrivial else" (C.XIf0
    (C.XPrim (C.PBin C.OEq, [C.XProj (3, 2, C.XVar 0); literal]), C.XVar 2, C.XBail));
  reject "inconsistent arity" (guard 3 0 literal (guard 4 2 literal C.XBail));
  reject "bad column" (guard 3 3 literal C.XBail);
  reject "only primary column" (guard 3 0 literal C.XBail);
  let huge = C.XConst (C.GI (Big_int_Z.shift_left_big_int Big_int_Z.unit_big_int 80)) in
  reject "overflowing literal" (guard 3 2 huge C.XBail);
  Random.init 20261028;
  let cache = Rt.make_range_cache () in
  let checked = ref 0 in
  for _ = 1 to 500 do
    let vector = Rt.vec_of_list (List.init (20 + Random.int 40) (fun _ ->
      Random.int 5, Random.int 7, Random.int 9, Random.int 11)) in
    (* Sharing one cache deliberately exercises column invalidation too. *)
    List.iter (fun (column, project) ->
      for _ = 1 to 20 do
        let key = Random.int 12 in
        let a = Random.int (Rt.vlen vector + 1) and b = Random.int (Rt.vlen vector + 1) in
        let lo, hi = min a b, max a b in
        let body i acc = i :: acc in
        let reference = ref [] in
        for i = hi - 1 downto lo do
          if project (Rt.vget vector i) = key then reference := body i !reference
        done;
        let actual = Rt.fold_index cache vector column project key lo hi [] body in
        if actual <> !reference then failwith "later-column index changed order or range";
        incr checked
      done)
      [0, (fun (a, _, _, _) -> a); 1, (fun (_, b, _, _) -> b);
       2, (fun (_, _, c, _) -> c); 3, (fun (_, _, _, d) -> d)]
  done;
  Printf.printf "GIR secondary columns: %d randomized checks and guard safety passed\n%!" !checked

let () =
  Random.init 20261027;
  let checks = ref 0 in
  let cache = Rt.make_range_cache () in
  let check vector key lo hi =
    let body i acc = (i, Rt.vget vector i) :: acc in
    let reference = ref [] in
    for i = hi - 1 downto lo do
      if snd (Rt.vget vector i) = key then reference := body i !reference
    done;
    let actual = Rt.fold_index cache vector 1 snd key lo hi [] body in
    if actual <> !reference then failwith "indexed fold changed positions or order";
    incr checks in
  for _ = 1 to 1000 do
    let n = Random.int 40 in
    let rows = List.init n (fun _ -> Random.int 9, Random.int 7) in
    let vector = Rt.vec_of_list rows in
    for _ = 1 to 50 do
      let a = Random.int (n + 1) and b = Random.int (n + 1) in
      check vector (Random.int 9) (min a b) (max a b)
    done
  done;
  let vector = Rt.vec_of_list (List.init 20 (fun i -> 2 * i, i mod 3)) in
  check vector 2 0 20;
  let twin = Rt.vec_of_list (Rt.vto_list vector) in
  if vector <> twin then failwith "cache stamps changed structural equality";
  check twin 2 0 20;
  check vector 2 0 20;
  ignore (Rt.vec_insert compare vector [-2, 2; 1, 2; 41, 2]);
  check vector 2 0 23;
  check twin 2 0 20;
  check vector 2 0 23;
  check vector 1 1 22;
  let invalid lo hi =
    match Rt.fold_index cache vector 1 snd 99 lo hi [] (fun i xs -> i :: xs) with
    | _ -> failwith "invalid nonempty range did not bail"
    | exception Rt.Bail -> () in
  invalid (-1) 1; invalid 0 24;
  if Rt.fold_index cache vector 1 snd 99 10 9 [42] (fun i xs -> i :: xs) <> [42]
    then failwith "empty range changed accumulator";
  Printf.printf "GIR secondary indexes: %d range/order checks, insertion invalidation and bounds passed\n%!" !checks
