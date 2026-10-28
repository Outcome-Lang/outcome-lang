(* The indexed fold must preserve selected positions and descending order,
   including unsorted rows, repeated keys, subranges and vector mutation. *)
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
