let () =
  let check memo =
    let cells : Rt.memo_cell option array = Array.make 1 None in
    let inputs n = [|Obj.repr n|] in
    let first = memo cells 0 (inputs 1) (fun () -> [1; 2; 3]) in
    let previous = cells.(0) in
    let hit = memo cells 0 (inputs 1) (fun () -> failwith "cache hit evaluated its miss") in
    assert (first == hit && cells.(0) == previous);
    let equal = memo cells 0 (inputs 2) (fun () -> List.init 3 (fun i -> i+1)) in
    assert (first == equal);
    let previous = cells.(0) in
    (match memo cells 0 (inputs 3) (fun () -> raise Rt.Bail) with
     | _ -> failwith "memo swallowed a bail"
     | exception Rt.Bail -> ());
    assert (cells.(0) == previous);
    assert (memo cells 0 (inputs 2) (fun () -> failwith "bail replaced old entry") == first);
    assert (memo cells 0 (inputs 3) (fun () -> [4]) = [4]);
    assert (memo cells 0 (inputs 1) (fun () -> [1;2;3]) = first)
  in
  check Rt.memo_plain;
  check Rt.memo_profiled;
  let check_keys memo =
    let cells : Rt.memo_cell option array = Array.make 1 None in
    let calls = ref 0 in
    let compute () = incr calls; !calls in
    let keys = Array.init 5 Obj.repr in
    assert (memo cells 0 keys compute = 1);
    assert (memo cells 0 (Array.copy keys) compute = 1);
    for i = 0 to 4 do
      let changed = Array.copy keys in
      changed.(i) <- Obj.repr 99;
      ignore (memo cells 0 changed compute : int);
      assert (!calls = 2 + 2 * i);
      ignore (memo cells 0 keys compute : int);
      assert (!calls = 3 + 2 * i)
    done;
    ignore (memo cells 0 [||] compute : int);
    let calls_before = !calls in
    ignore (memo cells 0 [||] compute : int);
    assert (!calls = calls_before);
    ignore (memo cells 0 keys compute : int);
    assert (!calls = calls_before + 1)
  in
  check_keys Rt.memo_plain;
  check_keys Rt.memo_profiled;
  print_endline "Extracted memo transition: lazy hits, result reuse, failure atomicity and interleaving passed";
  let cells : Rt.memo_cell option array = Array.make 1 None in
  let inputs = Array.init 4 Obj.repr and compute () = 7 in
  ignore (Rt.memo_plain cells 0 inputs compute : int);
  let equal_inputs = Array.copy inputs in
  let before = Gc.allocated_bytes () in
  for _ = 1 to 100000 do ignore (Rt.memo_plain cells 0 equal_inputs compute : int) done;
  Printf.printf "Memo hit allocation diagnostic: %.0f bytes for 100000 hits\n%!" (Gc.allocated_bytes () -. before)

let () =
  let check memo =
    let cells : Rt.memo_cell option array = Array.make 1 None in
    let columns = [|3; 0; 3|] in
    let globals = Array.init 4 Obj.repr in
    let calls = ref 0 in
    let compute () = incr calls; [Obj.obj globals.(3) + 10; Obj.obj globals.(0)] in
    let first = memo cells 0 columns globals compute in
    let old = Option.get cells.(0) in
    assert (first = [13; 0] && !calls = 1);
    globals.(1) <- Obj.repr 99;
    assert (memo cells 0 columns globals compute == first && !calls = 1);
    globals.(3) <- Obj.repr 4;
    let second = memo cells 0 columns globals compute in
    assert (second = [14; 0] && !calls = 2);
    assert ((Obj.obj old.Girmemo.inputs.(0) : int) = 3);
    let previous = cells.(0) in
    globals.(0) <- Obj.repr 8;
    (match memo cells 0 columns globals (fun () -> raise Rt.Bail) with
     | _ -> failwith "projected memo swallowed a bail"
     | exception Rt.Bail -> ());
    assert (cells.(0) == previous);
    globals.(0) <- Obj.repr 0;
    assert (memo cells 0 columns (Array.copy globals) (fun () -> failwith "projected hit computed") == second);
    let cells : Rt.memo_cell option array = Array.make 1 None in
    assert (memo cells 0 [||] globals (fun () -> [17]) = [17]);
    assert (memo cells 0 [||] [||] (fun () -> failwith "empty dependency key missed") = [17])
  in
  check Rt.memo_slots_plain;
  check Rt.memo_slots_profiled;
  print_endline "Projected memo: selected edits, ignored edits, duplicate slots, snapshots, bails and empty keys passed";
  let columns = [|3; 0; 3|] and globals = Array.init 4 Obj.repr in
  let direct : Rt.memo_cell option array = Array.make 1 None in
  let projected : Rt.memo_cell option array = Array.make 1 None in
  let compute () = 7 in
  ignore (Rt.memo_plain direct 0 [|globals.(3); globals.(0); globals.(3)|] compute : int);
  ignore (Rt.memo_slots_plain projected 0 columns globals compute : int);
  let before = Gc.allocated_bytes () in
  for _ = 1 to 100000 do
    ignore (Rt.memo_plain direct 0 [|globals.(3); globals.(0); globals.(3)|] compute : int)
  done;
  let direct_bytes = Gc.allocated_bytes () -. before in
  let before = Gc.allocated_bytes () in
  for _ = 1 to 100000 do ignore (Rt.memo_slots_plain projected 0 columns globals compute : int) done;
  Printf.printf "Caller key allocation: direct %.0f, projected %.0f bytes for 100000 hits\n%!"
    direct_bytes (Gc.allocated_bytes () -. before)
