(* Checks the extracted decimal printer against OCaml's string_of_int. *)
let () =
  Random.init 7;
  let check n =
    let got = Oc_core.show_int (Zint.z_of_int n) in
    if got <> string_of_int n then failwith (Printf.sprintf "show_int %d gave %s" n got)
  in
  List.iter check [ 0; 1; -1; 9; 10; 99; 100; 1_000_000_007; max_int; min_int + 1 ];
  for _ = 1 to 100_000 do
    check (Random.bits () - (1 lsl 29));
    check (Random.bits () * Random.bits ())
  done;
  print_endline "show_int: agrees with string_of_int on 200000 integers"
