module C = Oc_core
let () =
  let p = Olart.decode (In_channel.with_open_bin Sys.argv.(1) In_channel.input_all) in
  let k = Option.get (C.genh_checked 100_000 p.Olart.prog) in
  let d = List.nth k.C.gk_step.C.gp_defs (int_of_string Sys.argv.(2)) in
  print_endline (Girwasm.ge_str 100 d)
