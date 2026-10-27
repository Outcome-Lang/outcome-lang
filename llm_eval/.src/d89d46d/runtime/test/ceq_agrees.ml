(* [ceq] is extracted as Char.equal. Check it against Rocq's own character
   encoding [N_of_ascii] (proved injective: ascii_N_embedding) on every pair. *)
let () =
  for a = 0 to 255 do
    for b = 0 to 255 do
      let ca = Char.chr a and cb = Char.chr b in
      if Char.equal ca cb <> (Oc_core.n_of_ascii ca = Oc_core.n_of_ascii cb) then
        failwith (Printf.sprintf "ceq disagrees on %d %d" a b)
    done
  done;
  print_endline "ceq: native realization agrees with Rocq's N_of_ascii on all 65536 pairs"
