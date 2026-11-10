module C = Oc_core
let read f = In_channel.with_open_bin f In_channel.input_all
let write f s = Out_channel.with_open_bin f (fun o -> output_string o s)
let () =
  let source, out = Sys.argv.(1), Sys.argv.(2) in
  let p = Olart.decode (read source) in
  Printf.printf "decoded checked program: %d declarations\n%!" (List.length p.Olart.prog.C.decls);
  let k = match C.genh_checked 100_000 p.Olart.prog with
    | Some k -> k | None -> failwith "GIR carried generator refused program" in
  Printf.printf "generated carried code: %d definitions, %d inputs, %d states, %d outputs\n%!"
    (List.length k.C.gk_step.C.gp_defs) (List.length k.C.gk_rels) (List.length k.C.gk_states) (List.length k.C.gk_outs);
  write (out ^ ".defs") (String.concat "\n" (List.mapi (fun i d -> Printf.sprintf "%d: %s" i (Girwasm.ge_str 7 d)) k.C.gk_step.C.gp_defs));
  match Girwasm.carried_module p.Olart.prog k with
  | Error e -> prerr_endline e; exit 2
  | Ok (bytes, ins, sts, rows) ->
      write out bytes;
      let schema r = Olart.L (List.map (fun ts -> Olart.L (List.map Olart.ty_sx ts)) r) in
      write (out ^ ".schemas") (Olart.to_string (Olart.L [schema ins; schema sts; schema rows]));
      Printf.printf "wrote %s: %d bytes\n%!" out (String.length bytes)
