module C = Oc_core
let () =
  let src = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all in
  let art = if Filename.check_suffix Sys.argv.(1) ".olapp" then (Olart.decode_app src).Olart.client
    else let p = Elab.compile src in
    { Olart.prog = p.Elab.prog; init = p.Elab.init; inputs = []; shared = [];
      msgs_in = []; msgs_out = []; report = []; keys = []; answers = [] } in
  Out_channel.with_open_bin Sys.argv.(2) (fun ch -> output_string ch (Olart.encode art))
