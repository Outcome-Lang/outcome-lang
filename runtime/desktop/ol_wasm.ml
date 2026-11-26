let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let prepare = List.mem "--prepare" args in
  let terminal_only = List.mem "--terminal" args in
  let incremental = List.mem "--incremental" args in
  let args = List.filter (fun arg -> arg <> "--prepare" && arg <> "--terminal" && arg <> "--incremental") args in
  if List.length args < 1 || List.length args > 2 then begin
    prerr_endline "usage: ol-wasm [--prepare] [--incremental] [--terminal] APP.olapp [OUTPUT_DIRECTORY]"; exit 2
  end;
  let path = List.hd args in
  let dir = if List.length args = 2 then List.nth args 1 else path ^ ".wasm" in
  let app = Olart.decode_app (In_channel.with_open_bin path In_channel.input_all) in
  let run = if prepare then Desktop_engine.warm ~incremental else Desktop_engine.export ~incremental in
  if not terminal_only then run dir 100_000 app.Olart.client.Olart.prog;
  Option.iter (fun term -> run dir 100_000 term.Olart.prog) app.Olart.terminal
