(* ol gen wasm FILE [OUT.wasm], and OL_GEN_KIND=w (research_notes/wasm_backend.md).

   Scaffolding until the proved compiler (theories/GirWasm.v) lands:
   [build] runs the pipeline up to where the compiler will sit (the program
   elaborated and proved, the proved generator's GIR program for it at the
   server's fuel, wasmtime present) and says that nothing is emitted yet.
   [load] is the OL_GEN_KIND=w half: with OL_GEN set and 'w' in
   OL_GEN_KIND, the module FILE.wasm beside the program (if there is one) is
   compiled (cached in .ol-cache/ beside it) and instantiated, and handed to
   Gir_hook.wasm; nothing calls it yet, so ticks run exactly as without it
   (Server.gen_mode skips 'w'). Without OL_GEN, or without 'w', nothing here
   runs. *)

let build ~fuel ~file ~out (p : Elab.program) =
  match Oc_core.gen fuel p.Elab.prog with
  | None -> Printf.eprintf "ol gen wasm: the generator does not cover %s\n" file; exit 1
  | Some _ ->
      Printf.printf
        "ol gen wasm: %s elaborated and its GIR program built (wasmtime %s); the Wasm compiler (theories/GirWasm.v) has not landed, so nothing was written%s\n"
        file Wasmrt.version
        (match out with Some o -> " to " ^ o | None -> "")

(* the module beside [file]: FILE.wasm for FILE.ol *)
let module_path file = Filename.remove_extension file ^ ".wasm"

let load file =
  if Gir_hook.enabled && Gir_hook.wasm_wanted then begin
    let path = module_path file in
    if not (Sys.file_exists path) then Printf.printf "OL_GEN_KIND=w: no %s; ticks run as usual\n%!" path
    else
      let cache_dir = Filename.concat (Filename.dirname file) ".ol-cache" in
      let bytes = let ic = open_in_bin path in Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic)) in
      match Result.bind (Wasmrt.compile ~cache_dir bytes) Wasmrt.instantiate with
      | Ok i ->
          Gir_hook.wasm := Some (path, Obj.repr i);
          Printf.printf "OL_GEN_KIND=w: loaded %s (wasmtime %s); no compiled entry points yet, ticks run as usual\n%!" path
            Wasmrt.version
      | Error e -> Printf.printf "OL_GEN_KIND=w: %s not loaded (%s); ticks run as usual\n%!" path e
  end
