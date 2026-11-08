(* ol gen wasm FILE [OUT.wasm], and OL_GEN_KIND=w in ol run
   (research_notes/wasm_backend.md).

   [build] writes the Wasm module of FILE's GIR tick: the proved generator's
   program at the server's fuel ([Oc_core.gen]), compiled by the extracted
   compiler and encoded (runtime/wasmrt/girwasm.ml), to OUT (default
   FILE.wasm beside the program).

   [register] is the OL_GEN_KIND=w half of ol run: with OL_GEN set and 'w'
   in OL_GEN_KIND, the program's tick is compiled, instantiated (memory and
   time limits: OL_WASM_MAX_MEMORY, OL_WASM_TIMEOUT_MS, runtime/wasmrt) and
   registered for [GirGen.ir_exec], and the server runs full ticks through
   it ([Server.wasm_full]). Without OL_GEN, or without 'w', nothing here
   runs. *)

open Olc [@@warning "-33"]

let build ~fuel ~file ~out (p : Elab.program) =
  match Oc_core.gen fuel p.Elab.prog with
  | None -> Printf.eprintf "ol gen wasm: the generator does not cover %s\n" file; exit 1
  | Some g -> (
      match Girwasm.tick_module p.Elab.prog g with
      | Error e -> Printf.eprintf "ol gen wasm: %s: %s\n" file e; exit 1
      | Ok (bytes, _, _) ->
          let out = match out with Some o -> o | None -> Filename.remove_extension file ^ ".wasm" in
          let oc = open_out_bin out in
          output_string oc bytes;
          close_out oc;
          Printf.printf "wrote %s (%d bytes: the tick of %s; run it with OL_GEN=1 OL_GEN_KIND=w ol run %s)\n" out
            (String.length bytes) file file)

let register ~fuel (p : Elab.program) =
  if Gir_hook.enabled && Gir_hook.wasm_wanted then
    match Oc_core.gen fuel p.Elab.prog with
    | None -> Printf.printf "OL_GEN_KIND=w: the generator does not cover this program; ticks run as usual\n%!"
    | Some g -> (
        match Girwasm.register p.Elab.prog g with
        | Ok () ->
            Server.wasm_full := Some (p.Elab.prog, fuel, g);
            Printf.printf "OL_GEN_KIND=w: ticks run through the Wasm module (wasmtime %s, full ticks)\n%!" Wasmrt.version
        | Error e -> Printf.printf "OL_GEN_KIND=w: not compiled (%s); ticks run as usual\n%!" e)
