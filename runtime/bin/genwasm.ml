(* ol gen wasm FILE [OUT.wasm], and OL_GEN_KIND=w in ol run
   (docs/archive/research/wasm_backend.md).

   [build] writes the Wasm module of FILE's GIR tick: the proved generator's
   program at the server's fuel ([Oc_core.gen]), compiled by the extracted
   compiler and encoded (runtime/wasmrt/girwasm.ml), to OUT (default
   FILE.wasm beside the program).

   [register] is the OL_GEN_KIND=w half of ol run: with OL_GEN set and 'w'
   in OL_GEN_KIND, the program's in-place carried-state code
   ([GirGen.genh_checked]) is compiled, instantiated (memory and time limits:
   OL_WASM_MAX_MEMORY, OL_WASM_TIMEOUT_MS, runtime/wasmrt) and its load,
   step and dump registered with Gir_hook (Girwasm.register_server); the
   server then ticks through it as through 'h' (Server.gen_mode, KH). Without
   OL_GEN, or without 'w', nothing here runs outside a sandbox. Sandboxed
   servers always require Wasm, with fixed sandbox memory and call limits. *)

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

let register ?cache_dir ~fuel (p : Elab.program) =
  if !Elab.sandbox || (Gir_hook.enabled && Gir_hook.wasm_wanted) then
    match Girwasm.register_server ?cache_dir ~sandbox:!Elab.sandbox p.Elab.prog fuel with
    | Ok () -> Printf.printf "%s: ticks run through the Wasm module (wasmtime %s, tables in place)\n%!"
        (if !Elab.sandbox then "sandbox Wasm-only" else "OL_GEN_KIND=w") Wasmrt.version
    | Error e ->
        if !Elab.sandbox then
          (Printf.eprintf "sandbox Wasm admission failed: %s\n%!" e; exit 2)
        else Printf.printf "OL_GEN_KIND=w: not compiled (%s); ticks run as usual\n%!" e
