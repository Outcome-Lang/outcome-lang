(* OL_GEN_KIND=w in ol run
   (docs/archive/research/wasm_backend.md).

   Artifact generation is in Certify: ol gen wasm emits a fixed-profile
   module and an independently checked certificate. The runtime registration
   below retains its existing experimental configuration.

   [register] is the OL_GEN_KIND=w half of ol run: with OL_GEN set and 'w'
   in OL_GEN_KIND, the program's in-place carried-state code
   ([GirGen.genh_checked]) is compiled, instantiated (memory and time limits:
   OL_WASM_MAX_MEMORY, OL_WASM_TIMEOUT_MS, runtime/wasmrt) and its load,
   step and dump registered with Gir_hook (Girwasm.register_server); the
   server then ticks through it as through 'h' (Server.gen_mode, KH). Without
   OL_GEN, or without 'w', nothing here runs outside a sandbox. Sandboxed
   servers always require Wasm, with fixed sandbox memory and call limits. *)

open Olc [@@warning "-33"]

let with_admission_gc f =
  (* The generated instruction trees are short-lived. Keep GC reserve small
     while admitting under a container memory cap, then restore the caller's
     runtime policy. This changes collection frequency, not admission limits. *)
  let gc = Gc.get () in
  if !Elab.sandbox then Gc.set { gc with space_overhead = min gc.space_overhead 30 };
  Fun.protect ~finally:(fun () -> if !Elab.sandbox then Gc.set gc) f

let register ?cache_dir ?max_memory ~fuel (p : Elab.program) =
  with_admission_gc (fun () ->
  if !Elab.sandbox || (Gir_hook.enabled && Gir_hook.wasm_wanted) then
    match Girwasm.register_server ?cache_dir ?max_memory ~sandbox:!Elab.sandbox p.Elab.prog fuel with
    | Ok () -> Printf.printf "%s: ticks run through the Wasm module (wasmtime %s, tables in place)%s\n%!"
        (if !Elab.sandbox then "sandbox Wasm-only" else "OL_GEN_KIND=w") Wasmrt.version
        (* OL_WASM_SKIP=1: whether the module is a proved composition's (#295) *)
        (if !Girwasm.skip_module = "" then "" else "; skip path: " ^ !Girwasm.skip_module)
    | Error e ->
        if !Elab.sandbox then
          (Printf.eprintf "sandbox Wasm admission failed: %s\n%!" e; exit 2)
        else Printf.printf "OL_GEN_KIND=w: not compiled (%s); ticks run as usual\n%!" e)
