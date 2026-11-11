(* Qualify the real desktop artifact, including its terminal program. This is
   a compilation/engine check, not a desktop benchmark or a fallback runner. *)
module C = Oc_core

let read path = In_channel.with_open_bin path In_channel.input_all
let failures = ref 0
let fail name message =
  incr failures;
  Printf.eprintf "FAIL %s: %s\n%!" name message

let validate dir name bytes =
  if not Wasmrt.available then fail name "runtime was built without Wasmtime"
  else
    match Wasmrt.compile bytes with
    | Error e -> fail name ("Wasmtime rejected the module: " ^ e)
    | Ok m ->
        match Wasmrt.instantiate m with
        | Error e -> fail name ("Wasmtime could not instantiate the module: " ^ e)
        | Ok _ ->
            Out_channel.with_open_bin (Filename.concat dir (name ^ ".wasm"))
              (fun oc -> output_string oc bytes);
            Printf.printf "PASS %s: compiled and instantiated (%d bytes)\n%!"
              name (String.length bytes)

let qualify dir name (app : Olart.t) =
  let p = app.Olart.prog in
  Printf.printf "%s: %d relations, %d strata\n%!"
    name (List.length p.C.decls) (List.length p.C.strata);
  (match C.gen 100_000 p with
  | None -> fail (name ^ "-tick") "GIR generator refused the program"
  | Some g ->
      Printf.printf "%s: generated ordinary GIR\n%!" name;
      match Girwasm.tick_module p g with
      | Ok (bytes, _, _) -> validate dir (name ^ "-tick") bytes
      | Error e ->
          fail (name ^ "-tick") e;
          if Sys.getenv_opt "OL_WASM_DIAG" = Some "1" then Girwasm.diag p g);
  match C.genh_checked 100_000 p with
  | None -> fail (name ^ "-carried") "GIR generator refused carried-state code"
  | Some k ->
      Printf.printf "%s: generated carried GIR\n%!" name;
      match Girwasm.carried_module p k with
      | Ok (bytes, _, _, _) -> validate dir (name ^ "-carried") bytes
      | Error e -> fail (name ^ "-carried") e

let () =
  if Array.length Sys.argv <> 3 then begin
    prerr_endline "usage: wasm_support APP.olapp OUTPUT_DIRECTORY";
    exit 2
  end;
  Printf.printf "Wasmtime %s; available=%b\n%!" Wasmrt.version Wasmrt.available;
  let app = Olart.decode_app (read Sys.argv.(1)) in
  qualify Sys.argv.(2) "app" app.Olart.client;
  (match app.Olart.terminal with
  | None -> fail "terminal" "desktop artifact has no terminal program"
  | Some terminal -> qualify Sys.argv.(2) "terminal" terminal);
  Printf.printf "WASM support: %d failures; no native fallback used.\n%!" !failures;
  exit (if !failures = 0 then 0 else 1)
