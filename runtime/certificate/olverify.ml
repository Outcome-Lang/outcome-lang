(* Deliberately links neither ollang nor Wasmtime: verification cannot parse
   source, load a native cache, resolve imports or execute the submitted WASM. *)
let die e = prerr_endline ("ol verify: " ^ e); exit 1
let () =
  let cert = ref None and pin = ref None and file = ref None in
  let steps = ref 1_000_000 and seconds = ref 30. in
  Arg.parse [
    "--cert", Arg.String (fun s -> cert := Some s), "FILE certificate (default ARTIFACT.olcert)";
    "--expect-contract", Arg.String (fun s -> pin := Some s), "SHA256 approved program and contract";
    "--check-budget", Arg.Set_int steps, "N verifier-owned proof step budget";
    "--timeout", Arg.Set_float seconds, "SECONDS wall-clock verification limit (default 30)";
  ] (fun f -> match !file with None -> file := Some f | Some _ -> die "expected exactly one WASM artifact")
    "olverify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] [--timeout SECONDS]";
  let artifact = match !file with Some f -> f | None -> die "missing WASM artifact" in
  if not (Float.is_finite !seconds) || !seconds <= 0. || !seconds > 300. then die "timeout must be greater than 0 and at most 300 seconds";
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> die "verification deadline exceeded"));
  ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.; it_value = !seconds });
  let certificate = Option.value ~default:(artifact ^ ".olcert") !cert in
  match Artifact_certificate.verify_files ~steps:!steps ?expected_contract:!pin ~artifact ~certificate () with
  | Error e -> die e
  | Ok v -> print_string (Artifact_certificate.report v)
