(* Keep source compilation out of the verifier. This adapter only gathers the
   compiler's proposed claims; Artifact_certificate checks them independently. *)
module C = Oc_core
module A = Artifact_certificate

let claims (p : Elab.program) : A.claims =
  if p.Elab.keys <> [] || p.Elab.answers <> [] then
    failwith "artifact certificates require every declared outcome to be proved";
  let cs = p.Elab.core_spec in
  let state_keys, derived_keys = List.partition
    (fun (r,_) -> C.role_of p.Elab.prog.C.decls r = Some C.State) cs.Elab.cs_keys in
  { A.program = p.Elab.prog; initial = p.Elab.init;
    properties = p.Elab.props; next_properties = List.map snd cs.Elab.cs_next;
    input_keys = cs.Elab.cs_input_keys; state_keys; derived_keys;
    answers = cs.Elab.cs_answers; lives = List.map snd cs.Elab.cs_lives }

let build ~file ~out p =
  let path = Option.value ~default:(Filename.remove_extension file ^ ".wasm") out in
  try
    match A.issue ~steps:!Ol_budget.steps (claims p) with
    | Error e -> Printf.eprintf "ol gen wasm: certificate refused: %s\n%!" e; exit 1
    | Ok ((v, _) as result) ->
        A.write ~path result;
        Printf.printf "wrote %s (%d bytes) and %s.olcert\n%s%!" path (String.length (A.artifact v)) path (A.report v)
  with Failure e | Sys_error e -> Printf.eprintf "ol gen wasm: %s\n%!" e; exit 1

let verify file args =
  let rec options cert pin timeout = function
    | [] -> cert, pin, timeout
    | "--cert" :: f :: xs -> options f pin timeout xs
    | "--expect-contract" :: h :: xs -> options cert (Some h) timeout xs
    | "--timeout" :: n :: xs ->
        (match float_of_string_opt n with
         | Some x when Float.is_finite x && x > 0. && x <= 300. -> options cert pin x xs
         | _ -> failwith "--timeout must be greater than 0 and at most 300 seconds")
    | "--check-budget" :: _ :: xs -> options cert pin timeout xs
    | _ -> failwith "usage: ol verify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] [--check-budget N] [--timeout SECONDS]"
  in
  try
    let certificate, pin, timeout = options (file ^ ".olcert") None 30. args in
    Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> prerr_endline "ol verify: verification deadline exceeded"; exit 1));
    ignore (Unix.setitimer Unix.ITIMER_REAL { Unix.it_interval = 0.; it_value = timeout });
    match A.verify_files ~steps:!Ol_budget.steps ?expected_contract:pin ~artifact:file ~certificate () with
    | Ok v -> print_string (A.report v)
    | Error e -> Printf.eprintf "ol verify: %s\n%!" e; exit 1
  with Failure e -> Printf.eprintf "ol verify: %s\n%!" e; exit 1
