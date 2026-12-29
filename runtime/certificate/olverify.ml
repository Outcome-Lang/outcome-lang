(* Deliberately links neither ollang nor Wasmtime: verification cannot parse
   source, load a native cache, resolve imports or execute the submitted WASM. *)
module A = Artifact_certificate
let die e = prerr_endline ("ol verify: " ^ e); exit 1
let mib = 1024 * 1024

let parse_pos_big name s =
  if s <> "" && String.length s <= 40 && String.for_all (fun c -> c >= '0' && c <= '9') s then
    let z = Big_int_Z.big_int_of_string s in
    if Big_int_Z.sign_big_int z > 0 then z else die (name ^ " takes a positive integer")
  else die (name ^ " takes a positive integer")

let parse_secret_grant s =
  match String.index_opt s '=' with
  | Some i when i > 0 && i + 1 < String.length s ->
      (String.sub s 0 i, String.lowercase_ascii (String.sub s (i + 1) (String.length s - i - 1)))
  | _ -> die "--allow-secret takes NAME=HOST"

let () =
  let cert = ref None and pin = ref None and file = ref None in
  let steps = ref 1_000_000 and seconds = ref 30. in
  (* --sandbox: also require a sandbox budget for THIS verifier's limits (the
     defaults are ol run --sandbox's). The certificate's own limits are a claim. *)
  let sandbox = ref false and show_contract = ref false in
  let in_facts = ref 256 and st_facts = ref 10_000 and vsize = ref 65_536 and int_max = ref max_int in
  let tick_limit = ref 1_000_000_000_000 and memory_limit = ref 128 in
  let wasm_instr_limit = ref None in
  let allowed_egress = ref [] and allowed_secrets = ref [] in
  Arg.parse [
    "--version", Arg.Unit (fun () -> Printf.printf "olverify %s\n" Olart.version; exit 0), " print version and exit";
    "-V", Arg.Unit (fun () -> Printf.printf "olverify %s\n" Olart.version; exit 0), " print version and exit";
    "--cert", Arg.String (fun s -> cert := Some s), "FILE certificate (default ARTIFACT.olcert)";
    "--expect-contract", Arg.String (fun s -> pin := Some s), "SHA256 approved program and contract";
    "--show-contract", Arg.Set show_contract, " print what was verified and the premises it rests on";
    "--check-budget", Arg.Set_int steps, "N verifier-owned proof step budget";
    "--timeout", Arg.Set_float seconds, "SECONDS wall-clock verification limit (default 30)";
    "--sandbox", Arg.Set sandbox, " require a sandbox budget that fits the limits below";
    "--input-facts", Arg.Set_int in_facts, "N facts a request makes (default 256)";
    "--state-facts", Arg.Set_int st_facts, "N the state's quota (default 10000)";
    "--value-size", Arg.Set_int vsize, "N the largest value (default 65536)";
    "--int-max", Arg.Set_int int_max, "N the largest integer (default the largest native integer)";
    "--tick-limit", Arg.Set_int tick_limit, "N the largest tick bound admitted (default 10^12)";
    "--memory-limit-mib", Arg.Set_int memory_limit, "N the largest memory ceiling admitted (default 128)";
    "--wasm-instr-limit", Arg.String (fun s -> wasm_instr_limit := Some (parse_pos_big "--wasm-instr-limit" s)),
      "N cap on checked Wasm instruction budget per tick";
    "--allow-egress", Arg.String (fun h -> allowed_egress := String.lowercase_ascii h :: !allowed_egress),
      "HOST permit certified egress to host[:port] under --sandbox (repeatable)";
    "--allow-secret", Arg.String (fun s -> allowed_secrets := parse_secret_grant s :: !allowed_secrets),
      "NAME=HOST permit secret NAME to host[:port] under --sandbox (repeatable)";
    "--secret", Arg.String (fun s -> allowed_secrets := parse_secret_grant s :: !allowed_secrets),
      "NAME=HOST alias for --allow-secret";
  ] (fun f -> match !file with None -> file := Some f | Some _ -> die "expected exactly one WASM artifact")
    "olverify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] [--show-contract] [--timeout SECONDS] [--sandbox LIMITS]";
  let artifact = match !file with Some f -> f | None -> die "missing WASM artifact" in
  if not (Float.is_finite !seconds) || !seconds <= 0. || !seconds > 300. then die "timeout must be greater than 0 and at most 300 seconds";
  if List.exists (fun n -> n <= 0) [!in_facts; !st_facts; !vsize; !int_max; !tick_limit] then die "sandbox limits are positive numbers";
  if !memory_limit < 1 || !memory_limit > 128 then die "--memory-limit-mib takes 1 to 128";
  let policy =
    if not !sandbox then None
    else Some { A.p_limits = { A.in_facts = !in_facts; st_facts = !st_facts; vsize = !vsize; int_max = !int_max };
                tick_limit = Big_int_Z.big_int_of_int !tick_limit; memory_limit = !memory_limit * mib;
                wasm_instr_limit = !wasm_instr_limit;
                allowed_egress = List.rev !allowed_egress;
                allowed_secrets = List.rev !allowed_secrets } in
  (try Deadline.start ~seconds:!seconds "ol verify: verification deadline exceeded" with Failure e -> die e);
  let certificate = Option.value ~default:(artifact ^ ".olcert") !cert in
  match A.verify_files ~steps:!steps ?expected_contract:!pin ?policy ~artifact ~certificate () with
  | Error e -> die e
  | Ok v ->
      print_string (A.report v);
      if !show_contract then print_string (Contract_text.show (module Coreshow) v);
      print_string (Contract_text.warnings v);
      if !sandbox then
        Option.iter (fun (b : A.budget) ->
          let cost = Big_int_Z.string_of_big_int b.A.tick_cost
          and memory = (b.A.memory + mib - 1) / mib in
          Printf.printf "deployment claim: contract=%s tick_cost=%s memory_mib=%d claim=%s:%s:%d\n" (A.program_hash v)
            cost memory (A.program_hash v) cost memory) (A.budget v)
