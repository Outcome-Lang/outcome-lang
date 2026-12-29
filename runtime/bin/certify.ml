(* Keep source compilation out of the verifier. This adapter only gathers the
   compiler's proposed claims; Artifact_certificate checks them independently.

   With --sandbox it also gathers the sandbox budget (the limits given on the
   command line, the program's state limits, the tick bound, Wasm peak linear
   memory, Wasm instruction budget, and a memory ceiling) and refuses what the
   HTTP instance host would refuse at wake, so one client command answers
   "would this be admitted?". The platform never believes the answer:
   [admission] recomputes all of it from the source. *)
open Olc [@@warning "-33"]
module C = Oc_core
module A = Artifact_certificate

let egress_of_net (n : Elab.net_info) : A.egress_decl =
  let header (name, parts) =
    { A.eh_name = name;
      eh_parts = List.map (function Ast.NLit s -> (s, false) | Ast.NSecret k -> (k, true)) parts }
  in
  { A.eg_rel = n.Elab.net_name; eg_method = n.Elab.net_method; eg_url = n.Elab.net_url;
    eg_headers = List.map header n.Elab.net_headers; eg_stream = n.Elab.net_stream }

let flow_of_vf (vf : Egress.verified_flow) : A.flow_claim =
  { A.fl_sink = vf.Egress.vf_sink; fl_cols = vf.Egress.vf_cols; fl_lits = vf.Egress.vf_lits;
    fl_keys = vf.Egress.vf_keys; fl_parts = vf.Egress.vf_parts; fl_rows = vf.Egress.vf_rows;
    fl_colsrc = vf.Egress.vf_colsrc; fl_labeling = vf.Egress.vf_labeling }

let claims (p : Elab.program) : A.claims =
  if p.Elab.keys <> [] || p.Elab.answers <> [] then
    failwith "artifact certificates require every declared outcome to be proved";
  let cs = p.Elab.core_spec in
  let state_keys, derived_keys = List.partition
    (fun (r,_) -> C.role_of p.Elab.prog.C.decls r = Some C.State) cs.Elab.cs_keys in
  { A.program = p.Elab.prog; initial = p.Elab.init;
    properties = p.Elab.props; next_properties = List.map snd cs.Elab.cs_next;
    input_keys = cs.Elab.cs_input_keys; state_keys; derived_keys;
    answers = cs.Elab.cs_answers; lives = List.map snd cs.Elab.cs_lives;
    flows = List.map flow_of_vf cs.Elab.cs_flows;
    egress = List.map egress_of_net p.Elab.nets }

let mib = 1024 * 1024
let rec flag name = function k :: v :: _ when k = name -> Some v | _ :: r -> flag name r | [] -> None
let rec flags name = function k :: v :: r when k = name -> v :: flags name r | _ :: r -> flags name r | [] -> []

let parse_secret_grant s =
  match String.index_opt s '=' with
  | Some i when i > 0 && i + 1 < String.length s ->
      (String.sub s 0 i, String.lowercase_ascii (String.sub s (i + 1) (String.length s - i - 1)))
  | _ -> failwith "--allow-secret / --secret takes NAME=HOST"

let allowed_egress_of args = List.map String.lowercase_ascii (flags "--allow-egress" args)
let allowed_secrets_of args =
  List.map parse_secret_grant (flags "--allow-secret" args @ flags "--secret" args)

let limits () : A.limits =
  match !Server.sandbox_limits with
  | Some l -> { A.in_facts = l.Server.in_facts; st_facts = l.st_facts; vsize = l.vsize; int_max = l.int_max }
  | None -> failwith "no sandbox limits"

(* a memory ceiling in MiB, 1..128: the host cap is not raised by a claim *)
let memory_arg name args =
  match flag name args with
  | None -> Girwasm.sandbox_memory_cap
  | Some n -> (
      match int_of_string_opt n with
      | Some m when m >= 1 && m * mib <= Girwasm.sandbox_memory_cap -> m * mib
      | _ -> failwith (Printf.sprintf "%s takes a whole number of MiB from 1 to %d" name (Girwasm.sandbox_memory_cap / mib)))

let big_arg name s =
  if s <> "" && String.length s <= 40 && String.for_all (fun c -> c >= '0' && c <= '9') s
  then Big_int_Z.big_int_of_string s
  else failwith (name ^ " takes a nonnegative whole number")

let extra_egress_outputs (p : Elab.program) =
  List.concat_map (fun (n : Elab.net_info) ->
    n.Elab.net_name :: match n.Elab.net_stream with Some _ -> [n.Elab.net_name ^ "_stop"] | None -> []) p.Elab.nets

(* What Instance.create and the instance host refuse when a deployment wakes.
   Refusing it here makes admission, and a client's check before upload, say
   no instead of admitting a program that can never start. When [allowed_egress]
   explicitly permits every declared [to net] host (and [allowed_secrets]
   permits every declared header secret), certified outbound [to net] relations
   are accepted. *)
let instance_profile ?(allowed_egress = []) ?(allowed_secrets = []) (p : Elab.program) =
  let non_net_externs = List.filter (fun (n, _) -> n <> "%net") p.Elab.externs in
  if non_net_externs <> [] || p.Elab.widgets <> [] || p.Elab.contracts <> [] || p.Elab.client_file <> None then
    failwith "native effects, port contracts and browser connections are outside the HTTP sandbox profile";
  List.iter (fun (n : Elab.net_info) ->
    let host = Elab.url_host n.Elab.net_url in
    if not (List.mem host allowed_egress) then
      failwith (Printf.sprintf "network egress to %s is outside the HTTP sandbox profile (pass --allow-egress %s to certify it)" host host);
    List.iter (fun (_, parts) ->
      List.iter (function
        | Ast.NLit _ -> ()
        | Ast.NSecret k ->
            if not (List.mem (k, host) allowed_secrets) then
              failwith (Printf.sprintf "secret %s for %s is not granted (pass --allow-secret %s=%s)" k host k host))
        parts) n.Elab.net_headers) p.Elab.nets;
  if p.Elab.keys <> [] || p.Elab.answers <> [] || p.Elab.div_report <> [] then
    failwith "a sandboxed program must pass --strict (every outcome proved, no division that may be by 0)";
  Option.iter failwith (Olart.Sandbox_budget.http_profile_error ~extra_outputs:(extra_egress_outputs p) p.Elab.prog)

let caps (p : Elab.program) = List.sort compare p.Elab.caps

let show_budget (b : A.budget) contract =
  (* one line a client can copy into its deployment request; claim= is the
     three values as the single token a platform form field takes *)
  let cost = Big_int_Z.string_of_big_int b.A.tick_cost
  and memory = (b.A.memory + mib - 1) / mib in
  Printf.printf "deployment claim: contract=%s tick_cost=%s memory_mib=%d claim=%s:%s:%d\n%!" contract cost memory
    contract cost memory

let build ~file ~out ~args p =
  let path = Option.value ~default:(Filename.remove_extension file ^ ".wasm") out in
  try
    let c = claims p in
    let budget =
      if not !Elab.sandbox then None
      else begin
        let allowed_egress = allowed_egress_of args in
        let allowed_secrets = allowed_secrets_of args in
        instance_profile ~allowed_egress ~allowed_secrets p;
        Server.check_platform p;
        let memory = memory_arg "--memory-mib" args in
        match A.budget_of c ~limits:(limits ()) ~caps:(caps p) ~memory with
        | Error e -> failwith e
        | Ok b ->
            if Big_int_Z.gt_big_int b.A.tick_cost (Big_int_Z.big_int_of_int !Server.tick_limit) then
              failwith (Printf.sprintf "sandbox budget rejected: tick cost %s is more than the tick limit %d"
                (Big_int_Z.string_of_big_int b.A.tick_cost) !Server.tick_limit);
            (match !Server.wasm_instr_limit with
             | Some lim when Big_int_Z.gt_big_int b.A.wasm_instrs lim ->
                 failwith (Printf.sprintf "sandbox budget rejected: Wasm instruction budget %s is more than --wasm-instr-limit %s"
                   (Big_int_Z.string_of_big_int b.A.wasm_instrs) (Big_int_Z.string_of_big_int lim))
             | _ -> ());
            if not Wasmrt.available then
              print_endline "note: this build has no Wasmtime, so runtime instantiation was not tested here";
            Some b
      end
    in
    match A.issue ~steps:!Ol_budget.steps ?budget c with
    | Error e -> Printf.eprintf "ol gen wasm: certificate refused: %s\n%!" e; exit 1
    | Ok ((v, _) as result) ->
        (match budget with
         | Some b when Wasmrt.available ->
             (match Girwasm.register_certified ~sandbox:true ~max_memory:b.A.memory ~bytes:(A.artifact v) ~k:(A.codec v) p.Elab.prog with
              | Ok () -> ()
              | Error e -> failwith ("the sandbox host cannot run this certified module within the claimed memory: " ^ e))
         | _ -> ());
        A.write ~path result;
        Printf.printf "wrote %s (%d bytes) and %s.olcert\n%s%s%!" path (String.length (A.artifact v)) path (A.report v)
          (Contract_text.warnings v);
        Option.iter (fun b -> show_budget b (A.program_hash v)) (A.budget v)
  with Failure e | Sys_error e | Invalid_argument e -> Printf.eprintf "ol gen wasm: %s\n%!" e; exit 1
     | Ast.Error (pos, msg) -> Printf.eprintf "%s: %s\n%!" (Ast.where file pos) (Ast.readable msg); exit 1

(* Verify a carried cross-tick certificate and register its exact certified
   Wasm bytes directly into Wasmtime for `ol run FILE --cert ARTIFACT.wasm`. *)
let load_certified ~file ~artifact_path ?(args = []) ?max_memory (p : Elab.program) =
  let cert_path = artifact_path ^ ".olcert" in
  let c = claims p in
  let expected_contract =
    let budget =
      if !Elab.sandbox then
        Some { A.limits = limits (); caps = caps p; tick_cost = Big_int_Z.zero_big_int;
               wasm_peak_bytes = Big_int_Z.zero_big_int; wasm_instrs = Big_int_Z.zero_big_int; memory = 0 }
      else None
    in
    Some (A.contract_hash ?budget c)
  in
  let policy =
    if not !Elab.sandbox then None
    else
      let memory_limit = Option.value ~default:Girwasm.sandbox_memory_cap max_memory in
      Some { A.p_limits = limits (); tick_limit = Big_int_Z.big_int_of_int !Server.tick_limit; memory_limit;
             wasm_instr_limit = !Server.wasm_instr_limit;
             allowed_egress = allowed_egress_of args;
             allowed_secrets = allowed_secrets_of args }
  in
  match A.verify_files ~steps:!Ol_budget.steps ?expected_contract ?policy ~artifact:artifact_path ~certificate:cert_path () with
  | Error e ->
      Printf.eprintf "%s: certified artifact %s refused: %s\n%!" file artifact_path e;
      exit 2
  | Ok v ->
      if A.program v <> p.Elab.prog then begin
        Printf.eprintf "%s: certified artifact %s is for a different program\n%!" file artifact_path;
        exit 2
      end;
      let k = A.codec v in
      let mem = match A.budget v, max_memory with
        | Some b, Some m -> Some (min b.A.memory m)
        | Some b, None -> Some b.A.memory
        | None, m -> m
      in
      (match Girwasm.register_certified ~sandbox:!Elab.sandbox ?max_memory:mem ~bytes:(A.artifact v) ~k p.Elab.prog with
       | Ok () ->
           Server.certified_mode := true;
           Server.fuel_override := Some Cert_profile.fuel;
           Printf.printf "certified Wasm-only: verified %s (%s) and loaded exact cross-tick bytes into Wasmtime\n%!"
             artifact_path (String.sub (A.artifact_hash v) 0 16)
       | Error e ->
           Printf.eprintf "%s: could not instantiate certified Wasm %s: %s\n%!" file artifact_path e;
           exit 2)

(* ol check --sandbox --strict --emit-admitted: the operator's own admission.
   Everything is computed here from the freshly compiled source. A client's
   claim (--expect-contract, --claim-tick-cost, --memory-mib) can only
   make admission fail or lower the memory ceiling; it is never evidence. *)
let admission ~profile ~file ~args ~compile (p : Elab.program) =
  try
    if profile then instance_profile ~allowed_egress:(allowed_egress_of args) ~allowed_secrets:(allowed_secrets_of args) p;
    Server.check_platform p;
    let memory = memory_arg "--memory-mib" args in
    (* The host's Wasm compile is the build's memory peak. Run it before the
       cost plan and the contract's serialization exist, so they are not live
       across it: a builder holding both was killed at its 512 MB limit. *)
    compile memory;
    Gc.compact ();
    let bounds = Server.prepare_sandbox p (Option.get !Server.sandbox_limits) !Server.tick_limit in
    let wasm_peak_bytes, wasm_instrs, plan_opt =
      match Olart.Sandbox_budget.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
              ~state_keys:(List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys @ Server.state_keys p)
              ~caps:(Server.caps_of p)
              { Olart.Sandbox_budget.in_facts = (limits ()).in_facts; st_facts = (limits ()).st_facts;
                vsize = (limits ()).vsize; int_max = (limits ()).int_max } with
      | Ok plan -> (plan.Olart.Sandbox_budget.wasm_peak_bytes, plan.Olart.Sandbox_budget.wasm_instrs, Some plan)
      | Error _ -> (Big_int_Z.zero_big_int, Big_int_Z.zero_big_int, None)
    in
    let budget = { A.limits = limits (); caps = caps p; tick_cost = bounds.Server.sb_w;
                   wasm_peak_bytes; wasm_instrs; memory } in
    let contract = A.contract_hash ~budget (claims p) in
    (match flag "--expect-contract" args with
     | Some wanted when wanted <> contract ->
         failwith (Printf.sprintf
           "certificate mismatch: this source compiles to program/contract %s, not the claimed %s (the certificate was issued for other source, another compiler revision, or other state limits)"
           contract wanted)
     | _ -> ());
    (match flag "--claim-tick-cost" args with
     | Some s ->
         let claimed = big_arg "--claim-tick-cost" s in
         if Big_int_Z.gt_big_int bounds.Server.sb_w claimed then
           failwith (Printf.sprintf "certificate mismatch: the admitted tick bound is %s, more than the claimed %s"
             (Big_int_Z.string_of_big_int bounds.Server.sb_w) s)
     | None -> ());
    Printf.printf "admission contract: %s\nadmission budget: tick cost at most %s reference steps (limit %d); memory ceiling %d MiB\n%!"
      contract (Big_int_Z.string_of_big_int bounds.Server.sb_w) !Server.tick_limit (memory / mib);
    Option.iter (fun plan ->
      Printf.printf "admission wasm bounds (GirWasmBound): peak linear memory %s (%s x 64 KiB pages); instruction budget %s / tick\n%!"
        (Server.fmt_bytes plan.Olart.Sandbox_budget.wasm_peak_bytes)
        (Big_int_Z.string_of_big_int plan.Olart.Sandbox_budget.wasm_pages)
        (Big_int_Z.string_of_big_int plan.Olart.Sandbox_budget.wasm_instrs)) plan_opt;
    show_budget budget contract;
    (bounds, memory, contract)
  with Failure e | Invalid_argument e -> Printf.eprintf "%s: sandbox admission refused: %s\n%!" file e; exit 1
     | Ast.Error (pos, msg) -> Printf.eprintf "%s: %s\n%!" (Ast.where file pos) (Ast.readable msg); exit 1

let usage = "usage: ol verify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] [--show-contract] [--check-budget N] [--timeout SECONDS] [--sandbox [--input-facts N] [--state-facts N] [--value-size N] [--int-max N] [--tick-limit N] [--memory-limit-mib N] [--wasm-instr-limit N] [--allow-egress HOST] [--allow-secret NAME=HOST]]"

let verify file args =
  let rec options cert pin timeout sandbox egress secrets = function
    | [] -> cert, pin, timeout, sandbox, List.rev egress, List.rev secrets
    | "--cert" :: f :: xs -> options f pin timeout sandbox egress secrets xs
    | "--expect-contract" :: h :: xs -> options cert (Some h) timeout sandbox egress secrets xs
    | "--timeout" :: n :: xs ->
        (match float_of_string_opt n with
         | Some x when Float.is_finite x && x > 0. && x <= 300. -> options cert pin x sandbox egress secrets xs
         | _ -> failwith "--timeout must be greater than 0 and at most 300 seconds")
    | "--show-contract" :: xs -> options cert pin timeout sandbox egress secrets xs
    | "--check-budget" :: _ :: xs -> options cert pin timeout sandbox egress secrets xs
    | "--sandbox" :: xs -> options cert pin timeout true egress secrets xs
    | "--allow-egress" :: h :: xs -> options cert pin timeout sandbox (String.lowercase_ascii h :: egress) secrets xs
    | ("--allow-secret" | "--secret") :: s :: xs ->
        options cert pin timeout sandbox egress (parse_secret_grant s :: secrets) xs
    (* the limits themselves are read by ol's own argument scan *)
    | ("--input-facts" | "--state-facts" | "--value-size" | "--int-max" | "--tick-limit" | "--memory-limit-mib" | "--wasm-instr-limit") :: _ :: xs ->
        options cert pin timeout sandbox egress secrets xs
    | _ -> failwith usage
  in
  try
    let certificate, pin, timeout, sandbox, allowed_egress, allowed_secrets = options (file ^ ".olcert") None 30. false [] [] args in
    (* The verifying party's profile, from its own command line. *)
    let policy =
      if not sandbox then None
      else Some { A.p_limits = limits (); tick_limit = Big_int_Z.big_int_of_int !Server.tick_limit;
                  memory_limit = memory_arg "--memory-limit-mib" args;
                  wasm_instr_limit = !Server.wasm_instr_limit;
                  allowed_egress; allowed_secrets } in
    Deadline.start ~seconds:timeout "ol verify: verification deadline exceeded";
    match A.verify_files ~steps:!Ol_budget.steps ?expected_contract:pin ?policy ~artifact:file ~certificate () with
    | Ok v ->
        print_string (A.report v);
        if List.mem "--show-contract" args then print_string (Contract_text.show (module Coreshow) v);
        print_string (Contract_text.warnings v);
        if sandbox then Option.iter (fun b -> show_budget b (A.program_hash v)) (A.budget v)
    | Error e -> Printf.eprintf "ol verify: %s\n%!" e; exit 1
  with Failure e -> Printf.eprintf "ol verify: %s\n%!" e; exit 1
