(* Independently checked artifact certificates. A certificate is UNTRUSTED
   evidence, never a signature, a cached true, or authority to grant effects.
   The verifier has no dependency on the source compiler or Wasmtime. *)
module C = Compiler_check_core
module S = Cert_codec
open Olart

type claims = {
  program : C.prog;
  initial : C.db;
  properties : C.props;
  next_properties : C.props;
  input_keys : (C.rel * int list) list;
  state_keys : (C.rel * int list) list;
  derived_keys : (C.rel * int list) list;
  answers : ((C.rel * int) * (C.rel * int) list) list;
  lives : C.live list;
}

type limits = Sandbox_budget.limits = { in_facts : int; st_facts : int; vsize : int; int_max : int }

(* A sandbox budget is a CLAIM the verifier recomputes; like every other part
   of a certificate it is untrusted evidence. [caps] are the program's state
   limits ([limit r n.]): the bound assumes them, so a host must enforce them
   on every commit. [memory] is a requested ceiling for the instance's linear
   memory in bytes; a host enforces it, the verifier only bounds it. *)
type budget = {
  limits : limits;
  caps : (C.rel * int) list;
  tick_cost : Big_int_Z.big_int;
  memory : int;
}

(* What the verifying party admits: its own limits, never the upload's. *)
type policy = { p_limits : limits; tick_limit : Big_int_Z.big_int; memory_limit : int }

type verified = {
  claims : claims;
  budget : budget option;
  carried : bool;
  codec : C.gcodec option;
  bytes : string;
  digest : string;
  contract : string;
  inputs : C.rel list;
  outputs : C.rel list;
  states : C.rel list;
}

exception Rejected of string
let reject msg = raise (Rejected msg)
let require cond msg = if not cond then reject msg
let hash s = Digestif.SHA256.(to_hex (digest_string s))
let identity = Artifact_identity.value
let max_artifact_bytes = 64 * 1024 * 1024

let claims_sx c = L [
  S.prog_sx c.program; S.seq fact_sx c.initial;
  S.seq prop_sx c.properties; S.seq prop_sx c.next_properties;
  S.keys_sx c.input_keys; S.keys_sx c.state_keys; S.keys_sx c.derived_keys;
  S.answers_sx c.answers; S.seq S.live_sx c.lives ]

let sx_claims = function
  | L [p; init; props; next; ik; sk; dk; ans; lives] -> {
      program = S.sx_prog p; initial = S.list S.sx_fact init;
      properties = S.list S.sx_prop props; next_properties = S.list S.sx_prop next;
      input_keys = S.sx_keys ik; state_keys = S.sx_keys sk;
      derived_keys = S.sx_keys dk; answers = S.sx_answers ans; lives = S.list S.sx_live lives }
  | _ -> S.fail "expected certificate claims"

let page = 65536
let max_memory = 4 * 1024 * 1024 * 1024
let big = function
  | A s when String.length s > 0 && String.length s <= 40 && String.for_all (fun c -> c >= '0' && c <= '9') s
             && (String.length s = 1 || s.[0] <> '0') -> Big_int_Z.big_int_of_string s
  | _ -> S.fail "expected a canonical nonnegative integer"
let small x = let z = big x in
  if Big_int_Z.is_int_big_int z then Big_int_Z.int_of_big_int z else S.fail "certificate integer limit"
let big_sx z = A (Big_int_Z.string_of_big_int z)
let int_sx n = A (string_of_int n)
let caps_sx caps = S.seq (S.tup name int_sx) caps
let budget_sx = function
  | None -> A "unbudgeted"
  | Some b -> L [A "sandbox-http-1";
      L [int_sx b.limits.in_facts; int_sx b.limits.st_facts; int_sx b.limits.vsize; int_sx b.limits.int_max];
      caps_sx b.caps; big_sx b.tick_cost; int_sx b.memory]
let sx_budget = function
  | A "unbudgeted" -> None
  | L [A "sandbox-http-1"; L [i; s; v; m]; caps; w; memory] ->
      let caps = S.list (S.pair sx_name small) caps in
      require (List.length caps <= 4096) "too many state limits";
      Some { limits = { in_facts = small i; st_facts = small s; vsize = small v; int_max = small m };
             caps; tick_cost = big w; memory = small memory }
  | _ -> S.fail "expected a sandbox budget"

let profile_name ~carried =
  if carried then Cert_profile.profile_carried else Cert_profile.profile

(* This digest is the pin for an approved program AND its complete contract.
   The state limits a budget assumes are part of that contract; the limits
   profile, tick cost and memory are compared separately, by value. *)
let contract_hash ?(carried = false) ?budget c = hash (to_string (L ([S identity; A (profile_name ~carried); claims_sx c]
  @ match budget with None -> [] | Some b -> [A "caps"; caps_sx (List.sort compare b.caps)])))

let read_bounded path limit =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
    let n = in_channel_length ic in
    require (n <= limit) "file exceeds certificate admission size limit";
    let bytes = really_input_string ic n in
    (match input_char ic with _ -> reject "file changed while reading" | exception End_of_file -> ());
    bytes)

let role p r = C.role_of p.C.decls r
let keys_valid p allowed keys =
  List.for_all (fun (r, ks) ->
    match role p r, C.cols p.C.decls r with
    | Some ro, Some cols -> List.mem ro allowed &&
        List.length ks = List.length (List.sort_uniq compare ks) &&
        List.for_all (fun k -> k >= 0 && k < List.length cols) ks
    | _ -> false) keys

let check_claims c =
  let p = c.program in
  require (List.length p.C.decls <= 4096 && List.length p.C.strata <= 4096 &&
    List.fold_left (fun n rs -> n + List.length rs) (List.length p.C.next_rules) p.C.strata <= 20_000)
    "program exceeds certificate structural limits";
  require (C.wf_prog p) "core program is not well formed";
  require (C.prog_bounded p) "core program has an unbounded expression";
  require (List.for_all (C.prop_wf p.C.decls) c.properties)
    "ill-formed property claim";
  require (List.for_all (C.next_wf p.C.decls) c.next_properties)
    "ill-formed next-property claim";
  (* Every assumption must be an input premise checked by [inputs_ok] or an
     inductive program property checked below. No cache oracle is consulted. *)
  require (List.for_all (fun (r, pr) ->
    role p r <> Some C.Input || C.pf_pure pr.C.pbody) c.properties)
    "input premises must be executable pure predicates";
  require (keys_valid p [C.Input] c.input_keys) "invalid input key premise";
  require (keys_valid p [C.State] c.state_keys) "invalid state key claim";
  require (keys_valid p [C.Derived; C.Output] c.derived_keys) "invalid derived key claim";
  require (C.db_okb p.C.decls c.initial &&
    List.for_all (fun (r, _) -> role p r = Some C.State) c.initial)
    "initial state is not a well-typed state database";
  require (C.inv_check c.properties c.initial c.initial) "initial state violates a property";
  require (List.for_all (fun (r,ks) -> C.key_check c.initial r ks) c.state_keys)
    "initial state violates a key";
  require (C.props_ok p c.properties) "property certificate rejected";
  require (C.next_ok p c.properties c.next_properties) "next-property certificate rejected";
  require (C.derived_keys_ok p c.properties (c.input_keys @ c.state_keys) c.derived_keys)
    "derived-key certificate rejected";
  require (C.state_keys_ok p c.properties (c.input_keys @ c.state_keys @ c.derived_keys) c.state_keys)
    "state-key certificate rejected";
  require (C.answers_ok p c.properties c.answers) "answers certificate rejected";
  require (List.for_all (C.live_ok p.C.decls c.properties p) c.lives)
    "liveness certificate rejected"

let protect f =
  try Ok (f ()) with
  | Rejected e | Bad e | Failure e | Sys_error e -> Error e
  | Invalid_argument _ -> Error "malformed certificate value"
  | End_of_file -> Error "truncated artifact or certificate file"
  | Stack_overflow -> Error "certificate recursion limit"
  | Out_of_memory -> Error "certificate memory limit"

let with_budget steps f =
  require (steps > 0 && steps <= 10_000_000) "verification budget must be 1..10000000";
  let old = !Ol_budget.steps in
  Ol_budget.steps := steps;
  Fun.protect ~finally:(fun () -> Ol_budget.steps := old) f

let evidence_sx ps = S.seq (S.tup S.num (S.seq S.num)) ps
let sx_evidence x =
  let ps = S.list (S.pair S.nat (S.list S.nat)) x in
  require (List.length ps <= 20_000) "too many refutation queries";
  let seen = Hashtbl.create (List.length ps) in
  List.iter (fun (k, tokens) ->
    require (not (Hashtbl.mem seen k)) "duplicate refutation query";
    Hashtbl.add seen k ();
    require (List.for_all (fun t -> t <= 10) tokens) "invalid refutation tag";
    match C.read_refutation 4096 tokens with
    | Some (_, []) -> () | _ -> reject "malformed refutation tree") ps;
  ps

let check_evidence steps c evidence = with_budget steps (fun () ->
  let count = List.fold_left (fun n (_, p) -> n + List.length p) 0 evidence in
  require (count <= steps) "refutation evidence exceeds verification budget";
  Ol_proof_hints.check evidence (fun () -> check_claims c))

(* The budget is recomputed, never believed: the cost analysis is the same
   deterministic extracted computation the sandbox host runs at admission
   (Olart.Sandbox_budget.prepare), over the certificate's own checked program,
   properties and state keys. Run after [check_claims]: it needs a well-formed
   program whose properties were proved. It is not free; callers keep the
   outer deadline and memory limit that the rest of verification needs. *)
let check_budget c b =
  let p = c.program in
  require (b.limits.in_facts > 0 && b.limits.st_facts > 0 && b.limits.vsize > 0 && b.limits.int_max > 0)
    "invalid sandbox limits";
  require (List.for_all (fun (r, n) -> role p r = Some C.State && n >= 0) b.caps &&
           List.length (List.sort_uniq compare (List.map fst b.caps)) = List.length b.caps)
    "invalid state limit claim";
  require (b.memory > 0 && b.memory mod page = 0 && b.memory <= max_memory)
    "sandbox memory claim must be whole 64 KiB pages, at most 4 GiB";
  Option.iter reject (Sandbox_budget.http_profile_error p);
  match Sandbox_budget.prepare ~prog:p ~props:c.properties ~state_keys:c.state_keys ~caps:b.caps b.limits with
  | Error e -> reject ("sandbox budget rejected: " ^ e)
  | Ok plan ->
      require (Big_int_Z.le_big_int plan.Sandbox_budget.w b.tick_cost)
        "claimed tick cost is below the checked bound";
      require (C.state_okb plan.cp plan.keys plan.lims plan.caps plan.sg c.initial)
        "initial state exceeds the sandbox quota";
      plan

let check_policy policy budget =
  match policy, budget with
  | None, _ -> ()
  | Some _, None -> reject "certificate carries no sandbox budget"
  | Some pol, Some b ->
      require (b.limits = pol.p_limits) "sandbox limits differ from the admission profile";
      require (Big_int_Z.le_big_int b.tick_cost pol.tick_limit) "claimed tick cost exceeds the admission tick limit";
      require (b.memory <= pol.memory_limit) "claimed memory exceeds the admission memory limit"

(* The exact bound for [c] under [limits]: what an issuer claims. *)
let budget_of c ~limits ~caps ~memory = protect (fun () ->
  let draft = { limits; caps; tick_cost = Big_int_Z.zero_big_int; memory } in
  match Sandbox_budget.prepare ~prog:c.program ~props:c.properties ~state_keys:c.state_keys ~caps limits with
  | Error e -> reject ("sandbox budget rejected: " ^ e)
  | Ok plan -> { draft with tick_cost = plan.Sandbox_budget.w })

let version = "ol-artifact-certificate-5"

let verify ?(steps = 1_000_000) ?expected_contract ?policy ~artifact ~certificate () = protect (fun () ->
  require (String.length artifact <= max_artifact_bytes) "WASM artifact exceeds 64 MiB";
  let cert = S.parse certificate in
  let carried, c, digest, evidence, translation, budget = match cert with
    | L [A v; S id; A profile; S digest; claims; evidence; translation; budget] when v = version ->
        require (id = identity) "certificate checker/backend identity mismatch";
        let carried =
          if profile = Cert_profile.profile then false
          else if profile = Cert_profile.profile_carried then true
          else reject "unsupported certificate backend profile"
        in
        (carried, sx_claims claims, digest, sx_evidence evidence, translation, sx_budget budget)
    | _ -> reject "unsupported or malformed artifact certificate"
  in
  require (String.length digest = 64 && digest = hash artifact) "WASM artifact hash mismatch";
  let contract = contract_hash ~carried ?budget c in
  Option.iter (fun wanted -> require (wanted = contract) "approved program/contract mismatch") expected_contract;
  (* Cheap refusals first: the verifier's own limits are not the upload's. *)
  check_policy policy budget;
  check_evidence steps c evidence;
  let inputs, outputs, states, codec =
    if carried then
      let k = Compiler_certificate.verify_carried ~steps ~program:c.program ~artifact translation in
      k.C.gk_rels, k.C.gk_outs, k.C.gk_states, Some k
    else
      let ins, outs = Compiler_certificate.verify ~steps ~program:c.program ~artifact translation in
      ins, outs, [], None
  in
  Option.iter (fun b -> ignore (check_budget c b)) budget;
  { claims = c; budget; carried; codec; bytes = artifact; digest; contract; inputs; outputs; states })

let issue ?(carried = false) ?(steps = 1_000_000) ?budget c = protect (fun () ->
  (* Typed construction still passes through the upload decoder, including its
     bounds, so the producer cannot issue a certificate this verifier cannot read. *)
  let (), evidence = with_budget steps (fun () -> Ol_proof_hints.collect (fun () -> check_claims c)) in
  let artifact, translation =
    if carried then Compiler_prover.issue_carried c.program
    else Compiler_prover.issue c.program
  in
  let certificate = to_string (L [A version; S identity;
    A (profile_name ~carried); S (hash artifact); claims_sx c; evidence_sx evidence; translation;
    budget_sx budget]) ^ "\n" in
  match verify ~steps ~artifact ~certificate () with
  | Error e -> reject e | Ok checked -> (checked, certificate))

let verify_files ?steps ?expected_contract ?policy ~artifact ~certificate () =
  match protect (fun () -> read_bounded artifact max_artifact_bytes,
                           read_bounded certificate S.max_bytes) with
  | Error e -> Error e
  | Ok (artifact, certificate) -> verify ?steps ?expected_contract ?policy ~artifact ~certificate ()

let artifact v = v.bytes
let artifact_hash v = v.digest
let program_hash v = v.contract
let program v = v.claims.program
let initial v = v.claims.initial
let input_relations v = v.inputs
let output_relations v = v.outputs
let state_relations v = v.states
let is_carried v = v.carried
let carried_codec v = v.codec
let claims v = v.claims
let budget v = v.budget

(* The host must satisfy these premises on EVERY invocation. A proof about
   constrained inputs is not authority to drop those constraints at runtime. *)
let state_ok v facts =
  let c = v.claims in
  C.db_okb c.program.C.decls facts &&
  List.for_all (fun (r,_) -> role c.program r = Some C.State) facts &&
  C.inv_check c.properties facts facts &&
  List.for_all (fun (r,ks) -> C.key_check facts r ks) c.state_keys

let inputs_ok v facts =
  let c = v.claims in
  C.db_okb c.program.C.decls facts &&
  List.for_all (fun (r,_) -> role c.program r = Some C.Input) facts &&
  C.inv_check c.properties facts facts &&
  List.for_all (fun (r,ks) -> C.key_check facts r ks) c.input_keys

let write_atomic path bytes =
  let tmp = Filename.temp_file ~temp_dir:(Filename.dirname path) ".ol-cert-" ".tmp" in
  Fun.protect ~finally:(fun () -> if Sys.file_exists tmp then Sys.remove tmp) (fun () ->
    let oc = open_out_bin tmp in
    Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () -> output_string oc bytes; flush oc);
    Unix.rename tmp path)

let write ~path (v, certificate) =
  (* A crash between the two atomic replacements fails closed: the old
     certificate cannot validate the new artifact unless the bytes agree. *)
  write_atomic path v.bytes;
  write_atomic (path ^ ".olcert") certificate

let budget_report = function
  | None -> "no sandbox budget: resource admission is entirely separate
"
  | Some b -> Printf.sprintf
      "sandbox budget checked: tick cost at most %s reference steps; memory %d bytes; for %d input facts, %d state facts, values of size %d, integers of at most %d; %d state limits
HTTP-only profile; the host must still enforce these limits on every input and commit
"
      (Big_int_Z.string_of_big_int b.tick_cost) b.memory b.limits.in_facts b.limits.st_facts b.limits.vsize
      b.limits.int_max (List.length b.caps)

let report v = (fun main -> main ^ budget_report v.budget) @@ Printf.sprintf
  "verified WASM artifact %s\nprogram/contract %s\n%d properties, %d next properties, %d keys, %d answers, %d liveness certificates\n%s\ninput premises: %d properties, %d keys; enforce them on every call\nprofile %s; fuel %d; host effects and resource admission are separate\n"
  v.digest v.contract (List.length v.claims.properties) (List.length v.claims.next_properties)
  (List.length v.claims.state_keys + List.length v.claims.derived_keys)
  (List.length v.claims.answers) (List.length v.claims.lives)
  (if v.carried then
     "refutation and carried compiler equations checked; complete cross-tick WASM bytes (load/step/dump/reclaim) matched"
   else
     "refutation and compiler equations checked; complete WASM bytes matched")
  (List.length (List.filter (fun (r,_) -> role v.claims.program r = Some C.Input) v.claims.properties))
  (List.length v.claims.input_keys) (profile_name ~carried:v.carried) Cert_profile.fuel
