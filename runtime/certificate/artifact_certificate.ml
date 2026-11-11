(* Independently checked artifact certificates. A certificate is UNTRUSTED
   evidence, never a signature, a cached true, or authority to grant effects.
   The verifier has no dependency on the source compiler or Wasmtime. *)
module C = Oc_core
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

type verified = {
  claims : claims;
  bytes : string;
  digest : string;
  contract : string;
  inputs : C.rel list;
  outputs : C.rel list;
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

(* This digest is the deployer's optional pin for an approved program AND its
   complete contract. It is not a client assertion about original source. *)
let contract_hash c = hash (to_string (L [S identity; A Cert_backend.profile; claims_sx c]))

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

let verify ?(steps = 1_000_000) ?expected_contract ~artifact ~certificate () = protect (fun () ->
  require (String.length artifact <= max_artifact_bytes) "WASM artifact exceeds 64 MiB";
  let cert = S.parse certificate in
  let c, digest, evidence = match cert with
    | L [A "ol-artifact-certificate-2"; S id; A profile; S digest; claims; evidence] ->
        require (id = identity) "certificate checker/backend identity mismatch";
        require (profile = Cert_backend.profile) "unsupported certificate backend profile";
        (sx_claims claims, digest, sx_evidence evidence)
    | _ -> reject "unsupported or malformed artifact certificate"
  in
  require (String.length digest = 64 && digest = hash artifact) "WASM artifact hash mismatch";
  let contract = contract_hash c in
  Option.iter (fun wanted -> require (wanted = contract) "approved program/contract mismatch") expected_contract;
  check_evidence steps c evidence;
  let expected, inputs, outputs = match Cert_backend.generate c.program with
    | Error e -> reject e | Ok result -> result in
  (* Whole-byte comparison is deliberate: even an added custom section or an
     unused function is refused. Never accept only a self-reported hash. *)
  require (artifact = expected) "WASM is not the certified program's exact backend output";
  { claims = c; bytes = artifact; digest; contract; inputs; outputs })

let issue ?(steps = 1_000_000) c = protect (fun () ->
  (* Typed construction still passes through the upload decoder, including its
     bounds, so the producer cannot issue a certificate this verifier cannot read. *)
  let (), evidence = with_budget steps (fun () -> Ol_proof_hints.collect (fun () -> check_claims c)) in
  let artifact, _, _ = match Cert_backend.generate c.program with Error e -> reject e | Ok x -> x in
  let certificate = to_string (L [A "ol-artifact-certificate-2"; S identity;
    A Cert_backend.profile; S (hash artifact); claims_sx c; evidence_sx evidence]) ^ "\n" in
  match verify ~steps ~artifact ~certificate () with
  | Error e -> reject e | Ok checked -> (checked, certificate))

let verify_files ?steps ?expected_contract ~artifact ~certificate () =
  match protect (fun () -> read_bounded artifact max_artifact_bytes,
                           read_bounded certificate S.max_bytes) with
  | Error e -> Error e
  | Ok (artifact, certificate) -> verify ?steps ?expected_contract ~artifact ~certificate ()

let artifact v = v.bytes
let artifact_hash v = v.digest
let program_hash v = v.contract
let program v = v.claims.program
let initial v = v.claims.initial
let input_relations v = v.inputs
let output_relations v = v.outputs
let claims v = v.claims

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

let report v = Printf.sprintf
  "verified WASM artifact %s\nprogram/contract %s\n%d properties, %d next properties, %d keys, %d answers, %d liveness certificates\nrefutation proofs checked; code generation replayed\ninput premises: %d properties, %d keys; enforce them on every call\nprofile %s; fuel %d; host effects and resource admission are separate\n"
  v.digest v.contract (List.length v.claims.properties) (List.length v.claims.next_properties)
  (List.length v.claims.state_keys + List.length v.claims.derived_keys)
  (List.length v.claims.answers) (List.length v.claims.lives)
  (List.length (List.filter (fun (r,_) -> role v.claims.program r = Some C.Input) v.claims.properties))
  (List.length v.claims.input_keys) Cert_backend.profile Cert_backend.fuel
