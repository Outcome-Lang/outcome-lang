(* Independently checked artifact certificates. A certificate is UNTRUSTED
   evidence, never a signature, a cached true, or authority to grant effects.
   The verifier has no dependency on the source compiler or Wasmtime. *)
module C = Compiler_check_core
module S = Cert_codec
open Olart

type flow_claim = {
  fl_sink : C.rel;
  fl_cols : int list;
  fl_lits : string list;
  fl_keys : (C.rel * int) list;
  fl_parts : (C.rel * C.value) list;
  fl_rows : (C.rel * C.value option) list;
  fl_colsrc : ((C.rel * C.value option) * int) list;
  fl_labeling : C.labeling;
}

type egress_header = {
  eh_name : string;
  eh_parts : (string * bool) list;
}

type egress_decl = {
  eg_rel : C.rel;
  eg_method : string;
  eg_url : string;
  eg_headers : egress_header list;
  eg_stream : string option;
}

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
  flows : flow_claim list;
  egress : egress_decl list;
}

type limits = Sandbox_budget.limits = { in_facts : int; st_facts : int; vsize : int; int_max : int }

(* A sandbox budget is a CLAIM the verifier recomputes; like every other part
   of a certificate it is untrusted evidence. [caps] are the program's state
   limits ([limit r n.]): the bound assumes them, so a host must enforce them
   on every commit. [wasm_peak_bytes] and [wasm_instrs] are recomputed via
   [GirWasmBound]; [memory] is a linear-memory ceiling that must cover
   [wasm_peak_bytes] and fit within the verifier's [memory_limit]. *)
type budget = {
  limits : limits;
  caps : (C.rel * int) list;
  tick_cost : Big_int_Z.big_int;
  wasm_peak_bytes : Big_int_Z.big_int;
  wasm_instrs : Big_int_Z.big_int;
  memory : int;
}

(* What the verifying party admits: its own limits and egress/secret allowlist,
   never taken from an upload. *)
type policy = {
  p_limits : limits;
  tick_limit : Big_int_Z.big_int;
  memory_limit : int;
  wasm_instr_limit : Big_int_Z.big_int option;
  allowed_egress : string list;
  allowed_secrets : (string * string) list;
}

type verified = {
  claims : claims;
  budget : budget option;
  plan : Sandbox_budget.plan option;
  codec : C.gcodec;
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

let valid_method = function
  | "GET" | "POST" | "PUT" | "PATCH" | "DELETE" | "HEAD" | "OPTIONS" -> true
  | _ -> false

let valid_secret_name s =
  s <> "" && String.length s <= 128 &&
  String.for_all (fun c -> c = '_' || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) s

let valid_header_name s =
  s <> "" && String.length s <= 256 &&
  String.for_all (fun c -> let k = Char.code c in k > 32 && k < 127 && c <> ':') s

let egress_host url =
  let has_ctrl s =
    let rec go i = i < String.length s && (let c = Char.code s.[i] in c <= 32 || c >= 127 || go (i + 1)) in
    go 0
  in
  if String.length url > 2048 || has_ctrl url then Error "invalid egress URL"
  else
    let rest =
      if String.starts_with ~prefix:"https://" url then Some (true, String.sub url 8 (String.length url - 8))
      else if String.starts_with ~prefix:"http://" url then Some (false, String.sub url 7 (String.length url - 7))
      else None
    in
    match rest with
    | None -> Error "egress URL must use http:// or https://"
    | Some (is_https, after) ->
        let stop =
          List.fold_left (fun s c -> match String.index_opt after c with Some j when j < s -> j | _ -> s)
            (String.length after) [ '/'; '?'; '#' ]
        in
        let auth = String.sub after 0 stop in
        if auth = "" || String.contains auth '@' then Error "invalid egress URL authority"
        else Ok (is_https, String.lowercase_ascii auth)

let is_loopback_host h =
  h = "localhost" || String.starts_with ~prefix:"localhost:" h ||
  h = "127.0.0.1" || String.starts_with ~prefix:"127.0.0.1:" h ||
  h = "[::1]" || String.starts_with ~prefix:"[::1]:" h

let egress_secrets (e : egress_decl) =
  List.sort_uniq compare
    (List.concat_map (fun h -> List.filter_map (fun (s, is_sec) -> if is_sec then Some s else None) h.eh_parts) e.eg_headers)

let flow_sx (f : flow_claim) = L [
  name f.fl_sink; S.seq S.num f.fl_cols; S.seq name f.fl_lits;
  S.seq (S.tup name S.num) f.fl_keys;
  S.seq (S.tup name value_sx) f.fl_parts;
  S.seq (S.tup name (S.opt value_sx)) f.fl_rows;
  S.seq (S.tup (S.tup name (S.opt value_sx)) S.num) f.fl_colsrc;
  S.labeling_sx f.fl_labeling ]

let sx_flow = function
  | L [sink; cols; lits; keys; parts; rows; colsrc; lab] -> {
      fl_sink = S.sx_name sink; fl_cols = S.list S.nat cols; fl_lits = S.list S.sx_name lits;
      fl_keys = S.list (S.pair S.sx_name S.nat) keys;
      fl_parts = S.list (S.pair S.sx_name S.sx_value) parts;
      fl_rows = S.list (S.pair S.sx_name (S.option S.sx_value)) rows;
      fl_colsrc = S.list (S.pair (S.pair S.sx_name (S.option S.sx_value)) S.nat) colsrc;
      fl_labeling = S.sx_labeling lab }
  | _ -> S.fail "expected an information-flow claim"

let header_sx (h : egress_header) = L [name h.eh_name; S.seq (S.tup name S.boolean) h.eh_parts]
let sx_header = function
  | L [n; ps] -> { eh_name = S.sx_name n; eh_parts = S.list (S.pair S.sx_name S.bool) ps }
  | _ -> S.fail "expected an egress header"

let egress_sx (e : egress_decl) = L [
  name e.eg_rel; name e.eg_method; name e.eg_url;
  S.seq header_sx e.eg_headers; S.opt name e.eg_stream ]
let sx_egress = function
  | L [r; m; u; hs; st] -> {
      eg_rel = S.sx_name r; eg_method = S.sx_name m; eg_url = S.sx_name u;
      eg_headers = S.list sx_header hs; eg_stream = S.option S.sx_name st }
  | _ -> S.fail "expected an egress declaration"

let claims_sx c = L [
  S.prog_sx c.program; S.seq fact_sx c.initial;
  S.seq prop_sx c.properties; S.seq prop_sx c.next_properties;
  S.keys_sx c.input_keys; S.keys_sx c.state_keys; S.keys_sx c.derived_keys;
  S.answers_sx c.answers; S.seq S.live_sx c.lives;
  S.seq flow_sx c.flows; S.seq egress_sx c.egress ]

let sx_claims = function
  | L [p; init; props; next; ik; sk; dk; ans; lives; flows; egress] -> {
      program = S.sx_prog p; initial = S.list S.sx_fact init;
      properties = S.list S.sx_prop props; next_properties = S.list S.sx_prop next;
      input_keys = S.sx_keys ik; state_keys = S.sx_keys sk;
      derived_keys = S.sx_keys dk; answers = S.sx_answers ans; lives = S.list S.sx_live lives;
      flows = S.list sx_flow flows; egress = S.list sx_egress egress }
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
  | Some b -> L [A "sandbox-http-2";
      L [int_sx b.limits.in_facts; int_sx b.limits.st_facts; int_sx b.limits.vsize; int_sx b.limits.int_max];
      caps_sx b.caps; big_sx b.tick_cost; big_sx b.wasm_peak_bytes; big_sx b.wasm_instrs; int_sx b.memory]
let sx_budget = function
  | A "unbudgeted" -> None
  | L [A "sandbox-http-2"; L [i; s; v; m]; caps; w; peak; instrs; memory] ->
      let caps = S.list (S.pair sx_name small) caps in
      require (List.length caps <= 4096) "too many state limits";
      Some { limits = { in_facts = small i; st_facts = small s; vsize = small v; int_max = small m };
             caps; tick_cost = big w; wasm_peak_bytes = big peak; wasm_instrs = big instrs; memory = small memory }
  | _ -> S.fail "expected a sandbox budget"

(* This digest is the pin for an approved program AND its complete contract.
   The state limits a budget assumes are part of that contract; the limits
   profile, tick cost and memory are compared separately, by value. *)
let contract_hash ?budget c = hash (to_string (L ([S identity; A Cert_profile.profile; claims_sx c]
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
    "liveness certificate rejected";
  (* Information-flow claims verified directly by extracted [Flow.flow_check]. *)
  require (List.length c.flows <= 4096) "too many information-flow claims";
  List.iter (fun fl ->
    let arity = match C.cols p.C.decls fl.fl_sink with
      | Some cols -> List.length cols
      | None -> reject "information-flow claim names an undeclared relation" in
    require (List.for_all (fun j -> j >= 0 && j < arity) fl.fl_cols)
      "information-flow column out of range";
    require (List.length fl.fl_lits <= 4096 && List.length fl.fl_keys <= 4096 &&
             List.length fl.fl_parts <= 4096 && List.length fl.fl_rows <= 4096 &&
             List.length fl.fl_colsrc <= 4096 && List.length fl.fl_labeling <= 4096)
      "information-flow claim exceeds structural limits";
    require (C.flow_check fl.fl_lits fl.fl_keys fl.fl_parts fl.fl_rows fl.fl_colsrc
               fl.fl_labeling p c.initial fl.fl_sink fl.fl_cols)
      "information-flow certificate rejected") c.flows;
  (* Egress declarations: every outbound network relation must be a declared
     Output with a valid URL/method/headers AND a verified [Flow.flow_check]
     claim covering every column it emits. *)
  require (List.length c.egress <= 256) "too many egress declarations";
  require (List.length (List.sort_uniq compare (List.map (fun e -> e.eg_rel) c.egress)) = List.length c.egress)
    "duplicate egress declaration";
  let flow_covers rel =
    match C.cols p.C.decls rel with
    | None -> false
    | Some cols ->
        let n = List.length cols in
        List.exists (fun fl ->
          fl.fl_sink = rel && List.for_all (fun j -> List.mem j fl.fl_cols) (List.init n Fun.id)) c.flows
  in
  List.iter (fun eg ->
    require (valid_method eg.eg_method) "invalid egress HTTP method";
    (match egress_host eg.eg_url with Ok _ -> () | Error e -> reject e);
    require (role p eg.eg_rel = Some C.Output) "egress relation is not a declared output";
    require (List.length eg.eg_headers <= 64) "too many egress headers";
    List.iter (fun h ->
      require (valid_header_name h.eh_name) "invalid egress header name";
      require (List.length h.eh_parts <= 64) "egress header has too many parts";
      List.iter (fun (s, is_sec) ->
        if is_sec then require (valid_secret_name s) "invalid egress secret name") h.eh_parts) eg.eg_headers;
    (match eg.eg_stream with None | Some ("sse" | "lines") -> () | _ -> reject "invalid egress stream mode");
    require (flow_covers eg.eg_rel) "egress relation lacks a verified information-flow proof covering all columns";
    (match eg.eg_stream with
     | Some _ ->
         let stop = eg.eg_rel ^ "_stop" in
         require (role p stop = Some C.Output) "streamed egress stop relation is not a declared output";
         require (flow_covers stop) "streamed egress stop relation lacks a verified information-flow proof"
     | None -> ())) c.egress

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
    (match tokens with t :: _ when t > 11 -> reject "invalid refutation tag" | _ -> ());
    require (List.for_all (fun t -> t <= 32767) tokens) "invalid refutation tag";
    match C.read_refutation 4096 tokens with
    | Some (_, []) -> () | _ -> reject "malformed refutation tree") ps;
  ps

let check_evidence steps c evidence = with_budget steps (fun () ->
  let count = List.fold_left (fun n (_, p) -> n + List.length p) 0 evidence in
  require (count <= steps) "refutation evidence exceeds verification budget";
  Ol_proof_hints.check evidence (fun () -> check_claims c))

let egress_output_rels c =
  List.concat_map (fun eg ->
    eg.eg_rel :: match eg.eg_stream with Some _ -> [eg.eg_rel ^ "_stop"] | None -> []) c.egress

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
  Option.iter reject (Sandbox_budget.http_profile_error ~extra_outputs:(egress_output_rels c) p);
  match Sandbox_budget.prepare ~prog:p ~props:c.properties ~state_keys:c.state_keys ~caps:b.caps b.limits with
  | Error e -> reject ("sandbox budget rejected: " ^ e)
  | Ok plan ->
      require (Big_int_Z.le_big_int plan.Sandbox_budget.w b.tick_cost)
        "claimed tick cost is below the checked bound";
      require (Big_int_Z.le_big_int plan.Sandbox_budget.wasm_peak_bytes b.wasm_peak_bytes)
        "claimed Wasm peak memory is below the checked bound";
      require (Big_int_Z.le_big_int b.wasm_peak_bytes (Big_int_Z.big_int_of_int b.memory))
        "claimed memory ceiling is below the checked Wasm peak footprint";
      require (Big_int_Z.le_big_int plan.Sandbox_budget.wasm_instrs b.wasm_instrs)
        "claimed Wasm instruction budget is below the checked bound";
      require (C.state_okb plan.cp plan.keys plan.lims plan.caps plan.sg c.initial)
        "initial state exceeds the sandbox quota";
      plan

let check_policy policy c budget =
  match policy with
  | None -> ()
  | Some pol ->
      let allowed_hosts = List.map String.lowercase_ascii pol.allowed_egress in
      let allowed_secs = List.map (fun (k, h) -> (k, String.lowercase_ascii h)) pol.allowed_secrets in
      List.iter (fun eg ->
        let is_https, host = match egress_host eg.eg_url with Ok x -> x | Error e -> reject e in
        require (List.mem host allowed_hosts)
          (Printf.sprintf "egress host %s is not permitted by verifier policy" host);
        List.iter (fun k ->
          require (is_https || is_loopback_host host)
            (Printf.sprintf "secret %s requires https:// for non-loopback host %s" k host);
          require (List.mem (k, host) allowed_secs)
            (Printf.sprintf "secret %s for host %s is not permitted by verifier policy" k host))
          (egress_secrets eg)) c.egress;
      match budget with
      | None -> reject "certificate carries no sandbox budget"
      | Some b ->
          require (b.limits = pol.p_limits) "sandbox limits differ from the admission profile";
          require (Big_int_Z.le_big_int b.tick_cost pol.tick_limit)
            "claimed tick cost exceeds the admission tick limit";
          require (b.memory <= pol.memory_limit)
            "claimed memory exceeds the admission memory limit";
          require (Big_int_Z.le_big_int b.wasm_peak_bytes (Big_int_Z.big_int_of_int pol.memory_limit))
            "checked Wasm peak memory exceeds the admission memory limit";
          Option.iter (fun lim ->
            require (Big_int_Z.le_big_int b.wasm_instrs lim)
              "claimed Wasm instruction budget exceeds the admission instruction limit")
            pol.wasm_instr_limit

(* The exact bound for [c] under [limits]: what an issuer claims. *)
let budget_of c ~limits ~caps ~memory = protect (fun () ->
  match Sandbox_budget.prepare ~prog:c.program ~props:c.properties ~state_keys:c.state_keys ~caps limits with
  | Error e -> reject ("sandbox budget rejected: " ^ e)
  | Ok plan ->
      require (Big_int_Z.le_big_int plan.Sandbox_budget.wasm_peak_bytes (Big_int_Z.big_int_of_int memory))
        (Printf.sprintf "checked Wasm peak memory (%s bytes) exceeds memory ceiling (%d bytes)"
           (Big_int_Z.string_of_big_int plan.Sandbox_budget.wasm_peak_bytes) memory);
      { limits; caps; tick_cost = plan.Sandbox_budget.w;
        wasm_peak_bytes = plan.Sandbox_budget.wasm_peak_bytes;
        wasm_instrs = plan.Sandbox_budget.wasm_instrs; memory })

let version = "ol-artifact-certificate-6"

let verify ?(steps = 1_000_000) ?expected_contract ?policy ~artifact ~certificate () = protect (fun () ->
  require (String.length artifact <= max_artifact_bytes) "WASM artifact exceeds 64 MiB";
  let cert = S.parse certificate in
  let c, digest, evidence, translation, budget = match cert with
    | L [A v; S id; A profile; S digest; claims; evidence; translation; budget] when v = version ->
        require (id = identity) "certificate checker/backend identity mismatch";
        require (profile = Cert_profile.profile) "unsupported certificate backend profile";
        (sx_claims claims, digest, sx_evidence evidence, translation, sx_budget budget)
    | _ -> reject "unsupported or malformed artifact certificate"
  in
  require (String.length digest = 64 && digest = hash artifact) "WASM artifact hash mismatch";
  let contract = contract_hash ?budget c in
  Option.iter (fun wanted -> require (wanted = contract) "approved program/contract mismatch") expected_contract;
  (* Cheap refusals first: the verifier's own limits and egress allowlist are not the upload's. *)
  check_policy policy c budget;
  check_evidence steps c evidence;
  let k = Compiler_certificate.verify ~steps ~program:c.program ~artifact translation in
  let plan = Option.map (check_budget c) budget in
  { claims = c; budget; plan; codec = k; bytes = artifact; digest; contract;
    inputs = k.C.gk_rels; outputs = k.C.gk_outs; states = k.C.gk_states })

let issue ?(steps = 1_000_000) ?budget c = protect (fun () ->
  (* Typed construction still passes through the upload decoder, including its
     bounds, so the producer cannot issue a certificate this verifier cannot read. *)
  let (), evidence = with_budget steps (fun () -> Ol_proof_hints.collect (fun () -> check_claims c)) in
  let artifact, translation = Compiler_prover.issue c.program in
  let certificate = to_string (L [A version; S identity;
    A Cert_profile.profile; S (hash artifact); claims_sx c; evidence_sx evidence; translation;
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
let codec v = v.codec
let claims v = v.claims
let budget v = v.budget
let plan v = v.plan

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

let budget_report c plan = function
  | None -> "no sandbox budget: resource admission is entirely separate\n"
  | Some b ->
      let pages = match plan with Some p -> p.Sandbox_budget.wasm_pages
        | None -> Big_int_Z.div_big_int (Big_int_Z.add_big_int b.wasm_peak_bytes (Big_int_Z.big_int_of_int (page - 1))) (Big_int_Z.big_int_of_int page) in
      let profile_line =
        match c.egress with
        | [] -> "HTTP-only profile (zero egress); the host must still enforce these limits on every input and commit\n"
        | es ->
            let hosts = List.sort_uniq compare (List.filter_map (fun e -> match egress_host e.eg_url with Ok (_, h) -> Some h | Error _ -> None) es) in
            Printf.sprintf "HTTP+egress profile (declared hosts: %s); the host must enforce URLs, secrets, and limits on every tick\n"
              (String.concat ", " hosts)
      in
      Printf.sprintf
        "sandbox budget checked: tick cost at most %s reference steps; memory ceiling %d bytes; for %d input facts, %d state facts, values of size %d, integers of at most %d; %d state limits\nwasm static bounds (GirWasmBound): peak linear memory %s bytes (%s x 64 KiB pages); instruction budget %s / tick\n%s"
        (Big_int_Z.string_of_big_int b.tick_cost) b.memory b.limits.in_facts b.limits.st_facts b.limits.vsize
        b.limits.int_max (List.length b.caps)
        (Big_int_Z.string_of_big_int b.wasm_peak_bytes) (Big_int_Z.string_of_big_int pages)
        (Big_int_Z.string_of_big_int b.wasm_instrs) profile_line

let report v = (fun main -> main ^ budget_report v.claims v.plan v.budget) @@ Printf.sprintf
  "verified WASM artifact %s\nprogram/contract %s\n%d properties, %d next properties, %d keys, %d answers, %d liveness certificates, %d flow proofs, %d egress declarations\nrefutation, information-flow, and carried compiler equations checked; complete cross-tick WASM bytes (load/step/dump/reclaim) matched\ninput premises: %d properties, %d keys; enforce them on every call\nprofile %s; fuel %d; zero Wasm host imports\n"
  v.digest v.contract (List.length v.claims.properties) (List.length v.claims.next_properties)
  (List.length v.claims.state_keys + List.length v.claims.derived_keys)
  (List.length v.claims.answers) (List.length v.claims.lives)
  (List.length v.claims.flows) (List.length v.claims.egress)
  (List.length (List.filter (fun (r,_) -> role v.claims.program r = Some C.Input) v.claims.properties))
  (List.length v.claims.input_keys) Cert_profile.profile Cert_profile.fuel
