(* Adversarial certificates, including hostile-but-well-formed claims. *)
module C = Oc_core
module A = Artifact_certificate
module S = Cert_codec
open Olart

let expect label = function Ok x -> x | Error e -> failwith (label ^ ": " ^ e)
let contains s sub =
  let rec go i = i + String.length sub <= String.length s &&
    (String.sub s i (String.length sub) = sub || go (i + 1)) in go 0
let refuses label why result = match result with
  | Error e when contains e why -> ()
  | Error e -> failwith (label ^ " failed for wrong reason: " ^ e)
  | Ok _ -> failwith (label ^ " was accepted")
let z n = C.VInt (Big_int_Z.big_int_of_int n)
let int n = C.EConst (z n, C.TInt)
let decl r role = { C.rname = r; rcols = [C.TInt]; rrole = role }
let rule r n = C.mkRule r [int n] C.Now [C.LPos ("request", [C.PVar "rid"])]
let base : A.claims = {
  program = { C.decls = [decl "request" C.Input; decl "result" C.Output; decl "saved" C.State];
    strata = [[rule "result" 1]];
    next_rules = [C.mkRule "saved" [C.EVar "n"] C.Next [C.LPos ("saved", [C.PVar "n"])]] };
  initial = ["saved", [z 1]]; properties = []; next_properties = [];
  input_keys = ["request", []]; state_keys = ["saved", []];
  derived_keys = ["result", []]; answers = []; lives = [];
  flows = []; egress = [];
}
let property n = ("result", {C.pvars0 = ["n"]; pbody = C.PfGuard (C.EBin (C.OEq, C.EVar "n", int n))})
let default_evidence = ref (L [])
let default_translation = ref (L [])
let encode ?(budget = A "unbudgeted") artifact (c : A.claims) = to_string (L [A A.version; S A.identity;
  A Cert_backend.profile; S (A.hash artifact); L [
    S.prog_sx c.program; S.seq fact_sx c.initial; S.seq prop_sx c.properties;
    S.seq prop_sx c.next_properties; S.keys_sx c.input_keys; S.keys_sx c.state_keys;
    S.keys_sx c.derived_keys; S.answers_sx c.answers; S.seq S.live_sx c.lives;
    L []; L []]; !default_evidence; !default_translation; budget])

let () =
  let original = { base with properties = [property 1] } in
  let v, cert = expect "issue" (A.issue original) in
  (match S.parse cert with L [_;_;_;_;_;p;t;_] -> default_evidence := p; default_translation := t | _ -> assert false);
  let wasm = A.artifact v in
  let verify ?expected_contract artifact certificate = A.verify ?expected_contract ~artifact ~certificate () in
  ignore (expect "verify" (verify wasm cert));
  ignore (expect "pin" (verify ~expected_contract:(A.program_hash v) wasm cert));
  assert (A.initial v = original.initial);
  assert (A.state_ok v original.initial);
  assert (A.inputs_ok v ["request", [z 1]]);
  assert (not (A.inputs_ok v ["request", [z 1]; "request", [z 2]]));
  assert (not (A.inputs_ok v ["result", [z 1]]));
  assert (not (A.state_ok v ["request", [z 1]]));
  let names_before = Hashtbl.length Olart.names in
  ignore (expect "no global interning" (verify wasm cert));
  assert (Hashtbl.length Olart.names = names_before);
  (* A valid WASM custom section, not just a corrupt byte stream. *)
  let extra = wasm ^ "\000\004\001xhi" in
  refuses "extra section" "hash mismatch" (verify extra cert);
  refuses "extra section with recomputed digest" "certified module" (verify extra (encode extra original));
  let other, _ = expect "different program" (Cert_backend.generate {base.program with C.strata = [[rule "result" 2]]}) in
  refuses "replacement WASM and recomputed hash" "certified module" (verify other (encode other original));
  let _, base_cert = expect "base evidence" (A.issue base) in
  default_evidence := (match S.parse base_cert with L [_;_;_;_;_;p;_;_] -> p | _ -> assert false);
  refuses "forged true" "property certificate rejected"
    (verify wasm (encode wasm {base with properties = [property 2]}));
  refuses "forged next property" "next-property certificate rejected"
    (verify wasm (encode wasm {base with next_properties = ["saved", snd (property 2)]}));
  refuses "deleted outcome with deployment pin" "program/contract mismatch"
    (verify ~expected_contract:(A.program_hash v) wasm (encode wasm base));
  refuses "foreign deployment" "program/contract mismatch"
    (verify ~expected_contract:(String.make 64 '0') wasm cert);
  refuses "input key of state" "invalid input key" (verify wasm (encode wasm {base with input_keys = ["saved", []]}));
  refuses "negative column" "nonnegative" (verify wasm (encode wasm {base with input_keys = ["request", [-1]]}));
  refuses "out-of-range column" "invalid input key" (verify wasm (encode wasm {base with input_keys = ["request", [1]]}));
  refuses "false state key" "initial state violates a key"
    (verify wasm (encode wasm {base with initial = ["saved", [z 1]; "saved", [z 2]]}));
  refuses "wrong initial type" "well-typed state" (verify wasm (encode wasm {base with initial = ["saved", [C.VStr "no"]]}));
  refuses "initial input smuggling" "well-typed state" (verify wasm (encode wasm {base with initial = ["request", [z 1]]}));
  let key_bad = {base with program = {base.program with C.strata = [[rule "result" 1; rule "result" 2]]}} in
  let key_wasm, _ = expect "key fixture" (Cert_backend.generate key_bad.program) in
  refuses "forged key success" "derived-key certificate rejected" (verify key_wasm (encode key_wasm key_bad));
  refuses "forged answers" "answers certificate rejected"
    (verify wasm (encode wasm {base with answers = [("request",0), ["result",0]]}));
  let never = { C.lv_src = "saved"; lv_vars = ["n"]; lv_conds = [];
    lv_deadline = int 0; lv_trig = "request"; lv_goals = [("result", [None]), C.Here];
    lv_persist = C.LNoAlt; lv_due = C.LNoAlt } in
  refuses "forged liveness" "liveness certificate rejected"
    (verify wasm (encode wasm {base with lives = [never]}));
  let assumption = ("request", { C.pvars0 = ["rid"]; pbody = C.PfGuard (C.EBin (C.OLt, int 0, C.EVar "rid")) }) in
  let premise, premise_cert = expect "input premise issuance" (A.issue {base with properties = [assumption]}) in
  let premise = expect "input premise" (verify (A.artifact premise) premise_cert) in
  assert (A.inputs_ok premise ["request", [z 1]]);
  assert (not (A.inputs_ok premise ["request", [z 0]]));
  List.iter (fun (label, bytes) -> match verify wasm bytes with Error _ -> () | Ok _ -> failwith label)
    ["empty", ""; "negative string length", "#-1:x"; "overflow length", "#999999999999999999999999:x";
     "truncated string", "#20:x"; "close", ")"; "unclosed", "(";
     "trailing", cert ^ "smuggled"; "second certificate", cert ^ cert;
     "depth", String.make 130 '(' ^ String.make 130 ')';
     "atom", String.make 5000 'x'; "native serialization", Marshal.to_string base [] ];
  let tree = S.parse cert in
  let replace_header f = match tree with L fields -> to_string (L (List.mapi f fields)) | _ -> assert false in
  let with_evidence p = replace_header (fun i x -> if i = 5 then p else x) in
  refuses "missing proof cannot search" "certificate rejected" (verify wasm (with_evidence (L [])));
  let k, ps = match tree with L [_;_;_;_;_; L (L [k; L ps] :: _);_;_] -> k, ps | _ -> failwith "no fixture refutations" in
  refuses "duplicate proof key" "duplicate refutation query"
    (verify wasm (with_evidence (L [L [k; L ps]; L [k; L ps]])));
  refuses "forged contradiction" "certificate rejected"
    (verify wasm (with_evidence (L [L [k; L [A "1"]]])));
  refuses "unknown proof rule" "invalid refutation tag"
    (verify wasm (with_evidence (L [L [k; L [A "12"]]])));
  refuses "truncated lia proof" "malformed refutation tree"
    (verify wasm (with_evidence (L [L [k; L [A "11"]]])));
  refuses "truncated proof" "malformed refutation tree"
    (verify wasm (with_evidence (L [L [k; L [A "10"; A "0"]]])));
  refuses "trailing proof" "malformed refutation tree"
    (verify wasm (with_evidence (L [L [k; L [A "0"; A "0"]]])));
  refuses "proof depth" "malformed refutation tree"
    (verify wasm (with_evidence (L [L [k; L (List.init 4096 (fun _ -> A "2") @ [A "0"])]])));
  refuses "proof budget" "verification budget" (A.verify ~steps:1 ~artifact:wasm ~certificate:cert ());
  refuses "legacy certificate" "malformed" (verify wasm
    (replace_header (fun i x -> if i = 0 then A "ol-artifact-certificate-1" else x)));
  refuses "pre-budget certificate" "malformed" (verify wasm
    (replace_header (fun i x -> if i = 0 then A "ol-artifact-certificate-4" else x)));
  refuses "pre-flow v5 certificate" "malformed" (verify wasm
    (replace_header (fun i x -> if i = 0 then A "ol-artifact-certificate-5" else x)));
  refuses "replay-only certificate" "malformed" (verify wasm
    (replace_header (fun i x -> if i = 0 then A "ol-artifact-certificate-2" else x)));
  refuses "unproved-checker certificate" "malformed" (verify wasm
    (replace_header (fun i x -> if i = 0 then A "ol-artifact-certificate-3" else x)));
  refuses "missing translation cannot regenerate" "compiler certificate" (verify wasm
    (replace_header (fun i x -> if i = 6 then L [] else x)));
  refuses "identity" "identity mismatch" (verify wasm (replace_header (fun i x -> if i = 1 then S (String.make 64 '0') else x)));
  refuses "profile" "backend profile" (verify wasm (replace_header (fun i x -> if i = 2 then A "bench" else x)));
  refuses "oversized certificate" "16 MiB" (verify wasm (String.make (S.max_bytes + 1) 'x'));
  refuses "oversized WASM" "64 MiB" (verify (String.make (A.max_artifact_bytes + 1) '\000') cert);
  let many = "(" ^ String.concat " " (List.init S.max_nodes (fun _ -> "0")) ^ ")" in
  refuses "too many certificate nodes" "node limit" (verify wasm many);
  refuses "duplicate field" "malformed" (verify wasm (match tree with
    | L fields -> to_string (L (fields @ [S "extra"])) | _ -> assert false));
  (* Every constructor of the carried liveness proof is decoded as typed data. *)
  let tm = C.TE ("x", C.EVar "x", C.TA (C.AF (0,0))) in
  let spat = "result", [Some tm] in
  let lcert = C.LSplit (tm, C.LExists (spat, C.LClash (1,2), C.LDone (0,0)),
    C.LDerive (true, 1, ["x", tm], [0], C.LProp (0, C.LCases (0, C.LAlt (C.LContra, C.LNoAlt))))) in
  assert (S.sx_cert (S.parse (to_string (S.cert_sx lcert))) = lcert);
  ignore (expect "valid request after rejected uploads" (verify wasm cert));
  (* Sandbox budgets: a claim the verifier recomputes, against ITS limits. *)
  let http = { base with
    program = { base.program with
      C.decls = [decl "request" C.Input; decl "response" C.Output; decl "saved" C.State];
      strata = [[rule "response" 1]] };
    derived_keys = ["response", []] } in
  let limits = { A.in_facts = 64; st_facts = 256; vsize = 4096; int_max = 1 lsl 40 } in
  let mib = 1024 * 1024 in
  let budget = expect "budget" (A.budget_of http ~limits ~caps:["saved", 4] ~memory:(8 * mib)) in
  let bv, bcert = expect "issue with budget" (A.issue ~budget http) in
  let bwasm = A.artifact bv in
  assert (A.budget bv = Some budget);
  (* the state limits a bound assumes are part of the pinned contract *)
  assert (A.program_hash bv <> A.contract_hash http);
  assert (A.program_hash bv = A.contract_hash ~budget http);
  assert (A.program_hash bv <> A.contract_hash ~budget:{ budget with caps = ["saved", 5] } http);
  let policy = { A.p_limits = limits; tick_limit = budget.tick_cost; memory_limit = 8 * mib;
                 wasm_instr_limit = Some budget.wasm_instrs; allowed_egress = []; allowed_secrets = [] } in
  let sandboxed ?(policy = policy) artifact certificate = A.verify ~policy ~artifact ~certificate () in
  ignore (expect "budget fits the verifier's profile" (sandboxed bwasm bcert));
  refuses "no budget under a sandbox policy" "no sandbox budget" (sandboxed wasm cert);
  refuses "other limits" "limits differ"
    (sandboxed ~policy:{ policy with p_limits = { limits with st_facts = 255 } } bwasm bcert);
  refuses "tick limit" "exceeds the admission tick limit"
    (sandboxed ~policy:{ policy with tick_limit = Big_int_Z.pred_big_int budget.tick_cost } bwasm bcert);
  refuses "memory limit" "exceeds the admission memory limit"
    (sandboxed ~policy:{ policy with memory_limit = 4 * mib } bwasm bcert);
  refuses "wasm instruction limit" "exceeds the admission instruction limit"
    (sandboxed ~policy:{ policy with wasm_instr_limit = Some (Big_int_Z.pred_big_int budget.wasm_instrs) } bwasm bcert);
  let rebudget f = match S.parse bcert with
    | L fields -> to_string (L (List.mapi (fun i x -> if i = 7 then f x else x) fields)) | _ -> assert false in
  let field k v = function L xs -> L (List.mapi (fun i x -> if i = k then v else x) xs) | _ -> assert false in
  (* a smaller claim than the checked bound is refused even without a policy *)
  refuses "understated tick cost" "below the checked bound" (verify bwasm
    (rebudget (field 3 (A (Big_int_Z.string_of_big_int (Big_int_Z.pred_big_int budget.tick_cost))))));
  ignore (expect "overstated tick cost is only a looser claim" (verify bwasm
    (rebudget (field 3 (A (Big_int_Z.string_of_big_int (Big_int_Z.succ_big_int budget.tick_cost)))))));
  refuses "understated wasm peak memory" "below the checked bound" (verify bwasm
    (rebudget (field 4 (A (Big_int_Z.string_of_big_int (Big_int_Z.pred_big_int budget.wasm_peak_bytes))))));
  ignore (expect "overstated wasm peak memory within ceiling" (verify bwasm
    (rebudget (field 4 (A (Big_int_Z.string_of_big_int (Big_int_Z.succ_big_int budget.wasm_peak_bytes)))))));
  refuses "wasm peak memory above memory ceiling" "below the checked Wasm peak footprint" (verify bwasm
    (rebudget (field 4 (A (string_of_int (8 * mib + 1))))));
  refuses "understated wasm instrs" "below the checked bound" (verify bwasm
    (rebudget (field 5 (A (Big_int_Z.string_of_big_int (Big_int_Z.pred_big_int budget.wasm_instrs))))));
  ignore (expect "overstated wasm instrs is only a looser claim" (verify bwasm
    (rebudget (field 5 (A (Big_int_Z.string_of_big_int (Big_int_Z.succ_big_int budget.wasm_instrs)))))));
  refuses "memory ceiling below peak footprint" "below the checked Wasm peak footprint" (verify bwasm
    (rebudget (field 6 (A "65536"))));
  refuses "partial memory page" "64 KiB" (verify bwasm (rebudget (field 6 (A "65537"))));
  refuses "zero memory" "64 KiB" (verify bwasm (rebudget (field 6 (A "0"))));
  refuses "noncanonical number" "canonical" (verify bwasm (rebudget (field 6 (A "065536"))));
  refuses "limit on an input" "invalid state limit"
    (verify bwasm (rebudget (field 2 (L [L [S "request"; A "4"]]))));
  refuses "duplicate limit" "invalid state limit"
    (verify bwasm (rebudget (field 2 (L [L [S "saved"; A "4"]; L [S "saved"; A "5"]]))));
  (* dropping a state limit changes the contract a deployment pinned *)
  refuses "dropped state limit under a pin" "program/contract mismatch"
    (A.verify ~expected_contract:(A.program_hash bv) ~artifact:bwasm ~certificate:(rebudget (field 2 (L []))) ());
  refuses "initial state over its limit" "initial state exceeds"
    (verify bwasm (rebudget (field 2 (L [L [S "saved"; A "0"]]))));
  refuses "unknown budget profile" "sandbox budget" (verify bwasm (rebudget (field 0 (A "sandbox-any"))));
  (* the HTTP-only profile is read off the core program, whatever the issuer did *)
  refuses "non-HTTP output" "outside the HTTP sandbox profile" (A.issue ~budget base);
  let clocked = { http with program = { http.program with C.decls = decl "clock" C.Input :: http.program.C.decls } } in
  refuses "clock input" "outside the HTTP sandbox profile" (A.issue ~budget clocked);
  (* Information-flow (Flow.flow_check) and egress policy checks *)
  let eg_prog = {
    C.decls = [decl "request" C.Input; decl "secret_in" C.Input;
               { C.rname = "hook"; rcols = [C.TInt; C.TInt]; rrole = C.Output };
               decl "response" C.Output; decl "saved" C.State];
    strata = [[C.mkRule "hook" [C.EVar "rid"; C.EVar "rid"] C.Now [C.LPos ("request", [C.PVar "rid"])];
               rule "response" 1]];
    next_rules = [C.mkRule "saved" [C.EVar "n"] C.Next [C.LPos ("saved", [C.PVar "n"])]];
  } in
  let low1 = { C.pkey = None; pparts = []; pdef = { C.lrow = true; lcols = [true] } } in
  let low2 = { C.pkey = None; pparts = []; pdef = { C.lrow = true; lcols = [true; true] } } in
  let hi1  = { C.pkey = None; pparts = []; pdef = { C.lrow = false; lcols = [false] } } in
  let eg_flow = {
    A.fl_sink = "hook"; fl_cols = [0; 1]; fl_lits = []; fl_keys = []; fl_parts = [];
    fl_rows = [("request", None)]; fl_colsrc = [(("request", None), 0)];
    fl_labeling = [("request", low1); ("secret_in", hi1); ("hook", low2); ("response", low1); ("saved", hi1)];
  } in
  let eg_decl = {
    A.eg_rel = "hook"; eg_method = "POST"; eg_url = "https://api.example.com/v1/hook";
    eg_headers = [{ A.eh_name = "Authorization"; eh_parts = [("Bearer ", false); ("API_KEY", true)] }];
    eg_stream = None;
  } in
  let eg_claims = { http with program = eg_prog; derived_keys = ["response", []];
                    flows = [eg_flow]; egress = [eg_decl] } in
  let eg_budget = expect "egress budget" (A.budget_of eg_claims ~limits ~caps:["saved", 4] ~memory:(8 * mib)) in
  let ev, ecert = expect "issue egress cert" (A.issue ~budget:eg_budget eg_claims) in
  let ewasm = A.artifact ev in
  let eg_pol = { A.p_limits = limits; tick_limit = eg_budget.tick_cost; memory_limit = 8 * mib;
                 wasm_instr_limit = Some eg_budget.wasm_instrs;
                 allowed_egress = ["api.example.com"]; allowed_secrets = [("API_KEY", "api.example.com")] } in
  ignore (expect "egress policy allows declared host and secret" (A.verify ~policy:eg_pol ~artifact:ewasm ~certificate:ecert ()));
  refuses "egress refused when host not allowed" "not permitted by verifier policy"
    (A.verify ~policy:{ eg_pol with allowed_egress = [] } ~artifact:ewasm ~certificate:ecert ());
  refuses "egress refused when secret not allowed" "secret API_KEY"
    (A.verify ~policy:{ eg_pol with allowed_secrets = [] } ~artifact:ewasm ~certificate:ecert ());
  refuses "egress without flow proof refused" "lacks a verified information-flow proof"
    (A.issue { eg_claims with flows = [] });
  refuses "forged flow claim rejected by Flow.flow_check" "information-flow certificate rejected"
    (A.issue { eg_claims with flows = [{ eg_flow with fl_rows = []; fl_colsrc = [] }] });
  refuses "egress URL with userinfo spoofing rejected" "invalid egress URL authority"
    (A.issue { eg_claims with egress = [{ eg_decl with eg_url = "https://api.example.com@evil.com/x" }] });
  refuses "egress URL with bad scheme rejected" "http:// or https://"
    (A.issue { eg_claims with egress = [{ eg_decl with eg_url = "ftp://api.example.com/x" }] });
  let plain_http_claims = { eg_claims with egress = [{ eg_decl with eg_url = "http://api.example.com/v1/hook" }] } in
  let pv, pcert = expect "plain http cert issues unbudgeted" (A.issue plain_http_claims) in
  refuses "secret over plain http refused by sandbox policy" "requires https://"
    (A.verify ~policy:eg_pol ~artifact:(A.artifact pv) ~certificate:pcert ());
  assert (A.contract_hash eg_claims <> A.contract_hash { eg_claims with egress = [{ eg_decl with eg_url = "https://other.example.com/v1/hook" }] });
  (* Unified carried cross-tick certificate checks (profile ol-carried-proved-v1) *)
  assert (A.state_relations v = ["saved"]);
  assert ((A.codec v).C.gk_states = ["saved"]);
  let carried_prog = { base.program with C.next_rules = [
    C.mkRule "saved" [C.EVar "n"] C.Next [C.LPos ("saved", [C.PVar "n"]); C.LNeg ("request", [C.PVar "n"])];
    C.mkRule "saved" [C.EVar "rid"] C.Next [C.LPos ("request", [C.PVar "rid"])];
  ] } in
  let carried_next = ("saved", { C.pvars0 = ["n"];
    pbody = C.PfOr (C.PfAtom ("saved", [C.PVar "n"]), C.PfAtom ("request", [C.PVar "n"])) }) in
  let carried_claims = { original with program = carried_prog; state_keys = []; next_properties = [carried_next] } in
  let cv, ccert = expect "issue stateful next" (A.issue carried_claims) in
  let cwasm = A.artifact cv in
  assert (A.state_relations cv = ["saved"]);
  assert ((A.codec cv).C.gk_states = ["saved"]);
  assert (A.program_hash cv = A.contract_hash carried_claims);
  let cv' = expect "verify stateful next" (verify cwasm ccert) in
  assert ((A.codec cv').C.gk_states = ["saved"]);
  ignore (expect "verify stateful pin" (verify ~expected_contract:(A.program_hash cv) cwasm ccert));
  refuses "extra custom section on stateful module" "hash mismatch" (verify (cwasm ^ "\000\004\001xhi") ccert);
  let ctree = S.parse ccert in
  let creplace f = match ctree with L fields -> to_string (L (List.mapi f fields)) | _ -> assert false in
  refuses "legacy single-tick profile rejected" "backend profile"
    (verify cwasm (creplace (fun i x -> if i = 2 then A "ol-tick-proved-v1" else x)));
  print_endline "artifact certificates: exact-byte binding, carried cross-tick proofs, forged claims, premises, pins and hostile decoding checked"
