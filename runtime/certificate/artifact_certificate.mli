(** Untrusted, independently checked certificates for exact WASM tick artifacts.
    No source compiler, disk proof cache or Wasmtime is involved in verification.
    Refutation trees replace case-split search. Bottom-up compiler equations
    replace recursive compilation; a streaming matcher checks every WASM byte.
    The compiler decision, structural equality, lookup, information-flow checker
    ([Flow.flow_check]), cost/footprint bounds, and binary matcher are extracted
    from Rocq: acceptance implies the reference compiler's exact encoded output
    and cross-tick properties (including multi-tick noninterference for declared
    egress sinks).

    A certificate may also carry a sandbox budget. The verifier recomputes its
    reference tick bound, Wasm peak linear-memory footprint, and Wasm
    instruction budget with the extracted admission analysis, and checks the
    verifier's limits and egress/secret allowlist. *)
type flow_claim = {
  fl_sink : Oc_core.rel;
  fl_cols : int list;
  fl_lits : string list;
  fl_keys : (Oc_core.rel * int) list;
  fl_parts : (Oc_core.rel * Oc_core.value) list;
  fl_rows : (Oc_core.rel * Oc_core.value option) list;
  fl_colsrc : ((Oc_core.rel * Oc_core.value option) * int) list;
  fl_labeling : Oc_core.labeling;
}

type egress_header = {
  eh_name : string;
  eh_parts : (string * bool) list; (* text, is_secret *)
}

type egress_decl = {
  eg_rel : Oc_core.rel;
  eg_method : string;
  eg_url : string;
  eg_headers : egress_header list;
  eg_stream : string option;
}

type claims = {
  program : Oc_core.prog;
  initial : Oc_core.db;
  properties : Oc_core.props;
  next_properties : Oc_core.props;
  input_keys : (Oc_core.rel * int list) list;
  state_keys : (Oc_core.rel * int list) list;
  derived_keys : (Oc_core.rel * int list) list;
  answers : ((Oc_core.rel * int) * (Oc_core.rel * int) list) list;
  lives : Oc_core.live list;
  flows : flow_claim list;
  egress : egress_decl list;
}
type limits = Olart.Sandbox_budget.limits = { in_facts : int; st_facts : int; vsize : int; int_max : int }
type budget = {
  limits : limits;
  caps : (Oc_core.rel * int) list;     (* [limit r n.]: assumed by the bound, enforced by the host *)
  tick_cost : Big_int_Z.big_int;       (* checked bound on a tick's reference cost (W) *)
  wasm_peak_bytes : Big_int_Z.big_int; (* checked Wasm peak linear-memory footprint, bytes *)
  wasm_instrs : Big_int_Z.big_int;     (* checked Wasm instruction budget / tick *)
  memory : int;                        (* linear-memory ceiling, bytes (covers wasm_peak_bytes) *)
}
(* The verifying party's own admission profile; never taken from an upload. *)
type policy = {
  p_limits : limits;
  tick_limit : Big_int_Z.big_int;
  memory_limit : int;
  wasm_instr_limit : Big_int_Z.big_int option;
  allowed_egress : string list;            (* permitted lowercase host[:port]; empty = zero egress *)
  allowed_secrets : (string * string) list; (* permitted (SECRET_NAME, lowercase host[:port]) grants *)
}
type verified
val identity : string
val version : string
val max_artifact_bytes : int
val page : int
val hash : string -> string
val egress_host : string -> (bool * string, string) result
val egress_secrets : egress_decl -> string list
val contract_hash : ?budget:budget -> claims -> string
val budget_of : claims -> limits:limits -> caps:(Oc_core.rel * int) list -> memory:int -> (budget, string) result
val issue : ?steps:int -> ?budget:budget -> claims -> (verified * string, string) result
val verify : ?steps:int -> ?expected_contract:string -> ?policy:policy -> artifact:string -> certificate:string -> unit -> (verified, string) result
val verify_files : ?steps:int -> ?expected_contract:string -> ?policy:policy -> artifact:string -> certificate:string -> unit -> (verified, string) result
val artifact : verified -> string
val artifact_hash : verified -> string
val program_hash : verified -> string
val program : verified -> Oc_core.prog
val initial : verified -> Oc_core.db
val input_relations : verified -> Oc_core.rel list
val output_relations : verified -> Oc_core.rel list
val state_relations : verified -> Oc_core.rel list
val codec : verified -> Oc_core.gcodec
val claims : verified -> claims
val budget : verified -> budget option
val plan : verified -> Olart.Sandbox_budget.plan option
val state_ok : verified -> Oc_core.db -> bool
val inputs_ok : verified -> Oc_core.db -> bool
val write : path:string -> verified * string -> unit
val report : verified -> string
