(** Untrusted, independently checked certificates for exact WASM tick artifacts.
    No source compiler, disk proof cache or Wasmtime is involved in verification.
    Refutation trees replace case-split search. Bottom-up compiler equations
    replace recursive compilation; a streaming matcher checks every WASM byte.
    The compiler decision, structural equality, lookup and binary matcher are
    extracted from Rocq: acceptance implies the reference compiler's exact
    encoded output. This is not a succinct proof or a host-isolation theorem.

    A certificate may also carry a sandbox budget. The verifier recomputes its
    tick-cost bound with the admission analysis the sandbox host uses, and
    checks the HTTP-only profile on the core program. Composing those extracted
    checks here is OCaml glue, not a new theorem; the memory figure is a
    requested ceiling a host enforces, not a proved bound. *)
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
}
type limits = Olart.Sandbox_budget.limits = { in_facts : int; st_facts : int; vsize : int; int_max : int }
type budget = {
  limits : limits;
  caps : (Oc_core.rel * int) list;  (* [limit r n.]: assumed by the bound, enforced by the host *)
  tick_cost : Big_int_Z.big_int;    (* claimed bound on a tick's reference cost (W) *)
  memory : int;                     (* requested linear-memory ceiling, bytes *)
}
(* The verifying party's own admission profile; never taken from an upload. *)
type policy = { p_limits : limits; tick_limit : Big_int_Z.big_int; memory_limit : int }
type verified
val identity : string
val version : string
val max_artifact_bytes : int
val page : int
val hash : string -> string
val contract_hash : ?carried:bool -> ?budget:budget -> claims -> string
val budget_of : claims -> limits:limits -> caps:(Oc_core.rel * int) list -> memory:int -> (budget, string) result
val issue : ?carried:bool -> ?steps:int -> ?budget:budget -> claims -> (verified * string, string) result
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
val is_carried : verified -> bool
val carried_codec : verified -> Oc_core.gcodec option
val claims : verified -> claims
val budget : verified -> budget option
val state_ok : verified -> Oc_core.db -> bool
val inputs_ok : verified -> Oc_core.db -> bool
val write : path:string -> verified * string -> unit
val report : verified -> string
