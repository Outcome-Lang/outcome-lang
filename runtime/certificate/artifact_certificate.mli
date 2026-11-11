(** Untrusted, independently checked certificates for exact WASM tick artifacts.
    No source compiler, disk proof cache or Wasmtime is involved in verification.
    Refutation trees replace case-split search. Bottom-up compiler equations
    replace recursive compilation; a streaming matcher checks every WASM byte.
    The compiler decision, structural equality, lookup and binary matcher are
    extracted from Rocq: acceptance implies the reference compiler's exact
    encoded output. This is not a succinct proof or a host-isolation theorem. *)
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
type verified
val identity : string
val max_artifact_bytes : int
val hash : string -> string
val contract_hash : claims -> string
val issue : ?steps:int -> claims -> (verified * string, string) result
val verify : ?steps:int -> ?expected_contract:string -> artifact:string -> certificate:string -> unit -> (verified, string) result
val verify_files : ?steps:int -> ?expected_contract:string -> artifact:string -> certificate:string -> unit -> (verified, string) result
val artifact : verified -> string
val artifact_hash : verified -> string
val program_hash : verified -> string
val program : verified -> Oc_core.prog
val initial : verified -> Oc_core.db
val input_relations : verified -> Oc_core.rel list
val output_relations : verified -> Oc_core.rel list
val claims : verified -> claims
val state_ok : verified -> Oc_core.db -> bool
val inputs_ok : verified -> Oc_core.db -> bool
val write : path:string -> verified * string -> unit
val report : verified -> string
