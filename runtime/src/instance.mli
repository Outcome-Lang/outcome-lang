(* Sandboxed instances for a SINGLE serialized scheduler. No ports, network
   effects, client sockets, process-global server callbacks, or shared database.
   Admission is external: pass only a strictly admitted program. Wasm initialize
   runs in a private registry; ticks execute only compiled Wasm, with input,
   state and outcome checks before commit. There is no reference evaluation.
   A quota/storage failure permanently stops this instance, not its neighbours.
   This is language isolation, not a separate OCaml heap or native crash domain. *)
type identity = { tenant : string; deployment : string }
type t
(* admitted_bounds must come from the operator artifact loader, already bound
   to this exact program/compiler/limits. Never accept it from tenant input. *)
val create : initialize:(unit -> unit) -> ?db_path:string -> ?admitted_bounds:Server.sbox -> identity:identity ->
  limits:Server.limits -> tick_limit:int -> Elab.program -> t
val identity : t -> identity
val next_rid : t -> int
(* The status and text to answer an event with that is past the platform's
   limits (OL_MAX_FIELDS form fields, headers or cookies), before a tick is
   spent on it. [event_inputs] gives such an event no facts. *)
val refused : Oc_core.event -> (int * string) option
val event_inputs : t -> Oc_core.event -> Oc_core.db
val tick : t -> rid:int -> Oc_core.db -> (Oc_core.db, string) result
val close : t -> unit
val stopped : t -> bool
