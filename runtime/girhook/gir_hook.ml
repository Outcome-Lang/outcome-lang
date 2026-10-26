(* Compiled GIR programs, by the entry point and the program they were
   printed from.

   [GirGen.ir_exec], [ir_step], [ir_load] and [ir_dump] are extracted as: the
   function registered for that entry point ([kind]) and a program
   structurally equal to the one asked for, else the GIR semantics
   ([ir_exec_ref], ...). The kind is part of the key because the entry
   points take and return different OCaml types, and two of them can be
   handed the same program (a program with no state relations has a step
   program equal to its tick program). Values cross this module as [Obj.t]
   only because oc_core (which defines the program type) depends on it, not
   the other way round; each registration pairs a kind and a program with
   the function printed from that program for that kind
   (runtime/gen/girprint.ml writes both):
   - [Exec]: value list list list -> value list list list option
   - [Step]: value list list list * Obj.t list -> (value list list list * Obj.t list) option
   - [Load]: value list list list -> Obj.t list option
   - [Dump]: Obj.t list -> value list list list option

   OL_GEN=0 (or unset) disables every registration: the entry points then
   always run the GIR semantics. Generated code is opt-in. *)

type kind = Exec | Step | Load | Dump

let enabled = match Sys.getenv_opt "OL_GEN" with Some ("1" | "check") -> true | _ -> false

let table : ((kind * Obj.t) * (Obj.t -> Obj.t)) list ref = ref []

let register (k : kind) (ir : Obj.t) (f : Obj.t -> Obj.t) = table := ((k, ir), f) :: !table

(* the registered function, whether or not OL_GEN is set (for tests) *)
let lookup (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option = List.assoc_opt (k, p) !table

(* per kind, the last program asked for and its function: a server asks for
   the same (physically equal) program every tick *)
let last : (Obj.t * (Obj.t -> Obj.t) option) option array = Array.make 4 None

let slot = function Exec -> 0 | Step -> 1 | Load -> 2 | Dump -> 3

let find (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option =
  if not enabled then None
  else
    match last.(slot k) with
    | Some (q, f) when q == p -> f
    | _ ->
        let f = lookup k p in
        last.(slot k) <- Some (p, f);
        f
