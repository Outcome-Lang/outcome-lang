(* Compiled GIR programs, by the program they were printed from.

   [GirGen.ir_exec] is extracted as: the registered function of a program
   structurally equal to the one asked for, else the GIR semantics
   ([ir_exec_ref]). Values cross this module as [Obj.t] only because
   oc_core (which defines the program type) depends on it, not the other
   way round; each registration pairs a program with the function printed
   from that program, of type [value list list list -> value list list list
   option] (runtime/gen/girprint.ml writes both).

   OL_GEN=0 (or unset) disables every registration: ir_exec then always runs
   the GIR semantics. Generated code is opt-in. *)

let enabled = match Sys.getenv_opt "OL_GEN" with Some ("1" | "check") -> true | _ -> false

let table : (Obj.t * (Obj.t -> Obj.t)) list ref = ref []

let register (ir : Obj.t) (f : Obj.t -> Obj.t) = table := (ir, f) :: !table

(* the last program asked for, and its function: a server asks for the same
   (physically equal) program every tick *)
let last : (Obj.t * (Obj.t -> Obj.t) option) option ref = ref None

let find (p : Obj.t) : (Obj.t -> Obj.t) option =
  if not enabled then None
  else
    match !last with
    | Some (q, f) when q == p -> f
    | _ ->
        let f = List.assoc_opt p !table in
        last := Some (p, f);
        f
