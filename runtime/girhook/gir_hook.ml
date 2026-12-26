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

(* Sandboxed execution must never enter the OCaml GIR interpreter. This
   scope also enables registered code when OL_GEN is unset; sandbox hosts
   select Wasm explicitly. Like contexts, it belongs to one serial scheduler. *)
let compiled_only = ref false
let with_compiled_only f =
  let saved = !compiled_only in
  compiled_only := true;
  Fun.protect f ~finally:(fun () -> compiled_only := saved)

let reference_or_none reference = if !compiled_only then Obj.repr None else reference ()

let table : ((kind * Obj.t) * (Obj.t -> Obj.t)) list ref = ref []


(* the registered function, whether or not OL_GEN is set (for tests) *)
let lookup (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option = List.assoc_opt (k, p) !table

(* per kind, the last program asked for and its function: a server asks for
   the same (physically equal) program every tick *)
let last : (Obj.t * (Obj.t -> Obj.t) option) option array = Array.make 4 None

let slot = function Exec -> 0 | Step -> 1 | Load -> 2 | Dump -> 3

(* A serialized multi-instance host scopes every registration and lookup to
   one instance. Identical IR must never select another instance's Wasm store.
   Context switching is stack scoped, including exceptions. It is deliberately
   NOT a concurrent-domain API: one scheduler owns these calls. *)
type context = {
  mutable bindings : ((kind * Obj.t) * (Obj.t -> Obj.t)) list;
  cached : (Obj.t * (Obj.t -> Obj.t) option) option array;
  mutable closed : bool;
}
let context () = { bindings = []; cached = Array.make 4 None; closed = false }
let close_context c = c.closed <- true; c.bindings <- []; Array.fill c.cached 0 4 None
let with_context c f =
  if c.closed then invalid_arg "closed GIR context";
  let saved = !table and saved_last = Array.copy last in
  table := c.bindings;
  Array.blit c.cached 0 last 0 4;
  Fun.protect f ~finally:(fun () ->
    if not c.closed then (c.bindings <- !table; Array.blit last 0 c.cached 0 4);
    table := saved;
    Array.blit saved_last 0 last 0 4)

(* a later registration for the same entry point and program wins (the
   Wasm backend registers after a linked module); the cache is cleared *)
let register (k : kind) (ir : Obj.t) (f : Obj.t -> Obj.t) =
  (* the binding it replaces is dropped, not shadowed: what it held (a Wasm
     instance and its memory) becomes unreachable and is collected, so
     registering the same program again and again does not pile up stores *)
  let key = (k, ir) in
  table := (key, f) :: List.filter (fun (key', _) -> key' <> key) !table;
  Array.fill last 0 4 None

let find (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option =
  if not (enabled || !compiled_only) then None
  else
    match last.(slot k) with
    | Some (q, f) when q == p -> f
    | _ ->
        let f = lookup k p in
        last.(slot k) <- Some (p, f);
        f

(* Carried tables. A compiled load or step returns each table wrapped as
   (mark, array): a block of two fields whose first is [mark], which no
   extracted [gv] value is (every [gv] constructor has at most one field),
   so where a list of tables came from is checked, not assumed: native
   tables go only to compiled code, [gv] tables only to the GIR semantics,
   and anything else is refused (a bail, never a misread). *)
exception Not_native

let mark : Obj.t = Obj.repr (ref "gir native table")

let wrap (a : Obj.t) : Obj.t = Obj.repr (mark, a)

let is_native (t : Obj.t) : bool = Obj.is_block t && Obj.tag t = 0 && Obj.size t = 2 && Obj.field t 0 == mark

let unwrap (t : Obj.t) : Obj.t = if is_native t then Obj.field t 1 else raise Not_native

type tabs = No_tabs | Native_tabs | Gir_tabs | Mixed_tabs

let carried (l : Obj.t list) : tabs =
  match l with
  | [] -> No_tabs
  | _ -> if List.for_all is_native l then Native_tabs else if List.exists is_native l then Mixed_tabs else Gir_tabs

(* the entry points of carried-state code ([GirGen.ir_step], [ir_load],
   [ir_dump]); [reference] runs the GIR semantics, [none] is the [None] of
   the entry point's result *)
let step (p : Obj.t) (ins : Obj.t) (tabs : Obj.t list) (reference : unit -> Obj.t) : Obj.t =
  match carried tabs with
  | Gir_tabs -> reference_or_none reference
  | Mixed_tabs -> Obj.repr None
  | Native_tabs -> (match find Step p with Some f -> f (Obj.repr (ins, tabs)) | None -> Obj.repr None)
  | No_tabs -> (match find Step p with Some f -> f (Obj.repr (ins, tabs)) | None -> reference_or_none reference)

let load (p : Obj.t) (ins : Obj.t) (reference : unit -> Obj.t) : Obj.t =
  match find Load p with Some f -> f ins | None -> reference_or_none reference

let dump (p : Obj.t) (tabs : Obj.t list) (reference : unit -> Obj.t) : Obj.t =
  match carried tabs with
  | Gir_tabs -> reference_or_none reference
  | Mixed_tabs -> Obj.repr None
  | Native_tabs -> (match find Dump p with Some f -> f (Obj.repr tabs) | None -> Obj.repr None)
  | No_tabs -> (match find Dump p with Some f -> f (Obj.repr tabs) | None -> reference_or_none reference)

(* Wasm execution (OL_GEN=1 or OL_GEN=check; --sandbox enables Wasm unconditionally).
   OL_GEN_KIND=w is still accepted for backward compatibility. *)
let wasm_wanted =
  enabled &&
  match Sys.getenv_opt "OL_GEN_KIND" with
  | None | Some "" -> true
  | Some s -> String.contains s 'w'
