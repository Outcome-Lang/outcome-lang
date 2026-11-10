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


(* the registered function, whether or not OL_GEN is set (for tests) *)
let lookup (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option = List.assoc_opt (k, p) !table

(* per kind, the last program asked for and its function: a server asks for
   the same (physically equal) program every tick *)
let last : (Obj.t * (Obj.t -> Obj.t) option) option array = Array.make 4 None

let slot = function Exec -> 0 | Step -> 1 | Load -> 2 | Dump -> 3

(* a later registration for the same entry point and program wins (the
   Wasm backend registers after a linked module); the cache is cleared *)
let register (k : kind) (ir : Obj.t) (f : Obj.t -> Obj.t) =
  table := ((k, ir), f) :: !table;
  Array.fill last 0 4 None

let find (k : kind) (p : Obj.t) : (Obj.t -> Obj.t) option =
  if not enabled then None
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
  | Gir_tabs -> reference ()
  | Mixed_tabs -> Obj.repr None
  | Native_tabs -> (match find Step p with Some f -> f (Obj.repr (ins, tabs)) | None -> Obj.repr None)
  | No_tabs -> (match find Step p with Some f -> f (Obj.repr (ins, tabs)) | None -> reference ())

let load (p : Obj.t) (ins : Obj.t) (reference : unit -> Obj.t) : Obj.t =
  match find Load p with Some f -> f ins | None -> reference ()

let dump (p : Obj.t) (tabs : Obj.t list) (reference : unit -> Obj.t) : Obj.t =
  match carried tabs with
  | Gir_tabs -> reference ()
  | Mixed_tabs -> Obj.repr None
  | Native_tabs -> (match find Dump p with Some f -> f (Obj.repr tabs) | None -> Obj.repr None)
  | No_tabs -> (match find Dump p with Some f -> f (Obj.repr tabs) | None -> reference ())

(* OL_GEN_KIND=w: the Wasm backend (docs/archive/research/wasm_backend.md). Its
   tick registers here as an [Exec] function (runtime/wasmrt/girwasm.ml);
   ol run then runs full ticks through it (Server.wasm_full,
   runtime/bin/genwasm.ml). *)
let wasm_wanted = match Sys.getenv_opt "OL_GEN_KIND" with Some s -> String.contains s 'w' | None -> false
