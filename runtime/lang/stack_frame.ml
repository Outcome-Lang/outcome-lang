(* Scratch buffers have no surface value or address. Their fixed slots,
   statement locals and temporary indices are ordinary lexical bindings. *)
open Ast

let mk p e = { e; pos = p }
let var p x = mk p (EVar x)
let int p n = mk p (EInt n)
let bind p x v body = mk p (ELet (x, v, body))
(* '$' is outside the source identifier alphabet. '%' is reserved for
   temporaries introduced later by the verified surface translator. *)
let private_name p suffix = Printf.sprintf "$stack:%d:%d:%s" p.line p.col suffix

type frame = { slots : string list; capacity : int }

let frame p n =
  { slots = List.init n (fun i -> private_name p (string_of_int i)); capacity = n }

let subscript e = match e.e with
  | EInt i -> Some i
  | EUn ("-", { e = EInt i; _ }) -> Some (Z.neg i)
  | _ -> None

let branch p idx k a b =
  mk p (EIf (mk p (EBin ("==", var p idx, int p k)), a, b))

let get p f index =
  let idx = private_name p "index" in
  let known = subscript index in
  let tree = Oc_core.frame_get (var p) (branch p idx) known Z.zero f.slots (int p Z.zero) in
  match known with Some _ -> tree | None -> bind p idx index tree

(* Record an affine subscript only when its base is a lexical name. A
   statement local shadowing a counter has a different private name. *)
let counter_subscript env e =
  let index x offset = Option.map (fun id -> id, offset) (List.assoc_opt x env) in
  match e.e with
  | EVar x -> index x Z.zero
  | EBin ("+", { e = EVar x; _ }, { e = EInt offset; _ }) -> index x offset
  | _ -> None

type statement =
  | Put of pos * frame * expr * (string * Z.t) option * expr
  | Local of pos * string * expr
  | For of pos * string * int * statement list
  | Return_if of pos * expr * expr

let rec lower counters stmt rest = match stmt with
  | Local (p, x, v) -> bind p x v rest
  | Return_if (p, test, answer) -> mk p (EIf (test, answer, rest))
  | Put (p, f, index, affine, value) ->
      let idx = private_name p "index" and v = private_name p "rhs" in
      let known = match affine with
        | Some (counter, offset) ->
            Option.map (fun i -> Oc_core.counter_index i offset) (List.assoc_opt counter counters)
        | None -> subscript index in
      let body = Oc_core.frame_put (var p) (branch p idx) (bind p) known Z.zero f.slots (var p v) rest in
      let checked = mk value.pos (ECall ("%stack_int", [value])) in
      let body = bind p v checked body in
      (match known with Some _ -> body | None -> bind p idx index body)
  | For (p, counter, count, body) ->
      Oc_core.frame_for count (fun i tail ->
        let value = Z.of_int i in
        bind p counter (int p value) (List.fold_right (lower ((counter, value) :: counters)) body tail)) rest

let block p f statements result =
  let body = List.fold_right (lower []) statements result in
  List.fold_right (fun name tail -> bind p name (int p Z.zero) tail) f.slots body
