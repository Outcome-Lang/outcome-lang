(* Scratch buffers have no surface value or address. Both the per-cell and
   write-history layouts use lexical integer bindings. *)
open Ast

let mk p e = { e; pos = p }
let var p x = mk p (EVar x)
let int p n = mk p (EInt n)
let bind p x v body = mk p (ELet (x, v, body))
(* '$' is outside the source identifier alphabet. '%' is reserved for
   temporaries introduced later by the verified surface translator. *)
let private_name p suffix = Printf.sprintf "$stack:%d:%d:%s" p.line p.col suffix

type frame = { slots : string list; capacity : int; read : string; write : string }

let frame p n =
  { slots = List.init n (fun i -> private_name p (string_of_int i)); capacity = n;
    read = private_name p "read"; write = private_name p "write" }

let subscript e = match e.e with
  | EInt i -> Some i
  | EUn ("-", { e = EInt i; _ }) -> Some (Z.neg i)
  | _ -> None

let branch p idx k a b =
  mk p (EIf (mk p (EBin ("==", var p idx, int p k)), a, b))

(* A nested block may refer to its enclosing frame. Its markers are resolved
   when the owning block has been unrolled and all previous writes are known. *)
let outside size i = Z.sign i < 0 || Z.geq i size

let get p f index = match subscript index with
  | Some i when outside (Z.of_int f.capacity) i -> int p Z.zero
  | _ -> mk p (ECall (f.read, [index]))

let guard_index p idx size body =
  let zero = int p Z.zero in
  let lo = mk p (EBin ("<=", zero, var p idx)) and hi = mk p (EBin ("<", var p idx, int p size)) in
  mk p (EIf (mk p (EBin ("&&", lo, hi)), body, zero))

let dense_get p f index =
  let idx = private_name p "index" and zero = int p Z.zero in
  let eq = branch p idx in
  match subscript index with
  | None when f.capacity >= 8 ->
      let lt k a b = mk p (EIf (mk p (EBin ("<", var p idx, int p k)), a, b)) in
      let tree = Oc_core.split_get (var p) lt eq f.capacity Z.zero f.slots zero in
      bind p idx index (guard_index p idx (Z.of_int f.capacity) tree)
  | known ->
      let tree = Oc_core.frame_get (var p) eq known Z.zero f.slots zero in
      (match known with Some _ -> tree | None -> bind p idx index tree)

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

let checked value = mk value.pos (ECall ("%stack_int", [value]))

let rec lower counters stmt rest = match stmt with
  | Local (p, x, v) -> bind p x v rest
  | Return_if (p, test, answer) -> mk p (EIf (test, answer, rest))
  | Put (p, f, index, affine, value) ->
      let known = match affine with
        | Some (counter, offset) ->
            Option.map (fun i -> Oc_core.counter_index i offset) (List.assoc_opt counter counters)
        | None -> subscript index in
      let index = match known with Some i -> int p i | None -> index in
      mk p (ECall (f.write, [index; checked value; rest]))
  | For (p, counter, count, body) ->
      Oc_core.frame_for count (fun i tail ->
        let value = Z.of_int i in
        bind p counter (int p value) (List.fold_right (lower ((counter, value) :: counters)) body tail)) rest

let dense p f body =
  let rec build e = match e.e with
    | ECall (tag, [index]) when tag = f.read -> dense_get e.pos f (build index)
    | ECall (tag, [index; value; rest]) when tag = f.write ->
        let q = e.pos in
        let idx = private_name q "index" and v = private_name q "rhs" in
        let known = subscript index in
        let tail = Oc_core.frame_put (var q) (branch q idx) (bind q) known Z.zero f.slots (var q v) (build rest) in
        let tail = bind q v (build value) tail in
        (match known with Some _ -> tail | None -> bind q idx (build index) tail)
    | _ -> map_expr_children build e in
  List.fold_right (fun name tail -> bind p name (int p Z.zero) tail) f.slots (build body)

(* Entries and the current read index are already-evaluated integer locals.
   An invalid write can stay in the history: no valid read can match it. *)
let history_get p capacity entries index =
  let zero = int p Z.zero and size = Z.of_int capacity in
  let idx = private_name p "lookup" in
  let hit key yes no =
    mk p (EIf (mk p (EBin ("==", var p idx, var p key)), yes, no)) in
  let recent () = Oc_core.recent_get hit (var p) entries zero in
  match subscript index with
  | Some i when outside size i || entries = [] -> zero
  | Some _ -> bind p idx index (recent ())
  | None when entries = [] -> bind p idx (checked index) zero
  | None -> bind p idx (checked index) (guard_index p idx size (recent ()))

let sparse f body =
  let exception Use_dense in
  let dynamic = ref false in
  (* Compare with the parser's existing charges. Bound even a speculative
     plan with many literal reads before constructing its lookup trees. *)
  let dense_cost = ref (3 * f.capacity) and sparse_cost = ref 0 in
  let charge dense sparse =
    dense_cost := !dense_cost + dense;
    sparse_cost := !sparse_cost + sparse;
    if !sparse_cost > 4096 then raise Use_dense in
  let rec build entries e = match e.e with
    | ECall (tag, [index]) when tag = f.read ->
        let literal = subscript index <> None in
        charge (if literal then 1 else 6 * f.capacity + 3)
          ((if literal then 3 else 12) + 5 * List.length entries);
        history_get e.pos f.capacity entries (build entries index)
    | ECall (tag, [index; value; rest]) when tag = f.write ->
        (* A history is bounded by the same maximum as a source frame. The
           aggregate expansion comparison below also covers repeated reads. *)
        let ordinal = List.length entries in
        if ordinal >= 64 then raise Use_dense;
        let literal = subscript index <> None in
        if not literal then dynamic := true;
        charge (8 + (if literal then 1 else 8 * f.capacity)) 6;
        (* A binding only needs freshness along its lexical history. *)
        let local s = private_name e.pos (s ^ string_of_int ordinal) in
        let key = local "key" and v = local "value" in
        let i = build entries index and rhs = build entries value in
        bind e.pos key (checked i) (bind e.pos v rhs (build ((key,v) :: entries) rest))
    | _ -> map_expr_children (build entries) e in
  try
    let result = build [] body in
    if !dynamic && !sparse_cost <= !dense_cost then Some result else None
  with Use_dense -> None

let block p f statements result =
  let body = List.fold_right (lower []) statements result in
  match sparse f body with Some result -> result | None -> dense p f body
