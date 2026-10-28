(* Immutable GIR expressions, shared bottom-up. Keys contain child IDs, so
   hashing an outer node does not repeatedly walk its entire expression.
   Free-local metadata respects each binder; it is used to pass exactly the
   same values to generated helper functions as the original expression. *)
module C = Oc_core
module Ints = Set.Make (Int)

type detail = Plain | Number of int | Projection of int * int | Constant of C.gv | Primitive of C.prim
type info = {
  id : int;
  expression : C.ge;
  size : int;
  locals : Ints.t;
  globals : Ints.t;
  glet : bool;
  mutates : bool;
  mutable uses : int;
  mutable dependencies_checked : bool;
}
module Physical = Hashtbl.Make (struct
  type t = C.ge
  let equal a b = a == b
  let hash = Hashtbl.hash
end)
type t = {
  nodes : ((int * detail * int list), info) Hashtbl.t;
  by_expression : info Physical.t;
}
let create () = { nodes = Hashtbl.create 32768; by_expression = Physical.create 32768 }
let find t e = Physical.find t.by_expression e
(* Extracted from GirDeps.covers_sound. Never trust a dependency set when
   choosing helper parameters or memo keys without checking its cover. *)
let validate_dependencies node =
  if not node.dependencies_checked then begin
    if not (Girdeps.covers (fun i -> Ints.mem i node.globals)
        (fun i -> Ints.mem i node.locals) node.expression) then
      failwith "GIR dependency cover rejected by verified validator";
    node.dependencies_checked <- true
  end
let union field children = List.fold_left (fun a c -> Ints.union a (field c)) Ints.empty children
let unbind n set = Ints.fold (fun i a -> if i < n then a else Ints.add (i - n) a) set Ints.empty

let rec intern t e =
  let go = intern t in
  let tag, detail, children, rebuild =
    let one tag a build = let a = go a in tag, Plain, [a], (fun () -> build a.expression) in
    let two tag a b build = let a = go a and b = go b in
      tag, Plain, [a;b], (fun () -> build a.expression b.expression) in
    let three tag a b c build = let a = go a and b = go b and c = go c in
      tag, Plain, [a;b;c], (fun () -> build a.expression b.expression c.expression) in
    let four tag a b c d build = let a = go a and b = go b and c = go c and d = go d in
      tag, Plain, [a;b;c;d], (fun () -> build a.expression b.expression c.expression d.expression) in
    match e with
    | C.XVar i -> 0, Number i, [], (fun () -> e)
    | C.XGlob i -> 1, Number i, [], (fun () -> e)
    | C.XConst c -> 2, Constant c, [], (fun () -> e)
    | C.XLet0 (a,b) -> two 3 a b (fun a b -> C.XLet0(a,b))
    | C.XWith (es,b) -> let es = List.map go es and b = go b in
        4, Plain, b :: es, (fun () -> C.XWith(List.map (fun x -> x.expression) es,b.expression))
    | C.XIf0 (a,b,c) -> three 5 a b c (fun a b c -> C.XIf0(a,b,c))
    | C.XTup es -> let es = List.map go es in
        6, Plain, es, (fun () -> C.XTup(List.map (fun x -> x.expression) es))
    | C.XProj (n,i,a) -> let a = go a in
        7, Projection(n,i), [a], (fun () -> C.XProj(n,i,a.expression))
    | C.XInl a -> one 8 a (fun a -> C.XInl a)
    | C.XInr a -> one 9 a (fun a -> C.XInr a)
    | C.XCase (a,b,c) -> three 10 a b c (fun a b c -> C.XCase(a,b,c))
    | C.XNil -> 11, Plain, [], (fun () -> e)
    | C.XCons (a,b) -> two 12 a b (fun a b -> C.XCons(a,b))
    | C.XFoldR (a,b,c) -> three 13 a b c (fun a b c -> C.XFoldR(a,b,c))
    | C.XRange (a,b,c,d) -> four 14 a b c d (fun a b c d -> C.XRange(a,b,c,d))
    | C.XWhile (a,b,c,d) -> four 15 a b c d (fun a b c d -> C.XWhile(a,b,c,d))
    | C.XGLet (a,b) -> two 16 a b (fun a b -> C.XGLet(a,b))
    | C.XMatchL (a,b,c) -> three 17 a b c (fun a b c -> C.XMatchL(a,b,c))
    | C.XPrim (p,es) -> let es = List.map go es in
        18, Primitive p, es, (fun () -> C.XPrim(p,List.map (fun x -> x.expression) es))
    | C.XBail -> 19, Plain, [], (fun () -> e)
  in
  let key = tag, detail, List.map (fun c -> c.id) children in
  match Hashtbl.find_opt t.nodes key with
  | Some node -> node.uses <- node.uses + 1; node
  | None ->
      let all = union (fun c -> c.locals) children in
      let locals = match tag, detail, children with
        | 0, Number i, _ -> Ints.singleton i
        | 3, _, [a;b] -> Ints.union a.locals (unbind 1 b.locals)
        | 4, _, _ :: es -> union (fun c -> c.locals) es
        | 10, _, [a;b;c] -> Ints.union a.locals (Ints.union (unbind 1 b.locals) (unbind 1 c.locals))
        | 13, _, [a;b;c] | 17, _, [a;b;c] -> Ints.union a.locals (Ints.union b.locals (unbind 2 c.locals))
        | 14, _, [a;b;c;d] -> Ints.union (union (fun c -> c.locals) [a;b;c]) (unbind 2 d.locals)
        | 15, _, [a;b;c;d] -> Ints.union (Ints.union a.locals b.locals) (Ints.union (unbind 1 c.locals) (unbind 1 d.locals))
        | _ -> all in
      let globals = match tag, detail with
        | 1, Number i -> Ints.singleton i
        | _ -> union (fun c -> c.globals) children in
      let node = { id = Hashtbl.length t.nodes; expression = rebuild ();
        size = 1 + List.fold_left (fun n c -> n + c.size) 0 children;
        locals; globals; glet = tag = 16 || List.exists (fun c -> c.glet) children;
        mutates = (match detail with Primitive (C.PInsRows _) -> true | _ -> false)
          || List.exists (fun c -> c.mutates) children; uses = 1; dependencies_checked = false } in
      Hashtbl.add t.nodes key node;
      Physical.add t.by_expression node.expression node;
      node

let program t p =
  let shared = { C.gp_defs = List.map (fun e -> (intern t e).expression) p.C.gp_defs;
                 gp_main = (intern t p.C.gp_main).expression } in
  if shared <> p then failwith "GIR sharing changed an expression";
  shared
