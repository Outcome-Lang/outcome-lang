module C = Oc_core
module S = Girshare

let integer n = C.GI (Big_int_Z.big_int_of_int n)
let constant n = C.XConst (integer n)
let pick a = a.(Random.int (Array.length a))
let values = [|C.GU; C.GB true; C.GB false; integer 0; integer 3;
               C.GS "text"; C.GL0 [integer 1; integer 2]; C.GT1 [integer 1; integer 2]|]
let rec expression depth =
  if depth = 0 then pick [|C.XVar (Random.int 7); C.XGlob (Random.int 7); constant (Random.int 4)|]
  else
    let sub () = expression (depth - 1) in
    match Random.int 20 with
    | 0 -> C.XVar (Random.int 7)
    | 1 -> C.XGlob (Random.int 7)
    | 2 -> C.XConst (pick values)
    | 3 -> C.XLet0 (sub (),sub ())
    | 4 -> C.XWith ([sub ();sub ()],sub ())
    | 5 -> C.XIf0 (sub (),sub (),sub ())
    | 6 -> C.XTup [sub ();sub ()]
    | 7 -> C.XProj (2,Random.int 3,sub ())
    | 8 -> C.XInl (sub ())
    | 9 -> C.XInr (sub ())
    | 10 -> C.XCase (sub (),sub (),sub ())
    | 11 -> C.XNil
    | 12 -> C.XCons (sub (),sub ())
    | 13 -> C.XFoldR (C.XConst (C.GL0 [integer 1;integer 2]),sub (),sub ())
    | 14 -> C.XRange (constant 0,constant 3,sub (),sub ())
    | 15 -> C.XWhile (constant 3,sub (),sub (),sub ())
    | 16 -> C.XGLet (sub (),sub ())
    | 17 -> C.XMatchL (sub (),sub (),sub ())
    | 18 -> C.XPrim (C.PBin C.OAdd,[sub ();sub ()])
    | _ -> C.XBail

let () =
  Random.init 193;
  let sharing = S.create () in
  let changed set xs = List.mapi (fun i v -> if S.Ints.mem i set then v else C.GS "changed") xs in
  for _ = 1 to 5000 do
    let e = expression 4 in
    let node = S.intern sharing e in
    S.validate_dependencies node;
    assert (node.expression = e);
    assert ((S.intern sharing e).expression == node.expression);
    for _ = 1 to 8 do
      let globals = List.init 8 (fun _ -> pick values) in
      let locals = List.init 8 (fun _ -> pick values) in
      let before = C.geval globals locals e in
      let after = C.geval (changed node.globals globals) (changed node.locals locals) node.expression in
      assert (before = after)
    done
  done;
  (* XWith resets locals; a nested binder shifts only the free indices. *)
  let node = S.intern sharing (C.XWith ([C.XVar 4], C.XLet0 (constant 2, C.XVar 1))) in
  assert (S.Ints.elements node.locals = [4]);
  S.validate_dependencies node;
  let reject e =
    let node = S.intern sharing e in
    let incomplete = { node with S.locals = S.Ints.empty; globals = S.Ints.empty;
                                 dependencies_checked = false } in
    match S.validate_dependencies incomplete with
    | () -> failwith "verified validator accepted an incomplete dependency set"
    | exception Failure _ -> () in
  reject (C.XGlob 3);
  reject (C.XVar 2);
  reject (C.XLet0 (constant 0, C.XVar 1));
  reject (C.XWith ([C.XVar 4], C.XVar 0));
  reject (C.XRange (constant 0,constant 3,constant 0,C.XVar 4));
  reject (C.XGLet (C.XGlob 3,C.XGlob 0));
  print_endline "GIR sharing: verified covers, rejected incomplete covers, and 40000 free-variable semantic checks agree"
