(* Compile an expression once and reuse it with different environments.
   Check success and failure against the original, named interpreter. *)
open Oc_core

let integer n = VInt (Big_int_Z.big_int_of_int n)
let values = [| VUnit; VBool true; VBool false; integer 0; integer 3;
  VStr "Hi<&"; VPair (integer 2, VStr "field"); VInl (integer 4);
  VInr (VStr "right"); VNil; VCons (integer 1, VCons (integer 2, VNil));
  VCons (integer 1, VUnit) |]
let pick a = a.(Random.int (Array.length a))
let names = [|"x"; "y"; "acc"; "missing"|]
let unary = [|ONot; ONeg; OStrLen; OShow; OEscape; OJoin; OParseInt;
              OChars; OLower; OUpper; OCharLen; OFromByte; ORev|]
let binary = [|OAdd; OSub; OMul; ODiv; OMod; OLt; OLe; OEq; OAnd; OOr;
               OConcat; OPrefix; OSlice; OByte; OFind; OSplit; OSliceChars|]

let rec expression depth =
  if depth = 0 then
    if Random.bool () then EVar (pick names) else EConst (pick values, TUnit)
  else
    let sub () = expression (depth - 1) in
    match Random.int 15 with
    | 0 -> EVar (pick names)
    | 1 -> EConst (pick values, TUnit)
    | 2 -> EUn (pick unary, sub ())
    | 3 -> EBin (pick binary, sub (), sub ())
    | 4 -> EPair (sub (), sub ())
    | 5 -> EFst (sub ())
    | 6 -> ESnd (sub ())
    | 7 -> EInl (TUnit, sub ())
    | 8 -> EInr (TUnit, sub ())
    | 9 -> ECase (sub (), "x", sub (), "y", sub ())
    | 10 -> EIf (sub (), sub (), sub ())
    | 11 -> ELet (pick names, sub (), sub ())
    | 12 -> ENil TUnit
    | 13 -> ECons (sub (), sub ())
    | _ -> EFold (sub (), sub (), "x", "acc", sub ())

let () =
  Random.init 941;
  let total = ref 0 in
  let check e =
    let cx = ["x"; "y"; "acc"] in
    let compiled = cexp cx e in
    for n = 0 to 35 do
      let sv = if n < Array.length values then [values.(n); values.(n); values.(n)]
               else [pick values; pick values; pick values] in
      incr total;
      if ceval sv compiled <> eval (List.combine cx sv) e then
        failwith "reused compiled expression differs from eval"
    done
  in
  List.iter check [
    ECase (EVar "x", "x", EVar "x", "x", EVar "x");
    EIf (EVar "x", EVar "y", EVar "missing");
    ELet ("x", EVar "y", EPair (EVar "x", EVar "acc"));
    EFold (EVar "x", EConst (integer 0, TInt), "y", "acc", EBin (OAdd, EVar "y", EVar "acc"));
    EFold (EVar "x", EVar "y", "x", "acc", EPair (EVar "x", EVar "acc"))
  ];
  Array.iter (fun o -> check (EUn (o, EVar "x"))) unary;
  Array.iter (fun o -> check (EBin (o, EVar "x", EVar "y"))) binary;
  for _ = 1 to 2500 do check (expression 4) done;
  let count = cexp ["text"] (EFold (EUn (OChars, EVar "text"), EConst (integer 0, TInt),
    "c", "n", EBin (OAdd, EVar "n", EConst (integer 1, TInt)))) in
  assert (ceval [VStr (String.make 200_000 'x')] count = Some (integer 200_000));
  Printf.printf "compiled closures: agree with eval on %d reused-environment cases\n" !total
