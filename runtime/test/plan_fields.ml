(* Compiled record projections must agree with the reference interpreter,
   including missing variables, malformed records, and shared subvalues. *)
open Oc_core

let int n = VInt (Big_int_Z.big_int_of_int n)
let checked = ref 0

let check cx sv e =
  incr checked;
  let reference = eval (List.combine cx sv) e in
  let compiled = ceval sv (cexp cx e) in
  if compiled <> reference then failwith "compiled record projection differs from eval"

let rec value depth =
  if depth = 0 then
    match Random.int 5 with
    | 0 -> VUnit | 1 -> VNil | 2 -> VBool (Random.bool ())
    | 3 -> int (Random.int 9) | _ -> VStr "field"
  else
    let a = value (depth - 1) in
    match Random.int 5 with
    | 0 -> VPair (a, a)
    | 1 -> VPair (a, value (depth - 1))
    | 2 -> VCons (a, value (depth - 1))
    | 3 -> VInl a
    | _ -> a

let rec paths depth e =
  if depth = 0 then [e]
  else e :: (paths (depth - 1) (EFst e) @ paths (depth - 1) (ESnd e))

let () =
  Random.init 613;
  let exprs = paths 7 (EVar "x") in
  for _ = 1 to 160 do
    let v = value 7 in
    List.iter (fun e ->
      check ["x"] [v] e;
      check [] [] e;
      check ["saved"] [v] (ELet ("x", EVar "saved", e))) exprs
  done;
  (* Layout records have dozens of fields. Test longer tails, their end,
     and projections past it, both in and outside a fold. *)
  let record = List.fold_right (fun n tail -> VPair (int n, tail))
      (List.init 100 (fun n -> n)) (VStr "end") in
  let e = ref (EVar "x") in
  for _ = 0 to 110 do
    check ["x"] [record] !e;
    check ["x"] [record] (EFst !e);
    check ["xs"; "zero"] [VCons (record, VCons (record, VNil)); int 0]
      (EFold (EVar "xs", EVar "zero", "x", "acc", EFst !e));
    e := ESnd !e
  done;
  (* Fused paths must also work away from slot zero, preserve shadowing,
     and use the ordinary evaluator for a projection rooted in a computation. *)
  List.iter (fun e ->
    check ["pad"; "x"; "tail"] [VUnit; record; VNil] e;
    check ["x"; "x"] [record; VUnit] e;
    check ["x"] [record] (EFst (EPair (e, EConst (VUnit, TUnit))));
    check ["x"] [record] (EFst (EPair (e, EVar "missing")))) exprs;
  (* Direct fused trees allow short environments that named cexp callers
     normally exclude. They must still fail just like teval, not raise. *)
  for slot = 0 to 5 do
    List.iter (fun sv ->
      let v = List.nth_opt sv slot in
      let project n first = Option.bind v (field_value n first) in
      List.iter (fun (tree, expected) ->
        incr checked;
        if fcomp tree sv <> expected then
          failwith "fused slot projection differs from reference fields") [
        FField (0, false, FVar slot), project 0 false;
        FField (0, true, FVar slot), project 0 true;
        FField (7, true, FField (2, true, FVar slot)),
          Option.bind (project 2 true) (field_value 7 true);
        FField (101, false, FVar slot), project 101 false
      ]) [[]; [record]; [VUnit; record]; [record; VNil; VPair (record, record)]]
  done;
  Printf.printf "compiled fields: agree with eval on %d cases\n" !checked
