(* Guarded reads must agree even for malformed rows, repeated variables,
   missing outer slots, duplicate facts and nested scans. *)
module C = Oc_core
let ensure b why = if not b then failwith ("read_plan: " ^ why)
let rng = Random.State.make [| 641; 9001 |]
let pick n = Random.State.int rng n
let value () = match pick 4 with
  | 0 -> C.VBool (pick 2=0)
  | 1 -> C.VStr (string_of_int (pick 3))
  | _ -> C.VInt (Z.of_int (pick 4))
let values n = List.init n (fun _ -> value ())
let op () = match pick 5 with
  | 0 -> C.OSkip | 1 -> C.OConst (value ())
  | 2 -> C.OBind | _ -> C.OSlot (pick 7)
let entry fs = Some (C.ready_rows fs, None)
let () =
  let seven = C.VInt (Z.of_int 7) in
  let ops = [C.OBind;C.OBind;C.OSlot 1;C.OSlot 2] in
  ensure (C.guard_of 0 ops = Some (3,C.GuardSlot 0)) "outer slot after repeated local variable";
  let row = [C.VBool true;C.VBool false;C.VBool true;seven] in
  ensure (C.guard_test (C.guard_prepare (C.guard_of 0 ops) [seven]) row) "valid repeated binding rejected";
  let fs = ["r",row;"other",row;"r",row;"r",[]] in
  let scan = C.RScan ("r",entry fs,C.KNone,ops) in
  ensure (List.length (C.read_rexec [scan] [seven])=2) "duplicates/order or relation filter changed";
  ensure (not (C.read_wanted [C.RScan("r",entry fs,C.KSlot 0,ops)])) "indexed scan unnecessarily guarded";
  let accepted = ref 0 in
  for _ = 1 to 20000 do
    let os=List.init (pick 8) (fun _ -> op ()) and sv=values (pick 5) in
    let vs=values (pick 9) and pre=values (pick 4) in
    (match C.exec_cols os (pre@sv) vs with
     | None -> ()
     | Some _ -> incr accepted;
         ensure (C.guard_test (C.guard_prepare (C.guard_of (List.length pre) os) sv) vs) "guard rejected a valid row");
    let fs=List.init 8 (fun i -> (if i=4 then "other" else "r"), if i mod 3=0 then vs else values (pick 9)) in
    let second=List.init (pick 5) (fun _ -> op ()) in
    let tail=if pick 2=0 then [C.RScan("r",entry fs,C.KNone,second)]
      else [C.RNot("r",entry fs,C.KNone,second)] in
    let plan=C.RScan("r",entry fs,C.KNone,os)::tail in
    ensure (C.guarded_rexec plan sv = C.rexec plan sv) "nested execution differed";
    ensure (C.read_rexec plan sv = C.rexec plan sv) "dispatch differed"
  done;
  ensure (!accepted > 100) "random fixture exercised too few valid rows";
  Printf.printf "read_plan: 20000 guard/nested-plan cases, %d accepted rows; malformed rows, repeated variables and duplicates agree\n" !accepted
