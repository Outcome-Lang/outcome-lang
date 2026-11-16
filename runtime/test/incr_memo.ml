(* Production carried-cache reuse, invalidation, restore and fuel behavior.
   Recursive strata read retained per-relation parts (RecIndex, ist_rec);
   the whole-list memo (IncrMemo) is still checked for fuel behavior. *)
module C = Oc_core
let v n = C.VInt (Z.of_int n)
let f r xs = r, List.map v xs
let require = function Some x -> x | None -> failwith "incr_memo: unexpected bail"
let check s b = if not b then failwith ("incr_memo: " ^ s)
let source = {|
input ask(id: int, root: int)
input put(a: int, b: int)
input drop(a: int, b: int)
state edge(a: int, b: int)
view reach(id: int, node: int)
reach(i, x) :- ask(i, x).
reach(i, y) :- reach(i, x), edge(x, y).
output found(id: int, node: int)
found(i, x) :- reach(i, x).
next edge(a, b) :- edge(a, b), not drop(a, b).
next edge(a, b) :- put(a, b).
|}
let cache i = match i.C.ist_c with C.CId (_,_,_,_,k) -> k | _ -> C.RMap.empty
let entry i = List.find_opt (fun (_,q) -> q.C.rp_rel = "edge") i.C.ist_rec
let () =
  let p = (Elab.compile source).Elab.prog in
  let seed = C.norm [f "edge" [0;1]; f "edge" [1;2]; f "edge" [2;1]; f "edge" [8;9]] in
  let reference = ref seed and carried = ref (C.ist_new 100 p seed) and count = ref 0 in
  let step mutations =
    incr count;
    let ins = C.norm (f "ask" [!count;0] :: mutations) in
    let s,o = require (C.tick 100 p !reference ins) in
    let (((i,a),d),o') = require (C.ist_tick !carried ins) in
    check "state/output/delta agreement"
      (s=(C.ist_db i) && o=o' && a=C.fresh s !reference && d=C.fresh !reference s);
    reference:=s; carried:=i in
  step []; step [];
  let _,before = require (entry !carried) in
  step [];
  let _,after = require (entry !carried) in
  check "unchanged part is physically reused" (before == after);
  let events = [
    [f "put" [2;3]]; []; [f "drop" [0;1]]; []; [f "put" [0;1]]; [];
    [f "put" [0;1]]; []; [f "drop" [2;3];f "put" [2;4]]; []] in
  for _ = 1 to 4 do List.iter step events done;
  step (List.map (fun (_,xs) -> "drop",xs) !reference);
  step [];
  check "empty indexed relation evicts stale entry" (entry !carried=None);
  step (List.map (fun (_,xs) -> "put",xs) seed); step [];
  let k = cache !carried in
  let recursive = List.find C.reads_own p.C.strata in
  let db = C.norm (f "ask" [777;0] :: !reference) in
  List.iter (fun fuel ->
    let got,_ = C.saturate_memo fuel recursive db k in
    check "fuel and failure behavior" (got=C.saturate_x fuel recursive db)) [0;1;2;3;10];
  carried := C.ist_with !carried seed; reference := seed;
  check "restore clears cache" (C.RMap.is_empty (cache !carried) && (!carried).C.ist_rec = []);
  step []; step [];
  (* Two independently carried databases must not share stale entries. *)
  let other = C.ist_new 100 p [f "edge" [0;99]] in
  let (((other,_),_),_) = require (C.ist_tick other [f "ask" [900;0]]) in
  let (((other,_),_),out) = require (C.ist_tick other [f "ask" [901;0]]) in
  check "independent evaluator" (List.mem (f "found" [901;99]) out);
  check "independent cache" (entry other <> entry !carried);
  Printf.printf "incr_memo: %d differential ticks, physical reuse, eviction, restore, isolation and fuel passed\n" !count
