(* Secondary indexes are only a performance cache. Exercise the extracted
   identity shortcut, exact bucket semantics, admission limits, and carried
   state mutations/rollback against the reference evaluator. *)
module C = Oc_core
let check b msg = if not b then failwith ("secondary_index: " ^ msg)
let require = function Some x -> x | None -> failwith "secondary_index: tick bailed"
let v n = C.VInt (Z.of_int n)
let f r xs = r, List.map v xs
let rng = Random.State.make [| 99231; 711 |]
let pick n = Random.State.int rng n
let value () = match pick 10 with
  | 0 -> C.VBool (pick 2=0) | 1 -> C.VStr (string_of_int (pick 5))
  | 2 -> C.VPair (v (pick 3),C.VBool (pick 2=0))
  | 3 -> C.VInl (v (pick 3)) | 4 -> C.VInr (v (pick 3))
  | 5 -> C.VCons (v (pick 3),C.VNil) | 6 -> C.VUnit
  | _ -> v (pick 8)
let values n = List.init n (fun _ -> value ())
let accounted budget cache =
  check (List.length cache <= 8) "relation entry limit";
  check (C.secondary_used cache <= budget) "indexed row budget";
  check (List.length (List.sort_uniq compare (List.map (fun e -> e.C.se_relation) cache)) = List.length cache)
    "duplicate relation entry";
  List.iter (fun e -> check (e.C.se_size = match e.C.se_table with
    | None -> 0 | Some t -> List.length t.C.secondary_rows) "row accounting") cache
let promote budget r col fs cache =
  let c = ref cache and t = ref None in
  for _ = 1 to 12 do
    let table,next = C.secondary_obtain budget r col fs !c in
    t:=table; c:=next; accounted budget !c
  done; !t,!c
let has_index i = List.exists (fun e -> e.C.se_table <> None) i.C.ist_secondary
let step i ins = let (((s,a),d),o) = require (C.ist_tick i ins) in s,a,d,o
let source = {|
input ask(owner: int)
input put(id: int, owner: int, qty: int)
input erase(id: int)
state item(id: int, owner: int, qty: int) { key id. }
output found(id: int, qty: int)
found(id, qty) :- ask(owner), item(id, owner, qty).
next item(id, owner, qty) :- item(id, owner, qty), not put(id, _, _), not erase(id).
next item(id, owner, qty) :- put(id, owner, qty).
|}
let () =
  (* Random buckets include malformed rows, mixed value types, duplicate
     facts and other relation names. Compare lists, not sets. *)
  for _ = 1 to 8000 do
    let col = pick 5 in
    let row = "r",values (pick 6) in
    let fs = row :: (List.init 12 (fun j -> (if j mod 4=0 then "other" else "r"),values (pick 6))) @ [row] in
    let table = C.secondary_make col fs in
    let key = value () in
    check (C.secondary_get table.C.secondary_buckets key =
      List.filter (fun (_,xs) -> C.guard_lookup col key xs) fs) "bucket order/duplicates";
    let copied = List.map (fun (r,xs) -> (String.sub (r ^ "!") 0 (String.length r)),List.map Fun.id xs) fs in
    List.iter (fun other -> check (C.secondary_same fs other = C.facts_eqb fs other) "identity realization")
      [fs;copied;List.rev fs;("r",[v 999])::fs;[]];
    let ops = List.init col (fun _ -> C.OBind) @ [C.OConst key] in
    let scan = C.RScan ("r",Some (C.ready_rows fs,None),C.KNone,ops) in
    let indexed = C.SIndexed ("r",C.GuardConst key,ops,table) in
    let tail = C.RNot ("other",Some (C.ready_rows fs,None),C.KNone,ops) in
    check (C.secondary_exec [indexed;C.SOrd tail] [] = C.rexec [scan;tail] []) "indexed nested execution";
    let slotops = [C.OBind;C.OSlot 1] in
    let t = C.secondary_make 1 fs in
    let s = C.RScan ("r",Some (C.ready_rows fs,None),C.KNone,slotops) in
    List.iter (fun sv -> check (C.secondary_exec [C.SIndexed ("r",C.GuardSlot 0,slotops,t)] sv = C.rexec [s] sv)
      "outer slots/missing slots") [[];[key]];
    check (C.secondary_checked (col+1) fs (Some table)=None) "wrong indexed column accepted";
    check (C.secondary_checked col (("r",[v 999])::fs) (Some table)=None) "stale table accepted"
  done;
  let rows n cardinal = List.init n (fun k -> f "r" [k;k mod cardinal;100]) in
  let fs = rows 256 16 in
  let t,c = promote 512 "r" 1 fs [] in
  check (Option.is_some t) "unchanged selective table was not promoted";
  let reused,c' = C.secondary_obtain 512 "r" 1 fs c in
  check (Option.get reused == Option.get t) "index not physically reused";
  let wrongcol,c'' = C.secondary_obtain 512 "r" 0 fs c' in
  check (wrongcol=None && c''=c') "one-column policy";
  List.iter (fun (budget,fs) -> let t,c = promote budget "r" 1 fs [] in
    check (t=None && C.secondary_used c=0) "admission should have declined")
    [0,fs;128,fs;512,rows 127 16;512,rows 256 3];
  let cache = ref [] in
  for j=0 to 11 do
    let _,c = promote 1024 ("r"^string_of_int j) 1 (rows 128 16) !cache in cache:=c
  done;
  check (List.length !cache=8 && C.secondary_used !cache=1024) "relation eviction / full budget";
  let current = ref c in
  for j=0 to 30 do
    let changed = f "r" [j+999;0;100]::List.tl fs in
    let t,c = C.secondary_obtain 512 "r" 1 changed !current in
    check (t=None) "rapidly changing rows promoted"; current:=c
  done;
  Elab.proving := false;
  let p = (Elab.compile source).Elab.prog in
  let seed = C.norm (List.init 256 (fun k -> f "item" [k;k mod 16;100])) in
  let reference = ref seed and state = ref (C.ist_new_secondary 512 1000 p seed) in
  let apply ins =
    let before = !reference in
    let next,want = require (C.tick 1000 p before ins) in
    let s,a,d,out = step !state ins in
    check (out=want && C.ist_db s=next) "reference tick/state agreement";
    check (a=C.fresh next before && d=C.fresh before next) "exact delta";
    accounted 512 s.C.ist_secondary;
    reference:=next; state:=s in
  for j=0 to 15 do apply [f "ask" [j mod 17]] done;
  check (has_index !state) "production read plan did not promote";
  let snapshot = !state in
  let original_table = (List.hd snapshot.C.ist_secondary).C.se_table in
  apply [f "ask" [999]];
  check ((List.hd (!state).C.ist_secondary).C.se_table = original_table) "miss dropped index";
  apply [f "ask" [0]; f "put" [0;1;200]];
  check (not (has_index !state)) "write failed to invalidate";
  apply [f "ask" [0]]; apply [f "ask" [1]];
  List.iter (fun ins -> apply ins; for j=0 to 12 do apply [f "ask" [j mod 17]] done)
    [[f "erase" [1]]; [f "put" [300;15;10]]; [f "put" [2;2;201]];
     [f "put" [2;2;201];f "put" [2;2;201]]; [f "erase" [999]]; []];
  let _,_,_,oldout = step snapshot [f "ask" [0]] in
  let _,wantold = require (C.tick 1000 p seed [f "ask" [0]]) in
  check (oldout=wantold && C.ist_db snapshot=seed) "fork modified old snapshot";
  let restored = C.ist_with !state seed in
  check (restored.C.ist_secondary=[]) "restore retained cache";
  let _,_,_,out = step restored [f "ask" [0]] in
  check (out=wantold) "restore output";
  check (C.ist_tick {snapshot with C.ist_fuel=0} [f "ask" [0]]=None) "fuel failure changed";
  let off = ref (C.ist_new_secondary 0 1000 p seed) in
  for _=1 to 16 do let s,_,_,_ = step !off [f "ask" [0]] in off:=s done;
  check ((!off).C.ist_secondary=[]) "disabled evaluator retained cache";
  (* Discard a candidate that violates the server key. Original carried
     index must remain valid when its candidate state is rejected. *)
  let c = ref (C.cst_new_config true 512 1000 p [] ["item",[0]] seed) in
  for _=1 to 16 do let sp,_ = require (C.cst_tick !c [f "ask" [0]]) in c:=sp.C.sp_new done;
  check (has_index (!c).C.cs_ist) "server did not promote";
  let bad,_ = require (C.cst_tick !c [f "put" [0;1;200]; f "put" [0;2;300]]) in
  check (not (C.key_step bad "item" [0])) "invalid candidate key accepted";
  let _,out = require (C.cst_tick !c [f "ask" [0]]) in
  check (out=wantold && C.cst_db !c=seed) "rejected candidate damaged indexed state";
  List.iter (fun (s,n) -> Unix.putenv "OL_SECONDARY_INDEX_ROWS" s;
    check (Secondary_config.rows ()=n) "runtime budget parser") ["0",0;"2048",2048];
  List.iter (fun s -> Unix.putenv "OL_SECONDARY_INDEX_ROWS" s;
    check (try ignore (Secondary_config.rows ()); false with Invalid_argument _ -> true) "invalid budget accepted")
    ["-1";"junk";"999999999999999999999999999999999"];
  Printf.printf "secondary_index: 8000 bucket/identity/nested-plan cases; bounded admission, reuse, mutations, forks, restore, fuel, and rejected key candidate agree\n"
