(* Sparse writes must leave full row views unforced and must not retain a
   chain of prior states. Check snapshots and forks as well as final values. *)
module C = Oc_core
let check msg b = if not b then failwith ("persistent_state: " ^ msg)
let require = function Some x -> x | None -> failwith "persistent_state: tick failed"
let v n = C.VInt (Z.of_int n)
let f name xs = name, List.map v xs
let source = {|
input adjust(k: int, delta: int)
input ask(k: int)
state stock(k: int, qty: int)
view changed(k: int, qty: int)
changed(k, q + d) :- adjust(k, d), stock(k, q).
output found(k: int, qty: int)
found(k, q) :- ask(k), stock(k, q).
next stock(k, q) :- stock(k, q), not changed(k, _).
next stock(k, q) :- changed(k, q).
|}
let rows i = match i.C.ist_c with
  | C.CId (t,m,_,_,_) -> (match C.ifind t m "stock" with Some (fs,Some _) -> fs | _ -> failwith "missing index")
  | _ -> failwith "missing carried state"
let step i input = let (((i,a),d),o) = require (C.ist_tick i input) in i,a,d,o

let compiled_snapshots () =
  let p = (Elab.compile (source ^ "\nstate anchor(k: int)\nnext anchor(k) :- anchor(k).\n")).Elab.prog in
  let anchor = f "anchor" [1] and stock n = f "stock" [0; n] in
  let start = C.ist_new 100 p [anchor] in
  let first = C.ist_after_keys ["stock", [0]] start [stock 0] [] in
  let current = ref first and history = Weak.create 100 in
  for j = 0 to Weak.length history - 1 do
    Weak.set history j (Some (!current).C.ist_store);
    current := C.ist_after !current [stock (j+1)] [stock j]
  done;
  let same = C.ist_after !current [] [] in
  check "compiled read-only tick replaced its snapshot" (same.C.ist_store == (!current).C.ist_store);
  check "compiled writes forced the first snapshot" (not (Lazy.is_val first.C.ist_store));
  check "compiled writes forced the latest snapshot" (not (Lazy.is_val same.C.ist_store));
  Gc.full_major ();
  for j = 1 to Weak.length history - 1 do
    check "compiled snapshot retained a previous view" (not (Weak.check history j))
  done;
  let fork = C.ist_after first [] [anchor; stock 0] in
  let conflict = C.ist_after first [stock 1] [] in
  check "duplicate compiled key accepted" (not (C.key_inc_x [stock 1] conflict "stock" [0]));
  check "compiled lookup lost a replacement" (C.ist_first same "stock" [v 0] = [stock 100]);
  check "unindexed relation lookup" (C.ist_first first "anchor" [v 1] = [anchor]);
  (match fork.C.ist_c with
   | C.CIx (_, (_, buckets)) ->
       check "empty compiled key bucket retained" (C.VMap.is_empty buckets)
   | _ -> failwith "missing compiled index");
  check "compiled fork snapshot" (C.ist_db fork = []);
  check "compiled snapshot after a run of writes" (C.ist_db same = [anchor; stock 100]);
  check "old compiled snapshot changed" (C.ist_db first = [anchor; stock 0])

let () =
  compiled_snapshots ();
  let p = (Elab.compile source).Elab.prog in
  let n = 4096 in
  let expected = Array.make n 100 in
  let db a = C.norm (List.init n (fun k -> f "stock" [k; a.(k)])) in
  let seed = db expected in
  let i,_,_,_ = step (C.ist_new 100 p seed) [f "ask" [0]] in
  let i,_,_,_ = step i [f "ask" [1]] in
  let current = ref i and snapshots = ref [] in
  let history = Weak.create 2000 in
  let row_history = Weak.create 2000 in
  for j = 0 to 1999 do
    let before = !current in
    Weak.set history j (Some before);
    Weak.set row_history j (Some (rows before));
    if j mod 500 = 0 then snapshots := (before, Array.copy expected) :: !snapshots;
    let k = (j * 1543) mod n in
    let after,a,d,o = step before [f "adjust" [k;1]] in
    check "exact sparse delta" (a = [f "stock" [k;expected.(k)+1]] && d = [f "stock" [k;expected.(k)]] && o=[]);
    check "table rows were materialized by a keyed write" (not (Lazy.is_val (rows after)));
    check "global state was materialized by a keyed write" (not (Lazy.is_val after.C.ist_store));
    expected.(k) <- expected.(k)+1;
    current := after
  done;
  Gc.full_major ();
  let live = Array.fold_left (fun n x -> n + if x then 1 else 0) 0 (Array.init 2000 (Weak.check history)) in
  check "tick history retained by a snapshot closure" (live <= List.length !snapshots + 2);
  let live_rows = Array.fold_left (fun n x -> n + if x then 1 else 0) 0 (Array.init 2000 (Weak.check row_history)) in
  Printf.printf "persistent_state: live states=%d row views=%d\n%!" live live_rows;
  (* A retained state also keeps its immediate previous map for incremental
     comparisons. That permits two table views per explicit snapshot. *)
  check "table views retained prior deltas" (live_rows <= 2 * List.length !snapshots + 2);
  check "final snapshot" (C.ist_db !current = db expected);
  List.iter (fun (i,values) -> check "old snapshot changed" (C.ist_db i = db values)) !snapshots;
  let unchanged,a,d,_ = step !current [f "ask" [17]] in
  check "read-only tick shares global view" (a=[] && d=[] && unchanged.C.ist_store == (!current).C.ist_store);
  let fork,a,d,_ = step !current [f "adjust" [17;9]] in
  let committed,_,_,out = step !current [f "ask" [17]] in
  check "discarded branch changed original" (out=[f "found" [17;expected.(17)]] && C.ist_db committed = db expected);
  check "fork delta" (a=[f "stock" [17;expected.(17)+9]] && d=[f "stock" [17;expected.(17)]]);
  let fork_values = Array.copy expected in fork_values.(17) <- fork_values.(17)+9;
  check "fork snapshot" (C.ist_db fork = db fork_values);
  (* The server's key validation must also use the retained bucket. *)
  let c = C.cst_new 100 p [] ["stock",[0]] seed in
  let cstep c input = let sp,_ = require (C.cst_tick c input) in sp in
  let c = (cstep c [f "ask" [0]]).C.sp_new in
  let c = (cstep c [f "ask" [1]]).C.sp_new in
  let sp = cstep c [f "adjust" [17;1]] in
  check "server key check forced all rows" (not (Lazy.is_val (rows sp.C.sp_new.C.cs_ist)));
  check "server key check forced snapshot" (not (Lazy.is_val sp.C.sp_new.C.cs_ist.C.ist_store));
  check "valid key refused" (C.key_step sp "stock" [0]);
  let bad = cstep c [f "adjust" [17;1]; f "adjust" [17;2]] in
  check "duplicate first key accepted" (not (C.key_step bad "stock" [0]));
  check "key check agrees with full state" (C.key_step bad "stock" [0] = C.key_check (C.cst_db bad.C.sp_new) "stock" [0]);
  check "failed candidate changed previous snapshot" (C.cst_db c = seed);
  List.iter (fun ks ->
    check "general/composite key checker" (C.key_inc_x [f "stock" [17;101]] sp.C.sp_new.C.cs_ist "stock" ks =
      C.key_inc [f "stock" [17;101]] (C.cst_db sp.C.sp_new) "stock" ks)) [[0;1];[1];[]];
  (* A scan-capable program may still receive only point writes for a long
     time. Its rows are listed from the patched index when first read
     (IncrState.strict_rows), so this cannot build a history of deferred
     merges while waiting for the first scan, and no write forces them. *)
  let scanp = (Elab.compile (source ^ "\ninput list_all(dummy: int)\nfound(k, q) :- list_all(_), stock(k, q).\n")).Elab.prog in
  let small = C.norm (List.init 64 (fun k -> f "stock" [k;100])) in
  let start,_,_,_ = step (C.ist_new 100 scanp small) [f "ask" [0]] in
  let current = ref start and history = Weak.create 200 in
  for j = 0 to 199 do
    Weak.set history j (Some (rows !current));
    let after,_,_,_ = step !current [f "adjust" [17;1]] in
    current := after
  done;
  Gc.full_major ();
  let live_scan = Array.fold_left (fun n x -> n + if x then 1 else 0) 0 (Array.init 200 (Weak.check history)) in
  check "scan table retained deferred update history" (live_scan <= 2);
  check "point writes forced the scanned rows" (not (Lazy.is_val (rows !current)));
  let _,_,_,out = step !current [f "list_all" [0]] in
  check "scan after point writes" (out = C.norm (List.init 64 (fun k -> f "found" [k;if k=17 then 300 else 100])));
  Printf.printf "persistent_state: 2000 keyed writes keep rows deferred; %d retained snapshots, forks and read-only sharing verified\n" live
