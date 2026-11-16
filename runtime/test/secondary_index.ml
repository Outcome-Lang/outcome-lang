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
(* Recursive strata run on retained per-relation parts (RecIndex): string
   ids, a cycle, a negated frozen relation, and every kind of write. The
   reference evaluator decides every tick; the parts must stay bounded. *)
let rsource = {|
input ask(rid: int, root: str)
input insert(child: str, parent: str)
input erase(child: str, parent: str)
input set_block(node: str, on: bool)
state edge(child: str, parent: str) { key child, parent. }
state blocked(node: str) { key node. }
view reach(rid: int, node: str)
reach(r, x) :- ask(r, x).
reach(r, y) :- reach(r, x), edge(x, y), not blocked(y).
output found(rid: int, node: str)
found(r, x) :- reach(r, x).
next edge(x, y) :- edge(x, y), not erase(x, y).
next edge(x, y) :- insert(x, y).
view toggled(node: str)
toggled(n) :- set_block(n, _).
next blocked(n) :- blocked(n), not toggled(n).
next blocked(n) :- set_block(n, true).
|}
let rec_used parts = List.fold_left (fun n (_,q) -> n + q.C.rp_size) 0 parts
let recursive_parts () =
  Elab.proving := false;
  let p = (Elab.compile rsource).Elab.prog in
  let s x = C.VStr x in
  let node t k = Printf.sprintf "t%03d-n%d" t k in
  let edge op a b = op,[s a;s b] in
  let seed = C.norm (List.concat (List.init 40 (fun t ->
    [edge "edge" (node t 0) (node t 1); edge "edge" (node t 1) (node t 2); edge "edge" (node t 2) (node t 1)]))
    @ ["blocked",[s (node 7 2)]]) in
  let part name i = List.find_opt (fun (_,q) -> q.C.rp_rel = name) i.C.ist_rec in
  let run budget =
    let reference = ref seed and state = ref (C.ist_new_secondary budget 1000 p seed) and rid = ref 0 in
    let apply ?(root=node 0 0) muts =
      incr rid;
      let ins = C.norm (("ask",[v !rid;s root]) :: muts) in
      let before = !reference in
      let next,want = require (C.tick 1000 p before ins) in
      let st,a,d,out = step !state ins in
      check (out=want && C.ist_db st=next) "recursive tick/state agreement";
      check (a=C.fresh next before && d=C.fresh before next) "recursive exact delta";
      check (List.length st.C.ist_rec <= C.rec_limit) "recursive part entry limit";
      check (rec_used st.C.ist_rec <= budget) "recursive part row budget";
      List.iter (fun (_,q) -> check (q.C.rp_size = List.length q.C.rp_rows) "recursive part row accounting") st.C.ist_rec;
      check (List.length (List.sort_uniq compare (List.map fst st.C.ist_rec)) = List.length st.C.ist_rec)
        "duplicate recursive part";
      reference:=next; state:=st in
    apply []; apply [];
    let first = part "edge" !state in
    apply ~root:(node 39 0) []; apply ~root:"missing" [];
    (match first, part "edge" !state with
     | Some (_,a), Some (_,b) ->
         check (budget >= 120) "part kept beyond its budget";
         check (a == b) "unchanged relation's part was not physically reused";
         check (a.C.rp_rows == C.iget (match (!state).C.ist_c with C.CId (_,m,_,_,_) -> m | _ -> failwith "secondary_index: not on ids")
           (fst (Option.get (part "edge" !state)))) "part does not share the relation's rows"
     | None, None -> check (budget < 120) "selective relation's part was not kept"
     | _ -> failwith "secondary_index: part appeared or vanished without a write");
    let snapshot = !state and snapshot_ref = !reference in
    List.iter (fun muts -> apply (muts ()); apply []; apply ~root:(node 3 0) [])
      [(fun () -> [edge "insert" (node 0 2) (node 0 3)]);                       (* insert *)
       (fun () -> [edge "erase" (node 0 0) (node 0 1)]);                        (* delete *)
       (fun () -> [edge "insert" (node 0 0) (node 0 1)]);                       (* restore *)
       (fun () -> [edge "insert" (node 0 0) (node 0 1)]);                       (* duplicate insert *)
       (fun () -> [edge "erase" (node 0 2) (node 0 3); edge "insert" (node 0 2) (node 0 4)]); (* same-size replacement *)
       (fun () -> ["set_block",[s (node 0 1);C.VBool true]]);                   (* negated relation gains a row *)
       (fun () -> ["set_block",[s (node 0 1);C.VBool false]]);
       (fun () -> ["set_block",[s (node 7 2);C.VBool false]]);                  (* negated relation becomes empty *)
       (fun () -> List.map (fun (_,xs) -> "erase",xs) (List.filter (fun (r,_) -> r="edge") !reference)); (* empty graph *)
       (fun () -> List.map (fun (_,xs) -> "insert",xs) (List.filter (fun (r,_) -> r="edge") seed))];
    (* A fork still answers for its own state. *)
    let _,_,_,old = step snapshot [("ask",[v 900001;s (node 0 0)])] in
    let _,want = require (C.tick 1000 p snapshot_ref [("ask",[v 900001;s (node 0 0)])]) in
    check (old=want && C.ist_db snapshot=snapshot_ref) "recursive fork modified old snapshot";
    (* Random writes among a few nodes: cycles appear and disappear. *)
    for _ = 1 to 300 do
      let n () = node (pick 3) (pick 4) in
      let muts = List.init (pick 3) (fun _ -> match pick 5 with
        | 0 -> edge "erase" (n ()) (n ())
        | 1 -> "set_block",[s (n ());C.VBool (pick 2=0)]
        | _ -> edge "insert" (n ()) (n ())) in
      apply ~root:(n ()) (List.sort_uniq compare muts)
    done;
    let restored = C.ist_with !state seed in
    check (restored.C.ist_rec=[]) "restore retained recursive parts";
    let _,_,_,out = step restored [("ask",[v 900002;s (node 0 0)])] in
    let _,want = require (C.tick 1000 p seed [("ask",[v 900002;s (node 0 0)])]) in
    check (out=want) "recursive restore output";
    check (C.ist_tick {!state with C.ist_fuel=0} [("ask",[v 900003;s (node 0 0)])]=None) "recursive fuel failure changed";
    for fuel = 1 to 6 do
      let ins = [("ask",[v 900004;s (node 0 0)])] in
      check (Option.is_none (C.ist_tick {!state with C.ist_fuel=fuel} ins) = Option.is_none (C.tick fuel p !reference ins))
        "recursive round fuel changed"
    done;
    !state in
  let kept = run 65536 in
  check (part "edge" kept <> None) "default budget kept no recursive part";
  let tight = run 64 in
  check (part "edge" tight = None && rec_used tight.C.ist_rec <= 64) "budget rejection kept the relation";
  let off = run 0 in
  check (off.C.ist_rec=[]) "disabled evaluator kept recursive parts";
  (* A part is only ever made of a sorted list of one relation's facts. *)
  let rows = List.init 40 (fun k -> "r",[v k;v (k mod 5)]) in
  check (C.rpart_make "r" rows true <> None) "sorted relation rows refused";
  List.iter (fun fs -> check (C.rpart_make "r" fs true = None) "malformed part accepted")
    [List.rev rows; ("other",[v 0])::rows; List.hd rows :: rows];
  (match C.rpart_get 65536 [] 3 "r" rows false with
   | Some q, cache ->
       check (q.C.rp_ix = None && List.length cache = 1) "part without index";
       (match C.rpart_get 65536 cache 3 "r" rows true with
        | Some q', cache' -> check (q'.C.rp_ix <> None && q'.C.rp_rows == q.C.rp_rows && List.length cache' = 1) "index added to a kept part"
        | None,_ -> failwith "secondary_index: kept part refused");
       (match C.rpart_get 65536 cache 3 "r" (List.tl rows) false with
        | Some q', cache' -> check (q'.C.rp_rows == List.tl rows && rec_used cache' = 39) "changed rows did not replace the part"
        | None,_ -> failwith "secondary_index: changed part refused");
       check (snd (C.rpart_get 39 [] 3 "r" rows false) = []) "part over budget kept";
       let small = List.filteri (fun k _ -> k < 15) rows in
       let _,c1 = C.rpart_get 65536 [] 3 "r" small false in
       check (List.length c1 = 1) "small part not kept when first seen";
       let _,c2 = C.rpart_get 65536 c1 3 "r" (List.tl small) false in
       check (c2 = []) "changed small part kept its stale entry";
       check (snd (C.rpart_get 65536 [] 3 "r" [] false) = []) "empty part kept"
   | None,_ -> failwith "secondary_index: sorted part refused");
  let cache = ref [] in
  for j = 0 to 99 do
    cache := snd (C.rpart_get 4096 !cache j "r" (List.init 40 (fun k -> "r",[v (j*100+k)])) false);
    check (List.length !cache <= C.rec_limit && rec_used !cache <= 4096) "part cache bound"
  done;
  check (List.length !cache = C.rec_limit) "part cache did not fill to its entry limit";
  Printf.printf "secondary_index: recursive parts agree through inserts, deletes, replacements, empty and restored graphs, negation, 300 random writes, forks, restore, fuel, and budgets 65536/64/0\n"

(* A range guard right after an indexed scan reads the bucket through its
   rows ordered by the guarded column (SecondaryOrder). Every answer is the
   reference evaluator's; the order appears only after enough range reads,
   is dropped by a write, and then waits twice as long. *)
let ordered_source strict = Printf.sprintf {|
input poll(rid: int, queue: int, now: int)
input put(jid: int, queue: int, due: int)
input erase(jid: int)
state job(jid: int, queue: int, due: int) { key jid. }
output ready(rid: int, jid: int)
ready(r, j) :- poll(r, q, now), job(j, q, due), due %s now.
next job(j, q, d) :- job(j, q, d), not put(j, _, _), not erase(j).
next job(j, q, d) :- put(j, q, d).
|} (if strict then "<" else "<=")
let ordered_buckets () =
  Elab.proving := false;
  let entry i = List.find_opt (fun e -> e.C.se_relation = "job") i.C.ist_secondary in
  let ordered i = match entry i with Some e -> e.C.se_order <> None | None -> false in
  let need i = match entry i with Some e -> e.C.se_oneed | None -> -1 in
  let ticks = ref 0 in
  List.iter (fun strict ->
    let p = (Elab.compile (ordered_source strict)).Elab.prog in
    let seed = C.norm (List.init 512 (fun k -> f "job" [k;k mod 8;(k * 37) mod 1000])) in
    let reference = ref seed and state = ref (C.ist_new_secondary 4096 1000 p seed) and rid = ref 0 in
    let apply muts =
      incr rid; incr ticks;
      let ins = C.norm muts in
      let before = !reference in
      let next,want = require (C.tick 1000 p before ins) in
      let s,a,d,out = step !state ins in
      check (out=want && C.ist_db s=next) "ordered bucket: tick/state agreement";
      check (a=C.fresh next before && d=C.fresh before next) "ordered bucket: exact delta";
      accounted 4096 s.C.ist_secondary;
      reference:=next; state:=s in
    let poll q now = apply [f "poll" [!rid+1;q;now]] in
    for j = 0 to 11 do poll (j mod 9) (j * 90) done;
    check (has_index !state) "range program did not promote its equality index";
    check (not (ordered !state)) "buckets ordered before enough range reads";
    for j = 0 to 9 do poll (j mod 9) (j * 111) done;
    check (ordered !state) "buckets were not ordered for the range guard";
    check (need !state = 8) "first order should need eight range reads";
    (* every bound: below all, at a due value, between, above all; a missing queue *)
    List.iter (fun now -> for q = 0 to 8 do poll q now done) [-5;0;1;36;37;38;500;999;1000;1001;1_000_000];
    let snapshot = !state and snapshot_ref = !reference in
    (* a write drops the order; the equality index follows the write *)
    apply [f "put" [3;3;0]; f "poll" [900001;3;10]];
    check (has_index !state && not (ordered !state)) "write should keep the index and drop the order";
    check (need !state = 16) "a dropped order should double its wait";
    for j = 0 to 9 do poll 3 (j * 100) done;
    check (not (ordered !state)) "order rebuilt before its doubled wait";
    for j = 0 to 9 do poll (j mod 8) (j * 100) done;
    check (ordered !state) "order not rebuilt after its doubled wait";
    List.iter (fun muts -> apply muts; for q = 0 to 8 do poll q 400 done)
      [[f "erase" [3]]; [f "put" [9000;2;5]]; [f "put" [9000;2;995]]; [f "erase" [9000]; f "put" [9001;2;5]]; []];
    (* a fork still answers for its own state through its own order *)
    let _,_,_,old = step snapshot [f "poll" [900002;3;400]] in
    let _,want = require (C.tick 1000 p snapshot_ref [f "poll" [900002;3;400]]) in
    check (old=want) "ordered bucket: fork";
    for _ = 1 to 400 do
      match pick 8 with
      | 0 -> apply [f "put" [pick 600;pick 9;pick 1100]]
      | 1 -> apply [f "erase" [pick 600]]
      | 2 -> apply [f "poll" [!rid+1;pick 9;pick 1100]; f "put" [pick 600;pick 9;pick 1100]]
      | _ -> poll (pick 9) (pick 1200 - 50)
    done;
    let restored = C.ist_with !state seed in
    check (restored.C.ist_secondary=[]) "ordered bucket: restore retained cache";
    let _,_,_,out = step restored [f "poll" [900003;1;500]] in
    let _,want = require (C.tick 1000 p seed [f "poll" [900003;1;500]]) in
    check (out=want) "ordered bucket: restore output") [false;true];
  (* the ordered list itself *)
  for _ = 1 to 2000 do
    let os = [C.OBind;C.OSlot 0;C.OBind] in
    let bucket = C.norm (List.init (pick 30) (fun _ ->
      "r",(if pick 12=0 then [v (pick 20)] else [v (pick 20);v 7;(if pick 10=0 then C.VStr "x" else v (pick 15 - 3))]))) in
    let l = C.obuild os 0 bucket in
    let hi = Z.of_int (pick 20 - 4) in
    check (C.orows hi l = List.filter (fun (_,xs) -> match xs with [_;_;C.VInt z] -> Z.leq z hi | _ -> false) bucket)
      "ordered rows are the bucket's rows within the bound"
  done;
  Printf.printf "secondary_index: ordered buckets agree for <= and < guards over %d ticks (bounds, writes, doubled wait, forks, restore) and 2000 ordered lists\n" !ticks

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
  (* A sparse write is followed row by row (SecondaryPatch): the index stays,
     and its rows are the relation's own list after the write. *)
  let shares_rows i = match i.C.ist_c, i.C.ist_secondary with
    | C.CId (t,m,_,_,_), e :: _ -> (match C.tid t "item", e.C.se_table with
        | Some id, Some table -> table.C.secondary_rows == C.iget m id
        | _ -> false)
    | _ -> false in
  apply [f "ask" [0]; f "put" [0;1;200]];
  check (has_index !state) "sparse write dropped the index";
  check (shares_rows !state) "patched index does not share the relation's rows";
  apply [f "ask" [0]]; apply [f "ask" [1]];
  List.iter (fun ins -> apply ins;
      check (has_index !state) "sparse write dropped the index";
      check (shares_rows !state) "patched rows are not the relation's";
      for j=0 to 12 do apply [f "ask" [j mod 17]] done)
    [[f "erase" [1]]; [f "put" [300;15;10]]; [f "put" [2;2;201]];
     [f "put" [2;2;201];f "put" [2;2;201]]; [f "erase" [999]]; [];
     [f "erase" [300]; f "put" [301;15;10]]; [f "put" [1;1;100]]];
  (* A bulk rewrite is not followed row by row: the index is dropped, and
     found again by later reads. *)
  apply (List.init 80 (fun k -> f "put" [k;k mod 16;300]));
  check (not (has_index !state)) "bulk write kept a row-by-row patch";
  for j=0 to 15 do apply [f "ask" [j mod 17]] done;
  check (has_index !state) "index not rebuilt after a bulk write";
  (* A relation written between reads is still promoted, and then follows. *)
  let busy = ref (C.ist_new_secondary 512 1000 p seed) and busy_ref = ref seed in
  let bapply ins =
    let next,want = require (C.tick 1000 p !busy_ref ins) in
    let s,a,d,out = step !busy ins in
    check (out=want && C.ist_db s=next) "written relation: tick/state agreement";
    check (a=C.fresh next !busy_ref && d=C.fresh !busy_ref next) "written relation: exact delta";
    accounted 512 s.C.ist_secondary; busy_ref:=next; busy:=s in
  for j=0 to 19 do
    bapply [f "ask" [j mod 17]]; bapply [f "put" [j;j mod 16;500+j]]; bapply [f "ask" [j mod 16]]
  done;
  check (has_index !busy) "relation written between reads was never promoted";
  (* An index that outgrows its budget is dropped, not kept over it. *)
  let tight = ref (C.ist_new_secondary 256 1000 p seed) and tight_ref = ref seed in
  let tapply ins =
    let next,want = require (C.tick 1000 p !tight_ref ins) in
    let s,_,_,out = step !tight ins in
    check (out=want && C.ist_db s=next) "tight budget: tick/state agreement";
    accounted 256 s.C.ist_secondary; tight_ref:=next; tight:=s in
  for j=0 to 15 do tapply [f "ask" [j mod 17]] done;
  check (has_index !tight) "exact budget did not admit";
  tapply [f "put" [300;15;10]];
  check (not (has_index !tight)) "index grew past its budget";
  tapply [f "ask" [15]];
  (* The patch itself, against a table built from the new rows. *)
  for _ = 1 to 3000 do
    let row () = "r",[v (pick 30);v (pick 4)] in
    let rows = C.norm (List.init (pick 40) (fun _ -> row ())) in
    let adds = C.norm (List.init (pick 4) (fun _ -> row ())) in
    let dels = C.norm (List.init (pick 4) (fun _ -> row ())) in
    match C.table_patch (C.secondary_make 1 rows) (List.length rows) adds dels with
    | None -> failwith "secondary_index: sorted table refused a patch"
    | Some (t',size) ->
        let rows' = C.norm (adds @ List.filter (fun x -> not (List.mem x dels)) rows) in
        check (t'.C.secondary_rows = rows' && size = List.length rows' && t'.C.secondary_sorted) "patched rows and count";
        for key = 0 to 4 do
          check (C.secondary_get t'.C.secondary_buckets (v key) =
            List.filter (fun (_,xs) -> C.guard_lookup 1 (v key) xs) rows') "patched bucket order/duplicates"
        done
  done;
  check (C.table_patch (C.secondary_make 1 [("r",[v 2;v 0]);("r",[v 1;v 0])]) 2 [] [] = None) "unsorted table patched";
  check (C.table_patch (C.secondary_make 1 [("r",[v 1;v 1])]) 1 [("r",[v 2])] [] = None) "row without the indexed column patched";
  check (C.table_patch (C.secondary_make 1 [("r",[v 1;v 1])]) 1 [("r",[v 3;v 0]);("r",[v 2;v 0])] [] = None) "unsorted delta patched";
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
  Printf.printf "secondary_index: 8000 bucket/identity/nested-plan cases; bounded admission, reuse, mutations, forks, restore, fuel, and rejected key candidate agree\n";
  recursive_parts ();
  ordered_buckets ()
