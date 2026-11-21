(* Rules of nonrecursive strata run on relation ids with their literals
   reordered (NextOrder.sord_rule, IdMap.sp_prs): an input read last is read
   first, then relations are looked up by its keys. Reordering is proved to
   give the same facts; here every tick of programs with inputs read last,
   negations, guards, an aggregate, views and writes agrees with
   the reference evaluator, with and without secondary indexes. The plans
   take the expected orders (and orders that would scan an unindexed
   relation in a loop are refused), every stratum rule's reordered form
   gives the same normalized facts on random maps, and the reordered join
   promotes a secondary index on the column it now looks up. *)
module C = Oc_core
let check b msg = if not b then failwith ("stratum_order: " ^ msg)
let require = function Some x -> x | None -> failwith "stratum_order: tick bailed"
let v n = C.VInt (Z.of_int n)
let s x = C.VStr x
let f r xs = r, List.map v xs
let rng = Random.State.make [| 4242; 227 |]
let pick n = Random.State.int rng n
let step i ins = let (((st,a),d),o) = require (C.ist_tick i ins) in st,a,d,o

(* bench/apps/join_bad.ol, with writes: the request is read last. *)
let join = {|
input lookup(rid: int, cid: int)
input buy(rid: int, oid: int, cid: int, pid: int)
input drop(rid: int, oid: int)
output bought(rid: int, oid: int, name: str)
state customer(cid: int, region: int)
state purchase(oid: int, cid: int, pid: int)
state product(pid: int, name: str)
bought(r, o, n) :- purchase(o, c, p), product(p, n), customer(c, _), lookup(r, c).
view dropped(oid: int)
dropped(o) :- drop(_, o).
next customer(c, g) :- customer(c, g).
next product(p, n) :- product(p, n).
next purchase(o, c, p) :- purchase(o, c, p), not dropped(o).
next purchase(o, c, p) :- buy(_, o, c, p).
|}

(* Inputs read last behind negations, guards and an aggregate;
   a view read by first key; rules whose order must stay (a view of two
   rules stays a view; a view of one rule is inlined into its readers, so
   [near] reads [item] by its bound column). *)
let items = {|
input ask(rid: int, k: int)
input put(rid: int, k: int, n: int, t: str)
input hold(k: int)
input near_to(rid: int, b: int)
state item(k: int, n: int, t: str)
state frozen(k: int)
output seen(rid: int, k: int, n: int, t: str)
output doubled(rid: int, k: int, n: int)
output tags(rid: int, ts: list<str>)
output pairs(rid: int, k: int, b: int)
output wide(rid: int, a: int, b: int)
output near(rid: int, k: int, b: int)
view score(k: int, n: int)
score(k, n) :- item(k, n, _), n > 0.
score(k, 0) :- frozen(k).
view pos(k: int, n: int)
pos(k, n) :- item(k, n, _), n > 0.
near(r, k, b) :- pos(k, b), near_to(r, b).
seen(r, k, n, t) :- item(k, n, t), not frozen(k), n >= 0, ask(r, k).
doubled(r, k, n2) :- item(k, n, _), n2 = n + n, score(k, _), ask(r, k).
tags(r, collect(t)) :- item(k, _, t), ask(r, k).
pairs(r, k, b) :- score(k, b), item(k, _, _), near_to(r, b).
wide(r, a, b) :- score(a, b), near_to(r, a).
next item(k, n, t) :- item(k, n, t), not putk(k).
next item(k, n, t) :- put(_, k, n, t).
view putk(k: int)
putk(k) :- put(_, k, _, _).
next frozen(k) :- frozen(k).
next frozen(k) :- hold(k).
|}

let compile src = Elab.proving := false; (Elab.compile src).Elab.prog

(* The relation each compiled rule of the stratum defining [rel] reads first, on ids. *)
let first_reads (i : C.ist) rel =
  let isp = List.find (fun isp -> List.mem rel isp.C.is_sp.C.sp_heads) i.C.ist_icp.C.ic_isps in
  List.map (fun pr -> match pr.C.pr_plan with
    | C.PScan (r,_,_) :: _ -> r | C.PNot (r,_,_) :: _ -> "not " ^ r | _ :: _ -> "other" | [] -> "copy")
    (List.filter (fun pr -> pr.C.pr_head = rel) isp.C.is_prs)

let expect_first (i : C.ist) rel want msg =
  let got = first_reads i rel in
  if got <> want then failwith (Printf.sprintf "stratum_order: %s (got [%s], wanted [%s])" msg (String.concat "; " got) (String.concat "; " want))

let rec value = function
  | C.TInt -> v (pick 6 - 1)
  | C.TStr -> s (string_of_int (pick 3))
  | C.TBool -> C.VBool (pick 2 = 0)
  | C.TUnit -> C.VUnit
  | C.TProd (a,b) -> C.VPair (value a, value b)
  | C.TSum (a,b) -> if pick 2 = 0 then C.VInl (value a) else C.VInr (value b)
  | C.TList t -> List.fold_left (fun acc x -> C.VCons (x, acc)) C.VNil (List.init (pick 3) (fun _ -> value t))

(* Every rule of a nonrecursive stratum, reordered as the plan on ids
   reorders it, gives the same normalized facts on random maps (indexed as
   the stratum indexes them); the names of the rules' heads that move. *)
let same_facts name p =
  let pl = C.iplan_of p in
  let nh = pl.C.ip_nh in
  let moved = ref [] in
  List.iter (fun sp ->
    if not sp.C.sp_own then begin
      let ixr = C.sp_ixr nh sp in
      List.iter (fun r -> if C.sord_rule p.C.decls nh ixr r <> r then moved := r.C.head :: !moved) sp.C.sp_rules;
      for _ = 1 to 300 do
        let d = C.norm (List.concat_map (fun dcl ->
          List.init (pick 6) (fun _ -> dcl.C.rname, List.map value dcl.C.rcols)) p.C.decls) in
        let m = C.rm_index ixr (C.build_rmap d) in
        List.iter (fun r ->
          check (C.norm (C.flat_out m (C.sord_rule p.C.decls nh ixr r)) = C.norm (C.flat_out m r))
            (name ^ ": reordered rule's facts"))
          sp.C.sp_rules
      done
    end) pl.C.ip_strata;
  List.sort compare !moved

let agree name p seed (gen : int -> C.db) n budget =
  let reference = ref seed and state = ref (C.ist_new_secondary budget 1000 p seed) in
  for t = 1 to n do
    let ins = C.norm (gen t) in
    let before = !reference in
    let next,want = require (C.tick 1000 p before ins) in
    let st,a,d,out = step !state ins in
    check (out = want && C.ist_db st = next) (name ^ ": tick/state agreement");
    check (a = C.fresh next before && d = C.fresh before next) (name ^ ": exact delta");
    reference := next; state := st
  done;
  !state, !reference

let () =
  (* join *)
  let p = compile join in
  let seed = C.norm (List.init 40 (fun c -> f "customer" [c; c mod 3])
                     @ List.init 10 (fun q -> ("product", [v q; s ("p" ^ string_of_int q)]))
                     @ List.init 300 (fun o -> f "purchase" [o; o mod 40; o mod 12])) in
  let gen t = match pick 6 with
    | 0 | 1 | 2 -> [f "lookup" [t; pick 44]]
    | 3 -> [f "buy" [t; 300 + pick 60; pick 44; pick 12]; f "lookup" [t; pick 44]]
    | 4 -> [f "drop" [t; pick 360]]
    | _ -> [] in
  let st,reference = agree "join" p seed gen 600 65536 in
  expect_first st "bought" ["lookup"] "join: the request should be read first";
  (* Lookups only: the reordered join reads purchase by its bound customer
     column, so a secondary table is promoted for it. *)
  let st =
    let st = ref st and r = ref reference in
    for t = 1 to 20 do
      let ins = [f "lookup" [700000 + t; t mod 40]] in
      let next,want = require (C.tick 1000 p !r ins) in
      let s',_,_,out = step !st ins in
      check (out = want && C.ist_db s' = next) "join (reads): tick/state agreement";
      st := s'; r := next
    done; !st in
  (match C.secondary_find "purchase" st.C.ist_secondary with
   | Some e -> check (e.C.se_table <> None && e.C.se_column = 1) "join: no secondary table on purchase's customer column"
   | None -> failwith "stratum_order: join: purchase not in the secondary cache");
  ignore (agree "join (no secondary)" p seed gen 300 0);
  check (same_facts "join" p = ["bought"]) "join: exactly the join should move";
  (* bench/apps/join_good.ol's order is kept as written. *)
  let good = compile {|
input lookup(rid: int, cid: int)
output bought(rid: int, oid: int, name: str)
state customer(cid: int, region: int) { key cid. keep. }
state purchase(oid: int, cid: int, pid: int) { key oid. keep. }
state product(pid: int, name: str) { key pid. keep. }
bought(r, o, n) :- lookup(r, c), customer(c, _), purchase(o, c, p), product(p, n).
|} in
  check (same_facts "join (good)" good = []) "join (good): the written order should stay";
  (* items *)
  let p = compile items in
  let seed = C.norm (List.init 50 (fun k -> "item", [v k; v (k mod 7 - 1); s (string_of_int (k mod 3))])
                     @ [f "frozen" [3]; f "frozen" [5]]) in
  let gen t =
    let k () = pick 54 in
    List.concat (List.init (pick 3) (fun _ -> match pick 6 with
      | 0 -> [("put", [v t; v (k ()); v (pick 9 - 2); s (string_of_int (pick 3))])]
      | 1 -> [f "hold" [k ()]]
      | 2 -> [f "near_to" [t; pick 7]]
      | _ -> [f "ask" [t; k ()]])) in
  let st,_ = agree "items" p seed gen 800 65536 in
  expect_first st "seen" ["ask"] "items: seen should read ask first";
  expect_first st "doubled" ["ask"] "items: doubled should read ask first";
  expect_first st "tags" ["ask"] "items: the aggregate should read ask first";
  expect_first st "pairs" ["score"] "items: pairs would look score up by an unindexed column: keep";
  expect_first st "wide" ["score"] "items: wide would look an unindexed view up by key: keep";
  expect_first st "near" ["near_to"] "items: near (an inlined view) should read near_to first";
  ignore (agree "items (no secondary)" p seed gen 400 0);
  check (same_facts "items" p = ["doubled"; "near"; "seen"; "tags"]) "items: exactly seen, doubled, tags and near should move";
  Printf.printf "stratum_order: reordered stratum rules agree with the reference over 2120 ticks (inputs read last, negation, guards, an aggregate, views kept and inlined, writes) and random maps; loops over unindexed relations are refused; the reordered join promotes a secondary index\n"
