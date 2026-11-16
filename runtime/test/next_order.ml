(* Next rules on relation ids are compiled with their literals reordered
   (NextOrder.ord_rule): a key bound by a later literal is read first, then
   the relation it keys is looked up by that key. Reordering is proved to
   give the same facts; here every tick of programs with keys bound by later
   literals, negations, guards, bindings, duplicate rows, empty views and an
   aggregate agrees with the reference evaluator, both with and without
   secondary indexes. The orders the plans take are the expected ones (and
   one that would scan state inside a loop is refused), each next rule's
   reordered form gives the same normalized facts on random maps, and the
   next step recognizes a relation's list as sorted through its secondary
   table (SecondaryTick.sorted_known) instead of normalizing it. *)
module C = Oc_core
let check b msg = if not b then failwith ("next_order: " ^ msg)
let require = function Some x -> x | None -> failwith "next_order: tick bailed"
let v n = C.VInt (Z.of_int n)
let s x = C.VStr x
let f r xs = r, List.map v xs
let rng = Random.State.make [| 4242; 176 |]
let pick n = Random.State.int rng n
let step i ins = let (((st,a),d),o) = require (C.ist_tick i ins) in st,a,d,o

(* bench/apps/sales.ol (a copy): the rule that motivated reordering *)
let sales = {|
input sales(rid: int, account: int)
input set_price(rid: int, oid: int, amount: int)
output total(rid: int, status: int, amount: int)
output acknowledged(rid: int, ok: bool)
state purchase(oid: int, account: int, status: int, amount: int) { key oid. }
view amounts(rid: int, status: int, rows: list<(int, int)>)
amounts(r, s, collect((o, a))) :- sales(r, c), purchase(o, c, s, a).
total(r, s, fold xs from 0 with (x, acc) => acc + x.1) :- amounts(r, s, xs).
view revised(oid: int, amount: int)
revised(o, a) :- set_price(_, o, a), a >= 0, purchase(o, _, _, _).
next purchase(o, c, s, a) :- purchase(o, c, s, a), not revised(o, _).
next purchase(o, c, s, a) :- purchase(o, c, s, _), revised(o, a).
acknowledged(r, true) :- set_price(r, o, _), revised(o, _).
acknowledged(r, false) :- set_price(r, o, _), not revised(o, _).
|}

(* Keys bound by later literals, with negations, guards and a binding that
   can only run once the state row is read; views that are empty on most
   ticks; several rows for one key (duplicates in the next state). *)
let items = {|
input bump(rid: int, k: int, d: int)
input hold(k: int)
input tag(rid: int, k: int, t: str)
input ask(rid: int, k: int)
state item(k: int, n: int, t: str)
state frozen(k: int)
output seen(rid: int, k: int, n: int, t: str)
seen(r, k, n, t) :- ask(r, k), item(k, n, t).
view bumps(k: int, d: int)
bumps(k, d) :- bump(_, k, d).
view retag(k: int, t: str)
retag(k, t) :- tag(_, k, t).
next item(k, n, t) :- item(k, n, t), not bumps(k, _), not retag(k, _).
next item(k, n2, t) :- item(k, n, t), not frozen(k), bumps(k, d), d > 0, n2 = n + d, not retag(k, _).
next item(k, n, t2) :- item(k, n, _), retag(k, t2), n >= 0.
next frozen(k) :- frozen(k).
next frozen(k) :- hold(k).
|}

(* Reading the view first would scan all of [cell] for each of its rows: the
   order must stay. An aggregate next rule is reordered (its input first). *)
let loops = {|
input poke(rid: int, y: int)
input add(rid: int, c: int, x: int)
input ask(rid: int, c: int)
state cell(k: int, x: int)
state seen_x(c: int, x: int)
state tally(c: int, xs: list<int>)
output got(rid: int, xs: list<int>)
got(r, xs) :- ask(r, c), tally(c, xs).
view near(x: int, y: int)
near(x, y) :- poke(_, y), cell(_, x).
next cell(k, x) :- cell(k, x), not near(x, _).
next cell(k, y) :- cell(k, x), near(x, y).
next seen_x(c, x) :- seen_x(c, x).
next seen_x(c, x) :- add(_, c, x).
next tally(c, xs) :- tally(c, xs), not added(c).
view added(c: int)
added(c) :- add(_, c, _).
next tally(c, collect(x)) :- seen_x(c, x), add(_, c, _).
|}

let compile src = Elab.proving := false; (Elab.compile src).Elab.prog

(* The relation each compiled next rule of [rel] reads first. *)
let first_reads (i : C.ist) rel =
  let icn = List.find (fun icn -> icn.C.icn_cn.C.cn_np.C.np_rel = rel) i.C.ist_icp.C.ic_icns in
  List.map (fun ipr -> match ipr.C.ipr_pr.C.pr_plan with
    | C.PScan (r,_,_) :: _ -> r | C.PNot (r,_,_) :: _ -> "not " ^ r | _ :: _ -> "other" | [] -> "copy")
    (icn.C.icn_gens @ icn.C.icn_cands)

(* Random values of a column type; small, so that joins match. *)
let rec value = function
  | C.TInt -> v (pick 6 - 1)
  | C.TStr -> s (string_of_int (pick 3))
  | C.TBool -> C.VBool (pick 2 = 0)
  | C.TUnit -> C.VUnit
  | C.TProd (a,b) -> C.VPair (value a, value b)
  | C.TSum (a,b) -> if pick 2 = 0 then C.VInl (value a) else C.VInr (value b)
  | C.TList t -> List.fold_left (fun acc x -> C.VCons (x, acc)) C.VNil (List.init (pick 3) (fun _ -> value t))

(* Every next rule and candidate rule, reordered, gives the same normalized
   facts on random maps (indexed as the next step indexes them). *)
let same_facts name p =
  let pl = C.iplan_of p in
  let ixr = pl.C.ip_nix in
  let cands = List.concat_map (fun np -> match np.C.np_mode with C.KAnti cs -> cs | _ -> []) pl.C.ip_next in
  let rules = p.C.next_rules @ cands in
  let moved = List.filter (fun r -> C.ord_rule p.C.decls ixr r <> r) rules in
  for _ = 1 to 400 do
    let d = C.norm (List.concat_map (fun dcl ->
      List.init (pick 6) (fun _ -> dcl.C.rname, List.map value dcl.C.rcols)) p.C.decls) in
    let m = C.rm_index ixr (C.build_rmap d) in
    List.iter (fun r ->
      check (C.norm (C.flat_out m (C.ord_rule p.C.decls ixr r)) = C.norm (C.flat_out m r)) (name ^ ": reordered rule's facts"))
      rules
  done;
  List.length moved

(* Ticks against the reference evaluator, with secondary indexes (budget)
   and without (0). *)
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
  (* sales *)
  let p = compile sales in
  let seed = C.norm (List.init 400 (fun o -> f "purchase" [o; o mod 10; o mod 4; 10 + o mod 7])) in
  let gen t = match pick 6 with
    | 0 | 1 -> [f "sales" [t; pick 11]]
    | 2 -> [f "set_price" [t; pick 420; pick 30 - 3]]
    | 3 -> [f "set_price" [t; pick 420; pick 30]; f "sales" [t; pick 10]]
    | 4 -> [f "set_price" [t; pick 420; 5]; f "set_price" [t; pick 420; 6]]
    | _ -> [] in
  let st,reference = agree "sales" p seed gen 600 65536 in
  check (first_reads st "purchase" = ["revised"; "revised"]) "sales: generator should read revised first";
  (* Reads promote purchase's secondary table; after a write, the next step
     finds purchase's list sorted through it. *)
  let st,reference =
    let st = ref st and r = ref reference in
    for t = 1 to 20 do
      let ins = [f "sales" [800000 + t; t mod 10]] in
      let next,want = require (C.tick 1000 p !r ins) in
      let s',_,_,out = step !st ins in
      check (out = want && C.ist_db s' = next) "sales (reads): tick/state agreement";
      st := s'; r := next
    done; !st,!r in
  let has_table i = match C.secondary_find "purchase" i.C.ist_secondary with Some e -> e.C.se_table <> None | None -> false in
  check (has_table st) "sales: no secondary table for purchase";
  let ins = [f "set_price" [900001; 3; 77]] in
  let next,want = require (C.tick 1000 p reference ins) in
  let st,_,_,out = step st ins in
  check (out = want && C.ist_db st = next) "sales (write): tick/state agreement";
  check (has_table st) "sales: write dropped the secondary table";
  (match st.C.ist_c with
   | C.CId (t,m,_,_,_) ->
       let id = Option.get (C.tid t "purchase") in
       check (C.sorted_known st.C.ist_secondary "purchase" (C.iget m id)) "sales: written list not known sorted"
   | _ -> failwith "next_order: sales not on ids");
  check (not (C.sorted_known st.C.ist_secondary "purchase" (List.rev (C.ist_db st)))) "sales: unsorted list known sorted";
  ignore (agree "sales (no secondary)" p seed gen 300 0);
  let moved = same_facts "sales" p in
  check (moved = 1) "sales: exactly the generator should move";
  (* items *)
  let p = compile items in
  let seed = C.norm (List.init 60 (fun k -> "item", [v k; v (k mod 9); s (string_of_int (k mod 3))])
                     @ [f "frozen" [3]; f "frozen" [5]]) in
  let gen t =
    let k () = pick 64 in
    List.concat (List.init (pick 3) (fun _ -> match pick 7 with
      | 0 | 1 -> [f "bump" [t; k (); pick 5 - 1]]
      | 2 -> let k = k () in [f "bump" [t; k; 2]; f "bump" [t; k; 3]]  (* two rows for one key *)
      | 3 -> [("tag", [v t; v (k ()); s (string_of_int (pick 3))])]
      | 4 -> [f "hold" [k ()]]
      | _ -> [f "ask" [t; k ()]])) in
  let st,_ = agree "items" p seed gen 800 65536 in
  check (first_reads st "item" = ["bumps"; "retag"; "bumps"; "retag"]) "items: generators should read their views first";
  ignore (agree "items (no secondary)" p seed gen 400 0);
  let moved = same_facts "items" p in
  check (moved = 2) "items: both generators should move";
  (* loops *)
  let p = compile loops in
  let seed = C.norm (List.init 30 (fun k -> f "cell" [k; k mod 5]) @ List.init 20 (fun k -> f "seen_x" [k mod 4; k])) in
  let gen t = match pick 5 with
    | 0 -> [f "poke" [t; pick 6]]
    | 1 -> [f "add" [t; pick 5; pick 30]]
    | 2 -> [f "add" [t; pick 5; pick 30]; f "add" [t; pick 5; pick 30]; f "ask" [t; pick 5]]
    | 3 -> [f "ask" [t; pick 5]]
    | _ -> [] in
  let st,_ = agree "loops" p seed gen 500 65536 in
  check (List.hd (first_reads st "cell") = "cell") "loops: a state scan inside a loop was introduced";
  check (first_reads st "tally" = ["add"; "added"]) "loops: aggregate generator should read its input first";
  ignore (agree "loops (no secondary)" p seed gen 300 0);
  let moved = same_facts "loops" p in
  check (moved = 1) "loops: only the aggregate generator should move";
  Printf.printf "next_order: reordered next rules agree with the reference over 2900 ticks (keys bound later, negation, guards, bindings, duplicates, empty views, aggregate) and 1200 random maps; a loop over state is refused; written lists are known sorted\n"
