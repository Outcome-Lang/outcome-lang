(* count(), sum(e), min(e) and max(e) (Elab.expand_aggregates) count every
   solution of the body, also when solutions share a value: on random orders,
   with many equal prices, each aggregate equals the same aggregate computed
   here over the list of matching facts. *)

module C = Oc_core

let src =
  {|input ev(rid: int)
state order(id: int, cust: str, price: int)
output spent(rid: int, cust: str, total: int)
output orders(rid: int, cust: str, n: int)
output cheapest(rid: int, cust: str, p: int)
output dearest(rid: int, p: int)
output all_total(rid: int, t: int)
output big(rid: int, n: int)
output priced(rid: int, p: int, n: int)
spent(rid, c, sum(p)) :- ev(rid), order(_, c, p).
orders(rid, c, count()) :- ev(rid), order(_, c, _).
cheapest(rid, c, min(p)) :- ev(rid), order(_, c, p).
dearest(rid, max(p)) :- ev(rid), order(_, _, p).
all_total(rid, sum(p)) :- ev(rid), order(_, _, p).
big(rid, count()) :- ev(rid), order(_, _, p), p > 7.
priced(rid, p, count()) :- ev(rid), order(_, _, p).
view grand(t: int)
grand(sum(p * 2)) :- order(_, _, p).
output grand_out(rid: int, t: int)
grand_out(rid, t) :- ev(rid), grand(t).
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let str s = C.VStr s
let fail fmt = Printf.ksprintf (fun m -> print_endline ("aggregates: " ^ m); exit 1) fmt

let () =
  let p = try Elab.compile ~file:"aggregates.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  Random.init 7;
  for round = 1 to 200 do
    (* few customers and prices, so that equal prices are common; sometimes none *)
    let n = Random.int 12 in
    let orders = List.init n (fun i -> (i, [| "ann"; "bob"; "cy" |].(Random.int 3), Random.int 10)) in
    let state = C.norm (List.map (fun (i, c, pr) -> ("order", [ z i; str c; z pr ])) orders) in
    let outs = match C.tick 100_000 p.Elab.prog state [ ("ev", [ z 1 ]) ] with Some (_, o) -> o | None -> fail "tick failed" in
    let got r = List.sort compare (List.filter_map (fun (r', vs) -> if r' = r then Some (List.tl vs) else None) outs) in
    let want r l =
      let l = List.sort compare l in
      if got r <> l then
        fail "round %d, %s: got %s, want %s" round r
          (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) (got r)))
          (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) l))
    in
    let custs = List.sort_uniq compare (List.map (fun (_, c, _) -> c) orders) in
    let prices c = List.filter_map (fun (_, c', pr) -> if c' = c then Some pr else None) orders in
    let all = List.map (fun (_, _, pr) -> pr) orders in
    let sum = List.fold_left ( + ) 0 in
    want "spent" (List.map (fun c -> [ str c; z (sum (prices c)) ]) custs);
    want "orders" (List.map (fun c -> [ str c; z (List.length (prices c)) ]) custs);
    want "cheapest" (List.map (fun c -> [ str c; z (List.fold_left min max_int (prices c)) ]) custs);
    want "dearest" (if all = [] then [] else [ [ z (List.fold_left max min_int all) ] ]);
    (* a group (here rid) is there only when something matches ... *)
    want "all_total" (if all = [] then [] else [ [ z (sum all) ] ]);
    let bigs = List.length (List.filter (fun pr -> pr > 7) all) in
    want "big" (if bigs = 0 then [] else [ [ z bigs ] ]);
    want "priced"
      (List.map (fun pr -> [ z pr; z (List.length (List.filter (( = ) pr) all)) ]) (List.sort_uniq compare all));
    (* ... and without group columns, count and sum are 0 when nothing does *)
    want "grand_out" [ [ z (2 * sum all) ] ]
  done;
  (* what is not an aggregate of ints is a compile error *)
  let rejects what src =
    match Elab.compile ~file:"bad.ol" src with
    | _ -> fail "accepted %s" what
    | exception Ast.Error _ -> ()
  in
  rejects "a sum of strings" "input ev(rid: int)\noutput o(rid: int, n: int)\no(rid, sum(s)) :- ev(rid), s = \"x\".\n";
  rejects "a count into a str column" "input ev(rid: int)\noutput o(rid: int, n: str)\no(rid, count()) :- ev(rid).\n";
  print_endline "aggregates: 200 random order sets agree with count, sum, min and max over every matching fact"

(* Aggregates kept up to date between ticks (AggTick): the default
   incremental tick serves collect and fold strata from group stores and
   patches them with each tick's delta. On random writes (new and replaced
   lines, deletions, lines closed and reopened, so groups appear, vanish and
   lose their extremes), every tick agrees with the reference tick (outputs
   and next state), and the stores are really used. *)
let inc_src =
  {|input ev(rid: int)
input put(rid: int, id: int, acct: int, amt: int)
input drop(rid: int, id: int)
input close(rid: int, id: int)
input reopen(rid: int, id: int)
input q(rid: int, c: int)
state line(id: int, acct: int, amt: int)
state closed(id: int)
output o_n(rid: int, c: int, n: int)
output o_s(rid: int, c: int, t: int)
output o_lo(rid: int, c: int, a: int)
output o_hi(rid: int, c: int, a: int)
output o_open(rid: int, n: int, t: int)
output o_big(rid: int, c: int, n: int)
output o_dbl(rid: int, c: int, t: int)
output o_q(rid: int, n: int, t: int, a1: int, a2: int)
view n_by(c: int, n: int)
n_by(c, count()) :- line(_, c, _).
view s_by(c: int, t: int)
s_by(c, sum(a)) :- line(_, c, a).
view lo(c: int, a: int)
lo(c, min(a)) :- line(_, c, a).
view hi(c: int, a: int)
hi(c, max(a)) :- line(_, c, a).
view open_n(n: int)
open_n(count()) :- line(o, _, _), not closed(o).
view open_t(t: int)
open_t(sum(a)) :- line(o, _, a), not closed(o).
view big_open(c: int, n: int)
big_open(c, count()) :- line(o, c, a), a > 5, not closed(o).
view dbl(c: int, t: int)
dbl(c, sum(d)) :- line(_, c, a), d = a * 2.
o_n(r, c, n) :- ev(r), n_by(c, n).
o_s(r, c, t) :- ev(r), s_by(c, t).
o_lo(r, c, a) :- ev(r), lo(c, a).
o_hi(r, c, a) :- ev(r), hi(c, a).
o_open(r, n, t) :- ev(r), open_n(n), open_t(t).
o_big(r, c, n) :- ev(r), big_open(c, n).
o_dbl(r, c, t) :- ev(r), dbl(c, t).
o_q(r, n, t, a1, a2) :- q(r, c), n_by(c, n), s_by(c, t), lo(c, a1), hi(c, a2).
view gone(i: int)
gone(i) :- drop(_, i).
gone(i) :- put(_, i, _, _).
next line(i, c, a) :- line(i, c, a), not gone(i).
next line(i, c, a) :- put(_, i, c, a).
next closed(i) :- closed(i), not reopen(_, i).
next closed(i) :- close(_, i).
|}

let () =
  let p = try Elab.compile ~file:"aggregates_inc.ol" inc_src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  let prog = p.Elab.prog in
  let fuel = 100_000 in
  let show db = String.concat " " (List.map Zint.show_fact db) in
  let served = ref 0 and synced = ref 0 and indexed = ref 0 in
  for run = 1 to 8 do
    Random.init (100 + run);
    let ids = 30 in
    let init =
      C.norm
        (List.filter_map
           (fun i -> if Random.int 3 = 0 then None else Some ("line", [ z i; z (Random.int 4); z (Random.int 10) ]))
           (List.init ids Fun.id)
        @ List.filter_map (fun i -> if Random.int 5 = 0 then Some ("closed", [ z i ]) else None) (List.init ids Fun.id))
    in
    let st = ref init and ist = ref (C.ist_new fuel prog init) in
    for step = 1 to 150 do
      let r = (run * 1000) + step in
      let used = Hashtbl.create 8 in
      let pick () =
        let rec go k =
          let i = Random.int ids in
          if Hashtbl.mem used i && k > 0 then go (k - 1) else (Hashtbl.replace used i (); i)
        in
        go 5
      in
      let writes =
        List.concat
          (List.init (Random.int 3) (fun _ ->
               match Random.int 5 with
               | 0 | 1 -> [ ("put", [ z r; z (pick ()); z (Random.int 4); z (Random.int 10) ]) ]
               | 2 -> [ ("drop", [ z r; z (pick ()) ]) ]
               | 3 -> [ ("close", [ z r; z (pick ()) ]) ]
               | _ -> [ ("reopen", [ z r; z (pick ()) ]) ]))
      in
      let reads = (if Random.bool () then [ ("ev", [ z r ]) ] else [])
        @ (if Random.int 3 = 0 then [ ("q", [ z r; z (Random.int 5) ]) ] else []) in
      let inputs = C.norm (reads @ writes) in
      let want_s, want_o =
        match C.tick fuel prog !st inputs with
        | Some (s', o) -> (s', o)
        | None -> fail "run %d step %d: reference tick failed" run step
      in
      (match C.ist_tick !ist inputs with
       | Some (((i', _), _), outs) ->
           if C.norm outs <> C.norm want_o then
             fail "run %d step %d: outputs\n  got  %s\n  want %s" run step (show (C.norm outs)) (show (C.norm want_o));
           if C.ist_db i' <> want_s then
             fail "run %d step %d: state\n  got  %s\n  want %s" run step (show (C.ist_db i')) (show want_s);
           served := !served + List.length i'.C.ist_agg.C.ac_entries;
           List.iter (fun e ->
             if e.C.ae_async <> None then incr synced;
             (match e.C.ae_hsync with Some (_, Some _) -> incr indexed | _ -> ()))
             i'.C.ist_agg.C.ac_entries;
           ist := i'
       | None -> fail "run %d step %d: incremental tick failed" run step);
      st := want_s
    done
  done;
  if !served = 0 then fail "the incremental ticks never kept a group store";
  (* the map's rows of the served heads are known from the stores: their
     changes are compared at the touched groups only, and the fold heads'
     first-key indexes are kept (patched) for the strata that look them up *)
  if !synced = 0 then fail "no store knew the rows it last listed";
  if Sys.getenv_opt "AGG_EXPECT_INDEX" <> Some "0" && !indexed = 0 then fail "no fold head's index was kept";
  Printf.printf "aggregates: 8 runs of 150 random writes agree tick by tick with group stores kept between ticks (%d synced, %d indexed)\n" !synced !indexed
