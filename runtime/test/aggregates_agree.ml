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
