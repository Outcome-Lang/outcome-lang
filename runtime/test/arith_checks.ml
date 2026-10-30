(* Sums and counts that prove nonnegative (Props.agg_fold_ok and
   fold_rule_ok), and divisions whose divisor may be 0 (Elab.div_warnings,
   safe_div). *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("arith: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  List.iter
    (fun op ->
      let program cond =
        Printf.sprintf
          {|input ev(rid: int, s: str)
output reply(rid: int, n: int)
reply(rid, %s(s)) :- ev(rid, s).
always reply(rid, n) => n %s.
|} op cond
      in
      (match Elab.compile ~file:"length.ol" (program ">= 0") with
       | _ -> ()
       | exception Ast.Error (_, m) -> fail "%s nonnegativity: %s" op m);
      (match Elab.compile ~file:"length.ol" (program "> 0") with
       | _ -> fail "%s proved strictly positive for the empty string" op
       | exception Ast.Error _ -> ());
      let split =
        Printf.sprintf
          {|input ev(rid: int, s: str)
output reply(rid: int, n: int)
reply(rid, 0) :- ev(rid, s), %s(s) == 0.
reply(rid, 1) :- ev(rid, s), %s(s) > 0.
answers ev(rid) by reply(rid).
|} op op
      in
      (match Elab.compile ~file:"length-split.ol" split with
       | p -> if p.Elab.answers <> [] then fail "%s coverage left to run time" op
       | exception Ast.Error (_, m) -> fail "%s empty/nonempty coverage: %s" op m))
    [ "len"; "length" ];
  print_endline "arith: byte and character lengths are nonnegative; empty/nonempty replies cover every input"

let shop ~nonneg =
  Printf.sprintf
    {|input ev(rid: int, o: int, item: str, p: int)
state line(o: int, item: str, p: int)
%s
next line(o, i, p) :- ev(_, o, i, p)%s.
next line(o, i, p) :- line(o, i, p).
view total(o: int, s: int)
total(o, sum(p)) :- line(o, _, p).
view items(o: int, n: int)
items(o, count()) :- line(o, _, _).
view everything(n: int)
everything(count()) :- line(_, _, _).
always total(o, s) => s >= 0.
always items(o, n) => n >= 0.
always everything(n) => n >= 0.
|}
    (if nonneg then "always line(o, item, p) => p >= 0." else "")
    (if nonneg then ", p >= 0" else "")

let () =
  (match Elab.compile ~file:"shop.ol" (shop ~nonneg:true) with
   | p ->
       List.iter
         (fun want ->
           if not (List.exists (fun ((d : Ast.prop_decl), _) -> d.Ast.ptext = want) p.Elab.prop_report) then
             fail "not proved: %s" want)
         [ "always total(o, s) => s >= 0."; "always items(o, n) => n >= 0."; "always everything(n) => n >= 0." ];
       (* and the totals are what they say *)
       let st = C.norm [ ("line", [ C.VInt (Z.of_int 1); C.VStr "a"; C.VInt (Z.of_int 3) ]);
                         ("line", [ C.VInt (Z.of_int 1); C.VStr "b"; C.VInt (Z.of_int 3) ]);
                         ("line", [ C.VInt (Z.of_int 2); C.VStr "a"; C.VInt (Z.of_int 0) ]) ] in
       (match C.tick 1000 p.Elab.prog st [] with Some _ -> () | None -> fail "tick failed")
   | exception Ast.Error (pos, m) -> fail "the shop does not prove: %s: %s" (Ast.show_pos pos) m);
  (* a sum of values that may be negative is not *)
  (match Elab.compile ~file:"neg.ol" (shop ~nonneg:false) with
   | _ -> fail "a sum of possibly negative values proved nonnegative"
   | exception Ast.Error (_, m) -> if not (has m "always total(o, s) => s >= 0") then fail "unexpected: %s" m);
  print_endline "arith: sums of nonnegative values and counts prove nonnegative; other sums do not";
  let div =
    {|input ev(rid: int, n: int)
output o1(rid: int, x: int)
output o2(rid: int, x: int)
output o3(rid: int, x: int)
output o4(rid: int, x: int)
output o5(rid: int, x: int)
output o6(rid: int, x: option<int>)
output o7(rid: int, x: int)
fn f(n: int) = if n == 0 then 0 else 100 / n.
fn g(n: int) = 100 / (if n == 0 then 1 else n).
o1(rid, f(n)) :- ev(rid, n).
o2(rid, g(n)) :- ev(rid, n).
o3(rid, 100 / n) :- ev(rid, n), n > 0.
o4(rid, 100 / n) :- ev(rid, n).
o5(rid, let k = n + 1 in 100 % k) :- ev(rid, n), n >= 0.
o6(rid, safe_div(100, n)) :- ev(rid, n).
o7(rid, fold [n, n + 1] from 0 with (x, a) => if x == 0 then a else a + 10 / x) :- ev(rid, n).
|}
  in
  (match Elab.compile ~file:"div.ol" div with
   | p ->
       if List.length p.Elab.div_report <> 1 then
         fail "%d divisions reported, not 1 (o4): %s" (List.length p.Elab.div_report) (String.concat "; " p.Elab.div_report);
       if not (has (List.hd p.Elab.div_report) "line 14") then fail "the wrong division: %s" (List.hd p.Elab.div_report);
       let out n = match C.tick 1000 p.Elab.prog [] [ ("ev", [ C.VInt (Z.of_int 9); C.VInt (Z.of_int n) ]) ] with Some (_, o) -> o | None -> fail "tick" in
       let got r o = List.filter_map (fun (r', vs) -> if r' = r then Some (List.nth vs 1) else None) o in
       if got "o6" (out 0) <> [ C.VInl C.VUnit ] then fail "safe_div(100, 0) is not none";
       if got "o6" (out 7) <> [ C.VInr (C.VInt (Z.of_int 14)) ] then fail "safe_div(100, 7) is not some(14)";
       if got "o4" (out 0) <> [ C.VInt Z.zero ] then fail "100 / 0 is not 0"
   | exception Ast.Error (pos, m) -> fail "div: %s: %s" (Ast.show_pos pos) m);
  print_endline "arith: only the division with nothing ruling out 0 is reported; safe_div is none for 0"
