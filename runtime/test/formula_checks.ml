(* Facts combined with &&, || and not in rule bodies (Elab.expand_formulas):
   what such rules compute, that the outcomes a program states are still
   proved through them, and the mistakes they are meant to catch, which are
   compile errors. *)

module C = Oc_core

let src =
  {|input ev(rid: int)
state a(x: int)
state b(x: int)
state c(x: int)
state owns(p: int, t: int)
state banned(t: int)
init a(1). init a(2). init b(2). init b(3). init c(1). init c(3). init c(4).
init owns(10, 1). init owns(11, 2). init owns(12, 3). init banned(2).
output ors(rid: int, x: int)
ors(rid, x) :- ev(rid), a(x) || b(x), c(x).
output ands(rid: int, x: int)
ands(rid, x) :- ev(rid), a(x) && b(x).
output mixed(rid: int, x: int)
mixed(rid, x) :- ev(rid), a(x) && c(x) || b(x) && c(x).
output grouped(rid: int, x: int)
grouped(rid, x) :- ev(rid), (a(x), c(x)) || (b(x), c(x), x > 3).
output clean(rid: int, p: int)
clean(rid, p) :- ev(rid), owns(p, _), not (owns(p, t), banned(t)).
output neither(rid: int, x: int)
neither(rid, x) :- ev(rid), c(x), not (a(x) || b(x)).
output above(rid: int, x: int)
above(rid, x) :- ev(rid), c(x), not (b(y), y > x).
output either(rid: int, x: int)
either(rid, x) :- ev(rid), c(x), not a(x) || x > 3.
output conds(rid: int, x: int)
conds(rid, x) :- ev(rid), c(x), x < 2 || x > 3.
output cnt(rid: int, n: int)
cnt(rid, count()) :- ev(rid), a(x) || b(x).
output col(rid: int, xs: list<int>)
col(rid, collect(x)) :- ev(rid), a(x) || c(x).
state todo(id: int, done: bool)
key todo(id).
init todo(1, false). init todo(2, false). init todo(3, false).
input mark(rid: int, id: int)
input upto(rid: int, n: int)
update todo(id, true) :- mark(_, id) || (upto(_, n), todo(id, _), id <= n).
keep todo.
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let fail fmt = Printf.ksprintf (fun m -> print_endline ("formulas: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what text = try Elab.compile ~file:"f.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let () =
  let p = compile "the program" src in
  let st = C.add_facts p.Elab.init [] in
  let st', out = match C.tick 1000 p.Elab.prog st [ ("ev", [ z 1 ]); ("upto", [ z 1; z 2 ]) ] with Some r -> r | None -> fail "tick failed" in
  let got r = List.sort compare (List.filter_map (fun (r', vs) -> if r' = r then Some (List.tl vs) else None) out) in
  let show l = String.concat " " (List.map (fun vs -> Zint.show_fact ("", vs)) l) in
  let want r l = if got r <> List.sort compare l then fail "%s: got %s" r (show (got r)) in
  let xs l = List.map (fun x -> [ z x ]) l in
  want "ors" (xs [ 1; 3 ]);
  want "ands" (xs [ 2 ]);
  want "mixed" (xs [ 1; 3 ]);
  want "grouped" (xs [ 1 ]);
  want "clean" (xs [ 10; 12 ]);
  want "neither" (xs [ 4 ]);
  want "above" (xs [ 3; 4 ]);
  want "either" (xs [ 3; 4 ]);
  want "conds" (xs [ 1; 4 ]);
  want "cnt" [ [ z 3 ] ];
  (match got "col" with
   | [ [ l ] ] when (let rec items = function C.VCons (x, r) -> x :: items r | _ -> [] in
                     List.sort compare (items l) = [ z 1; z 2; z 3; z 4 ]) -> ()
   | l -> fail "col: got %s" (show l));
  let todo = List.sort compare (List.filter_map (fun (r, vs) -> if r = "todo" then Some vs else None) st') in
  if todo <> [ [ z 1; C.VBool true ]; [ z 2; C.VBool true ]; [ z 3; C.VBool false ] ] then
    fail "the update over || made %s" (show todo);
  print_endline "formulas: ||, && and not over facts, in rules, aggregates, collect and updates, compute what they mean";
  (* outcomes proved through split rules: a key whose rules come from one ||,
     and answers with || between its targets *)
  let web sep =
    {|input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).
answers request(rid) by response(rid)|} ^ sep ^ {|redirect(rid).
response(rid, 200, "text/plain", "hi") :- request(rid, "GET", _) || request(rid, "HEAD", _).
response(rid, 405, "text/plain", "no") :- request(rid, m, _), m != "GET", m != "HEAD", m != "POST".
redirect(rid, "/") :- request(rid, "POST", _).
|}
  in
  Ast.warnings := [];
  let pw = compile "answers with ||" (web " || ") in
  if pw.Elab.answers <> [] || pw.Elab.keys <> [] then fail "the key or the answers were left to run time";
  if !Ast.warnings <> [] then fail "answers with || warns";
  ignore (compile "answers with a comma" (web ", "));
  if not (List.exists (fun (_, m) -> has m "||") !Ast.warnings) then fail "answers with a comma does not warn";
  print_endline "formulas: keys and answers are proved through ||; answers with a comma still works, with a warning";
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let decls = "input ev(rid: int)\nstate a(x: int)\nstate b(x: int)\noutput o(rid: int, x: int)\n" in
  rejects "a variable bound on one side only" (decls ^ "o(rid, y) :- ev(rid), a(x) || b(y).\n") "bound on one side of ||";
  rejects "a guard reading a variable one side binds" (decls ^ "o(rid, 1) :- ev(rid), a(x) || b(_), x > 1.\n") "bound on one side of ||";
  rejects "! of a fact" (decls ^ "o(rid, 1) :- ev(rid), !a(rid).\n") "write not";
  rejects "not of a condition" (decls ^ "o(rid, 1) :- ev(rid), not (rid > 3).\n") "for a condition write !";
  rejects "a fact inside an if" (decls ^ "o(rid, 1) :- ev(rid), (if rid > 1 then a(rid) else b(rid)).\n") "combine only with";
  rejects "not in an expression" (decls ^ "fn f(x: int) = not (x > 1).\n") "not is for facts";
  print_endline "formulas: one-sided bindings, ! of a fact, not of a condition and facts inside expressions are compile errors"
