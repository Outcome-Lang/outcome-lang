(* newtype, refine, enums with values, result, and matches by cases: what a
   program with them computes, and the mistakes they are meant to catch,
   which are compile errors. *)

module C = Oc_core

let src =
  {|newtype UserId = int.
newtype TodoId = int.
refine Title = str where len(value) > 0 && len(value) <= 20.
enum action = Toggle | Delete | Clear.
enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.
input ev(rid: int, user: int, todo: int, t: str)
state todo(id: TodoId, owner: UserId, title: Title)
next todo(TodoId(i), UserId(u), Title(t)) :- ev(_, u, i, t), len(t) > 0, len(t) <= 20.
next todo(i, o, t) :- todo(i, o, t), not ev(_, _, i.value, _).
state fig(n: int, s: shape)
next fig(n, s) :- fig(n, s).
init fig(1, Circle(2)). init fig(2, Rect(3, 4)). init fig(3, Empty).
fn area(s: shape) = match s with Circle(r) => 3 * r * r | Rect(w, h) => w * h | Empty => 0.
fn label(a: action) = match a with Toggle => "t" | Delete => "d" | Clear => "c".
fn half(n: int) = if n % 2 == 0 then ok<str>(n / 2) else err<int>("odd").
fn show_half(n: int) = match half(n) with ok(h) => show(h) | err(e) => e.
output areas(rid: int, n: int, a: int)
areas(rid, n, area(s)) :- ev(rid, _, _, _), fig(n, s).
output labels(rid: int, l: str)
labels(rid, label(Toggle) ++ label(Delete) ++ label(Clear)) :- ev(rid, _, _, _).
output halves(rid: int, s: str)
halves(rid, show_half(6) ++ "," ++ show_half(7)) :- ev(rid, _, _, _).
output owners(rid: int, u: int)
owners(rid, o.value) :- ev(rid, _, _, _), todo(_, o, _).
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let fail fmt = Printf.ksprintf (fun m -> print_endline ("nominal: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let p = try Elab.compile ~file:"nom.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  if not (List.exists (fun ((d : Ast.prop_decl), _) -> has d.Ast.ptext "is a Title") p.Elab.prop_report) then
    fail "the refinement's property is not reported proved";
  let st = C.add_facts p.Elab.init [] in
  let ev = ("ev", [ z 5; z 7; z 9; C.VStr "milk" ]) in
  let st', out = match C.tick 1000 p.Elab.prog st [ ev ] with Some r -> r | None -> fail "tick failed" in
  let got r = List.sort compare (List.filter_map (fun (r', vs) -> if r' = r then Some (List.tl vs) else None) out) in
  let want r l = if got r <> List.sort compare l then fail "%s: got %s" r (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) (got r))) in
  want "areas" [ [ z 1; z 12 ]; [ z 2; z 12 ]; [ z 3; z 0 ] ];
  want "labels" [ [ C.VStr "tdc" ] ];
  want "halves" [ [ C.VStr "3,odd" ] ];
  if not (List.mem ("todo", [ z 9; z 7; C.VStr "milk" ]) st') then fail "the todo was not made";
  print_endline "nominal: newtypes, refinements, enums with values, results and matches compute what they mean";
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let types = "newtype UserId = int.\nnewtype TodoId = int.\nrefine Title = str where len(value) > 0.\nenum shape = Circle(r: int) | Empty.\nenum action = Toggle | Delete.\ninput ev(rid: int, n: int, t: str)\n" in
  rejects "mixing two ids" (types ^ "output o(rid: int, u: UserId)\no(rid, TodoId(n)) :- ev(rid, n, _).\n") "is a UserId, but this is a TodoId";
  rejects "arithmetic on an id" (types ^ "output o(rid: int, u: int)\no(rid, UserId(n) + 1) :- ev(rid, n, _).\n") "expected int";
  rejects "an id as its base, unconverted" (types ^ "output o(rid: int, u: int)\no(rid, UserId(n)) :- ev(rid, n, _).\n") "but this is a UserId";
  rejects "a title nothing checked" (types ^ "state t(x: Title)\nnext t(Title(s)) :- ev(_, _, s).\n") "is a Title";
  rejects "a refinement as an input" (types ^ "input bad(rid: int, x: Title)\n") "cannot be an enum";
  rejects "an unchecked refinement inside option" (types ^ "state t(x: option<Title>)\nnext t(some(Title(s))) :- ev(_, _, s).\n") "cannot prove refinement Title";
  rejects "an invalid refinement in init" (types ^ "state t(x: option<Title>)\ninit t(some(Title(\"\"))).\nnext t(x) :- t(x).\n") "violates refinement Title";
  (match Elab.compile ~file:"ok_opt.ol" (types ^ "state t(x: option<Title>, ys: list<Title>)\nnext t(some(Title(s)), [Title(s)]) :- ev(_, _, s), len(s) > 0.\nnext t(none<Title>, nil<Title>) :- ev(_, _, s), len(s) == 0.\n") with
   | _ -> ()
   | exception Ast.Error (pos, m) -> fail "checked refinement in option/list failed at %s: %s" (Ast.show_pos pos) m);
  (match Elab.compile ~file:"ok_branch.ol" (types ^ "state t(x: option<Title>)\nnext t(if len(s) > 0 then some(Title(s)) else none<Title>) :- ev(_, _, s).\n") with
   | _ -> ()
   | exception Ast.Error (pos, m) -> fail "branch-checked refinement in option failed at %s: %s" (Ast.show_pos pos) m);
  rejects "a match that misses a case" (types ^ "fn f(s: shape) = match s with Circle(r) => r.\n") "misses Empty";
  rejects "a case matched twice" (types ^ "fn f(a: action) = match a with Toggle => 1 | Toggle => 2 | Delete => 3.\n") "matched twice";
  rejects "an _ that is never reached" (types ^ "fn f(a: action) = match a with Toggle => 1 | Delete => 2 | _ => 3.\n") "never reached";
  rejects "a case of another enum" (types ^ "fn f(a: action) = match a with Toggle => 1 | Circle => 2.\n") "not a case of enum action";
  rejects "a case with the wrong number of values" (types ^ "fn f(s: shape) = match s with Circle(r, q) => r | Empty => 0.\n") "has 1 value";
  rejects "a result unhandled" (types ^ "fn f(n: int) = match ok<str>(n) with ok(x) => x.\n") "misses err";
  (* a new case breaks every match that does not handle it *)
  let with_case cases = Printf.sprintf "enum action = %s.\nfn f(a: action) = match a with Toggle => 1 | Delete => 2.\n" cases in
  (match Elab.compile ~file:"ok.ol" (with_case "Toggle | Delete") with _ -> () | exception Ast.Error (_, m) -> fail "two cases: %s" m);
  rejects "a new case" (with_case "Toggle | Delete | Archive") "misses Archive";
  print_endline "nominal: mixed ids, unchecked refinements, refined inputs and incomplete or redundant matches are compile errors";
  (* columns of these types, stored in SQLite and read back *)
  let path = Filename.temp_file "ol_nominal" ".sqlite" in
  Sys.remove path;
  let stored =
    try
      Elab.compile ~file:"stored.ol"
        {|newtype UserId = int.
enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.
input tick(rid: int)
state fig(n: UserId, s: shape)
init fig(UserId(1), Circle(2)). init fig(UserId(2), Rect(3, 4)). init fig(UserId(3), Empty).
next fig(n, s) :- fig(n, s).
|}
    with Ast.Error (pos, m) -> fail "stored: %s: %s" (Ast.show_pos pos) m
  in
  let first = Olc.Server.load_state stored ~db_path:(Some path) in
  let again = Olc.Server.load_state stored ~db_path:(Some path) in
  if List.sort compare (Olc.Server.db_of first) <> List.sort compare (Olc.Server.db_of again) then fail "newtype and enum-with-values columns change when stored";
  if List.length (Olc.Server.db_of again) <> 3 then fail "stored facts lost";
  (try Sys.remove path with Sys_error _ -> ());
  print_endline "nominal: newtype and enum-with-values columns read back from SQLite as they were stored"
