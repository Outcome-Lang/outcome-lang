(* A case with values as a pattern in an atom (win(w, Project(p))): only facts
   with that case match, and its values are bound, compared with names bound
   already or constants, or left (_). What a tick makes, compared with the
   same rules written with match, and the mistakes, which are compile errors. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("cases: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what text = try Elab.compile ~file:"c.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let rejected what text needle =
  match Elab.compile ~file:"c.ol" text with
  | _ -> fail "%s: compiles" what
  | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: the error does not say %S:\n%s" what needle m

let base =
  {|enum screen = Home | Project(id: int) | Pair(a: int, b: str).
input ev(rid: int)
state win(id: int, shows: screen) { key id. keep. }
init win(1, Home). init win(2, Project(7)). init win(3, Pair(4, "x")). init win(4, Pair(5, "y")). init win(5, Project(8)).
output home(rid: int, w: int)
output proj(rid: int, w: int, p: int)
output any(rid: int, w: int)
output pair(rid: int, w: int, b: str)
output seven(rid: int, w: int)
|}

(* the outputs of one tick *)
let outputs what text =
  let p = compile what text in
  match C.tick 1_000_000 p.Elab.prog p.Elab.init (C.add_facts [ (Lexer.intern "ev", [ C.VInt (Zint.z_of_int 1) ]) ] []) with
  | Some (_, out) -> List.sort compare out
  | None -> fail "%s: the tick did not finish" what

let () =
  let patterns =
    outputs "patterns"
      (base
      ^ {|home(rid, w) :- ev(rid), win(w, Home).
proj(rid, w, p) :- ev(rid), win(w, Project(p)).
any(rid, w) :- ev(rid), win(w, Project(_)).
pair(rid, w, b) :- ev(rid), win(w, Pair(4, b)).
seven(rid, w) :- ev(rid), p = 7, win(w, Project(p)).
|})
  in
  let matches =
    outputs "the same with match"
      (base
      ^ {|home(rid, w) :- ev(rid), win(w, s), match s with Home => true | _ => false.
proj(rid, w, p) :- ev(rid), win(w, s), some(p) = match s with Project(x) => some(x) | _ => none<int>.
any(rid, w) :- ev(rid), win(w, s), match s with Project(_) => true | _ => false.
pair(rid, w, b) :- ev(rid), win(w, s), some(b) = match s with Pair(a, x) => (if a == 4 then some(x) else none<str>) | _ => none<str>.
seven(rid, w) :- ev(rid), win(w, s), match s with Project(x) => x == 7 | _ => false.
|})
  in
  if patterns <> matches then begin
    let show l = String.concat "; " (List.map (fun (r, vs) -> r ^ "(" ^ String.concat ", " (List.map Coreshow.value vs) ^ ")") l) in
    fail "the patterns make other facts than the matches:
  patterns: %s
  matches:  %s" (show patterns) (show matches)
  end;
  let count r = List.length (List.filter (fun (n, _) -> n = Lexer.intern r) patterns) in
  if (count "home", count "proj", count "any", count "pair", count "seven") <> (1, 2, 2, 1, 1) then
    fail "home %d proj %d any %d pair %d seven %d" (count "home") (count "proj") (count "any") (count "pair") (count "seven");
  print_endline "cases: a case with values as a pattern matches its case and binds, compares or leaves its values";
  (* in an aggregate's body: a pattern, and a case built from a bound name *)
  let agg =
    outputs "aggregates"
      (base
      ^ {|output nproj(rid: int, n: int)
output low(rid: int, w: int)
nproj(rid, count()) :- ev(rid), win(_, Project(_)).
low(rid, min(w)) :- ev(rid), q = 8, win(w, Project(q)).
|})
  in
  let show l = String.concat "; " (List.map (fun (r, vs) -> r ^ "(" ^ String.concat ", " (List.map Coreshow.value vs) ^ ")") l) in
  let one = C.VInt (Zint.z_of_int 1) in
  if agg <> List.sort compare [ (Lexer.intern "low", [ one; C.VInt (Zint.z_of_int 5) ]); (Lexer.intern "nproj", [ one; C.VInt (Zint.z_of_int 2) ]) ]
  then fail "aggregates over case patterns: %s" (show agg);
  print_endline "cases: count and min over a case pattern, and over a case built from a bound name";
  (* keys through patterns: two rules that read the same window's case give
     the same values (the checker sees each value as a match of the column),
     and a case and a constant case of one column are told apart *)
  let pk =
    compile "keys"
      {|enum screen = Home | Project(id: int).
state viewer(w: int) { key (). keep. }
state win(id: int, shows: screen) { key id. keep. }
state outside(p: int, n: int) { key p. keep. }
state att(p: int) { key p. keep. }
view here(w: int, shows: screen) { key (). }
here(w, s) :- viewer(w), win(w, s).
view badge(n: int, c: str) { key (). }
badge(n, "att") :- here(_, Project(p)), outside(p, n), att(p).
badge(n, "done") :- here(_, Project(p)), outside(p, n), not att(p).
view label(w: int, t: str) { key w. }
label(w, "home") :- win(w, Home).
label(w, "project") :- win(w, Project(_)).
|}
  in
  if pk.Elab.keys <> [] then fail "keys left to run time: %s" (String.concat ", " (List.map fst pk.Elab.keys));
  List.iter
    (fun want -> if not (List.mem want pk.Elab.keys_report) then fail "not proved: %s" want)
    [ "proved: key badge()"; "proved: key label(w)" ];
  print_endline "cases: keys through case patterns are proved";
  rejected "a case with too few values" (base ^ {|pair(rid, w, b) :- ev(rid), win(w, Pair(b)).
|}) "has 2 values";
  rejected "a pattern under not" (base ^ {|home(rid, w) :- ev(rid), win(w, _), not win(w, Project(_)).
|}) "under 'not'";
  (* a case inside a pattern is that case, not a new name that matches any *)
  let seats =
    outputs "a case inside a case"
      {|enum who = Admin | User(id: int).
enum seat = Taken(w: who) | Pair(a: who, b: int) | Free.
input ev(rid: int)
state seat(id: int, s: seat)
next seat(i, s) :- seat(i, s).
init seat(1, Taken(Admin)).
init seat(2, Taken(User(7))).
init seat(3, Pair(User(8), 5)).
init seat(4, Pair(Admin, 6)).
output admin(rid: int, id: int)
output pair(rid: int, id: int, b: int)
admin(rid, i) :- ev(rid), seat(i, Taken(Admin)).
pair(rid, i, b) :- ev(rid), seat(i, Pair(Admin, b)).
|}
  in
  if seats <> List.sort compare [ (Lexer.intern "admin", [ one; one ]); (Lexer.intern "pair", [ one; C.VInt (Zint.z_of_int 4); C.VInt (Zint.z_of_int 6) ]) ]
  then fail "a case inside a pattern matched something else: %s" (show seats);
  (* and a case never names a value: [Admin = r] would test nothing *)
  let roles =
    {|enum role = Admin | Guest.
input ev(rid: int)
view is(rid: int, r: role)
is(rid, if rid == 1 then Admin else Guest) :- ev(rid).
view grant(rid: int, r: role)
|}
  in
  let names what text = rejected what (roles ^ text) "cannot name a value" in
  names "a case bound with =" "grant(rid, r) :- is(rid, r), Admin = r.\n";
  names "a case bound with some(...)" "grant(rid, r) :- is(rid, r), some(Admin) = some(r).\n";
  names "a case bound with in" "grant(rid, r) :- is(rid, r), Admin in [r].\n";
  names "a case as a function's parameter" "fn ok2(Admin: role) = Admin == Admin.\n";
  names "a case bound by let" "fn ok2(r: role) = let Admin = r in Admin == Admin.\n";
  names "a case bound by fold" "fn ok2(l: list<role>) = fold l from false with (Admin, b) => b || Admin == Admin.\n";
  names "a case bound by match" "fn ok2(r: option<role>) = match r with none => false | some(Admin) => Admin == Admin.\n";
  names "a case as a property's column" "grant(rid, r) :- is(rid, r).\nalways grant(rid, Admin) => Admin == Admin.\n";
  print_endline "cases: a case with the wrong number of values, a pattern under not, and a case where a value is named, are compile errors";
  (* a constant (a function without parameters) by its bare name would match anything *)
  let roles =
    {|input ev(rid: int)
fn admin() = "admin".
view is(rid: int, r: str)
is(rid, if rid == 1 then "admin" else "guest") :- ev(rid).
view grant(rid: int)
|}
  in
  let names what text = rejected what (roles ^ text) "write admin() for its value" in
  names "a constant as a column" "grant(rid) :- is(rid, admin).\n";
  names "a constant bound with =" "grant(rid) :- is(rid, r), admin = r.\n";
  names "a constant bound with in" "grant(rid) :- is(rid, r), admin in [r].\n";
  names "a constant under not" "grant(rid) :- ev(rid), not is(rid, admin).\n";
  names "a constant in a condition" "grant(rid) :- is(rid, r), r == admin.\n";
  names "a constant as a property's column"
    "view given(rid: int, r: str)\ngiven(rid, r) :- is(rid, r).\ngrant(rid) :- ev(rid).\nalways given(rid, admin) => admin == admin.\n";
  List.iter
    (fun (what, text) ->
      match outputs what (roles ^ "output yes(rid: int)\nyes(rid) :- grant(rid).\n" ^ text) with
      | [ _ ] -> ()
      | l -> fail "%s: %s" what (show l))
    [ ("a constant called", "grant(rid) :- is(rid, admin()).\n");
      ("a rule that takes the constant first", "grant(rid) :- admin = admin(), is(rid, admin).\n");
      ("a parameter and a let of that name",
       "fn same(admin: str, b: str) = admin == b.\ngrant(rid) :- is(rid, r), same(r, admin()), let admin = r in admin == \"admin\".\n") ];
  print_endline "cases: a constant's bare name in a rule or a property is a compile error, not a name that matches anything";
  (* a rule that answers reads a view's one rule in its place: the view's [r = ...] is
     then a test against the case the rule asks for, and its lets hide no column *)
  let answers what view reads n =
    match outputs what ("enum role = Admin | Guest.\nfn role_of(n: int) = if n == 2 then Admin else Guest.\ninput ev(rid: int)\noutput yes(rid: int)\n"
                        ^ view ^ "yes(rid) :- ev(rid), " ^ reads ^ ".\n") with
    | l when List.length l = n -> ()
    | l -> fail "%s: %s" what (show l)
  in
  let who = "view who(rid: int, r: role)\nwho(rid, r) :- ev(rid), r = role_of(rid).\n" in
  answers "a view read with another case than its rule made" who "who(rid, Admin)" 0;
  answers "a view read with the case its rule made" who "who(rid, Guest)" 1;
  answers "a view read with a name" who "who(rid, r), r == Guest" 1;
  let one_of = "enum seat = Free | Taken(id: int).\nview at(rid: int, s: seat)\nat(rid, s) :- ev(rid), s = if rid == 2 then Free else Taken(rid).\n" in
  answers "a view read with a case of an enum with values" one_of "at(rid, Free)" 0;
  let sum = "view sum(a: int, b: int)\nsum(a, b) :- ev(a), b = 1, (let b = 5 in a + b) == 6.\n" in
  answers "a view whose let is called like a column" sum "sum(x, x)" 1;
  let ten = "view ten(a: int, b: int)\nten(a, b) :- ev(a), b = 1, (let b = 5 in a + b) == 10.\n" in
  answers "a view whose let would hide another column" ten "ten(x, x)" 0;
  print_endline "cases: a view read in place tests the case the rule asks for"
