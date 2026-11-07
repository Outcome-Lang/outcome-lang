(* Named columns in atoms ([automation(id: a, prio: p, ..)]): only notation. A program
   written with them compiles to the same core program as the one written by position,
   and the mistakes they invite are compile errors that say what to write. *)

let fail fmt = Printf.ksprintf (fun m -> print_endline ("named: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what text = try Elab.compile ~file:"n.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let decls =
  {|input ev(rid: int, k: int, t: str)
input clock(ms: int)
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
state automation(id: int, name: str, trigger: str, prio: str, on: bool)
key automation(id).
keep automation.
view new_tab(i: int, title: str, url: str, pinned: bool)
view auto_go(a: int)
state pending(i: int, prio: str, ms: int)
key pending(i, prio).
keep pending.
output o(rid: int, n: int)
route GET "/a/{id: int}" => show_a.
response(rid, 404, "text/plain", "") :- unrouted(rid).
response(rid, 400, "text/plain", "") :- show_a#bad(rid).
response(rid, 404, "text/plain", "") :- show_a(rid, id), not automation(id, _, _, _, _).
|}

let positional =
  decls
  ^ {|init automation(1, "a", "t", "hi", true).
new_tab(k, "x", "u", false) :- ev(_, k, _).
auto_go(a) :- automation(a, _, _, _, _), ev(_, _, "go").
add pending(i, pr, ms) :- new_tab(i, _, _, _), auto_go(a), automation(a, _, _, pr, _), clock(ms), pr != "".
o(rid, count()) :- ev(rid, _, _), not automation(_, _, _, _, false).
response(rid, 200, "text/plain", n) :- show_a(rid, id), automation(id, n, _, _, _).
always automation(_, _, _, p, _) => p != "x".
|}

let named =
  decls
  ^ {|init automation(id: 1, name: "a", trigger: "t", prio: "hi", on: true).
new_tab(i: k, url: "u", title: "x", pinned: false) :- ev(_, k, _).
auto_go(a) :- automation(a, ..), ev(t: "go", ..).
add pending(i, pr, ms) :- new_tab(i, ..), auto_go(a), automation(id: a, prio: pr, ..), clock(ms), pr != "".
o(rid, n: count()) :- ev(rid, ..), not automation(on: false, ..).
response(rid, status: 200, ctype: "text/plain", body: n) :- show_a(id: id, rid: rid), automation(id, name: n, ..).
always automation(prio: p, ..) => p != "x".
|}

let () =
  let a = compile "the positional program" positional and b = compile "the named program" named in
  if a.Elab.prog <> b.Elab.prog then fail "the named program's core differs from the positional one's";
  if List.sort compare a.Elab.init <> List.sort compare b.Elab.init then fail "the named init differs";
  if a.Elab.keys_report <> b.Elab.keys_report then fail "the outcomes differ";
  print_endline "named: a program with named columns and .. is the positional program, rule for rule";
  (* a delete names only the key, and an on block's fact may name its columns *)
  let base = "input ev(rid: int, k: int, t: str)\nstate s(k: int, t: str, n: int)\nchecked key s(k).\nkeep s.\nprefer delete s.\noutput o(rid: int, k: int)\n" in
  let a =
    compile "positional delete and on"
      (base ^ "upsert s(k, t, 0) :- ev(_, k, t).\ndelete s(k, _, _) :- ev(_, k, \"x\").\non ev(rid, k, _) {\n  o(rid, k).\n}\n")
  and b =
    compile "named delete and on"
      (base ^ "upsert s(n: 0, k: k, t: t) :- ev(_, k, t).\ndelete s(k: k, ..) :- ev(k: k, t: \"x\", ..).\non ev(rid, k: k, ..) {\n  o(rid, k).\n}\n")
  in
  if a.Elab.prog <> b.Elab.prog then fail "a named delete or on block differs from the positional one";
  print_endline "named: a delete may end with .., and an on block's fact may name its columns";
  let rejects what extra needle =
    match Elab.compile ~file:"bad.ol" (decls ^ extra) with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message: %s" what m
  in
  rejects "an unknown column" "auto_go(a) :- automation(id: a, prioo: \"x\", ..).\n" "did you mean prio?";
  rejects "a column given twice" "auto_go(a) :- automation(a, id: a, ..).\n" "given twice (it is column 1";
  rejects "a missing column" "auto_go(a) :- automation(id: a, prio: \"x\").\n" "missing the columns name, trigger, on (end with ..";
  rejects ".. in a head" "new_tab(i: k, ..) :- ev(_, k, _).\n" "needs every column";
  rejects "a missing column in a head" "new_tab(i: k, title: \"\") :- ev(_, k, _).\n" "missing the columns url, pinned";
  rejects "a positional argument after a named one" "auto_go(a) :- automation(id: a, _, ..).\n" "comes after a named one";
  rejects ".. before a named column" "auto_go(a) :- automation(.., id: a).\n" ".. comes last";
  rejects "a name for a function's argument" "fn f(x: int) = x + 1.\nauto_go(a) :- ev(_, k, _), a = f(x: k).\n" "f has no declared columns";
  rejects ".. in an expression" "auto_go(a) :- ev(_, a, _), a == (..).\n" "unexpected";
  rejects "a named aggregate in the wrong column" "o(n: rid, rid: count()) :- ev(rid, ..).\n" "aggregate of o makes its last column, n:";
  rejects "too many positional arguments" "auto_go(a) :- automation(a, \"\", \"\", \"\", true, false, ..).\n" "has 5 columns but is given 6";
  print_endline "named: unknown, repeated and missing columns, .. in a head and misplaced arguments are errors"
