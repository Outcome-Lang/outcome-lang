(* The examples, broken on purpose: each break is a mistake a program could
   ship with, and each must be caught, as a compile error, a warning that a
   requirement is not declared, or a tick the run-time check refuses. Then
   the requirements report of the unbroken examples: every state relation
   kept by a proved rule or rules of its own, every request answered. *)

module C = Oc_core
open Olc

let fail fmt = Printf.ksprintf (fun m -> print_endline ("requirements: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* the repository's examples: up from where the test runs (under dune,
   runtime/_build/default/test) *)
let example f =
  let rec up d =
    if Sys.file_exists (Filename.concat d "examples/todo/todo.ol") then d
    else if Filename.dirname d = d then fail "no examples/ above %s" (Sys.getcwd ())
    else up (Filename.dirname d)
  in
  Filename.concat (up (Sys.getcwd ())) ("examples/" ^ f)

let read f = Elab.read_text (example f)

(* the text with each [old] (found exactly once) replaced *)
let mutate what text edits =
  List.fold_left
    (fun t (old, nw) ->
      let n = String.length old in
      let rec find i acc = if i + n > String.length t then acc else find (i + 1) (if String.sub t i n = old then i :: acc else acc) in
      match find 0 [] with
      | [ i ] -> String.sub t 0 i ^ nw ^ String.sub t (i + n) (String.length t - i - n)
      | l -> fail "%s: %S occurs %d times" what old (List.length l))
    text edits

let compile f text = Elab.compile ~file:(example f) text

(* the break is a compile error that says [needle] *)
let rejected what f edits needle =
  match compile f (mutate what (read f) edits) with
  | _ -> fail "%s: compiles" what
  | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: the error does not say %S:\n%s" what needle m

(* the break compiles, and the report flags a requirement as not declared *)
let undeclared what f edits needle =
  match compile f (mutate what (read f) edits) with
  | p ->
      if not (List.exists (fun (u, l) -> u && has l needle) p.Elab.requirements) then
        fail "%s: no undeclared requirement says %S:\n%s" what needle
          (String.concat "\n" (List.map snd p.Elab.requirements))
  | exception Ast.Error (_, m) -> fail "%s: %s" what m

let () =
  Server.quiet := true;
  (* ---------- todo ---------- *)
  rejected "todo without a retention policy" "todo/todo.ol" [ ("  keep.\n", "") ] "say what happens to the todo facts";
  rejected "todo with update and delete and no say in which wins" "todo/todo.ol" [ ("  prefer delete.\n", "") ]
    "an update and a delete";
  rejected "todo with a request no rule answers" "todo/todo.ol"
    [ ("response(rid, 404, \"text/plain; charset=utf-8\", \"not found\") :-\n  request(rid, \"GET\", p), p != \"/\".\n", "") ]
    "cannot prove answers request(rid)";
  rejected "todo adding a title of any length" "todo/todo.ol" [ (", t != \"\", len(t) <= 200.", ", t != \"\".") ]
    "cannot prove this property";
  rejected "todo keeping todos by hand too" "todo/todo.ol"
    [ ("  init (4, \"Spin up a web app\", false).\n}\n", "  init (4, \"Spin up a web app\", false).\n}\nnext todo(id, t, d) :- todo(id, t, d).\n") ]
    "cannot also have `next todo` rules";
  undeclared "todo with no rule keeping todos" "todo/todo.ol"
    [ ("update todo(id, t, !d) :- todo(id, t, d), target(\"toggle\", id).\n", "");
      ("delete todo(id, _, _) :- target(\"delete\", id).\ndelete todo(id, _, _) :- cleared(id).\n", "");
      ("  keep.\n  prefer delete.\n", "");
      ("add todo(rid, t, false) :-", "view added(rid: int, t: str)\nadded(rid, t) :-");
      ("  always next todo(id, title, _) || form(id, \"title\", title).\n", "") ]
    "state todo: retention: NONE";
  undeclared "todo answering nothing" "todo/todo.ol" [ ("  answers rid by response(rid) || redirect(rid).\n", "") ]
    "requests: NOT DECLARED";
  print_endline "requirements: broken todos rejected, or their missing requirements flagged";
  (* ---------- notes: several users ---------- *)
  rejected "notes showing every user's notes" "notes/notes.ol"
    [ ("shown(rid, id, u, t) :- request(rid, \"GET\", \"/\"), viewer(rid, u), note(id, u, t).",
       "shown(rid, id, u, t) :- request(rid, \"GET\", \"/\"), viewer(rid, _), note(id, u, t).") ]
    "cannot prove this property";
  rejected "notes letting anyone delete a note" "notes/notes.ol"
    [ ("viewer(rid, u), form(rid, \"id\", s), note(id, u, _), s == show(id).",
       "viewer(rid, _), form(rid, \"id\", s), note(id, u, _), s == show(id).") ]
    "cannot prove this property";
  rejected "notes writing a note as someone else" "notes/notes.ol"
    [ ("next note(id, u, t) :- written(id, u, t), not note(id, _, _).",
       "next note(id, u, t) :- written(id, _, t), note(_, u, _), not note(id, _, _).") ]
    "cannot prove this property";
  (* a sign-in's token is fresh (not session(t, _)), so dropping only
     [not signin(_, t, _)] still proves once the view is unfolded; drop both *)
  rejected "notes keeping a session a sign-in replaces" "notes/notes.ol"
    [ ("session(t, u), not ended(t), not signin(_, t, _).", "session(t, u), not ended(t).");
      ("len(t) == 32, not session(t, _).", "len(t) == 32.") ] "key session(token)";
  print_endline "requirements: notes that show, delete or write another user's notes rejected";
  (* ---------- shop ---------- *)
  rejected "shop without a retention policy" "shop/shop.ol" [ ("  keep.\n", "") ] "say what happens to the line facts";
  rejected "shop taking negative prices" "shop/shop.ol" [ ("some(price) = cents(ps), price >= 0, item != \"\".", "some(price) = cents(ps), item != \"\".") ]
    "cannot prove this property";
  rejected "shop with an empty cart unanswered" "shop/shop.ol"
    [ ("response(rid, 200, \"text/plain; charset=utf-8\", \"the cart is empty\\n\") :-\n  request(rid, \"GET\", \"/cart\"), not total(rid, _).\n", "") ]
    "cannot prove answers request(rid)";
  (* two lines of one price both count: the sum is over lines, not prices *)
  let p = compile "shop/shop.ol" (read "shop/shop.ol") in
  let z n = C.VInt (Zint.z_of_int n) in
  let req rid m path form =
    C.add_facts
      ((Lexer.intern "tick", [ z rid ]) :: (Lexer.intern "request", [ z rid; C.VStr m; C.VStr path ])
      :: List.map (fun (k, v) -> (Lexer.intern "form", [ z rid; C.VStr k; C.VStr v ])) form)
      []
  in
  let step st inputs = match C.tick 1_000_000 p.Elab.prog st inputs with Some r -> r | None -> fail "shop: out of fuel" in
  let st, _ = step p.Elab.init (req 1 "POST" "/add" [ ("item", "tea"); ("price", "2.50") ]) in
  let st, _ = step st (req 2 "POST" "/add" [ ("item", "tea"); ("price", "2.50") ]) in
  let _, out = step st (req 3 "GET" "/cart" []) in
  if not (List.exists (function (r, [ _; _; _; C.VStr b ]) -> r = Lexer.intern "response" && b = "total 5.00\n" | _ -> false) out) then
    fail "shop: two lines of 2.50 do not total 5.00";
  print_endline "requirements: broken shops rejected; two lines of one price both counted";
  (* ---------- the examples as they are: nothing undeclared ---------- *)
  List.iter
    (fun f ->
      let p = compile f (read f) in
      List.iter (fun (u, l) -> if u then fail "%s: not declared: %s" f l) p.Elab.requirements;
      if not (List.exists (fun (_, l) -> has l "requests: answers request(rid)") p.Elab.requirements) then
        fail "%s: the report says nothing of its requests" f)
    [ "todo/todo.ol"; "notes/notes.ol"; "shop/shop.ol" ];
  print_endline "requirements: todo, notes and shop declare every requirement the report asks of them"
