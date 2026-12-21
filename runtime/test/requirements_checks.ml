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

(* the edit changes no requirement: the report is the unedited program's (an edit that keeps the line numbers) *)
let unchanged what f edits =
  match (compile f (read f), compile f (mutate what (read f) edits)) with
  | a, b ->
      if a.Elab.requirements <> b.Elab.requirements then
        fail "%s: the report changes:\n%s" what (String.concat "\n" (List.map snd b.Elab.requirements))
  | exception Ast.Error (_, m) -> fail "%s: %s" what m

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
  unchanged "todo with keep written out (it is what state does unless it says rebuild)" "todo/todo.ol" [ ("  key id.\n", "  key id. keep.\n") ];
  (* Route shapes are disjoint. Introduce an actual competing mutation before
     testing that removing its conflict policy is rejected. *)
  rejected "todo with competing update and delete and no policy" "todo/todo.ol"
    [ ("  prefer delete.\n", "");
      ("  update todo(id, title, !done) :- todo(id, title, done).",
       "  update todo(id, title, !done) :- todo(id, title, done).\n  delete todo(id: id, ..).") ]
    "an update and a delete";
  rejected "todo with an unanswered route fallback" "todo/todo.ol"
    [ ("  response(rid, 404, \"text/plain; charset=utf-8\", \"not found\") :- not unsupported_method(rid).\n", "") ]
    "cannot prove answers unrouted(rid)";
  rejected "todo adding a title of any length" "todo/todo.ol"
    [ ("refine Title = str where visible(value) > 0 && len(value) <= 200.", "refine Title = str where visible(value) > 0.") ]
    "cannot prove this property";
  rejected "todo keeping todos by hand too" "todo/todo.ol"
    [ ("  init (4, \"Spin up a web app\", false).\n}\n", "  init (4, \"Spin up a web app\", false).\n}\nnext todo(id, t, d) :- todo(id, t, d).\n") ]
    "cannot also have `next todo` rules";
  (* state no rule writes stays as it is: nothing is emptied by accident *)
  (let what = "todo with no rule writing todos" in
   match
     compile "todo/todo.ol"
       (mutate what (read "todo/todo.ol")
          [ ("  update todo(id, title, !done) :- todo(id, title, done).\n", "");
            ("  delete todo(id: id, ..).\n", "");
            ("  delete todo(id: id, ..) :- todo(id: id, done: true, ..).\n", "");
            ("  prefer delete.\n", "");
            ("  add todo(rid, title.value, false) :- form(rid, \"title\", title.value).\n", "");
            ("  always next todo(id, title, _) || form(id, \"title\", title).\n", "") ])
   with
   | p ->
       if not (List.exists (fun (u, l) -> (not u) && has l "state todo: retention: keep (proved") p.Elab.requirements) then
         fail "%s: the report does not say its facts are kept:\n%s" what (String.concat "\n" (List.map snd p.Elab.requirements))
   | exception Ast.Error (_, m) -> fail "%s: %s" what m);
  (* Route blocks declare their answers automatically. The explicit-HTTP notes
     example still exercises a missing request outcome declaration. *)
  undeclared "notes with no request outcome" "notes/notes.ol"
    [ ("  answers rid by response(rid) || redirect(rid).\n", "") ] "requests: NOT DECLARED";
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
    [ ("add note(id, u, t) :- written(id, u, t).",
       "add note(id, u, t) :- written(id, _, t), note(_, u, _).") ]
    "cannot prove this property";
  rejected "notes retaining sessions by hand as well as keep" "notes/notes.ol"
    [ ("add session(t, u) :- signin(_, t, u).",
       "add session(t, u) :- signin(_, t, u).\nnext session(t, u) :- session(t, u).") ]
    "cannot also have `next session` rules";
  print_endline "requirements: notes that show, delete or write another user's notes rejected";
  (* ---------- shop ---------- *)
  unchanged "shop with keep written out" "shop/shop.ol" [ ("  key id.\n", "  key id. keep.\n") ];
  rejected "shop taking negative prices" "shop/shop.ol" [ ("some(price) = cents(ps), price >= 0, item != \"\".", "some(price) = cents(ps), item != \"\".") ]
    "cannot prove this property";
  rejected "shop with an empty cart unanswered" "shop/shop.ol"
    [ ("  response(rid, 200, \"text/plain; charset=utf-8\", \"the cart is empty\\n\") :- not total(rid, _).\n", "") ]
    "cannot prove answers cart(rid)";
  (* two lines of one price both count: the sum is over lines, not prices *)
  let p = compile "shop/shop.ol" (read "shop/shop.ol") in
  let z n = C.VInt (Zint.z_of_int n) in
  let req rid m path form =
    let segments = List.filter (( <> ) "") (String.split_on_char '/' path) in
    C.add_facts
      ((Lexer.intern "tick", [ z rid ]) :: (Lexer.intern "request", [ z rid; C.VStr m; C.VStr path ])
      :: (List.mapi (fun pos seg -> (Lexer.intern "segment", [z rid; z pos; C.VStr seg])) segments
      @ List.map (fun (k, v) -> (Lexer.intern "form", [ z rid; C.VStr k; C.VStr v ])) form))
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
      if not (List.exists (fun (_, l) -> has l "requests: answers request(rid)" || has l "requests of no route's shape: answers unrouted(rid)") p.Elab.requirements) then
        fail "%s: the report says nothing of its requests" f)
    [ "todo/todo.ol"; "notes/notes.ol"; "shop/shop.ol" ];
  print_endline "requirements: todo, notes and shop declare every requirement the report asks of them"
