(* Routes: what a request decodes to (or why not), and the outcomes the
   compiler makes of them, proved: every command, malformed request and
   unrouted request answered, and one reply per request. *)

module C = Oc_core

let src =
  {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).
newtype TodoId = int.
refine Title = str where len(value) > 0 && len(value) <= 20.
state todo(id: TodoId, title: Title, done: bool)
key todo(id).
route POST "/add" form(title: Title) => add.
route POST "/toggle/{id: TodoId}" => toggle.
route GET "/" => home.
add todo(TodoId(rid), t, false) :- add(rid, t).
update todo(id, t, !d) :- todo(id, t, d), toggle(_, id).
keep todo.
redirect(rid, "/") :- add(rid, _).
redirect(rid, "/") :- toggle(rid, id), todo(id, _, _).
response(rid, 404, "text/plain", "no such todo") :- toggle(rid, id), not todo(id, _, _).
response(rid, 200, "text/plain", "ok") :- home(rid).
response(rid, 400, "text/plain", "bad request") :- add#bad(rid).
response(rid, 400, "text/plain", "bad request") :- toggle#bad(rid).
response(rid, 404, "text/plain", "not found") :- unrouted(rid).
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let fail fmt = Printf.ksprintf (fun m -> print_endline ("route: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let p = try Elab.compile ~file:"routes.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  List.iter
    (fun want -> if not (List.mem want p.Elab.keys_report) then fail "not proved: %s" want)
    [ "proved: key response(rid)"; "proved: answers toggle(rid) by response(rid), redirect(rid)";
      "proved: answers toggle#bad(rid) by response(rid), redirect(rid)"; "proved: answers add#bad(rid) by response(rid), redirect(rid)";
      "proved: answers unrouted(rid) by response(rid), redirect(rid)" ];
  if p.Elab.keys <> [] || p.Elab.answers <> [] then fail "an outcome is left to run time";
  (* a request: its facts, as the platform makes them *)
  let req rid meth path form =
    let segs = List.filter (( <> ) "") (String.split_on_char '/' path) in
    (("request", [ z rid; C.VStr meth; C.VStr path ]) :: List.mapi (fun i s -> ("segment", [ z rid; z i; C.VStr s ])) segs)
    @ List.map (fun (k, v) -> ("form", [ z rid; C.VStr k; C.VStr v ])) form
  in
  let st = C.add_facts [ ("todo", [ z 7; C.VStr "milk"; C.VBool false ]) ] [] in
  let reply rid meth path form =
    match C.tick 1000 p.Elab.prog st (C.norm (req rid meth path form)) with
    | None -> fail "tick failed"
    | Some (st', out) ->
        let r =
          List.find_map
            (fun (n, vs) ->
              match (n, vs) with
              | "response", [ _; C.VInt s; _; _ ] -> Some (Big_int_Z.int_of_big_int s)
              | "redirect", _ -> Some 303
              | _ -> None)
            out
        in
        (Option.value ~default:0 r, st')
  in
  let expect what got want = if got <> want then fail "%s: %d, not %d" what got want in
  let s, st' = reply 100 "POST" "/toggle/7" [] in
  expect "toggle 7" s 303;
  if not (List.mem ("todo", [ z 7; C.VStr "milk"; C.VBool true ]) st') then fail "toggle 7 did not toggle";
  expect "toggle 8 (no such todo)" (fst (reply 101 "POST" "/toggle/8" [])) 404;
  expect "toggle x (not an int)" (fst (reply 102 "POST" "/toggle/x" [])) 400;
  expect "toggle 007 (not its own decimal text)" (fst (reply 103 "POST" "/toggle/007" [])) 400;
  expect "toggle 7/more (another shape)" (fst (reply 104 "POST" "/toggle/7/more" [])) 404;
  expect "add" (fst (reply 105 "POST" "/add" [ ("title", "eggs") ])) 303;
  expect "add without a title" (fst (reply 106 "POST" "/add" [])) 400;
  expect "add with an empty title (not a Title)" (fst (reply 107 "POST" "/add" [ ("title", "") ])) 400;
  expect "add with too long a title" (fst (reply 108 "POST" "/add" [ ("title", String.make 21 'a') ])) 400;
  expect "GET /" (fst (reply 109 "GET" "/" [])) 200;
  expect "GET /nowhere" (fst (reply 110 "GET" "/nowhere" [])) 404;
  expect "DELETE / (another method)" (fst (reply 111 "DELETE" "/" [])) 404;
  print_endline "route: requests decode to commands, or to #bad or unrouted; replies and keys proved";
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let http = "input request(rid: int, method: str, path: str)\ninput segment(rid: int, pos: int, seg: str)\n" in
  rejects "a route's view declared too" (http ^ "view home(rid: int)\nroute GET \"/\" => home.\n") "is a route's";
  rejects "a name twice" (http ^ "route GET \"/{x: int}/{x: int}\" => two.\n") "names x twice";
  rejects "a type a path cannot have" (http ^ "route GET \"/{x: bool}\" => b.\n") "a route decodes int, str";
  rejects "form without its input" (http ^ "route POST \"/a\" form(t: str) => a.\n") "declare input form";
  print_endline "route: clashing names, undecodable types and missing inputs are compile errors"
