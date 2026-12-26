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
    [ "proved: key response(rid)"; "proved: answers toggle(rid) by response(rid) || redirect(rid)";
      "proved: answers toggle#bad(rid) by response(rid) || redirect(rid)"; "proved: answers add#bad(rid) by response(rid) || redirect(rid)";
      "proved: answers unrouted(rid) by response(rid) || redirect(rid)" ];
  if p.Elab.keys <> [] || p.Elab.answers <> [] then fail "an outcome is left to run time";
  (* a request: its facts, as the platform makes them *)
  let req rid meth path form =
    let segs = List.filter (( <> ) "") (String.split_on_char '/' path) in
    (("tick", [ z rid ]) :: ("request", [ z rid; C.VStr meth; C.VStr path ]) :: List.mapi (fun i s -> ("segment", [ z rid; z i; C.VStr s ])) segs)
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
  (* success without its effect: the promise that an add makes its todo,
     with the rule that makes it gone. It is checked on the next state, so
     the tick that answers 303 and writes nothing is refused. *)
  let promised = "promise add(rid) => next todo(id).\n" in
  let broken =
    let cut = "add todo(TodoId(rid), t, false) :- add(rid, t).\n" in
    let i = Option.get (List.find_opt (fun i -> String.sub src i (String.length cut) = cut) (List.init (String.length src - String.length cut) Fun.id)) in
    String.sub src 0 i ^ String.sub src (i + String.length cut) (String.length src - i - String.length cut)
  in
  let refused text =
    let p = Elab.compile ~file:"promise.ol" (text ^ promised) in
    let inputs = C.norm (req 200 "POST" "/add" [ ("title", "eggs") ]) in
    match C.tick 1000 p.Elab.prog st inputs with
    | None -> fail "tick failed"
    | Some (st', out) -> Olc.Server.violations p ~before:st inputs st' out <> []
  in
  if refused src then fail "an add that makes its todo is refused";
  if not (refused broken) then fail "an add that writes nothing is not refused";
  print_endline "route: a promise refuses a command that answers without its effect";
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
  rejects "a rule for unrouted" (http ^ "route GET \"/\" => home.\nunrouted(rid) :- request(rid, _, \"/x\").\n") "no other rule adds to it";
  rejects "a rule for a route's #bad view"
    (http ^ "route GET \"/{x: int}\" => n.\nn#bad(rid) :- request(rid, _, \"/x\").\n") "is a view the compiler makes";
  rejects "a rule for the view of answers ... else"
    (http ^ "answers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"\").\n\
             answer_response(rid, 200, \"text/plain\", \"\") :- request(rid, _, \"/x\").\n")
    "write a rule for its target instead";
  print_endline "route: clashing names, undecodable types and missing inputs are compile errors"
;;

let () =
  let source =
    {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
state item(s: str)
view rows(xs: list<str>)
rows(collect(s)) :- item(s).
route GET "/" => home.
response(rid, 200, "text/plain", join(xs)) :- tick(rid), rows(xs).
response(rid, 400, "text/plain", "bad") :- home#bad(rid).
response(rid, 404, "text/plain", "missing") :- unrouted(rid).
|}
  in
  (match Elab.compile ~file:"collect-route.ol" source with
   | _ -> fail "a collect reply without its route compiled"
   | exception Ast.Error (_, m) ->
       if not (has m "collect view rows without route view home") then fail "collect route hint: %s" m);
  print_endline "route: a collect reply without its route names the missing route in its diagnostic"

(* A #bad fact carries the route's str path values, so a reply can look up
   what the request names (404 for a missing item before 400 for a bad
   amount); a route's view is one a tick, so an update of a value from it
   proves its key; and a reply that binds with = proves (Elab.inline_binds). *)
let () =
  let src =
    {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
state item(name: str, qty: int)
key item(name).
keep item.
always item(n, q) => q >= 0 && q <= 100.
route POST "/items/{name: str}/add/{n: int}" => add_req.
update item(name, q + n) :- add_req(_, name, n), item(name, q), n >= 1, q + n <= 100.
response(rid, (if nq <= 100 then 200 else 409), "text/plain", (if nq <= 100 then show(nq) else "too many")) :-
  add_req(rid, name, n), item(name, q), n >= 1, nq = q + n.
response(rid, 400, "text/plain", "invalid amount") :- add_req(rid, name, n), item(name, _), n < 1.
response(rid, 404, "text/plain", "not found") :- add_req(rid, name, _), not item(name, _).
response(rid, 404, "text/plain", "not found") :- add_req#bad(rid, name), not item(name, _).
response(rid, 400, "text/plain", "invalid amount") :- add_req#bad(rid, name), item(name, _).
response(rid, 404, "text/plain", "not found") :- unrouted(rid).
|}
  in
  let p = Elab.compile ~file:"bad_values.ol" src in
  if p.Elab.keys <> [] || p.Elab.answers <> [] then failwith "#bad with values: an outcome is left to run time";
  let z n = C.VInt (Zint.z_of_int n) in
  let st = C.add_facts [ ("item", [ C.VStr "tea"; z 5 ]) ] [] in
  let status rid path =
    let segs = List.filter (( <> ) "") (String.split_on_char '/' path) in
    let inputs =
      C.norm
        (("tick", [ z rid ]) :: ("request", [ z rid; C.VStr "POST"; C.VStr path ])
        :: List.mapi (fun i s -> ("segment", [ z rid; z i; C.VStr s ])) segs)
    in
    match C.tick 1000 p.Elab.prog st inputs with
    | Some (_, out) -> (
        match List.find_map (function ("response", C.VInt _ :: C.VInt s :: _) -> Some (Zint.int_of_z s) | _ -> None) out with
        | Some s -> s
        | None -> failwith "no response")
    | None -> failwith "tick failed"
  in
  List.iter
    (fun (rid, path, want) ->
      let got = status rid path in
      if got <> want then failwith (Printf.sprintf "%s: %d, not %d" path got want))
    [ (1, "/items/tea/add/3", 200); (2, "/items/tea/add/99", 409); (3, "/items/tea/add/x", 400);
      (4, "/items/milk/add/x", 404); (5, "/items/milk/add/3", 404); (6, "/items/tea/add/0", 400) ];
  print_endline "route: a #bad fact carries the str path values; 404 before 400, keys and answers proved"
;;

(* Replies that read a stored fact and split on its columns (Answers.v: the
   fact's witness): 200 when the room has space, 409 when it is full, 404 when
   there is no room, each its own rule; and without the 409 rule, the case is
   named. *)
let () =
  let src =
    {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
state room(name: str, cap: int, n: int)
state booking(name: str, who: str)
key room(name).
key booking(name, who).
keep room.
keep booking.
always room(name, c, n) => n >= 0 && n <= c.
route POST "/rooms/{name: str}/book" form(who: str) => book.
response(rid, 404, "text/plain", "no such room") :- book(rid, name, _), not room(name, _, _).
response(rid, 409, "text/plain", "already booked") :- book(rid, name, who), room(name, _, _), booking(name, who).
response(rid, 409, "text/plain", "full") :- book(rid, name, who), room(name, c, n), not booking(name, who), n >= c.
response(rid, 200, "text/plain", "booked") :- book(rid, name, who), room(name, c, n), not booking(name, who), n < c.
response(rid, 404, "text/plain", "no such room") :- book#bad(rid, name), not room(name, _, _).
response(rid, 400, "text/plain", "invalid name") :- book#bad(rid, name), room(name, _, _).
response(rid, 404, "text/plain", "not found") :- unrouted(rid).
|}
  in
  let p = Elab.compile ~file:"witness.ol" src in
  if p.Elab.answers <> [] then failwith "witness columns: an answers is left to run time";
  let cut = "response(rid, 409, \"text/plain\", \"full\") :- book(rid, name, who), room(name, c, n), not booking(name, who), n >= c.\n" in
  let i = Option.get (List.find_opt (fun i -> String.sub src i (String.length cut) = cut) (List.init (String.length src - String.length cut) Fun.id)) in
  let broken = String.sub src 0 i ^ String.sub src (i + String.length cut) (String.length src - i - String.length cut) in
  (match Elab.compile ~file:"witness.ol" broken with
   | _ -> failwith "witness columns: a full room's booking unanswered, and it compiles"
   | exception Ast.Error (_, m) ->
       let has s = let n = String.length s in let rec go i = i + n <= String.length m && (String.sub m i n = s || go (i + 1)) in go 0 in
       if not (has "room.n >= room.cap") then failwith ("witness columns: the case is not named: " ^ m));
  print_endline "route: replies that split on a stored fact's columns are proved answered; a missing one is named"
