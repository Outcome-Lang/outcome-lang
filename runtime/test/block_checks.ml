(* Blocks (docs/archive/research/blocks.md): a program written with route, on and
   relation blocks means what its flat form means, request for request; the
   outcomes stay proved; and the mistakes blocks are meant to catch are
   compile errors. *)

module C = Oc_core

let decls =
  {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output redirect(rid: int, location: str)
newtype TodoId = int.
refine Title = str where len(value) > 0 && len(value) <= 20.
|}

let flat =
  decls
  ^ {|output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
state todo(id: TodoId, title: Title, done: bool)
key todo(id).
keep todo.
always todo(id, title, done) => len(title.value) <= 20.
init todo(TodoId(7), Title("milk"), false).
route POST "/add" form(title: Title) => add.
route POST "/toggle/{id: TodoId}" => toggle.
route GET "/" => home.
add todo(TodoId(rid), title, false) :- add(rid, title).
redirect(rid, "/") :- add(rid, title).
response(rid, 400, "text/plain", "bad request") :- add#bad(rid).
update todo(id, t, !d) :- toggle(rid, id), todo(id, t, d).
redirect(rid, "/") :- toggle(rid, id), todo(id, _, _).
response(rid, 404, "text/plain", "no such todo") :- toggle(rid, id), not todo(id, _, _).
response(rid, 400, "text/plain", "bad request") :- toggle#bad(rid).
response(rid, 200, "text/plain", "ok") :- home(rid).
response(rid, 404, "text/plain", "not found") :- unrouted(rid).
|}

let blocks =
  decls
  ^ {|output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
state todo(id: TodoId, title: Title, done: bool) {
  key id.
  keep.
  always len(title.value) <= 20.
  init (TodoId(7), Title("milk"), false).
}

route POST "/add" form(title: Title) as add {
  add todo(TodoId(rid), title, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "bad request").
}

route POST "/toggle/{id: TodoId}" {
  update todo(id, t, !d) :- todo(id, t, d).
  redirect(rid, "/")                               :- todo(id, _, _).
  response(rid, 404, "text/plain", "no such todo") :- not todo(id, _, _).
  bad {
    response(rid, 400, "text/plain", "bad request").
  }
}

route GET "/" {
  response(rid, 200, "text/plain", "ok").
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let fail fmt = Printf.ksprintf (fun m -> print_endline ("blocks: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what text = try Elab.compile ~file:"b.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let req rid meth path form =
  let segs = List.filter (( <> ) "") (String.split_on_char '/' path) in
  (("tick", [ z rid ]) :: ("request", [ z rid; C.VStr meth; C.VStr path ]) :: List.mapi (fun i s -> ("segment", [ z rid; z i; C.VStr s ])) segs)
  @ List.map (fun (k, v) -> ("form", [ z rid; C.VStr k; C.VStr v ])) form

let () =
  let pf = compile "the flat program" flat and pb = compile "the program with blocks" blocks in
  (* the same outcomes, proved *)
  if pb.Elab.keys <> [] || pb.Elab.answers <> [] then fail "an outcome is left to run time";
  List.iter
    (fun want -> if not (List.mem want pb.Elab.keys_report) then fail "not proved: %s" want)
    [ "proved: key response(rid)"; "proved: key todo(id)";
      "proved: answers route_post_toggle_id(rid) by response(rid) || redirect(rid)";
      "proved: answers route_post_toggle_id#bad(rid) by response(rid) || redirect(rid)";
      "proved: answers add#bad(rid) by response(rid) || redirect(rid)"; "proved: answers route_get(rid) by response(rid) || redirect(rid)";
      "proved: answers unrouted(rid) by response(rid) || redirect(rid)" ];
  if not (List.exists (fun ((d : Ast.prop_decl), _) -> d.Ast.ptext = "always todo(id, title, done) => len(title.value) <= 20.") pb.Elab.prop_report)
  then fail "the block's property does not read as written out";
  if List.sort compare pb.Elab.init <> List.sort compare pf.Elab.init then fail "the block's init differs";
  (* request for request, the same replies and the same next state *)
  let requests =
    [ ("POST", "/toggle/7", []); ("POST", "/toggle/8", []); ("POST", "/toggle/x", []); ("POST", "/toggle/007", []);
      ("POST", "/toggle/7/more", []); ("POST", "/add", [ ("title", "eggs") ]); ("POST", "/add", []);
      ("POST", "/add", [ ("title", "") ]); ("POST", "/add", [ ("title", String.make 21 'a') ]); ("GET", "/", []);
      ("GET", "/nowhere", []); ("DELETE", "/", []) ]
  in
  let run (p : Elab.program) =
    let st = ref (C.add_facts p.Elab.init []) in
    List.mapi
      (fun i (m, path, form) ->
        match C.tick 1000 p.Elab.prog !st (C.norm (req (100 + i) m path form)) with
        | None -> fail "tick failed on %s %s" m path
        | Some (st', out) ->
            st := st';
            (List.sort compare out, List.sort compare st'))
      requests
  in
  let a = run pf and b = run pb in
  List.iteri
    (fun i ((oa, sa), (ob, sb)) ->
      let m, path, _ = List.nth requests i in
      if oa <> ob then fail "%s %s: the replies differ" m path;
      if sa <> sb then fail "%s %s: the next states differ" m path)
    (List.combine a b);
  if not (List.exists (fun (_, vs) -> vs = [ z 7; C.VStr "milk"; C.VBool true ]) (snd (List.hd b))) then
    fail "the toggle in a block did not toggle";
  print_endline "blocks: route, otherwise and relation blocks mean their flat form, request for request; outcomes proved";
  (* an on block, over any input *)
  let on =
    compile "an on block"
      {|input ev(rid: int, k: int)
state seen(k: int)
next seen(k) :- seen(k).
output fresh(rid: int, k: int)
on ev(rid, k) {
  next seen(k).
  fresh(rid, k) :- not seen(k).
}
|}
  in
  let tick st ins = match C.tick 1000 on.Elab.prog st (C.norm ins) with Some r -> r | None -> fail "tick failed" in
  let st, out = tick [] [ ("ev", [ z 1; z 5 ]) ] in
  if not (List.mem ("fresh", [ z 1; z 5 ]) out) || not (List.mem ("seen", [ z 5 ]) st) then fail "on: the first ev";
  let _, out = tick st [ ("ev", [ z 2; z 5 ]) ] in
  if List.exists (fun (r, _) -> r = "fresh") out then fail "on: a second ev of 5 is fresh";
  print_endline "blocks: an on block's rules hold for each of its facts";
  (* every line of a relation's block is the declaration it stands for *)
  let same what (f : string) (b : string) (pick : Elab.program -> string) =
    let x = pick (compile (what ^ ", flat") f) and y = pick (compile (what ^ ", in a block") b) in
    if x <> y then fail "%s: flat %s, in a block %s" what x y
  in
  let base = "input ev(rid: int, k: int, t: str)\noutput o(rid: int, k: int)\noutput q(rid: int, k: int)\n" in
  let show_l f l = String.concat "; " (List.sort compare (List.map f l)) in
  same "limit and prefer"
    (base ^ "state s(k: int, t: str)\nkey s(k).\nkeep s.\nlimit s 100.\nprefer delete s.\nupsert s(k, show(k)) :- ev(_, k, _).\ndelete s(k, _) :- ev(_, k, \"x\").\n")
    (base ^ "state s(k: int, t: str) {\n  key k.\n  keep.\n  limit 100.\n  prefer delete.\n}\nupsert s(k, show(k)) :- ev(_, k, _).\ndelete s(k, _) :- ev(_, k, \"x\").\n")
    (fun p -> show_l (fun (r, n) -> r ^ string_of_int n) p.Elab.caps ^ " / " ^ String.concat "; " p.Elab.keys_report);
  same "checked key, answers, promise"
    (base ^ "state s(k: int)\nnext s(k) :- ev(_, k, _).\nchecked key o(rid).\no(rid, k) :- ev(rid, k, _).\nanswers ev(rid) by o(rid) || q(rid).\npromise ev(k) => next s(k).\n")
    ("input ev(rid: int, k: int, t: str) {\n  answers rid by o(rid) || q(rid).\n  promise k => next s(k).\n}\noutput o(rid: int, k: int) {\n  checked key rid.\n}\noutput q(rid: int, k: int)\nstate s(k: int)\nnext s(k) :- ev(_, k, _).\no(rid, k) :- ev(rid, k, _).\n")
    (fun p ->
      show_l (fun (r, ks) -> r ^ String.concat "," (List.map string_of_int ks)) p.Elab.keys
      ^ " / " ^ show_l (fun (s, k, ts) -> s ^ string_of_int k ^ String.concat "," (List.map fst ts)) p.Elab.answers
      ^ " / " ^ String.concat "; " p.Elab.keys_report);
  same "share and partition"
    ("input ws_msg(rid: int, conn: int, text: str)\nfrom client say(r: str, text: str).\nstate line(r: str, n: int, text: str)\nnext line(r, n, t) :- line(r, n, t).\nnext line(r, rid, t) :- say(rid, _, r, t).\nshare line.\npartition line by r.\n")
    ("input ws_msg(rid: int, conn: int, text: str)\nfrom client say(r: str, text: str).\nstate line(r: str, n: int, text: str) {\n  share.\n  partition by r.\n}\nnext line(r, n, t) :- line(r, n, t).\nnext line(r, rid, t) :- say(rid, _, r, t).\n")
    (fun p -> show_l fst p.Elab.shares ^ " / " ^ show_l (fun (r, c) -> r ^ string_of_int c) p.Elab.pspec);
  same "own"
    (base ^ "state tab(id: int)\nkey tab(id).\nkeep tab.\nadd tab(k) :- ev(_, k, _).\nstate agent(id: int, t: str)\nkey agent(id).\nkeep agent.\nown agent(id) by tab(id).\nadd agent(k, show(k)) :- ev(_, k, _), tab#next(k).\n")
    (base ^ "state tab(id: int) {\n  key id.\n  keep.\n}\nadd tab(k) :- ev(_, k, _).\nstate agent(id: int, t: str) {\n  key id.\n  keep.\n  own by tab(id).\n}\nadd agent(k, show(k)) :- ev(_, k, _), tab#next(k).\n")
    (fun p -> string_of_int (List.length p.Elab.rules_at) ^ " rules / " ^ String.concat "; " p.Elab.keys_report);
  print_endline "blocks: limit, prefer, checked key, answers, promise, share, partition and own in a relation's block mean their flat declarations";
  (* what comes with one event is one tick in the report on what runs in parallel *)
  let rooms = decls ^ "state room(r: str, o: int)\npartition room by r.\nnext room(r, o) :- room(r, o).\nnext room(s, rid) :- segment(rid, 0, s).\n" in
  let alone what text events =
    let r = (compile what (rooms ^ text)).Elab.part_report in
    let line start = Option.value ~default:"" (List.find_opt (String.starts_with ~prefix:start) r) in
    if not (has (line "  ticks that read across partitions") events) || has (line "  ticks of different partitions run in parallel") events then
      fail "%s: the report says\n%s" what (String.concat "\n" r)
  in
  let across input atom = Printf.sprintf "input %s\noutput all(rid: int, o: int)\nall(rid, o) :- %s, room(_, o).\n" input atom in
  List.iter
    (fun (input, atom) -> alone atom (across input atom) "HTTP requests (line")
    [ ("header(rid: int, name: str, value: str)", "header(rid, \"x-all\", _)"); ("cookie(rid: int, name: str, value: str)", "cookie(rid, \"all\", _)");
      ("random(rid: int, hex: str)", "random(rid, _)") ];
  let ping = "to net ping(id: int)\n  get \"https://a.example/x\"\n  id from request.rid\n  when request[path = \"/\"]\n  reply json(n: int).\nping(rid, rid) :- request(rid, _, \"/\").\noutput all(rid: int, o: int)\n" in
  alone "a reply and its data" (ping ^ "all(rid, o) :- ping_reply(rid, _, 200, _), ping_data(rid, _, _), room(_, o).\n") "ping_reply (line";
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" text with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  let web = decls ^ "output response(rid: int, status: int, ctype: str, body: str)\nkey response(rid).\nstate note(id: int, t: str)\n" in
  rejects "a declaration in an on block" (web ^ "on request(rid, _, _) {\n  view v(x: int)\n}\n") "only rules go inside";
  (* Nested on blocks are allowed; nested route/otherwise blocks are still rejected *)
  ignore (compile "nested on block" (web ^ "on request(rid, _, _) {\n  on form(rid, _, _) { redirect(rid, \"/\"). }\n}\n"));
  rejects "a nested route block" (web ^ "on request(rid, _, _) {\n  route GET \"/\" { redirect(rid, \"/\"). }\n}\n") "blocks do not nest";
  rejects "an on block's fact with an expression" (web ^ "on request(rid + 1, _, _) {\n  redirect(rid, \"/\").\n}\n") "names, _ or constants";
  rejects "an empty on block" (web ^ "on request(rid, _, _) {\n}\n") "has no rules";
  rejects "a block that is not closed" (web ^ "on request(rid, _, _) {\n  redirect(rid, \"/\").\n") "no closing }";
  rejects "a value that did not decode, in bad"
    (web ^ "route POST \"/n/{id: int}\" {\n  redirect(rid, \"/\").\n  bad: response(rid, id, \"text/plain\", \"x\").\n}\n")
    "id did not decode";
  rejects "bad for a route with nothing to decode"
    (web ^ "route GET \"/\" {\n  redirect(rid, \"/\").\n  bad: response(rid, 400, \"text/plain\", \"x\").\n}\n")
    "no values to decode";
  rejects "a rule in a relation's block" (web ^ "state other(x: int) {\n  next other(x) :- other(x).\n}\n") "Rules go at the top level";
  rejects "a declaration in a route block" (web ^ "route GET \"/\" {\n  key note(id).\n}\n") "only rules go inside";
  (* a bad request still knows the path's str values *)
  ignore
    (compile "bad reading a str path value"
       (web
       ^ "route POST \"/n/{name: str}/{k: int}\" {\n  redirect(rid, \"/\").\n  bad: response(rid, 404, \"text/plain\", name).\n}\notherwise {\n  response(rid, 404, \"text/plain\", \"no\").\n}\n"));
  rejects "a rule across partitions in every tick" (rooms ^ across "time(rid: int, ms: int)" "time(rid, _)") "it can fire in every tick";
  print_endline "blocks: declarations inside blocks, nested blocks, undecoded values in bad and rules in relation blocks are compile errors"
