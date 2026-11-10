(* Outbound requests: what the compiler accepts and rejects of a [to net]
   contract, and the sandbox's test for URLs that lead back to the server. *)

let base =
  {|
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
to net ask(q: str, model = "m")
  post "https://example.com/ask"
  header "Authorization" = "Bearer " ++ secret KEY
  q from form.value[key = "q"], "Q: "
  when request[path = "/ask"], form[key = "q"], form.value[key = "q"].
state kept(q: str)
fn note() = "do not send this".
next kept(q) :- form(_, "q", q).
next kept(q) :- kept(q).
response(rid, 200, "text/plain", note()) :- request(rid, _, _).
|}

let compile extra = Elab.compile (base ^ extra)

let rejected why extra =
  match compile extra with
  | _ -> failwith ("accepted, but should be rejected: " ^ why)
  | exception Ast.Error (_, msg) -> msg

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let expect why msg sub = if not (contains msg sub) then failwith (Printf.sprintf "%s: expected %S in:\n%s" why sub msg)

let () =
  (* the contract's own sources: accepted, and reported *)
  let p = compile {|ask(rid, "Q: " ++ q) :- request(rid, _, "/ask"), form(rid, "q", q), q != "".|} in
  (match p.Elab.egress_report with
   | [ r ] -> expect "report" r "q from form.value[key = \"q\"], \"Q: \""
   | _ -> failwith "expected one request in the report");
  (* a constant the contract does not list is a secret *)
  let m = rejected "a secret constant in a field" {|ask(rid, q ++ note()) :- request(rid, _, "/ask"), form(rid, "q", q).|} in
  expect "secret constant" m "q can depend on the constant \"do not send this\"";
  (* so is anything else the program knows, here the request's method *)
  let m = rejected "an unlisted column" {|ask(rid, m) :- request(rid, m, "/ask"), form(rid, "q", _).|} in
  expect "unlisted column" m "q can depend on request.method";
  (* whether a request is sent counts too *)
  let m = rejected "existence" {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q), not kept("secret?").|} in
  expect "existence" m "whether a request is sent can depend on";
  (* through state as well: kept holds form values, so this is fine... *)
  ignore (compile {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", _), kept(q).|});
  (* ...but sending only when a stored value is a certain secret is not *)
  let m = rejected "existence through state" {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q), kept("x" ++ note()).|} in
  expect "existence through state" m "the constant";
  (* another field of the same form is another element: not allowed *)
  let m =
    rejected "another form field"
      {|ask(rid, p) :- request(rid, _, "/ask"), form(rid, "q", _), form(rid, "password", p).|}
  in
  expect "another field" m "form element the contract does not name";
  (* nor is a field the rule does not name *)
  let m =
    rejected "a field chosen by a variable"
      {|ask(rid, v) :- request(rid, _, "/ask"), form(rid, "q", _), form(rid, k, v), k != "password".|}
  in
  expect "variable field" m "form element the contract does not name";
  (* a contract names the element: the whole column would allow every field *)
  let m =
    rejected "a whole column"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" x from form.value.|}
  in
  expect "whole column" m "form holds many elements; say which";
  (* sources are inputs *)
  let m =
    rejected "a state source"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" x from kept.q.|}
  in
  expect "state source" m "sources are inputs";
  (* in a sandbox, the only way out is a contract *)
  Elab.sandbox := true;
  let m = rejected "a port in a sandbox" {|extern h = "cat".
output o(rid: int, x: str) to h|} in
  expect "sandbox" m "only through its to net contracts";
  (* nor through a tick rolled back on purpose: a run-time check could fail
     on a secret, and the request in that tick would not be sent *)
  let m =
    match Elab.compile
      {|input form(rid: int, key: str, value: str)
view probe(rid: int, n: int)
probe(rid, 1) :- form(rid, "password", p), len(p) > 3.
probe(rid, 2) :- form(rid, "password", p), len(p) > 3.
checked key probe(rid).|}
    with
    | _ -> failwith "accepted a run-time check in a sandbox"
    | exception Ast.Error (_, msg) -> msg
  in
  expect "checked outcome" m "proves every outcome";
  Elab.sandbox := false;
  (* the raw message holds every message, whatever it is *)
  let m =
    rejected "the raw message"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
input ws_msg(rid: int, conn: int, text: str)
to net other(x: str) post "https://example.com/x" x from ws_msg.text.|}
  in
  expect "raw message" m "ws_msg.text is every message";
  (* a request's path names its element too *)
  let m =
    rejected "every path"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" x from request.path.|}
  in
  expect "every path" m "request holds many elements; say which";
  (* an element one contract names is no free constant for another *)
  let m =
    rejected "another contract's element name"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" x from "hi" when request[path = "/x"].
other(rid, "q") :- request(rid, _, "/x").|}
  in
  expect "element name" m "x can depend on the constant \"q\"";
  print_endline "egress: contracts accepted and rejected as expected";
  (* URLs that lead back to the server *)
  List.iter
    (fun (u, ok) ->
      if Olc.Server.local_url u <> ok then failwith (Printf.sprintf "local_url %S should be %b" u ok))
    [ ("/", true); ("/a/b?c=d#e", true); ("page", true); ("?x=1", true); ("#top", true); ("a:b/c", false);
      ("https://evil.example/", false); ("//evil.example/", false); ("/\\evil.example", false);
      ("\\\\evil.example", false); (" https://evil.example", false); ("java\nscript:alert(1)", false);
      ("HTTP://evil", false); ("mailto:x@y", false); ("/a:b", true); ("./x:y", true) ];
  print_endline "egress: the sandbox's local URLs are as expected";
  List.iter
    (fun (t, is) -> if Olc.Server.script_type t <> is then failwith (Printf.sprintf "script_type %S should be %b" t is))
    [ ("text/javascript", true); ("application/javascript; charset=utf-8", true); (" Text/ECMAScript ", true);
      ("text/jscript", true); ("text/html; charset=utf-8", false); ("text/plain", false); ("application/json", false) ];
  print_endline "egress: the sandbox refuses script content types";
  List.iter
    (fun (v, ok) -> if Olc.Server.header_safe v <> ok then failwith (Printf.sprintf "header_safe %S should be %b" v ok))
    [ ("text/html; charset=utf-8", true); ("/next", true); ("text/html;\nLocation: https://evil.example/", false);
      ("text/html;\r\n\r\n<script>", false); ("/\nX: y", false); ("a\tb", false) ];
  print_endline "egress: header values a program supplies stay one line";
  (* response_header: which headers a program may add, sandboxed or not *)
  let allowed sandboxed (n, v) =
    Elab.sandbox := sandboxed;
    let r = Result.is_ok (Olc.Server.program_header n v) in
    Elab.sandbox := false;
    r
  in
  List.iter
    (fun (h, plain, sandboxed) ->
      if allowed false h <> plain || allowed true h <> sandboxed then
        failwith (Printf.sprintf "response_header %s: %s should be %b, sandboxed %b" (fst h) (snd h) plain sandboxed))
    [ (("Set-Cookie", "sid=1; HttpOnly"), true, true); (("Cache-Control", "no-store"), true, true);
      (("Access-Control-Allow-Origin", "*"), true, false); (("Refresh", "0; url=https://evil.example"), true, false);
      (("Link", "<https://evil.example>; rel=preload"), true, false); (("Content-Length", "0"), false, false);
      (("content-security-policy", "default-src *"), false, false); (("Location", "https://evil.example"), false, false);
      (("Referrer-Policy", "unsafe-url"), true, false); (("Set-Cookie", "a=1\r\nLocation: x"), false, false);
      (("Bad Name", "x"), false, false); (("", "x"), false, false) ];
  print_endline "egress: programs add only their own headers, and a sandboxed one only those that send nothing away";
  (* A client can turn anything shown to it into both a message and a bit
     controlling whether it sends one. Each contract covers both channels. *)
  let feedback visible sources =
    {|from client echoed(q: str).
input tick(rid: int)
|} ^ visible ^ {|
to net forward(q: str) post "https://example.com/forward"
  q from echoed.q|} ^ sources ^ {|
  when echoed|} ^ sources ^ {|.
forward(rid, q) :- echoed(rid, _, q).
|}
  in
  let visible =
    [ "to client shown(q: str).\nshown(1, 1, \"classified\").\n";
      "state hidden(q: str)\nkey hidden(q).\ninit hidden(\"classified\").\nkeep hidden.\nshare hidden.\n";
      "output response(rid: int, status: int, ctype: str, body: str)\nresponse(rid, 200, \"text/plain\", \"classified\") :- tick(rid).\n";
      "output ws_send(rid: int, conn: int, text: str)\nws_send(rid, 1, \"classified\") :- tick(rid).\n" ]
  in
  Elab.sandbox := true;
  List.iter
    (fun v ->
      (match Elab.compile (feedback v "") with
       | _ -> failwith "a client can launder server data through an egress source"
       | exception Ast.Error (_, m) ->
           expect "feedback diagnostic" m "client input (an HTTP request or WebSocket event) may repeat";
           expect "feedback source" m "classified")) visible;
  ignore (Elab.compile (feedback (List.nth visible 0) ", \"classified\""));
  ignore (Elab.compile (feedback (List.nth visible 1) ", \"classified\""));
  ignore (Elab.compile (feedback (List.nth visible 2) ", \"classified\", \"text/plain\", tick"));
  ignore (Elab.compile (feedback (List.nth visible 3) ", \"classified\", tick"));
  (* A client with no server data can still send fresh input. *)
  ignore (Elab.compile (feedback "" ""));
  Elab.sandbox := false;
  ignore (Elab.compile (feedback (List.nth visible 0) ""));
  print_endline "egress: sandboxed client feedback covers messages, shared state and HTTP data"
