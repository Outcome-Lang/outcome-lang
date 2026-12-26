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
      (("content-security-policy", "default-src 'none'"), true, false); (("Location", "https://evil.example"), false, false);
      (("Referrer-Policy", "unsafe-url"), true, false); (("Set-Cookie", "a=1; Domain=example.com"), true, false);
      (("Set-Cookie", "a=1\r\nLocation: x"), false, false);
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
  print_endline "egress: sandboxed client feedback covers messages, shared state and HTTP data";
  (* Streamed replies: the relations a stream contract declares, the JSON of
     each piece read by the verified decoder, and closing a stream as a
     sink of its own. *)
  let stream stop rules =
    {|
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
to net ask(id: int, q: str)
  post "https://example.com/ask"
  id from request.rid
  q from form.value[key = "q"]
  when request[path = "/ask"], form[key = "q"], form.value[key = "q"]
  reply stream sse json(delta: str from choices[0].delta.content)|} ^ stop ^ {|.
state said(id: int, t: str)
state note(t: str)
key note(t).
init note("the staff room code is 4417").
keep note.
ask(rid, rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
next said(id, "") :- ask(_, id, _).
next said(id, t ++ d) :- said(id, t), ask_event(_, id, _, _, d), len(t) + len(d) <= 100.
next said(id, t) :- said(id, t), not ask_event(_, id, _, _, _).
|} ^ rules
  in
  let srejected why stop rules =
    match Elab.compile (stream stop rules) with
    | _ -> failwith ("accepted, but should be rejected: " ^ why)
    | exception Ast.Error (_, msg) -> msg
  in
  (* never closing a stream needs no stop clause *)
  let p = Elab.compile (stream "" "") in
  let cols r = List.map fst (List.assoc r p.Elab.rels).Elab.cols in
  let same why a b = if a <> b then failwith (why ^ ": " ^ String.concat ", " a) in
  same "ask_chunk" (cols "ask_chunk") [ "rid"; "id"; "q"; "seq"; "status"; "body" ];
  same "ask_event" (cols "ask_event") [ "rid"; "id"; "q"; "seq"; "delta" ];
  same "ask_reply" (cols "ask_reply") [ "rid"; "id"; "q"; "status"; "body" ];
  same "ask_stop" (cols "ask_stop") [ "rid"; "id"; "q" ];
  if List.mem_assoc "ask_data" p.Elab.rels then failwith "a streamed reply has no ask_data";
  if (List.assoc "ask_stop" p.Elab.rels).Elab.role <> Ast.ROutput then failwith "ask_stop is an output";
  same "to the net port" (List.sort compare (List.map fst (List.filter (fun (_, port) -> port = "%net") p.Elab.ports_out))) [ "ask"; "ask_stop" ];
  same "from the net port" (List.sort compare (List.map fst (List.filter (fun (_, port) -> port = "%net") p.Elab.ports_in))) [ "ask_chunk"; "ask_reply" ];
  (match p.Elab.nets with
   | [ n ] -> if n.Elab.net_stream <> Some "sse" then failwith "the net port is told the reply is a stream of events"
   | _ -> failwith "one request");
  (match p.Elab.egress_report with
   | [ r ] ->
       expect "stream report" r "each server-sent event comes in as ask_chunk";
       expect "stream report" r "comes in as ask_event"
   | _ -> failwith "one request in the report");
  (* each piece's JSON, by the verified decoder: the request's fields and the
     piece's number are kept, then the declared field *)
  let module C = Oc_core in
  let z = Zint.z_of_int in
  let piece body = C.ext_facts p.Elab.exts p.Elab.jsons (z 9) (C.encode "ask_chunk" [ C.VInt (z 7); C.VStr "hi"; C.VInt (z 3); C.VInt (z 200); C.VStr body ]) in
  (match piece {|{"choices":[{"delta":{"content":"Hel"}}]}|} with
   | [ ("ask_chunk", _); ("ask_event", [ C.VInt r; C.VInt id; C.VStr "hi"; C.VInt seq; C.VStr "Hel" ]) ]
     when Zint.int_of_z r = 9 && Zint.int_of_z id = 7 && Zint.int_of_z seq = 3 -> ()
   | fs -> failwith (Printf.sprintf "a piece with the declared JSON gives its chunk and its event (%d facts)" (List.length fs)));
  (* a piece that is not that JSON (the "[DONE]" some services end with) is a chunk alone *)
  (match piece "[DONE]" with
   | [ ("ask_chunk", _) ] -> ()
   | _ -> failwith "a piece without the declared JSON gives only its chunk");
  (* the end of the stream is no event *)
  (match C.ext_facts p.Elab.exts p.Elab.jsons (z 9) (C.encode "ask_reply" [ C.VInt (z 7); C.VStr "hi"; C.VInt (z 200); C.VStr "" ]) with
   | [ ("ask_reply", _) ] -> ()
   | _ -> failwith "the end of a stream is its reply alone");
  (* closing a stream is seen by the service: what it depends on is checked *)
  let full = {|ask_stop(rid, id, q) :- ask_event(rid, id, q, _, d), said(id, t), len(t) + len(d) > 100.|} in
  let m = srejected "a stop that depends on the events, with no stop clause" "" full in
  expect "stop sink" m "whether a stream is closed (ask_stop) can depend on";
  expect "stop sink" m "to allow that: stop when";
  expect "stop sink" m "ask_event.delta";
  ignore
    (Elab.compile
       (stream
          {|
  stop when request[path = "/ask"], form[key = "q"], form.value[key = "q"], request.rid, ask_event, ask_event.id, ask_event.q, ask_event.delta|}
          full));
  (* a secret may not decide it *)
  let m =
    srejected "a stop that depends on a secret"
      {|
  stop when ask_event, ask_event.id, ask_event.q|}
      {|ask_stop(rid, id, q) :- ask_event(rid, id, q, _, _), note(n), len(n) > 3.|}
  in
  expect "stop on a secret" m "whether a stream is closed (ask_stop) can depend on";
  (* nor may it name a stream by one *)
  let m =
    srejected "a stop that carries a secret"
      {|
  stop when ask_event, ask_event.id|}
      {|ask_stop(rid, id, n) :- ask_event(rid, id, _, _, _), note(n).|}
  in
  expect "stop carries a secret" m "the constant \"the staff room code is 4417\"";
  (* stop when is for streams; a stream's names are taken *)
  let m =
    rejected "stop when without a stream"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" x from "hi" when request[path = "/x"] stop when request[path = "/x"].|}
  in
  expect "stop without stream" m "its reply is not a stream";
  let m = srejected "a relation with a stream's name" "" "view ask_stop(rid: int)\n" in
  expect "declared twice" m "ask_stop is declared twice";
  let m =
    rejected "a stream field called seq"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(seq: int) post "https://example.com/x" reply stream lines.|}
  in
  expect "seq" m "cannot be called seq";
  let m =
    rejected "an unknown way to cut a stream"
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net other(x: str) post "https://example.com/x" reply stream bytes.|}
  in
  expect "framing" m "sse (server-sent events) or lines";
  (* lines, without JSON: chunks only *)
  let p =
    compile
      {|ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
to net tail(x: str) get "https://example.com/log" x from "all" when request[path = "/tail"] reply stream lines.
tail(rid, "all") :- request(rid, _, "/tail").|}
  in
  if List.mem_assoc "tail_event" p.Elab.rels || not (List.mem_assoc "tail_chunk" p.Elab.rels) then
    failwith "a stream without json(...) has chunks and no events";
  print_endline "egress: streamed replies declare their pieces, and closing one is a checked sink";
  (* the headers that frame and route a request are the platform's *)
  let net ?(when_ = {|x from "hi" when request[path = "/x"]|}) url =
    Printf.sprintf "input  request(rid: int, method: str, path: str)\nto net other(x: str) post %s\n  %s.\nother(rid, \"hi\") :- request(rid, _, \"/x\").\n" url when_
  in
  let refused why url needle =
    match Elab.compile (net url) with
    | _ -> failwith ("accepted, but should be rejected: " ^ why)
    | exception Ast.Error (_, msg) -> expect why msg needle
  in
  List.iter
    (fun h -> refused ("the header " ^ h) (Printf.sprintf {|"https://example.com/x" header %S = "v"|} h) "does not set the header")
    [ "Host"; "host"; "Content-Length"; "content_length"; "Transfer-Encoding"; "Connection"; "Keep-Alive"; "Upgrade"; "TE";
      "Trailer"; "Expect"; "Proxy-Authorization"; "proxy_connection"; "Forwarded"; "X-Forwarded-For"; "X-Real-IP" ];
  ignore (Elab.compile (net {|"https://example.com/x" header "X-Api-Key" = secret KEY header "Accept" = "text/plain" header "X-Host" = "v"|}));
  (* a secret crosses the network over https only *)
  List.iter
    (fun url -> refused ("a secret to " ^ url) (Printf.sprintf {|%S header "X-Api-Key" = secret KEY|} url) "goes over https://")
    [ "http://example.com/x"; "http://localhost.example.com/x"; "http://127.0.0.1.example.com:8080/x"; "http://10.0.0.1/x"; "http://localhost:80.example.com/x" ];
  List.iter
    (fun url -> ignore (Elab.compile (net (Printf.sprintf {|%S header "X-Api-Key" = secret KEY|} url))))
    [ "https://example.com/x"; "http://localhost:8799/x"; "http://127.0.0.1/x"; "http://[::1]:8080/x"; "http://LOCALHOST/x" ];
  ignore (Elab.compile (net {|"http://example.com/x" header "Accept" = "text/plain"|}));
  Unix.putenv "OL_NET_ALLOW_HTTP_SECRETS" "1";
  ignore (Elab.compile (net {|"http://example.com/x" header "X-Api-Key" = secret KEY|}));
  (* to the hosts the operator names, and no other *)
  Unix.putenv "OL_NET_ALLOW_HTTP_SECRETS" "other.internal, Processor.internal";
  ignore (Elab.compile (net {|"http://processor.internal/x" header "X-Api-Key" = secret KEY|}));
  List.iter
    (fun url -> refused ("a secret to " ^ url) (Printf.sprintf {|%S header "X-Api-Key" = secret KEY|} url) "goes over https://")
    [ "http://example.com/x"; "http://processor.internal.example.com/x"; "http://processor.internal:8080/x" ];
  Unix.putenv "OL_NET_ALLOW_HTTP_SECRETS" "";
  (* a secret granted for a host goes there only, in a sandbox or not *)
  let key = net {|"https://example.com/x" header "X-Api-Key" = secret KEY|} in
  Elab.secret_grants := Some [ ("KEY", "Example.com"); ("OTHER", "b.example") ];
  ignore (Elab.compile key);
  Elab.secret_grants := Some [ ("OTHER", "b.example") ];
  ignore (Elab.compile key);
  Elab.secret_grants := Some [ ("KEY", "b.example") ];
  (match Elab.compile key with
   | _ -> failwith "a secret for another host than it is granted for: accepted"
   | exception Ast.Error (_, msg) -> expect "a grant" msg "the secret KEY is given for b.example, not for example.com");
  Elab.secret_grants := None;
  (* every hole of a body template is a field, wherever it stands *)
  List.iter
    (fun (t, hole) -> refused ("the template " ^ t) (Printf.sprintf {|"https://example.com/x" body %S|} t) (hole ^ ", which is not one of its fields"))
    [ ({|{"a":{{x}},"b":{{nope}}}|}, "{{nope}}"); ({|{{ {"a":{{x}},"b":{{nope}}}|}, "{{nope}}"); ({|{{x} {{y}}|}, "{{y}}"); ("{{{y}}}", "{{y}}") ];
  ignore (Elab.compile (net {|"https://example.com/x" body "{\"m\":[{\"c\":{{x}}}],\"t\":\"{{ not a hole }} {{x\"}"|}));
  (* a header or a cookie is one of many: say which *)
  let reads r = Printf.sprintf
    "input  request(rid: int, method: str, path: str)\ninput  %s(rid: int, name: str, value: str)\nto net other(x: str) post \"https://example.com/x\"\n  x from %s.value%s when %s%s.\nother(rid, v) :- %s(rid, \"lang\", v).\n" r r in
  List.iter
    (fun r ->
      (match Elab.compile (reads r "" r "" r) with
       | _ -> failwith (r ^ ".value without a name, accepted")
       | exception Ast.Error (_, msg) -> expect r msg "holds many elements; say which");
      let e = {|[name = "lang"]|} in
      ignore (Elab.compile (reads r e r e r)))
    [ "header"; "cookie" ];
  print_endline "egress: a contract sets no routing header, sends a secret over https, and names its fields, headers and cookies";
  (* A reply repeats its request's fields. Passing one on is covered only by a contract
     that covers what the first request was sent with. *)
  let relay ?(reply = "audit_reply") from when_ rule =
    Printf.sprintf
      {|input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
to net audit(pw: str) post "https://a.example/x"
  pw from form.value[key = "password"] when request[path = "/login"], form[key = "password"]%s.
to net stats(y: str) post "https://b.example/y" y from %s when %s.
audit(rid, p) :- request(rid, _, "/login"), form(rid, "password", p).
stats(rid, %s) :- %s.
|} (if reply = "audit_reply" then "" else " reply stream lines") from when_ (if rule = `Field then "p" else "b")
      (if reply = "audit_reply" then "audit_reply(rid, p, _, b)" else "audit_chunk(rid, p, _, _, b)")
  in
  let covered = {|request[path = "/login"], form[key = "password"]|} in
  List.iter
    (fun reply ->
      List.iter
        (fun (what, text) ->
          match Elab.compile text with
          | _ -> failwith (what ^ ": accepted")
          | exception Ast.Error (_, msg) ->
              expect what msg "a reply repeats what its request was sent with";
              expect what msg {|[key = "password"]|})
        [ ("a field passed on through a reply", relay ~reply (reply ^ ".pw") reply `Field);
          ("a field passed on, its request covered", relay ~reply (reply ^ ".pw") (reply ^ ", " ^ covered) `Field);
          ("a request sent because another was", relay ~reply (reply ^ ".body") reply `Body) ];
      ignore (Elab.compile (relay ~reply (reply ^ {|.pw, form.value[key = "password"]|}) (reply ^ ", " ^ covered) `Field));
      ignore (Elab.compile (relay ~reply (reply ^ ".body") (reply ^ ", " ^ covered) `Body)))
    [ "audit_reply"; "audit_chunk" ];
  print_endline "egress: a contract that names a reply covers what its request was sent with"
