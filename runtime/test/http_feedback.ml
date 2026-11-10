(* Browser feedback includes ordinary HTTP: a same-server redirect can turn
   a secret into a query parameter, and a Set-Cookie header comes back too. *)
open Oc_core
open Olc

let contains s sub =
  let rec go i = i + String.length sub <= String.length s &&
    (String.sub s i (String.length sub) = sub || go (i + 1)) in
  go 0

let compile sandbox source =
  let previous = !Elab.sandbox in
  Fun.protect ~finally:(fun () -> Elab.sandbox := previous)
    (fun () -> Elab.sandbox := sandbox; Elab.compile source)

let rejected why source expected =
  match compile true source with
  | _ -> failwith ("accepted browser feedback: " ^ why)
  | exception Ast.Error (_, msg) ->
      List.iter (fun part -> if not (contains msg part) then
        failwith (Printf.sprintf "%s: expected %S in:\n%s" why part msg)) expected

let relay extra = {|
input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output redirect(rid: int, location: str)
to net forward(q: str) post "https://example.com/forward"
  q from form.value[key = "q"]
  when request[path = "/relay"], form[key = "q"]|} ^ extra ^ {|.
redirect(rid, "/relay?q=" ++ "classified") :- request(rid, _, "/start").
forward(rid, q) :- request(rid, _, "/relay"), form(rid, "q", q).
|}

let () =
  (* Run the attack through the actual HTTP input decoder and reply builder.
     No outside network call is made: the second tick's outbound fact is the leak. *)
  let p = compile false (relay "") in
  let http rid target = EvHttp (Zint.z_of_int rid, Zint.z_of_int rid, "GET", target, "", "", [], "") in
  let run state event =
    match tick 100_000 p.Elab.prog state (inputs_of p.Elab.prog.decls (Server.schema p) event) with
    | Some result -> result
    | None -> failwith "HTTP relay tick failed"
  in
  let state, output = run p.Elab.init (http 1 "/start") in
  let previous = !Elab.sandbox in
  let status, headers, _ = Fun.protect ~finally:(fun () -> Elab.sandbox := previous)
    (fun () -> Elab.sandbox := true; Server.respond 1 (Server.Committed output)) in
  let target = List.assoc "Location" headers in
  if status <> 303 || target <> "/relay?q=classified" then failwith "expected a local redirect";
  let forwards event =
    let _, output = run state event in
    if not (List.mem ("forward", [ VInt (ev_rid event); VStr "classified" ]) output) then
      failwith "the relay did not forward its form value"
  in
  forwards (http 2 target);
  (* A form submission reaches the same source as a redirected query. *)
  forwards (EvHttp (Zint.z_of_int 3, Zint.z_of_int 3, "POST", "/relay",
    "application/x-www-form-urlencoded", "q=classified", [], ""));
  rejected "redirect to query parameter" (relay "")
    [ "classified"; "whether a request is sent"; "client input (an HTTP request or WebSocket event) may repeat" ];
  (* Naming all of the redirect's sources is explicit permission, and must pass
     both the dependency diagnostics and the extracted flow checker. *)
  ignore (compile true (relay ", request[path = \"/start\"], \"/relay?q=\", \"classified\""));
  print_endline "HTTP feedback: local redirect is executable but requires its sources in the sandbox contract"

let () =
  (* Every browser-controlled HTTP input, plus connection lifecycle events.
     random's bits are host-generated, but whether its HTTP request occurs
     is controlled by the browser, so its presence is a feedback source too. *)
  let incoming =
    [ ("request", "method: str, path: str", "str", "request.method[path = \"/relay\"]", "request[path = \"/relay\"]", "request(rid, q, \"/relay\")");
      ("segment", "pos: int, seg: str", "str", "segment.seg[pos = 0]", "segment[pos = 0]", "segment(rid, 0, q)");
      ("form", "key: str, value: str", "str", "form.value[key = \"q\"]", "form[key = \"q\"]", "form(rid, \"q\", q)");
      ("header", "name: str, value: str", "str", "header.value[name = \"cookie\"]", "header[name = \"cookie\"]", "header(rid, \"cookie\", q)");
      ("cookie", "name: str, value: str", "str", "cookie.value[name = \"q\"]", "cookie[name = \"q\"]", "cookie(rid, \"q\", q)");
      ("random", "hex: str", "str", "random.hex", "random", "random(rid, q)");
      ("ws_open", "conn: int", "int", "ws_open.conn", "ws_open", "ws_open(rid, q)");
      ("ws_close", "conn: int", "int", "ws_close.conn", "ws_close", "ws_close(rid, q)") ]
  in
  let visible =
    [ ("response", "output response(rid: int, status: int, ctype: str, body: str)\nresponse(1, 200, \"\", \"classified\").\n", "\"classified\"");
      ("redirect", "output redirect(rid: int, location: str)\nredirect(1, \"/relay?q=\" ++ \"classified\").\n", "\"/relay?q=\", \"classified\"");
      ("cookie header", "output response_header(rid: int, name: str, value: str)\nresponse_header(1, \"Set-Cookie\", \"q=\" ++ \"classified\").\n", "\"Set-Cookie\", \"q=\", \"classified\"");
      ("message", "to client shown(q: str).\nshown(1, 1, \"classified\").\n", "\"classified\"");
      ("shared state", "state hidden(q: str)\nkey hidden(q).\ninit hidden(\"classified\").\nkeep hidden.\nshare hidden.\n", "\"classified\"") ]
  in
  List.iter
    (fun (name, cols, ty, col, row, atom) ->
      let program visible allowed when_ =
        Printf.sprintf "input %s(rid: int, %s)\n%s\nto net forward(q: %s) post \"https://example.com/forward\"\n  q from %s%s\n  %s\nforward(rid, q) :- %s.\n"
          name cols visible ty col allowed when_ atom
      in
      ignore (compile true (program "" "" ("when " ^ row ^ ".")));
      ignore (compile true (program "" "" "."));
      List.iter
        (fun (sink, shown, sources) ->
          let source = program shown "" ("when " ^ row ^ ".") in
          rejected (name ^ " via " ^ sink) source [ "classified"; "whether a request is sent" ];
          ignore (compile false source);
          ignore (compile true (program shown "" ("when " ^ row ^ ", " ^ sources ^ ".")));
          (* An omitted when clause infers presence from the field's source. *)
          rejected (name ^ " with inferred when via " ^ sink) (program shown "" ".") [ "classified" ];
          (* Constants allowed in a field do not authorize the inferred
             sending decision: it still needs an explicit when clause. *)
          rejected (name ^ " with field-only permission via " ^ sink)
            (program shown (", " ^ sources) ".") [ "whether a request is sent"; "classified" ])
        visible)
    incoming;
  (* A column source alone must trigger feedback too, even when it is unused
     by the sending rule. The when policy must not borrow a field's allowance. *)
  let column sources = {|
input tick(rid: int)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
response(1, 200, "", "classified").
to net forward(q: str) post "https://example.com/forward"
  q from form.value[key = "q"]|} ^ sources ^ {|
  when tick.
forward(rid, "") :- tick(rid).
|} in
  rejected "HTTP column source" (column "") [ "q can depend on"; "classified" ];
  ignore (compile true (column ", \"classified\""));
  rejected "a field cannot authorize the sending decision"
    ({|input form(rid: int, key: str, value: str)
output redirect(rid: int, location: str)
redirect(1, "classified").
to net forward(q: str) post "https://example.com/forward"
  q from form.value[key = "q"], "classified"
  when form[key = "q"].
forward(rid, q) :- form(rid, "q", q).
|}) [ "whether a request is sent"; "classified" ];
  print_endline "HTTP feedback: fields, presence, inferred when, cookies and connection events require visible sources"
