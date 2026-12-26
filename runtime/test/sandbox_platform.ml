(* Wire headers, WebSocket admission and SQLite integer round trips. *)
open Oc_core
open Olc

let contains s sub =
  let rec go i = i + String.length sub <= String.length s &&
    (String.sub s i (String.length sub) = sub || go (i + 1)) in
  go 0

let () =
  List.iter
    (fun (origin, allowed) ->
      let headers = ("host", "Example.COM:8787") :: origin in
      if Server.websocket_origin_ok headers <> allowed then failwith "WebSocket Origin admission")
    [ ([], true); ([ "origin", "http://example.com:8787" ], true);
      ([ "origin", "https://EXAMPLE.COM:8787" ], true);
      ([ "origin", "https://evil.example" ], false);
      ([ "origin", "http://example.com" ], false);
      ([ "origin", "null" ], false);
      ([ "origin", "example.com:8787" ], false);
      ([ "origin", "http://user@example.com:8787" ], false);
      ([ "origin", "http://example.com:8787/path" ], false);
      ([ "origin", "file://example.com:8787" ], false);
      ([ "origin", "http://example.com:8787"; "origin", "https://evil.example" ], false) ];
  if Server.websocket_origin_ok [ "origin", "http://example.com" ] then failwith "Origin without Host";
  if Server.websocket_origin_ok [ "origin", "http://example.com"; "host", "example.com"; "host", "evil.example" ] then
    failwith "Origin with duplicate Host";
  (* Assert the actual HTTP response, including platform-owned headers. *)
  let readfd, writefd = Unix.socketpair Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  Elab.sandbox := true;
  Server.send writefd 200 [ "Content-Type", "text/plain" ] "ok";
  Elab.sandbox := false;
  Unix.shutdown writefd Unix.SHUTDOWN_SEND;
  let input = Unix.in_channel_of_descr readfd in
  let response = Buffer.create 512 in
  (try while true do Buffer.add_char response (input_char input) done with End_of_file -> ());
  close_in input;
  Unix.close writefd;
  let response = Buffer.contents response in
  List.iter (fun h -> if not (contains response h) then failwith ("missing header: " ^ h))
    [ "X-DNS-Prefetch-Control: off\r\n"; "Content-Security-Policy:";
      "Referrer-Policy: same-origin\r\n"; "X-Content-Type-Options: nosniff\r\n" ];
  Elab.sandbox := true;
  if Result.is_ok (Server.program_header "X-DNS-Prefetch-Control" "on") then failwith "program overrides DNS policy";
  Elab.sandbox := false;
  (* INTEGER affinity must never coerce a huge integer to a lossy REAL. *)
  let p = Elab.compile "state number(n: int)\nkey number(n).\nkeep number.\n" in
  let path = Filename.temp_file "ol_bigints" ".sqlite" in
  let values = List.map (fun s -> VInt (Big_int_Z.big_int_of_string s))
    [ "0"; "4611686018427387903"; "4611686018427387904";
      "9223372036854775807"; "9223372036854775808"; "-9223372036854775809";
      "12345678901234567890123456789012345678901234567890" ] in
  let facts = add_facts (List.map (fun v -> (Lexer.intern "number", [ v ])) values) [] in
  let store, _, _, _ = Storage.open_db path p in
  ignore (Storage.write_delta store ~dels:[] ~adds:facts ~last_rid:7);
  Storage.close store;
  let store, loaded, rid, _ = Storage.open_db path p in
  if add_facts loaded [] <> facts || rid <> 7 then failwith "SQLite lost integer precision";
  ignore (Storage.write_delta store ~dels:facts ~adds:[] ~last_rid:8);
  Storage.close store;
  let store, loaded, rid, _ = Storage.open_db path p in
  if loaded <> [] || rid <> 8 then failwith "SQLite cannot delete exact large integers";
  Storage.close store;
  Sys.remove path;
  (* Strict HTTP/1.1 framing: reject smuggling vectors and malformed headers. *)
  let expect_bad label req =
    match Server.parse_request req with
    | `Bad _ -> ()
    | _ -> failwith ("expected bad HTTP request: " ^ label)
  in
  expect_bad "transfer-encoding" "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
  expect_bad "duplicate content-length" "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab";
  expect_bad "signed content-length" "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: +1\r\n\r\na";
  expect_bad "whitespace before colon" "GET / HTTP/1.1\r\nHost : a\r\n\r\n";
  expect_bad "bare LF line" "GET / HTTP/1.1\nHost: a\r\n\r\n";
  (match Server.parse_request "POST /ok HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nhi" with
   | `Req (r, "HTTP/1.1", _) when r.body = "hi" -> ()
   | _ -> failwith "valid HTTP POST rejected");
  (* Hardened Page_html sanitization: <meta>, <link>, srcset/ping, <script> children. *)
  let z n = VInt (Zint.z_of_int n) in
  let page_node k n p pn pos tag = ("node", [ VStr k; z n; VStr p; z pn; z pos; VStr tag ]) in
  let page_attr k n a v = ("attr", [ VStr k; z n; VStr a; VStr v ]) in
  let reject_page label facts =
    match Page_html.render ~sandbox:true facts with
    | exception Failure _ -> ()
    | _ -> failwith ("Page_html accepted blocked markup: " ^ label)
  in
  reject_page "meta refresh"
    [ page_node "m" 1 "root" 0 0 "meta"; page_attr "m" 1 "http-equiv" "refresh"; page_attr "m" 1 "content" "0;url=https://evil.example" ];
  reject_page "meta ol-base"
    [ page_node "m" 1 "root" 0 0 "meta"; page_attr "m" 1 "name" "ol-base"; page_attr "m" 1 "content" "https://evil.example/" ];
  reject_page "external stylesheet"
    [ page_node "l" 1 "root" 0 0 "link"; page_attr "l" 1 "rel" "stylesheet"; page_attr "l" 1 "href" "https://evil.example/x.css" ];
  reject_page "external srcset"
    [ page_node "i" 1 "root" 0 0 "img"; page_attr "i" 1 "src" "/a.png"; page_attr "i" 1 "srcset" "https://evil.example/a.png 2x" ];
  reject_page "external ping"
    [ page_node "a" 1 "root" 0 0 "a"; page_attr "a" 1 "href" "/ok"; page_attr "a" 1 "ping" "https://evil.example/p" ];
  (match Page_html.render ~sandbox:false
     [ page_node "s" 1 "root" 0 0 "script"; page_attr "s" 1 "src" "/ol.js"; page_node "c" 2 "s" 1 0 "span" ] with
   | exception Failure _ -> ()
   | _ -> failwith "Page_html accepted <script> with children");
  let valid_html =
    Page_html.render ~sandbox:true
      [ page_node "m" 1 "root" 0 0 "meta"; page_attr "m" 1 "charset" "utf-8";
        page_node "l" 2 "root" 0 1 "link"; page_attr "l" 2 "rel" "stylesheet"; page_attr "l" 2 "href" "/app.css" ]
  in
  if not (contains valid_html "charset=\"utf-8\"" && contains valid_html "href=\"/app.css\"") then
    failwith ("Page_html dropped valid head tags: " ^ valid_html);
  (* Hardened Storage.decode: malformed or deeply nested blobs raise Storage.Error. *)
  List.iter
    (fun (label, bad) ->
      match Storage.decode bad with
      | exception Storage.Error _ -> ()
      | _ -> failwith ("Storage.decode accepted malformed blob: " ^ label))
    [ ("empty", ""); ("neg-len", "s-1:x"); ("trunc-str", "s10:abc");
      ("trailing", "tx"); ("deep-list", String.make 300 'c' ^ "n") ];
  print_endline "sandbox platform: Origin, DNS header, HTTP framing, Page_html, Storage.decode and exact stored integers"
