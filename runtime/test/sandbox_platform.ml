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
      "Referrer-Policy: no-referrer\r\n"; "X-Content-Type-Options: nosniff\r\n" ];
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
  print_endline "sandbox platform: Origin, DNS header and exact stored integers"
