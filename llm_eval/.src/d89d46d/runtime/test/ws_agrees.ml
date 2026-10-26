(* The WebSocket handshake: SHA-1 and base64 against known values, including
   the worked example from RFC 6455, and framing round trips. *)
open Olc

let () =
  let hex s = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.of_seq (String.to_seq s))) in
  assert (hex (Websocket.sha1 "") = "da39a3ee5e6b4b0d3255bfef95601890afd80709");
  assert (hex (Websocket.sha1 "abc") = "a9993e364706816aba3e25717850c26c9cd0d89d");
  assert (hex (Websocket.sha1 (String.make 1000 'a')) = "291e9a6c66994949b57ba5e650361e98fc36b1ba");
  assert (Websocket.accept_key "dGhlIHNhbXBsZSBub25jZQ==" = "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
  (* a masked client frame, as browsers send it *)
  let mask_frame payload =
    let m = "\x37\xfa\x21\x3d" in
    let len = String.length payload in
    let hdr = if len < 126 then String.make 1 (Char.chr (0x80 lor len))
      else "\xfe" ^ String.make 1 (Char.chr (len lsr 8)) ^ String.make 1 (Char.chr (len land 0xff)) in
    "\x81" ^ hdr ^ m ^ String.init len (fun i -> Char.chr (Char.code payload.[i] lxor Char.code m.[i land 3]))
  in
  List.iter (fun p ->
    match Websocket.parse (mask_frame p ^ "extra") with
    | Some (f, used) -> assert (f.Websocket.payload = p && f.opcode = 1 && f.fin && used = String.length (mask_frame p))
    | None -> assert false) [ ""; "Hello"; String.make 300 'x' ];
  assert (Websocket.parse "\x81" = None);
  print_endline "websocket: sha1, handshake key and framing agree with known values"
