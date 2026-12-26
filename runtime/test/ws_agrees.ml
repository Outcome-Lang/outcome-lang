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
    | None -> assert false) [ ""; "Hello"; String.make 300 'x'; String.init 16384 (fun i -> Char.chr (i land 0xff)) ];
  assert (Websocket.parse "\x81" = None);
  let must_reject label frame =
    match Websocket.parse frame with
    | exception Websocket.Protocol _ -> ()
    | _ -> failwith ("expected Websocket.Protocol for " ^ label)
  in
  (* Bit-63 64-bit length (must never truncate to a tiny OCaml int) *)
  must_reject "bit-63 length" "\x81\xff\x80\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00x";
  (* Non-zero upper 32 bits in 64-bit length *)
  must_reject "high-32 length" "\x81\xff\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00";
  (* Non-minimal 16-bit and 64-bit length encodings *)
  must_reject "non-minimal 16-bit" "\x81\xfe\x00\x05\x00\x00\x00\x00hello";
  must_reject "non-minimal 64-bit" "\x81\xff\x00\x00\x00\x00\x00\x00\x00\x05\x00\x00\x00\x00hello";
  (* Unmasked client frame *)
  must_reject "unmasked" "\x81\x05hello";
  must_reject "reserved bit" "\xc1\x80\x00\x00\x00\x00";
  must_reject "unknown opcode" "\x83\x80\x00\x00\x00\x00";
  must_reject "long control frame" "\x89\xfe\x00\x7e\x00\x00\x00\x00";
  must_reject "fragmented control frame" "\x09\x80\x00\x00\x00\x00";
  print_endline "websocket: sha1, handshake key and framing agree with known values"
