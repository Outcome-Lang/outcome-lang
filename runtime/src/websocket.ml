(* WebSocket protocol pieces (RFC 6455): the opening handshake and framing.
   Only what the platform needs: text messages, ping/pong and close. *)

(* ---------- SHA-1 and base64, for the handshake ---------- *)

let sha1 (s : string) : string =
  let mask = 0xFFFFFFFF in
  let rotl x n = ((x lsl n) lor (x lsr (32 - n))) land mask in
  let ml = String.length s in
  let padded_len = ((ml + 8) / 64 + 1) * 64 in
  let m = Bytes.make padded_len '\000' in
  Bytes.blit_string s 0 m 0 ml;
  Bytes.set m ml '\x80';
  let bits = ml * 8 in
  for i = 0 to 7 do
    Bytes.set m (padded_len - 1 - i) (Char.chr ((bits lsr (8 * i)) land 0xFF))
  done;
  let h = [| 0x67452301; 0xEFCDAB89; 0x98BADCFE; 0x10325476; 0xC3D2E1F0 |] in
  let w = Array.make 80 0 in
  for blk = 0 to (padded_len / 64) - 1 do
    for t = 0 to 15 do
      let b k = Char.code (Bytes.get m ((blk * 64) + (t * 4) + k)) in
      w.(t) <- (b 0 lsl 24) lor (b 1 lsl 16) lor (b 2 lsl 8) lor b 3
    done;
    for t = 16 to 79 do
      w.(t) <- rotl (w.(t - 3) lxor w.(t - 8) lxor w.(t - 14) lxor w.(t - 16)) 1
    done;
    let a = ref h.(0) and b = ref h.(1) and c = ref h.(2) and d = ref h.(3) and e = ref h.(4) in
    for t = 0 to 79 do
      let f, k =
        if t < 20 then ((!b land !c) lor (lnot !b land mask land !d), 0x5A827999)
        else if t < 40 then (!b lxor !c lxor !d, 0x6ED9EBA1)
        else if t < 60 then ((!b land !c) lor (!b land !d) lor (!c land !d), 0x8F1BBCDC)
        else (!b lxor !c lxor !d, 0xCA62C1D6)
      in
      let tmp = (rotl !a 5 + f + !e + k + w.(t)) land mask in
      e := !d; d := !c; c := rotl !b 30; b := !a; a := tmp
    done;
    h.(0) <- (h.(0) + !a) land mask;
    h.(1) <- (h.(1) + !b) land mask;
    h.(2) <- (h.(2) + !c) land mask;
    h.(3) <- (h.(3) + !d) land mask;
    h.(4) <- (h.(4) + !e) land mask
  done;
  String.init 20 (fun i -> Char.chr ((h.(i / 4) lsr (8 * (3 - (i mod 4)))) land 0xFF))

let base64 (s : string) : string =
  let tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" in
  let n = String.length s in
  let b = Buffer.create ((n + 2) / 3 * 4) in
  let byte i = if i < n then Char.code s.[i] else 0 in
  let i = ref 0 in
  while !i < n do
    let v = (byte !i lsl 16) lor (byte (!i + 1) lsl 8) lor byte (!i + 2) in
    Buffer.add_char b tbl.[(v lsr 18) land 63];
    Buffer.add_char b tbl.[(v lsr 12) land 63];
    Buffer.add_char b (if !i + 1 < n then tbl.[(v lsr 6) land 63] else '=');
    Buffer.add_char b (if !i + 2 < n then tbl.[v land 63] else '=');
    i := !i + 3
  done;
  Buffer.contents b

let accept_key (key : string) : string =
  base64 (sha1 (String.trim key ^ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"))

let handshake_response key =
  "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
  ^ "Sec-WebSocket-Accept: " ^ accept_key key ^ "\r\n\r\n"

(* ---------- frames ---------- *)

type frame = { fin : bool; opcode : int; payload : string }

let max_payload = 1 lsl 20

exception Protocol of string

(* The frame of [buf] from [off] on, and the number of bytes it used, or how
   many it takes at least if they have not all come. Client frames must be
   masked. What RFC 6455 has a server fail the connection for is refused
   here: reserved bits (no extension is negotiated), opcodes it does not
   define, and a control frame that is fragmented or longer than 125 bytes
   (so a ping cannot make the server echo a megabyte). *)
let parse_at (buf : string) (off : int) : [ `Frame of frame * int | `Need of int ] =
  let n = String.length buf - off in
  if n < 2 then `Need 2
  else
    let at i = Char.code buf.[off + i] in
    let b0 = at 0 and b1 = at 1 in
    if b1 land 0x80 = 0 then raise (Protocol "unmasked client frame");
    if b0 land 0x70 <> 0 then raise (Protocol "reserved bits");
    let opcode = b0 land 0x0F and fin = b0 land 0x80 <> 0 in
    if not (opcode <= 2 || (opcode >= 8 && opcode <= 10)) then raise (Protocol "unknown opcode");
    let len7 = b1 land 0x7F in
    if opcode >= 8 && (len7 > 125 || not fin) then raise (Protocol "control frame too large or fragmented");
    let hdr, len =
      if len7 < 126 then (2, Some len7)
      else if len7 = 126 then
        (4, if n >= 4 then
              let l = (at 2 lsl 8) lor at 3 in
              if l < 126 then raise (Protocol "non-minimal 16-bit frame length") else Some l
            else None)
      else
        ( 10,
          if n >= 10 then begin
            (* RFC 6455 §5.2: MSB must be 0; also avoid 63-bit OCaml int truncation
               by rejecting any non-zero high 32 bits (max_payload is 1 MiB). *)
            if at 2 <> 0 || at 3 <> 0 || at 4 <> 0 || at 5 <> 0 then raise (Protocol "frame too large");
            let v = (at 6 lsl 24) lor (at 7 lsl 16) lor (at 8 lsl 8) lor at 9 in
            if v < 65536 then raise (Protocol "non-minimal 64-bit frame length");
            Some v
          end
          else None )
    in
    match len with
    | None -> `Need hdr
    | Some len ->
        if len > max_payload || len < 0 then raise (Protocol "frame too large");
        let total = hdr + 4 + len in
        if n < total then `Need total
        else
          let hdr = off + hdr in
          let m0 = Char.code (String.unsafe_get buf hdr)
          and m1 = Char.code (String.unsafe_get buf (hdr + 1))
          and m2 = Char.code (String.unsafe_get buf (hdr + 2))
          and m3 = Char.code (String.unsafe_get buf (hdr + 3)) in
          let out = Bytes.create len in
          let base = hdr + 4 in
          let i = ref 0 in
          while !i + 4 <= len do
            let j = !i in
            Bytes.unsafe_set out j (Char.unsafe_chr (Char.code (String.unsafe_get buf (base + j)) lxor m0));
            Bytes.unsafe_set out (j + 1) (Char.unsafe_chr (Char.code (String.unsafe_get buf (base + j + 1)) lxor m1));
            Bytes.unsafe_set out (j + 2) (Char.unsafe_chr (Char.code (String.unsafe_get buf (base + j + 2)) lxor m2));
            Bytes.unsafe_set out (j + 3) (Char.unsafe_chr (Char.code (String.unsafe_get buf (base + j + 3)) lxor m3));
            i := j + 4
          done;
          while !i < len do
            let j = !i in
            let m = match j land 3 with 0 -> m0 | 1 -> m1 | 2 -> m2 | _ -> m3 in
            Bytes.unsafe_set out j (Char.unsafe_chr (Char.code (String.unsafe_get buf (base + j)) lxor m));
            incr i
          done;
          `Frame ({ fin; opcode; payload = Bytes.unsafe_to_string out }, total)

(* the first complete frame of [buf], if there is one *)
let parse (buf : string) : (frame * int) option =
  match parse_at buf 0 with `Frame (f, used) -> Some (f, used) | `Need _ -> None

let encode ?(opcode = 1) (payload : string) : string =
  let len = String.length payload in
  let b = Buffer.create (len + 10) in
  Buffer.add_char b (Char.chr (0x80 lor opcode));
  if len < 126 then Buffer.add_char b (Char.chr len)
  else if len < 65536 then begin
    Buffer.add_char b (Char.chr 126);
    Buffer.add_char b (Char.chr (len lsr 8));
    Buffer.add_char b (Char.chr (len land 0xFF))
  end
  else begin
    Buffer.add_char b (Char.chr 127);
    for i = 7 downto 0 do Buffer.add_char b (Char.chr ((len lsr (8 * i)) land 0xFF)) done
  end;
  Buffer.add_string b payload;
  Buffer.contents b
