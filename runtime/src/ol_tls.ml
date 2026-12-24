(* Non-blocking TLS 1.2/1.3 wrapper backed by OpenSSL memory BIOs (ol_tls.c). *)

type ctx
type conn

external available : unit -> bool = "ol_tls_available"
external create_ctx : cert:string -> key:string -> ctx = "ol_tls_ctx_create"
external create_conn : ctx -> conn = "ol_tls_conn_create"
external feed : conn -> bytes -> int -> int -> unit = "ol_tls_feed"
external take_out_raw : conn -> string = "ol_tls_take_out"
external handshake_raw : conn -> int = "ol_tls_handshake"
external read_raw : conn -> int -> int * string = "ol_tls_read"
external write_raw : conn -> string -> int -> int -> int = "ol_tls_write"
external shutdown : conn -> unit = "ol_tls_shutdown"

type step =
  | Data of string
  | Want_io
  | Eof

let take_out c =
  let first = take_out_raw c in
  if first = "" then ""
  else
    let second = take_out_raw c in
    if second = "" then first
    else begin
      let out = Buffer.create (String.length first + String.length second) in
      Buffer.add_string out first;
      Buffer.add_string out second;
      let rec drain () =
        let chunk = take_out_raw c in
        if chunk <> "" then (Buffer.add_string out chunk; drain ())
      in
      drain ();
      Buffer.contents out
    end

let handshake c =
  match handshake_raw c with
  | 0 -> `Done
  | _ -> `Want_io

let read c max_len =
  match read_raw c max_len with
  | 0, s -> Data s
  | 1, _ -> Want_io
  | _ -> Eof

(* Encrypt all of [plain] into the connection's memory BIO and return the
   produced ciphertext chunks. Fails closed (raises Failure) rather than
   silently truncating if OpenSSL cannot accept all plaintext (e.g., before
   handshake completion or on Want_io). *)
let encrypt c plain =
  let len = String.length plain in
  let out = Buffer.create (len + 128) in
  let rec go off =
    if off >= len then ()
    else
      let n = write_raw c plain off (len - off) in
      let chunk = take_out c in
      if chunk <> "" then Buffer.add_string out chunk;
      if n > 0 then go (off + n)
      else failwith "TLS: incomplete write (Want_io before handshake or during renegotiation)"
  in
  go 0;
  let tail = take_out c in
  if tail <> "" then Buffer.add_string out tail;
  Buffer.contents out
