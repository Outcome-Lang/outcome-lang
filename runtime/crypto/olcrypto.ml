(* The realization of ol's crypto operators (theories/Crypto.v defines them;
   extraction calls these): SHA-256 and HMAC-SHA256 from digestif (its C
   implementation in ol, its pure-OCaml one in ol.js, chosen where each is
   linked); and PBKDF2-HMAC-SHA256 (RFC 8018, section 5.2) for one 32-byte
   block, as the loop over digestif's HMAC that the RFC describes. Trusted:
   runtime/test/crypto_agrees.ml checks all three against the Rocq
   definitions and against published test vectors. *)

module H = Digestif.SHA256

let sha256_hex (s : string) : string = H.to_hex (H.digest_string s)
let hmac_hex (key : string) (msg : string) : string = H.to_hex (H.hmac_string ~key msg)

(* A host's own PBKDF2-HMAC-SHA256, if it has one: olserve.js uses the
   Workers runtime's (node:crypto), much faster than digestif's pure OCaml
   compiled to JavaScript. It is held to the same contract: the hex of the
   32-byte key. *)
let pbkdf2_host : (string -> string -> int -> string) option ref = ref None

(* U1 = HMAC(P, S ++ INT(1)), Ui = HMAC(P, Ui-1); the key is their xor. *)
let pbkdf2_ocaml (password : string) (salt : string) (count : int) : string =
  if count < 1 then invalid_arg "pbkdf2 count must be >= 1";
  let prf msg = H.to_raw_string (H.hmac_string ~key:password msg) in
  let u = ref (prf (salt ^ "\000\000\000\001")) in
  let t = Bytes.of_string !u in
  for _ = 2 to count do
    u := prf !u;
    String.iteri (fun i c -> Bytes.set t i (Char.chr (Char.code (Bytes.get t i) lxor Char.code c))) !u
  done;
  H.to_hex (H.of_raw_string (Bytes.to_string t))

let pbkdf2_hex (password : string) (salt : string) (count : int) : string =
  if count < 1 then invalid_arg "pbkdf2 count must be >= 1";
  match !pbkdf2_host with Some f -> f password salt count | None -> pbkdf2_ocaml password salt count
