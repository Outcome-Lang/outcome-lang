(* The crypto operators are realized with digestif (runtime/crypto/olcrypto.ml).
   Check that realization against the definitions in theories/Crypto.v,
   extracted as they are ([*_ref]), on random inputs, and against published
   test vectors: FIPS 180-4 (SHA-256), RFC 4231 (HMAC-SHA256), RFC 7914 and
   the common PBKDF2-HMAC-SHA256 vectors. *)

let fail fmt = Printf.ksprintf failwith fmt
let n = Big_int_Z.big_int_of_int

let expect what got want = if got <> want then fail "%s: got %s, expected %s" what got want

let () =
  (* SHA-256 *)
  List.iter
    (fun (s, want) ->
      expect (Printf.sprintf "sha256 %S" s) (Olcrypto.sha256_hex s) want;
      if String.length s < 1000 then expect (Printf.sprintf "sha256_ref %S" s) (Oc_core.sha256_hex_ref s) want)
    [ ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
      ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
      ( "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" );
      (String.make 1_000_000 'a', "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0") ];
  (* HMAC-SHA256, RFC 4231 cases 1, 2 and 6 (a key longer than a block) *)
  List.iter
    (fun (key, msg, want) ->
      expect (Printf.sprintf "hmac %S" msg) (Olcrypto.hmac_hex key msg) want;
      expect (Printf.sprintf "hmac_ref %S" msg) (Oc_core.hmac_hex_ref key msg) want)
    [ (String.make 20 '\x0b', "Hi There", "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");
      ("Jefe", "what do ya want for nothing?", "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843");
      ( String.make 131 '\xaa',
        "Test Using Larger Than Block-Size Key - Hash Key First",
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" ) ];
  (* PBKDF2-HMAC-SHA256, 32-byte keys *)
  List.iter
    (fun (p, s, c, want) ->
      expect (Printf.sprintf "pbkdf2 %S %S %d" p s c) (Olcrypto.pbkdf2_hex p s c) want;
      if c <= 2 then expect (Printf.sprintf "pbkdf2_ref %S %S %d" p s c) (Oc_core.pbkdf2_hex_ref p s (n c)) want)
    [ ("passwd", "salt", 1, "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc");
      ("password", "salt", 1, "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b");
      ("password", "salt", 2, "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43");
      ("password", "salt", 4096, "c5e478d59288c841aa530db6845c4c8d962893a001ce4e11a4963873aa98134a") ];
  List.iter
    (fun bad ->
      match Olcrypto.pbkdf2_hex "pw" "salt" bad with
      | exception Invalid_argument _ -> ()
      | _ -> fail "pbkdf2 accepted invalid iteration count %d" bad)
    [ 0; -1; -100 ];
  print_endline "crypto: digestif and the Rocq definitions both give the published vectors";
  (* random inputs: the realization against the definitions *)
  Random.init 7;
  let rand max = String.init (Random.int max) (fun _ -> Char.chr (Random.int 256)) in
  for _ = 1 to 300 do
    let s = rand 200 in
    expect (Printf.sprintf "sha256 of %S" s) (Olcrypto.sha256_hex s) (Oc_core.sha256_hex_ref s);
    let k = rand 150 and m = rand 100 in
    expect (Printf.sprintf "hmac of %S %S" k m) (Olcrypto.hmac_hex k m) (Oc_core.hmac_hex_ref k m)
  done;
  for _ = 1 to 40 do
    let p = rand 80 and s = rand 40 and c = 1 + Random.int 3 in
    expect (Printf.sprintf "pbkdf2 of %S %S %d" p s c) (Olcrypto.pbkdf2_hex p s c) (Oc_core.pbkdf2_hex_ref p s (n c))
  done;
  print_endline "crypto: digestif agrees with the Rocq definitions on 640 random inputs";
  (* what the language's password_hash evaluates to: PBKDF2 at pw_iterations *)
  let iters = Big_int_Z.int_of_big_int Oc_core.pw_iterations in
  let t0 = Unix.gettimeofday () in
  (match Oc_core.eval_binop Oc_core.OPwHash (Oc_core.VStr "hunter2") (Oc_core.VStr "salt") with
   | Some (Oc_core.VStr h) -> expect "password_hash" h (Olcrypto.pbkdf2_hex "hunter2" "salt" iters)
   | _ -> fail "password_hash did not give a string");
  Printf.printf "crypto: password_hash is PBKDF2-HMAC-SHA256 with %d iterations (%.2f s here)\n" iters
    (Unix.gettimeofday () -. t0)
