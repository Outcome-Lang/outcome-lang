(** * SHA-256, HMAC-SHA256 and PBKDF2-HMAC-SHA256, as definitions.

    FIPS 180-4 (SHA-256), RFC 2104 (HMAC) and RFC 8018 (PBKDF2, with a 32-byte
    key, one block), over strings of bytes. The expression language's
    operators [sha256], [hmac_sha256] and [password_hash] are these functions
    (Expr.v). Extraction realizes them with the faster OCaml in
    runtime/crypto/olcrypto.ml (Extract.v), and runtime/test/crypto_agrees.ml
    checks that realization against these definitions, extracted as they are
    ([*_ref]), and against the published test vectors. *)

From Stdlib Require Import NArith String Ascii List.
Import ListNotations.
Local Open Scope N_scope.

(** ** 32-bit words *)

Definition w32 : N := 4294967296.
Definition mask32 : N := 4294967295.
Definition add32 (a b : N) : N := (a + b) mod w32.
Definition rotr (n x : N) : N := N.lor (N.shiftr x n) (N.shiftl x (32 - n) mod w32).
Definition shr (n x : N) : N := N.shiftr x n.

Definition ch (x y z : N) : N := N.lxor (N.land x y) (N.land (N.lxor x mask32) z).
Definition maj (x y z : N) : N := N.lxor (N.lxor (N.land x y) (N.land x z)) (N.land y z).
Definition bsig0 (x : N) : N := N.lxor (N.lxor (rotr 2 x) (rotr 13 x)) (rotr 22 x).
Definition bsig1 (x : N) : N := N.lxor (N.lxor (rotr 6 x) (rotr 11 x)) (rotr 25 x).
Definition ssig0 (x : N) : N := N.lxor (N.lxor (rotr 7 x) (rotr 18 x)) (shr 3 x).
Definition ssig1 (x : N) : N := N.lxor (N.lxor (rotr 17 x) (rotr 19 x)) (shr 10 x).

Definition K : list N :=
  [0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5; 0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5;
   0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3; 0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174;
   0xe49b69c1; 0xefbe4786; 0x0fc19dc6; 0x240ca1cc; 0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
   0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7; 0xc6e00bf3; 0xd5a79147; 0x06ca6351; 0x14292967;
   0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13; 0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85;
   0xa2bfe8a1; 0xa81a664b; 0xc24b8b70; 0xc76c51a3; 0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
   0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5; 0x391c0cb3; 0x4ed8aa4a; 0x5b9cca4f; 0x682e6ff3;
   0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208; 0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2].

Definition H0 : list N :=
  [0x6a09e667; 0xbb67ae85; 0x3c6ef372; 0xa54ff53a; 0x510e527f; 0x9b05688c; 0x1f83d9ab; 0x5be0cd19].

(** ** Bytes *)

Definition bytes_of (s : string) : list N := map (fun c => N.of_nat (nat_of_ascii c)) (list_ascii_of_string s).
Definition string_of (bs : list N) : string := string_of_list_ascii (map (fun b => ascii_of_N b) bs).

(** A word as 4 bytes, most significant first, and back. *)
Definition be_bytes (w : N) : list N := [shr 24 w mod 256; shr 16 w mod 256; shr 8 w mod 256; w mod 256].
Definition be_word (a b c d : N) : N := N.lor (N.shiftl a 24) (N.lor (N.shiftl b 16) (N.lor (N.shiftl c 8) d)).

Fixpoint words (bs : list N) : list N :=
  match bs with
  | a :: b :: c :: d :: rest => be_word a b c d :: words rest
  | _ => []
  end.

(** The message, a 1 bit, zeros, and its length in bits as 8 bytes: a whole
    number of 64-byte blocks. *)
Definition pad (bs : list N) : list N :=
  let len := length bs in
  let zeros := Nat.modulo (Nat.sub 119 (Nat.modulo len 64)) 64 in
  let bits := N.of_nat len * 8 in
  bs ++ [128] ++ repeat 0 zeros
     ++ map (fun i => shr (8 * (7 - N.of_nat i)) bits mod 256) (seq 0 8).

Fixpoint blocks (n : nat) (bs : list N) : list (list N) :=
  match n with
  | O => []
  | S n' => match bs with [] => [] | _ => firstn 64 bs :: blocks n' (skipn 64 bs) end
  end.

(** ** The compression function *)

(** The message schedule: 16 words, then 48 more. *)
Fixpoint sched (n : nat) (w : list N) : list N :=
  match n with
  | O => w
  | S n' =>
      let t := length w in
      let v := add32 (add32 (ssig1 (nth (t - 2) w 0)) (nth (t - 7) w 0))
                     (add32 (ssig0 (nth (t - 15) w 0)) (nth (t - 16) w 0)) in
      sched n' (w ++ [v])
  end.

Definition round (s : list N) (kw : N * N) : list N :=
  match s with
  | [a; b; c; d; e; f; g; h] =>
      let t1 := add32 (add32 (add32 (add32 h (bsig1 e)) (ch e f g)) (fst kw)) (snd kw) in
      let t2 := add32 (bsig0 a) (maj a b c) in
      [add32 t1 t2; a; b; c; add32 d t1; e; f; g]
  | _ => s
  end.

Definition compress (hs : list N) (block : list N) : list N :=
  let s := fold_left round (combine K (sched 48 (words block))) hs in
  map (fun p => add32 (fst p) (snd p)) (combine hs s).

(** ** SHA-256, HMAC, PBKDF2 *)

Definition sha256 (s : string) : string :=
  let p := pad (bytes_of s) in
  string_of (flat_map be_bytes (fold_left compress (blocks (length p) p) H0)).

Definition xor_bytes (a b : list N) : list N := map (fun p => N.lxor (fst p) (snd p)) (combine a b).

(** The key, hashed if longer than a block, then zero-padded to 64 bytes. *)
Definition hmac_key (key : string) : list N :=
  let k := bytes_of (if Nat.ltb 64 (String.length key) then sha256 key else key) in
  k ++ repeat 0 (64 - length k).

Definition hmac (key msg : string) : string :=
  let k := hmac_key key in
  let inner := sha256 (string_of (xor_bytes k (repeat 54 64)) ++ msg) in
  sha256 (string_of (xor_bytes k (repeat 92 64)) ++ inner).

(** PBKDF2 for one 32-byte block: U1 = HMAC(P, S ++ INT(1)), Ui = HMAC(P, Ui-1),
    and the key is U1 xor ... xor Uc (c >= 1; c = 0 counts as 1). *)
Definition pbkdf2 (p salt : string) (c : N) : string :=
  let u1 := hmac p (salt ++ string_of [0; 0; 0; 1]) in
  snd (N.iter (c - 1)
         (fun ut => let u := hmac p (fst ut) in (u, string_of (xor_bytes (bytes_of (snd ut)) (bytes_of u))))
         (u1, u1)).

(** Lower-case hexadecimal, two digits per byte. *)
Definition hex_digit (n : N) : ascii :=
  ascii_of_N (if n <? 10 then 48 + n else 87 + n).
Definition hex (s : string) : string :=
  string_of_list_ascii (flat_map (fun b => [hex_digit (b / 16); hex_digit (b mod 16)]) (bytes_of s)).

(** ** What the operators compute

    The [_ref] definitions are extracted as they are, for the tests; the
    others are what the language uses, realized natively (Extract.v). *)

Definition sha256_hex_ref (s : string) : string := hex (sha256 s).
Definition hmac_hex_ref (key msg : string) : string := hex (hmac key msg).
Definition pbkdf2_hex_ref (p salt : string) (c : N) : string := hex (pbkdf2 p salt c).

Definition sha256_hex (s : string) : string := sha256_hex_ref s.
Definition hmac_hex (key msg : string) : string := hmac_hex_ref key msg.
Definition pbkdf2_hex (p salt : string) (c : N) : string := pbkdf2_hex_ref p salt c.

(** The work factor of [password_hash]: PBKDF2-HMAC-SHA256 iterations. *)
Definition pw_iterations : N := 210000.

Definition password_hash_hex (p salt : string) : string := pbkdf2_hex p salt pw_iterations.

