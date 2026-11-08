(* The platform's string functions run natively (String.split_on_char and a
   buffer loop for percent-decoding); this checks them against the list-based
   definitions in Platform.v on random strings over an alphabet full of the
   characters that matter: separators, '%', '+', and hex and non-hex digits. *)

let alphabet = "%%%++/ ?&=_0123456789aAfFgGzZ\n\xff"

let random_string () =
  String.init (Random.int 24) (fun _ -> alphabet.[Random.int (String.length alphabet)])

let () =
  Random.init 7;
  let n = 200_000 in
  for _ = 1 to n do
    let s = random_string () in
    List.iter
      (fun c ->
        if Oc_core.str_split c s <> Oc_core.split_ref c s then begin
          Printf.printf "str_split %C %S: native and definition differ\n" c s;
          exit 1
        end)
      [ '/'; ' '; '&'; '='; '?' ];
    List.iter
      (fun plus ->
        if Oc_core.url_dec plus s <> Oc_core.url_dec_ref plus s then begin
          Printf.printf "url_dec %b %S: native %S, definition %S\n" plus s (Oc_core.url_dec plus s)
            (Oc_core.url_dec_ref plus s);
          exit 1
        end)
      [ true; false ]
  done;
  Printf.printf "platform: str_split and url_dec agree with their definitions on %d strings\n" n;
  (* the codec: decode (encode m) = Some m, and decode never accepts two spellings *)
  let open Oc_core in
  let schemas = [ ("m", [ TInt; TStr; TBool; TInt ]); ("e", []) ] in
  let z = Zint.z_of_int in
  for i = 1 to 20_000 do
    let vs = [ VInt (z (Random.int 2_000_001 - 1_000_000)); VStr (random_string ()); VBool (i mod 2 = 0);
               VInt (z (Random.int 21 - 10)) ] in
    let s = encode "m" vs in
    (match decode schemas s with
     | Some ("m", vs') when vs' = vs -> ()
     | _ -> Printf.printf "codec: %S does not decode back\n" s; exit 1);
    (* a mangled message is either rejected or re-encodes to itself *)
    let k = Random.int (String.length s) in
    let mangled = String.mapi (fun j c -> if j = k then alphabet.[Random.int (String.length alphabet)] else c) s in
    match decode schemas mangled with
    | Some (name, vs') when encode name vs' <> mangled ->
        Printf.printf "codec: %S decodes but is not canonical\n" mangled; exit 1
    | _ -> ()
  done;
  for i = 0 to 255 do
    if digit_of (Char.chr i) <> digit_of_ref (Char.chr i) then (Printf.printf "digit_of %d differs\n" i; exit 1)
  done;
  if String.length "h\xc3\xa9llo" <> 6 then exit 1;
  Printf.printf "codec: 20000 random messages round-trip; mangled ones are rejected or canonical\n"

(* UTF-8: the realizations (OCaml's String.is_valid_utf_8, and a count of the
   bytes that begin a character) agree with Expr.utf8_bytes and
   Expr.char_count_l, on random bytes heavy in what matters: valid characters
   of every length, stray continuation bytes, overlong forms, surrogates,
   truncated sequences and bytes past U+10FFFF *)
let () =
  Random.init 23;
  let pieces =
    [| "a"; "\xc3\xa9"; "\xe2\x82\xac"; "\xf0\x9f\x98\x80"; "\x80"; "\xbf"; "\xc0\xaf"; "\xc1\xbf"; "\xe0\x80\xaf";
       "\xed\xa0\x80"; "\xf4\x90\x80\x80"; "\xf5\x80\x80\x80"; "\xc3"; "\xe2\x82"; "\xf0\x9f\x98"; "\xff"; "\xfe";
       String.make 1 (Char.chr (Random.int 256)) |]
  in
  let chars s = List.init (String.length s) (String.get s) in
  let n = 200_000 in
  for _ = 1 to n do
    let s = String.concat "" (List.init (Random.int 8) (fun _ -> pieces.(Random.int (Array.length pieces)))) in
    if Oc_core.utf8_valid s <> Oc_core.utf8_bytes (chars s) then begin
      Printf.printf "utf8_valid %S: native %b, definition %b\n" s (Oc_core.utf8_valid s) (Oc_core.utf8_bytes (chars s));
      exit 1
    end;
    if Oc_core.char_count s <> Oc_core.char_count_l (chars s) then begin
      Printf.printf "char_count %S: native %d, definition %d\n" s (Oc_core.char_count s) (Oc_core.char_count_l (chars s));
      exit 1
    end
  done;
  Printf.printf "utf8: validity and character counts agree with their definitions on %d byte strings\n" n
