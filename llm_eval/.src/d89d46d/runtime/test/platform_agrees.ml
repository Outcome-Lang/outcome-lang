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
