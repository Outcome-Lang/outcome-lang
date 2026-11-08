(* [str_rewrite] (behind [escape], [lower] and [upper]) is extracted as a
   buffer loop. Check [escape] against [escape_ref], the proved list-based
   definition extracted as is, and [lower], [upper] against [str_rewrite]'s
   list definition, on the empty string, every single byte, and random
   strings biased towards the characters they rewrite. *)
let check s =
  let got = Oc_core.escape s and want = Oc_core.escape_ref s in
  if got <> want then failwith (Printf.sprintf "escape %S gave %S, expected %S" s got want)

let () =
  check "";
  for c = 0 to 255 do check (String.make 1 (Char.chr c)) done;
  Random.init 42;
  let special = "<>&\"'" in
  for _ = 1 to 200_000 do
    let n = Random.int 40 in
    check (String.init n (fun _ ->
      if Random.int 3 = 0 then special.[Random.int 5] else Char.chr (Random.int 256)))
  done;
  print_endline "escape: buffer realization agrees with the list definition on 200257 strings";
  (* [lower] and [upper] run on the same buffer loop ([Expr.str_rewrite]
     with [low_char], [up_char]). Their reference: [str_rewrite] as Expr.v
     defines it, over character lists (written here in OCaml, line for line),
     with the character functions [low_char_ref] and [up_char_ref] (on
     [nat_of_ascii]; [low_char_eq], [up_char_eq] prove the extracted
     bit-level [low_char], [up_char] equal to them, checked here on every
     byte too). [chars] must give the bytes one by one. *)
  let str_rewrite_ref (f : char -> string option) (s : string) : string =
    let list_ascii_of_string s = List.init (String.length s) (String.get s) in
    let string_of_list_ascii l = String.of_seq (List.to_seq l) in
    string_of_list_ascii
      (List.concat_map (fun c -> match f c with Some t -> list_ascii_of_string t | None -> [ c ]) (list_ascii_of_string s))
  in
  let low_char_ref c =
    let n = Char.code c in
    if 65 <= n && n <= 90 then Some (String.make 1 (Char.chr (n + 32))) else None
  and up_char_ref c =
    let n = Char.code c in
    if 97 <= n && n <= 122 then Some (String.make 1 (Char.chr (n - 32))) else None
  in
  for n = 0 to 255 do
    let c = Char.chr n in
    if Oc_core.low_char c <> low_char_ref c then failwith (Printf.sprintf "low_char %C" c);
    if Oc_core.up_char c <> up_char_ref c then failwith (Printf.sprintf "up_char %C" c)
  done;
  let lower_ref = str_rewrite_ref low_char_ref and upper_ref = str_rewrite_ref up_char_ref in
  let rec chars_list = function
    | Oc_core.VNil -> []
    | Oc_core.VCons (Oc_core.VStr c, rest) -> c :: chars_list rest
    | _ -> failwith "chars: not a list of strings"
  in
  let check_case s =
    if Oc_core.lower s <> lower_ref s then failwith (Printf.sprintf "lower %S gave %S, expected %S" s (Oc_core.lower s) (lower_ref s));
    if Oc_core.upper s <> upper_ref s then failwith (Printf.sprintf "upper %S gave %S, expected %S" s (Oc_core.upper s) (upper_ref s));
    (* and plain ASCII case mapping, byte for byte *)
    if Oc_core.lower s <> String.lowercase_ascii s then failwith (Printf.sprintf "lower %S" s);
    if Oc_core.upper s <> String.uppercase_ascii s then failwith (Printf.sprintf "upper %S" s)
  in
  check_case "";
  for c = 0 to 255 do check_case (String.make 1 (Char.chr c)) done;
  let letters = "@AZ[`az{" in
  for _ = 1 to 100_000 do
    let s =
      String.init (Random.int 40) (fun _ ->
          (* biased towards letters and the bytes around them *)
          if Random.int 3 = 0 then letters.[Random.int (String.length letters)] else Char.chr (Random.int 256))
    in
    check_case s;
    let cs = chars_list (Oc_core.chars_val (List.init (String.length s) (String.get s))) in
    if String.concat "" cs <> s || List.exists (fun c -> String.length c <> 1) cs then failwith (Printf.sprintf "chars %S" s)
  done;
  print_endline
    "lower, upper: buffer realization agrees with the list definition (low_char_ref, up_char_ref) on 100257 strings; chars gives the bytes"
