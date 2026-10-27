(* [str_rewrite] (behind [escape]) is extracted as a buffer loop. Check
   [escape] against [escape_ref], the proved list-based definition extracted
   as is, on the empty string, every single byte, and random strings biased
   towards the special characters. *)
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
  (* [lower] runs on the same buffer loop: it must be ASCII lower-casing,
     byte for byte, and [chars] must give the bytes one by one. *)
  let rec chars_list = function
    | Oc_core.VNil -> []
    | Oc_core.VCons (Oc_core.VStr c, rest) -> c :: chars_list rest
    | _ -> failwith "chars: not a list of strings"
  in
  for _ = 1 to 50_000 do
    let s = String.init (Random.int 40) (fun _ -> Char.chr (Random.int 256)) in
    if Oc_core.lower s <> String.lowercase_ascii s then failwith (Printf.sprintf "lower %S" s);
    if Oc_core.upper s <> String.uppercase_ascii s then failwith (Printf.sprintf "upper %S" s);
    let cs = chars_list (Oc_core.chars_val (List.init (String.length s) (String.get s))) in
    if String.concat "" cs <> s || List.exists (fun c -> String.length c <> 1) cs then failwith (Printf.sprintf "chars %S" s)
  done;
  print_endline "lower, upper, chars: agree with ASCII lower-casing and the string's bytes on 50000 strings"
