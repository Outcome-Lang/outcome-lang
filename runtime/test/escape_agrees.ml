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
  print_endline "escape: buffer realization agrees with the list definition on 200257 strings"
