(* Checks the native realization of [str_cmp] against the proved definition
   [chars_cmp] (on character lists) for many random byte strings. *)
open Oc_core

let chars s = List.init (String.length s) (String.get s)
let native a b = let c = compare (a : string) b in if c < 0 then Lt else if c > 0 then Gt else Eq

let () =
  Random.init 42;
  let alphabet = "ab\000\255Z<&é" in
  let rand () =
    String.init (Random.int 6) (fun _ -> alphabet.[Random.int (String.length alphabet)])
  in
  for _ = 1 to 200_000 do
    let a = rand () and b = if Random.bool () then rand () else "" in
    let b = if Random.int 4 = 0 then a else b in
    if chars_cmp (chars a) (chars b) <> native a b then
      failwith (Printf.sprintf "str_cmp disagrees on %S %S" a b)
  done;
  print_endline "str_cmp: native realization agrees with the proved definition on 200000 pairs"
