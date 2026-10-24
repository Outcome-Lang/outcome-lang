(* Conversions between OCaml ints and the extracted integers, and value printing. *)

open Oc_core

(* [Z] is extracted to Zarith's exact integers (Big_int_Z); these are the
   conversions at the edges. *)
let z_of_int = Big_int_Z.big_int_of_int
(* Total: an integer beyond the machine's range saturates (it names no tick,
   connection or status), so a program's large number never raises at the edge. *)
let int_of_z z =
  if Big_int_Z.is_int_big_int z then Big_int_Z.int_of_big_int z
  else if Big_int_Z.sign_big_int z > 0 then max_int
  else min_int

let rec show_value = function
  | VUnit -> "()"
  | VBool b -> string_of_bool b
  | VInt z -> Big_int_Z.string_of_big_int z
  | VStr s ->
      let s = if String.length s > 40 then String.sub s 0 37 ^ "..." else s in
      Printf.sprintf "%S" s
  | VPair (a, b) -> "(" ^ show_value a ^ ", " ^ show_value b ^ ")"
  | VInl a -> "inl " ^ show_value a
  | VInr a -> "inr " ^ show_value a
  | VNil -> "[]"
  | VCons _ as l ->
      let rec items = function
        | VCons (h, t) -> show_value h :: items t
        | _ -> []
      in
      "[" ^ String.concat ", " (items l) ^ "]"

let show_fact ((r, vs) : fact) = r ^ "(" ^ String.concat ", " (List.map show_value vs) ^ ")"
