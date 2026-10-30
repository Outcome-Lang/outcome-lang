(* Checks the realization of [fact_cmp] (a physical equality test, then
   [fact_cmp_def]) against [fact_cmp_def] itself, on random facts compared
   with other facts, with equal copies, and with themselves. *)
open Oc_core

let rec rand_value d =
  match Random.int (if d > 3 then 4 else 9) with
  | 0 -> VUnit
  | 1 -> VBool (Random.bool ())
  | 2 -> VInt (Big_int_Z.big_int_of_int (Random.int 7 - 3))
  | 3 -> VStr (String.make (Random.int 3) (Char.chr (97 + Random.int 3)))
  | 4 -> VPair (rand_value (d + 1), rand_value (d + 1))
  | 5 -> VInl (rand_value (d + 1))
  | 6 -> VInr (rand_value (d + 1))
  | 7 -> VNil
  | _ -> VCons (rand_value (d + 1), rand_value (d + 1))

let rand_fact () =
  ((if Random.bool () then "a" else "b"), List.init (Random.int 3) (fun _ -> rand_value 0))

(* an equal fact that is not the same object *)
let rec copy_value v =
  match v with
  | VUnit -> VUnit
  | VBool b -> VBool b
  | VInt z -> VInt (Big_int_Z.add_big_int z Big_int_Z.zero_big_int)
  | VStr s -> VStr (String.init (String.length s) (String.get s))
  | VPair (a, b) -> VPair (copy_value a, copy_value b)
  | VInl a -> VInl (copy_value a)
  | VInr a -> VInr (copy_value a)
  | VNil -> VNil
  | VCons (a, b) -> VCons (copy_value a, copy_value b)

let copy_fact (r, vs) = (String.init (String.length r) (String.get r), List.map copy_value vs)

let () =
  Random.init 42;
  let n = 200_000 in
  for _ = 1 to n do
    let a = rand_fact () in
    let b = match Random.int 3 with 0 -> a | 1 -> copy_fact a | _ -> rand_fact () in
    if fact_cmp a b <> fact_cmp_def a b then failwith "fact_cmp disagrees with fact_cmp_def";
    if fact_cmp a a <> Eq then failwith "fact_cmp: a fact is not equal to itself"
  done;
  Printf.printf "fact_cmp: the realization agrees with fact_cmp_def on %d pairs\n" n
