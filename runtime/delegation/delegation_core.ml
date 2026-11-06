
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

type nat =
| O
| S of nat

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> nat **)

let rec length = function
| [] -> O
| _ :: l' -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l0 m =
  match l0 with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

module Coq__1 = struct
 (** val add : nat -> nat -> nat **)

 let rec add n0 m =
   match n0 with
   | O -> m
   | S p -> S (add p m)
end
include Coq__1

(** val mul : nat -> nat -> nat **)

let rec mul n0 m =
  match n0 with
  | O -> O
  | S p -> add m (mul p m)

(** val sub : nat -> nat -> nat **)

let rec sub n0 m =
  match n0 with
  | O -> n0
  | S k -> (match m with
            | O -> n0
            | S l0 -> sub k l0)

module type EqLtLe =
 sig
  type t
 end

module MakeOrderTac =
 functor (O:EqLtLe) ->
 functor (P:sig
 end) ->
 struct
 end

module Nat =
 struct
  (** val sub : nat -> nat -> nat **)

  let rec sub n0 m =
    match n0 with
    | O -> n0
    | S k -> (match m with
              | O -> n0
              | S l0 -> sub k l0)

  (** val eqb : nat -> nat -> bool **)

  let rec eqb n0 m =
    match n0 with
    | O -> (match m with
            | O -> true
            | S _ -> false)
    | S n' -> (match m with
               | O -> false
               | S m' -> eqb n' m')

  (** val leb : nat -> nat -> bool **)

  let rec leb n0 m =
    match n0 with
    | O -> true
    | S n' -> (match m with
               | O -> false
               | S m' -> leb n' m')

  (** val ltb : nat -> nat -> bool **)

  let ltb n0 m =
    leb (S n0) m

  (** val divmod : nat -> nat -> nat -> nat -> nat * nat **)

  let rec divmod x y q u =
    match x with
    | O -> (q, u)
    | S x' ->
      (match u with
       | O -> divmod x' y (S q) y
       | S u' -> divmod x' y q u')

  (** val div : nat -> nat -> nat **)

  let div x y = match y with
  | O -> y
  | S y' -> fst (divmod x y' O y')

  (** val modulo : nat -> nat -> nat **)

  let modulo x = function
  | O -> x
  | S y' -> sub y' (snd (divmod x y' O y'))
 end

module Pos =
 struct
  (** val succ : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec succ x =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p -> Big_int_Z.mult_int_big_int 2 (succ p))
      (fun p ->
      (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      p)
      (fun _ -> Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      x

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec add x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> Big_int_Z.mult_int_big_int 2 (add_carry p q))
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add p q))
        (fun _ -> Big_int_Z.mult_int_big_int 2 (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add p q))
        (fun q -> Big_int_Z.mult_int_big_int 2 (add p q))
        (fun _ ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x)) p)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> Big_int_Z.mult_int_big_int 2 (succ q))
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        q)
        (fun _ -> Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
        y)
      x

  (** val add_carry :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  and add_carry x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add_carry p q))
        (fun q -> Big_int_Z.mult_int_big_int 2 (add_carry p q))
        (fun _ ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> Big_int_Z.mult_int_big_int 2 (add_carry p q))
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add p q))
        (fun _ -> Big_int_Z.mult_int_big_int 2 (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (succ q))
        (fun q -> Big_int_Z.mult_int_big_int 2 (succ q))
        (fun _ ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)
        y)
      x

  (** val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec pred_double x =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 p))
      (fun p ->
      (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (pred_double p))
      (fun _ -> Big_int_Z.unit_big_int)
      x

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec mul x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p -> add y (Big_int_Z.mult_int_big_int 2 (mul p y)))
      (fun p -> Big_int_Z.mult_int_big_int 2 (mul p y))
      (fun _ -> y)
      x

  (** val compare_cont :
      comparison -> Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let rec compare_cont r x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> compare_cont r p q)
        (fun q -> compare_cont Gt p q)
        (fun _ -> Gt)
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> compare_cont Lt p q)
        (fun q -> compare_cont r p q)
        (fun _ -> Gt)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> Lt)
        (fun _ -> Lt)
        (fun _ -> r)
        y)
      x

  (** val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let compare =
    compare_cont Eq

  (** val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let rec eqb p q =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q0 -> eqb p0 q0)
        (fun _ -> false)
        (fun _ -> false)
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> false)
        (fun q0 -> eqb p0 q0)
        (fun _ -> false)
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> false)
        (fun _ -> false)
        (fun _ -> true)
        q)
      p

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p0 -> op a (iter_op op p0 (op a a)))
      (fun p0 -> iter_op op p0 (op a a))
      (fun _ -> a)
      p

  (** val to_nat : Big_int_Z.big_int -> nat **)

  let to_nat x =
    iter_op Coq__1.add x (S O)

  (** val of_succ_nat : nat -> Big_int_Z.big_int **)

  let rec of_succ_nat = function
  | O -> Big_int_Z.unit_big_int
  | S x -> succ (of_succ_nat x)
 end

module Coq_Pos =
 struct
  (** val succ : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec succ = Big_int_Z.succ_big_int

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec add = Big_int_Z.add_big_int

  (** val add_carry :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  and add_carry x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add_carry p q))
        (fun q -> Big_int_Z.mult_int_big_int 2 (add_carry p q))
        (fun _ ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> Big_int_Z.mult_int_big_int 2 (add_carry p q))
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (add p q))
        (fun _ -> Big_int_Z.mult_int_big_int 2 (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (succ q))
        (fun q -> Big_int_Z.mult_int_big_int 2 (succ q))
        (fun _ ->
        (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)
        y)
      x

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec mul = Big_int_Z.mult_big_int

  (** val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let rec eq_dec p x0 =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p1 -> eq_dec p0 p1)
        (fun _ -> false)
        (fun _ -> false)
        x0)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> false)
        (fun p1 -> eq_dec p0 p1)
        (fun _ -> false)
        x0)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> false)
        (fun _ -> false)
        (fun _ -> true)
        x0)
      p
 end

module N =
 struct
  (** val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let compare = (fun x y -> let s = Big_int_Z.compare_big_int x y in
  if s = 0 then Eq else if s < 0 then Lt else Gt)

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let add = Big_int_Z.add_big_int

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let mul = Big_int_Z.mult_big_int

  (** val to_nat : Big_int_Z.big_int -> nat **)

  let to_nat a =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> O)
      (fun p -> Pos.to_nat p)
      a

  (** val of_nat : nat -> Big_int_Z.big_int **)

  let of_nat = function
  | O -> Big_int_Z.zero_big_int
  | S n' -> (Pos.of_succ_nat n')
 end

module Z =
 struct
  (** val double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let double x =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.zero_big_int)
      (fun p -> (Big_int_Z.mult_int_big_int 2 p))
      (fun p -> Big_int_Z.minus_big_int (Big_int_Z.mult_int_big_int 2 p))
      x

  (** val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let succ_double x =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.unit_big_int)
      (fun p ->
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      p))
      (fun p -> Big_int_Z.minus_big_int (Pos.pred_double p))
      x

  (** val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let pred_double x =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.minus_big_int Big_int_Z.unit_big_int)
      (fun p -> (Pos.pred_double p))
      (fun p -> Big_int_Z.minus_big_int
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x)) p))
      x

  (** val pos_sub :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec pos_sub x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> double (pos_sub p q))
        (fun q -> succ_double (pos_sub p q))
        (fun _ -> (Big_int_Z.mult_int_big_int 2 p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> pred_double (pos_sub p q))
        (fun q -> double (pos_sub p q))
        (fun _ -> (Pos.pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> Big_int_Z.minus_big_int (Big_int_Z.mult_int_big_int 2
        q))
        (fun q -> Big_int_Z.minus_big_int (Pos.pred_double q))
        (fun _ -> Big_int_Z.zero_big_int)
        y)
      x

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let add = Big_int_Z.add_big_int

  (** val opp : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let opp = Big_int_Z.minus_big_int

  (** val sub :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let sub = Big_int_Z.sub_big_int

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let mul = Big_int_Z.mult_big_int

  (** val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let compare = (fun x y -> let s = Big_int_Z.compare_big_int x y in
  if s = 0 then Eq else if s < 0 then Lt else Gt)

  (** val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> false
    | _ -> true

  (** val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> true
    | _ -> false

  (** val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eqb = Big_int_Z.eq_big_int

  (** val max :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let max = Big_int_Z.max_big_int

  (** val to_nat : Big_int_Z.big_int -> nat **)

  let to_nat z0 =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> O)
      (fun p -> Pos.to_nat p)
      (fun _ -> O)
      z0

  (** val of_nat : nat -> Big_int_Z.big_int **)

  let of_nat = function
  | O -> Big_int_Z.zero_big_int
  | S n1 -> (Pos.of_succ_nat n1)

  (** val pos_div_eucl :
      Big_int_Z.big_int -> Big_int_Z.big_int ->
      Big_int_Z.big_int * Big_int_Z.big_int **)

  let rec pos_div_eucl a b =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' =
        add (mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) r)
          Big_int_Z.unit_big_int
      in
      if ltb r' b
      then ((mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) q), r')
      else ((add
              (mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) q)
              Big_int_Z.unit_big_int),
             (sub r' b)))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) r in
      if ltb r' b
      then ((mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) q), r')
      else ((add
              (mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) q)
              Big_int_Z.unit_big_int),
             (sub r' b)))
      (fun _ ->
      if leb (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) b
      then (Big_int_Z.zero_big_int, Big_int_Z.unit_big_int)
      else (Big_int_Z.unit_big_int, Big_int_Z.zero_big_int))
      a

  (** val div_eucl :
      Big_int_Z.big_int -> Big_int_Z.big_int ->
      Big_int_Z.big_int * Big_int_Z.big_int **)

  let div_eucl = Big_int_Z.(fun x y ->
  match sign_big_int y with
  | 0 -> (zero_big_int, x)
  | 1 -> quomod_big_int x y
  | _ -> let (q, r) = quomod_big_int (add_int_big_int (-1) x) y in
          (add_int_big_int (-1) q, add_big_int (add_int_big_int 1 y) r))

  (** val div :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let div = Big_int_Z.(fun x y ->
  match sign_big_int y with
  | 0 -> zero_big_int
  | 1 -> div_big_int x y
  | _ -> add_int_big_int (-1) (div_big_int (add_int_big_int (-1) x) y))

  (** val modulo :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let modulo = Big_int_Z.(fun x y ->
  match sign_big_int y with
  | 0 -> x
  | 1 -> mod_big_int x y
  | _ -> add_big_int y (add_int_big_int 1 (mod_big_int (add_int_big_int (-1) x) y)))

  (** val succ : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let succ = Big_int_Z.succ_big_int

  (** val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eq_dec = Big_int_Z.eq_big_int
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l1 -> (f a) :: (map f l1)

(** val firstn : nat -> 'a1 list -> 'a1 list **)

let rec firstn n0 l0 =
  match n0 with
  | O -> []
  | S n1 -> (match l0 with
             | [] -> []
             | a :: l1 -> a :: (firstn n1 l1))

(** val skipn : nat -> 'a1 list -> 'a1 list **)

let rec skipn n0 l0 =
  match n0 with
  | O -> l0
  | S n1 -> (match l0 with
             | [] -> []
             | _ :: l1 -> skipn n1 l1)

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool **)

let rec list_eq_dec eq_dec0 l0 l' =
  match l0 with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | y :: l1 ->
    (match l' with
     | [] -> false
     | a :: l2 -> if eq_dec0 y a then list_eq_dec eq_dec0 l1 l2 else false)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l1 -> app (f x) (flat_map f l1)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l0 a0 =
  match l0 with
  | [] -> a0
  | b :: l1 -> fold_left f l1 (f a0 b)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l1 -> f b (fold_right f a0 l1)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l1 -> (||) (f a) (existsb f l1)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l1 -> (&&) (f a) (forallb f l1)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l1 -> if f x then x :: (filter f l1) else filter f l1

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| [] -> None
| x :: tl -> if f x then Some x else find f tl

(** val zero : char **)

let zero = '\000'

(** val one : char **)

let one = '\001'

(** val shift : bool -> char -> char **)

let shift = fun b c -> Char.chr (((Char.code c) lsl 1) land 255 + if b then 1 else 0)

(** val ascii_of_pos : Big_int_Z.big_int -> char **)

let ascii_of_pos =
  let rec loop n0 p =
    match n0 with
    | O -> zero
    | S n' ->
      ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
         (fun p' -> shift true (loop n' p'))
         (fun p' -> shift false (loop n' p'))
         (fun _ -> one)
         p)
  in loop (S (S (S (S (S (S (S (S O))))))))

(** val ascii_of_N : Big_int_Z.big_int -> char **)

let ascii_of_N n0 =
  (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
    (fun _ -> zero)
    (fun p -> ascii_of_pos p)
    n0

(** val ascii_of_nat : nat -> char **)

let ascii_of_nat a =
  ascii_of_N (N.of_nat a)

(** val n_of_digits : bool list -> Big_int_Z.big_int **)

let rec n_of_digits = function
| [] -> Big_int_Z.zero_big_int
| b :: l' ->
  N.add (if b then Big_int_Z.unit_big_int else Big_int_Z.zero_big_int)
    (N.mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (n_of_digits l'))

(** val n_of_ascii : char -> Big_int_Z.big_int **)

let n_of_ascii a =
  (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
    (fun a0 a1 a2 a3 a4 a5 a6 a7 ->
    n_of_digits
      (a0 :: (a1 :: (a2 :: (a3 :: (a4 :: (a5 :: (a6 :: (a7 :: [])))))))))
    a

(** val nat_of_ascii : char -> nat **)

let nat_of_ascii a =
  N.to_nat (n_of_ascii a)

(** val compare0 : char -> char -> comparison **)

let compare0 = fun c1 c2 ->
    let cmp = Char.compare c1 c2 in
    if cmp < 0 then Lt else if cmp = 0 then Eq else Gt



(** val compare1 : string -> string -> comparison **)

let rec compare1 s1 s2 =
  (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

    (fun _ ->
    (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

      (fun _ -> Eq)
      (fun _ _ -> Lt)
      s2)
    (fun c1 s1' ->
    (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

      (fun _ -> Gt)
      (fun c2 s2' ->
      match compare0 c1 c2 with
      | Eq -> compare1 s1' s2'
      | x -> x)
      s2)
    s1



type grant = { grant_id : string; parent_id : string option;
               subject : string; tenant : string; grantor : string;
               actor : string; scopes : string list; resources : string list;
               audiences : string list; issued_at : Big_int_Z.big_int;
               expires_at : Big_int_Z.big_int;
               remaining_depth : Big_int_Z.big_int;
               budget_limit : Big_int_Z.big_int;
               uses_limit : Big_int_Z.big_int }

(** val grant_eq_dec : grant -> grant -> bool **)

let grant_eq_dec a b =
  let { grant_id = grant_id0; parent_id = parent_id0; subject = subject0;
    tenant = tenant0; grantor = grantor0; actor = actor0; scopes = scopes0;
    resources = resources0; audiences = audiences0; issued_at = issued_at0;
    expires_at = expires_at0; remaining_depth = remaining_depth0;
    budget_limit = budget_limit0; uses_limit = uses_limit0 } = a
  in
  let { grant_id = grant_id1; parent_id = parent_id1; subject = subject1;
    tenant = tenant1; grantor = grantor1; actor = actor1; scopes = scopes1;
    resources = resources1; audiences = audiences1; issued_at = issued_at1;
    expires_at = expires_at1; remaining_depth = remaining_depth1;
    budget_limit = budget_limit1; uses_limit = uses_limit1 } = b
  in
  if (=) grant_id0 grant_id1
  then if match parent_id0 with
          | Some a0 ->
            (match parent_id1 with
             | Some s -> (=) a0 s
             | None -> false)
          | None -> (match parent_id1 with
                     | Some _ -> false
                     | None -> true)
       then if (=) subject0 subject1
            then if (=) tenant0 tenant1
                 then if (=) grantor0 grantor1
                      then if (=) actor0 actor1
                           then if list_eq_dec (=) scopes0 scopes1
                                then if list_eq_dec (=) resources0 resources1
                                     then if list_eq_dec (=) audiences0
                                               audiences1
                                          then if Z.eq_dec issued_at0
                                                    issued_at1
                                               then if Z.eq_dec expires_at0
                                                         expires_at1
                                                    then if Z.eq_dec
                                                              remaining_depth0
                                                              remaining_depth1
                                                         then if Z.eq_dec
                                                                   budget_limit0
                                                                   budget_limit1
                                                              then Z.eq_dec
                                                                    uses_limit0
                                                                    uses_limit1
                                                              else false
                                                         else false
                                                    else false
                                               else false
                                          else false
                                     else false
                                else false
                           else false
                      else false
                 else false
            else false
       else false
  else false

(** val grant_eqb : grant -> grant -> bool **)

let grant_eqb a b =
  if grant_eq_dec a b then true else false

(** val memberb : string -> string list -> bool **)

let memberb s xs =
  existsb ((=) s) xs

(** val subsetb : string list -> string list -> bool **)

let subsetb xs ys =
  forallb (fun x -> memberb x ys) xs

(** val grant_wfb : grant -> bool **)

let grant_wfb g =
  (&&)
    ((&&)
      ((&&)
        ((&&) (Z.leb Big_int_Z.zero_big_int g.issued_at)
          (Z.ltb g.issued_at g.expires_at))
        (Z.leb Big_int_Z.zero_big_int g.remaining_depth))
      (Z.leb Big_int_Z.zero_big_int g.budget_limit))
    (Z.leb Big_int_Z.zero_big_int g.uses_limit)

(** val liveb : Big_int_Z.big_int -> grant -> bool **)

let liveb now g =
  (&&) ((&&) (grant_wfb g) (Z.leb g.issued_at now)) (Z.ltb now g.expires_at)

(** val activeb : Big_int_Z.big_int -> string list -> grant -> bool **)

let activeb now revoked g =
  (&&) (liveb now g) (negb (memberb g.grant_id revoked))

(** val root_ok : grant -> bool **)

let root_ok g =
  match g.parent_id with
  | Some _ -> false
  | None -> (=) g.grantor g.subject

(** val parentb : grant -> grant -> bool **)

let parentb parent child =
  match child.parent_id with
  | Some id -> (=) id parent.grant_id
  | None -> false

(** val check_edge : grant -> grant -> bool **)

let check_edge parent child =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&)
            ((&&)
              ((&&)
                ((&&)
                  ((&&)
                    ((&&)
                      ((&&) (parentb parent child)
                        ((=) child.subject parent.subject))
                      ((=) child.tenant parent.tenant))
                    ((=) child.grantor parent.actor))
                  (subsetb child.scopes parent.scopes))
                (subsetb child.resources parent.resources))
              (subsetb child.audiences parent.audiences))
            (Z.leb parent.issued_at child.issued_at))
          (Z.leb child.expires_at parent.expires_at))
        (Z.ltb child.remaining_depth parent.remaining_depth))
      (Z.leb child.budget_limit parent.budget_limit))
    (Z.leb child.uses_limit parent.uses_limit)

(** val check_chain :
    Big_int_Z.big_int -> string list -> grant list -> bool **)

let rec check_chain now revoked = function
| [] -> false
| g :: rest ->
  (&&)
    ((&&) (activeb now revoked g)
      (negb (memberb g.grant_id (map (fun g0 -> g0.grant_id) rest))))
    (match rest with
     | [] -> root_ok g
     | parent :: _ ->
       (&&) (check_edge parent g) (check_chain now revoked rest))

(** val child_ok : Big_int_Z.big_int -> string -> grant -> grant -> bool **)

let child_ok now principal parent child =
  (&&)
    ((&&) ((&&) (liveb now parent) (liveb now child))
      ((=) principal parent.actor))
    (check_edge parent child)

(** val eligible :
    Big_int_Z.big_int -> string list -> string -> string -> string -> string
    -> grant list -> bool **)

let eligible now revoked principal audience scope resource chain = match chain with
| [] -> false
| leaf :: _ ->
  (&&)
    ((&&)
      ((&&) ((&&) (check_chain now revoked chain) ((=) principal leaf.actor))
        (memberb audience leaf.audiences))
      (memberb scope leaf.scopes))
    (memberb resource leaf.resources)

type coord_credential = { credential_secret : string;
                          credential_principal : string }

type coord_phase =
| Pending
| Committed
| Released

type coord_reservation = { reservation_id : string;
                           reservation_owner : string;
                           reservation_token : string;
                           reservation_chain : grant list;
                           reservation_audience : string;
                           reservation_scope : string;
                           reservation_resource : string;
                           reservation_amount : Big_int_Z.big_int;
                           reservation_phase : coord_phase }

type coord_command =
| CmdExchange of string * string * string list * string list * string list
   * Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int
   * Big_int_Z.big_int
| CmdReserve of string * string * string * string * Big_int_Z.big_int
| CmdCommit of string
| CmdRelease of string
| CmdRevoke of string
| CmdStatus of string

(** val coord_command_eq_dec : coord_command -> coord_command -> bool **)

let coord_command_eq_dec a b =
  match a with
  | CmdExchange (subject_token, target_client, want_audiences, want_scopes,
                 want_resources, want_expires, want_depth, want_budget,
                 want_uses) ->
    (match b with
     | CmdExchange (subject_token0, target_client0, want_audiences0,
                    want_scopes0, want_resources0, want_expires0,
                    want_depth0, want_budget0, want_uses0) ->
       if (=) subject_token subject_token0
       then if (=) target_client target_client0
            then if list_eq_dec (=) want_audiences want_audiences0
                 then if list_eq_dec (=) want_scopes want_scopes0
                      then if list_eq_dec (=) want_resources want_resources0
                           then if Z.eq_dec want_expires want_expires0
                                then if Z.eq_dec want_depth want_depth0
                                     then if Z.eq_dec want_budget want_budget0
                                          then Z.eq_dec want_uses want_uses0
                                          else false
                                     else false
                                else false
                           else false
                      else false
                 else false
            else false
       else false
     | _ -> false)
  | CmdReserve (token, audience, scope, resource, amount) ->
    (match b with
     | CmdReserve (token0, audience0, scope0, resource0, amount0) ->
       if (=) token token0
       then if (=) audience audience0
            then if (=) scope scope0
                 then if (=) resource resource0
                      then Z.eq_dec amount amount0
                      else false
                 else false
            else false
       else false
     | _ -> false)
  | CmdCommit reservation ->
    (match b with
     | CmdCommit reservation0 -> (=) reservation reservation0
     | _ -> false)
  | CmdRelease reservation ->
    (match b with
     | CmdRelease reservation0 -> (=) reservation reservation0
     | _ -> false)
  | CmdRevoke token ->
    (match b with
     | CmdRevoke token0 -> (=) token token0
     | _ -> false)
  | CmdStatus reservation ->
    (match b with
     | CmdStatus reservation0 -> (=) reservation reservation0
     | _ -> false)

type coord_response = { response_ok : bool; response_status : string;
                        response_reservation : string;
                        response_receipt : string; response_token : string;
                        response_expires : Big_int_Z.big_int }

type coord_receipt = { receipt_principal : string; receipt_key : string;
                       receipt_command : coord_command;
                       receipt_response : coord_response }

type coord_state = { coord_credentials : coord_credential list;
                     coord_edges : (string * string) list;
                     coord_grants : grant list; coord_revoked : string list;
                     coord_reservations : coord_reservation list;
                     coord_receipts : coord_receipt list }

(** val coord_error : string -> coord_response **)

let coord_error reason =
  { response_ok = false; response_status = reason; response_reservation = "";
    response_receipt = ""; response_token = ""; response_expires =
    Big_int_Z.zero_big_int }

(** val coord_success : string -> string -> coord_response **)

let coord_success status rid =
  { response_ok = true; response_status = status; response_reservation = rid;
    response_receipt = (if (=) status "committed" then rid else "");
    response_token = ""; response_expires = Big_int_Z.zero_big_int }

(** val coord_authenticate :
    string -> coord_credential list -> string option **)

let coord_authenticate secret cs =
  match filter (fun c -> (=) secret c.credential_secret) cs with
  | [] -> None
  | c :: l0 ->
    (match l0 with
     | [] -> Some c.credential_principal
     | _ :: _ -> None)

(** val coord_known : string -> coord_credential list -> bool **)

let coord_known principal cs =
  existsb (fun c -> (=) principal c.credential_principal) cs

(** val coord_edge_allowed :
    string -> string -> (string * string) list -> bool **)

let coord_edge_allowed principal target edges =
  existsb (fun edge ->
    (&&) ((=) principal (fst edge)) ((=) target (snd edge))) edges

(** val coord_nodupb : string list -> bool **)

let rec coord_nodupb = function
| [] -> true
| x :: rest -> (&&) (negb (memberb x rest)) (coord_nodupb rest)

(** val coord_lookup_grant : string -> grant list -> grant option **)

let rec coord_lookup_grant id = function
| [] -> None
| g :: rest ->
  if (=) id g.grant_id then Some g else coord_lookup_grant id rest

(** val coord_load_chain :
    nat -> grant list -> string -> grant list option **)

let rec coord_load_chain fuel gs id =
  match fuel with
  | O -> None
  | S n0 ->
    (match coord_lookup_grant id gs with
     | Some g ->
       (match g.parent_id with
        | Some pid ->
          (match coord_load_chain n0 gs pid with
           | Some rest -> Some (g :: rest)
           | None -> None)
        | None -> Some (g :: []))
     | None -> None)

(** val coord_chain : coord_state -> string -> grant list option **)

let coord_chain s id =
  coord_load_chain (S (length s.coord_grants)) s.coord_grants id

(** val coord_lookup_reservation :
    string -> coord_reservation list -> coord_reservation option **)

let coord_lookup_reservation id rs =
  find (fun r -> (=) id r.reservation_id) rs

(** val coord_lookup_receipt :
    string -> string -> coord_receipt list -> coord_receipt option **)

let coord_lookup_receipt principal key0 rs =
  find (fun r ->
    (&&) ((=) principal r.receipt_principal) ((=) key0 r.receipt_key)) rs

(** val coord_is_charged : coord_reservation -> bool **)

let coord_is_charged r =
  match r.reservation_phase with
  | Released -> false
  | _ -> true

(** val coord_charges : string -> coord_reservation -> bool **)

let coord_charges id r =
  (&&) (coord_is_charged r)
    (memberb id (map (fun g -> g.grant_id) r.reservation_chain))

(** val coord_budget_used :
    string -> coord_reservation list -> Big_int_Z.big_int **)

let coord_budget_used id rs =
  fold_right (fun r total ->
    if coord_charges id r then Z.add r.reservation_amount total else total)
    Big_int_Z.zero_big_int rs

(** val coord_uses_used :
    string -> coord_reservation list -> Big_int_Z.big_int **)

let coord_uses_used id rs =
  fold_right (fun r total ->
    if coord_charges id r then Z.add Big_int_Z.unit_big_int total else total)
    Big_int_Z.zero_big_int rs

(** val coord_quota_okb : grant list -> coord_reservation list -> bool **)

let coord_quota_okb gs rs =
  forallb (fun g ->
    (&&)
      ((&&)
        ((&&)
          (Z.leb Big_int_Z.zero_big_int (coord_budget_used g.grant_id rs))
          (Z.leb (coord_budget_used g.grant_id rs) g.budget_limit))
        (Z.leb Big_int_Z.zero_big_int (coord_uses_used g.grant_id rs)))
      (Z.leb (coord_uses_used g.grant_id rs) g.uses_limit))
    gs

(** val coord_reservation_wfb : grant list -> coord_reservation -> bool **)

let coord_reservation_wfb gs r =
  (&&)
    ((&&) (Z.leb Big_int_Z.zero_big_int r.reservation_amount)
      (negb ((=) r.reservation_id "")))
    (forallb (fun g -> existsb (grant_eqb g) gs) r.reservation_chain)

(** val coord_validb : coord_state -> bool **)

let coord_validb s =
  (&&)
    ((&&)
      ((&&)
        ((&&) (coord_nodupb (map (fun g -> g.grant_id) s.coord_grants))
          (forallb grant_wfb s.coord_grants))
        (coord_nodupb (map (fun c -> c.reservation_id) s.coord_reservations)))
      (forallb (coord_reservation_wfb s.coord_grants) s.coord_reservations))
    (coord_quota_okb s.coord_grants s.coord_reservations)

(** val coord_init :
    Big_int_Z.big_int -> coord_credential list -> (string * string) list ->
    grant list -> coord_state option **)

let coord_init now cs edges roots =
  let s = { coord_credentials = cs; coord_edges = edges; coord_grants =
    roots; coord_revoked = []; coord_reservations = []; coord_receipts = [] }
  in
  if (&&)
       ((&&)
         ((&&)
           ((&&)
             ((&&) (coord_nodupb (map (fun c -> c.credential_secret) cs))
               (coord_nodupb (map (fun c -> c.credential_principal) cs)))
             (forallb (fun c ->
               (&&) (negb ((=) c.credential_secret ""))
                 (negb ((=) c.credential_principal "")))
               cs))
           (forallb (fun edge ->
             (&&) (coord_known (fst edge) cs) (coord_known (snd edge) cs))
             edges))
         (forallb (fun g ->
           (&&)
             ((&&)
               ((&&)
                 ((&&) (check_chain now [] (g :: []))
                   (coord_known g.actor cs))
                 (negb ((=) g.grant_id "")))
               (negb ((=) g.subject "")))
             (negb ((=) g.tenant "")))
           roots))
       (coord_validb s)
  then Some s
  else None

(** val coord_with_grants : coord_state -> grant list -> coord_state **)

let coord_with_grants s gs =
  { coord_credentials = s.coord_credentials; coord_edges = s.coord_edges;
    coord_grants = gs; coord_revoked = s.coord_revoked; coord_reservations =
    s.coord_reservations; coord_receipts = s.coord_receipts }

(** val coord_with_reservations :
    coord_state -> coord_reservation list -> coord_state **)

let coord_with_reservations s rs =
  { coord_credentials = s.coord_credentials; coord_edges = s.coord_edges;
    coord_grants = s.coord_grants; coord_revoked = s.coord_revoked;
    coord_reservations = rs; coord_receipts = s.coord_receipts }

(** val coord_with_receipt : coord_state -> coord_receipt -> coord_state **)

let coord_with_receipt s r =
  { coord_credentials = s.coord_credentials; coord_edges = s.coord_edges;
    coord_grants = s.coord_grants; coord_revoked = s.coord_revoked;
    coord_reservations = s.coord_reservations; coord_receipts =
    (r :: s.coord_receipts) }

(** val coord_set_phase :
    coord_phase -> coord_reservation -> coord_reservation **)

let coord_set_phase phase r =
  { reservation_id = r.reservation_id; reservation_owner =
    r.reservation_owner; reservation_token = r.reservation_token;
    reservation_chain = r.reservation_chain; reservation_audience =
    r.reservation_audience; reservation_scope = r.reservation_scope;
    reservation_resource = r.reservation_resource; reservation_amount =
    r.reservation_amount; reservation_phase = phase }

(** val coord_pending : coord_reservation -> bool **)

let coord_pending r =
  match r.reservation_phase with
  | Pending -> true
  | _ -> false

(** val coord_set_when :
    (coord_reservation -> bool) -> coord_phase -> coord_reservation list ->
    coord_reservation list **)

let coord_set_when p phase rs =
  map (fun r -> if p r then coord_set_phase phase r else r) rs

(** val coord_replace_phase :
    string -> coord_phase -> coord_reservation list -> coord_reservation list **)

let coord_replace_phase id phase rs =
  coord_set_when (fun r -> (&&) ((=) id r.reservation_id) (coord_pending r))
    phase rs

(** val coord_release_dependents :
    string -> coord_reservation list -> coord_reservation list **)

let coord_release_dependents token rs =
  coord_set_when (fun r ->
    (&&) (coord_pending r)
      (memberb token (map (fun g -> g.grant_id) r.reservation_chain)))
    Released rs

(** val coord_fits :
    grant list -> Big_int_Z.big_int -> coord_reservation list -> bool **)

let coord_fits chain amount rs =
  forallb (fun g ->
    (&&)
      (Z.leb (Z.add amount (coord_budget_used g.grant_id rs)) g.budget_limit)
      (Z.leb (Z.add Big_int_Z.unit_big_int (coord_uses_used g.grant_id rs))
        g.uses_limit))
    chain

(** val coord_may_revoke : string -> grant -> bool **)

let coord_may_revoke principal g =
  (||) ((=) principal g.actor)
    (match g.parent_id with
     | Some _ -> (=) principal g.grantor
     | None -> false)

(** val coord_exchange_gate :
    Big_int_Z.big_int -> string -> string -> string -> grant -> grant list ->
    coord_state -> bool **)

let coord_exchange_gate now entropy principal target parent chain s =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (negb ((=) entropy ""))
            (negb
              (memberb entropy (map (fun g -> g.grant_id) s.coord_grants))))
          (coord_known target s.coord_credentials))
        (coord_edge_allowed principal target s.coord_edges))
      (check_chain now s.coord_revoked chain))
    ((=) principal parent.actor)

(** val coord_step :
    Big_int_Z.big_int -> string -> string -> coord_command -> coord_state ->
    coord_state * coord_response **)

let coord_step now entropy principal cmd s =
  match cmd with
  | CmdExchange (token, target, wa, ws0, wr, exp, depth, budget, uses) ->
    (match coord_lookup_grant token s.coord_grants with
     | Some parent ->
       (match coord_chain s token with
        | Some chain ->
          let child = { grant_id = entropy; parent_id = (Some token);
            subject = parent.subject; tenant = parent.tenant; grantor =
            principal; actor = target; scopes = ws0; resources = wr;
            audiences = wa; issued_at = now; expires_at = exp;
            remaining_depth = depth; budget_limit = budget; uses_limit =
            uses }
          in
          if coord_exchange_gate now entropy principal target parent chain s
          then if (&&) (subsetb wa parent.audiences)
                    (subsetb wr parent.resources)
               then if child_ok now principal parent child
                    then ((coord_with_grants s (child :: s.coord_grants)),
                           { response_ok = true; response_status = "issued";
                           response_reservation = ""; response_receipt = "";
                           response_token = entropy; response_expires =
                           (Z.sub exp now) })
                    else (s, (coord_error "invalid_grant"))
               else (s, (coord_error "invalid_target"))
          else (s, (coord_error "invalid_grant"))
        | None -> (s, (coord_error "invalid_grant")))
     | None -> (s, (coord_error "invalid_grant")))
  | CmdReserve (token, audience, scope, resource, amount) ->
    (match coord_chain s token with
     | Some chain ->
       if (&&)
            ((&&)
              ((&&) (negb ((=) entropy ""))
                (negb
                  (memberb entropy
                    (map (fun c -> c.reservation_id) s.coord_reservations))))
              (Z.leb Big_int_Z.zero_big_int amount))
            (eligible now s.coord_revoked principal audience scope resource
              chain)
       then if coord_fits chain amount s.coord_reservations
            then let r = { reservation_id = entropy; reservation_owner =
                   principal; reservation_token = token; reservation_chain =
                   chain; reservation_audience = audience;
                   reservation_scope = scope; reservation_resource =
                   resource; reservation_amount = amount; reservation_phase =
                   Pending }
                 in
                 ((coord_with_reservations s (r :: s.coord_reservations)),
                 (coord_success "pending" entropy))
            else (s, (coord_error "quota_or_state_conflict"))
       else (s, (coord_error "invalid_grant"))
     | None -> (s, (coord_error "invalid_grant")))
  | CmdCommit id ->
    (match coord_lookup_reservation id s.coord_reservations with
     | Some r ->
       if (=) principal r.reservation_owner
       then (match r.reservation_phase with
             | Pending ->
               (match coord_chain s r.reservation_token with
                | Some chain ->
                  if eligible now s.coord_revoked principal
                       r.reservation_audience r.reservation_scope
                       r.reservation_resource chain
                  then ((coord_with_reservations s
                          (coord_replace_phase id Committed
                            s.coord_reservations)),
                         (coord_success "committed" id))
                  else (s, (coord_error "invalid_grant"))
                | None -> (s, (coord_error "invalid_grant")))
             | Committed -> (s, (coord_success "committed" id))
             | Released -> (s, (coord_error "already_released")))
       else (s, (coord_error "invalid_reservation"))
     | None -> (s, (coord_error "invalid_reservation")))
  | CmdRelease id ->
    (match coord_lookup_reservation id s.coord_reservations with
     | Some r ->
       if (=) principal r.reservation_owner
       then (match r.reservation_phase with
             | Pending ->
               ((coord_with_reservations s
                  (coord_replace_phase id Released s.coord_reservations)),
                 (coord_success "released" id))
             | Committed -> (s, (coord_error "already_committed"))
             | Released -> (s, (coord_success "released" id)))
       else (s, (coord_error "invalid_reservation"))
     | None -> (s, (coord_error "invalid_reservation")))
  | CmdRevoke token ->
    (match coord_lookup_grant token s.coord_grants with
     | Some g ->
       if coord_may_revoke principal g
       then ({ coord_credentials = s.coord_credentials; coord_edges =
              s.coord_edges; coord_grants = s.coord_grants; coord_revoked =
              (if memberb token s.coord_revoked
               then s.coord_revoked
               else token :: s.coord_revoked);
              coord_reservations =
              (coord_release_dependents token s.coord_reservations);
              coord_receipts = s.coord_receipts },
              (coord_success "revoked" ""))
       else (s, (coord_error "invalid_grant"))
     | None -> (s, (coord_error "invalid_grant")))
  | CmdStatus id ->
    (match coord_lookup_reservation id s.coord_reservations with
     | Some r ->
       if (=) principal r.reservation_owner
       then (s,
              (coord_success
                (match r.reservation_phase with
                 | Pending -> "pending"
                 | Committed -> "committed"
                 | Released -> "released")
                id))
       else (s, (coord_error "invalid_reservation"))
     | None -> (s, (coord_error "invalid_reservation")))

(** val coord_apply :
    Big_int_Z.big_int -> string -> string -> string -> coord_command ->
    coord_state -> coord_state * coord_response **)

let coord_apply now entropy credential request_id cmd s =
  match coord_authenticate credential s.coord_credentials with
  | Some principal ->
    if (=) request_id ""
    then (s, (coord_error "invalid_request"))
    else (match coord_lookup_receipt principal request_id s.coord_receipts with
          | Some r ->
            if coord_command_eq_dec cmd r.receipt_command
            then (s, r.receipt_response)
            else (s, (coord_error "idempotency_conflict"))
          | None ->
            let (candidate, answer) = coord_step now entropy principal cmd s
            in
            if answer.response_ok
            then ((coord_with_receipt candidate { receipt_principal =
                    principal; receipt_key = request_id; receipt_command =
                    cmd; receipt_response = answer }),
                   answer)
            else (s, answer))
  | None -> (s, (coord_error "invalid_client"))

type coord_event = { event_now : Big_int_Z.big_int; event_entropy : string;
                     event_credential : string; event_request_id : string;
                     event_command : coord_command }

(** val coord_event_apply :
    coord_state -> coord_event -> coord_state * coord_response **)

let coord_event_apply s e =
  coord_apply e.event_now e.event_entropy e.event_credential
    e.event_request_id e.event_command s

(** val coord_replay : coord_state -> coord_event list -> coord_state **)

let rec coord_replay s = function
| [] -> s
| e :: rest -> coord_replay (fst (coord_event_apply s e)) rest

(** val coord_effects : coord_state -> coord_reservation list **)

let coord_effects s =
  filter (fun r ->
    match r.reservation_phase with
    | Committed -> true
    | _ -> false) s.coord_reservations

type 'x compare2 =
| LT
| EQ
| GT

module type OrderedType =
 sig
  type t

  val compare : t -> t -> t compare2

  val eq_dec : t -> t -> bool
 end

module OrderedTypeFacts =
 functor (O:OrderedType) ->
 struct
  module TO =
   struct
    type t = O.t
   end

  module IsTO =
   struct
   end

  module OrderTac = MakeOrderTac(TO)(IsTO)

  (** val eq_dec : O.t -> O.t -> bool **)

  let eq_dec =
    O.eq_dec

  (** val lt_dec : O.t -> O.t -> bool **)

  let lt_dec x y =
    match O.compare x y with
    | LT -> true
    | _ -> false

  (** val eqb : O.t -> O.t -> bool **)

  let eqb x y =
    if eq_dec x y then true else false
 end

module KeyOrderedType =
 functor (O:OrderedType) ->
 struct
  module MO = OrderedTypeFacts(O)
 end

module Raw =
 functor (X:OrderedType) ->
 struct
  module MX = OrderedTypeFacts(X)

  module PX = KeyOrderedType(X)

  type key = X.t

  type 'elt t = (X.t * 'elt) list

  (** val empty : 'a1 t **)

  let empty =
    []

  (** val is_empty : 'a1 t -> bool **)

  let is_empty = function
  | [] -> true
  | _ :: _ -> false

  (** val mem : key -> 'a1 t -> bool **)

  let rec mem k = function
  | [] -> false
  | p :: l0 ->
    let (k', _) = p in
    (match X.compare k k' with
     | LT -> false
     | EQ -> true
     | GT -> mem k l0)

  (** val find : key -> 'a1 t -> 'a1 option **)

  let rec find k = function
  | [] -> None
  | p :: s' ->
    let (k', x) = p in
    (match X.compare k k' with
     | LT -> None
     | EQ -> Some x
     | GT -> find k s')

  (** val add : key -> 'a1 -> 'a1 t -> 'a1 t **)

  let rec add k x s = match s with
  | [] -> (k, x) :: []
  | p :: l0 ->
    let (k', y) = p in
    (match X.compare k k' with
     | LT -> (k, x) :: s
     | EQ -> (k, x) :: l0
     | GT -> (k', y) :: (add k x l0))

  (** val remove : key -> 'a1 t -> 'a1 t **)

  let rec remove k s = match s with
  | [] -> []
  | p :: l0 ->
    let (k', x) = p in
    (match X.compare k k' with
     | LT -> s
     | EQ -> l0
     | GT -> (k', x) :: (remove k l0))

  (** val elements : 'a1 t -> 'a1 t **)

  let elements m =
    m

  (** val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2 **)

  let rec fold f m acc =
    match m with
    | [] -> acc
    | p :: m' -> let (k, e) = p in fold f m' (f k e acc)

  (** val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool **)

  let rec equal cmp0 m m' =
    match m with
    | [] -> (match m' with
             | [] -> true
             | _ :: _ -> false)
    | p :: l0 ->
      let (x, e) = p in
      (match m' with
       | [] -> false
       | p0 :: l' ->
         let (x', e') = p0 in
         (match X.compare x x' with
          | EQ -> (&&) (cmp0 e e') (equal cmp0 l0 l')
          | _ -> false))

  (** val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t **)

  let rec map f = function
  | [] -> []
  | p :: m' -> let (k, e) = p in (k, (f e)) :: (map f m')

  (** val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t **)

  let rec mapi f = function
  | [] -> []
  | p :: m' -> let (k, e) = p in (k, (f k e)) :: (mapi f m')

  (** val option_cons :
      key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list **)

  let option_cons k o l0 =
    match o with
    | Some e -> (k, e) :: l0
    | None -> l0

  (** val map2_l :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t **)

  let rec map2_l f = function
  | [] -> []
  | p :: l0 -> let (k, e) = p in option_cons k (f (Some e) None) (map2_l f l0)

  (** val map2_r :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t **)

  let rec map2_r f = function
  | [] -> []
  | p :: l' ->
    let (k, e') = p in option_cons k (f None (Some e')) (map2_r f l')

  (** val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t **)

  let rec map2 f m = match m with
  | [] -> map2_r f
  | p :: l0 ->
    let (k, e) = p in
    let rec map2_aux m' = match m' with
    | [] -> map2_l f m
    | p0 :: l' ->
      let (k', e') = p0 in
      (match X.compare k k' with
       | LT -> option_cons k (f (Some e) None) (map2 f l0 m')
       | EQ -> option_cons k (f (Some e) (Some e')) (map2 f l0 l')
       | GT -> option_cons k' (f None (Some e')) (map2_aux l'))
    in map2_aux

  (** val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t **)

  let rec combine m = match m with
  | [] -> map (fun e' -> (None, (Some e')))
  | p :: l0 ->
    let (k, e) = p in
    let rec combine_aux m' = match m' with
    | [] -> map (fun e0 -> ((Some e0), None)) m
    | p0 :: l' ->
      let (k', e') = p0 in
      (match X.compare k k' with
       | LT -> (k, ((Some e), None)) :: (combine l0 m')
       | EQ -> (k, ((Some e), (Some e'))) :: (combine l0 l')
       | GT -> (k', (None, (Some e'))) :: (combine_aux l'))
    in combine_aux

  (** val fold_right_pair :
      ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3 **)

  let fold_right_pair f l0 i =
    fold_right (fun p -> f (fst p) (snd p)) i l0

  (** val map2_alt :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
      (key * 'a3) list **)

  let map2_alt f m m' =
    let m0 = combine m m' in
    let m1 = map (fun p -> f (fst p) (snd p)) m0 in
    fold_right_pair option_cons m1 []

  (** val at_least_one :
      'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option **)

  let at_least_one o o' =
    match o with
    | Some _ -> Some (o, o')
    | None -> (match o' with
               | Some _ -> Some (o, o')
               | None -> None)

  (** val at_least_one_then_f :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2 option ->
      'a3 option **)

  let at_least_one_then_f f o o' =
    match o with
    | Some _ -> f o o'
    | None -> (match o' with
               | Some _ -> f o o'
               | None -> None)
 end

module type Int =
 sig
  type t

  val i2z : t -> Big_int_Z.big_int

  val _0 : t

  val _1 : t

  val _2 : t

  val _3 : t

  val add : t -> t -> t

  val opp : t -> t

  val sub : t -> t -> t

  val mul : t -> t -> t

  val max : t -> t -> t

  val eqb : t -> t -> bool

  val ltb : t -> t -> bool

  val leb : t -> t -> bool

  val gt_le_dec : t -> t -> bool

  val ge_lt_dec : t -> t -> bool

  val eq_dec : t -> t -> bool
 end

module Z_as_Int =
 struct
  type t = Big_int_Z.big_int

  (** val _0 : Big_int_Z.big_int **)

  let _0 =
    Big_int_Z.zero_big_int

  (** val _1 : Big_int_Z.big_int **)

  let _1 =
    Big_int_Z.unit_big_int

  (** val _2 : Big_int_Z.big_int **)

  let _2 =
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

  (** val _3 : Big_int_Z.big_int **)

  let _3 =
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let add =
    Z.add

  (** val opp : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let opp =
    Z.opp

  (** val sub :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let sub =
    Z.sub

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let mul =
    Z.mul

  (** val max :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let max =
    Z.max

  (** val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eqb =
    Z.eqb

  (** val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let ltb =
    Z.ltb

  (** val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let leb =
    Z.leb

  (** val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eq_dec =
    Z.eq_dec

  (** val gt_le_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let gt_le_dec i j =
    let b = Z.ltb j i in if b then true else false

  (** val ge_lt_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let ge_lt_dec i j =
    let b = Z.ltb i j in if b then false else true

  (** val i2z : t -> Big_int_Z.big_int **)

  let i2z n0 =
    n0
 end

module Coq_Raw =
 functor (I:Int) ->
 functor (X:OrderedType) ->
 struct
  type key = X.t

  type 'elt tree =
  | Leaf
  | Node of 'elt tree * key * 'elt * 'elt tree * I.t

  (** val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
      -> 'a1 tree -> 'a2 **)

  let rec tree_rect f f0 = function
  | Leaf -> f
  | Node (t1, k, y, t2, t3) ->
    f0 t1 (tree_rect f f0 t1) k y t2 (tree_rect f f0 t2) t3

  (** val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
      -> 'a1 tree -> 'a2 **)

  let rec tree_rec f f0 = function
  | Leaf -> f
  | Node (t1, k, y, t2, t3) ->
    f0 t1 (tree_rec f f0 t1) k y t2 (tree_rec f f0 t2) t3

  (** val height : 'a1 tree -> I.t **)

  let height = function
  | Leaf -> I._0
  | Node (_, _, _, _, h) -> h

  (** val cardinal : 'a1 tree -> nat **)

  let rec cardinal = function
  | Leaf -> O
  | Node (l0, _, _, r, _) -> S (add (cardinal l0) (cardinal r))

  (** val empty : 'a1 tree **)

  let empty =
    Leaf

  (** val is_empty : 'a1 tree -> bool **)

  let is_empty = function
  | Leaf -> true
  | Node (_, _, _, _, _) -> false

  (** val mem : X.t -> 'a1 tree -> bool **)

  let rec mem x = function
  | Leaf -> false
  | Node (l0, y, _, r, _) ->
    (match X.compare x y with
     | LT -> mem x l0
     | EQ -> true
     | GT -> mem x r)

  (** val find : X.t -> 'a1 tree -> 'a1 option **)

  let rec find x = function
  | Leaf -> None
  | Node (l0, y, d, r, _) ->
    (match X.compare x y with
     | LT -> find x l0
     | EQ -> Some d
     | GT -> find x r)

  (** val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree **)

  let create l0 x e r =
    Node (l0, x, e, r, (I.add (I.max (height l0) (height r)) I._1))

  (** val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree **)

  let assert_false =
    create

  (** val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree **)

  let bal l0 x d r =
    let hl = height l0 in
    let hr = height r in
    if I.gt_le_dec hl (I.add hr I._2)
    then (match l0 with
          | Leaf -> assert_false l0 x d r
          | Node (ll, lx, ld, lr, _) ->
            if I.ge_lt_dec (height ll) (height lr)
            then create ll lx ld (create lr x d r)
            else (match lr with
                  | Leaf -> assert_false l0 x d r
                  | Node (lrl, lrx, lrd, lrr, _) ->
                    create (create ll lx ld lrl) lrx lrd (create lrr x d r)))
    else if I.gt_le_dec hr (I.add hl I._2)
         then (match r with
               | Leaf -> assert_false l0 x d r
               | Node (rl, rx, rd, rr, _) ->
                 if I.ge_lt_dec (height rr) (height rl)
                 then create (create l0 x d rl) rx rd rr
                 else (match rl with
                       | Leaf -> assert_false l0 x d r
                       | Node (rll, rlx, rld, rlr, _) ->
                         create (create l0 x d rll) rlx rld
                           (create rlr rx rd rr)))
         else create l0 x d r

  (** val add : key -> 'a1 -> 'a1 tree -> 'a1 tree **)

  let rec add x d = function
  | Leaf -> Node (Leaf, x, d, Leaf, I._1)
  | Node (l0, y, d', r, h) ->
    (match X.compare x y with
     | LT -> bal (add x d l0) y d' r
     | EQ -> Node (l0, y, d, r, h)
     | GT -> bal l0 y d' (add x d r))

  (** val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1) **)

  let rec remove_min l0 x d r =
    match l0 with
    | Leaf -> (r, (x, d))
    | Node (ll, lx, ld, lr, _) ->
      let (l', m) = remove_min ll lx ld lr in ((bal l' x d r), m)

  (** val merge : 'a1 tree -> 'a1 tree -> 'a1 tree **)

  let merge s1 s2 =
    match s1 with
    | Leaf -> s2
    | Node (_, _, _, _, _) ->
      (match s2 with
       | Leaf -> s1
       | Node (l2, x2, d2, r2, _) ->
         let (s2', p) = remove_min l2 x2 d2 r2 in
         let (x, d) = p in bal s1 x d s2')

  (** val remove : X.t -> 'a1 tree -> 'a1 tree **)

  let rec remove x = function
  | Leaf -> Leaf
  | Node (l0, y, d, r, _) ->
    (match X.compare x y with
     | LT -> bal (remove x l0) y d r
     | EQ -> merge l0 r
     | GT -> bal l0 y d (remove x r))

  (** val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree **)

  let rec join l0 = match l0 with
  | Leaf -> add
  | Node (ll, lx, ld, lr, lh) ->
    (fun x d ->
      let rec join_aux r = match r with
      | Leaf -> add x d l0
      | Node (rl, rx, rd, rr, rh) ->
        if I.gt_le_dec lh (I.add rh I._2)
        then bal ll lx ld (join lr x d r)
        else if I.gt_le_dec rh (I.add lh I._2)
             then bal (join_aux rl) rx rd rr
             else create l0 x d r
      in join_aux)

  type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                       t_right : 'elt tree }

  (** val t_left : 'a1 triple -> 'a1 tree **)

  let t_left t0 =
    t0.t_left

  (** val t_opt : 'a1 triple -> 'a1 option **)

  let t_opt t0 =
    t0.t_opt

  (** val t_right : 'a1 triple -> 'a1 tree **)

  let t_right t0 =
    t0.t_right

  (** val split : X.t -> 'a1 tree -> 'a1 triple **)

  let rec split x = function
  | Leaf -> { t_left = Leaf; t_opt = None; t_right = Leaf }
  | Node (l0, y, d, r, _) ->
    (match X.compare x y with
     | LT ->
       let { t_left = ll; t_opt = o; t_right = rl } = split x l0 in
       { t_left = ll; t_opt = o; t_right = (join rl y d r) }
     | EQ -> { t_left = l0; t_opt = (Some d); t_right = r }
     | GT ->
       let { t_left = rl; t_opt = o; t_right = rr } = split x r in
       { t_left = (join l0 y d rl); t_opt = o; t_right = rr })

  (** val concat : 'a1 tree -> 'a1 tree -> 'a1 tree **)

  let concat m1 m2 =
    match m1 with
    | Leaf -> m2
    | Node (_, _, _, _, _) ->
      (match m2 with
       | Leaf -> m1
       | Node (l2, x2, d2, r2, _) ->
         let (m2', xd) = remove_min l2 x2 d2 r2 in
         join m1 (fst xd) (snd xd) m2')

  (** val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list **)

  let rec elements_aux acc = function
  | Leaf -> acc
  | Node (l0, x, d, r, _) -> elements_aux ((x, d) :: (elements_aux acc r)) l0

  (** val elements : 'a1 tree -> (key * 'a1) list **)

  let elements m =
    elements_aux [] m

  (** val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2 **)

  let rec fold f m a =
    match m with
    | Leaf -> a
    | Node (l0, x, d, r, _) -> fold f r (f x d (fold f l0 a))

  type 'elt enumeration =
  | End
  | More of key * 'elt * 'elt tree * 'elt enumeration

  (** val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2 **)

  let rec enumeration_rect f f0 = function
  | End -> f
  | More (k, e0, t0, e1) -> f0 k e0 t0 e1 (enumeration_rect f f0 e1)

  (** val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2 **)

  let rec enumeration_rec f f0 = function
  | End -> f
  | More (k, e0, t0, e1) -> f0 k e0 t0 e1 (enumeration_rec f f0 e1)

  (** val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration **)

  let rec cons m e =
    match m with
    | Leaf -> e
    | Node (l0, x, d, r, _) -> cons l0 (More (x, d, r, e))

  (** val equal_more :
      ('a1 -> 'a1 -> bool) -> X.t -> 'a1 -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool **)

  let equal_more cmp0 x1 d1 cont0 = function
  | End -> false
  | More (x2, d2, r2, e3) ->
    (match X.compare x1 x2 with
     | EQ -> if cmp0 d1 d2 then cont0 (cons r2 e3) else false
     | _ -> false)

  (** val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool **)

  let rec equal_cont cmp0 m1 cont0 e2 =
    match m1 with
    | Leaf -> cont0 e2
    | Node (l1, x1, d1, r1, _) ->
      equal_cont cmp0 l1 (equal_more cmp0 x1 d1 (equal_cont cmp0 r1 cont0)) e2

  (** val equal_end : 'a1 enumeration -> bool **)

  let equal_end = function
  | End -> true
  | More (_, _, _, _) -> false

  (** val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool **)

  let equal cmp0 m1 m2 =
    equal_cont cmp0 m1 equal_end (cons m2 End)

  (** val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree **)

  let rec map f = function
  | Leaf -> Leaf
  | Node (l0, x, d, r, h) -> Node ((map f l0), x, (f d), (map f r), h)

  (** val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree **)

  let rec mapi f = function
  | Leaf -> Leaf
  | Node (l0, x, d, r, h) -> Node ((mapi f l0), x, (f x d), (mapi f r), h)

  (** val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree **)

  let rec map_option f = function
  | Leaf -> Leaf
  | Node (l0, x, d, r, _) ->
    (match f x d with
     | Some d' -> join (map_option f l0) x d' (map_option f r)
     | None -> concat (map_option f l0) (map_option f r))

  (** val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree **)

  let rec map2_opt f mapl mapr m1 m2 =
    match m1 with
    | Leaf -> mapr m2
    | Node (l1, x1, d1, r1, _) ->
      (match m2 with
       | Leaf -> mapl m1
       | Node (_, _, _, _, _) ->
         let { t_left = l2'; t_opt = o2; t_right = r2' } = split x1 m2 in
         (match f x1 d1 o2 with
          | Some e ->
            join (map2_opt f mapl mapr l1 l2') x1 e
              (map2_opt f mapl mapr r1 r2')
          | None ->
            concat (map2_opt f mapl mapr l1 l2') (map2_opt f mapl mapr r1 r2')))

  (** val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree **)

  let map2 f =
    map2_opt (fun _ d o -> f (Some d) o)
      (map_option (fun _ d -> f (Some d) None))
      (map_option (fun _ d' -> f None (Some d')))

  module Proofs =
   struct
    module MX = OrderedTypeFacts(X)

    module PX = KeyOrderedType(X)

    module L = Raw(X)

    (** val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2 **)

    let fold' f s =
      L.fold f (elements s)

    (** val flatten_e : 'a1 enumeration -> (key * 'a1) list **)

    let rec flatten_e = function
    | End -> []
    | More (x, e0, t0, r) -> (x, e0) :: (app (elements t0) (flatten_e r))
   end
 end

module IntMake =
 functor (I:Int) ->
 functor (X:OrderedType) ->
 struct
  module E = X

  module Raw = Coq_Raw(I)(X)

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  (** val this : 'a1 bst -> 'a1 Raw.tree **)

  let this b =
    b

  type 'elt t = 'elt bst

  type key = E.t

  (** val empty : 'a1 t **)

  let empty =
    Raw.empty

  (** val is_empty : 'a1 t -> bool **)

  let is_empty =
    Raw.is_empty

  (** val add : key -> 'a1 -> 'a1 t -> 'a1 t **)

  let add =
    Raw.add

  (** val remove : key -> 'a1 t -> 'a1 t **)

  let remove =
    Raw.remove

  (** val mem : key -> 'a1 t -> bool **)

  let mem =
    Raw.mem

  (** val find : key -> 'a1 t -> 'a1 option **)

  let find =
    Raw.find

  (** val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t **)

  let map =
    Raw.map

  (** val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t **)

  let mapi =
    Raw.mapi

  (** val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t **)

  let map2 =
    Raw.map2

  (** val elements : 'a1 t -> (key * 'a1) list **)

  let elements =
    Raw.elements

  (** val cardinal : 'a1 t -> nat **)

  let cardinal =
    Raw.cardinal

  (** val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2 **)

  let fold =
    Raw.fold

  (** val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool **)

  let equal =
    Raw.equal
 end

module Make =
 functor (X:OrderedType) ->
 IntMake(Z_as_Int)(X)

module PairOrderedType =
 functor (O1:OrderedType) ->
 functor (O2:OrderedType) ->
 struct
  module MO1 = OrderedTypeFacts(O1)

  module MO2 = OrderedTypeFacts(O2)

  type t = O1.t * O2.t

  (** val compare : t -> t -> (O1.t * O2.t) compare2 **)

  let compare x y =
    let (t0, t1) = x in
    let (t2, t3) = y in
    let c = O1.compare t0 t2 in
    (match c with
     | LT -> LT
     | EQ ->
       let c0 = O2.compare t1 t3 in
       (match c0 with
        | LT -> LT
        | EQ -> EQ
        | GT -> GT)
     | GT -> GT)

  (** val eq_dec : t -> t -> bool **)

  let eq_dec x y =
    match compare x y with
    | EQ -> true
    | _ -> false
 end

module String_as_OT =
 struct
  type t = string

  (** val cmp : string -> string -> comparison **)

  let cmp =
    compare1

  (** val compare : string -> string -> string compare2 **)

  let compare a b =
    match cmp a b with
    | Eq -> EQ
    | Lt -> LT
    | Gt -> GT

  (** val eq_dec : string -> string -> bool **)

  let eq_dec =
    (=)
 end

module SM = Make(String_as_OT)

module KeyOT = PairOrderedType(String_as_OT)(String_as_OT)

module PM = Make(KeyOT)

type coord_impl = { ci_credentials : coord_credential list;
                    ci_edges : (string * string) list;
                    ci_grants : grant list; ci_grant_map : grant SM.t;
                    ci_grant_count : nat; ci_revoked : string list;
                    ci_revoked_map : unit SM.t; ci_log : string list;
                    ci_res : coord_reservation SM.t;
                    ci_charges : (Big_int_Z.big_int * Big_int_Z.big_int) SM.t;
                    ci_deps : string list SM.t;
                    ci_receipts : coord_receipt list;
                    ci_receipt_map : coord_receipt PM.t }

(** val res_of :
    coord_reservation SM.t -> string list -> coord_reservation list **)

let rec res_of m = function
| [] -> []
| id :: rest ->
  (match SM.find id m with
   | Some r -> r :: (res_of m rest)
   | None -> res_of m rest)

(** val impl_abs : coord_impl -> coord_state **)

let impl_abs i =
  { coord_credentials = i.ci_credentials; coord_edges = i.ci_edges;
    coord_grants = i.ci_grants; coord_revoked = i.ci_revoked;
    coord_reservations = (res_of i.ci_res i.ci_log); coord_receipts =
    i.ci_receipts }

(** val charge_of :
    string -> (Big_int_Z.big_int * Big_int_Z.big_int) SM.t ->
    Big_int_Z.big_int * Big_int_Z.big_int **)

let charge_of x c =
  match SM.find x c with
  | Some v -> v
  | None -> (Big_int_Z.zero_big_int, Big_int_Z.zero_big_int)

(** val deps_of : string -> string list SM.t -> string list **)

let deps_of x d =
  match SM.find x d with
  | Some l0 -> l0
  | None -> []

(** val impl_load_chain : nat -> grant SM.t -> string -> grant list option **)

let rec impl_load_chain fuel m id =
  match fuel with
  | O -> None
  | S n0 ->
    (match SM.find id m with
     | Some g ->
       (match g.parent_id with
        | Some pid ->
          (match impl_load_chain n0 m pid with
           | Some rest -> Some (g :: rest)
           | None -> None)
        | None -> Some (g :: []))
     | None -> None)

(** val impl_chain : coord_impl -> string -> grant list option **)

let impl_chain i id =
  impl_load_chain (S i.ci_grant_count) i.ci_grant_map id

(** val impl_check_chain :
    Big_int_Z.big_int -> unit SM.t -> grant list -> bool **)

let rec impl_check_chain now rv = function
| [] -> false
| g :: rest ->
  (&&)
    ((&&) ((&&) (liveb now g) (negb (SM.mem g.grant_id rv)))
      (negb (memberb g.grant_id (map (fun g0 -> g0.grant_id) rest))))
    (match rest with
     | [] -> root_ok g
     | parent :: _ ->
       (&&) (check_edge parent g) (impl_check_chain now rv rest))

(** val impl_eligible :
    Big_int_Z.big_int -> unit SM.t -> string -> string -> string -> string ->
    grant list -> bool **)

let impl_eligible now rv principal audience scope resource chain = match chain with
| [] -> false
| leaf :: _ ->
  (&&)
    ((&&)
      ((&&) ((&&) (impl_check_chain now rv chain) ((=) principal leaf.actor))
        (memberb audience leaf.audiences))
      (memberb scope leaf.scopes))
    (memberb resource leaf.resources)

(** val impl_exchange_gate :
    Big_int_Z.big_int -> string -> string -> string -> grant -> grant list ->
    coord_impl -> bool **)

let impl_exchange_gate now entropy principal target parent chain i =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (negb ((=) entropy ""))
            (negb (SM.mem entropy i.ci_grant_map)))
          (coord_known target i.ci_credentials))
        (coord_edge_allowed principal target i.ci_edges))
      (impl_check_chain now i.ci_revoked_map chain))
    ((=) principal parent.actor)

(** val impl_fits :
    grant list -> Big_int_Z.big_int ->
    (Big_int_Z.big_int * Big_int_Z.big_int) SM.t -> bool **)

let impl_fits chain amount c =
  forallb (fun g ->
    (&&) (Z.leb (Z.add amount (fst (charge_of g.grant_id c))) g.budget_limit)
      (Z.leb (Z.add Big_int_Z.unit_big_int (snd (charge_of g.grant_id c)))
        g.uses_limit))
    chain

(** val charges_add :
    grant list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    (Big_int_Z.big_int * Big_int_Z.big_int) SM.t ->
    (Big_int_Z.big_int * Big_int_Z.big_int) SM.t **)

let rec charges_add chain db du c =
  match chain with
  | [] -> c
  | g :: rest ->
    charges_add rest db du
      (SM.add g.grant_id ((Z.add (fst (charge_of g.grant_id c)) db),
        (Z.add (snd (charge_of g.grant_id c)) du)) c)

(** val deps_add :
    grant list -> string -> string list SM.t -> string list SM.t **)

let rec deps_add chain id d =
  match chain with
  | [] -> d
  | g :: rest ->
    deps_add rest id (SM.add g.grant_id (id :: (deps_of g.grant_id d)) d)

(** val impl_release_one :
    string -> (coord_reservation
    SM.t * (Big_int_Z.big_int * Big_int_Z.big_int) SM.t) -> coord_reservation
    SM.t * (Big_int_Z.big_int * Big_int_Z.big_int) SM.t **)

let impl_release_one id rc = match rc with
| (res, charges) ->
  (match SM.find id res with
   | Some r ->
     if coord_pending r
     then ((SM.add id (coord_set_phase Released r) res),
            (charges_add r.reservation_chain (Z.opp r.reservation_amount)
              (Big_int_Z.minus_big_int Big_int_Z.unit_big_int) charges))
     else rc
   | None -> rc)

(** val impl_release_dependent :
    string -> (coord_reservation
    SM.t * (Big_int_Z.big_int * Big_int_Z.big_int) SM.t) -> string ->
    coord_reservation SM.t * (Big_int_Z.big_int * Big_int_Z.big_int) SM.t **)

let impl_release_dependent token rc id =
  match SM.find id (fst rc) with
  | Some r ->
    if memberb token (map (fun g -> g.grant_id) r.reservation_chain)
    then impl_release_one id rc
    else rc
  | None -> rc

(** val impl_with_grant : coord_impl -> grant -> coord_impl **)

let impl_with_grant i g =
  { ci_credentials = i.ci_credentials; ci_edges = i.ci_edges; ci_grants =
    (g :: i.ci_grants); ci_grant_map = (SM.add g.grant_id g i.ci_grant_map);
    ci_grant_count = (S i.ci_grant_count); ci_revoked = i.ci_revoked;
    ci_revoked_map = i.ci_revoked_map; ci_log = i.ci_log; ci_res = i.ci_res;
    ci_charges = i.ci_charges; ci_deps = i.ci_deps; ci_receipts =
    i.ci_receipts; ci_receipt_map = i.ci_receipt_map }

(** val impl_with_reservation :
    coord_impl -> coord_reservation -> coord_impl **)

let impl_with_reservation i r =
  { ci_credentials = i.ci_credentials; ci_edges = i.ci_edges; ci_grants =
    i.ci_grants; ci_grant_map = i.ci_grant_map; ci_grant_count =
    i.ci_grant_count; ci_revoked = i.ci_revoked; ci_revoked_map =
    i.ci_revoked_map; ci_log = (r.reservation_id :: i.ci_log); ci_res =
    (SM.add r.reservation_id r i.ci_res); ci_charges =
    (charges_add r.reservation_chain r.reservation_amount
      Big_int_Z.unit_big_int i.ci_charges);
    ci_deps = (deps_add r.reservation_chain r.reservation_id i.ci_deps);
    ci_receipts = i.ci_receipts; ci_receipt_map = i.ci_receipt_map }

(** val impl_with_res :
    coord_impl -> (coord_reservation
    SM.t * (Big_int_Z.big_int * Big_int_Z.big_int) SM.t) -> coord_impl **)

let impl_with_res i rc =
  { ci_credentials = i.ci_credentials; ci_edges = i.ci_edges; ci_grants =
    i.ci_grants; ci_grant_map = i.ci_grant_map; ci_grant_count =
    i.ci_grant_count; ci_revoked = i.ci_revoked; ci_revoked_map =
    i.ci_revoked_map; ci_log = i.ci_log; ci_res = (fst rc); ci_charges =
    (snd rc); ci_deps = i.ci_deps; ci_receipts = i.ci_receipts;
    ci_receipt_map = i.ci_receipt_map }

(** val impl_with_revoked : coord_impl -> string -> coord_impl **)

let impl_with_revoked i token =
  if SM.mem token i.ci_revoked_map
  then i
  else { ci_credentials = i.ci_credentials; ci_edges = i.ci_edges;
         ci_grants = i.ci_grants; ci_grant_map = i.ci_grant_map;
         ci_grant_count = i.ci_grant_count; ci_revoked =
         (token :: i.ci_revoked); ci_revoked_map =
         (SM.add token () i.ci_revoked_map); ci_log = i.ci_log; ci_res =
         i.ci_res; ci_charges = i.ci_charges; ci_deps = i.ci_deps;
         ci_receipts = i.ci_receipts; ci_receipt_map = i.ci_receipt_map }

(** val impl_with_receipt : coord_impl -> coord_receipt -> coord_impl **)

let impl_with_receipt i r =
  { ci_credentials = i.ci_credentials; ci_edges = i.ci_edges; ci_grants =
    i.ci_grants; ci_grant_map = i.ci_grant_map; ci_grant_count =
    i.ci_grant_count; ci_revoked = i.ci_revoked; ci_revoked_map =
    i.ci_revoked_map; ci_log = i.ci_log; ci_res = i.ci_res; ci_charges =
    i.ci_charges; ci_deps = i.ci_deps; ci_receipts = (r :: i.ci_receipts);
    ci_receipt_map =
    (PM.add (r.receipt_principal, r.receipt_key) r i.ci_receipt_map) }

(** val impl_step :
    Big_int_Z.big_int -> string -> string -> coord_command -> coord_impl ->
    coord_impl * coord_response **)

let impl_step now entropy principal cmd i =
  match cmd with
  | CmdExchange (token, target, wa, ws0, wr, exp, depth, budget, uses) ->
    (match SM.find token i.ci_grant_map with
     | Some parent ->
       (match impl_chain i token with
        | Some chain ->
          let child = { grant_id = entropy; parent_id = (Some token);
            subject = parent.subject; tenant = parent.tenant; grantor =
            principal; actor = target; scopes = ws0; resources = wr;
            audiences = wa; issued_at = now; expires_at = exp;
            remaining_depth = depth; budget_limit = budget; uses_limit =
            uses }
          in
          if impl_exchange_gate now entropy principal target parent chain i
          then if (&&) (subsetb wa parent.audiences)
                    (subsetb wr parent.resources)
               then if child_ok now principal parent child
                    then ((impl_with_grant i child), { response_ok = true;
                           response_status = "issued"; response_reservation =
                           ""; response_receipt = ""; response_token =
                           entropy; response_expires = (Z.sub exp now) })
                    else (i, (coord_error "invalid_grant"))
               else (i, (coord_error "invalid_target"))
          else (i, (coord_error "invalid_grant"))
        | None -> (i, (coord_error "invalid_grant")))
     | None -> (i, (coord_error "invalid_grant")))
  | CmdReserve (token, audience, scope, resource, amount) ->
    (match impl_chain i token with
     | Some chain ->
       if (&&)
            ((&&)
              ((&&) (negb ((=) entropy "")) (negb (SM.mem entropy i.ci_res)))
              (Z.leb Big_int_Z.zero_big_int amount))
            (impl_eligible now i.ci_revoked_map principal audience scope
              resource chain)
       then if impl_fits chain amount i.ci_charges
            then ((impl_with_reservation i { reservation_id = entropy;
                    reservation_owner = principal; reservation_token = token;
                    reservation_chain = chain; reservation_audience =
                    audience; reservation_scope = scope;
                    reservation_resource = resource; reservation_amount =
                    amount; reservation_phase = Pending }),
                   (coord_success "pending" entropy))
            else (i, (coord_error "quota_or_state_conflict"))
       else (i, (coord_error "invalid_grant"))
     | None -> (i, (coord_error "invalid_grant")))
  | CmdCommit id ->
    (match SM.find id i.ci_res with
     | Some r ->
       if (=) principal r.reservation_owner
       then (match r.reservation_phase with
             | Pending ->
               (match impl_chain i r.reservation_token with
                | Some chain ->
                  if impl_eligible now i.ci_revoked_map principal
                       r.reservation_audience r.reservation_scope
                       r.reservation_resource chain
                  then ((impl_with_res i
                          ((SM.add id (coord_set_phase Committed r) i.ci_res),
                          i.ci_charges)),
                         (coord_success "committed" id))
                  else (i, (coord_error "invalid_grant"))
                | None -> (i, (coord_error "invalid_grant")))
             | Committed -> (i, (coord_success "committed" id))
             | Released -> (i, (coord_error "already_released")))
       else (i, (coord_error "invalid_reservation"))
     | None -> (i, (coord_error "invalid_reservation")))
  | CmdRelease id ->
    (match SM.find id i.ci_res with
     | Some r ->
       if (=) principal r.reservation_owner
       then (match r.reservation_phase with
             | Pending ->
               ((impl_with_res i
                  (impl_release_one id (i.ci_res, i.ci_charges))),
                 (coord_success "released" id))
             | Committed -> (i, (coord_error "already_committed"))
             | Released -> (i, (coord_success "released" id)))
       else (i, (coord_error "invalid_reservation"))
     | None -> (i, (coord_error "invalid_reservation")))
  | CmdRevoke token ->
    (match SM.find token i.ci_grant_map with
     | Some g ->
       if coord_may_revoke principal g
       then ((impl_with_revoked
               (impl_with_res i
                 (fold_left (impl_release_dependent token)
                   (deps_of token i.ci_deps) (i.ci_res, i.ci_charges)))
               token),
              (coord_success "revoked" ""))
       else (i, (coord_error "invalid_grant"))
     | None -> (i, (coord_error "invalid_grant")))
  | CmdStatus id ->
    (match SM.find id i.ci_res with
     | Some r ->
       if (=) principal r.reservation_owner
       then (i,
              (coord_success
                (match r.reservation_phase with
                 | Pending -> "pending"
                 | Committed -> "committed"
                 | Released -> "released")
                id))
       else (i, (coord_error "invalid_reservation"))
     | None -> (i, (coord_error "invalid_reservation")))

(** val impl_apply :
    Big_int_Z.big_int -> string -> string -> string -> coord_command ->
    coord_impl -> coord_impl * coord_response **)

let impl_apply now entropy credential request_id cmd i =
  match coord_authenticate credential i.ci_credentials with
  | Some principal ->
    if (=) request_id ""
    then (i, (coord_error "invalid_request"))
    else (match PM.find (principal, request_id) i.ci_receipt_map with
          | Some r ->
            if coord_command_eq_dec cmd r.receipt_command
            then (i, r.receipt_response)
            else (i, (coord_error "idempotency_conflict"))
          | None ->
            let (candidate, answer) = impl_step now entropy principal cmd i in
            if answer.response_ok
            then ((impl_with_receipt candidate { receipt_principal =
                    principal; receipt_key = request_id; receipt_command =
                    cmd; receipt_response = answer }),
                   answer)
            else (i, answer))
  | None -> (i, (coord_error "invalid_client"))

(** val impl_init : coord_state -> coord_impl **)

let impl_init s =
  { ci_credentials = s.coord_credentials; ci_edges = s.coord_edges;
    ci_grants = s.coord_grants; ci_grant_map =
    (fold_right (fun g m -> SM.add g.grant_id g m) SM.empty s.coord_grants);
    ci_grant_count = (length s.coord_grants); ci_revoked = [];
    ci_revoked_map = SM.empty; ci_log = []; ci_res = SM.empty; ci_charges =
    SM.empty; ci_deps = SM.empty; ci_receipts = []; ci_receipt_map =
    PM.empty }

type ty =
| TUnit
| TBool
| TInt
| TStr
| TProd of ty * ty
| TSum of ty * ty
| TList of ty

type value =
| VUnit
| VBool of bool
| VInt of Big_int_Z.big_int
| VStr of string
| VPair of value * value
| VInl of value
| VInr of value
| VNil
| VCons of value * value

(** val lookup : (string * 'a1) list -> string -> 'a1 option **)

let rec lookup l0 x =
  match l0 with
  | [] -> None
  | p :: l' -> let (y, a) = p in if (=) x y then Some a else lookup l' x

(** val in_range : nat -> nat -> nat -> bool **)

let in_range lo hi n0 =
  (&&) (Nat.leb lo n0) (Nat.leb n0 hi)

(** val cont : char -> bool **)

let cont c =
  in_range (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S
    O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (nat_of_ascii c)

(** val utf8_bytes : char list -> bool **)

let rec utf8_bytes = function
| [] -> true
| c :: r ->
  let b = nat_of_ascii c in
  if Nat.ltb b (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
       O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then utf8_bytes r
  else if in_range (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S
            O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            b
       then (match r with
             | [] -> false
             | c1 :: r' -> (&&) (cont c1) (utf8_bytes r'))
       else if in_range (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S
                 O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                 b
            then (match r with
                  | [] -> false
                  | c1 :: l1 ->
                    (match l1 with
                     | [] -> false
                     | c2 :: r' ->
                       let n1 = nat_of_ascii c1 in
                       (&&)
                         ((&&)
                           (if Nat.eqb b (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                 (S (S
                                 O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                            then in_range (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S
                                   O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                                   (S (S (S (S (S (S (S (S (S
                                   O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                   n1
                            else if Nat.eqb b (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S (S (S (S (S (S (S (S
                                      (S (S (S (S (S (S
                                      O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                 then in_range (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S
                                        O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S (S (S (S (S (S (S (S (S (S
                                        (S (S (S
                                        O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                        n1
                                 else cont c1)
                           (cont c2))
                         (utf8_bytes r')))
            else if in_range (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S
                      O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                      (S (S (S (S (S (S (S (S (S (S
                      O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      b
                 then (match r with
                       | [] -> false
                       | c1 :: l1 ->
                         (match l1 with
                          | [] -> false
                          | c2 :: l2 ->
                            (match l2 with
                             | [] -> false
                             | c3 :: r' ->
                               let n1 = nat_of_ascii c1 in
                               (&&)
                                 ((&&)
                                   ((&&)
                                     (if Nat.eqb b (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           (S (S (S (S (S (S (S (S (S (S (S
                                           O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                      then in_range (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S
                                             O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S (S (S (S (S (S (S (S
                                             (S (S (S (S
                                             O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                             n1
                                      else if Nat.eqb b (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S (S (S (S
                                                (S (S (S (S (S (S (S
                                                O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                           then in_range (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S
                                                  O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S (S
                                                  (S (S (S (S (S (S (S (S
                                                  O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                  n1
                                           else cont c1)
                                     (cont c2))
                                   (cont c3))
                                 (utf8_bytes r'))))
                 else false

(** val utf8_valid : string -> bool **)

let utf8_valid s =
  utf8_bytes ((fun s -> List.init (String.length s) (fun i -> s.[i])) s)

(** val dbl_add : nat list -> nat -> nat list **)

let rec dbl_add ds carry =
  match ds with
  | [] -> if Nat.eqb carry O then [] else carry :: []
  | d :: ds' ->
    let x = add (add d d) carry in
    if Nat.leb (S (S (S (S (S (S (S (S (S (S O)))))))))) x
    then (sub x (S (S (S (S (S (S (S (S (S (S O))))))))))) :: (dbl_add ds' (S
                                                                O))
    else x :: (dbl_add ds' O)

(** val pos_digits : Big_int_Z.big_int -> nat list **)

let rec pos_digits p =
  (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
    (fun p' -> dbl_add (pos_digits p') (S O))
    (fun p' -> dbl_add (pos_digits p') O)
    (fun _ -> (S O) :: [])
    p

(** val digit_char : nat -> char **)

let digit_char = function
| O -> '0'
| S n0 ->
  (match n0 with
   | O -> '1'
   | S n1 ->
     (match n1 with
      | O -> '2'
      | S n2 ->
        (match n2 with
         | O -> '3'
         | S n3 ->
           (match n3 with
            | O -> '4'
            | S n4 ->
              (match n4 with
               | O -> '5'
               | S n5 ->
                 (match n5 with
                  | O -> '6'
                  | S n6 ->
                    (match n6 with
                     | O -> '7'
                     | S n7 -> (match n7 with
                                | O -> '8'
                                | S _ -> '9'))))))))

(** val digits_str : nat list -> string **)

let digits_str ds =
  fold_left (fun acc d ->
    (* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ((digit_char d), acc)) ds ""

(** val z_1 : Big_int_Z.big_int **)

let z_1 =
  Big_int_Z.unit_big_int

(** val z_2 : Big_int_Z.big_int **)

let z_2 =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val z_3 : Big_int_Z.big_int **)

let z_3 =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val z_4 : Big_int_Z.big_int **)

let z_4 =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val z_5 : Big_int_Z.big_int **)

let z_5 =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val z_6 : Big_int_Z.big_int **)

let z_6 =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val z_7 : Big_int_Z.big_int **)

let z_7 =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val z_8 : Big_int_Z.big_int **)

let z_8 =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val z_ten : Big_int_Z.big_int **)

let z_ten =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val digit_char_z : Big_int_Z.big_int -> char **)

let digit_char_z d =
  if Z.eqb d Big_int_Z.zero_big_int
  then '0'
  else if Z.eqb d z_1
       then '1'
       else if Z.eqb d z_2
            then '2'
            else if Z.eqb d z_3
                 then '3'
                 else if Z.eqb d z_4
                      then '4'
                      else if Z.eqb d z_5
                           then '5'
                           else if Z.eqb d z_6
                                then '6'
                                else if Z.eqb d z_7
                                     then '7'
                                     else if Z.eqb d z_8 then '8' else '9'

(** val dec_digits : nat -> Big_int_Z.big_int -> char list -> char list **)

let rec dec_digits fuel n0 acc =
  match fuel with
  | O -> acc
  | S f ->
    let qr = Z.div_eucl n0 z_ten in
    let acc' = (digit_char_z (snd qr)) :: acc in
    if Z.ltb n0 z_ten then acc' else dec_digits f (fst qr) acc'

(** val dec_bound : Big_int_Z.big_int **)

let dec_bound =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val show_pos : Big_int_Z.big_int -> string **)

let show_pos p =
  if Z.ltb p dec_bound
  then (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
         (dec_digits (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
           O))))))))))))))))))) p [])
  else digits_str (pos_digits p)

(** val show_int : Big_int_Z.big_int -> string **)

let show_int z0 =
  (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
    (fun _ -> "0")
    (fun p -> show_pos p)
    (fun p ->
    (* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ('-', (show_pos p)))
    z0

(** val ceq : char -> char -> bool **)

let ceq a b =
  (=) ((fun x -> x) a) ((fun x -> x) b)

(** val str_rewrite : (char -> string option) -> string -> string **)

let str_rewrite f s =
  (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    (flat_map (fun c ->
      match f c with
      | Some t0 -> (fun s -> List.init (String.length s) (fun i -> s.[i])) t0
      | None -> c :: [])
      ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val letter_bits :
    bool -> bool -> bool -> bool -> bool -> bool -> bool -> bool **)

let letter_bits b0 b1 b2 b3 b4 b6 b7 =
  (&&) ((&&) ((&&) (negb b7) b6) ((||) ((||) ((||) ((||) b0 b1) b2) b3) b4))
    (negb ((&&) ((&&) b4 b3) ((||) b2 ((&&) b1 b0))))

(** val low_char : char -> string option **)

let low_char c =
  (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
    (fun b0 b1 b2 b3 b4 b5 b6 b7 ->
    if (&&) (letter_bits b0 b1 b2 b3 b4 b6 b7) (negb b5)
    then Some
           ((* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

           (((* If this appears, you're using Ascii internals. Please don't *)
 (fun (b0,b1,b2,b3,b4,b5,b6,b7) ->
  let f b i = if b then 1 lsl i else 0 in
  Char.chr (f b0 0 + f b1 1 + f b2 2 + f b3 3 + f b4 4 + f b5 5 + f b6 6 + f b7 7))
           (b0, b1, b2, b3, b4, true, b6, b7)), ""))
    else None)
    c

(** val lower : string -> string **)

let lower s =
  str_rewrite low_char s

(** val l : string -> char list **)

let l =
  (fun s -> List.init (String.length s) (fun i -> s.[i]))

(** val digit_of_ref : char -> nat option **)

let digit_of_ref c =
  let n0 = nat_of_ascii c in
  if (&&)
       (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) n0)
       (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then Some
         (sub n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
           (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
           (S (S (S (S (S (S
           O)))))))))))))))))))))))))))))))))))))))))))))))))
  else None

(** val digit_of : char -> nat option **)

let digit_of =
  digit_of_ref

(** val take_digits : char list -> nat list * char list **)

let rec take_digits l0 = match l0 with
| [] -> ([], [])
| c :: r ->
  (match digit_of c with
   | Some d -> let (ds, rest) = take_digits r in ((d :: ds), rest)
   | None -> ([], l0))

(** val big_val : nat list -> Big_int_Z.big_int **)

let big_val bs =
  fold_left (fun a d ->
    Z.add
      (Z.mul (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) a)
      (Z.of_nat d))
    bs Big_int_Z.zero_big_int

(** val canon_bs : nat list -> bool **)

let canon_bs = function
| [] -> false
| n0 :: l0 ->
  (match n0 with
   | O -> (match l0 with
           | [] -> true
           | _ :: _ -> false)
   | S _ -> true)

(** val dec_nat : char list -> (Big_int_Z.big_int * char list) option **)

let dec_nat l0 =
  let (bs, rest) = take_digits l0 in
  if canon_bs bs then Some ((big_val bs), rest) else None

(** val dec_int : char list -> (Big_int_Z.big_int * char list) option **)

let dec_int l0 = match l0 with
| [] -> None
| c :: r ->
  if ceq c '-'
  then (match dec_nat r with
        | Some p ->
          let (z0, rest) = p in
          if Z.eqb z0 Big_int_Z.zero_big_int
          then None
          else Some ((Z.opp z0), rest)
        | None -> None)
  else dec_nat l0

(** val dec_val : ty -> char list -> (value * char list) option **)

let dec_val t0 l0 =
  match t0 with
  | TBool ->
    (match l0 with
     | [] -> None
     | c :: r ->
       if ceq c 't'
       then Some ((VBool true), r)
       else if ceq c 'f' then Some ((VBool false), r) else None)
  | TInt ->
    (match dec_int l0 with
     | Some p -> let (z0, rest) = p in Some ((VInt z0), rest)
     | None -> None)
  | TStr ->
    (match dec_nat l0 with
     | Some p ->
       let (n0, l1) = p in
       (match l1 with
        | [] -> None
        | c :: rest ->
          if ceq c ':'
          then let k = Z.to_nat n0 in
               if Nat.leb k (length rest)
               then Some ((VStr
                      ((fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
                        (firstn k rest))),
                      (skipn k rest))
               else None
          else None)
     | None -> None)
  | _ -> None

(** val dec_fields : ty list -> char list -> value list option **)

let rec dec_fields ts l0 =
  match ts with
  | [] -> (match l0 with
           | [] -> Some []
           | _ :: _ -> None)
  | t0 :: ts' ->
    (match l0 with
     | [] -> None
     | c :: r ->
       if ceq c ' '
       then (match dec_val t0 r with
             | Some p ->
               let (v, rest) = p in
               (match dec_fields ts' rest with
                | Some vs -> Some (v :: vs)
                | None -> None)
             | None -> None)
       else None)

(** val take_name : char list -> char list * char list **)

let rec take_name l0 = match l0 with
| [] -> ([], [])
| c :: r ->
  if ceq c ' '
  then ([], l0)
  else let (n0, rest) = take_name r in ((c :: n0), rest)

(** val decode :
    (string * ty list) list -> string -> (string * value list) option **)

let decode schemas s =
  let (n0, rest) = take_name (l s) in
  let name =
    (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
      n0
  in
  (match lookup schemas name with
   | Some ts ->
     (match dec_fields ts rest with
      | Some vs -> Some (name, vs)
      | None -> None)
   | None -> None)

(** val int_chars : Big_int_Z.big_int -> char list **)

let int_chars z0 =
  (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
    (fun _ -> '0' :: [])
    (fun p -> rev (map digit_char (pos_digits p)))
    (fun p -> '-' :: (rev (map digit_char (pos_digits p))))
    z0

type json =
| JNull
| JBool of bool
| JNum of Big_int_Z.big_int option
| JStr of string
| JArr of json list
| JObj of (string * json) list

(** val is_ws : char -> bool **)

let is_ws c =
  (||)
    ((||)
      ((||) (ceq c ' ')
        (ceq c (ascii_of_nat (S (S (S (S (S (S (S (S (S O))))))))))))
      (ceq c (ascii_of_nat (S (S (S (S (S (S (S (S (S (S O)))))))))))))
    (ceq c
      (ascii_of_nat (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))

(** val ws : char list -> char list **)

let rec ws l0 = match l0 with
| [] -> []
| c :: r -> if is_ws c then ws r else l0

(** val code : char -> Big_int_Z.big_int **)

let code c =
  Z.of_nat (nat_of_ascii c)

(** val hexv : char -> Big_int_Z.big_int option **)

let hexv c =
  let n0 = code c in
  if (&&)
       (Z.leb (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))) n0)
       (Z.leb n0
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))))
  then Some
         (Z.sub n0 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int))))))
  else if (&&)
            (Z.leb
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int)))))) n0)
            (Z.leb n0 (Big_int_Z.mult_int_big_int 2
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int)))))))
       then Some
              (Z.sub n0
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
       else if (&&)
                 (Z.leb
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
                   n0)
                 (Z.leb n0 (Big_int_Z.mult_int_big_int 2
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
            then Some
                   (Z.sub n0
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int))))))
            else None

(** val hex4 : char -> char -> char -> char -> Big_int_Z.big_int option **)

let hex4 a b c d =
  match hexv a with
  | Some w ->
    (match hexv b with
     | Some x ->
       (match hexv c with
        | Some y ->
          (match hexv d with
           | Some z0 ->
             Some
               (Z.add
                 (Z.add
                   (Z.add
                     (Z.mul (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))))))))) w)
                     (Z.mul (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))))) x))
                   (Z.mul (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
                     y))
                 z0)
           | None -> None)
        | None -> None)
     | None -> None)
  | None -> None

(** val byte0 : Big_int_Z.big_int -> char **)

let byte0 z0 =
  ascii_of_nat (Z.to_nat z0)

(** val utf8_of : Big_int_Z.big_int -> char list **)

let utf8_of cp =
  if Z.ltb cp (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
  then (byte0 cp) :: []
  else if Z.ltb cp (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            Big_int_Z.unit_big_int)))))))))))
       then (byte0
              (Z.add (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int)))))))
                (Z.div cp (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))))) :: (
              (byte0
                (Z.add (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  Big_int_Z.unit_big_int)))))))
                  (Z.modulo cp (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    Big_int_Z.unit_big_int))))))))) :: [])
       else if Z.ltb cp (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                 (Big_int_Z.mult_int_big_int 2
                 Big_int_Z.unit_big_int))))))))))))))))
            then (byte0
                   (Z.add (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int)))))))
                     (Z.div cp (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int))))))))))))))) :: ((byte0
                                                                   (Z.add
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int)))))))
                                                                    (Z.modulo
                                                                    (Z.div cp
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int)))))))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))))))))) :: (
                   (byte0
                     (Z.add (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))))
                       (Z.modulo cp (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         Big_int_Z.unit_big_int))))))))) :: []))
            else (byte0
                   (Z.add (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int)))))))
                     (Z.div cp (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int))))))))))))))))))))) :: (
                   (byte0
                     (Z.add (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))))
                       (Z.modulo
                         (Z.div cp (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           Big_int_Z.unit_big_int)))))))))))))
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         Big_int_Z.unit_big_int))))))))) :: ((byte0
                                                               (Z.add
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 Big_int_Z.unit_big_int)))))))
                                                                 (Z.modulo
                                                                   (Z.div cp
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int)))))))
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   (Big_int_Z.mult_int_big_int 2
                                                                   Big_int_Z.unit_big_int))))))))) :: (
                   (byte0
                     (Z.add (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))))
                       (Z.modulo cp (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         Big_int_Z.unit_big_int))))))))) :: [])))

(** val simple_esc : char -> char option **)

let simple_esc c =
  if ceq c '"'
  then Some '"'
  else if ceq c '\\'
       then Some '\\'
       else if ceq c '/'
            then Some '/'
            else if ceq c 'b'
                 then Some (ascii_of_nat (S (S (S (S (S (S (S (S O)))))))))
                 else if ceq c 'f'
                      then Some
                             (ascii_of_nat (S (S (S (S (S (S (S (S (S (S (S
                               (S O)))))))))))))
                      else if ceq c 'n'
                           then Some
                                  (ascii_of_nat (S (S (S (S (S (S (S (S (S (S
                                    O)))))))))))
                           else if ceq c 'r'
                                then Some
                                       (ascii_of_nat (S (S (S (S (S (S (S (S
                                         (S (S (S (S (S O))))))))))))))
                                else if ceq c 't'
                                     then Some
                                            (ascii_of_nat (S (S (S (S (S (S
                                              (S (S (S O))))))))))
                                     else None

(** val cons_all :
    char list -> (char list * char list) option -> (char list * char list)
    option **)

let cons_all p = function
| Some p0 -> let (s, r) = p0 in Some ((app p s), r)
| None -> None

(** val high : Big_int_Z.big_int -> bool **)

let high cp =
  (&&)
    (Z.leb (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))) cp)
    (Z.leb cp
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))))

(** val low : Big_int_Z.big_int -> bool **)

let low cp =
  (&&)
    (Z.leb (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))) cp)
    (Z.leb cp
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))))

(** val pstr : char list -> (char list * char list) option **)

let rec pstr = function
| [] -> None
| c :: r ->
  if ceq c '"'
  then Some ([], r)
  else if ceq c '\\'
       then (match r with
             | [] -> None
             | e :: r1 ->
               (match simple_esc e with
                | Some b -> cons_all (b :: []) (pstr r1)
                | None ->
                  if ceq e 'u'
                  then (match r1 with
                        | [] -> None
                        | h1 :: l1 ->
                          (match l1 with
                           | [] -> None
                           | h2 :: l2 ->
                             (match l2 with
                              | [] -> None
                              | h3 :: l3 ->
                                (match l3 with
                                 | [] -> None
                                 | h4 :: r2 ->
                                   (match hex4 h1 h2 h3 h4 with
                                    | Some cp ->
                                      if high cp
                                      then (match r2 with
                                            | [] -> None
                                            | b1 :: l4 ->
                                              (match l4 with
                                               | [] -> None
                                               | b2 :: l5 ->
                                                 (match l5 with
                                                  | [] -> None
                                                  | k1 :: l6 ->
                                                    (match l6 with
                                                     | [] -> None
                                                     | k2 :: l7 ->
                                                       (match l7 with
                                                        | [] -> None
                                                        | k3 :: l8 ->
                                                          (match l8 with
                                                           | [] -> None
                                                           | k4 :: r3 ->
                                                             if (&&)
                                                                  (ceq b1
                                                                    '\\')
                                                                  (ceq b2 'u')
                                                             then (match 
                                                                   hex4 k1 k2
                                                                    k3 k4 with
                                                                   | Some lo ->
                                                                    if low lo
                                                                    then 
                                                                    cons_all
                                                                    (utf8_of
                                                                    (Z.add
                                                                    (Z.add
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))))))))))))))))
                                                                    (Z.mul
                                                                    (Z.sub cp
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))))))))))))))))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))))))))))))
                                                                    (Z.sub lo
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))))))))))))))))))
                                                                    (pstr r3)
                                                                    else None
                                                                   | None ->
                                                                    None)
                                                             else None))))))
                                      else if low cp
                                           then None
                                           else cons_all (utf8_of cp)
                                                  (pstr r2)
                                    | None -> None)))))
                  else None))
       else if Nat.ltb (nat_of_ascii c) (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 O))))))))))))))))))))))))))))))))
            then None
            else cons_all (c :: []) (pstr r)

(** val int_part : char list -> (Big_int_Z.big_int * char list) option **)

let int_part l0 = match l0 with
| [] -> None
| c :: r ->
  if ceq c '-'
  then (match dec_nat r with
        | Some p -> let (z0, rest) = p in Some ((Z.opp z0), rest)
        | None -> None)
  else dec_nat l0

(** val digits1 : char list -> char list option **)

let digits1 l0 =
  let (ds, rest) = take_digits l0 in
  (match ds with
   | [] -> None
   | _ :: _ -> Some rest)

(** val frac_exp : char list -> (bool * char list) option **)

let frac_exp l0 =
  let after_frac =
    match l0 with
    | [] -> Some (true, l0)
    | c :: r ->
      if ceq c '.'
      then (match digits1 r with
            | Some r' -> Some (false, r')
            | None -> None)
      else Some (true, l0)
  in
  (match after_frac with
   | Some p ->
     let (isint, l2) = p in
     (match l2 with
      | [] -> Some (isint, l2)
      | c :: r ->
        if (||) (ceq c 'e') (ceq c 'E')
        then let r' =
               match r with
               | [] -> r
               | s :: r2 -> if (||) (ceq s '+') (ceq s '-') then r2 else r
             in
             (match digits1 r' with
              | Some r3 -> Some (false, r3)
              | None -> None)
        else Some (isint, l2))
   | None -> None)

(** val pnum : char list -> (json * char list) option **)

let pnum l0 =
  match int_part l0 with
  | Some p ->
    let (z0, r) = p in
    (match frac_exp r with
     | Some p0 ->
       let (b, r') = p0 in
       if b then Some ((JNum (Some z0)), r') else Some ((JNum None), r')
     | None -> None)
  | None -> None

(** val lit : char list -> char list -> char list option **)

let rec lit w l0 =
  match w with
  | [] -> Some l0
  | a :: w' ->
    (match l0 with
     | [] -> None
     | c :: l' -> if ceq a c then lit w' l' else None)

(** val opens : char -> bool **)

let opens c =
  (||)
    ((||)
      ((||) ((||) ((||) (ceq c '{') (ceq c '[')) (ceq c '"')) (ceq c 't'))
      (ceq c 'f'))
    (ceq c 'n')

(** val pv : nat -> char list -> (json * char list) option **)

let rec pv n0 l0 =
  match n0 with
  | O -> None
  | S n1 ->
    (match ws l0 with
     | [] -> None
     | c :: r ->
       if opens c
       then if ceq c '{'
            then (match ws r with
                  | [] -> None
                  | d :: r' ->
                    if ceq d '}'
                    then Some ((JObj []), r')
                    else pmem n1 (d :: r') [])
            else if ceq c '['
                 then (match ws r with
                       | [] -> None
                       | d :: r' ->
                         if ceq d ']'
                         then Some ((JArr []), r')
                         else pel n1 (d :: r') [])
                 else if ceq c '"'
                      then (match pstr r with
                            | Some p ->
                              let (s, r') = p in
                              Some ((JStr
                              ((fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
                                s)),
                              r')
                            | None -> None)
                      else if ceq c 't'
                           then (match lit ('r' :: ('u' :: ('e' :: []))) r with
                                 | Some r' -> Some ((JBool true), r')
                                 | None -> None)
                           else if ceq c 'f'
                                then (match lit
                                              ('a' :: ('l' :: ('s' :: ('e' :: []))))
                                              r with
                                      | Some r' -> Some ((JBool false), r')
                                      | None -> None)
                                else (match lit ('u' :: ('l' :: ('l' :: [])))
                                              r with
                                      | Some r' -> Some (JNull, r')
                                      | None -> None)
       else pnum (c :: r))

(** val pel : nat -> char list -> json list -> (json * char list) option **)

and pel n0 l0 acc =
  match n0 with
  | O -> None
  | S n1 ->
    (match pv n1 l0 with
     | Some p ->
       let (v, r) = p in
       (match ws r with
        | [] -> None
        | c :: r' ->
          if ceq c ','
          then pel n1 r' (v :: acc)
          else if ceq c ']' then Some ((JArr (rev (v :: acc))), r') else None)
     | None -> None)

(** val pmem :
    nat -> char list -> (string * json) list -> (json * char list) option **)

and pmem n0 l0 acc =
  match n0 with
  | O -> None
  | S n1 ->
    (match ws l0 with
     | [] -> None
     | c :: r ->
       if ceq c '"'
       then (match pstr r with
             | Some p ->
               let (k, r1) = p in
               (match ws r1 with
                | [] -> None
                | d :: r2 ->
                  if ceq d ':'
                  then (match pv n1 r2 with
                        | Some p0 ->
                          let (v, r3) = p0 in
                          (match ws r3 with
                           | [] -> None
                           | e :: r4 ->
                             if ceq e ','
                             then pmem n1 r4
                                    ((((fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
                                        k),
                                    v) :: acc)
                             else if ceq e '}'
                                  then Some ((JObj
                                         (rev
                                           ((((fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
                                               k),
                                           v) :: acc))),
                                         r4)
                                  else None)
                        | None -> None)
                  else None)
             | None -> None)
       else None)

(** val jparse : string -> json option **)

let jparse s =
  let l0 = l s in
  (match pv (S (length l0)) l0 with
   | Some p ->
     let (j, r) = p in (match ws r with
                        | [] -> Some j
                        | _ :: _ -> None)
   | None -> None)

(** val jval : ty -> json -> value option **)

let jval t0 j =
  match t0 with
  | TBool -> (match j with
              | JBool b -> Some (VBool b)
              | _ -> None)
  | TInt ->
    (match j with
     | JNum z0 -> (match z0 with
                   | Some z1 -> Some (VInt z1)
                   | None -> None)
     | _ -> None)
  | TStr -> (match j with
             | JStr s -> Some (VStr s)
             | _ -> None)
  | _ -> None

(** val named : string -> (string * json) list -> (string * json) list **)

let named f kvs =
  filter (fun kv -> (=) (fst kv) f) kvs

(** val json_fields :
    (string * ty) list -> (string * json) list -> value list option **)

let rec json_fields fs kvs =
  match fs with
  | [] -> Some []
  | p :: fs' ->
    let (f, t0) = p in
    (match named f kvs with
     | [] -> None
     | p0 :: l0 ->
       let (_, j) = p0 in
       (match l0 with
        | [] ->
          (match jval t0 j with
           | Some v ->
             (match json_fields fs' kvs with
              | Some vs -> Some (v :: vs)
              | None -> None)
           | None -> None)
        | _ :: _ -> None))

(** val hexd : nat -> char **)

let hexd d =
  ascii_of_nat
    (if Nat.ltb d (S (S (S (S (S (S (S (S (S (S O))))))))))
     then add (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) d
     else add (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
            O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            d)

(** val esc_char : char -> char list **)

let esc_char c =
  if ceq c '"'
  then '\\' :: ('"' :: [])
  else if ceq c '\\'
       then '\\' :: ('\\' :: [])
       else if Nat.ltb (nat_of_ascii c) (S (S (S (S (S (S (S (S (S (S (S (S
                 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                 O))))))))))))))))))))))))))))))))
            then '\\' :: ('u' :: ('0' :: ('0' :: ((hexd
                                                    (Nat.div (nat_of_ascii c)
                                                      (S (S (S (S (S (S (S (S
                                                      (S (S (S (S (S (S (S (S
                                                      O)))))))))))))))))) :: (
                   (hexd
                     (Nat.modulo (nat_of_ascii c) (S (S (S (S (S (S (S (S (S
                       (S (S (S (S (S (S (S O)))))))))))))))))) :: [])))))
            else c :: []

(** val str_chars : string -> char list **)

let str_chars s =
  '"' :: (app (flat_map esc_char (l s)) ('"' :: []))

(** val val_chars : value -> char list **)

let val_chars = function
| VBool b -> if b then l "true" else l "false"
| VInt z0 -> int_chars z0
| VStr s -> str_chars s
| _ -> l "null"

(** val mem_chars : string list -> value list -> char list **)

let rec mem_chars fs vs =
  match fs with
  | [] -> []
  | f :: fs' ->
    (match fs' with
     | [] ->
       (match vs with
        | [] -> []
        | v :: vs' ->
          (match vs' with
           | [] -> app (str_chars f) (':' :: (val_chars v))
           | _ :: _ ->
             app (str_chars f)
               (':' :: (app (val_chars v) (',' :: (mem_chars fs' vs'))))))
     | _ :: _ ->
       (match vs with
        | [] -> []
        | v :: vs' ->
          app (str_chars f)
            (':' :: (app (val_chars v) (',' :: (mem_chars fs' vs'))))))

(** val json_enc : (string * ty) list -> value list -> string **)

let json_enc fs vs =
  (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    ('{' :: (app (mem_chars (map fst fs) vs) ('}' :: [])))

(** val split_chars : char -> char list -> char list list **)

let rec split_chars c = function
| [] -> [] :: []
| x :: r ->
  let rest = split_chars c r in
  if ceq x c
  then [] :: rest
  else (match rest with
        | [] -> (x :: []) :: []
        | w :: ws0 -> (x :: w) :: ws0)

(** val split_ref : char -> string -> string list **)

let split_ref c s =
  map
    (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    (split_chars c
      ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val str_split : char -> string -> string list **)

let str_split =
  split_ref

(** val str_cut : char -> string -> string * string **)

let str_cut c s =
  match str_split c s with
  | [] -> (s, "")
  | p :: rest ->
    (p,
      (String.concat
        ((* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

        (c, "")) rest))

(** val hexv0 : char -> nat option **)

let hexv0 c =
  let n0 = nat_of_ascii c in
  if (&&)
       (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S O)))))))))))))))))))))))))))))))))))))))))))))))) n0)
       (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
         O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then Some
         (sub n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
           (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
           (S (S (S (S (S (S
           O)))))))))))))))))))))))))))))))))))))))))))))))))
  else if (&&)
            (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
              n0)
            (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       then Some
              (sub n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S
                O))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       else if (&&)
                 (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S
                   O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                   n0)
                 (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                   O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            then Some
                   (sub n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                     (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                     (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                     O))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            else None

(** val dec_chars : bool -> char list -> char list **)

let rec dec_chars plus = function
| [] -> []
| c :: r ->
  if (&&) plus (ceq c '+')
  then ' ' :: (dec_chars plus r)
  else if ceq c '%'
       then (match r with
             | [] -> '%' :: (dec_chars plus r)
             | a :: l1 ->
               (match l1 with
                | [] -> '%' :: (dec_chars plus r)
                | b :: r2 ->
                  (match hexv0 a with
                   | Some x ->
                     (match hexv0 b with
                      | Some y ->
                        (ascii_of_nat
                          (add
                            (mul (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                              (S O)))))))))))))))) x)
                            y)) :: (dec_chars plus r2)
                      | None -> '%' :: (dec_chars plus r))
                   | None -> '%' :: (dec_chars plus r))))
       else c :: (dec_chars plus r)

(** val url_dec_ref : bool -> string -> string **)

let url_dec_ref plus s =
  (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    (dec_chars plus
      ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val url_dec : bool -> string -> string **)

let url_dec =
  url_dec_ref

(** val form_pairs : string -> (string * string) list **)

let form_pairs s =
  flat_map (fun kv ->
    if (=) kv ""
    then []
    else let (k, v) = str_cut '=' kv in
         ((url_dec true k), (url_dec true v)) :: [])
    (str_split '&' s)

(** val delegation_token_type : string **)

let delegation_token_type =
  "urn:outcome:token-type:delegation"

(** val token_exchange_type : string **)

let token_exchange_type =
  "urn:ietf:params:oauth:grant-type:token-exchange"

(** val key_allowed : string list -> string -> bool **)

let key_allowed names k =
  existsb ((=) k) names

(** val only_keys : string list -> (string * 'a1) list -> bool **)

let only_keys names kvs =
  forallb (fun kv -> key_allowed names (fst kv)) kvs

(** val strict_fields :
    (string * ty) list -> (string * json) list -> value list option **)

let strict_fields fs kvs =
  if only_keys (map fst fs) kvs then json_fields fs kvs else None

(** val strict_json : (string * ty) list -> string -> value list option **)

let strict_json fs body =
  if utf8_valid body
  then (match jparse body with
        | Some j ->
          (match j with
           | JObj kvs -> strict_fields fs kvs
           | _ -> None)
        | None -> None)
  else None

(** val header_matches :
    string -> (string * string) list -> (string * string) list **)

let header_matches name hs =
  filter (fun kv -> (=) (lower (fst kv)) name) hs

(** val single_header : string -> (string * string) list -> string option **)

let single_header name hs =
  match header_matches name hs with
  | [] -> None
  | p :: l0 -> let (_, v) = p in (match l0 with
                                  | [] -> Some v
                                  | _ :: _ -> None)

(** val reserve_fields : (string * ty) list **)

let reserve_fields =
  ("request_id", TStr) :: (("audience", TStr) :: (("scope",
    TStr) :: (("resource", TStr) :: (("amount", TInt) :: []))))

(** val reference_fields : (string * ty) list **)

let reference_fields =
  ("request_id", TStr) :: (("reservation", TStr) :: [])

(** val revoke_fields : (string * ty) list **)

let revoke_fields =
  ("request_id", TStr) :: (("token", TStr) :: [])

(** val exchange_fields : (string * ty) list **)

let exchange_fields =
  ("request_id", TStr) :: (("subject_token", TStr) :: (("target_client",
    TStr) :: (("audience", TStr) :: (("scope", TStr) :: (("resource",
    TStr) :: (("expires_at", TInt) :: (("depth", TInt) :: (("budget",
    TInt) :: (("uses", TInt) :: [])))))))))

(** val profile_char : char -> bool **)

let profile_char c =
  let n0 = nat_of_ascii c in
  (||)
    ((||)
      ((||)
        ((||)
          ((||)
            ((&&)
              (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S
                O)))))))))))))))))))))))))))))))))))))))))))))))) n0)
              (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            ((&&)
              (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S
                O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                n0)
              (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
                (S (S (S (S (S (S (S (S (S (S (S (S (S
                O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
          ((&&)
            (Nat.leb (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
              n0)
            (Nat.leb n0 (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
              O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ((=) c '-'))
      ((=) c '_'))
    ((=) c '.')

(** val profile_word : string -> bool **)

let profile_word s =
  (&&) (negb ((=) s ""))
    (forallb profile_char
      ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val resource_prefix : string **)

let resource_prefix =
  "urn:outcome:resource:"

(** val ascii_prefixb : char list -> char list -> bool **)

let rec ascii_prefixb p cs =
  match p with
  | [] -> true
  | a :: p' ->
    (match cs with
     | [] -> false
     | c :: cs' -> (&&) ((=) a c) (ascii_prefixb p' cs'))

(** val profile_chars : char list -> bool **)

let profile_chars cs = match cs with
| [] -> false
| _ :: _ -> forallb profile_char cs

(** val profile_resource : string -> bool **)

let profile_resource s =
  let cs = (fun s -> List.init (String.length s) (fun i -> s.[i])) s in
  let p =
    (fun s -> List.init (String.length s) (fun i -> s.[i])) resource_prefix
  in
  (&&) (ascii_prefixb p cs) (profile_chars (skipn (length p) cs))

(** val byte_count : string -> Big_int_Z.big_int **)

let byte_count s =
  fold_left (fun n0 _ -> Z.succ n0)
    ((fun s -> List.init (String.length s) (fun i -> s.[i])) s)
    Big_int_Z.zero_big_int

(** val profile_permissions : string -> string -> string -> bool **)

let profile_permissions a sc r =
  (&&) ((&&) (profile_word a) (profile_word sc)) (profile_resource r)

(** val decode_json_command :
    string -> string -> string -> (string * coord_command) option **)

let decode_json_command path grant0 body =
  if (=) path "/v1/reserve"
  then (match strict_json reserve_fields body with
        | Some l0 ->
          (match l0 with
           | [] -> None
           | v :: l1 ->
             (match v with
              | VStr rid ->
                (match l1 with
                 | [] -> None
                 | v0 :: l2 ->
                   (match v0 with
                    | VStr aud ->
                      (match l2 with
                       | [] -> None
                       | v1 :: l3 ->
                         (match v1 with
                          | VStr scope ->
                            (match l3 with
                             | [] -> None
                             | v2 :: l4 ->
                               (match v2 with
                                | VStr resource ->
                                  (match l4 with
                                   | [] -> None
                                   | v3 :: l5 ->
                                     (match v3 with
                                      | VInt amount ->
                                        (match l5 with
                                         | [] ->
                                           if profile_permissions aud scope
                                                resource
                                           then Some (rid, (CmdReserve
                                                  (grant0, aud, scope,
                                                  resource, amount)))
                                           else None
                                         | _ :: _ -> None)
                                      | _ -> None))
                                | _ -> None))
                          | _ -> None))
                    | _ -> None))
              | _ -> None))
        | None -> None)
  else if (=) path "/v1/commit"
       then (match strict_json reference_fields body with
             | Some l0 ->
               (match l0 with
                | [] -> None
                | v :: l1 ->
                  (match v with
                   | VStr rid ->
                     (match l1 with
                      | [] -> None
                      | v0 :: l2 ->
                        (match v0 with
                         | VStr r ->
                           (match l2 with
                            | [] -> Some (rid, (CmdCommit r))
                            | _ :: _ -> None)
                         | _ -> None))
                   | _ -> None))
             | None -> None)
       else if (=) path "/v1/release"
            then (match strict_json reference_fields body with
                  | Some l0 ->
                    (match l0 with
                     | [] -> None
                     | v :: l1 ->
                       (match v with
                        | VStr rid ->
                          (match l1 with
                           | [] -> None
                           | v0 :: l2 ->
                             (match v0 with
                              | VStr r ->
                                (match l2 with
                                 | [] -> Some (rid, (CmdRelease r))
                                 | _ :: _ -> None)
                              | _ -> None))
                        | _ -> None))
                  | None -> None)
            else if (=) path "/v1/status"
                 then (match strict_json reference_fields body with
                       | Some l0 ->
                         (match l0 with
                          | [] -> None
                          | v :: l1 ->
                            (match v with
                             | VStr rid ->
                               (match l1 with
                                | [] -> None
                                | v0 :: l2 ->
                                  (match v0 with
                                   | VStr r ->
                                     (match l2 with
                                      | [] -> Some (rid, (CmdStatus r))
                                      | _ :: _ -> None)
                                   | _ -> None))
                             | _ -> None))
                       | None -> None)
                 else if (=) path "/v1/revoke"
                      then (match strict_json revoke_fields body with
                            | Some l0 ->
                              (match l0 with
                               | [] -> None
                               | v :: l1 ->
                                 (match v with
                                  | VStr rid ->
                                    (match l1 with
                                     | [] -> None
                                     | v0 :: l2 ->
                                       (match v0 with
                                        | VStr t0 ->
                                          (match l2 with
                                           | [] -> Some (rid, (CmdRevoke t0))
                                           | _ :: _ -> None)
                                        | _ -> None))
                                  | _ -> None))
                            | None -> None)
                      else if (=) path "/v1/exchange"
                           then (match strict_json exchange_fields body with
                                 | Some l0 ->
                                   (match l0 with
                                    | [] -> None
                                    | v :: l1 ->
                                      (match v with
                                       | VStr rid ->
                                         (match l1 with
                                          | [] -> None
                                          | v0 :: l2 ->
                                            (match v0 with
                                             | VStr tok ->
                                               (match l2 with
                                                | [] -> None
                                                | v1 :: l3 ->
                                                  (match v1 with
                                                   | VStr client ->
                                                     (match l3 with
                                                      | [] -> None
                                                      | v2 :: l4 ->
                                                        (match v2 with
                                                         | VStr aud ->
                                                           (match l4 with
                                                            | [] -> None
                                                            | v3 :: l5 ->
                                                              (match v3 with
                                                               | VStr scope ->
                                                                 (match l5 with
                                                                  | [] -> None
                                                                  | v4 :: l6 ->
                                                                    (match v4 with
                                                                    | VStr resource ->
                                                                    (match l6 with
                                                                    | [] ->
                                                                    None
                                                                    | v5 :: l7 ->
                                                                    (match v5 with
                                                                    | VInt expires ->
                                                                    (match l7 with
                                                                    | [] ->
                                                                    None
                                                                    | v6 :: l8 ->
                                                                    (match v6 with
                                                                    | VInt depth ->
                                                                    (match l8 with
                                                                    | [] ->
                                                                    None
                                                                    | v7 :: l9 ->
                                                                    (match v7 with
                                                                    | VInt budget ->
                                                                    (match l9 with
                                                                    | [] ->
                                                                    None
                                                                    | v8 :: l10 ->
                                                                    (match v8 with
                                                                    | VInt uses ->
                                                                    (match l10 with
                                                                    | [] ->
                                                                    if 
                                                                    profile_permissions
                                                                    aud scope
                                                                    resource
                                                                    then 
                                                                    Some
                                                                    (rid,
                                                                    (CmdExchange
                                                                    (tok,
                                                                    client,
                                                                    (aud :: []),
                                                                    (scope :: []),
                                                                    (resource :: []),
                                                                    expires,
                                                                    depth,
                                                                    budget,
                                                                    uses)))
                                                                    else None
                                                                    | _ :: _ ->
                                                                    None)
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                               | _ -> None))
                                                         | _ -> None))
                                                   | _ -> None))
                                             | _ -> None))
                                       | _ -> None))
                                 | None -> None)
                           else None

(** val form_one : string -> (string * string) list -> string option **)

let form_one name ps =
  match filter (fun kv -> (=) (fst kv) name) ps with
  | [] -> None
  | p :: l0 -> let (_, v) = p in (match l0 with
                                  | [] -> Some v
                                  | _ :: _ -> None)

(** val form_number : string -> Big_int_Z.big_int option **)

let form_number s =
  match decode (("n", (TInt :: [])) :: []) ((^) "n " s) with
  | Some p ->
    let (_, l0) = p in
    (match l0 with
     | [] -> None
     | v :: l1 ->
       (match v with
        | VInt n0 -> (match l1 with
                      | [] -> Some n0
                      | _ :: _ -> None)
        | _ -> None))
  | None -> None

(** val form_value : ty -> string -> value option **)

let form_value t0 s =
  match t0 with
  | TInt ->
    (match form_number s with
     | Some n0 -> Some (VInt n0)
     | None -> None)
  | TStr -> Some (VStr s)
  | _ -> None

(** val form_values :
    (string * ty) list -> (string * string) list -> value list option **)

let rec form_values fs ps =
  match fs with
  | [] -> Some []
  | p :: rest ->
    let (name, t0) = p in
    (match form_one name ps with
     | Some text ->
       (match form_values rest ps with
        | Some vs ->
          (match form_value t0 text with
           | Some v -> Some (v :: vs)
           | None -> None)
        | None -> None)
     | None -> None)

(** val oauth_fields : (string * ty) list **)

let oauth_fields =
  ("grant_type", TStr) :: (("subject_token_type", TStr) :: (("subject_token",
    TStr) :: (("outcome_request_id", TStr) :: (("outcome_target_client",
    TStr) :: (("audience", TStr) :: (("scope", TStr) :: (("resource",
    TStr) :: (("outcome_expires_at", TInt) :: (("outcome_depth",
    TInt) :: (("outcome_budget", TInt) :: (("outcome_uses",
    TInt) :: [])))))))))))

(** val requested_type_ok : (string * string) list -> bool **)

let requested_type_ok ps =
  match filter (fun kv -> (=) (fst kv) "requested_token_type") ps with
  | [] -> true
  | p :: l0 ->
    let (_, t0) = p in
    (match l0 with
     | [] -> (=) t0 delegation_token_type
     | _ :: _ -> false)

(** val percent_octets : char list -> bool **)

let rec percent_octets = function
| [] -> true
| c :: rest ->
  if (=) c '%'
  then (match rest with
        | [] -> false
        | a :: l0 ->
          (match l0 with
           | [] -> false
           | b :: tail ->
             (match hexv0 a with
              | Some _ ->
                (match hexv0 b with
                 | Some _ -> percent_octets tail
                 | None -> false)
              | None -> false)))
  else percent_octets rest

(** val form_encoding_ok : string -> bool **)

let form_encoding_ok body =
  (&&)
    ((&&) (utf8_valid body)
      (percent_octets
        ((fun s -> List.init (String.length s) (fun i -> s.[i])) body)))
    (forallb (fun kv -> (&&) (utf8_valid (fst kv)) (utf8_valid (snd kv)))
      (form_pairs body))

(** val decode_oauth : string -> (string * coord_command) option **)

let decode_oauth body =
  if form_encoding_ok body
  then let ps = form_pairs body in
       if (&&)
            (only_keys ("requested_token_type" :: (map fst oauth_fields)) ps)
            (requested_type_ok ps)
       then (match form_values oauth_fields ps with
             | Some l0 ->
               (match l0 with
                | [] -> None
                | v :: l1 ->
                  (match v with
                   | VStr gt ->
                     (match l1 with
                      | [] -> None
                      | v0 :: l2 ->
                        (match v0 with
                         | VStr typ ->
                           (match l2 with
                            | [] -> None
                            | v1 :: l3 ->
                              (match v1 with
                               | VStr tok ->
                                 (match l3 with
                                  | [] -> None
                                  | v2 :: l4 ->
                                    (match v2 with
                                     | VStr rid ->
                                       (match l4 with
                                        | [] -> None
                                        | v3 :: l5 ->
                                          (match v3 with
                                           | VStr client ->
                                             (match l5 with
                                              | [] -> None
                                              | v4 :: l6 ->
                                                (match v4 with
                                                 | VStr aud ->
                                                   (match l6 with
                                                    | [] -> None
                                                    | v5 :: l7 ->
                                                      (match v5 with
                                                       | VStr scope ->
                                                         (match l7 with
                                                          | [] -> None
                                                          | v6 :: l8 ->
                                                            (match v6 with
                                                             | VStr resource ->
                                                               (match l8 with
                                                                | [] -> None
                                                                | v7 :: l9 ->
                                                                  (match v7 with
                                                                   | VInt expires ->
                                                                    (match l9 with
                                                                    | [] ->
                                                                    None
                                                                    | v8 :: l10 ->
                                                                    (match v8 with
                                                                    | VInt depth ->
                                                                    (match l10 with
                                                                    | [] ->
                                                                    None
                                                                    | v9 :: l11 ->
                                                                    (match v9 with
                                                                    | VInt budget ->
                                                                    (match l11 with
                                                                    | [] ->
                                                                    None
                                                                    | v10 :: l12 ->
                                                                    (match v10 with
                                                                    | VInt uses ->
                                                                    (match l12 with
                                                                    | [] ->
                                                                    if 
                                                                    (&&)
                                                                    ((&&)
                                                                    ((=) gt
                                                                    token_exchange_type)
                                                                    ((=) typ
                                                                    delegation_token_type))
                                                                    (profile_permissions
                                                                    aud scope
                                                                    resource)
                                                                    then 
                                                                    Some
                                                                    (rid,
                                                                    (CmdExchange
                                                                    (tok,
                                                                    client,
                                                                    (aud :: []),
                                                                    (scope :: []),
                                                                    (resource :: []),
                                                                    expires,
                                                                    depth,
                                                                    budget,
                                                                    uses)))
                                                                    else None
                                                                    | _ :: _ ->
                                                                    None)
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                                    | _ ->
                                                                    None))
                                                                   | _ -> None))
                                                             | _ -> None))
                                                       | _ -> None))
                                                 | _ -> None))
                                           | _ -> None))
                                     | _ -> None))
                               | _ -> None))
                         | _ -> None))
                   | _ -> None))
             | None -> None)
       else None
  else None

(** val max_reference : Big_int_Z.big_int **)

let max_reference =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))))

(** val short_reference : string -> bool **)

let short_reference s =
  Z.leb (byte_count s) max_reference

(** val refs_bounded : (string * coord_command) -> bool **)

let refs_bounded = function
| (rid, cmd) ->
  (&&) (short_reference rid)
    (match cmd with
     | CmdExchange (tok, client, _, _, _, _, _, _, _) ->
       (&&) (short_reference tok) (short_reference client)
     | CmdReserve (tok, _, _, _, _) -> short_reference tok
     | CmdCommit r -> short_reference r
     | CmdRelease r -> short_reference r
     | CmdRevoke t0 -> short_reference t0
     | CmdStatus r -> short_reference r)

(** val protocol_decode :
    string -> string -> (string * string) list -> string ->
    (string * (string * coord_command)) option **)

let protocol_decode meth path hs body =
  if match header_matches "transfer-encoding" hs with
     | [] ->
       (match single_header "content-length" hs with
        | Some len -> (=) len (show_int (byte_count body))
        | None -> false)
     | _ :: _ -> false
  then if (=) meth "POST"
       then (match single_header "authorization" hs with
             | Some credential ->
               (match single_header "content-type" hs with
                | Some ctype ->
                  let decoded =
                    if (=) path "/oauth/token"
                    then if (=) ctype "application/x-www-form-urlencoded"
                         then decode_oauth body
                         else None
                    else if (=) ctype "application/json"
                         then if (=) path "/v1/reserve"
                              then (match single_header "x-outcome-grant" hs with
                                    | Some tok ->
                                      decode_json_command path tok body
                                    | None -> None)
                              else decode_json_command path "" body
                         else None
                  in
                  (match decoded with
                   | Some rc ->
                     if refs_bounded rc then Some (credential, rc) else None
                   | None -> None)
                | None -> None)
             | None -> None)
       else None
  else None

(** val reply_fields : (string * ty) list **)

let reply_fields =
  ("ok", TBool) :: (("status", TStr) :: (("reservation",
    TStr) :: (("receipt", TStr) :: (("access_token", TStr) :: (("expires_in",
    TInt) :: (("issued_token_type", TStr) :: (("token_type",
    TStr) :: [])))))))

(** val reply_values : coord_response -> value list **)

let reply_values r =
  (VBool r.response_ok) :: ((VStr r.response_status) :: ((VStr
    r.response_reservation) :: ((VStr r.response_receipt) :: ((VStr
    r.response_token) :: ((VInt r.response_expires) :: ((VStr
    delegation_token_type) :: ((VStr "N_A") :: [])))))))

(** val protocol_reply : coord_response -> string **)

let protocol_reply r =
  json_enc reply_fields (reply_values r)

(** val protocol_error : string **)

let protocol_error =
  json_enc (("ok", TBool) :: (("status", TStr) :: (("error", TStr) :: [])))
    ((VBool false) :: ((VStr "invalid_request") :: ((VStr
    "invalid_request") :: [])))

(** val oauth_error_code : coord_response -> string **)

let oauth_error_code r =
  if (=) r.response_status "invalid_client"
  then "invalid_client"
  else if (=) r.response_status "invalid_grant"
       then "invalid_grant"
       else if (=) r.response_status "invalid_target"
            then "invalid_target"
            else "invalid_request"

(** val oauth_error_reply : coord_response -> string **)

let oauth_error_reply r =
  json_enc (("error", TStr) :: []) ((VStr (oauth_error_code r)) :: [])

(** val response_code : coord_response -> Big_int_Z.big_int **)

let response_code r =
  if r.response_ok
  then (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int)))))))
  else if (=) r.response_status "invalid_client"
       then ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int))))))))
       else if (=) r.response_status "invalid_request"
            then (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   Big_int_Z.unit_big_int))))))))
            else if (=) r.response_status "idempotency_conflict"
                 then ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int))))))))
                 else ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int))))))))

(** val protocol_response :
    string -> coord_response -> Big_int_Z.big_int * string **)

let protocol_response path r =
  if (&&) ((=) path "/oauth/token") (negb r.response_ok)
  then ((if (=) r.response_status "invalid_client"
         then ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int))))))))
         else (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int))))))))),
         (oauth_error_reply r))
  else ((response_code r), (protocol_reply r))

(** val protocol_headers : Big_int_Z.big_int -> (string * string) list **)

let protocol_headers status =
  app (("Content-Type", "application/json") :: (("Cache-Control",
    "no-store") :: (("Pragma", "no-cache") :: [])))
    (if Z.eqb status
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))))))))
     then ("WWW-Authenticate", "Bearer realm=\"ol-coordinator\"") :: []
     else [])

(** val protocol_reject :
    string -> (string * string) list -> Big_int_Z.big_int * string **)

let protocol_reject path hs =
  match header_matches "authorization" hs with
  | [] -> protocol_response path (coord_error "invalid_client")
  | _ :: _ ->
    ((Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))))))), protocol_error)

(** val protocol_apply :
    Big_int_Z.big_int -> string -> string -> string -> (string * string) list
    -> string -> coord_state -> coord_state * (Big_int_Z.big_int * string) **)

let protocol_apply now entropy meth path hs body s =
  match protocol_decode meth path hs body with
  | Some p ->
    let (credential, p0) = p in
    let (rid, cmd) = p0 in
    let (s', r) = coord_apply now entropy credential rid cmd s in
    (s', (protocol_response path r))
  | None -> (s, (protocol_reject path hs))

(** val credential_fields : (string * ty) list **)

let credential_fields =
  ("secret", TStr) :: (("principal", TStr) :: [])

(** val edge_fields : (string * ty) list **)

let edge_fields =
  ("from", TStr) :: (("to", TStr) :: [])

(** val root_fields : (string * ty) list **)

let root_fields =
  ("id", TStr) :: (("subject", TStr) :: (("tenant", TStr) :: (("actor",
    TStr) :: (("audience", TStr) :: (("scope", TStr) :: (("resource",
    TStr) :: (("expires_at", TInt) :: (("depth", TInt) :: (("budget",
    TInt) :: (("uses", TInt) :: []))))))))))

(** val decode_credential : json -> coord_credential option **)

let decode_credential = function
| JObj kvs ->
  (match strict_fields credential_fields kvs with
   | Some l0 ->
     (match l0 with
      | [] -> None
      | v :: l1 ->
        (match v with
         | VStr secret ->
           (match l1 with
            | [] -> None
            | v0 :: l2 ->
              (match v0 with
               | VStr principal ->
                 (match l2 with
                  | [] ->
                    Some { credential_secret = secret; credential_principal =
                      principal }
                  | _ :: _ -> None)
               | _ -> None))
         | _ -> None))
   | None -> None)
| _ -> None

(** val decode_edge : json -> (string * string) option **)

let decode_edge = function
| JObj kvs ->
  (match strict_fields edge_fields kvs with
   | Some l0 ->
     (match l0 with
      | [] -> None
      | v :: l1 ->
        (match v with
         | VStr source ->
           (match l1 with
            | [] -> None
            | v0 :: l2 ->
              (match v0 with
               | VStr target ->
                 (match l2 with
                  | [] -> Some (source, target)
                  | _ :: _ -> None)
               | _ -> None))
         | _ -> None))
   | None -> None)
| _ -> None

(** val decode_root : Big_int_Z.big_int -> json -> grant option **)

let decode_root now = function
| JObj kvs ->
  (match strict_fields root_fields kvs with
   | Some l0 ->
     (match l0 with
      | [] -> None
      | v :: l1 ->
        (match v with
         | VStr id ->
           (match l1 with
            | [] -> None
            | v0 :: l2 ->
              (match v0 with
               | VStr subject0 ->
                 (match l2 with
                  | [] -> None
                  | v1 :: l3 ->
                    (match v1 with
                     | VStr tenant0 ->
                       (match l3 with
                        | [] -> None
                        | v2 :: l4 ->
                          (match v2 with
                           | VStr actor0 ->
                             (match l4 with
                              | [] -> None
                              | v3 :: l5 ->
                                (match v3 with
                                 | VStr aud ->
                                   (match l5 with
                                    | [] -> None
                                    | v4 :: l6 ->
                                      (match v4 with
                                       | VStr scope ->
                                         (match l6 with
                                          | [] -> None
                                          | v5 :: l7 ->
                                            (match v5 with
                                             | VStr resource ->
                                               (match l7 with
                                                | [] -> None
                                                | v6 :: l8 ->
                                                  (match v6 with
                                                   | VInt expires ->
                                                     (match l8 with
                                                      | [] -> None
                                                      | v7 :: l9 ->
                                                        (match v7 with
                                                         | VInt depth ->
                                                           (match l9 with
                                                            | [] -> None
                                                            | v8 :: l10 ->
                                                              (match v8 with
                                                               | VInt budget ->
                                                                 (match l10 with
                                                                  | [] -> None
                                                                  | v9 :: l11 ->
                                                                    (match v9 with
                                                                    | VInt uses ->
                                                                    (match l11 with
                                                                    | [] ->
                                                                    if 
                                                                    profile_permissions
                                                                    aud scope
                                                                    resource
                                                                    then 
                                                                    Some
                                                                    { grant_id =
                                                                    id;
                                                                    parent_id =
                                                                    None;
                                                                    subject =
                                                                    subject0;
                                                                    tenant =
                                                                    tenant0;
                                                                    grantor =
                                                                    subject0;
                                                                    actor =
                                                                    actor0;
                                                                    scopes =
                                                                    (scope :: []);
                                                                    resources =
                                                                    (resource :: []);
                                                                    audiences =
                                                                    (aud :: []);
                                                                    issued_at =
                                                                    now;
                                                                    expires_at =
                                                                    expires;
                                                                    remaining_depth =
                                                                    depth;
                                                                    budget_limit =
                                                                    budget;
                                                                    uses_limit =
                                                                    uses }
                                                                    else None
                                                                    | _ :: _ ->
                                                                    None)
                                                                    | _ ->
                                                                    None))
                                                               | _ -> None))
                                                         | _ -> None))
                                                   | _ -> None))
                                             | _ -> None))
                                       | _ -> None))
                                 | _ -> None))
                           | _ -> None))
                     | _ -> None))
               | _ -> None))
         | _ -> None))
   | None -> None)
| _ -> None

(** val decode_list : (json -> 'a1 option) -> json list -> 'a1 list option **)

let rec decode_list f = function
| [] -> Some []
| j :: rest ->
  (match f j with
   | Some x ->
     (match decode_list f rest with
      | Some xs -> Some (x :: xs)
      | None -> None)
   | None -> None)

(** val json_member : string -> (string * json) list -> json option **)

let json_member name kvs =
  match named name kvs with
  | [] -> None
  | p :: l0 -> let (_, j) = p in (match l0 with
                                  | [] -> Some j
                                  | _ :: _ -> None)

(** val decode_config :
    Big_int_Z.big_int -> string -> ((coord_credential
    list * (string * string) list) * grant list) option **)

let decode_config now body =
  if utf8_valid body
  then (match jparse body with
        | Some j ->
          (match j with
           | JObj kvs ->
             if only_keys ("credentials" :: ("edges" :: ("roots" :: []))) kvs
             then (match json_member "credentials" kvs with
                   | Some j0 ->
                     (match j0 with
                      | JArr cs ->
                        (match json_member "edges" kvs with
                         | Some j1 ->
                           (match j1 with
                            | JArr es ->
                              (match json_member "roots" kvs with
                               | Some j2 ->
                                 (match j2 with
                                  | JArr rs ->
                                    (match decode_list decode_credential cs with
                                     | Some credentials ->
                                       (match decode_list decode_edge es with
                                        | Some edges ->
                                          (match decode_list
                                                   (decode_root now) rs with
                                           | Some roots ->
                                             Some ((credentials, edges),
                                               roots)
                                           | None -> None)
                                        | None -> None)
                                     | None -> None)
                                  | _ -> None)
                               | None -> None)
                            | _ -> None)
                         | None -> None)
                      | _ -> None)
                   | None -> None)
             else None
           | _ -> None)
        | None -> None)
  else None

(** val protocol_init : Big_int_Z.big_int -> string -> coord_state option **)

let protocol_init now body =
  match decode_config now body with
  | Some p ->
    let (p0, roots) = p in
    let (credentials, edges) = p0 in coord_init now credentials edges roots
  | None -> None

(** val protocol_init_impl :
    Big_int_Z.big_int -> string -> coord_impl option **)

let protocol_init_impl now body =
  match protocol_init now body with
  | Some s -> Some (impl_init s)
  | None -> None

(** val protocol_apply_impl :
    Big_int_Z.big_int -> string -> string -> string -> (string * string) list
    -> string -> coord_impl -> coord_impl * (Big_int_Z.big_int * string) **)

let protocol_apply_impl now entropy meth path hs body i =
  match protocol_decode meth path hs body with
  | Some p ->
    let (credential, p0) = p in
    let (rid, cmd) = p0 in
    let (i', r) = impl_apply now entropy credential rid cmd i in
    (i', (protocol_response path r))
  | None -> (i, (protocol_reject path hs))

(** val journal_config_matches : string -> string -> bool **)

let journal_config_matches =
  (=)

type journal_event = { je_sequence : Big_int_Z.big_int;
                       je_time : Big_int_Z.big_int; je_entropy : string;
                       je_method : string; je_path : string;
                       je_headers : (string * string) list; je_body : 
                       string; je_status : Big_int_Z.big_int;
                       je_response : string }

type journal_state = { js_sequence : Big_int_Z.big_int;
                       js_time : Big_int_Z.big_int; js_core : coord_impl }

(** val journal_start : coord_impl -> Big_int_Z.big_int -> journal_state **)

let journal_start s genesis_time =
  { js_sequence = Big_int_Z.zero_big_int; js_time = genesis_time; js_core =
    s }

(** val journal_raise_time :
    journal_state -> Big_int_Z.big_int -> journal_state **)

let journal_raise_time s t0 =
  { js_sequence = s.js_sequence; js_time = (Z.max s.js_time t0); js_core =
    s.js_core }

(** val journal_prepare :
    journal_state -> Big_int_Z.big_int -> string -> string -> string ->
    (string * string) list -> string -> journal_event * journal_state **)

let journal_prepare s now entropy meth path headers body =
  let effective_now = Z.max s.js_time now in
  let (next, p) =
    protocol_apply_impl effective_now entropy meth path headers body s.js_core
  in
  let (status, response) = p in
  ({ je_sequence = (Z.add s.js_sequence Big_int_Z.unit_big_int); je_time =
  effective_now; je_entropy = entropy; je_method = meth; je_path = path;
  je_headers = headers; je_body = body; je_status = status; je_response =
  response }, { js_sequence = (Z.add s.js_sequence Big_int_Z.unit_big_int);
  js_time = effective_now; js_core = next })

(** val journal_accept :
    journal_state -> journal_event -> journal_state option **)

let journal_accept s e =
  if (&&) (Z.eqb e.je_sequence (Z.add s.js_sequence Big_int_Z.unit_big_int))
       (Z.leb s.js_time e.je_time)
  then let (next, p) =
         protocol_apply_impl e.je_time e.je_entropy e.je_method e.je_path
           e.je_headers e.je_body s.js_core
       in
       let (status, response) = p in
       if (&&) (Z.eqb status e.je_status) ((=) response e.je_response)
       then Some { js_sequence = e.je_sequence; js_time = e.je_time;
              js_core = next }
       else None
  else None

(** val journal_replay :
    journal_state -> journal_event list -> journal_state option **)

let rec journal_replay s = function
| [] -> Some s
| e :: rest ->
  (match journal_accept s e with
   | Some next -> journal_replay next rest
   | None -> None)

(** val journal_records :
    coord_impl -> string -> string -> (string * string) list -> string -> bool **)

let journal_records core meth path headers body =
  match protocol_decode meth path headers body with
  | Some p ->
    let (credential, p0) = p in
    let (rid, _) = p0 in
    (match coord_authenticate credential core.ci_credentials with
     | Some principal ->
       (&&) (negb ((=) rid ""))
         (match PM.find (principal, rid) core.ci_receipt_map with
          | Some _ -> false
          | None -> true)
     | None -> false)
  | None -> false

(** val journal_handle :
    journal_state -> Big_int_Z.big_int -> string -> string -> string ->
    (string * string) list -> string -> (journal_event
    option * journal_state) * (Big_int_Z.big_int * string) **)

let journal_handle s now entropy meth path headers body =
  let (e, next) = journal_prepare s now entropy meth path headers body in
  if (&&) (journal_records s.js_core meth path headers body)
       (Z.eqb e.je_status (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))))))
  then (((Some e), next), (e.je_status, e.je_response))
  else ((None, { js_sequence = s.js_sequence; js_time = next.js_time;
         js_core = s.js_core }), (e.je_status, e.je_response))
