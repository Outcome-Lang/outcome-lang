
type __ = Obj.t

(** val implb : bool -> bool -> bool **)

let implb b1 b2 =
  if b1 then b2 else true

(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l0 m =
  match l0 with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

type compareSpecT =
| CompEqT
| CompLtT
| CompGtT

(** val compareSpec2Type : comparison -> compareSpecT **)

let compareSpec2Type = function
| Eq -> CompEqT
| Lt -> CompLtT
| Gt -> CompGtT

type 'a compSpecT = compareSpecT

(** val compSpec2Type : 'a1 -> 'a1 -> comparison -> 'a1 compSpecT **)

let compSpec2Type _ _ =
  compareSpec2Type

(** val pred : int -> int **)

let pred = fun n -> Stdlib.max 0 (n-1)

module Coq__1 = struct
 (** val add : int -> int -> int **)

 let rec add = (+)
end
include Coq__1

(** val mul : int -> int -> int **)

let rec mul = ( * )

(** val sub : int -> int -> int **)

let rec sub = fun n m -> Stdlib.max 0 (n-m)

(** val divmod : int -> int -> int -> int -> int * int **)

let rec divmod x y q u =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> (q, u))
    (fun x' ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> divmod x' y (Stdlib.Int.succ q) y)
      (fun u' -> divmod x' y q u')
      u)
    x

(** val div : int -> int -> int **)

let div x y =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> y)
    (fun y' -> fst (divmod x y' 0 y'))
    y

(** val bool_dec : bool -> bool -> bool **)

let bool_dec b1 b2 =
  if b1 then if b2 then true else false else if b2 then false else true

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module type EqLtLe =
 sig
  type t
 end

module type OrderedType =
 sig
  type t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end

module type OrderedType' =
 sig
  type t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end

module OT_to_Full =
 functor (O:OrderedType') ->
 struct
  type t = O.t

  (** val compare : t -> t -> comparison **)

  let compare =
    O.compare

  (** val eq_dec : t -> t -> bool **)

  let eq_dec =
    O.eq_dec
 end

module type TotalLeBool' =
 sig
  type t

  val leb : t -> t -> bool
 end

module MakeOrderTac =
 functor (O:EqLtLe) ->
 functor (P:sig
 end) ->
 struct
 end

module OT_to_OrderTac =
 functor (OT:OrderedType) ->
 struct
  module OTF = OT_to_Full(OT)

  module TO =
   struct
    type t = OTF.t

    (** val compare : t -> t -> comparison **)

    let compare =
      OTF.compare

    (** val eq_dec : t -> t -> bool **)

    let eq_dec =
      OTF.eq_dec
   end
 end

module OrderedTypeFacts =
 functor (O:OrderedType') ->
 struct
  module OrderTac = OT_to_OrderTac(O)

  (** val eq_dec : O.t -> O.t -> bool **)

  let eq_dec =
    O.eq_dec

  (** val lt_dec : O.t -> O.t -> bool **)

  let lt_dec x y =
    let c = compSpec2Type x y (O.compare x y) in
    (match c with
     | CompLtT -> true
     | _ -> false)

  (** val eqb : O.t -> O.t -> bool **)

  let eqb x y =
    if eq_dec x y then true else false
 end

module Nat =
 struct
  (** val sub : int -> int -> int **)

  let rec sub n0 m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> n0)
      (fun k ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n0)
        (fun l0 -> sub k l0)
        m)
      n0

  (** val ltb : int -> int -> bool **)

  let ltb n0 m =
    (<=) (Stdlib.Int.succ n0) m

  (** val compare : int -> int -> comparison **)

  let rec compare = fun n m -> if n=m then Eq else if n<m then Lt else Gt

  (** val max : int -> int -> int **)

  let rec max n0 m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun n' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n0)
        (fun m' -> Stdlib.Int.succ (max n' m'))
        m)
      n0

  (** val min : int -> int -> int **)

  let rec min n0 m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 0)
      (fun n' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> 0)
        (fun m' -> Stdlib.Int.succ (min n' m'))
        m)
      n0

  (** val divmod : int -> int -> int -> int -> int * int **)

  let rec divmod x y q u =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> (q, u))
      (fun x' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> divmod x' y (Stdlib.Int.succ q) y)
        (fun u' -> divmod x' y q u')
        u)
      x

  (** val div : int -> int -> int **)

  let div x y =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> y)
      (fun y' -> fst (divmod x y' 0 y'))
      y

  (** val modulo : int -> int -> int **)

  let modulo x y =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> x)
      (fun y' -> sub y' (snd (divmod x y' 0 y')))
      y

  (** val div2 : int -> int **)

  let rec div2 = fun n -> n/2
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

  type mask =
  | IsNul
  | IsPos of Big_int_Z.big_int
  | IsNeg

  (** val succ_double_mask : mask -> mask **)

  let succ_double_mask = function
  | IsNul -> IsPos Big_int_Z.unit_big_int
  | IsPos p ->
    IsPos ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      p)
  | IsNeg -> IsNeg

  (** val double_mask : mask -> mask **)

  let double_mask = function
  | IsPos p -> IsPos (Big_int_Z.mult_int_big_int 2 p)
  | x0 -> x0

  (** val double_pred_mask : Big_int_Z.big_int -> mask **)

  let double_pred_mask x =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p -> IsPos (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 p)))
      (fun p -> IsPos (Big_int_Z.mult_int_big_int 2
      (pred_double p)))
      (fun _ -> IsNul)
      x

  (** val sub_mask : Big_int_Z.big_int -> Big_int_Z.big_int -> mask **)

  let rec sub_mask x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> double_mask (sub_mask p q))
        (fun q -> succ_double_mask (sub_mask p q))
        (fun _ -> IsPos (Big_int_Z.mult_int_big_int 2 p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun q -> double_mask (sub_mask p q))
        (fun _ -> IsPos (pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> IsNeg)
        (fun _ -> IsNeg)
        (fun _ -> IsNul)
        y)
      x

  (** val sub_mask_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> mask **)

  and sub_mask_carry x y =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun q -> double_mask (sub_mask p q))
        (fun _ -> IsPos (pred_double p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun q -> double_mask (sub_mask_carry p q))
        (fun q -> succ_double_mask (sub_mask_carry p q))
        (fun _ -> double_pred_mask p)
        y)
      (fun _ -> IsNeg)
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

  (** val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1 **)

  let rec iter f x n0 =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun n' -> f (iter f (iter f x n') n'))
      (fun n' -> iter f (iter f x n') n')
      (fun _ -> f x)
      n0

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

  (** val to_nat : Big_int_Z.big_int -> int **)

  let to_nat x =
    iter_op Coq__1.add x (Stdlib.Int.succ 0)

  (** val of_succ_nat : int -> Big_int_Z.big_int **)

  let rec of_succ_nat n0 =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> Big_int_Z.unit_big_int)
      (fun x -> succ (of_succ_nat x))
      n0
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

  (** val size : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let rec size p =
    (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
      (fun p0 -> succ (size p0))
      (fun p0 -> succ (size p0))
      (fun _ -> Big_int_Z.unit_big_int)
      p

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
  (** val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let succ_double x =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Big_int_Z.unit_big_int)
      (fun p ->
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x)) p))
      x

  (** val double : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let double n0 =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Big_int_Z.zero_big_int)
      (fun p -> (Big_int_Z.mult_int_big_int 2 p))
      n0

  (** val sub :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let sub = (fun n m -> Big_int_Z.max_big_int Big_int_Z.zero_big_int
  (Big_int_Z.sub_big_int n m))

  (** val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let compare = (fun x y -> let s = Big_int_Z.compare_big_int x y in
  if s = 0 then Eq else if s < 0 then Lt else Gt)

  (** val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> false
    | _ -> true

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
      let r' = succ_double r in
      if leb b r' then ((succ_double q), (sub r' b)) else ((double q), r'))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = double r in
      if leb b r' then ((succ_double q), (sub r' b)) else ((double q), r'))
      (fun _ ->
      (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
        (fun _ -> (Big_int_Z.zero_big_int, Big_int_Z.unit_big_int))
        (fun p ->
        (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
          (fun _ -> (Big_int_Z.zero_big_int,
          Big_int_Z.unit_big_int))
          (fun _ -> (Big_int_Z.zero_big_int,
          Big_int_Z.unit_big_int))
          (fun _ -> (Big_int_Z.unit_big_int, Big_int_Z.zero_big_int))
          p)
        b)
      a

  (** val succ : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let succ = Big_int_Z.succ_big_int

  (** val add :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let add = Big_int_Z.add_big_int

  (** val mul :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let mul = Big_int_Z.mult_big_int

  (** val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eqb n0 m =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ ->
      (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
        (fun _ -> true)
        (fun _ -> false)
        m)
      (fun p ->
      (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
        (fun _ -> false)
        (fun q -> Pos.eqb p q)
        m)
      n0

  (** val max :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let max = Big_int_Z.max_big_int

  (** val div2 : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let div2 n0 =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Big_int_Z.zero_big_int)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p -> p)
        (fun p -> p)
        (fun _ -> Big_int_Z.zero_big_int)
        p0)
      n0

  (** val log2 : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let log2 n0 =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Big_int_Z.zero_big_int)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p -> (Coq_Pos.size p))
        (fun p -> (Coq_Pos.size p))
        (fun _ -> Big_int_Z.zero_big_int)
        p0)
      n0

  (** val div_eucl :
      Big_int_Z.big_int -> Big_int_Z.big_int ->
      Big_int_Z.big_int * Big_int_Z.big_int **)

  let div_eucl = Big_int_Z.(fun x y ->
    if eq_big_int zero_big_int y then (zero_big_int, x) else
    quomod_big_int x y)

  (** val div :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let div = (fun a b -> if Big_int_Z.eq_big_int b Big_int_Z.zero_big_int
  then Big_int_Z.zero_big_int else Big_int_Z.div_big_int a b)

  (** val shiftr :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let shiftr = Big_int_Z.(fun x y -> shift_right_big_int x (int_of_big_int y))

  (** val to_nat : Big_int_Z.big_int -> int **)

  let to_nat a =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> 0)
      (fun p -> Pos.to_nat p)
      a

  (** val of_nat : int -> Big_int_Z.big_int **)

  let of_nat n0 =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> Big_int_Z.zero_big_int)
      (fun n' -> (Pos.of_succ_nat n'))
      n0
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l1 -> (f a) :: (map f l1)

(** val seq : int -> int -> int list **)

let rec seq start len =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun len0 -> start :: (seq (Stdlib.Int.succ start) len0))
    len

(** val nth : int -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n0 l0 default =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> match l0 with
              | [] -> default
              | x :: _ -> x)
    (fun m -> match l0 with
              | [] -> default
              | _ :: l' -> nth m l' default)
    n0

(** val firstn : int -> 'a1 list -> 'a1 list **)

let rec firstn n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun n1 -> match l0 with
               | [] -> []
               | a :: l1 -> a :: (firstn n1 l1))
    n0

(** val skipn : int -> 'a1 list -> 'a1 list **)

let rec skipn n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> l0)
    (fun n1 -> match l0 with
               | [] -> []
               | _ :: l1 -> skipn n1 l1)
    n0

(** val hd : 'a1 -> 'a1 list -> 'a1 **)

let hd default = function
| [] -> default
| x :: _ -> x

(** val tl : 'a1 list -> 'a1 list **)

let tl = function
| [] -> []
| _ :: l' -> l'

(** val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool **)

let rec in_dec h a = function
| [] -> false
| y :: l1 -> let s = h y a in if s then true else in_dec h a l1

(** val nth_error : 'a1 list -> int -> 'a1 option **)

let rec nth_error l0 n0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> match l0 with
              | [] -> None
              | x :: _ -> Some x)
    (fun n1 -> match l0 with
               | [] -> None
               | _ :: l' -> nth_error l' n1)
    n0

(** val last : 'a1 list -> 'a1 -> 'a1 **)

let rec last l0 d =
  match l0 with
  | [] -> d
  | a :: l' -> (match l' with
                | [] -> a
                | _ :: _ -> last l' d)

(** val rev : 'a1 list -> 'a1 list **)

let rec rev = function
| [] -> []
| x :: l' -> app (rev l') (x :: [])

(** val rev_append : 'a1 list -> 'a1 list -> 'a1 list **)

let rec rev_append l0 l' =
  match l0 with
  | [] -> l'
  | a :: l1 -> rev_append l1 (a :: l')

(** val concat : 'a1 list list -> 'a1 list **)

let rec concat = function
| [] -> []
| x :: l1 -> app x (concat l1)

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
| x :: tl0 -> if f x then Some x else find f tl0

(** val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec combine l0 l' =
  match l0 with
  | [] -> []
  | x :: tl0 ->
    (match l' with
     | [] -> []
     | y :: tl' -> (x, y) :: (combine tl0 tl'))

(** val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec nodup decA = function
| [] -> []
| x :: xs -> if in_dec decA x xs then nodup decA xs else x :: (nodup decA xs)

(** val list_sum : int list -> int **)

let list_sum l0 =
  fold_right add 0 l0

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

  (** val pow_pos :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let pow_pos z0 =
    Pos.iter (mul z0) Big_int_Z.unit_big_int

  (** val pow :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let pow x y =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.unit_big_int)
      (fun p -> pow_pos x p)
      (fun _ -> Big_int_Z.zero_big_int)
      y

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

  (** val min :
      Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

  let min = Big_int_Z.min_big_int

  (** val to_nat : Big_int_Z.big_int -> int **)

  let to_nat z0 =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> 0)
      (fun p -> Pos.to_nat p)
      (fun _ -> 0)
      z0

  (** val of_N : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let of_N = (fun p -> p)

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

  (** val geb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let geb x y =
    match compare x y with
    | Lt -> false
    | _ -> true

  (** val gtb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let gtb x y =
    match compare x y with
    | Gt -> true
    | _ -> false

  (** val abs : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let abs = Big_int_Z.abs_big_int

  (** val to_N : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let to_N = Big_int_Z.(fun p -> if sign_big_int p < 0 then zero_big_int else p)

  (** val log2 : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let log2 z0 =
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.zero_big_int)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p -> (Coq_Pos.size p))
        (fun p -> (Coq_Pos.size p))
        (fun _ -> Big_int_Z.zero_big_int)
        p0)
      (fun _ -> Big_int_Z.zero_big_int)
      z0

  (** val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eq_dec = Big_int_Z.eq_big_int
 end

(** val zero : char **)

let zero = '\000'

(** val one : char **)

let one = '\001'

(** val shift : bool -> char -> char **)

let shift = fun b c -> Char.chr (((Char.code c) lsl 1) land 255 + if b then 1 else 0)

(** val ascii_of_pos : Big_int_Z.big_int -> char **)

let ascii_of_pos =
  let rec loop n0 p =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> zero)
      (fun n' ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p' -> shift true (loop n' p'))
        (fun p' -> shift false (loop n' p'))
        (fun _ -> one)
        p)
      n0
  in loop (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       0))))))))

(** val ascii_of_N : Big_int_Z.big_int -> char **)

let ascii_of_N n0 =
  (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
    (fun _ -> zero)
    (fun p -> ascii_of_pos p)
    n0

(** val ascii_of_nat : int -> char **)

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

(** val nat_of_ascii : char -> int **)

let nat_of_ascii a =
  N.to_nat (n_of_ascii a)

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

(** val ty_eq_dec : ty -> ty -> bool **)

let rec ty_eq_dec t0 x =
  match t0 with
  | TUnit -> (match x with
              | TUnit -> true
              | _ -> false)
  | TBool -> (match x with
              | TBool -> true
              | _ -> false)
  | TInt -> (match x with
             | TInt -> true
             | _ -> false)
  | TStr -> (match x with
             | TStr -> true
             | _ -> false)
  | TProd (a, b) ->
    (match x with
     | TProd (a0, b0) -> if ty_eq_dec a a0 then ty_eq_dec b b0 else false
     | _ -> false)
  | TSum (a, b) ->
    (match x with
     | TSum (a0, b0) -> if ty_eq_dec a a0 then ty_eq_dec b b0 else false
     | _ -> false)
  | TList a -> (match x with
                | TList a0 -> ty_eq_dec a a0
                | _ -> false)

(** val value_eq_dec : value -> value -> bool **)

let rec value_eq_dec v x =
  match v with
  | VUnit -> (match x with
              | VUnit -> true
              | _ -> false)
  | VBool b -> (match x with
                | VBool b0 -> bool_dec b b0
                | _ -> false)
  | VInt z0 -> (match x with
                | VInt z1 -> Z.eq_dec z0 z1
                | _ -> false)
  | VStr s -> (match x with
               | VStr s0 -> String.equal s s0
               | _ -> false)
  | VPair (a, b) ->
    (match x with
     | VPair (a0, b0) ->
       if value_eq_dec a a0 then value_eq_dec b b0 else false
     | _ -> false)
  | VInl a -> (match x with
               | VInl a0 -> value_eq_dec a a0
               | _ -> false)
  | VInr a -> (match x with
               | VInr a0 -> value_eq_dec a a0
               | _ -> false)
  | VNil -> (match x with
             | VNil -> true
             | _ -> false)
  | VCons (h, t0) ->
    (match x with
     | VCons (h0, t1) ->
       if value_eq_dec h h0 then value_eq_dec t0 t1 else false
     | _ -> false)

(** val ty_eqb : ty -> ty -> bool **)

let ty_eqb a b =
  if ty_eq_dec a b then true else false

(** val value_eqb : value -> value -> bool **)

let value_eqb a b =
  if value_eq_dec a b then true else false

(** val check_value : value -> ty -> bool **)

let rec check_value v t0 =
  match v with
  | VUnit -> (match t0 with
              | TUnit -> true
              | _ -> false)
  | VBool _ -> (match t0 with
                | TBool -> true
                | _ -> false)
  | VInt _ -> (match t0 with
               | TInt -> true
               | _ -> false)
  | VStr _ -> (match t0 with
               | TStr -> true
               | _ -> false)
  | VPair (a, b) ->
    (match t0 with
     | TProd (ta, tb) -> (&&) (check_value a ta) (check_value b tb)
     | _ -> false)
  | VInl a -> (match t0 with
               | TSum (ta, _) -> check_value a ta
               | _ -> false)
  | VInr b -> (match t0 with
               | TSum (_, tb) -> check_value b tb
               | _ -> false)
  | VNil -> (match t0 with
             | TList _ -> true
             | _ -> false)
  | VCons (h, tl0) ->
    (match t0 with
     | TList te -> (&&) (check_value h te) (check_value tl0 t0)
     | _ -> false)

(** val check_values : value list -> ty list -> bool **)

let rec check_values vs ts =
  match vs with
  | [] -> (match ts with
           | [] -> true
           | _ :: _ -> false)
  | v :: vs' ->
    (match ts with
     | [] -> false
     | t0 :: ts' -> (&&) (check_value v t0) (check_values vs' ts'))

(** val lookup : (string * 'a1) list -> string -> 'a1 option **)

let rec lookup l0 x =
  match l0 with
  | [] -> None
  | p :: l' ->
    let (y, a) = p in
    if (fun (a : string) b -> a == b || String.equal a b) x y
    then Some a
    else lookup l' x

type 'x compare0 =
| LT
| EQ
| GT

module type Coq_OrderedType =
 sig
  type t

  val compare : t -> t -> t compare0

  val eq_dec : t -> t -> bool
 end

module Coq_OrderedTypeFacts =
 functor (O:Coq_OrderedType) ->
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
 functor (O:Coq_OrderedType) ->
 struct
  module MO = Coq_OrderedTypeFacts(O)
 end

module MakeListOrdering =
 functor (O:OrderedType) ->
 struct
  module MO = OrderedTypeFacts(O)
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

type color =
| Red
| Black

module Color =
 struct
  type t = color
 end

module Make =
 functor (X:OrderedType) ->
 struct
  module Raw =
   struct
    type elt = X.t

    type tree =
    | Leaf
    | Node of Color.t * tree * X.t * tree

    (** val empty : tree **)

    let empty =
      Leaf

    (** val is_empty : tree -> bool **)

    let is_empty = function
    | Leaf -> true
    | Node (_, _, _, _) -> false

    (** val mem : X.t -> tree -> bool **)

    let rec mem x = function
    | Leaf -> false
    | Node (_, l0, k, r) ->
      (match X.compare x k with
       | Eq -> true
       | Lt -> mem x l0
       | Gt -> mem x r)

    (** val min_elt : tree -> elt option **)

    let rec min_elt = function
    | Leaf -> None
    | Node (_, l0, x, _) ->
      (match l0 with
       | Leaf -> Some x
       | Node (_, _, _, _) -> min_elt l0)

    (** val max_elt : tree -> elt option **)

    let rec max_elt = function
    | Leaf -> None
    | Node (_, _, x, r) ->
      (match r with
       | Leaf -> Some x
       | Node (_, _, _, _) -> max_elt r)

    (** val choose : tree -> elt option **)

    let choose =
      min_elt

    (** val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1 **)

    let rec fold f t0 base =
      match t0 with
      | Leaf -> base
      | Node (_, l0, x, r) -> fold f r (f x (fold f l0 base))

    (** val elements_aux : X.t list -> tree -> X.t list **)

    let rec elements_aux acc = function
    | Leaf -> acc
    | Node (_, l0, x, r) -> elements_aux (x :: (elements_aux acc r)) l0

    (** val elements : tree -> X.t list **)

    let elements =
      elements_aux []

    (** val rev_elements_aux : X.t list -> tree -> X.t list **)

    let rec rev_elements_aux acc = function
    | Leaf -> acc
    | Node (_, l0, x, r) ->
      rev_elements_aux (x :: (rev_elements_aux acc l0)) r

    (** val rev_elements : tree -> X.t list **)

    let rev_elements =
      rev_elements_aux []

    (** val cardinal : tree -> int **)

    let rec cardinal = function
    | Leaf -> 0
    | Node (_, l0, _, r) -> Stdlib.Int.succ (add (cardinal l0) (cardinal r))

    (** val maxdepth : tree -> int **)

    let rec maxdepth = function
    | Leaf -> 0
    | Node (_, l0, _, r) ->
      Stdlib.Int.succ (Stdlib.max (maxdepth l0) (maxdepth r))

    (** val mindepth : tree -> int **)

    let rec mindepth = function
    | Leaf -> 0
    | Node (_, l0, _, r) ->
      Stdlib.Int.succ (Stdlib.min (mindepth l0) (mindepth r))

    (** val for_all : (elt -> bool) -> tree -> bool **)

    let rec for_all f = function
    | Leaf -> true
    | Node (_, l0, x, r) ->
      if if f x then for_all f l0 else false then for_all f r else false

    (** val exists_ : (elt -> bool) -> tree -> bool **)

    let rec exists_ f = function
    | Leaf -> false
    | Node (_, l0, x, r) ->
      if if f x then true else exists_ f l0 then true else exists_ f r

    type enumeration =
    | End
    | More of elt * tree * enumeration

    (** val cons : tree -> enumeration -> enumeration **)

    let rec cons s e =
      match s with
      | Leaf -> e
      | Node (_, l0, x, r) -> cons l0 (More (x, r, e))

    (** val compare_more :
        X.t -> (enumeration -> comparison) -> enumeration -> comparison **)

    let compare_more x1 cont0 = function
    | End -> Gt
    | More (x2, r2, e3) ->
      (match X.compare x1 x2 with
       | Eq -> cont0 (cons r2 e3)
       | x -> x)

    (** val compare_cont :
        tree -> (enumeration -> comparison) -> enumeration -> comparison **)

    let rec compare_cont s1 cont0 e2 =
      match s1 with
      | Leaf -> cont0 e2
      | Node (_, l1, x1, r1) ->
        compare_cont l1 (compare_more x1 (compare_cont r1 cont0)) e2

    (** val compare_end : enumeration -> comparison **)

    let compare_end = function
    | End -> Eq
    | More (_, _, _) -> Lt

    (** val compare : tree -> tree -> comparison **)

    let compare s1 s2 =
      compare_cont s1 compare_end (cons s2 End)

    (** val equal : tree -> tree -> bool **)

    let equal s1 s2 =
      match compare s1 s2 with
      | Eq -> true
      | _ -> false

    (** val subsetl : (tree -> bool) -> X.t -> tree -> bool **)

    let rec subsetl subset_l1 x1 s2 = match s2 with
    | Leaf -> false
    | Node (_, l2, x2, r2) ->
      (match X.compare x1 x2 with
       | Eq -> subset_l1 l2
       | Lt -> subsetl subset_l1 x1 l2
       | Gt -> if mem x1 r2 then subset_l1 s2 else false)

    (** val subsetr : (tree -> bool) -> X.t -> tree -> bool **)

    let rec subsetr subset_r1 x1 s2 = match s2 with
    | Leaf -> false
    | Node (_, l2, x2, r2) ->
      (match X.compare x1 x2 with
       | Eq -> subset_r1 r2
       | Lt -> if mem x1 l2 then subset_r1 s2 else false
       | Gt -> subsetr subset_r1 x1 r2)

    (** val subset : tree -> tree -> bool **)

    let rec subset s1 s2 =
      match s1 with
      | Leaf -> true
      | Node (_, l1, x1, r1) ->
        (match s2 with
         | Leaf -> false
         | Node (_, l2, x2, r2) ->
           (match X.compare x1 x2 with
            | Eq -> if subset l1 l2 then subset r1 r2 else false
            | Lt -> if subsetl (subset l1) x1 l2 then subset r1 s2 else false
            | Gt -> if subsetr (subset r1) x1 r2 then subset l1 s2 else false))

    type t = tree

    (** val singleton : elt -> tree **)

    let singleton k =
      Node (Black, Leaf, k, Leaf)

    (** val makeBlack : tree -> tree **)

    let makeBlack = function
    | Leaf -> Leaf
    | Node (_, a, x, b) -> Node (Black, a, x, b)

    (** val makeRed : tree -> tree **)

    let makeRed = function
    | Leaf -> Leaf
    | Node (_, a, x, b) -> Node (Red, a, x, b)

    (** val lbal : tree -> X.t -> tree -> tree **)

    let lbal l0 k r =
      match l0 with
      | Leaf -> Node (Black, l0, k, r)
      | Node (t0, a, x, c) ->
        (match t0 with
         | Red ->
           (match a with
            | Leaf ->
              (match c with
               | Leaf -> Node (Black, l0, k, r)
               | Node (t1, b, y, c0) ->
                 (match t1 with
                  | Red ->
                    Node (Red, (Node (Black, a, x, b)), y, (Node (Black, c0,
                      k, r)))
                  | Black -> Node (Black, l0, k, r)))
            | Node (t1, a0, x0, b) ->
              (match t1 with
               | Red ->
                 Node (Red, (Node (Black, a0, x0, b)), x, (Node (Black, c, k,
                   r)))
               | Black ->
                 (match c with
                  | Leaf -> Node (Black, l0, k, r)
                  | Node (t2, b0, y, c0) ->
                    (match t2 with
                     | Red ->
                       Node (Red, (Node (Black, a, x, b0)), y, (Node (Black,
                         c0, k, r)))
                     | Black -> Node (Black, l0, k, r)))))
         | Black -> Node (Black, l0, k, r))

    (** val rbal : tree -> X.t -> tree -> tree **)

    let rbal l0 k r = match r with
    | Leaf -> Node (Black, l0, k, r)
    | Node (t0, b, y, d) ->
      (match t0 with
       | Red ->
         (match b with
          | Leaf ->
            (match d with
             | Leaf -> Node (Black, l0, k, r)
             | Node (t1, c, z0, d0) ->
               (match t1 with
                | Red ->
                  Node (Red, (Node (Black, l0, k, b)), y, (Node (Black, c,
                    z0, d0)))
                | Black -> Node (Black, l0, k, r)))
          | Node (t1, b0, y0, c) ->
            (match t1 with
             | Red ->
               Node (Red, (Node (Black, l0, k, b0)), y0, (Node (Black, c, y,
                 d)))
             | Black ->
               (match d with
                | Leaf -> Node (Black, l0, k, r)
                | Node (t2, c0, z0, d0) ->
                  (match t2 with
                   | Red ->
                     Node (Red, (Node (Black, l0, k, b)), y, (Node (Black,
                       c0, z0, d0)))
                   | Black -> Node (Black, l0, k, r)))))
       | Black -> Node (Black, l0, k, r))

    (** val rbal' : tree -> X.t -> tree -> tree **)

    let rbal' l0 k r = match r with
    | Leaf -> Node (Black, l0, k, r)
    | Node (t0, b, z0, d) ->
      (match t0 with
       | Red ->
         (match b with
          | Leaf ->
            (match d with
             | Leaf -> Node (Black, l0, k, r)
             | Node (t1, c, z1, d0) ->
               (match t1 with
                | Red ->
                  Node (Red, (Node (Black, l0, k, b)), z0, (Node (Black, c,
                    z1, d0)))
                | Black -> Node (Black, l0, k, r)))
          | Node (t1, b0, y, c) ->
            (match t1 with
             | Red ->
               (match d with
                | Leaf ->
                  Node (Red, (Node (Black, l0, k, b0)), y, (Node (Black, c,
                    z0, d)))
                | Node (t2, c0, z1, d0) ->
                  (match t2 with
                   | Red ->
                     Node (Red, (Node (Black, l0, k, b)), z0, (Node (Black,
                       c0, z1, d0)))
                   | Black ->
                     Node (Red, (Node (Black, l0, k, b0)), y, (Node (Black,
                       c, z0, d)))))
             | Black ->
               (match d with
                | Leaf -> Node (Black, l0, k, r)
                | Node (t2, c0, z1, d0) ->
                  (match t2 with
                   | Red ->
                     Node (Red, (Node (Black, l0, k, b)), z0, (Node (Black,
                       c0, z1, d0)))
                   | Black -> Node (Black, l0, k, r)))))
       | Black -> Node (Black, l0, k, r))

    (** val lbalS : tree -> X.t -> tree -> tree **)

    let lbalS l0 k r =
      match l0 with
      | Leaf ->
        (match r with
         | Leaf -> Node (Red, l0, k, r)
         | Node (t0, a, z0, c) ->
           (match t0 with
            | Red ->
              (match a with
               | Leaf -> Node (Red, l0, k, r)
               | Node (t1, a0, y, b) ->
                 (match t1 with
                  | Red -> Node (Red, l0, k, r)
                  | Black ->
                    Node (Red, (Node (Black, l0, k, a0)), y,
                      (rbal' b z0 (makeRed c)))))
            | Black -> rbal' l0 k (Node (Red, a, z0, c))))
      | Node (t0, a, x, b) ->
        (match t0 with
         | Red -> Node (Red, (Node (Black, a, x, b)), k, r)
         | Black ->
           (match r with
            | Leaf -> Node (Red, l0, k, r)
            | Node (t1, a0, z0, c) ->
              (match t1 with
               | Red ->
                 (match a0 with
                  | Leaf -> Node (Red, l0, k, r)
                  | Node (t2, a1, y, b0) ->
                    (match t2 with
                     | Red -> Node (Red, l0, k, r)
                     | Black ->
                       Node (Red, (Node (Black, l0, k, a1)), y,
                         (rbal' b0 z0 (makeRed c)))))
               | Black -> rbal' l0 k (Node (Red, a0, z0, c)))))

    (** val rbalS : tree -> X.t -> tree -> tree **)

    let rbalS l0 k r = match r with
    | Leaf ->
      (match l0 with
       | Leaf -> Node (Red, l0, k, r)
       | Node (t0, a, x, b) ->
         (match t0 with
          | Red ->
            (match b with
             | Leaf -> Node (Red, l0, k, r)
             | Node (t1, b0, y, c) ->
               (match t1 with
                | Red -> Node (Red, l0, k, r)
                | Black ->
                  Node (Red, (lbal (makeRed a) x b0), y, (Node (Black, c, k,
                    r)))))
          | Black -> lbal (Node (Red, a, x, b)) k r))
    | Node (t0, b, y, c) ->
      (match t0 with
       | Red -> Node (Red, l0, k, (Node (Black, b, y, c)))
       | Black ->
         (match l0 with
          | Leaf -> Node (Red, l0, k, r)
          | Node (t1, a, x, b0) ->
            (match t1 with
             | Red ->
               (match b0 with
                | Leaf -> Node (Red, l0, k, r)
                | Node (t2, b1, y0, c0) ->
                  (match t2 with
                   | Red -> Node (Red, l0, k, r)
                   | Black ->
                     Node (Red, (lbal (makeRed a) x b1), y0, (Node (Black,
                       c0, k, r)))))
             | Black -> lbal (Node (Red, a, x, b0)) k r)))

    (** val ins : X.t -> tree -> tree **)

    let rec ins x s = match s with
    | Leaf -> Node (Red, Leaf, x, Leaf)
    | Node (c, l0, y, r) ->
      (match X.compare x y with
       | Eq -> s
       | Lt ->
         (match c with
          | Red -> Node (Red, (ins x l0), y, r)
          | Black -> lbal (ins x l0) y r)
       | Gt ->
         (match c with
          | Red -> Node (Red, l0, y, (ins x r))
          | Black -> rbal l0 y (ins x r)))

    (** val add : X.t -> tree -> tree **)

    let add x s =
      makeBlack (ins x s)

    (** val append : tree -> tree -> tree **)

    let rec append l0 = match l0 with
    | Leaf -> (fun r -> r)
    | Node (lc, ll, lx, lr) ->
      let rec append_l r = match r with
      | Leaf -> l0
      | Node (rc, rl, rx, rr) ->
        (match lc with
         | Red ->
           (match rc with
            | Red ->
              let lrl = append lr rl in
              (match lrl with
               | Leaf -> Node (Red, ll, lx, (Node (Red, lrl, rx, rr)))
               | Node (t0, lr', x, rl') ->
                 (match t0 with
                  | Red ->
                    Node (Red, (Node (Red, ll, lx, lr')), x, (Node (Red, rl',
                      rx, rr)))
                  | Black -> Node (Red, ll, lx, (Node (Red, lrl, rx, rr)))))
            | Black -> Node (Red, ll, lx, (append lr r)))
         | Black ->
           (match rc with
            | Red -> Node (Red, (append_l rl), rx, rr)
            | Black ->
              let lrl = append lr rl in
              (match lrl with
               | Leaf -> lbalS ll lx (Node (Black, lrl, rx, rr))
               | Node (t0, lr', x, rl') ->
                 (match t0 with
                  | Red ->
                    Node (Red, (Node (Black, ll, lx, lr')), x, (Node (Black,
                      rl', rx, rr)))
                  | Black -> lbalS ll lx (Node (Black, lrl, rx, rr))))))
      in append_l

    (** val del : X.t -> tree -> tree **)

    let rec del x = function
    | Leaf -> Leaf
    | Node (_, a, y, b) ->
      (match X.compare x y with
       | Eq -> append a b
       | Lt ->
         (match a with
          | Leaf -> Node (Red, (del x a), y, b)
          | Node (t1, _, _, _) ->
            (match t1 with
             | Red -> Node (Red, (del x a), y, b)
             | Black -> lbalS (del x a) y b))
       | Gt ->
         (match b with
          | Leaf -> Node (Red, a, y, (del x b))
          | Node (t1, _, _, _) ->
            (match t1 with
             | Red -> Node (Red, a, y, (del x b))
             | Black -> rbalS a y (del x b))))

    (** val remove : X.t -> tree -> tree **)

    let remove x t0 =
      makeBlack (del x t0)

    (** val delmin : tree -> elt -> tree -> elt * tree **)

    let rec delmin l0 x r =
      match l0 with
      | Leaf -> (x, r)
      | Node (lc, ll, lx, lr) ->
        let (k, l') = delmin ll lx lr in
        (match lc with
         | Red -> (k, (Node (Red, l', x, r)))
         | Black -> (k, (lbalS l' x r)))

    (** val remove_min : tree -> (elt * tree) option **)

    let remove_min = function
    | Leaf -> None
    | Node (_, l0, x, r) ->
      let (k, t1) = delmin l0 x r in Some (k, (makeBlack t1))

    (** val bogus : tree * elt list **)

    let bogus =
      (Leaf, [])

    (** val treeify_zero : elt list -> tree * elt list **)

    let treeify_zero acc =
      (Leaf, acc)

    (** val treeify_one : elt list -> tree * elt list **)

    let treeify_one = function
    | [] -> bogus
    | x :: acc0 -> ((Node (Red, Leaf, x, Leaf)), acc0)

    (** val treeify_cont :
        (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
        list -> tree * elt list **)

    let treeify_cont f g acc =
      let (l0, l1) = f acc in
      (match l1 with
       | [] -> bogus
       | x :: acc0 ->
         let (r, acc1) = g acc0 in ((Node (Black, l0, x, r)), acc1))

    (** val treeify_aux :
        bool -> Big_int_Z.big_int -> elt list -> tree * elt list **)

    let rec treeify_aux pred0 n0 =
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun n1 ->
        treeify_cont (treeify_aux false n1) (treeify_aux pred0 n1))
        (fun n1 ->
        treeify_cont (treeify_aux pred0 n1) (treeify_aux true n1))
        (fun _ -> if pred0 then treeify_zero else treeify_one)
        n0

    (** val plength_aux :
        elt list -> Big_int_Z.big_int -> Big_int_Z.big_int **)

    let rec plength_aux l0 p =
      match l0 with
      | [] -> p
      | _ :: l1 -> plength_aux l1 (Coq_Pos.succ p)

    (** val plength : elt list -> Big_int_Z.big_int **)

    let plength l0 =
      plength_aux l0 Big_int_Z.unit_big_int

    (** val treeify : elt list -> tree **)

    let treeify l0 =
      fst (treeify_aux true (plength l0) l0)

    (** val filter_aux : (elt -> bool) -> tree -> X.t list -> X.t list **)

    let rec filter_aux f s acc =
      match s with
      | Leaf -> acc
      | Node (_, l0, k, r) ->
        let acc0 = filter_aux f r acc in
        if f k then filter_aux f l0 (k :: acc0) else filter_aux f l0 acc0

    (** val filter : (elt -> bool) -> t -> t **)

    let filter f s =
      treeify (filter_aux f s [])

    (** val partition_aux :
        (elt -> bool) -> tree -> X.t list -> X.t list -> X.t list * X.t list **)

    let rec partition_aux f s acc1 acc2 =
      match s with
      | Leaf -> (acc1, acc2)
      | Node (_, sl, k, sr) ->
        let (acc3, acc4) = partition_aux f sr acc1 acc2 in
        if f k
        then partition_aux f sl (k :: acc3) acc4
        else partition_aux f sl acc3 (k :: acc4)

    (** val partition : (elt -> bool) -> t -> t * t **)

    let partition f s =
      let (ok, ko) = partition_aux f s [] [] in ((treeify ok), (treeify ko))

    (** val union_list : elt list -> elt list -> elt list -> elt list **)

    let rec union_list l1 = match l1 with
    | [] -> rev_append
    | x :: l1' ->
      let rec union_l1 l2 acc =
        match l2 with
        | [] -> rev_append l1 acc
        | y :: l2' ->
          (match X.compare x y with
           | Eq -> union_list l1' l2' (x :: acc)
           | Lt -> union_l1 l2' (y :: acc)
           | Gt -> union_list l1' l2 (x :: acc))
      in union_l1

    (** val linear_union : tree -> tree -> tree **)

    let linear_union s1 s2 =
      treeify (union_list (rev_elements s1) (rev_elements s2) [])

    (** val inter_list : X.t list -> elt list -> elt list -> elt list **)

    let rec inter_list = function
    | [] -> (fun _ acc -> acc)
    | x :: l1' ->
      let rec inter_l1 l2 acc =
        match l2 with
        | [] -> acc
        | y :: l2' ->
          (match X.compare x y with
           | Eq -> inter_list l1' l2' (x :: acc)
           | Lt -> inter_l1 l2' acc
           | Gt -> inter_list l1' l2 acc)
      in inter_l1

    (** val linear_inter : tree -> tree -> tree **)

    let linear_inter s1 s2 =
      treeify (inter_list (rev_elements s1) (rev_elements s2) [])

    (** val diff_list : elt list -> elt list -> elt list -> elt list **)

    let rec diff_list l1 = match l1 with
    | [] -> (fun _ acc -> acc)
    | x :: l1' ->
      let rec diff_l1 l2 acc =
        match l2 with
        | [] -> rev_append l1 acc
        | y :: l2' ->
          (match X.compare x y with
           | Eq -> diff_list l1' l2' acc
           | Lt -> diff_l1 l2' acc
           | Gt -> diff_list l1' l2 (x :: acc))
      in diff_l1

    (** val linear_diff : tree -> tree -> tree **)

    let linear_diff s1 s2 =
      treeify (diff_list (rev_elements s1) (rev_elements s2) [])

    (** val skip_red : tree -> tree **)

    let skip_red t0 = match t0 with
    | Leaf -> t0
    | Node (t1, t', _, _) -> (match t1 with
                              | Red -> t'
                              | Black -> t0)

    (** val skip_black : tree -> tree **)

    let skip_black t0 =
      match skip_red t0 with
      | Leaf -> Leaf
      | Node (t1, t', t2, t3) ->
        (match t1 with
         | Red -> Node (Red, t', t2, t3)
         | Black -> t')

    (** val compare_height : tree -> tree -> tree -> tree -> comparison **)

    let rec compare_height s1x s1 s2 s2x =
      match skip_red s1x with
      | Leaf ->
        (match skip_red s1 with
         | Leaf ->
           (match skip_red s2x with
            | Leaf -> Eq
            | Node (_, _, _, _) -> Lt)
         | Node (_, s1', _, _) ->
           (match skip_red s2 with
            | Leaf -> Eq
            | Node (_, s2', _, _) ->
              (match skip_red s2x with
               | Leaf -> Eq
               | Node (_, s2x', _, _) ->
                 compare_height Leaf s1' s2' (skip_black s2x'))))
      | Node (_, s1x', _, _) ->
        (match skip_red s1 with
         | Leaf ->
           (match skip_red s2 with
            | Leaf ->
              (match skip_red s2x with
               | Leaf -> Gt
               | Node (_, _, _, _) -> Lt)
            | Node (_, _, _, _) ->
              (match skip_red s2x with
               | Leaf -> Eq
               | Node (_, _, _, _) -> Lt))
         | Node (_, s1', _, _) ->
           (match skip_red s2 with
            | Leaf -> Gt
            | Node (_, s2', _, _) ->
              (match skip_red s2x with
               | Leaf -> compare_height (skip_black s1x') s1' s2' Leaf
               | Node (_, s2x', _, _) ->
                 compare_height (skip_black s1x') s1' s2' (skip_black s2x'))))

    (** val union : t -> t -> t **)

    let union t1 t2 =
      match compare_height t1 t1 t2 t2 with
      | Eq -> linear_union t1 t2
      | Lt -> fold add t1 t2
      | Gt -> fold add t2 t1

    (** val diff : t -> t -> t **)

    let diff t1 t2 =
      match compare_height t1 t1 t2 t2 with
      | Eq -> linear_diff t1 t2
      | Lt -> filter (fun k -> negb (mem k t2)) t1
      | Gt -> fold remove t2 t1

    (** val inter : t -> t -> t **)

    let inter t1 t2 =
      match compare_height t1 t1 t2 t2 with
      | Eq -> linear_inter t1 t2
      | Lt -> filter (fun k -> mem k t2) t1
      | Gt -> filter (fun k -> mem k t1) t2

    (** val ltb_tree : X.t -> tree -> bool **)

    let rec ltb_tree x = function
    | Leaf -> true
    | Node (_, l0, y, r) ->
      (match X.compare x y with
       | Gt -> (&&) (ltb_tree x l0) (ltb_tree x r)
       | _ -> false)

    (** val gtb_tree : X.t -> tree -> bool **)

    let rec gtb_tree x = function
    | Leaf -> true
    | Node (_, l0, y, r) ->
      (match X.compare x y with
       | Lt -> (&&) (gtb_tree x l0) (gtb_tree x r)
       | _ -> false)

    (** val isok : tree -> bool **)

    let rec isok = function
    | Leaf -> true
    | Node (_, l0, x, r) ->
      (&&) ((&&) ((&&) (isok l0) (isok r)) (ltb_tree x l0)) (gtb_tree x r)

    module MX = OrderedTypeFacts(X)

    module L = MakeListOrdering(X)

    (** val flatten_e : enumeration -> elt list **)

    let rec flatten_e = function
    | End -> []
    | More (x, t0, r) -> x :: (app (elements t0) (flatten_e r))

    (** val rcase :
        (tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1 **)

    let rcase f g t0 = match t0 with
    | Leaf -> g t0
    | Node (t1, a, x, b) -> (match t1 with
                             | Red -> f a x b
                             | Black -> g t0)

    (** val rrcase :
        (tree -> X.t -> tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree
        -> 'a1 **)

    let rrcase f g t0 = match t0 with
    | Leaf -> g t0
    | Node (t1, a, x, c) ->
      (match t1 with
       | Red ->
         (match a with
          | Leaf ->
            (match c with
             | Leaf -> g t0
             | Node (t2, b, y, c0) ->
               (match t2 with
                | Red -> f a x b y c0
                | Black -> g t0))
          | Node (t2, a0, x0, b) ->
            (match t2 with
             | Red -> f a0 x0 b x c
             | Black ->
               (match c with
                | Leaf -> g t0
                | Node (t3, b0, y, c0) ->
                  (match t3 with
                   | Red -> f a x b0 y c0
                   | Black -> g t0))))
       | Black -> g t0)

    (** val rrcase' :
        (tree -> X.t -> tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree
        -> 'a1 **)

    let rrcase' f g t0 = match t0 with
    | Leaf -> g t0
    | Node (t1, a, y, c) ->
      (match t1 with
       | Red ->
         (match a with
          | Leaf ->
            (match c with
             | Leaf -> g t0
             | Node (t2, b, y0, c0) ->
               (match t2 with
                | Red -> f a y b y0 c0
                | Black -> g t0))
          | Node (t2, a0, x, b) ->
            (match t2 with
             | Red ->
               (match c with
                | Leaf -> f a0 x b y c
                | Node (t3, b0, y0, c0) ->
                  (match t3 with
                   | Red -> f a y b0 y0 c0
                   | Black -> f a0 x b y c))
             | Black ->
               (match c with
                | Leaf -> g t0
                | Node (t3, b0, y0, c0) ->
                  (match t3 with
                   | Red -> f a y b0 y0 c0
                   | Black -> g t0))))
       | Black -> g t0)
   end

  module E =
   struct
    type t = X.t

    (** val compare : t -> t -> comparison **)

    let compare =
      X.compare

    (** val eq_dec : t -> t -> bool **)

    let eq_dec =
      X.eq_dec
   end

  type elt = X.t

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  (** val this : t_ -> Raw.t **)

  let this t0 =
    t0

  type t = t_

  (** val mem : elt -> t -> bool **)

  let mem =
    Raw.mem

  (** val add : elt -> t -> t **)

  let add =
    Raw.add

  (** val remove : elt -> t -> t **)

  let remove =
    Raw.remove

  (** val singleton : elt -> t **)

  let singleton =
    Raw.singleton

  (** val union : t -> t -> t **)

  let union =
    Raw.union

  (** val inter : t -> t -> t **)

  let inter =
    Raw.inter

  (** val diff : t -> t -> t **)

  let diff =
    Raw.diff

  (** val equal : t -> t -> bool **)

  let equal =
    Raw.equal

  (** val subset : t -> t -> bool **)

  let subset =
    Raw.subset

  (** val empty : t **)

  let empty =
    Raw.empty

  (** val is_empty : t -> bool **)

  let is_empty =
    Raw.is_empty

  (** val elements : t -> elt list **)

  let elements =
    Raw.elements

  (** val choose : t -> elt option **)

  let choose =
    Raw.choose

  (** val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1 **)

  let fold =
    Raw.fold

  (** val cardinal : t -> int **)

  let cardinal =
    Raw.cardinal

  (** val filter : (elt -> bool) -> t -> t **)

  let filter =
    Raw.filter

  (** val for_all : (elt -> bool) -> t -> bool **)

  let for_all =
    Raw.for_all

  (** val exists_ : (elt -> bool) -> t -> bool **)

  let exists_ =
    Raw.exists_

  (** val partition : (elt -> bool) -> t -> t * t **)

  let partition f s =
    let p = Raw.partition f s in ((fst p), (snd p))

  (** val eq_dec : t -> t -> bool **)

  let eq_dec s0 s'0 =
    let b = Raw.equal s0 s'0 in if b then true else false

  (** val compare : t -> t -> comparison **)

  let compare =
    Raw.compare

  (** val min_elt : t -> elt option **)

  let min_elt =
    Raw.min_elt

  (** val max_elt : t -> elt option **)

  let max_elt =
    Raw.max_elt

  (** val mk_opt_t : (elt * Raw.t) option -> (elt * t) option **)

  let mk_opt_t = function
  | Some p -> let (k, s') = p in Some (k, s')
  | None -> None

  (** val remove_min : t_ -> (elt * t) option **)

  let remove_min s =
    mk_opt_t (Raw.remove_min s)
 end

module Sort =
 functor (X:TotalLeBool') ->
 struct
  (** val merge : X.t list -> X.t list -> X.t list **)

  let rec merge l1 l2 =
    let rec merge_aux l3 =
      match l1 with
      | [] -> l3
      | a1 :: l1' ->
        (match l3 with
         | [] -> l1
         | a2 :: l2' ->
           if X.leb a1 a2 then a1 :: (merge l1' l3) else a2 :: (merge_aux l2'))
    in merge_aux l2

  (** val merge_list_to_stack :
      X.t list option list -> X.t list -> X.t list option list **)

  let rec merge_list_to_stack stack l0 =
    match stack with
    | [] -> (Some l0) :: []
    | y :: stack' ->
      (match y with
       | Some l' -> None :: (merge_list_to_stack stack' (merge l' l0))
       | None -> (Some l0) :: stack')

  (** val merge_stack : X.t list option list -> X.t list **)

  let rec merge_stack = function
  | [] -> []
  | y :: stack' ->
    (match y with
     | Some l0 -> merge l0 (merge_stack stack')
     | None -> merge_stack stack')

  (** val iter_merge : X.t list option list -> X.t list -> X.t list **)

  let rec iter_merge stack = function
  | [] -> merge_stack stack
  | a :: l' -> iter_merge (merge_list_to_stack stack (a :: [])) l'

  (** val sort : X.t list -> X.t list **)

  let sort =
    iter_merge []

  (** val flatten_stack : X.t list option list -> X.t list **)

  let rec flatten_stack = function
  | [] -> []
  | o :: stack' ->
    (match o with
     | Some l0 -> app l0 (flatten_stack stack')
     | None -> flatten_stack stack')
 end

module Raw =
 functor (X:Coq_OrderedType) ->
 struct
  module MX = Coq_OrderedTypeFacts(X)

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

  let rec equal cmp m m' =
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
          | EQ -> (&&) (cmp e e') (equal cmp l0 l')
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

module Coq_Raw =
 functor (I:Int) ->
 functor (X:Coq_OrderedType) ->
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

  (** val cardinal : 'a1 tree -> int **)

  let rec cardinal = function
  | Leaf -> 0
  | Node (l0, _, _, r, _) -> Stdlib.Int.succ (add (cardinal l0) (cardinal r))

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

  let equal_more cmp x1 d1 cont0 = function
  | End -> false
  | More (x2, d2, r2, e3) ->
    (match X.compare x1 x2 with
     | EQ -> if cmp d1 d2 then cont0 (cons r2 e3) else false
     | _ -> false)

  (** val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool **)

  let rec equal_cont cmp m1 cont0 e2 =
    match m1 with
    | Leaf -> cont0 e2
    | Node (l1, x1, d1, r1, _) ->
      equal_cont cmp l1 (equal_more cmp x1 d1 (equal_cont cmp r1 cont0)) e2

  (** val equal_end : 'a1 enumeration -> bool **)

  let equal_end = function
  | End -> true
  | More (_, _, _, _) -> false

  (** val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool **)

  let equal cmp m1 m2 =
    equal_cont cmp m1 equal_end (cons m2 End)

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
    module MX = Coq_OrderedTypeFacts(X)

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
 functor (X:Coq_OrderedType) ->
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

  (** val cardinal : 'a1 t -> int **)

  let cardinal =
    Raw.cardinal

  (** val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2 **)

  let fold =
    Raw.fold

  (** val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool **)

  let equal =
    Raw.equal
 end

module Coq_Make =
 functor (X:Coq_OrderedType) ->
 IntMake(Z_as_Int)(X)

(** val chars_cmp : char list -> char list -> comparison **)

let rec chars_cmp a b =
  match a with
  | [] -> (match b with
           | [] -> Eq
           | _ :: _ -> Lt)
  | x :: a' ->
    (match b with
     | [] -> Gt
     | y :: b' ->
       (match N.compare (n_of_ascii x) (n_of_ascii y) with
        | Eq -> chars_cmp a' b'
        | x0 -> x0))

(** val tag : value -> int **)

let tag = function
| VUnit -> 0
| VBool _ -> Stdlib.Int.succ 0
| VInt _ -> Stdlib.Int.succ (Stdlib.Int.succ 0)
| VStr _ -> Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))
| VPair (_, _) ->
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
| VInl _ ->
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))
| VInr _ ->
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ 0)))))
| VNil ->
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))
| VCons (_, _) ->
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))

(** val bool_cmp : bool -> bool -> comparison **)

let bool_cmp a b =
  if a then if b then Eq else Gt else if b then Lt else Eq

(** val value_cmp : value -> value -> comparison **)

let rec value_cmp a b =
  match a with
  | VUnit -> (match b with
              | VUnit -> Eq
              | _ -> Nat.compare (tag a) (tag b))
  | VBool x ->
    (match b with
     | VBool y -> bool_cmp x y
     | _ -> Nat.compare (tag a) (tag b))
  | VInt x ->
    (match b with
     | VInt y -> Z.compare x y
     | _ -> Nat.compare (tag a) (tag b))
  | VStr x ->
    (match b with
     | VStr y ->
       (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
         x y
     | _ -> Nat.compare (tag a) (tag b))
  | VPair (a1, a2) ->
    (match b with
     | VPair (b1, b2) ->
       (match value_cmp a1 b1 with
        | Eq -> value_cmp a2 b2
        | x -> x)
     | _ -> Nat.compare (tag a) (tag b))
  | VInl x ->
    (match b with
     | VInl y -> value_cmp x y
     | _ -> Nat.compare (tag a) (tag b))
  | VInr x ->
    (match b with
     | VInr y -> value_cmp x y
     | _ -> Nat.compare (tag a) (tag b))
  | VNil -> (match b with
             | VNil -> Eq
             | _ -> Nat.compare (tag a) (tag b))
  | VCons (h1, t1) ->
    (match b with
     | VCons (h2, t2) ->
       (match value_cmp h1 h2 with
        | Eq -> value_cmp t1 t2
        | x -> x)
     | _ -> Nat.compare (tag a) (tag b))

module ValueOT =
 struct
  type t = value

  (** val compare : value -> value -> comparison **)

  let compare =
    value_cmp

  (** val eq_dec : value -> value -> bool **)

  let eq_dec =
    value_eq_dec
 end

module ValueSet = Make(ValueOT)

(** val vsorted_b : value list -> bool **)

let rec vsorted_b = function
| [] -> true
| x :: t0 ->
  (match t0 with
   | [] -> true
   | y :: _ -> (match value_cmp x y with
                | Lt -> vsorted_b t0
                | _ -> false))

(** val cle : ('a1 -> 'a1 -> comparison) -> 'a1 -> 'a1 -> bool **)

let cle cmp a b =
  match cmp a b with
  | Gt -> false
  | _ -> true

(** val dedup : ('a1 -> 'a1 -> comparison) -> 'a1 list -> 'a1 list **)

let rec dedup cmp l0 = match l0 with
| [] -> l0
| x :: t0 ->
  (match t0 with
   | [] -> l0
   | y :: _ ->
     (match cmp x y with
      | Eq -> dedup cmp t0
      | _ -> x :: (dedup cmp t0)))

module ValueOrder =
 struct
  type t = value

  (** val leb : value -> value -> bool **)

  let leb a b =
    cle value_cmp a b
 end

module ValueSort = Sort(ValueOrder)

(** val canon : value list -> value list **)

let canon l0 =
  if vsorted_b l0 then l0 else dedup value_cmp (ValueSort.sort l0)

(** val list_to_value : value list -> value **)

let rec list_to_value = function
| [] -> VNil
| h :: t0 -> VCons (h, (list_to_value t0))

module ValueOTF =
 struct
  type t = value

  (** val compare : value -> value -> value compare0 **)

  let compare x y =
    let c = value_cmp x y in (match c with
                              | Eq -> EQ
                              | Lt -> LT
                              | Gt -> GT)

  (** val eq_dec : value -> value -> bool **)

  let eq_dec =
    value_eq_dec
 end

module VMap = Coq_Make(ValueOTF)

(** val rk_cmp : value -> value -> comparison **)

let rk_cmp a b =
  match a with
  | VStr x ->
    (match b with
     | VStr y ->
       if Nat.ltb (String.length x) (String.length y)
       then Lt
       else if Nat.ltb (String.length y) (String.length x)
            then Gt
            else (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
                   x y
     | _ -> Lt)
  | _ -> (match b with
          | VStr _ -> Gt
          | _ -> value_cmp a b)

module RelKeyOT =
 struct
  type t = value

  (** val compare : value -> value -> comparison **)

  let compare =
    rk_cmp

  (** val eq_dec : value -> value -> bool **)

  let eq_dec =
    value_eq_dec
 end

module RSet = Make(RelKeyOT)

module RelKeyOTF =
 struct
  type t = value

  (** val compare : value -> value -> value compare0 **)

  let compare x y =
    let c = rk_cmp x y in (match c with
                           | Eq -> EQ
                           | Lt -> LT
                           | Gt -> GT)

  (** val eq_dec : value -> value -> bool **)

  let eq_dec =
    value_eq_dec
 end

module RMap = Coq_Make(RelKeyOTF)

type unop =
| ONot
| ONeg
| OStrLen
| OShow
| OEscape
| OJoin
| OParseInt
| OChars
| OLower
| OUpper
| OCharLen
| OFromByte
| ORev

(** val in_range : int -> int -> int -> bool **)

let in_range lo hi n0 =
  (&&) ((<=) lo n0) ((<=) n0 hi)

(** val cont : char -> bool **)

let cont c =
  in_range (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ
    0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (nat_of_ascii c)

(** val utf8_bytes : char list -> bool **)

let rec utf8_bytes = function
| [] -> true
| c :: r ->
  let b = nat_of_ascii c in
  if Nat.ltb b (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ
       0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then utf8_bytes r
  else if in_range (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ
            0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ
            0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            b
       then (match r with
             | [] -> false
             | c1 :: r' -> (&&) (cont c1) (utf8_bytes r'))
       else if in_range (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ
                 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ
                 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
                           (if (=) b (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 (Stdlib.Int.succ (Stdlib.Int.succ
                                 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                            then in_range (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ (Stdlib.Int.succ
                                   (Stdlib.Int.succ
                                   0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                   n1
                            else if (=) b (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ (Stdlib.Int.succ
                                      (Stdlib.Int.succ
                                      0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                 then in_range (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ
                                        0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ (Stdlib.Int.succ
                                        (Stdlib.Int.succ
                                        0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                        n1
                                 else cont c1)
                           (cont c2))
                         (utf8_bytes r')))
            else if in_range (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ
                      0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ
                      0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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
                                     (if (=) b (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ (Stdlib.Int.succ
                                           (Stdlib.Int.succ
                                           0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                      then in_range (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             (Stdlib.Int.succ
                                             0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                             n1
                                      else if (=) b (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                (Stdlib.Int.succ
                                                0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                           then in_range (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  (Stdlib.Int.succ
                                                  0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                  n1
                                           else cont c1)
                                     (cont c2))
                                   (cont c3))
                                 (utf8_bytes r'))))
                 else false

(** val utf8_valid : string -> bool **)

let utf8_valid = String.is_valid_utf_8

(** val char_count_l : char list -> int **)

let rec char_count_l = function
| [] -> 0
| c :: r -> add (if cont c then 0 else Stdlib.Int.succ 0) (char_count_l r)

(** val char_count : string -> int **)

let char_count = (fun s -> let n = ref 0 in String.iter (fun c -> let b = Char.code c in if b < 128 || b > 191 then incr n) s; !n)

(** val dbl_add : int list -> int -> int list **)

let rec dbl_add ds carry0 =
  match ds with
  | [] -> if (=) carry0 0 then [] else carry0 :: []
  | d :: ds' ->
    let x = add (add d d) carry0 in
    if (<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))))) x
    then (sub x (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ 0))))))))))) :: (dbl_add ds' (Stdlib.Int.succ 0))
    else x :: (dbl_add ds' 0)

(** val pos_digits : Big_int_Z.big_int -> int list **)

let rec pos_digits p =
  (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
    (fun p' -> dbl_add (pos_digits p') (Stdlib.Int.succ 0))
    (fun p' -> dbl_add (pos_digits p') 0)
    (fun _ -> (Stdlib.Int.succ 0) :: [])
    p

(** val digit_char : int -> char **)

let digit_char d =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> '0')
    (fun n0 ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> '1')
      (fun n1 ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> '2')
        (fun n2 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> '3')
          (fun n3 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> '4')
            (fun n4 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> '5')
              (fun n5 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> '6')
                (fun n6 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> '7')
                  (fun n7 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> '8')
                    (fun _ -> '9')
                    n7)
                  n6)
                n5)
              n4)
            n3)
          n2)
        n1)
      n0)
    d

(** val digits_str : int list -> string **)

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

(** val dec_digits : int -> Big_int_Z.big_int -> char list -> char list **)

let rec dec_digits fuel n0 acc =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> acc)
    (fun f ->
    let qr = Z.div_eucl n0 z_ten in
    let acc' = (digit_char_z (snd qr)) :: acc in
    if Z.ltb n0 z_ten then acc' else dec_digits f (fst qr) acc')
    fuel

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
         (dec_digits (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ 0))))))))))))))))))) p [])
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

(** val parse_digits : char list -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let rec parse_digits l0 acc =
  match l0 with
  | [] -> acc
  | c :: l' ->
    let n0 = nat_of_ascii c in
    if (&&)
         ((<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           0)))))))))))))))))))))))))))))))))))))))))))))))) n0)
         ((<=) n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    then parse_digits l'
           (Z.add (Z.mul acc z_ten)
             (Big_int_Z.big_int_of_int
               (sub n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 0)))))))))))))))))))))))))))))))))))))))))))))))))))
    else acc

(** val parse_int : string -> Big_int_Z.big_int **)

let parse_int s =
  match (fun s -> List.init (String.length s) (fun i -> s.[i])) s with
  | [] -> Big_int_Z.zero_big_int
  | c :: l0 ->
    if (=) c '-'
    then Z.opp (parse_digits l0 Big_int_Z.zero_big_int)
    else parse_digits (c :: l0) Big_int_Z.zero_big_int

(** val escape_chars : char list -> char list **)

let rec escape_chars = function
| [] -> []
| c :: l' ->
  let rest = escape_chars l' in
  if Char.equal c '<'
  then app ('&' :: ('l' :: ('t' :: (';' :: [])))) rest
  else if Char.equal c '>'
       then app ('&' :: ('g' :: ('t' :: (';' :: [])))) rest
       else if Char.equal c '&'
            then app ('&' :: ('a' :: ('m' :: ('p' :: (';' :: []))))) rest
            else if Char.equal c '"'
                 then app
                        ('&' :: ('q' :: ('u' :: ('o' :: ('t' :: (';' :: []))))))
                        rest
                 else if Char.equal c '\''
                      then app
                             ('&' :: ('#' :: ('3' :: ('9' :: (';' :: [])))))
                             rest
                      else c :: rest

(** val escape_ref : string -> string **)

let escape_ref s =
  (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    (escape_chars ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val str_rewrite : (char -> string option) -> string -> string **)

let str_rewrite = (fun f s -> let b = Buffer.create (String.length s + 16) in
     String.iter (fun c -> match f c with None -> Buffer.add_char b c | Some t -> Buffer.add_string b t) s;
     Buffer.contents b)

(** val esc_char : char -> string option **)

let esc_char c =
  if Char.equal c '<'
  then Some "&lt;"
  else if Char.equal c '>'
       then Some "&gt;"
       else if Char.equal c '&'
            then Some "&amp;"
            else if Char.equal c '"'
                 then Some "&quot;"
                 else if Char.equal c '\'' then Some "&#39;" else None

(** val escape : string -> string **)

let escape s =
  str_rewrite esc_char s

(** val chars_val : char list -> value **)

let rec chars_val = function
| [] -> VNil
| c :: r ->
  VCons ((VStr
    ((* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    (c, ""))), (chars_val r))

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

(** val up_char : char -> string option **)

let up_char c =
  (* If this appears, you're using Ascii internals. Please don't *)
 (fun f c ->
  let n = Char.code c in
  let h i = (n land (1 lsl i)) <> 0 in
  f (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7))
    (fun b0 b1 b2 b3 b4 b5 b6 b7 ->
    if (&&) (letter_bits b0 b1 b2 b3 b4 b6 b7) b5
    then Some
           ((* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

           (((* If this appears, you're using Ascii internals. Please don't *)
 (fun (b0,b1,b2,b3,b4,b5,b6,b7) ->
  let f b i = if b then 1 lsl i else 0 in
  Char.chr (f b0 0 + f b1 1 + f b2 2 + f b3 3 + f b4 4 + f b5 5 + f b6 6 + f b7 7))
           (b0, b1, b2, b3, b4, false, b6, b7)), ""))
    else None)
    c

(** val lower : string -> string **)

let lower s =
  str_rewrite low_char s

(** val upper : string -> string **)

let upper s =
  str_rewrite up_char s

(** val slice_l :
    char list -> Big_int_Z.big_int -> Big_int_Z.big_int -> char list **)

let rec slice_l l0 i n0 =
  match l0 with
  | [] -> []
  | c :: r ->
    if (&&) (Z.leb i Big_int_Z.zero_big_int)
         (Z.ltb Big_int_Z.zero_big_int (Z.add i n0))
    then c :: (slice_l r (Z.sub i Big_int_Z.unit_big_int) n0)
    else slice_l r (Z.sub i Big_int_Z.unit_big_int) n0

(** val str_slice :
    string -> Big_int_Z.big_int -> Big_int_Z.big_int -> string **)

let str_slice = (fun s i n ->
     let lo = Big_int_Z.max_big_int i Big_int_Z.zero_big_int in
     let hi = Big_int_Z.min_big_int (Big_int_Z.add_big_int i n) (Big_int_Z.big_int_of_int (String.length s)) in
     if Big_int_Z.lt_big_int lo hi then
       let lo = Big_int_Z.int_of_big_int lo in String.sub s lo (Big_int_Z.int_of_big_int hi - lo)
     else "")

(** val cslice_l :
    char list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
    -> char list **)

let rec cslice_l l0 k i n0 =
  match l0 with
  | [] -> []
  | c :: r ->
    let k' = if cont c then k else Z.add k Big_int_Z.unit_big_int in
    if (&&) ((&&) (Z.leb Big_int_Z.zero_big_int k') (Z.leb i k'))
         (Z.ltb k' (Z.add i n0))
    then c :: (cslice_l r k' i n0)
    else cslice_l r k' i n0

(** val str_slice_chars :
    string -> Big_int_Z.big_int -> Big_int_Z.big_int -> string **)

let str_slice_chars = (fun s i n ->
     let len = String.length s in
     let lo_t = Big_int_Z.max_big_int i Big_int_Z.zero_big_int in
     let hi_t = Big_int_Z.add_big_int i n in
     let lim = Big_int_Z.big_int_of_int (len + 1) in
     if Big_int_Z.le_big_int hi_t lo_t || Big_int_Z.le_big_int lim lo_t then "" else
     let lo_k = Big_int_Z.int_of_big_int lo_t in
     let hi_k = if Big_int_Z.lt_big_int hi_t lim then Big_int_Z.int_of_big_int hi_t else len + 1 in
     let cont c = let b = Char.code c in b >= 128 && b <= 191 in
     let rec start k j cnt =
       if j >= len then len
       else if cont (String.get s j) then start k (j + 1) cnt
       else if cnt = k then j else start k (j + 1) (cnt + 1) in
     let lo = start lo_k 0 0 in
     let hi = start (hi_k - lo_k) lo 0 in
     String.sub s lo (hi - lo))

(** val byte_l : char list -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let rec byte_l l0 i =
  match l0 with
  | [] -> Big_int_Z.minus_big_int Big_int_Z.unit_big_int
  | c :: r ->
    if Z.eqb i Big_int_Z.zero_big_int
    then Big_int_Z.big_int_of_int (nat_of_ascii c)
    else byte_l r (Z.sub i Big_int_Z.unit_big_int)

(** val str_byte : string -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let str_byte = (fun s i ->
     if Big_int_Z.sign_big_int i >= 0 && Big_int_Z.lt_big_int i (Big_int_Z.big_int_of_int (String.length s))
     then Big_int_Z.big_int_of_int (Char.code (String.get s (Big_int_Z.int_of_big_int i)))
     else Big_int_Z.big_int_of_int (-1))

(** val of_byte_l : Big_int_Z.big_int -> char list **)

let of_byte_l n0 =
  if (&&) (Z.leb Big_int_Z.zero_big_int n0)
       (Z.leb n0
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))))))
  then (ascii_of_N (Z.to_N n0)) :: []
  else []

(** val str_of_byte : Big_int_Z.big_int -> string **)

let str_of_byte = (fun n ->
     if Big_int_Z.sign_big_int n >= 0 && Big_int_Z.le_big_int n (Big_int_Z.big_int_of_int 255)
     then String.make 1 (Char.chr (Big_int_Z.int_of_big_int n)) else "")

(** val pre_l : char list -> char list -> bool **)

let rec pre_l p l0 =
  match p with
  | [] -> true
  | c :: p' ->
    (match l0 with
     | [] -> false
     | d :: l' -> (&&) ((=) c d) (pre_l p' l'))

(** val find_l :
    char list -> char list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let rec find_l l0 sub0 from k =
  if (&&) (Z.leb from k) (pre_l sub0 l0)
  then k
  else (match l0 with
        | [] -> Big_int_Z.minus_big_int Big_int_Z.unit_big_int
        | _ :: r -> find_l r sub0 from (Z.add k Big_int_Z.unit_big_int))

(** val str_find :
    string -> string -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let str_find = (fun s sub from ->
     let n = String.length s and m = String.length sub in
     let start =
       if Big_int_Z.sign_big_int from <= 0 then 0
       else if Big_int_Z.le_big_int from (Big_int_Z.big_int_of_int n) then Big_int_Z.int_of_big_int from
       else n + 1 in
     let rec at i j = j >= m || (String.get s (i + j) = String.get sub j && at i (j + 1)) in
     let rec go i = if i + m > n then -1 else if at i 0 then i else go (i + 1) in
     Big_int_Z.big_int_of_int (go start))

(** val split_go :
    char list -> char list -> int -> char list -> char list list **)

let rec split_go sep l0 skip cur =
  match l0 with
  | [] -> (rev cur) :: []
  | c :: r ->
    ((fun fO fS n -> if n=0 then fO () else fS (n-1))
       (fun _ ->
       if pre_l sep l0
       then (rev cur) :: (split_go sep r (pred (length sep)) [])
       else split_go sep r 0 (c :: cur))
       (fun k -> split_go sep r k cur)
       skip)

(** val split_l : char list -> char list -> char list list **)

let split_l sep l0 =
  match sep with
  | [] -> l0 :: []
  | _ :: _ -> split_go sep l0 0 []

(** val str_splits : string -> string -> string list **)

let str_splits = (fun s sep ->
     let n = String.length s and m = String.length sep in
     if m = 0 then [s] else
     let rec at i j = j >= m || (String.get s (i + j) = String.get sep j && at i (j + 1)) in
     let rec go start i acc =
       if i + m > n then List.rev (String.sub s start (n - start) :: acc)
       else if at i 0 then go (i + m) (i + m) (String.sub s start (i - start) :: acc)
       else go start (i + 1) acc in
     go 0 0 [])

(** val repeat_l : int -> char list -> char list **)

let rec repeat_l k l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> [])
    (fun k' -> app l0 (repeat_l k' l0))
    k

(** val str_repeat : string -> Big_int_Z.big_int -> string **)

let str_repeat = (fun s n ->
     let m = String.length s in
     if m = 0 || Big_int_Z.sign_big_int n <= 0 then ""
     else if not (Big_int_Z.is_int_big_int n) || Big_int_Z.int_of_big_int n > Sys.max_string_length / m then raise Out_of_memory
     else begin
       let k = Big_int_Z.int_of_big_int n in
       let b = Bytes.create (k * m) in
       for j = 0 to k - 1 do Bytes.blit_string s 0 b (j * m) m done;
       Bytes.unsafe_to_string b
     end)

(** val strs_val : string list -> value **)

let rec strs_val = function
| [] -> VNil
| s :: r -> VCons ((VStr s), (strs_val r))

(** val rev_val : value -> value -> value option **)

let rec rev_val v acc =
  match v with
  | VNil -> Some acc
  | VCons (h, t0) -> rev_val t0 (VCons (h, acc))
  | _ -> None

type binop =
| OAdd
| OSub
| OMul
| ODiv
| OMod
| OLt
| OLe
| OEq
| OAnd
| OOr
| OConcat
| OPrefix
| OSlice
| OByte
| OFind
| OSplit
| ORepeat
| OSliceChars

type expr =
| EVar of string
| EConst of value * ty
| EUn of unop * expr
| EBin of binop * expr * expr
| EPair of expr * expr
| EFst of expr
| ESnd of expr
| EInl of ty * expr
| EInr of ty * expr
| ECase of expr * string * expr * string * expr
| EIf of expr * expr * expr
| ELet of string * expr * expr
| ENil of ty
| ECons of expr * expr
| EFold of expr * expr * string * string * expr

type ctx = (string * ty) list

type env = (string * value) list

(** val unop_ty : unop -> ty -> ty option **)

let unop_ty o t0 =
  match o with
  | ONot -> (match t0 with
             | TBool -> Some TBool
             | _ -> None)
  | ONeg -> (match t0 with
             | TInt -> Some TInt
             | _ -> None)
  | OStrLen -> (match t0 with
                | TStr -> Some TInt
                | _ -> None)
  | OShow -> (match t0 with
              | TInt -> Some TStr
              | _ -> None)
  | OJoin ->
    (match t0 with
     | TList a -> (match a with
                   | TStr -> Some TStr
                   | _ -> None)
     | _ -> None)
  | OParseInt -> (match t0 with
                  | TStr -> Some TInt
                  | _ -> None)
  | OChars -> (match t0 with
               | TStr -> Some (TList TStr)
               | _ -> None)
  | OCharLen -> (match t0 with
                 | TStr -> Some TInt
                 | _ -> None)
  | OFromByte -> (match t0 with
                  | TInt -> Some TStr
                  | _ -> None)
  | ORev -> (match t0 with
             | TList t1 -> Some (TList t1)
             | _ -> None)
  | _ -> (match t0 with
          | TStr -> Some TStr
          | _ -> None)

(** val binop_ty : binop -> ty -> ty -> ty option **)

let binop_ty o a b =
  match o with
  | OLt ->
    (match a with
     | TInt -> (match b with
                | TInt -> Some TBool
                | _ -> None)
     | _ -> None)
  | OLe ->
    (match a with
     | TInt -> (match b with
                | TInt -> Some TBool
                | _ -> None)
     | _ -> None)
  | OEq -> if ty_eqb a b then Some TBool else None
  | OAnd ->
    (match a with
     | TBool -> (match b with
                 | TBool -> Some TBool
                 | _ -> None)
     | _ -> None)
  | OOr ->
    (match a with
     | TBool -> (match b with
                 | TBool -> Some TBool
                 | _ -> None)
     | _ -> None)
  | OConcat ->
    (match a with
     | TStr -> (match b with
                | TStr -> Some TStr
                | _ -> None)
     | _ -> None)
  | OPrefix ->
    (match a with
     | TStr -> (match b with
                | TStr -> Some TBool
                | _ -> None)
     | _ -> None)
  | OSlice ->
    (match a with
     | TStr ->
       (match b with
        | TProd (a0, b0) ->
          (match a0 with
           | TInt -> (match b0 with
                      | TInt -> Some TStr
                      | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | OByte ->
    (match a with
     | TStr -> (match b with
                | TInt -> Some TInt
                | _ -> None)
     | _ -> None)
  | OFind ->
    (match a with
     | TStr ->
       (match b with
        | TProd (a0, b0) ->
          (match a0 with
           | TStr -> (match b0 with
                      | TInt -> Some TInt
                      | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | OSplit ->
    (match a with
     | TStr -> (match b with
                | TStr -> Some (TList TStr)
                | _ -> None)
     | _ -> None)
  | ORepeat ->
    (match a with
     | TStr -> (match b with
                | TInt -> Some TStr
                | _ -> None)
     | _ -> None)
  | OSliceChars ->
    (match a with
     | TStr ->
       (match b with
        | TProd (a0, b0) ->
          (match a0 with
           | TInt -> (match b0 with
                      | TInt -> Some TStr
                      | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | _ ->
    (match a with
     | TInt -> (match b with
                | TInt -> Some TInt
                | _ -> None)
     | _ -> None)

(** val typeof : ctx -> expr -> ty option **)

let rec typeof g = function
| EVar x -> lookup g x
| EConst (v, t0) -> if check_value v t0 then Some t0 else None
| EUn (o, a) -> (match typeof g a with
                 | Some ta -> unop_ty o ta
                 | None -> None)
| EBin (o, a, b) ->
  (match typeof g a with
   | Some ta ->
     (match typeof g b with
      | Some tb -> binop_ty o ta tb
      | None -> None)
   | None -> None)
| EPair (a, b) ->
  (match typeof g a with
   | Some ta ->
     (match typeof g b with
      | Some tb -> Some (TProd (ta, tb))
      | None -> None)
   | None -> None)
| EFst a ->
  (match typeof g a with
   | Some t0 -> (match t0 with
                 | TProd (ta, _) -> Some ta
                 | _ -> None)
   | None -> None)
| ESnd a ->
  (match typeof g a with
   | Some t0 -> (match t0 with
                 | TProd (_, tb) -> Some tb
                 | _ -> None)
   | None -> None)
| EInl (tr0, a) ->
  (match typeof g a with
   | Some ta -> Some (TSum (ta, tr0))
   | None -> None)
| EInr (tl0, a) ->
  (match typeof g a with
   | Some ta -> Some (TSum (tl0, ta))
   | None -> None)
| ECase (a, x, l0, y, r) ->
  (match typeof g a with
   | Some t0 ->
     (match t0 with
      | TSum (ta, tb) ->
        (match typeof ((x, ta) :: g) l0 with
         | Some t1 ->
           (match typeof ((y, tb) :: g) r with
            | Some t2 -> if ty_eqb t1 t2 then Some t1 else None
            | None -> None)
         | None -> None)
      | _ -> None)
   | None -> None)
| EIf (c, a, b) ->
  (match typeof g c with
   | Some t0 ->
     (match t0 with
      | TBool ->
        (match typeof g a with
         | Some t1 ->
           (match typeof g b with
            | Some t2 -> if ty_eqb t1 t2 then Some t1 else None
            | None -> None)
         | None -> None)
      | _ -> None)
   | None -> None)
| ELet (x, a, b) ->
  (match typeof g a with
   | Some ta -> typeof ((x, ta) :: g) b
   | None -> None)
| ENil t0 -> Some (TList t0)
| ECons (h, tl0) ->
  (match typeof g h with
   | Some th ->
     (match typeof g tl0 with
      | Some t0 ->
        (match t0 with
         | TList te -> if ty_eqb th te then Some (TList te) else None
         | _ -> None)
      | None -> None)
   | None -> None)
| EFold (l0, i, x, acc, b) ->
  (match typeof g l0 with
   | Some t0 ->
     (match t0 with
      | TList te ->
        (match typeof g i with
         | Some ta ->
           (match typeof ((x, te) :: ((acc, ta) :: g)) b with
            | Some tb -> if ty_eqb tb ta then Some ta else None
            | None -> None)
         | None -> None)
      | _ -> None)
   | None -> None)

(** val strs_of : value -> string list option **)

let rec strs_of = function
| VNil -> Some []
| VCons (h, t0) ->
  (match h with
   | VStr s ->
     (match strs_of t0 with
      | Some l0 -> Some (s :: l0)
      | None -> None)
   | _ -> None)
| _ -> None

(** val eval_unop : unop -> value -> value option **)

let eval_unop o v =
  match o with
  | ONot -> (match v with
             | VBool b -> Some (VBool (negb b))
             | _ -> None)
  | ONeg -> (match v with
             | VInt z0 -> Some (VInt (Z.opp z0))
             | _ -> None)
  | OStrLen ->
    (match v with
     | VStr s -> Some (VInt (Big_int_Z.big_int_of_int (String.length s)))
     | _ -> None)
  | OShow -> (match v with
              | VInt z0 -> Some (VStr (show_int z0))
              | _ -> None)
  | OEscape -> (match v with
                | VStr s -> Some (VStr (escape s))
                | _ -> None)
  | OJoin ->
    (match strs_of v with
     | Some l0 -> Some (VStr (String.concat "" l0))
     | None -> None)
  | OParseInt ->
    (match v with
     | VStr s -> Some (VInt (parse_int s))
     | _ -> None)
  | OChars ->
    (match v with
     | VStr s ->
       Some
         (chars_val
           ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))
     | _ -> None)
  | OLower -> (match v with
               | VStr s -> Some (VStr (lower s))
               | _ -> None)
  | OUpper -> (match v with
               | VStr s -> Some (VStr (upper s))
               | _ -> None)
  | OCharLen ->
    (match v with
     | VStr s -> Some (VInt (Big_int_Z.big_int_of_int (char_count s)))
     | _ -> None)
  | OFromByte ->
    (match v with
     | VInt z0 -> Some (VStr (str_of_byte z0))
     | _ -> None)
  | ORev -> rev_val v VNil

(** val eval_binop : binop -> value -> value -> value option **)

let eval_binop o a b =
  match o with
  | OAdd ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.add x y))
                  | _ -> None)
     | _ -> None)
  | OSub ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.sub x y))
                  | _ -> None)
     | _ -> None)
  | OMul ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.mul x y))
                  | _ -> None)
     | _ -> None)
  | ODiv ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.div x y))
                  | _ -> None)
     | _ -> None)
  | OMod ->
    (match a with
     | VInt x ->
       (match b with
        | VInt y -> Some (VInt (Z.modulo x y))
        | _ -> None)
     | _ -> None)
  | OLt ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.ltb x y))
                  | _ -> None)
     | _ -> None)
  | OLe ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.leb x y))
                  | _ -> None)
     | _ -> None)
  | OEq -> Some (VBool (value_eqb a b))
  | OAnd ->
    (match a with
     | VBool x ->
       (match b with
        | VBool y -> Some (VBool ((&&) x y))
        | _ -> None)
     | _ -> None)
  | OOr ->
    (match a with
     | VBool x ->
       (match b with
        | VBool y -> Some (VBool ((||) x y))
        | _ -> None)
     | _ -> None)
  | OConcat ->
    (match a with
     | VStr x -> (match b with
                  | VStr y -> Some (VStr ((^) x y))
                  | _ -> None)
     | _ -> None)
  | OPrefix ->
    (match a with
     | VStr x ->
       (match b with
        | VStr y ->
          Some (VBool
            ((fun s1 s2 ->
     let l1 = String.length s1 and l2 = String.length s2 in
     l1 <= l2 && String.sub s2 0 l1 = s1)
              x y))
        | _ -> None)
     | _ -> None)
  | OSlice ->
    (match a with
     | VStr s ->
       (match b with
        | VPair (a0, b0) ->
          (match a0 with
           | VInt i ->
             (match b0 with
              | VInt n0 -> Some (VStr (str_slice s i n0))
              | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | OByte ->
    (match a with
     | VStr s ->
       (match b with
        | VInt i -> Some (VInt (str_byte s i))
        | _ -> None)
     | _ -> None)
  | OFind ->
    (match a with
     | VStr s ->
       (match b with
        | VPair (a0, b0) ->
          (match a0 with
           | VStr sub0 ->
             (match b0 with
              | VInt from -> Some (VInt (str_find s sub0 from))
              | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | OSplit ->
    (match a with
     | VStr s ->
       (match b with
        | VStr sep -> Some (strs_val (str_splits s sep))
        | _ -> None)
     | _ -> None)
  | ORepeat ->
    (match a with
     | VStr s ->
       (match b with
        | VInt n0 -> Some (VStr (str_repeat s n0))
        | _ -> None)
     | _ -> None)
  | OSliceChars ->
    (match a with
     | VStr s ->
       (match b with
        | VPair (a0, b0) ->
          (match a0 with
           | VInt i ->
             (match b0 with
              | VInt n0 -> Some (VStr (str_slice_chars s i n0))
              | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)

type 'a res =
| ROk of 'a * int
| RStuck of int
| ROver

(** val zwords_def : Big_int_Z.big_int -> int **)

let zwords_def z0 =
  Stdlib.Int.succ
    (Nat.div (Z.to_nat (Z.add (Z.log2 (Z.abs z0)) Big_int_Z.unit_big_int))
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val z62 : Big_int_Z.big_int **)

let z62 =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val n64 : Big_int_Z.big_int **)

let n64 =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))

(** val fuel64 : int **)

let fuel64 =
  mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))))))

(** val below : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let below x k =
  N.eqb (N.shiftr x (N.sub (N.mul n64 k) Big_int_Z.unit_big_int))
    Big_int_Z.zero_big_int

(** val wup :
    int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int option **)

let rec wup fuel x k =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun f ->
    if below x k
    then Some k
    else wup f x
           (N.mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) k))
    fuel

(** val wbin :
    int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int option **)

let rec wbin fuel x lo hi =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun f ->
    if N.eqb (N.add lo Big_int_Z.unit_big_int) hi
    then Some hi
    else let mid =
           N.div (N.add lo hi) (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int)
         in
         if below x mid then wbin f x lo mid else wbin f x mid hi)
    fuel

(** val zwords : Big_int_Z.big_int -> int **)

let zwords z0 =
  if Z.ltb (Z.abs z0) z62
  then Stdlib.Int.succ 0
  else let x = Z.to_N (Z.abs z0) in
       (match wup fuel64 x Big_int_Z.unit_big_int with
        | Some hi ->
          (match wbin fuel64 x
                   (N.div hi (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int))
                   hi with
           | Some k -> N.to_nat k
           | None -> zwords_def z0)
        | None -> zwords_def z0)

(** val k_show1 : int **)

let k_show1 =
  mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))))) (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))))))))

(** val k_show : int **)

let k_show =
  mul
    (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))))) (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))))))))
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0)))))))))))))

(** val show_cost : int -> int **)

let show_cost w =
  if (<=) w (Stdlib.Int.succ 0) then k_show1 else mul (mul k_show w) w

(** val k16 : int **)

let k16 =
  mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))

(** val parse_cost : int -> int **)

let parse_cost n0 =
  add (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) n0)
    (mul n0 (add (Nat.div n0 k16) (Stdlib.Int.succ 0)))

(** val veq_b : value -> value -> int -> bool res **)

let rec veq_b x y b =
  let c = Stdlib.Int.succ 0 in
  if (<=) c b
  then let b0 = sub b c in
       (match x with
        | VUnit ->
          (match y with
           | VUnit -> ROk (true, b0)
           | _ -> ROk (false, b0))
        | VBool p ->
          (match y with
           | VBool q -> ROk ((eqb p q), b0)
           | _ -> ROk (false, b0))
        | VInt p ->
          (match y with
           | VInt q ->
             let c0 = zwords p in
             if (<=) c0 b0 then ROk ((Z.eqb p q), (sub b0 c0)) else ROver
           | _ -> ROk (false, b0))
        | VStr s ->
          (match y with
           | VStr t0 ->
             let c0 = String.length s in
             if (<=) c0 b0
             then ROk
                    (((fun (a : string) b -> a == b || String.equal a b) s t0),
                    (sub b0 c0))
             else ROver
           | _ -> ROk (false, b0))
        | VPair (a1, a2) ->
          (match y with
           | VPair (c1, c2) ->
             (match veq_b a1 c1 b0 with
              | ROk (a, b1) -> if a then veq_b a2 c2 b1 else ROk (false, b1)
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | _ -> ROk (false, b0))
        | VInl a ->
          (match y with
           | VInl c0 -> veq_b a c0 b0
           | _ -> ROk (false, b0))
        | VInr a ->
          (match y with
           | VInr c0 -> veq_b a c0 b0
           | _ -> ROk (false, b0))
        | VNil -> (match y with
                   | VNil -> ROk (true, b0)
                   | _ -> ROk (false, b0))
        | VCons (a1, a2) ->
          (match y with
           | VCons (c1, c2) ->
             (match veq_b a1 c1 b0 with
              | ROk (a, b1) -> if a then veq_b a2 c2 b1 else ROk (false, b1)
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | _ -> ROk (false, b0)))
  else ROver

(** val strs_of_b : value -> int -> string list res **)

let rec strs_of_b v b =
  let c = Stdlib.Int.succ 0 in
  if (<=) c b
  then let b0 = sub b c in
       (match v with
        | VNil -> ROk ([], b0)
        | VCons (h, t0) ->
          (match h with
           | VStr s ->
             let c0 = String.length s in
             if (<=) c0 b0
             then (match strs_of_b t0 (sub b0 c0) with
                   | ROk (a, b1) -> ROk ((s :: a), b1)
                   | RStuck b1 -> RStuck b1
                   | ROver -> ROver)
             else ROver
           | _ -> RStuck b0)
        | _ -> RStuck b0)
  else ROver

(** val vbytes : value -> int **)

let rec vbytes = function
| VInt z0 -> Stdlib.Int.succ (zwords z0)
| VStr s -> Stdlib.Int.succ (String.length s)
| VPair (a, b) -> Stdlib.Int.succ (add (vbytes a) (vbytes b))
| VInl a -> Stdlib.Int.succ (vbytes a)
| VInr a -> Stdlib.Int.succ (vbytes a)
| VCons (a, b) -> Stdlib.Int.succ (add (vbytes a) (vbytes b))
| _ -> Stdlib.Int.succ 0

(** val opu : unop -> value -> int -> value res **)

let opu o v b =
  match eval_unop o v with
  | Some r ->
    let c = add (vbytes v) (vbytes r) in
    if (<=) c b then ROk (r, (sub b c)) else ROver
  | None -> RStuck b

(** val opb : binop -> value -> value -> int -> value res **)

let opb o x y b =
  match eval_binop o x y with
  | Some r ->
    let c = add (add (vbytes x) (vbytes y)) (vbytes r) in
    if (<=) c b then ROk (r, (sub b c)) else ROver
  | None -> RStuck b

(** val unop_b : unop -> value -> int -> value res **)

let unop_b o v b =
  match o with
  | ONot ->
    (match v with
     | VBool x -> ROk ((VBool (negb x)), b)
     | _ -> RStuck b)
  | ONeg ->
    (match v with
     | VInt z0 ->
       let c = zwords z0 in
       if (<=) c b then ROk ((VInt (Z.opp z0)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OStrLen ->
    (match v with
     | VStr s -> ROk ((VInt (Big_int_Z.big_int_of_int (String.length s))), b)
     | _ -> RStuck b)
  | OShow ->
    (match v with
     | VInt z0 ->
       let c = show_cost (zwords z0) in
       if (<=) c b then ROk ((VStr (show_int z0)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OEscape ->
    (match v with
     | VStr s ->
       let c = mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (String.length s) in
       if (<=) c b then ROk ((VStr (escape s)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OJoin ->
    (match strs_of_b v b with
     | ROk (a, b0) -> ROk ((VStr (String.concat "" a)), b0)
     | RStuck b0 -> RStuck b0
     | ROver -> ROver)
  | OParseInt ->
    (match v with
     | VStr s ->
       let c = parse_cost (String.length s) in
       if (<=) c b then ROk ((VInt (parse_int s)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OChars ->
    (match v with
     | VStr s ->
       let c =
         mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ 0)))))))))) (String.length s)
       in
       if (<=) c b
       then ROk
              ((chars_val
                 ((fun s -> List.init (String.length s) (fun i -> s.[i])) s)),
              (sub b c))
       else ROver
     | _ -> RStuck b)
  | OLower ->
    (match v with
     | VStr s ->
       let c = mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (String.length s) in
       if (<=) c b then ROk ((VStr (lower s)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OUpper ->
    (match v with
     | VStr s ->
       let c = mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (String.length s) in
       if (<=) c b then ROk ((VStr (upper s)), (sub b c)) else ROver
     | _ -> RStuck b)
  | OCharLen ->
    (match v with
     | VStr s ->
       let c = String.length s in
       if (<=) c b
       then ROk ((VInt (Big_int_Z.big_int_of_int (char_count s))), (sub b c))
       else ROver
     | _ -> RStuck b)
  | x -> opu x v b

(** val binop_b : binop -> value -> value -> int -> value res **)

let binop_b o x y b =
  match o with
  | OAdd ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (zwords p) (zwords q) in
          if (<=) c b then ROk ((VInt (Z.add p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OSub ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (zwords p) (zwords q) in
          if (<=) c b then ROk ((VInt (Z.sub p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OMul ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
          in
          if (<=) c b then ROk ((VInt (Z.mul p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | ODiv ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
          in
          if (<=) c b then ROk ((VInt (Z.div p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OMod ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
          in
          if (<=) c b then ROk ((VInt (Z.modulo p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OLt ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (zwords p) (zwords q) in
          if (<=) c b then ROk ((VBool (Z.ltb p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OLe ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          let c = add (zwords p) (zwords q) in
          if (<=) c b then ROk ((VBool (Z.leb p q)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OEq ->
    (match veq_b x y b with
     | ROk (a, b0) -> ROk ((VBool a), b0)
     | RStuck b0 -> RStuck b0
     | ROver -> ROver)
  | OAnd ->
    (match x with
     | VBool p ->
       (match y with
        | VBool q -> ROk ((VBool ((&&) p q)), b)
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OOr ->
    (match x with
     | VBool p ->
       (match y with
        | VBool q -> ROk ((VBool ((||) p q)), b)
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OConcat ->
    (match x with
     | VStr s ->
       (match y with
        | VStr t0 ->
          let c = add (String.length s) (String.length t0) in
          if (<=) c b then ROk ((VStr ((^) s t0)), (sub b c)) else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | OPrefix ->
    (match x with
     | VStr s ->
       (match y with
        | VStr t0 ->
          let c = String.length s in
          if (<=) c b
          then ROk ((VBool
                 ((fun s1 s2 ->
     let l1 = String.length s1 and l2 = String.length s2 in
     l1 <= l2 && String.sub s2 0 l1 = s1)
                   s t0)),
                 (sub b c))
          else ROver
        | _ -> RStuck b)
     | _ -> RStuck b)
  | x0 -> opb x0 x y b

(** val fold_b :
    (value -> value -> int -> value res) -> value -> value -> int -> value res **)

let rec fold_b ev vi v b =
  let c = Stdlib.Int.succ 0 in
  if (<=) c b
  then (match v with
        | VNil -> ROk (vi, (sub b c))
        | VCons (h, t0) ->
          (match fold_b ev vi t0 (sub b c) with
           | ROk (a, b0) -> ev h a b0
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | _ -> RStuck (sub b c))
  else ROver

(** val eval_b : env -> expr -> int -> value res **)

let rec eval_b e e0 b =
  let c = Stdlib.Int.succ 0 in
  if (<=) c b
  then (match e0 with
        | EVar x ->
          (match lookup e x with
           | Some v -> ROk (v, (sub b c))
           | None -> RStuck (sub b c))
        | EConst (v, _) -> ROk (v, (sub b c))
        | EUn (o, a) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) -> unop_b o a0 b0
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EBin (o, a, c0) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) ->
             (match eval_b e c0 b0 with
              | ROk (a1, b1) -> binop_b o a0 a1 b1
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EPair (a, c0) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) ->
             (match eval_b e c0 b0 with
              | ROk (a1, b1) -> ROk ((VPair (a0, a1)), b1)
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EFst a ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) ->
             (match a0 with
              | VPair (va, _) -> ROk (va, b0)
              | _ -> RStuck b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | ESnd a ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) ->
             (match a0 with
              | VPair (_, vc) -> ROk (vc, b0)
              | _ -> RStuck b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EInl (_, a) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) -> ROk ((VInl a0), b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EInr (_, a) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) -> ROk ((VInr a0), b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | ECase (a, x, l0, y, r) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) ->
             (match a0 with
              | VInl w -> eval_b ((x, w) :: e) l0 b0
              | VInr w -> eval_b ((y, w) :: e) r b0
              | _ -> RStuck b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EIf (c0, a, d) ->
          (match eval_b e c0 (sub b c) with
           | ROk (a0, b0) ->
             (match a0 with
              | VBool b1 -> if b1 then eval_b e a b0 else eval_b e d b0
              | _ -> RStuck b0)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | ELet (x, a, c0) ->
          (match eval_b e a (sub b c) with
           | ROk (a0, b0) -> eval_b ((x, a0) :: e) c0 b0
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | ENil _ -> ROk (VNil, (sub b c))
        | ECons (h, tl0) ->
          (match eval_b e h (sub b c) with
           | ROk (a, b0) ->
             (match eval_b e tl0 b0 with
              | ROk (a0, b1) -> ROk ((VCons (a, a0)), b1)
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver)
        | EFold (l0, i, x, acc, body0) ->
          (match eval_b e l0 (sub b c) with
           | ROk (a, b0) ->
             (match eval_b e i b0 with
              | ROk (a0, b1) ->
                fold_b (fun h va ->
                  eval_b ((x, h) :: ((acc, va) :: e)) body0) a0 a b1
              | RStuck b1 -> RStuck b1
              | ROver -> ROver)
           | RStuck b0 -> RStuck b0
           | ROver -> ROver))
  else ROver

(** val eval : env -> expr -> value option **)

let rec eval e = function
| EVar x -> lookup e x
| EConst (v, _) -> Some v
| EUn (o, a) -> (match eval e a with
                 | Some va -> eval_unop o va
                 | None -> None)
| EBin (o, a, b) ->
  (match eval e a with
   | Some va ->
     (match eval e b with
      | Some vb -> eval_binop o va vb
      | None -> None)
   | None -> None)
| EPair (a, b) ->
  (match eval e a with
   | Some va ->
     (match eval e b with
      | Some vb -> Some (VPair (va, vb))
      | None -> None)
   | None -> None)
| EFst a ->
  (match eval e a with
   | Some v -> (match v with
                | VPair (va, _) -> Some va
                | _ -> None)
   | None -> None)
| ESnd a ->
  (match eval e a with
   | Some v -> (match v with
                | VPair (_, vb) -> Some vb
                | _ -> None)
   | None -> None)
| EInl (_, a) ->
  (match eval e a with
   | Some va -> Some (VInl va)
   | None -> None)
| EInr (_, a) ->
  (match eval e a with
   | Some va -> Some (VInr va)
   | None -> None)
| ECase (a, x, l0, y, r) ->
  (match eval e a with
   | Some v0 ->
     (match v0 with
      | VInl v -> eval ((x, v) :: e) l0
      | VInr v -> eval ((y, v) :: e) r
      | _ -> None)
   | None -> None)
| EIf (c, a, b) ->
  (match eval e c with
   | Some v ->
     (match v with
      | VBool b0 -> if b0 then eval e a else eval e b
      | _ -> None)
   | None -> None)
| ELet (x, a, b) ->
  (match eval e a with
   | Some va -> eval ((x, va) :: e) b
   | None -> None)
| ENil _ -> Some VNil
| ECons (h, tl0) ->
  (match eval e h with
   | Some vh ->
     (match eval e tl0 with
      | Some vt -> Some (VCons (vh, vt))
      | None -> None)
   | None -> None)
| EFold (l0, i, x, acc, b) ->
  (match eval e l0 with
   | Some vl ->
     (match eval e i with
      | Some vi ->
        let rec go = function
        | VNil -> Some vi
        | VCons (h, t0) ->
          (match go t0 with
           | Some va -> eval ((x, h) :: ((acc, va) :: e)) b
           | None -> None)
        | _ -> None
        in go vl
      | None -> None)
   | None -> None)

(** val fold_o :
    (value -> value -> value option) -> value -> value -> value option **)

let rec fold_o evo vi = function
| VNil -> Some vi
| VCons (h, t0) ->
  (match fold_o evo vi t0 with
   | Some va -> evo h va
   | None -> None)
| _ -> None

type rel = string

type pat =
| PVar of string
| PWild
| PConst of value

type literal =
| LPos of rel * pat list
| LNeg of rel * pat list
| LBind of string * expr
| LGuard of expr
| LIn of string * expr

(** val elems : value -> value list **)

let rec elems = function
| VCons (h, t0) -> h :: (elems t0)
| _ -> []

type when0 =
| Now
| Next

type rule = { head : rel; head_args : expr list; rwhen : when0;
              body : literal list; ragg : expr option }

(** val mkRule : rel -> expr list -> when0 -> literal list -> rule **)

let mkRule h args w b =
  { head = h; head_args = args; rwhen = w; body = b; ragg = None }

type role =
| Input
| State
| Derived
| Output

type reldecl = { rname : rel; rcols : ty list; rrole : role }

type prog = { decls : reldecl list; strata : rule list list;
              next_rules : rule list }

type fact = rel * value list

type db = fact list

(** val role_eqb : role -> role -> bool **)

let role_eqb a b =
  match a with
  | Input -> (match b with
              | Input -> true
              | _ -> false)
  | State -> (match b with
              | State -> true
              | _ -> false)
  | Derived -> (match b with
                | Derived -> true
                | _ -> false)
  | Output -> (match b with
               | Output -> true
               | _ -> false)

(** val find_decl : reldecl list -> rel -> reldecl option **)

let rec find_decl d r =
  match d with
  | [] -> None
  | d0 :: d' ->
    if (fun (a : string) b -> a == b || String.equal a b) d0.rname r
    then Some d0
    else find_decl d' r

(** val cols : reldecl list -> rel -> ty list option **)

let cols d r =
  option_map (fun r0 -> r0.rcols) (find_decl d r)

(** val check_pats : ctx -> pat list -> ty list -> ctx option **)

let rec check_pats g ps ts =
  match ps with
  | [] -> (match ts with
           | [] -> Some g
           | _ :: _ -> None)
  | p :: ps' ->
    (match ts with
     | [] -> None
     | t0 :: ts' ->
       (match p with
        | PVar x ->
          (match lookup g x with
           | Some t' -> if ty_eqb t' t0 then check_pats g ps' ts' else None
           | None -> check_pats ((x, t0) :: g) ps' ts')
        | PWild -> check_pats g ps' ts'
        | PConst c -> if check_value c t0 then check_pats g ps' ts' else None))

(** val check_neg_pats : ctx -> pat list -> ty list -> bool **)

let rec check_neg_pats g ps ts =
  match ps with
  | [] -> (match ts with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match ts with
     | [] -> false
     | t0 :: ts' ->
       (match p with
        | PVar x ->
          (match lookup g x with
           | Some t' -> (&&) (ty_eqb t' t0) (check_neg_pats g ps' ts')
           | None -> false)
        | PWild -> check_neg_pats g ps' ts'
        | PConst c -> (&&) (check_value c t0) (check_neg_pats g ps' ts')))

(** val check_body : reldecl list -> ctx -> literal list -> ctx option **)

let rec check_body d g = function
| [] -> Some g
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     (match cols d r with
      | Some ts ->
        (match check_pats g ps ts with
         | Some g' -> check_body d g' ls'
         | None -> None)
      | None -> None)
   | LNeg (r, ps) ->
     (match cols d r with
      | Some ts -> if check_neg_pats g ps ts then check_body d g ls' else None
      | None -> None)
   | LBind (x, e) ->
     (match lookup g x with
      | Some _ -> None
      | None ->
        (match typeof g e with
         | Some t0 -> check_body d ((x, t0) :: g) ls'
         | None -> None))
   | LGuard e ->
     (match typeof g e with
      | Some t0 -> (match t0 with
                    | TBool -> check_body d g ls'
                    | _ -> None)
      | None -> None)
   | LIn (x, e) ->
     (match lookup g x with
      | Some _ -> None
      | None ->
        (match typeof g e with
         | Some t0 ->
           (match t0 with
            | TList t1 -> check_body d ((x, t1) :: g) ls'
            | _ -> None)
         | None -> None)))

(** val check_exprs : ctx -> expr list -> ty list -> bool **)

let rec check_exprs g es ts =
  match es with
  | [] -> (match ts with
           | [] -> true
           | _ :: _ -> false)
  | e :: es' ->
    (match ts with
     | [] -> false
     | t0 :: ts' ->
       (match typeof g e with
        | Some t' -> (&&) (ty_eqb t' t0) (check_exprs g es' ts')
        | None -> false))

(** val head_role_ok : when0 -> role -> bool **)

let head_role_ok w ro =
  match w with
  | Now -> (match ro with
            | Input -> false
            | State -> false
            | _ -> true)
  | Next -> (match ro with
             | State -> true
             | _ -> false)

(** val check_agg_cols : ctx -> expr list -> ty -> ty list -> bool **)

let rec check_agg_cols g es t0 ts =
  match es with
  | [] ->
    (match ts with
     | [] -> false
     | t' :: l0 ->
       (match l0 with
        | [] -> ty_eqb t' (TList t0)
        | _ :: _ -> false))
  | e :: es' ->
    (match ts with
     | [] -> false
     | t' :: ts' ->
       (match typeof g e with
        | Some te -> (&&) (ty_eqb te t') (check_agg_cols g es' t0 ts')
        | None -> false))

(** val check_head : ctx -> rule -> ty list -> bool **)

let check_head g r ts =
  match r.ragg with
  | Some e ->
    (match typeof g e with
     | Some t0 -> check_agg_cols g r.head_args t0 ts
     | None -> false)
  | None -> check_exprs g r.head_args ts

(** val check_rule : reldecl list -> rule -> bool **)

let check_rule d r =
  match find_decl d r.head with
  | Some d0 ->
    (match check_body d [] r.body with
     | Some g ->
       (&&) (head_role_ok r.rwhen d0.rrole) (check_head g r d0.rcols)
     | None -> false)
  | None -> false

(** val heads : rule list -> rel list **)

let heads rs =
  map (fun r -> r.head) rs

(** val mem0 : rel -> rel list -> bool **)

let mem0 r l0 =
  existsb ((fun (a : string) b -> a == b || String.equal a b) r) l0

(** val copy_arg : expr -> bool **)

let copy_arg = function
| EVar _ -> true
| EConst (_, _) -> true
| _ -> false

(** val is_bind : literal -> bool **)

let is_bind = function
| LBind (_, _) -> true
| LIn (_, _) -> true
| _ -> false

(** val generative : rule -> bool **)

let generative r =
  (||) ((||) (negb (forallb copy_arg r.head_args)) (existsb is_bind r.body))
    (match r.ragg with
     | Some _ -> true
     | None -> false)

(** val strat_ok_rule : rel list -> rel list -> rule -> bool **)

let strat_ok_rule here later r =
  forallb (fun l0 ->
    match l0 with
    | LPos (x, _) ->
      (&&) (negb (mem0 x later))
        ((||) (negb (generative r)) (negb (mem0 x here)))
    | LNeg (x, _) -> (&&) (negb (mem0 x later)) (negb (mem0 x here))
    | _ -> true) r.body

(** val strat_ok : rule list list -> bool **)

let rec strat_ok = function
| [] -> true
| s :: ss' ->
  (&&) (forallb (strat_ok_rule (heads s) (flat_map heads ss')) s)
    (strat_ok ss')

(** val wf_prog : prog -> bool **)

let wf_prog p =
  (&&)
    ((&&)
      ((&&)
        ((&&) (forallb (check_rule p.decls) (concat p.strata))
          (forallb (fun r -> match r.rwhen with
                             | Now -> true
                             | Next -> false)
            (concat p.strata)))
        (forallb (check_rule p.decls) p.next_rules))
      (forallb (fun r -> match r.rwhen with
                         | Now -> false
                         | Next -> true)
        p.next_rules))
    (strat_ok p.strata)

(** val match_pats : env -> pat list -> value list -> env option **)

let rec match_pats e ps vs =
  match ps with
  | [] -> (match vs with
           | [] -> Some e
           | _ :: _ -> None)
  | p :: ps' ->
    (match vs with
     | [] -> None
     | v :: vs' ->
       (match p with
        | PVar x ->
          (match lookup e x with
           | Some v' -> if value_eqb v' v then match_pats e ps' vs' else None
           | None -> match_pats ((x, v) :: e) ps' vs')
        | PWild -> match_pats e ps' vs'
        | PConst c -> if value_eqb c v then match_pats e ps' vs' else None))

(** val matches : env -> rel -> pat list -> fact -> bool **)

let matches e r ps f =
  (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst f) r)
    (match match_pats e ps (snd f) with
     | Some _ -> true
     | None -> false)

(** val eval_body : db -> literal list -> env -> env list **)

let rec eval_body d ls e =
  match ls with
  | [] -> e :: []
  | l0 :: ls' ->
    (match l0 with
     | LPos (r, ps) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match match_pats e ps (snd f) with
               | Some e' -> eval_body d ls' e'
               | None -> [])
         else []) d
     | LNeg (r, ps) ->
       if existsb (matches e r ps) d then [] else eval_body d ls' e
     | LBind (x, e0) ->
       (match eval e e0 with
        | Some v -> eval_body d ls' ((x, v) :: e)
        | None -> [])
     | LGuard e0 ->
       (match eval e e0 with
        | Some v ->
          (match v with
           | VBool b -> if b then eval_body d ls' e else []
           | _ -> [])
        | None -> [])
     | LIn (x, e0) ->
       (match eval e e0 with
        | Some l1 ->
          flat_map (fun v -> eval_body d ls' ((x, v) :: e)) (elems l1)
        | None -> []))

(** val eval_exprs : env -> expr list -> value list option **)

let rec eval_exprs e = function
| [] -> Some []
| e0 :: es' ->
  (match eval e e0 with
   | Some v ->
     (match eval_exprs e es' with
      | Some vs -> Some (v :: vs)
      | None -> None)
   | None -> None)

(** val filter_rel_go :
    (rel -> bool) -> (fact -> bool) -> rel -> bool -> db -> db **)

let rec filter_rel_go p q last0 b = function
| [] -> []
| f :: d' ->
  let b' =
    if (fun (a : string) b -> a == b || String.equal a b) (fst f) last0
    then b
    else p (fst f)
  in
  if (&&) b' (q f)
  then f :: (filter_rel_go p q (fst f) b' d')
  else filter_rel_go p q (fst f) b' d'

(** val filter_rel : (rel -> bool) -> (fact -> bool) -> db -> db **)

let filter_rel p q d = match d with
| [] -> []
| f :: _ -> filter_rel_go p q (fst f) (p (fst f)) d

(** val first_key : fact -> value **)

let first_key f =
  VPair ((VStr (fst f)), (match snd f with
                          | [] -> VUnit
                          | v :: _ -> v))

(** val rel_key : fact -> value **)

let rel_key f =
  VStr (fst f)

type ixt =
| IxLeaf
| IxNode of ixt * value * fact list * ixt

(** val ixt_find : value -> ixt -> fact list **)

let rec ixt_find k = function
| IxLeaf -> []
| IxNode (l0, k', fs, r) ->
  (match value_cmp k k' with
   | Eq -> fs
   | Lt -> ixt_find k l0
   | Gt -> ixt_find k r)

(** val runs_find : value -> (value * fact list) list -> fact list **)

let rec runs_find k = function
| [] -> []
| p :: l' ->
  let (k', fs) = p in
  (match value_cmp k k' with
   | Eq -> app fs (runs_find k l')
   | _ -> runs_find k l')

(** val ixt_mk :
    int -> int -> (value * fact list) list -> ixt * (value * fact list) list **)

let rec ixt_mk fuel n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> (IxLeaf, l0))
    (fun f ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> (IxLeaf, l0))
      (fun _ ->
      let nl = Nat.div2 n0 in
      let (lt, rest) = ixt_mk f nl l0 in
      (match rest with
       | [] -> (lt, [])
       | p :: rest' ->
         let (k, fs) = p in
         let (rt, rest'') =
           ixt_mk f (sub (sub n0 (Stdlib.Int.succ 0)) nl) rest'
         in
         ((IxNode (lt, k, fs, rt)), rest'')))
      n0)
    fuel

(** val key_runs : (fact -> value) -> db -> (value * fact list) list **)

let rec key_runs key1 = function
| [] -> []
| f :: d' ->
  (match key_runs key1 d' with
   | [] -> ((key1 f), (f :: [])) :: []
   | p :: rs ->
     let (k, fs) = p in
     (match value_cmp (key1 f) k with
      | Eq -> (k, (f :: fs)) :: rs
      | _ -> ((key1 f), (f :: [])) :: ((k, fs) :: rs)))

(** val keys_sorted : (value * fact list) list -> bool **)

let rec keys_sorted = function
| [] -> true
| p :: t0 ->
  let (k, _) = p in
  (match t0 with
   | [] -> true
   | p0 :: _ ->
     let (k', _) = p0 in
     (match value_cmp k k' with
      | Lt -> keys_sorted t0
      | _ -> false))

type kindex =
| IxTree of ixt * (value * fact list) list
| IxRuns of (value * fact list) list

(** val build_kindex : (fact -> value) -> db -> kindex **)

let build_kindex key1 d =
  let rs = key_runs key1 d in
  if keys_sorted rs
  then let n0 = length rs in
       let (t0, rest) = ixt_mk n0 n0 rs in IxTree (t0, rest)
  else IxRuns rs

(** val kix_find : value -> kindex -> fact list **)

let kix_find k = function
| IxTree (t0, rest) -> app (ixt_find k t0) (runs_find k rest)
| IxRuns l0 -> runs_find k l0

type rentry = fact list * kindex option

type rmap = rentry RMap.t

(** val rm_get : rmap -> value -> fact list **)

let rm_get m k =
  match RMap.find k m with
  | Some e -> fst e
  | None -> []

(** val rm_first : rmap -> value -> fact list **)

let rm_first m k = match k with
| VPair (rk, _) ->
  (match RMap.find rk m with
   | Some r ->
     let (fs, o) = r in
     (match o with
      | Some ki -> kix_find k ki
      | None -> filter (fun f -> value_eqb (first_key f) k) fs)
   | None -> [])
| _ -> []

(** val rm_put : rmap -> (value * fact list) -> rmap **)

let rm_put m kr =
  RMap.add (fst kr)
    ((match rm_get m (fst kr) with
      | [] -> snd kr
      | f :: l0 -> app (snd kr) (f :: l0)),
    None) m

(** val build_rmap : db -> rmap **)

let build_rmap d =
  fold_left rm_put (key_runs rel_key d) RMap.empty

(** val rm_index1 : rmap -> rel -> rmap **)

let rm_index1 m r =
  match RMap.find (VStr r) m with
  | Some r0 ->
    let (fs, o) = r0 in
    (match o with
     | Some _ -> m
     | None -> RMap.add (VStr r) (fs, (Some (build_kindex first_key fs))) m)
  | None -> m

(** val rm_index : rel list -> rmap -> rmap **)

let rm_index rels m =
  fold_left rm_index1 rels m

type index = { ix_map : rmap; ix_srels : rel list }

(** val build_index : rel list -> rel list -> db -> index **)

let build_index rels srels d =
  { ix_map =
    (rm_index rels
      (build_rmap (filter_rel (fun x -> mem0 x srels) (fun _ -> true) d)));
    ix_srels = srels }

(** val ix_find : value -> index -> fact list **)

let ix_find k ix =
  rm_first ix.ix_map k

(** val rel_find : rel -> index -> fact list **)

let rel_find r ix =
  rm_get ix.ix_map (VStr r)

(** val bound_val : env -> pat -> value option **)

let bound_val e = function
| PVar x -> lookup e x
| PWild -> None
| PConst c -> Some c

(** val pat_vars : pat list -> string list **)

let rec pat_vars = function
| [] -> []
| p :: ps' -> (match p with
               | PVar x -> x :: (pat_vars ps')
               | _ -> pat_vars ps')

(** val first_bound : string list -> pat list -> bool **)

let first_bound bound = function
| [] -> false
| p :: _ ->
  (match p with
   | PVar x ->
     existsb ((fun (a : string) b -> a == b || String.equal a b) x) bound
   | PWild -> false
   | PConst _ -> true)

(** val ix_rels : string list -> literal list -> rel list **)

let rec ix_rels bound = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     app (if first_bound bound ps then r :: [] else [])
       (ix_rels (app (pat_vars ps) bound) ls')
   | LNeg (r, ps) ->
     app (if first_bound bound ps then r :: [] else []) (ix_rels bound ls')
   | LBind (x, _) -> ix_rels (x :: bound) ls'
   | LGuard _ -> ix_rels bound ls'
   | LIn (x, _) -> ix_rels (x :: bound) ls')

(** val body_rels : literal list -> rel list **)

let rec body_rels = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (r, _) -> r :: (body_rels ls')
   | LNeg (r, _) -> r :: (body_rels ls')
   | _ -> body_rels ls')

(** val cands :
    rel list -> rel list -> index -> db -> env -> rel -> pat list -> fact list **)

let cands rels srels ix d e r ps =
  match if mem0 r rels
        then (match ps with
              | [] -> None
              | p0 :: _ -> bound_val e p0)
        else None with
  | Some v -> ix_find (VPair ((VStr r), v)) ix
  | None -> if mem0 r srels then rel_find r ix else d

(** val eval_body_ix :
    rel list -> rel list -> index -> db -> literal list -> env -> env list **)

let rec eval_body_ix rels srels ix d ls e =
  match ls with
  | [] -> e :: []
  | l0 :: ls' ->
    (match l0 with
     | LPos (r, ps) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match match_pats e ps (snd f) with
               | Some e' -> eval_body_ix rels srels ix d ls' e'
               | None -> [])
         else []) (cands rels srels ix d e r ps)
     | LNeg (r, ps) ->
       if existsb (matches e r ps) (cands rels srels ix d e r ps)
       then []
       else eval_body_ix rels srels ix d ls' e
     | LBind (x, e0) ->
       (match eval e e0 with
        | Some v -> eval_body_ix rels srels ix d ls' ((x, v) :: e)
        | None -> [])
     | LGuard e0 ->
       (match eval e e0 with
        | Some v ->
          (match v with
           | VBool b -> if b then eval_body_ix rels srels ix d ls' e else []
           | _ -> [])
        | None -> [])
     | LIn (x, e0) ->
       (match eval e e0 with
        | Some l1 ->
          flat_map (fun v -> eval_body_ix rels srels ix d ls' ((x, v) :: e))
            (elems l1)
        | None -> []))

(** val sols : db -> rule -> env list **)

let sols d r =
  match body_rels r.body with
  | [] -> eval_body d r.body []
  | r0 :: l0 ->
    let srels = r0 :: l0 in
    let rels = ix_rels [] r.body in
    eval_body_ix rels srels (build_index rels srels d) d r.body []

(** val apply_plain : db -> rule -> db **)

let apply_plain d r =
  flat_map (fun e ->
    match eval_exprs e r.head_args with
    | Some vs -> (r.head, vs) :: []
    | None -> []) (sols d r)

(** val vals_eqb : value list -> value list -> bool **)

let vals_eqb a b =
  if list_eq_dec value_eq_dec a b then true else false

(** val agg_pairs : db -> rule -> expr -> (value list * value) list **)

let agg_pairs d r e =
  flat_map (fun e0 ->
    match eval_exprs e0 r.head_args with
    | Some k -> (match eval e0 e with
                 | Some v -> (k, v) :: []
                 | None -> [])
    | None -> []) (sols d r)

(** val vals_cmp : value list -> value list -> comparison **)

let rec vals_cmp a b =
  match a with
  | [] -> (match b with
           | [] -> Eq
           | _ :: _ -> Lt)
  | x :: a' ->
    (match b with
     | [] -> Gt
     | y :: b' -> (match value_cmp x y with
                   | Eq -> vals_cmp a' b'
                   | x0 -> x0))

module KeyOrder =
 struct
  type t = value list * value

  (** val leb : t -> t -> bool **)

  let leb a b =
    match fst a with
    | [] -> (match vals_cmp [] (fst b) with
             | Gt -> false
             | _ -> true)
    | v :: l0 ->
      (match v with
       | VInt x ->
         (match l0 with
          | [] ->
            let ka = (VInt x) :: [] in
            (match fst b with
             | [] -> (match vals_cmp ka [] with
                      | Gt -> false
                      | _ -> true)
             | v0 :: l1 ->
               (match v0 with
                | VInt y ->
                  (match l1 with
                   | [] -> Z.leb x y
                   | v1 :: l2 ->
                     (match vals_cmp ka ((VInt y) :: (v1 :: l2)) with
                      | Gt -> false
                      | _ -> true))
                | x0 ->
                  (match vals_cmp ka (x0 :: l1) with
                   | Gt -> false
                   | _ -> true)))
          | v0 :: l1 ->
            (match vals_cmp ((VInt x) :: (v0 :: l1)) (fst b) with
             | Gt -> false
             | _ -> true))
       | x -> (match vals_cmp (x :: l0) (fst b) with
               | Gt -> false
               | _ -> true))
 end

(** val kmerge :
    (value list * value) list -> (value list * value) list -> (value
    list * value) list **)

let rec kmerge l1 l2 =
  let rec kmerge_aux l3 =
    match l1 with
    | [] -> l3
    | a :: l1' ->
      (match l3 with
       | [] -> l1
       | b :: l2' ->
         if KeyOrder.leb a b
         then a :: (kmerge l1' l3)
         else b :: (kmerge_aux l2'))
  in kmerge_aux l2

(** val kpairs :
    (value list * value) list list -> (value list * value) list list **)

let rec kpairs ls = match ls with
| [] -> ls
| a :: l0 ->
  (match l0 with
   | [] -> ls
   | b :: rest -> (kmerge a b) :: (kpairs rest))

(** val kall :
    int -> (value list * value) list list -> (value list * value) list **)

let rec kall fuel ls = match ls with
| [] -> []
| a :: l0 ->
  (match l0 with
   | [] -> a
   | _ :: _ ->
     ((fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> concat ls)
        (fun f -> kall f (kpairs ls))
        fuel))

(** val ksort : (value list * value) list -> (value list * value) list **)

let ksort l0 =
  kall (length l0) (map (fun x -> x :: []) l0)

(** val runs : (value list * value) list -> (value list * value list) list **)

let rec runs = function
| [] -> []
| p :: ps' ->
  let (k, v) = p in
  (match runs ps' with
   | [] -> (k, (v :: [])) :: []
   | p0 :: rest ->
     let (k', vs) = p0 in
     if vals_eqb k k'
     then (k, (v :: vs)) :: rest
     else (k, (v :: [])) :: ((k', vs) :: rest))

(** val apply_agg_ps : rel -> (value list * value) list -> db **)

let apply_agg_ps h ps = match ps with
| [] -> []
| p :: _ ->
  let (k0, _) = p in
  if forallb (fun kv -> vals_eqb (fst kv) k0) ps
  then (h, (app k0 ((list_to_value (canon (map snd ps))) :: []))) :: []
  else map (fun kvs -> (h,
         (app (fst kvs) ((list_to_value (canon (snd kvs))) :: []))))
         (runs (ksort ps))

(** val apply_agg : db -> rule -> expr -> db **)

let apply_agg d r e =
  apply_agg_ps r.head (agg_pairs d r e)

(** val apply_rule : db -> rule -> db **)

let apply_rule d r =
  match r.ragg with
  | Some e -> apply_agg d r e
  | None -> apply_plain d r

(** val fact_eq_dec : fact -> fact -> bool **)

let fact_eq_dec a b =
  let (a0, b0) = a in
  let (r, l0) = b in
  if String.equal a0 r then list_eq_dec value_eq_dec b0 l0 else false

(** val fact_eqb : fact -> fact -> bool **)

let fact_eqb a b =
  if fact_eq_dec a b then true else false

(** val fact_cmp_def : fact -> fact -> comparison **)

let fact_cmp_def f g =
  match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
          (fst f) (fst g) with
  | Eq -> vals_cmp (snd f) (snd g)
  | x -> x

(** val fact_cmp : fact -> fact -> comparison **)

let fact_cmp = (fun f g -> if f == g then Eq else fact_cmp_def f g)

(** val sorted_b : db -> bool **)

let rec sorted_b = function
| [] -> true
| x :: t0 ->
  (match t0 with
   | [] -> true
   | y :: _ -> (match fact_cmp x y with
                | Lt -> sorted_b t0
                | _ -> false))

module FactOrder =
 struct
  type t = fact

  (** val leb : fact -> fact -> bool **)

  let leb a b =
    cle fact_cmp a b
 end

module FactSort = Sort(FactOrder)

(** val norm : db -> db **)

let norm fs =
  if sorted_b fs then fs else dedup fact_cmp (FactSort.sort fs)

(** val merge0 : db -> db -> db * bool **)

let rec merge0 a = match a with
| [] -> (fun b -> (b, false))
| x :: a' ->
  let rec merge_b b = match b with
  | [] -> (a, true)
  | y :: b' ->
    (match fact_cmp x y with
     | Eq -> let (m, ch) = merge0 a' b' in ((x :: m), ch)
     | Lt -> let (m, _) = merge0 a' b in ((x :: m), true)
     | Gt -> let (m, ch) = merge_b b' in ((y :: m), ch))
  in merge_b

(** val add_facts : db -> db -> db **)

let add_facts fs d =
  fst (merge0 (norm fs) d)

(** val fresh : db -> db -> db **)

let rec fresh a = match a with
| [] -> (fun _ -> [])
| x :: a' ->
  let rec fresh_b b = match b with
  | [] -> a
  | y :: b' ->
    (match fact_cmp x y with
     | Eq -> fresh a' b'
     | Lt -> x :: (fresh a' b)
     | Gt -> fresh_b b')
  in fresh_b

(** val pvars : pat list -> string list option **)

let rec pvars = function
| [] -> Some []
| p :: ps' ->
  (match p with
   | PVar x -> (match pvars ps' with
                | Some xs -> Some (x :: xs)
                | None -> None)
   | _ -> None)

(** val evars : expr list -> string list option **)

let rec evars = function
| [] -> Some []
| e :: es' ->
  (match e with
   | EVar x -> (match evars es' with
                | Some xs -> Some (x :: xs)
                | None -> None)
   | _ -> None)

(** val distinct : string list -> bool **)

let rec distinct = function
| [] -> true
| x :: xs' ->
  (&&)
    (negb
      (existsb ((fun (a : string) b -> a == b || String.equal a b) x) xs'))
    (distinct xs')

(** val copy_of : rule -> (rel * int) option **)

let copy_of r =
  match r.ragg with
  | Some _ -> None
  | None ->
    (match r.body with
     | [] -> None
     | l0 :: l1 ->
       (match l0 with
        | LPos (x, ps) ->
          (match l1 with
           | [] ->
             (match pvars ps with
              | Some xs ->
                (match evars r.head_args with
                 | Some ys ->
                   if (&&)
                        ((&&)
                          ((fun (a : string) b -> a == b || String.equal a b)
                            r.head x)
                          (distinct xs))
                        (if list_eq_dec String.equal xs ys
                         then true
                         else false)
                   then Some (x, (length xs))
                   else None
                 | None -> None)
              | None -> None)
           | _ :: _ -> None)
        | _ -> None))

(** val copy_out : db -> rel -> int -> db **)

let copy_out src x n0 =
  filter_rel (fun y ->
    (fun (a : string) b -> a == b || String.equal a b) y x) (fun f ->
    (=) (length (snd f)) n0) src

(** val rule_out : db -> rule -> db **)

let rule_out src r =
  match copy_of r with
  | Some p -> let (x, n0) = p in copy_out src x n0
  | None -> apply_rule src r

(** val apply_all : db -> rule list -> db -> db * bool **)

let apply_all src rs acc =
  fold_left (fun st r ->
    let (l0, ch) = st in
    let (l', ch') = merge0 (norm (rule_out src r)) l0 in (l', ((||) ch ch')))
    rs (acc, false)

(** val reads_own : rule list -> bool **)

let reads_own rs =
  existsb (fun r ->
    existsb (fun l0 ->
      match l0 with
      | LPos (x, _) -> mem0 x (heads rs)
      | LNeg (x, _) -> mem0 x (heads rs)
      | _ -> false) r.body)
    rs

(** val saturate_ref : int -> rule list -> db -> db option **)

let rec saturate_ref fuel rs d =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n0 ->
    let (d', ch) = apply_all d rs d in
    if negb (reads_own rs)
    then Some d'
    else if ch then saturate_ref n0 rs d' else Some d)
    fuel

(** val frozen_rel : rule list -> rel -> bool **)

let frozen_rel rs x =
  negb (mem0 x (heads rs))

(** val body_frozen : rule list -> rule -> bool **)

let body_frozen rs r =
  forallb (fun l0 ->
    match l0 with
    | LPos (x, _) -> frozen_rel rs x
    | LNeg (x, _) -> frozen_rel rs x
    | _ -> true) r.body

(** val stratum_ix_rels : rule list -> rel list **)

let stratum_ix_rels rs =
  filter (frozen_rel rs) (flat_map (fun r -> ix_rels [] r.body) rs)

(** val stratum_rd_rels : rule list -> rel list **)

let stratum_rd_rels rs =
  filter (frozen_rel rs) (flat_map (fun r -> body_rels r.body) rs)

(** val plain_of : env list -> rule -> db **)

let plain_of sl r =
  flat_map (fun e ->
    match eval_exprs e r.head_args with
    | Some vs -> (r.head, vs) :: []
    | None -> []) sl

(** val pairs_of : env list -> rule -> expr -> (value list * value) list **)

let pairs_of sl r e =
  flat_map (fun e0 ->
    match eval_exprs e0 r.head_args with
    | Some k -> (match eval e0 e with
                 | Some v -> (k, v) :: []
                 | None -> [])
    | None -> []) sl

(** val rule_of : env list -> rule -> db **)

let rule_of sl r =
  match r.ragg with
  | Some e -> apply_agg_ps r.head (pairs_of sl r e)
  | None -> plain_of sl r

(** val sols_c : rel list -> index -> db -> rule -> env list **)

let sols_c rels ix d r =
  match filter (fun x -> mem0 x rels) (ix_rels [] r.body) with
  | [] ->
    (match filter (fun x -> mem0 x ix.ix_srels) (body_rels r.body) with
     | [] -> eval_body d r.body []
     | r0 :: l0 -> eval_body_ix [] (r0 :: l0) ix d r.body [])
  | r0 :: l0 ->
    eval_body_ix (r0 :: l0)
      (filter (fun x -> mem0 x ix.ix_srels) (body_rels r.body)) ix d r.body []

(** val copy_out_ix : index -> db -> rel -> int -> db **)

let copy_out_ix ix src x n0 =
  if mem0 x ix.ix_srels
  then filter (fun f -> (=) (length (snd f)) n0) (rel_find x ix)
  else copy_out src x n0

(** val fast_out : rel list -> index -> db -> rule -> db **)

let fast_out rels ix src r =
  match copy_of r with
  | Some p -> let (x, n0) = p in copy_out_ix ix src x n0
  | None -> rule_of (sols_c rels ix src r) r

(** val count_own : (rel -> bool) -> literal list -> int **)

let rec count_own own = function
| [] -> 0
| l0 :: ls' ->
  (match l0 with
   | LPos (x, _) ->
     add (if own x then Stdlib.Int.succ 0 else 0) (count_own own ls')
   | _ -> count_own own ls')

(** val own_neg : (rel -> bool) -> literal list -> bool **)

let own_neg own ls =
  existsb (fun l0 -> match l0 with
                     | LNeg (x, _) -> own x
                     | _ -> false) ls

(** val linear : rule list -> rule -> bool **)

let linear rs r =
  let own = fun x -> mem0 x (heads rs) in
  (match r.ragg with
   | Some _ -> false
   | None ->
     (&&) ((=) (count_own own r.body) (Stdlib.Int.succ 0))
       (negb (own_neg own r.body)))

(** val contrib :
    rel list -> index -> rule list -> db -> db option -> db -> rule -> db
    option **)

let contrib rels ix rs frz delta src r =
  match delta with
  | Some dl ->
    if body_frozen rs r
    then None
    else Some (fast_out rels ix (if linear rs r then app dl frz else src) r)
  | None -> Some (fast_out rels ix src r)

(** val sn_step :
    (rule -> db option) -> ((db * bool) * db) -> rule -> (db * bool) * db **)

let sn_step c st r =
  match c r with
  | Some x ->
    let (p, nd) = st in
    let (l0, ch) = p in
    let out = norm x in
    let (l', ch') = merge0 out l0 in
    ((l', ((||) ch ch')), (app (fresh out l0) nd))
  | None -> st

(** val apply_all_sn :
    rel list -> index -> rule list -> db -> db option -> db ->
    (db * bool) * db **)

let apply_all_sn rels ix rs frz delta src =
  fold_left (sn_step (contrib rels ix rs frz delta src)) rs ((src, false), [])

(** val sat_loop :
    int -> rel list -> index -> rule list -> db -> db option -> db -> db
    option **)

let rec sat_loop fuel rels ix rs frz delta d =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n0 ->
    let (p, nd) = apply_all_sn rels ix rs frz delta d in
    let (d', ch) = p in
    if negb (reads_own rs)
    then Some d'
    else if ch then sat_loop n0 rels ix rs frz (Some nd) d' else Some d)
    fuel

(** val sat_split :
    int -> rel list -> index -> rule list -> db -> db option -> db -> db
    option **)

let rec sat_split fuel rels ix rs frz delta own =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n0 ->
    let (p, nd) =
      fold_left (sn_step (contrib rels ix rs frz delta (app own frz))) rs
        ((own, false), [])
    in
    let (own', ch) = p in
    if ch
    then sat_split n0 rels ix rs frz (Some nd) own'
    else Some (fst (merge0 own frz)))
    fuel

(** val saturate : int -> rule list -> db -> db option **)

let saturate fuel rs d =
  let rels = stratum_ix_rels rs in
  let ix = build_index rels (stratum_rd_rels rs) d in
  if reads_own rs
  then if sorted_b d
       then sat_split fuel rels ix rs
              (filter_rel (frozen_rel rs) (fun _ -> true) d) None
              (filter_rel (fun x -> negb (frozen_rel rs x)) (fun _ -> true) d)
       else saturate_ref fuel rs d
  else sat_loop fuel rels ix rs [] None d

(** val run_strata : int -> rule list list -> db -> db option **)

let rec run_strata fuel ss d =
  match ss with
  | [] -> Some d
  | s :: ss' ->
    (match saturate fuel s d with
     | Some d' -> run_strata fuel ss' d'
     | None -> None)

(** val rm_merge : rmap -> (value * fact list) -> rmap **)

let rm_merge m kr =
  RMap.add (fst kr) ((fst (merge0 (snd kr) (rm_get m (fst kr)))), None) m

(** val rm_add : db -> rmap -> rmap **)

let rm_add fs m =
  fold_left rm_merge (key_runs rel_key (norm fs)) m

(** val flat_out : rmap -> rule -> db **)

let flat_out m r =
  match copy_of r with
  | Some p ->
    let (x, n0) = p in
    filter (fun f -> (=) (length (snd f)) n0) (rm_get m (VStr x))
  | None ->
    rule_of
      (eval_body_ix (ix_rels [] r.body) (body_rels r.body) { ix_map = m;
        ix_srels = [] } [] r.body [])
      r

(** val rules_ix_rels : rule list -> rel list **)

let rules_ix_rels rs =
  flat_map (fun r -> ix_rels [] r.body) rs

(** val run_strata_p :
    int -> rule list list -> db -> db -> rmap -> (db * rmap) option **)

let rec run_strata_p fuel ss d0 pend m =
  match ss with
  | [] -> Some ((fst (merge0 (norm pend) d0)), m)
  | s :: ss' ->
    if reads_own s
    then (match saturate fuel s (fst (merge0 (norm pend) d0)) with
          | Some d' ->
            run_strata_p fuel ss' d' []
              (rm_add
                (filter_rel (fun x -> mem0 x (heads s)) (fun _ -> true) d') m)
          | None -> None)
    else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> None)
            (fun _ ->
            let m1 = rm_index (rules_ix_rels s) m in
            let out = flat_map (flat_out m1) s in
            run_strata_p fuel ss' d0 (app out pend) (rm_add out m1))
            fuel)

(** val strata_m : int -> rule list list -> db -> (db * rmap) option **)

let strata_m fuel ss d0 =
  if sorted_b d0
  then run_strata_p fuel ss d0 [] (build_rmap d0)
  else (match run_strata fuel ss d0 with
        | Some d -> Some (d, (build_rmap d))
        | None -> None)

module RuleOrder =
 struct
  type t = rule

  (** val leb : rule -> rule -> bool **)

  let leb a b =
    match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
            b.head a.head with
    | Gt -> false
    | _ -> true
 end

module RuleSort = Sort(RuleOrder)

(** val next_state_m : rule list -> rmap -> db **)

let next_state_m rs m =
  let m1 = rm_index (rules_ix_rels rs) m in
  fst
    (fold_left (fun st r ->
      let (l0, ch) = st in
      let (l', ch') = merge0 (norm (flat_out m1 r)) l0 in (l', ((||) ch ch')))
      (RuleSort.sort rs) ([], false))

(** val has_role : reldecl list -> role -> fact -> bool **)

let has_role d ro f =
  match find_decl d (fst f) with
  | Some dcl -> role_eqb dcl.rrole ro
  | None -> false

(** val outputs : reldecl list -> db -> db **)

let outputs d d0 =
  filter_rel (fun x -> has_role d Output (x, [])) (fun _ -> true) d0

(** val tick : int -> prog -> db -> db -> (db * db) option **)

let tick fuel p state inputs =
  match strata_m fuel p.strata (add_facts inputs state) with
  | Some p0 ->
    let (d, m) = p0 in
    let outs = outputs p.decls d in
    let state' = next_state_m p.next_rules m in Some (state', outs)
  | None -> None

(** val vsize : value -> int **)

let rec vsize = function
| VInt z0 -> Stdlib.Int.succ (zwords z0)
| VStr s -> Stdlib.Int.succ (String.length s)
| VPair (a, b) -> Stdlib.Int.succ (add (vsize a) (vsize b))
| VInl a -> Stdlib.Int.succ (vsize a)
| VInr a -> Stdlib.Int.succ (vsize a)
| VCons (a, b) -> Stdlib.Int.succ (add (vsize a) (vsize b))
| _ -> Stdlib.Int.succ 0

type bexp =
| BC of int
| BV of int
| BAdd of bexp * bexp
| BMul of bexp * bexp
| BMax of bexp * bexp
| BW of bexp

(** val bment : int -> bexp -> bool **)

let rec bment i = function
| BC _ -> false
| BV j -> (=) i j
| BAdd (p0, q) -> (||) (bment i p0) (bment i q)
| BMul (p0, q) -> (||) (bment i p0) (bment i q)
| BMax (p0, q) -> (||) (bment i p0) (bment i q)
| BW p0 -> bment i p0

(** val bfresh : int -> bexp -> bool **)

let rec bfresh n0 = function
| BC _ -> true
| BV j -> Nat.ltb j n0
| BAdd (p0, q) -> (&&) (bfresh n0 p0) (bfresh n0 q)
| BMul (p0, q) -> (&&) (bfresh n0 p0) (bfresh n0 q)
| BMax (p0, q) -> (&&) (bfresh n0 p0) (bfresh n0 q)
| BW p0 -> bfresh n0 p0

(** val bsubst : int -> bexp -> bexp -> bexp **)

let rec bsubst i q = function
| BC k -> BC k
| BV j -> if (=) i j then q else BV j
| BAdd (a, b) -> BAdd ((bsubst i q a), (bsubst i q b))
| BMul (a, b) -> BMul ((bsubst i q a), (bsubst i q b))
| BMax (a, b) -> BMax ((bsubst i q a), (bsubst i q b))
| BW a -> BW (bsubst i q a)

(** val lin : int -> bexp -> bexp option **)

let rec lin i p =
  if negb (bment i p)
  then Some p
  else (match p with
        | BV _ -> Some (BC 0)
        | BAdd (a, b) ->
          if bment i a
          then if bment i b
               then None
               else (match lin i a with
                     | Some r -> Some (BAdd (r, b))
                     | None -> None)
          else (match lin i b with
                | Some r -> Some (BAdd (a, r))
                | None -> None)
        | BMax (a, b) ->
          (match lin i a with
           | Some r1 ->
             (match lin i b with
              | Some r2 -> Some (BMax (r1, r2))
              | None -> None)
           | None -> None)
        | _ -> None)

(** val ldec : int -> bexp -> (bexp * bexp) option **)

let rec ldec i p =
  if negb (bment i p)
  then Some (p, (BC 0))
  else (match p with
        | BC _ -> Some (p, (BC 0))
        | BV _ -> Some ((BC 0), (BC (Stdlib.Int.succ 0)))
        | BAdd (a, b) ->
          (match ldec i a with
           | Some p0 ->
             let (a1, b1) = p0 in
             (match ldec i b with
              | Some p1 ->
                let (a2, b2) = p1 in Some ((BAdd (a1, a2)), (BAdd (b1, b2)))
              | None -> None)
           | None -> None)
        | BMul (a, b) ->
          if bment i a
          then if bment i b
               then None
               else (match ldec i a with
                     | Some p0 ->
                       let (a1, b1) = p0 in
                       Some ((BMul (a1, b)), (BMul (b1, b)))
                     | None -> None)
          else (match ldec i b with
                | Some p0 ->
                  let (a2, b2) = p0 in Some ((BMul (a, a2)), (BMul (a, b2)))
                | None -> None)
        | BMax (a, b) ->
          (match ldec i a with
           | Some p0 ->
             let (a1, b1) = p0 in
             (match ldec i b with
              | Some p1 ->
                let (a2, b2) = p1 in Some ((BMax (a1, a2)), (BMax (b1, b2)))
              | None -> None)
           | None -> None)
        | BW _ -> None)

(** val ldsplit : int -> bexp -> bexp -> bexp * bexp **)

let ldsplit i q p =
  match ldec i p with
  | Some ab -> ab
  | None -> ((bsubst i q p), (BC 0))

(** val sdec : int -> bexp -> bexp * bexp **)

let rec sdec i p =
  if negb (bment i p)
  then (p, (BC 0))
  else (match p with
        | BC _ -> (p, (BC 0))
        | BV _ -> ((BC 0), p)
        | BAdd (a, b) ->
          let (a1, g1) = sdec i a in
          let (a2, g2) = sdec i b in ((BAdd (a1, a2)), (BAdd (g1, g2)))
        | BMul (a, b) ->
          let (a1, g1) = sdec i a in
          let (a2, g2) = sdec i b in
          ((BMul (a1, a2)), (BAdd ((BAdd ((BMul (a1, g2)), (BMul (g1, a2)))),
          (BMul (g1, g2)))))
        | BMax (a, b) ->
          let (a1, g1) = sdec i a in
          let (a2, g2) = sdec i b in ((BMax (a1, a2)), (BAdd (g1, g2)))
        | BW a ->
          let (a1, g1) = sdec i a in
          ((BAdd ((BC (Stdlib.Int.succ 0)), a1)), g1))

(** val uok : unop -> bool **)

let uok = function
| OFromByte -> false
| ORev -> false
| _ -> true

(** val bok : binop -> bool **)

let bok = function
| OSlice -> false
| OByte -> false
| OFind -> false
| OSplit -> false
| ORepeat -> false
| OSliceChars -> false
| _ -> true

(** val usize : unop -> bexp -> bexp **)

let usize o s =
  match o with
  | ONot -> BC (Stdlib.Int.succ 0)
  | OStrLen -> BAdd (s, (BC (Stdlib.Int.succ 0)))
  | OShow ->
    BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BMul ((BC
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), s)))
  | OEscape ->
    BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))), s)
  | OParseInt -> BAdd (s, (BC (Stdlib.Int.succ 0)))
  | OChars ->
    BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))), s)
  | OCharLen -> BAdd (s, (BC (Stdlib.Int.succ 0)))
  | OFromByte -> BC 0
  | ORev -> BC 0
  | _ -> s

(** val ucost : unop -> bexp -> bexp **)

let ucost o s =
  match o with
  | ONeg -> s
  | OShow -> BAdd ((BC k_show1), (BMul ((BC k_show), (BMul (s, s)))))
  | OEscape -> BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), s)
  | OJoin -> s
  | OParseInt ->
    BAdd ((BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0))))), s)), (BMul (s, s)))
  | OChars ->
    BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))), s)
  | OLower -> BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), s)
  | OUpper -> BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), s)
  | OCharLen -> s
  | _ -> BC 0

(** val bsize : binop -> bexp -> bexp -> bexp **)

let bsize o s1 s2 =
  match o with
  | OAdd -> BAdd (s1, s2)
  | OSub -> BAdd (s1, s2)
  | OMul -> BAdd (s1, s2)
  | ODiv -> BAdd (s1, s2)
  | OMod -> BAdd (s1, s2)
  | OLt -> BC (Stdlib.Int.succ 0)
  | OLe -> BC (Stdlib.Int.succ 0)
  | OEq -> BC (Stdlib.Int.succ 0)
  | OAnd -> BC (Stdlib.Int.succ 0)
  | OOr -> BC (Stdlib.Int.succ 0)
  | OConcat -> BAdd (s1, s2)
  | OPrefix -> BC (Stdlib.Int.succ 0)
  | _ -> BC 0

(** val bcost : binop -> bexp -> bexp -> bexp **)

let bcost o s1 s2 =
  match o with
  | OAdd -> BAdd (s1, s2)
  | OSub -> BAdd (s1, s2)
  | OMul -> BAdd ((BMul (s1, s2)), (BAdd (s1, s2)))
  | ODiv -> BAdd ((BMul (s1, s2)), (BAdd (s1, s2)))
  | OMod -> BAdd ((BMul (s1, s2)), (BAdd (s1, s2)))
  | OLt -> BAdd (s1, s2)
  | OLe -> BAdd (s1, s2)
  | OEq -> s1
  | OConcat -> BAdd (s1, s2)
  | OPrefix -> s1
  | _ -> BC 0

type shape =
| SL of bexp
| SP of shape * shape
| SN of bexp
| SV of bexp * shape

(** val flat : shape -> bexp **)

let rec flat = function
| SL b -> b
| SP (a, c) -> BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((flat a), (flat c))))
| SN b -> BAdd ((BC (Stdlib.Int.succ 0)), (BW b))
| SV (b, e) ->
  BAdd ((BC (Stdlib.Int.succ 0)), (BMul (b, (BAdd ((BC (Stdlib.Int.succ 0)),
    (flat e))))))

(** val join0 : shape -> shape -> shape **)

let rec join0 s t0 =
  match s with
  | SL _ -> SL (BMax ((flat s), (flat t0)))
  | SP (s1, s2) ->
    (match t0 with
     | SP (t1, t2) -> SP ((join0 s1 t1), (join0 s2 t2))
     | _ -> SL (BMax ((flat s), (flat t0))))
  | SN b ->
    (match t0 with
     | SN c -> SN (BMax (b, c))
     | _ -> SL (BMax ((flat s), (flat t0))))
  | SV (b, e) ->
    (match t0 with
     | SV (c, f) -> SV ((BMax (b, c)), (join0 e f))
     | _ -> SL (BMax ((flat s), (flat t0))))

(** val cshape : shape -> shape -> shape **)

let cshape sa sd = match sd with
| SV (b, e) -> SV ((BAdd (b, (BC (Stdlib.Int.succ 0)))), (join0 sa e))
| _ -> SL (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((flat sa), (flat sd)))))

(** val shape_of : value -> shape **)

let rec shape_of v = match v with
| VInt z0 -> SN (BC (Z.to_nat (Z.abs z0)))
| VPair (a, c) -> SP ((shape_of a), (shape_of c))
| _ -> SL (BC (vsize v))

(** val sfst : shape -> shape **)

let sfst = function
| SL b -> SL b
| SP (a, _) -> a
| _ -> SL (BC 0)

(** val ssnd : shape -> shape **)

let ssnd = function
| SL b -> SL b
| SP (_, c) -> c
| _ -> SL (BC 0)

(** val desn : shape -> shape **)

let rec desn = function
| SP (a, c) -> SP ((desn a), (desn c))
| SN b -> SL (flat (SN b))
| x -> x

(** val nleaves : shape -> int **)

let rec nleaves = function
| SP (a, c) -> add (nleaves a) (nleaves c)
| _ -> Stdlib.Int.succ 0

(** val leaves : shape -> bexp list **)

let rec leaves s = match s with
| SL b -> b :: []
| SP (a, c) -> app (leaves a) (leaves c)
| SN b -> b :: []
| SV (_, _) -> (flat s) :: []

(** val absh : shape -> int -> shape **)

let rec absh s k =
  match s with
  | SP (a, c) -> SP ((absh a k), (absh c (add k (nleaves a))))
  | SN _ -> SN (BV k)
  | _ -> SL (BV k)

(** val comps : shape -> shape -> bexp list option **)

let rec comps s t0 =
  match s with
  | SP (a, c) ->
    (match t0 with
     | SP (t1, t2) ->
       (match comps a t1 with
        | Some l1 ->
          (match comps c t2 with
           | Some l2 -> Some (app l1 l2)
           | None -> None)
        | None -> None)
     | _ -> None)
  | SN _ -> (match t0 with
             | SN b -> Some (b :: [])
             | _ -> None)
  | _ -> Some ((flat t0) :: [])

(** val fill : shape -> bexp list -> shape **)

let rec fill s l0 =
  match s with
  | SP (a, c) ->
    SP ((fill a (firstn (nleaves a) l0)), (fill c (skipn (nleaves a) l0)))
  | SN _ -> SN (nth 0 l0 (BC 0))
  | _ -> SL (nth 0 l0 (BC 0))

(** val msubst : int -> bexp list -> bexp -> bexp **)

let rec msubst n0 f = function
| BC k -> BC k
| BV i ->
  if (&&) ((<=) n0 i) (Nat.ltb i (add n0 (length f)))
  then nth (sub i n0) f (BC 0)
  else BV i
| BAdd (a, b) -> BAdd ((msubst n0 f a), (msubst n0 f b))
| BMul (a, b) -> BMul ((msubst n0 f a), (msubst n0 f b))
| BMax (a, b) -> BMax ((msubst n0 f a), (msubst n0 f b))
| BW a -> BW (msubst n0 f a)

(** val lins : int -> int -> bexp list -> bexp list option **)

let rec lins n0 k = function
| [] -> Some []
| c0 :: c' ->
  (match lin (add n0 k) c0 with
   | Some r ->
     (match lins n0 (Stdlib.Int.succ k) c' with
      | Some r0 -> Some (r :: r0)
      | None -> None)
   | None -> None)

(** val fstep :
    int -> bexp -> bexp list -> bexp list -> bexp list -> bexp list **)

let fstep n0 bl i r f =
  map (fun k -> BAdd ((nth k i (BC 0)), (BMul (bl,
    (msubst n0 f (nth k r (BC 0))))))) (seq 0 (length i))

(** val iter0 : int -> (bexp list -> bexp list) -> bexp list -> bexp list **)

let rec iter0 k f x =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> x)
    (fun k' -> iter0 k' f (f x))
    k

(** val bexp_eq_dec : bexp -> bexp -> bool **)

let rec bexp_eq_dec b x =
  match b with
  | BC k -> (match x with
             | BC k0 -> (=) k k0
             | _ -> false)
  | BV i -> (match x with
             | BV i0 -> (=) i i0
             | _ -> false)
  | BAdd (p, q) ->
    (match x with
     | BAdd (p0, q0) -> if bexp_eq_dec p p0 then bexp_eq_dec q q0 else false
     | _ -> false)
  | BMul (p, q) ->
    (match x with
     | BMul (p0, q0) -> if bexp_eq_dec p p0 then bexp_eq_dec q q0 else false
     | _ -> false)
  | BMax (p, q) ->
    (match x with
     | BMax (p0, q0) -> if bexp_eq_dec p p0 then bexp_eq_dec q q0 else false
     | _ -> false)
  | BW p -> (match x with
             | BW p0 -> bexp_eq_dec p p0
             | _ -> false)

(** val bexps_eqb : bexp list -> bexp list -> bool **)

let bexps_eqb a b =
  if list_eq_dec bexp_eq_dec a b then true else false

(** val fcheck :
    int -> bexp -> bexp list -> bexp list -> bexp list -> bool **)

let fcheck n0 bl i r f =
  (&&) (forallb (bfresh n0) f) (bexps_eqb f (fstep n0 bl i r f))

(** val ushape : unop -> shape -> shape **)

let ushape o sa =
  match o with
  | ONeg -> (match sa with
             | SN m -> SN m
             | _ -> SL (usize o (flat sa)))
  | OStrLen -> SN (flat sa)
  | OCharLen -> SN (flat sa)
  | _ -> SL (usize o (flat sa))

(** val bshape : binop -> shape -> shape -> shape **)

let bshape o sa sd =
  match o with
  | OAdd ->
    (match sa with
     | SN a ->
       (match sd with
        | SN d -> SN (BAdd (a, d))
        | _ -> SL (bsize o (flat sa) (flat sd)))
     | _ -> SL (bsize o (flat sa) (flat sd)))
  | OSub ->
    (match sa with
     | SN a ->
       (match sd with
        | SN d -> SN (BAdd (a, d))
        | _ -> SL (bsize o (flat sa) (flat sd)))
     | _ -> SL (bsize o (flat sa) (flat sd)))
  | OMul ->
    (match sa with
     | SN a ->
       (match sd with
        | SN d -> SN (BMul (a, d))
        | _ -> SL (bsize o (flat sa) (flat sd)))
     | _ -> SL (bsize o (flat sa) (flat sd)))
  | ODiv ->
    (match sa with
     | SN a ->
       (match sd with
        | SN d -> SN (BAdd (a, d))
        | _ -> SL (bsize o (flat sa) (flat sd)))
     | _ -> SL (bsize o (flat sa) (flat sd)))
  | OMod ->
    (match sa with
     | SN a ->
       (match sd with
        | SN d -> SN (BAdd (a, d))
        | _ -> SL (bsize o (flat sa) (flat sd)))
     | _ -> SL (bsize o (flat sa) (flat sd)))
  | _ -> SL (bsize o (flat sa) (flat sd))

(** val fold_try :
    int -> (string * shape) list -> shape -> bexp -> shape -> bexp -> string
    -> string -> (int -> (string * shape) list -> (shape * bexp) option) ->
    (shape * bexp) option **)

let fold_try n0 g sl cl s0 ci x acc eb =
  let m = nleaves s0 in
  let bl = flat sl in
  (match eb (Stdlib.Int.succ (add n0 m)) ((x, (SL (BV (add n0 m)))) :: ((acc,
           (absh s0 n0)) :: g)) with
   | Some p ->
     let (sb, cb) = p in
     (match comps s0 sb with
      | Some c ->
        (match lins n0 0 c with
         | Some r ->
           let d =
             map (fun r0 -> BAdd ((fst (ldsplit (add n0 m) bl r0)),
               (snd (ldsplit (add n0 m) bl r0)))) r
           in
           let i = leaves s0 in
           let f = iter0 (Stdlib.Int.succ m) (fstep n0 bl i d) i in
           if fcheck n0 bl i d f
           then Some ((fill s0 f), (BAdd ((BC (Stdlib.Int.succ
                  (Stdlib.Int.succ 0))), (BAdd (cl, (BAdd (ci, (BAdd ((BMul
                  (bl, (BAdd ((BC (Stdlib.Int.succ 0)),
                  (msubst n0 f (fst (sdec (add n0 m) cb))))))),
                  (msubst n0 f
                    (bsubst (add n0 m) bl (snd (sdec (add n0 m) cb)))))))))))))
           else None
         | None -> None)
      | None -> None)
   | None -> None)

(** val fold_v :
    int -> (string * shape) list -> bexp -> shape -> bexp -> shape -> bexp ->
    string -> string -> (int -> (string * shape) list -> (shape * bexp)
    option) -> (shape * bexp) option **)

let fold_v n0 g nl e cl s0 ci x acc eb =
  let m = nleaves s0 in
  (match eb (add n0 m) ((x, e) :: ((acc, (absh s0 n0)) :: g)) with
   | Some p ->
     let (sb, cb) = p in
     (match comps s0 sb with
      | Some c ->
        (match lins n0 0 c with
         | Some r ->
           let i = leaves s0 in
           let f = iter0 (Stdlib.Int.succ m) (fstep n0 nl i r) i in
           if fcheck n0 nl i r f
           then Some ((fill s0 f), (BAdd ((BC (Stdlib.Int.succ
                  (Stdlib.Int.succ 0))), (BAdd (cl, (BAdd (ci, (BMul (nl,
                  (BAdd ((BC (Stdlib.Int.succ 0)), (msubst n0 f cb))))))))))))
           else None
         | None -> None)
      | None -> None)
   | None -> None)

(** val splain : shape -> bool **)

let splain = function
| SL _ -> true
| _ -> false

(** val fold_all :
    int -> (string * shape) list -> shape -> bexp -> shape -> bexp -> string
    -> string -> (int -> (string * shape) list -> (shape * bexp) option) ->
    (shape * bexp) option **)

let fold_all n0 g sl cl s0 ci x acc eb =
  match match sl with
        | SL _ -> None
        | SP (_, _) -> None
        | SN _ -> None
        | SV (nl, e) ->
          if splain e
          then None
          else (match fold_v n0 g nl e cl s0 ci x acc eb with
                | Some r -> Some r
                | None -> fold_v n0 g nl e cl (desn s0) ci x acc eb) with
  | Some r -> Some r
  | None ->
    (match fold_try n0 g sl cl s0 ci x acc eb with
     | Some r -> Some r
     | None -> fold_try n0 g sl cl (desn s0) ci x acc eb)

(** val ebound :
    int -> (string * shape) list -> expr -> (shape * bexp) option **)

let rec ebound n0 g = function
| EVar x ->
  (match lookup g x with
   | Some p -> Some (p, (BC (Stdlib.Int.succ 0)))
   | None -> None)
| EConst (v, _) -> Some ((shape_of v), (BC (Stdlib.Int.succ 0)))
| EUn (o, a) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     if uok o
     then Some ((ushape o sa), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (ca,
            (ucost o (flat sa)))))))
     else None
   | None -> None)
| EBin (o, a, d) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     (match ebound n0 g d with
      | Some p0 ->
        let (sd, cd) = p0 in
        if bok o
        then Some ((bshape o sa sd), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               (ca, (BAdd (cd, (bcost o (flat sa) (flat sd)))))))))
        else None
      | None -> None)
   | None -> None)
| EPair (a, d) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     (match ebound n0 g d with
      | Some p0 ->
        let (sd, cd) = p0 in
        Some ((SP (sa, sd)), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (ca,
        cd)))))
      | None -> None)
   | None -> None)
| EFst a ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     Some ((sfst sa), (BAdd ((BC (Stdlib.Int.succ 0)), ca)))
   | None -> None)
| ESnd a ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     Some ((ssnd sa), (BAdd ((BC (Stdlib.Int.succ 0)), ca)))
   | None -> None)
| EInl (_, a) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     Some ((SL (BAdd ((BC (Stdlib.Int.succ 0)), (flat sa)))), (BAdd ((BC
     (Stdlib.Int.succ 0)), ca)))
   | None -> None)
| EInr (_, a) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     Some ((SL (BAdd ((BC (Stdlib.Int.succ 0)), (flat sa)))), (BAdd ((BC
     (Stdlib.Int.succ 0)), ca)))
   | None -> None)
| ECase (a, x, l0, y, r) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     (match ebound n0 ((x, (SL (flat sa))) :: g) l0 with
      | Some p0 ->
        let (sl, cl) = p0 in
        (match ebound n0 ((y, (SL (flat sa))) :: g) r with
         | Some p1 ->
           let (sr, cr) = p1 in
           Some ((join0 sl sr), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (ca,
           (BMax (cl, cr)))))))
         | None -> None)
      | None -> None)
   | None -> None)
| EIf (c, a, d) ->
  (match ebound n0 g c with
   | Some p ->
     let (_, cc) = p in
     (match ebound n0 g a with
      | Some p0 ->
        let (sa, ca) = p0 in
        (match ebound n0 g d with
         | Some p1 ->
           let (sd, cd) = p1 in
           Some ((join0 sa sd), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (cc,
           (BMax (ca, cd)))))))
         | None -> None)
      | None -> None)
   | None -> None)
| ELet (x, a, d) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     (match ebound n0 ((x, sa) :: g) d with
      | Some p0 ->
        let (sd, cd) = p0 in
        Some (sd, (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (ca, cd)))))
      | None -> None)
   | None -> None)
| ENil _ -> Some ((SV ((BC 0), (SL (BC 0)))), (BC (Stdlib.Int.succ 0)))
| ECons (a, d) ->
  (match ebound n0 g a with
   | Some p ->
     let (sa, ca) = p in
     (match ebound n0 g d with
      | Some p0 ->
        let (sd, cd) = p0 in
        Some ((cshape sa sd), (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd (ca,
        cd)))))
      | None -> None)
   | None -> None)
| EFold (l0, i, x, acc, body0) ->
  (match ebound n0 g l0 with
   | Some p ->
     let (sl, cl) = p in
     (match ebound n0 g i with
      | Some p0 ->
        let (si, ci) = p0 in
        fold_all n0 g sl cl si ci x acc (fun n' g' -> ebound n' g' body0)
      | None -> None)
   | None -> None)

(** val fvs : string list -> expr -> string list **)

let rec fvs bound = function
| EVar x ->
  if existsb ((fun (a : string) b -> a == b || String.equal a b) x) bound
  then []
  else x :: []
| EUn (_, a) -> fvs bound a
| EBin (_, a, b) -> app (fvs bound a) (fvs bound b)
| EPair (a, b) -> app (fvs bound a) (fvs bound b)
| EFst a -> fvs bound a
| ESnd a -> fvs bound a
| EInl (_, a) -> fvs bound a
| EInr (_, a) -> fvs bound a
| ECase (a, x, l0, y, r) ->
  app (fvs bound a) (app (fvs (x :: bound) l0) (fvs (y :: bound) r))
| EIf (c, a, b) -> app (fvs bound c) (app (fvs bound a) (fvs bound b))
| ELet (x, a, b) -> app (fvs bound a) (fvs (x :: bound) b)
| ECons (a, b) -> app (fvs bound a) (fvs bound b)
| EFold (l0, i, x, acc, b) ->
  app (fvs bound l0) (app (fvs bound i) (fvs (x :: (acc :: bound)) b))
| _ -> []

(** val lit_exprs : literal -> expr list **)

let lit_exprs = function
| LBind (_, e) -> e :: []
| LGuard e -> e :: []
| _ -> []

(** val rule_exprs : rule -> expr list **)

let rule_exprs r =
  app (flat_map lit_exprs r.body)
    (app r.head_args (match r.ragg with
                      | Some e -> e :: []
                      | None -> []))

(** val lit_vars : literal -> string list **)

let lit_vars = function
| LPos (_, ps) -> pat_vars ps
| LBind (x, _) -> x :: []
| _ -> []

(** val rule_vars : rule -> string list **)

let rule_vars r =
  app (flat_map lit_vars r.body) (flat_map (fvs []) (rule_exprs r))

(** val gsyms : int -> string list -> (string * shape) list **)

let rec gsyms k = function
| [] -> []
| x :: xs' -> (x, (SL (BV k))) :: (gsyms (Stdlib.Int.succ k) xs')

(** val sum_costs :
    int -> (string * shape) list -> expr list -> bexp option **)

let rec sum_costs n0 g = function
| [] -> Some (BC 0)
| e :: es' ->
  (match ebound n0 g e with
   | Some p ->
     let (_, c) = p in
     (match sum_costs n0 g es' with
      | Some t0 -> Some (BAdd (c, t0))
      | None -> None)
   | None -> None)

(** val rule_bound : rule -> bexp option **)

let rule_bound r =
  let xs = rule_vars r in sum_costs (length xs) (gsyms 0 xs) (rule_exprs r)

(** val rules_of : prog -> rule list **)

let rules_of p =
  app (concat p.strata) p.next_rules

(** val prog_bounded : prog -> bool **)

let prog_bounded p =
  forallb (fun r -> match rule_bound r with
                    | Some _ -> true
                    | None -> false)
    (rules_of p)

type mono = int list

type poly = (mono * int) list

(** val minsert : int -> mono -> mono **)

let rec minsert i m = match m with
| [] -> i :: []
| j :: m' -> if (<=) i j then i :: m else j :: (minsert i m')

(** val mmul : mono -> mono -> mono **)

let rec mmul a b =
  match a with
  | [] -> b
  | i :: a' -> minsert i (mmul a' b)

(** val pmul : poly -> poly -> poly **)

let pmul p q =
  flat_map (fun t0 ->
    map (fun u -> ((mmul (fst t0) (fst u)), (mul (snd t0) (snd u)))) q) p

(** val bpoly : bexp -> poly **)

let rec bpoly = function
| BC k ->
  ((fun fO fS n -> if n=0 then fO () else fS (n-1))
     (fun _ -> [])
     (fun _ -> ([], k) :: [])
     k)
| BV i -> ((i :: []), (Stdlib.Int.succ 0)) :: []
| BAdd (p, q) -> app (bpoly p) (bpoly q)
| BMul (p, q) -> pmul (bpoly p) (bpoly q)
| BMax (p, q) -> app (bpoly p) (bpoly q)
| BW p -> ([], (Stdlib.Int.succ 0)) :: (bpoly p)

(** val mono_eqb : mono -> mono -> bool **)

let mono_eqb a b =
  if list_eq_dec (=) a b then true else false

(** val padd1 : (mono * int) -> poly -> poly **)

let rec padd1 t0 = function
| [] -> t0 :: []
| u :: p' ->
  if mono_eqb (fst t0) (fst u)
  then ((fst u), (add (snd t0) (snd u))) :: p'
  else u :: (padd1 t0 p')

(** val pnorm : poly -> poly **)

let pnorm p =
  filter (fun t0 -> negb ((=) (snd t0) 0)) (fold_right padd1 [] p)

(** val rule_poly : rule -> poly option **)

let rule_poly r =
  match rule_bound r with
  | Some c -> Some (pnorm (bpoly c))
  | None -> None

(** val vmax : value list -> int **)

let vmax l0 =
  fold_right (fun v m -> Nat.max (vsize v) m) 0 l0

(** val dsize : db -> int **)

let dsize d =
  vmax (flat_map snd d)

(** val amax : db -> int **)

let amax d =
  fold_right (fun f m -> Nat.max (length (snd f)) m) 0 d

(** val nmax : db -> int **)

let nmax d =
  fold_right (fun f m -> Nat.max (String.length (fst f)) m) 0 d

(** val within : db -> int -> int -> int -> int -> bool **)

let within d n0 a s l0 =
  (&&)
    ((&&) ((&&) ((<=) (length d) n0) ((<=) (amax d) a)) ((<=) (dsize d) s))
    ((<=) (nmax d) l0)

(** val db_fits : db -> int -> int -> int -> bool **)

let db_fits d a s l0 =
  (&&) ((&&) ((<=) (amax d) a) ((<=) (dsize d) s)) ((<=) (nmax d) l0)

(** val wdsN : Big_int_Z.big_int -> Big_int_Z.big_int **)

let wdsN x =
  N.succ
    (N.div (N.add (N.log2 x) Big_int_Z.unit_big_int)
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))))

(** val bevalN : (int -> Big_int_Z.big_int) -> bexp -> Big_int_Z.big_int **)

let rec bevalN sg = function
| BC k -> N.of_nat k
| BV i -> sg i
| BAdd (p0, q) -> N.add (bevalN sg p0) (bevalN sg q)
| BMul (p0, q) -> N.mul (bevalN sg p0) (bevalN sg q)
| BMax (p0, q) -> N.max (bevalN sg p0) (bevalN sg q)
| BW p0 -> wdsN (bevalN sg p0)

(** val project : int list -> value list -> value option list **)

let project ks vs =
  map (fun i -> nth_error vs i) ks

(** val ov_eq_dec : value option -> value option -> bool **)

let ov_eq_dec a b =
  match a with
  | Some a0 -> (match b with
                | Some v -> value_eq_dec a0 v
                | None -> false)
  | None -> (match b with
             | Some _ -> false
             | None -> true)

(** val proj_eqb : value option list -> value option list -> bool **)

let proj_eqb a b =
  if list_eq_dec ov_eq_dec a b then true else false

(** val rows : db -> rel -> value list list **)

let rows d r =
  map snd
    (filter (fun f ->
      (fun (a : string) b -> a == b || String.equal a b) (fst f) r) d)

(** val key_check : db -> rel -> int list -> bool **)

let key_check d r ks =
  forallb (fun a ->
    forallb (fun b ->
      implb (proj_eqb (project ks a) (project ks b)) (vals_eqb a b))
      (rows d r))
    (rows d r)

(** val answers_check :
    db -> db -> rel -> int list -> rel -> int list -> bool **)

let answers_check d1 d2 r kr o ko =
  forallb (fun a ->
    existsb (fun b -> proj_eqb (project kr a) (project ko b)) (rows d2 o))
    (rows d1 r)

type pf =
| PfGuard of expr
| PfAtom of rel * pat list
| PfAnd of pf * pf
| PfOr of pf * pf

type prop = { pvars0 : string list; pbody : pf }

type props = (rel * prop) list

(** val pf_pure : pf -> bool **)

let rec pf_pure = function
| PfGuard _ -> true
| PfAtom (_, _) -> false
| PfAnd (a, b) -> (&&) (pf_pure a) (pf_pure b)
| PfOr (a, b) -> (&&) (pf_pure a) (pf_pure b)

type atom =
| AV of string
| AF of int * int
| AH of int
| AW of string
| AE of int

type tm =
| TA of atom
| TC of value
| TUn of unop * tm
| TBin of binop * tm * tm
| TIf of tm * tm * tm

(** val unop_eq_dec : unop -> unop -> bool **)

let unop_eq_dec a b =
  match a with
  | ONot -> (match b with
             | ONot -> true
             | _ -> false)
  | ONeg -> (match b with
             | ONeg -> true
             | _ -> false)
  | OStrLen -> (match b with
                | OStrLen -> true
                | _ -> false)
  | OShow -> (match b with
              | OShow -> true
              | _ -> false)
  | OEscape -> (match b with
                | OEscape -> true
                | _ -> false)
  | OJoin -> (match b with
              | OJoin -> true
              | _ -> false)
  | OParseInt -> (match b with
                  | OParseInt -> true
                  | _ -> false)
  | OChars -> (match b with
               | OChars -> true
               | _ -> false)
  | OLower -> (match b with
               | OLower -> true
               | _ -> false)
  | OUpper -> (match b with
               | OUpper -> true
               | _ -> false)
  | OCharLen -> (match b with
                 | OCharLen -> true
                 | _ -> false)
  | OFromByte -> (match b with
                  | OFromByte -> true
                  | _ -> false)
  | ORev -> (match b with
             | ORev -> true
             | _ -> false)

(** val binop_eq_dec : binop -> binop -> bool **)

let binop_eq_dec a b =
  match a with
  | OAdd -> (match b with
             | OAdd -> true
             | _ -> false)
  | OSub -> (match b with
             | OSub -> true
             | _ -> false)
  | OMul -> (match b with
             | OMul -> true
             | _ -> false)
  | ODiv -> (match b with
             | ODiv -> true
             | _ -> false)
  | OMod -> (match b with
             | OMod -> true
             | _ -> false)
  | OLt -> (match b with
            | OLt -> true
            | _ -> false)
  | OLe -> (match b with
            | OLe -> true
            | _ -> false)
  | OEq -> (match b with
            | OEq -> true
            | _ -> false)
  | OAnd -> (match b with
             | OAnd -> true
             | _ -> false)
  | OOr -> (match b with
            | OOr -> true
            | _ -> false)
  | OConcat -> (match b with
                | OConcat -> true
                | _ -> false)
  | OPrefix -> (match b with
                | OPrefix -> true
                | _ -> false)
  | OSlice -> (match b with
               | OSlice -> true
               | _ -> false)
  | OByte -> (match b with
              | OByte -> true
              | _ -> false)
  | OFind -> (match b with
              | OFind -> true
              | _ -> false)
  | OSplit -> (match b with
               | OSplit -> true
               | _ -> false)
  | ORepeat -> (match b with
                | ORepeat -> true
                | _ -> false)
  | OSliceChars -> (match b with
                    | OSliceChars -> true
                    | _ -> false)

(** val atom_eq_dec : atom -> atom -> bool **)

let atom_eq_dec a b =
  match a with
  | AV x -> (match b with
             | AV x0 -> String.equal x x0
             | _ -> false)
  | AF (j, i) ->
    (match b with
     | AF (j0, i0) -> if (=) j j0 then (=) i i0 else false
     | _ -> false)
  | AH i -> (match b with
             | AH i0 -> (=) i i0
             | _ -> false)
  | AW x -> (match b with
             | AW x0 -> String.equal x x0
             | _ -> false)
  | AE k -> (match b with
             | AE k0 -> (=) k k0
             | _ -> false)

(** val tm_eq_dec : tm -> tm -> bool **)

let rec tm_eq_dec t0 x =
  match t0 with
  | TA a -> (match x with
             | TA a0 -> atom_eq_dec a a0
             | _ -> false)
  | TC v -> (match x with
             | TC v0 -> value_eq_dec v v0
             | _ -> false)
  | TUn (o, a) ->
    (match x with
     | TUn (o0, a0) -> if unop_eq_dec o o0 then tm_eq_dec a a0 else false
     | _ -> false)
  | TBin (o, a, b) ->
    (match x with
     | TBin (o0, a0, b0) ->
       if binop_eq_dec o o0
       then if tm_eq_dec a a0 then tm_eq_dec b b0 else false
       else false
     | _ -> false)
  | TIf (c, a, b) ->
    (match x with
     | TIf (c0, a0, b0) ->
       if tm_eq_dec c c0
       then if tm_eq_dec a a0 then tm_eq_dec b b0 else false
       else false
     | _ -> false)

(** val tm_eqb : tm -> tm -> bool **)

let tm_eqb a b =
  if tm_eq_dec a b then true else false

type tmap = string -> tm option

(** val tr : tmap -> expr -> tm option **)

let rec tr m = function
| EVar x -> m x
| EConst (v, _) -> Some (TC v)
| EUn (o, a) ->
  (match tr m a with
   | Some ta -> Some (TUn (o, ta))
   | None -> None)
| EBin (o, a, b) ->
  (match tr m a with
   | Some ta ->
     (match tr m b with
      | Some tb -> Some (TBin (o, ta, tb))
      | None -> None)
   | None -> None)
| EIf (c, a, b) ->
  (match tr m c with
   | Some tc ->
     (match tr m a with
      | Some ta ->
        (match tr m b with
         | Some tb -> Some (TIf (tc, ta, tb))
         | None -> None)
      | None -> None)
   | None -> None)
| ELet (x, a, b) ->
  (match tr m a with
   | Some ta ->
     tr (fun y ->
       if (fun (a : string) b -> a == b || String.equal a b) y x
       then Some ta
       else m y) b
   | None -> None)
| _ -> None

type lit =
| LTrue of tm
| LFalse of tm

type hf =
| HT
| HF
| HL of lit
| HA of hf * hf
| HO of hf * hf

(** val guard_lit : tmap -> expr -> hf **)

let guard_lit m e =
  match tr m e with
  | Some t0 -> HL (LTrue t0)
  | None -> HT

(** val guard_hf : tmap -> expr -> hf **)

let rec guard_hf m e = match e with
| EBin (o, a, b) ->
  (match o with
   | OAnd -> HA ((guard_hf m a), (guard_hf m b))
   | _ -> guard_lit m e)
| ELet (x, a, b) ->
  (match tr m a with
   | Some ta ->
     guard_hf (fun y ->
       if (fun (a : string) b -> a == b || String.equal a b) y x
       then Some ta
       else m y) b
   | None -> guard_lit m e)
| _ -> guard_lit m e

type aenv = atom -> ty option

(** val is_int : aenv -> tm -> bool **)

let is_int g = function
| TA a ->
  (match g a with
   | Some t1 -> (match t1 with
                 | TInt -> true
                 | _ -> false)
   | None -> false)
| TC v -> (match v with
           | VInt _ -> true
           | _ -> false)
| TUn (o, _) ->
  (match o with
   | ONeg -> true
   | OStrLen -> true
   | OParseInt -> true
   | OCharLen -> true
   | _ -> false)
| TBin (o, _, _) ->
  (match o with
   | OAdd -> true
   | OSub -> true
   | OMul -> true
   | ODiv -> true
   | OMod -> true
   | OByte -> true
   | OFind -> true
   | _ -> false)
| TIf (_, _, _) -> false

(** val expand : aenv -> lit -> hf option **)

let expand g = function
| LTrue t0 ->
  (match t0 with
   | TUn (o, a) -> (match o with
                    | ONot -> Some (HL (LFalse a))
                    | _ -> None)
   | TBin (o, a, b) ->
     (match o with
      | OAnd -> Some (HA ((HL (LTrue a)), (HL (LTrue b))))
      | OOr -> Some (HO ((HL (LTrue a)), (HL (LTrue b))))
      | _ -> None)
   | TIf (c, a, b) ->
     Some (HO ((HA ((HL (LTrue c)), (HL (LTrue a)))), (HA ((HL (LFalse c)),
       (HL (LTrue b))))))
   | _ -> None)
| LFalse t0 ->
  (match t0 with
   | TUn (o, a) -> (match o with
                    | ONot -> Some (HL (LTrue a))
                    | _ -> None)
   | TBin (o, a, b) ->
     (match o with
      | OEq ->
        if (&&) (is_int g a) (is_int g b)
        then Some (HO ((HL (LTrue (TBin (OLt, a, b)))), (HL (LTrue (TBin
               (OLt, b, a))))))
        else None
      | OAnd -> Some (HO ((HL (LFalse a)), (HL (LFalse b))))
      | OOr -> Some (HA ((HL (LFalse a)), (HL (LFalse b))))
      | _ -> None)
   | TIf (c, a, b) ->
     Some (HO ((HA ((HL (LTrue c)), (HL (LFalse a)))), (HA ((HL (LFalse c)),
       (HL (LFalse b))))))
   | _ -> None)

(** val lit_of : bool -> tm -> lit **)

let lit_of pos t0 =
  if pos then LTrue t0 else LFalse t0

(** val if_split : bool -> (tm -> tm) -> tm -> tm -> tm -> hf **)

let if_split pos mk c a b =
  HO ((HA ((HL (LTrue c)), (HL (lit_of pos (mk a))))), (HA ((HL (LFalse c)),
    (HL (lit_of pos (mk b))))))

(** val expand_if : lit -> hf option **)

let expand_if = function
| LTrue t0 ->
  let pos = true in
  (match t0 with
   | TUn (o, a0) ->
     (match a0 with
      | TIf (c, a, b) -> Some (if_split pos (fun z0 -> TUn (o, z0)) c a b)
      | _ -> None)
   | TBin (o, x, y) ->
     (match x with
      | TIf (c, a, b) -> Some (if_split pos (fun z0 -> TBin (o, z0, y)) c a b)
      | _ ->
        (match y with
         | TIf (c, a, b) ->
           Some (if_split pos (fun z0 -> TBin (o, x, z0)) c a b)
         | _ -> None))
   | _ -> None)
| LFalse t0 ->
  let pos = false in
  (match t0 with
   | TUn (o, a0) ->
     (match a0 with
      | TIf (c, a, b) -> Some (if_split pos (fun z0 -> TUn (o, z0)) c a b)
      | _ -> None)
   | TBin (o, x, y) ->
     (match x with
      | TIf (c, a, b) -> Some (if_split pos (fun z0 -> TBin (o, z0, y)) c a b)
      | _ ->
        (match y with
         | TIf (c, a, b) ->
           Some (if_split pos (fun z0 -> TBin (o, x, z0)) c a b)
         | _ -> None))
   | _ -> None)

(** val expand_any : aenv -> lit -> hf option **)

let expand_any g l0 =
  match expand g l0 with
  | Some h -> Some h
  | None -> expand_if l0

(** val extract : tm -> tm list list -> tm list * tm list list **)

let rec extract t0 = function
| [] -> ((t0 :: []), [])
| c :: cls' ->
  if existsb (tm_eqb t0) c
  then (c, cls')
  else let (c', rest) = extract t0 cls' in (c', (c :: rest))

(** val tc_first : tm list -> bool **)

let tc_first = function
| [] -> false
| t0 :: _ -> (match t0 with
              | TC _ -> true
              | _ -> false)

(** val add_eq : (tm * tm) -> tm list list -> tm list list **)

let add_eq p cls =
  let (ca, rest) = extract (fst p) cls in
  let (cb, rest') = extract (snd p) rest in
  (if (&&) (tc_first cb) (negb (tc_first ca)) then app cb ca else app ca cb) :: rest'

(** val eq_pairs : lit list -> (tm * tm) list **)

let eq_pairs lits =
  flat_map (fun l0 ->
    match l0 with
    | LTrue t0 ->
      (match t0 with
       | TBin (o, a, b) ->
         (match o with
          | OEq -> (a, b) :: (((TBin (OEq, a, b)), (TC (VBool true))) :: [])
          | _ -> (t0, (TC (VBool true))) :: [])
       | _ -> (t0, (TC (VBool true))) :: [])
    | LFalse t0 -> (t0, (TC (VBool false))) :: []) lits

(** val classes : lit list -> tm list list **)

let classes lits =
  fold_right add_eq [] (eq_pairs lits)

(** val consts : tm list -> value list **)

let consts c =
  flat_map (fun t0 -> match t0 with
                      | TC v -> v :: []
                      | _ -> []) c

(** val cls_clash : tm list -> bool **)

let cls_clash c =
  match consts c with
  | [] -> false
  | v :: vs -> existsb (fun w -> negb (value_eqb v w)) vs

(** val same_cls : tm list list -> tm -> tm -> bool **)

let same_cls cls a b =
  (||) (tm_eqb a b)
    (existsb (fun c -> (&&) (existsb (tm_eqb a) c) (existsb (tm_eqb b) c))
      cls)

(** val diseq_clash : tm list list -> lit list -> bool **)

let diseq_clash cls lits =
  existsb (fun l0 ->
    match l0 with
    | LTrue _ -> false
    | LFalse t0 ->
      (match t0 with
       | TBin (o, a, b) -> (match o with
                            | OEq -> same_cls cls a b
                            | _ -> false)
       | _ -> false))
    lits

(** val subterms : tm -> tm list **)

let rec subterms t0 =
  t0 :: (match t0 with
         | TUn (_, a) -> subterms a
         | TBin (_, a, b) -> app (subterms a) (subterms b)
         | TIf (c, _, _) -> subterms c
         | _ -> [])

(** val lit_tm : lit -> tm **)

let lit_tm = function
| LTrue t0 -> t0
| LFalse t0 -> t0

(** val with_subterms : tm list list -> tm list -> tm list list **)

let with_subterms cls ts =
  fold_left (fun acc t0 ->
    if existsb (fun c -> existsb (tm_eqb t0) c) acc
    then acc
    else (t0 :: []) :: acc) ts cls

(** val cong : tm list list -> tm -> tm -> bool **)

let cong cls u w =
  match u with
  | TUn (o, a) ->
    (match w with
     | TUn (o', b) ->
       (&&) (if unop_eq_dec o o' then true else false) (same_cls cls a b)
     | _ -> false)
  | TBin (o, a1, a2) ->
    (match w with
     | TBin (o', b1, b2) ->
       (&&)
         ((&&) (if binop_eq_dec o o' then true else false)
           (same_cls cls a1 b1))
         (same_cls cls a2 b2)
     | _ -> false)
  | _ -> false

(** val cls_cong : tm list list -> tm list -> tm list -> bool **)

let cls_cong cls c1 c2 =
  existsb (fun u -> existsb (cong cls u) c2) c1

(** val pick :
    (tm list -> bool) -> tm list list -> (tm list * tm list list) option **)

let rec pick p = function
| [] -> None
| c :: rest ->
  if p c
  then Some (c, rest)
  else option_map (fun r -> ((fst r), (c :: (snd r)))) (pick p rest)

(** val merge_one : tm list list -> tm list list -> tm list list option **)

let rec merge_one all = function
| [] -> None
| c :: rest ->
  (match pick (cls_cong all c) rest with
   | Some p -> let (c2, rest') = p in Some ((app c c2) :: rest')
   | None -> option_map (fun x -> c :: x) (merge_one all rest))

(** val close : int -> tm list list -> tm list list **)

let rec close n0 cls =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> cls)
    (fun n' ->
    match merge_one cls cls with
    | Some cls' -> close n' cls'
    | None -> cls)
    n0

(** val cc_classes : lit list -> tm list list **)

let cc_classes lits =
  let cls =
    with_subterms (classes lits)
      (flat_map (fun l0 -> subterms (lit_tm l0)) lits)
  in
  close (length cls) cls

(** val theory_cc : lit list -> bool **)

let theory_cc lits =
  let cls = cc_classes lits in
  (||) (existsb cls_clash cls) (diseq_clash cls lits)

type poly0 = (tm * Big_int_Z.big_int) list * Big_int_Z.big_int

(** val padd : poly0 -> poly0 -> poly0 **)

let padd p q =
  ((app (fst p) (fst q)), (Z.add (snd p) (snd q)))

(** val pscale : Big_int_Z.big_int -> poly0 -> poly0 **)

let pscale c p =
  ((map (fun tk -> ((fst tk), (Z.mul c (snd tk)))) (fst p)),
    (Z.mul c (snd p)))

(** val pvar : tm -> poly0 **)

let pvar t0 =
  (((t0, Big_int_Z.unit_big_int) :: []), Big_int_Z.zero_big_int)

(** val lin0 : tm -> poly0 **)

let rec lin0 t0 = match t0 with
| TC v -> (match v with
           | VInt z0 -> ([], z0)
           | _ -> pvar t0)
| TUn (o, a) ->
  (match o with
   | ONeg -> pscale (Big_int_Z.minus_big_int Big_int_Z.unit_big_int) (lin0 a)
   | _ -> pvar t0)
| TBin (o, a, b) ->
  (match o with
   | OAdd -> padd (lin0 a) (lin0 b)
   | OSub ->
     padd (lin0 a)
       (pscale (Big_int_Z.minus_big_int Big_int_Z.unit_big_int) (lin0 b))
   | OMul ->
     let (l0, c) = lin0 a in
     (match l0 with
      | [] -> pscale c (lin0 b)
      | p0 :: l1 ->
        let (l2, c0) = lin0 b in
        (match l2 with
         | [] -> pscale c0 ((p0 :: l1), c)
         | _ :: _ -> pvar t0))
   | _ -> pvar t0)
| _ -> pvar t0

(** val ins0 :
    tm -> Big_int_Z.big_int -> (tm * Big_int_Z.big_int) list ->
    (tm * Big_int_Z.big_int) list **)

let rec ins0 t0 k = function
| [] -> (t0, k) :: []
| p :: ks' ->
  let (u, c) = p in
  if tm_eqb t0 u then (u, (Z.add c k)) :: ks' else (u, c) :: (ins0 t0 k ks')

(** val pnorm0 : poly0 -> poly0 **)

let pnorm0 p =
  ((filter (fun tk -> negb (Z.eqb (snd tk) Big_int_Z.zero_big_int))
     (fold_right (fun tk acc -> ins0 (fst tk) (snd tk) acc) [] (fst p))),
    (snd p))

(** val coef : tm -> poly0 -> Big_int_Z.big_int **)

let coef t0 p =
  fold_right (fun tk acc ->
    if tm_eqb t0 (fst tk) then Z.add (snd tk) acc else acc)
    Big_int_Z.zero_big_int (fst p)

(** val combine_c : tm -> poly0 -> poly0 -> poly0 **)

let combine_c t0 p q =
  pnorm0 (padd (pscale (Z.opp (coef t0 q)) p) (pscale (coef t0 p) q))

(** val fm_elim : tm -> poly0 list -> poly0 list **)

let fm_elim t0 cs =
  app (filter (fun p -> Z.eqb (coef t0 p) Big_int_Z.zero_big_int) cs)
    (flat_map (fun p ->
      map (fun q -> combine_c t0 p q)
        (filter (fun q -> Z.ltb (coef t0 q) Big_int_Z.zero_big_int) cs))
      (filter (fun p -> Z.ltb Big_int_Z.zero_big_int (coef t0 p)) cs))

(** val p_absurd : poly0 -> bool **)

let p_absurd p =
  match fst (pnorm0 p) with
  | [] -> Z.ltb (snd p) Big_int_Z.zero_big_int
  | _ :: _ -> false

(** val fm_limit : int **)

let fm_limit =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val fm_run : tm list -> poly0 list -> bool **)

let rec fm_run vars cs =
  (||) (existsb p_absurd cs)
    (match vars with
     | [] -> false
     | t0 :: vs ->
       let cs' = fm_elim t0 cs in
       if Nat.ltb fm_limit (length cs') then false else fm_run vs cs')

(** val sub_p : tm -> tm -> Big_int_Z.big_int -> poly0 **)

let sub_p a b k =
  padd (lin0 b)
    (padd (pscale (Big_int_Z.minus_big_int Big_int_Z.unit_big_int) (lin0 a))
      ([], k))

(** val lit_cons : lit -> poly0 list **)

let lit_cons = function
| LTrue t0 ->
  (match t0 with
   | TBin (o, a, b) ->
     (match o with
      | OLt ->
        (sub_p a b (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)) :: []
      | OLe -> (sub_p a b Big_int_Z.zero_big_int) :: []
      | _ -> [])
   | _ -> [])
| LFalse t0 ->
  (match t0 with
   | TBin (o, a, b) ->
     (match o with
      | OLt -> (sub_p b a Big_int_Z.zero_big_int) :: []
      | OLe ->
        (sub_p b a (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)) :: []
      | _ -> [])
   | _ -> [])

(** val cls_cons : aenv -> tm list -> poly0 list **)

let cls_cons g c = match c with
| [] -> []
| t0 :: ts ->
  if existsb (is_int g) c
  then flat_map (fun t1 ->
         (sub_p t0 t1 Big_int_Z.zero_big_int) :: ((sub_p t1 t0
                                                    Big_int_Z.zero_big_int) :: []))
         ts
  else []

(** val dedup0 : tm list -> tm list **)

let rec dedup0 = function
| [] -> []
| t0 :: l' ->
  let r = dedup0 l' in if existsb (tm_eqb t0) r then r else t0 :: r

(** val length_cons : tm -> poly0 list **)

let length_cons t0 = match t0 with
| TUn (o, _) ->
  (match o with
   | OStrLen -> (pvar t0) :: []
   | OCharLen -> (pvar t0) :: []
   | _ -> [])
| _ -> []

(** val with_lengths : poly0 list -> poly0 list **)

let with_lengths cs =
  app cs
    (flat_map (fun p -> flat_map (fun tk -> length_cons (fst tk)) (fst p)) cs)

(** val fm_contra : aenv -> tm list list -> lit list -> bool **)

let fm_contra g cls lits =
  let cs =
    with_lengths
      (map pnorm0 (app (flat_map lit_cons lits) (flat_map (cls_cons g) cls)))
  in
  fm_run (dedup0 (flat_map (fun p -> map fst (fst p)) cs)) cs

(** val theory0 : aenv -> lit list -> bool **)

let theory0 g lits =
  let cls = classes lits in
  (||) ((||) (existsb cls_clash cls) (diseq_clash cls lits))
    (fm_contra g cls lits)

(** val is_tc : tm -> bool **)

let is_tc = function
| TC _ -> true
| _ -> false

(** val rep : tm list list -> tm -> tm **)

let rep cls t0 =
  match find (fun c -> existsb (tm_eqb t0) c) cls with
  | Some l0 -> (match l0 with
                | [] -> t0
                | r :: _ -> r)
  | None -> t0

(** val const_of : tm list list -> tm -> tm **)

let const_of cls t0 = match t0 with
| TC _ -> t0
| _ ->
  (match find (fun c -> existsb (tm_eqb t0) c) cls with
   | Some c -> (match find is_tc c with
                | Some k -> k
                | None -> t0)
   | None -> t0)

(** val fold_un : tm list list -> unop -> tm -> tm **)

let fold_un cls o a =
  match const_of cls a with
  | TC v -> (match eval_unop o v with
             | Some w -> TC w
             | None -> TUn (o, a))
  | _ -> TUn (o, a)

(** val fold_bin : tm list list -> binop -> tm -> tm -> tm **)

let fold_bin cls o a b =
  match const_of cls a with
  | TC v ->
    (match const_of cls b with
     | TC w ->
       (match eval_binop o v w with
        | Some r -> TC r
        | None -> TBin (o, a, b))
     | _ -> TBin (o, a, b))
  | _ -> TBin (o, a, b)

(** val canon0 : tm list list -> tm -> tm **)

let rec canon0 cls t0 = match t0 with
| TUn (o, a) -> rep cls (fold_un cls o (canon0 cls a))
| TBin (o, a, b) -> rep cls (fold_bin cls o (canon0 cls a) (canon0 cls b))
| TIf (c, a, b) ->
  rep cls (TIf ((canon0 cls c), (canon0 cls a), (canon0 cls b)))
| _ -> rep cls t0

(** val canon_top : tm list list -> tm -> tm **)

let canon_top cls t0 = match t0 with
| TUn (o, a) -> fold_un cls o (canon0 cls a)
| TBin (o, a, b) -> fold_bin cls o (canon0 cls a) (canon0 cls b)
| TIf (c, a, b) -> TIf ((canon0 cls c), (canon0 cls a), (canon0 cls b))
| _ -> t0

(** val canon_lit : tm list list -> lit -> lit **)

let canon_lit cls = function
| LTrue t0 -> LTrue (canon_top cls t0)
| LFalse t0 -> LFalse (canon_top cls t0)

(** val canon_lits : lit list -> lit list **)

let canon_lits lits =
  map (canon_lit (classes lits)) lits

(** val theory : aenv -> lit list -> bool **)

let theory g lits =
  (||) (theory0 g lits) (theory0 g (canon_lits lits))

(** val is_app : tm -> bool **)

let is_app = function
| TUn (_, _) -> true
| TBin (_, _, _) -> true
| _ -> false

(** val cc_worth : lit list -> bool **)

let cc_worth lits =
  existsb (fun l0 ->
    match l0 with
    | LTrue t0 ->
      (match t0 with
       | TBin (o, a, b) ->
         (match o with
          | OEq -> (||) (is_app a) (is_app b)
          | _ -> false)
       | _ -> false)
    | LFalse t0 ->
      (match t0 with
       | TBin (o, a, b) ->
         (match o with
          | OEq -> (||) (is_app a) (is_app b)
          | _ -> false)
       | _ -> false))
    lits

(** val theory_full : aenv -> lit list -> bool **)

let theory_full g lits =
  (||) (theory g lits) ((&&) (cc_worth lits) (theory_cc lits))

(** val is_or : hf -> bool **)

let is_or = function
| HO (_, _) -> true
| _ -> false

(** val is_hf : hf -> bool **)

let is_hf = function
| HF -> true
| _ -> false

(** val tm_atoms : tm -> atom list **)

let rec tm_atoms = function
| TA a -> a :: []
| TC _ -> []
| TUn (_, a) -> tm_atoms a
| TBin (_, a, b) -> app (tm_atoms a) (tm_atoms b)
| TIf (c, a, b) -> app (tm_atoms c) (app (tm_atoms a) (tm_atoms b))

(** val lit_atoms : lit -> atom list **)

let lit_atoms = function
| LTrue t0 -> tm_atoms t0
| LFalse t0 -> tm_atoms t0

(** val atom_in : atom -> atom list -> bool **)

let atom_in a xs =
  existsb (fun b -> if atom_eq_dec a b then true else false) xs

(** val touches : atom list -> lit -> bool **)

let touches xs l0 =
  existsb (fun a -> atom_in a xs) (lit_atoms l0)

(** val atom_reach : int -> atom list -> lit list -> atom list **)

let rec atom_reach n0 xs lits =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> xs)
    (fun n' ->
    let more =
      filter (fun a -> negb (atom_in a xs))
        (flat_map lit_atoms (filter (touches xs) lits))
    in
    (match more with
     | [] -> xs
     | _ :: _ -> atom_reach n' (app xs more) lits))
    n0

(** val near : lit -> lit list -> lit list **)

let near l0 lits =
  filter (touches (atom_reach (length lits) (lit_atoms l0) lits)) lits

(** val prune : aenv -> lit list -> hf -> hf **)

let rec prune g lits h = match h with
| HL l0 -> if theory g (l0 :: (near l0 lits)) then HF else HL l0
| HO (a, b) ->
  (match prune g lits a with
   | HF -> prune g lits b
   | x -> (match prune g lits b with
           | HF -> x
           | x0 -> HO (x, x0)))
| _ -> h

(** val gave_up : lit **)

let gave_up =
  LTrue (TC (VStr "refute: out of fuel"))

(** val width : hf -> int **)

let rec width = function
| HO (a, b) -> add (width a) (width b)
| _ -> Stdlib.Int.succ 0

(** val pick_small : hf list -> hf list **)

let rec pick_small = function
| [] -> []
| x :: r ->
  (match pick_small r with
   | [] -> x :: []
   | y :: r' ->
     if Nat.ltb (width y) (width x) then y :: (x :: r') else x :: (y :: r'))

type bnd = (tm * Big_int_Z.big_int option) * Big_int_Z.big_int option

(** val const_int : tm -> Big_int_Z.big_int option **)

let const_int = function
| TC v -> (match v with
           | VInt c -> Some c
           | _ -> None)
| _ -> None

(** val right_bound :
    bool -> binop -> tm -> Big_int_Z.big_int -> bnd option **)

let right_bound pos o a c =
  if pos
  then (match o with
        | OLt -> Some ((a, None), (Some (Z.sub c Big_int_Z.unit_big_int)))
        | OLe -> Some ((a, None), (Some c))
        | OEq -> Some ((a, (Some c)), (Some c))
        | _ -> None)
  else (match o with
        | OLt -> Some ((a, (Some c)), None)
        | OLe -> Some ((a, (Some (Z.add c Big_int_Z.unit_big_int))), None)
        | _ -> None)

(** val left_bound :
    bool -> binop -> Big_int_Z.big_int -> tm -> bnd option **)

let left_bound pos o c b =
  if pos
  then (match o with
        | OLt -> Some ((b, (Some (Z.add c Big_int_Z.unit_big_int))), None)
        | OLe -> Some ((b, (Some c)), None)
        | OEq -> Some ((b, (Some c)), (Some c))
        | _ -> None)
  else (match o with
        | OLt -> Some ((b, None), (Some c))
        | OLe -> Some ((b, None), (Some (Z.sub c Big_int_Z.unit_big_int)))
        | _ -> None)

(** val split_off : tm -> tm * Big_int_Z.big_int **)

let split_off b = match b with
| TBin (o, x, y) ->
  (match o with
   | OAdd ->
     (match const_int y with
      | Some c -> (x, c)
      | None -> (b, Big_int_Z.zero_big_int))
   | OSub ->
     (match const_int y with
      | Some c -> (x, (Z.opp c))
      | None -> (b, Big_int_Z.zero_big_int))
   | _ -> (b, Big_int_Z.zero_big_int))
| _ -> (b, Big_int_Z.zero_big_int)

(** val diff_bound : aenv -> bool -> binop -> tm -> tm -> bnd option **)

let diff_bound g pos o a b =
  let (b', c) = split_off b in
  if match o with
     | OLt -> true
     | OLe -> true
     | OEq -> (||) (is_int g a) (is_int g b)
     | _ -> false
  then right_bound pos o (TBin (OSub, a, b')) c
  else None

(** val cmp_bound : aenv -> bool -> binop -> tm -> tm -> bnd option **)

let cmp_bound g pos o a b =
  match const_int b with
  | Some c -> right_bound pos o a c
  | None ->
    (match const_int a with
     | Some c -> left_bound pos o c b
     | None -> diff_bound g pos o a b)

(** val bmin :
    Big_int_Z.big_int option -> Big_int_Z.big_int option -> Big_int_Z.big_int
    option **)

let bmin a b =
  match a with
  | Some x -> (match b with
               | Some y -> Some (Z.min x y)
               | None -> None)
  | None -> None

(** val bmax :
    Big_int_Z.big_int option -> Big_int_Z.big_int option -> Big_int_Z.big_int
    option **)

let bmax a b =
  match a with
  | Some x -> (match b with
               | Some y -> Some (Z.max x y)
               | None -> None)
  | None -> None

(** val bfind : tm -> bnd list -> bnd option **)

let rec bfind t0 = function
| [] -> None
| b :: r ->
  let (p, _) = b in
  let (u, _) = p in if tm_eqb t0 u then Some b else bfind t0 r

(** val bjoin : bnd list -> bnd list -> bnd list **)

let bjoin xs ys =
  flat_map (fun b ->
    let (y, h) = b in
    let (t0, l0) = y in
    (match bfind t0 ys with
     | Some b0 ->
       let (p, h') = b0 in
       let (_, l') = p in ((t0, (bmin l0 l')), (bmax h h')) :: []
     | None -> []))
    xs

(** val tm_bound : aenv -> bool -> tm -> bnd list **)

let rec tm_bound g pos = function
| TBin (o, a, b) ->
  (match o with
   | OAnd ->
     if pos
     then app (tm_bound g true a) (tm_bound g true b)
     else bjoin (tm_bound g false a) (tm_bound g false b)
   | OOr ->
     if pos
     then bjoin (tm_bound g true a) (tm_bound g true b)
     else app (tm_bound g false a) (tm_bound g false b)
   | _ -> (match cmp_bound g pos o a b with
           | Some x -> x :: []
           | None -> []))
| _ -> []

(** val lit_bound : aenv -> lit -> bnd list **)

let lit_bound g = function
| LTrue t0 -> tm_bound g true t0
| LFalse t0 -> tm_bound g false t0

(** val hull : aenv -> hf -> bnd list **)

let rec hull g = function
| HL l0 -> lit_bound g l0
| HA (a, b) -> app (hull g a) (hull g b)
| HO (a, b) -> bjoin (hull g a) (hull g b)
| _ -> []

(** val bnd_lits : bnd -> lit list **)

let bnd_lits = function
| (p, hi) ->
  let (t0, lo) = p in
  app
    (match lo with
     | Some l0 -> (LTrue (TBin (OLe, (TC (VInt l0)), t0))) :: []
     | None -> [])
    (match hi with
     | Some h -> (LTrue (TBin (OLe, t0, (TC (VInt h))))) :: []
     | None -> [])

(** val lit_eqb : lit -> lit -> bool **)

let lit_eqb a b =
  match a with
  | LTrue x -> (match b with
                | LTrue y -> tm_eqb x y
                | LFalse _ -> false)
  | LFalse x -> (match b with
                 | LTrue _ -> false
                 | LFalse y -> tm_eqb x y)

(** val new_bounds : aenv -> lit list -> hf list -> lit list **)

let new_bounds g lits todo =
  filter (fun l0 -> negb (existsb (lit_eqb l0) lits))
    (flat_map bnd_lits (flat_map (hull g) todo))

(** val hf_atoms : hf -> atom list **)

let rec hf_atoms = function
| HL l0 -> lit_atoms l0
| HA (a, b) -> app (hf_atoms a) (hf_atoms b)
| HO (a, b) -> app (hf_atoms a) (hf_atoms b)
| _ -> []

(** val touches_h : atom list -> hf -> bool **)

let touches_h xs h =
  existsb (fun a -> atom_in a xs) (hf_atoms h)

(** val comp_reach : int -> atom list -> lit list -> hf list -> atom list **)

let rec comp_reach n0 xs lits hs =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> xs)
    (fun n' ->
    let more =
      filter (fun a -> negb (atom_in a xs))
        (app (flat_map lit_atoms (filter (touches xs) lits))
          (flat_map hf_atoms (filter (touches_h xs) hs)))
    in
    (match more with
     | [] -> xs
     | _ :: _ -> comp_reach n' (app xs more) lits hs))
    n0

(** val split_comp :
    lit list -> hf list -> ((lit list * hf list) * hf list) option **)

let split_comp lits ps = match ps with
| [] -> None
| h0 :: tl0 ->
  let xs = comp_reach (add (length lits) (length ps)) (hf_atoms h0) lits ps in
  (match filter (fun h -> negb (touches_h xs h)) tl0 with
   | [] -> None
   | h :: l0 ->
     Some (((filter (touches xs) lits), (h0 :: (filter (touches_h xs) tl0))),
       (h :: l0)))

(** val refute_go :
    int -> int -> aenv -> lit list -> hf list -> lit list option * int **)

let rec refute_go fuel budget g lits todo =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> ((Some (gave_up :: lits)), 0))
    (fun n0 ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> ((Some (gave_up :: lits)), 0))
      (fun k ->
      match todo with
      | [] -> ((if theory_full g lits then None else Some lits), k)
      | h :: rest ->
        (match h with
         | HT -> refute_go n0 k g lits rest
         | HF -> (None, k)
         | HL l0 ->
           (match expand_any g l0 with
            | Some h0 -> refute_go n0 k g lits (h0 :: rest)
            | None -> refute_go n0 k g (l0 :: lits) rest)
         | HA (a, b) -> refute_go n0 k g lits (a :: (b :: rest))
         | HO (a, b) ->
           if existsb (fun x -> negb (is_or x)) rest
           then refute_go n0 k g lits
                  (app (filter (fun x -> negb (is_or x)) rest)
                    (app (filter is_or rest) ((HO (a, b)) :: [])))
           else if theory g lits
                then (None, k)
                else (match new_bounds g lits ((HO (a, b)) :: rest) with
                      | [] ->
                        let ps = map (prune g lits) ((HO (a, b)) :: rest) in
                        if existsb is_hf ps
                        then (None, k)
                        else if existsb (fun x -> negb (is_or x)) ps
                             then refute_go n0 k g lits
                                    (app
                                      (filter (fun x -> negb (is_or x)) ps)
                                      (filter is_or ps))
                             else (match split_comp lits ps with
                                   | Some p ->
                                     let (p0, rt) = p in
                                     let (cl, ct) = p0 in
                                     let (o, k') = refute_go n0 k g cl ct in
                                     (match o with
                                      | Some w ->
                                        let (o0, k'') =
                                          refute_go n0 k' g lits rt
                                        in
                                        (match o0 with
                                         | Some w2 -> ((Some (app w w2)), k'')
                                         | None -> (None, k''))
                                      | None -> (None, k'))
                                   | None ->
                                     (match pick_small ps with
                                      | [] -> ((Some lits), k)
                                      | h0 :: rest' ->
                                        (match h0 with
                                         | HO (a', b') ->
                                           let (o, k') =
                                             refute_go n0 k g lits
                                               (a' :: rest')
                                           in
                                           (match o with
                                            | Some w -> ((Some w), k')
                                            | None ->
                                              refute_go n0 k' g lits
                                                (b' :: rest'))
                                         | _ -> ((Some lits), k))))
                      | l0 :: l1 ->
                        refute_go n0 k g (app (l0 :: l1) lits) ((HO (a,
                          b)) :: rest))))
      budget)
    fuel

(** val refute : int -> aenv -> lit list -> hf list -> lit list option **)

let refute fuel g lits todo =
  fst (refute_go fuel fuel g lits todo)

(** val insts : literal list -> (rel * pat list) list **)

let rec insts = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) -> (r, ps) :: (insts ls')
   | _ -> insts ls')

(** val rule_map : tmap **)

let rule_map x =
  Some (TA (AV x))

(** val pat_eqs : int -> int -> pat list -> hf list **)

let rec pat_eqs j i = function
| [] -> []
| p :: ps' ->
  (match p with
   | PVar x ->
     (HL (LTrue (TBin (OEq, (TA (AV x)), (TA (AF (j,
       i))))))) :: (pat_eqs j (Stdlib.Int.succ i) ps')
   | PWild -> pat_eqs j (Stdlib.Int.succ i) ps'
   | PConst c ->
     (HL (LTrue (TBin (OEq, (TC c), (TA (AF (j,
       i))))))) :: (pat_eqs j (Stdlib.Int.succ i) ps'))

(** val col_map : (int -> atom) -> string list -> tmap **)

let col_map mk xs x =
  lookup (combine xs (map (fun i -> TA (mk i)) (seq 0 (length xs)))) x

(** val pf_hyp : tmap -> pf -> hf **)

let rec pf_hyp m = function
| PfGuard e -> guard_hf m e
| PfAtom (_, _) -> HT
| PfAnd (a, b) -> HA ((pf_hyp m a), (pf_hyp m b))
| PfOr (a, b) -> HO ((pf_hyp m a), (pf_hyp m b))

(** val props_of : props -> rel -> prop list **)

let props_of i r =
  map snd
    (filter (fun p ->
      (fun (a : string) b -> a == b || String.equal a b) (fst p) r) i)

(** val inst_hyps : props -> int -> rel -> pat list -> hf list **)

let inst_hyps i j r ps =
  app (pat_eqs j 0 ps)
    (map (fun pr -> pf_hyp (col_map (fun x -> AF (j, x)) pr.pvars0) pr.pbody)
      (props_of i r))

(** val body_hyps : props -> int -> literal list -> hf list **)

let rec body_hyps i j = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     app (inst_hyps i j r ps) (body_hyps i (Stdlib.Int.succ j) ls')
   | LBind (x, e) ->
     (match tr rule_map e with
      | Some t0 ->
        (HL (LTrue (TBin (OEq, (TA (AV x)), t0)))) :: (body_hyps i j ls')
      | None -> body_hyps i j ls')
   | LGuard e -> (guard_hf rule_map e) :: (body_hyps i j ls')
   | _ -> body_hyps i j ls')

(** val head_eqs : int -> expr list -> hf list **)

let rec head_eqs i = function
| [] -> []
| e :: es' ->
  (match tr rule_map e with
   | Some t0 ->
     (HL (LTrue (TBin (OEq, (TA (AH i)),
       t0)))) :: (head_eqs (Stdlib.Int.succ i) es')
   | None -> head_eqs (Stdlib.Int.succ i) es')

type gf =
| GT0
| GF
| GL of tm
| GA of gf * gf
| GO of gf * gf

(** val neg_goal : gf -> hf **)

let rec neg_goal = function
| GT0 -> HF
| GF -> HT
| GL t0 -> HL (LFalse t0)
| GA (a, b) -> HO ((neg_goal a), (neg_goal b))
| GO (a, b) -> HA ((neg_goal a), (neg_goal b))

(** val wit_eqs : tmap -> int -> int -> pat list -> gf **)

let rec wit_eqs m j i = function
| [] -> GT0
| p :: ps' ->
  (match p with
   | PVar x ->
     (match m x with
      | Some t0 ->
        GA ((GL (TBin (OEq, t0, (TA (AF (j, i)))))),
          (wit_eqs m j (Stdlib.Int.succ i) ps'))
      | None -> GF)
   | PWild -> wit_eqs m j (Stdlib.Int.succ i) ps'
   | PConst c ->
     GA ((GL (TBin (OEq, (TC c), (TA (AF (j, i)))))),
       (wit_eqs m j (Stdlib.Int.succ i) ps')))

(** val wit :
    tmap -> rel -> pat list -> int -> (rel * pat list) list -> gf **)

let rec wit m r ps j = function
| [] -> GF
| p :: is' ->
  let (r', ps') = p in
  let rest = wit m r ps (Stdlib.Int.succ j) is' in
  if (&&) ((fun (a : string) b -> a == b || String.equal a b) r r')
       ((=) (length ps) (length ps'))
  then GO ((wit_eqs m j 0 ps), rest)
  else rest

(** val pf_goal : tmap -> (rel * pat list) list -> pf -> gf **)

let rec pf_goal m is = function
| PfGuard e -> (match tr m e with
                | Some t0 -> GL t0
                | None -> GF)
| PfAtom (r, ps) -> wit m r ps 0 is
| PfAnd (a, b) -> GA ((pf_goal m is a), (pf_goal m is b))
| PfOr (a, b) -> GO ((pf_goal m is a), (pf_goal m is b))

(** val rule_aenv :
    reldecl list -> ctx -> (rel * pat list) list -> rel -> aenv **)

let rule_aenv d g is h = function
| AV x -> lookup g x
| AF (j, i) ->
  (match nth_error is j with
   | Some p ->
     let (r, _) = p in
     (match cols d r with
      | Some ts -> nth_error ts i
      | None -> None)
   | None -> None)
| AH i -> (match cols d h with
           | Some ts -> nth_error ts i
           | None -> None)
| _ -> None

(** val prove_prop :
    reldecl list -> props -> rule -> ctx -> prop -> lit list option **)

let prove_prop d i r g pr =
  refute (Ol_budget.fuel ()) (rule_aenv d g (insts r.body) r.head) []
    (app (app (body_hyps i 0 r.body) (head_eqs 0 r.head_args))
      ((neg_goal
         (pf_goal (col_map (fun x -> AH x) pr.pvars0) (insts r.body) pr.pbody)) :: []))

(** val rule_props_ok0 : reldecl list -> props -> rule -> bool **)

let rule_props_ok0 d i r =
  match check_body d [] r.body with
  | Some g ->
    forallb (fun pr ->
      match prove_prop d i r g pr with
      | Some _ -> false
      | None -> true) (props_of i r.head)
  | None -> false

(** val pf_wf : reldecl list -> ctx -> pf -> bool **)

let rec pf_wf d g = function
| PfGuard e ->
  (match typeof g e with
   | Some t0 -> (match t0 with
                 | TBool -> true
                 | _ -> false)
   | None -> false)
| PfAtom (r, ps) ->
  (match cols d r with
   | Some ts -> check_neg_pats g ps ts
   | None -> false)
| PfAnd (a, b) -> (&&) (pf_wf d g a) (pf_wf d g b)
| PfOr (a, b) -> (&&) (pf_wf d g a) (pf_wf d g b)

(** val prop_wf : reldecl list -> (rel * prop) -> bool **)

let prop_wf d rp =
  match find_decl d (fst rp) with
  | Some d0 ->
    (&&)
      ((&&) ((=) (length (snd rp).pvars0) (length d0.rcols))
        (pf_wf d (combine (snd rp).pvars0 d0.rcols) (snd rp).pbody))
      ((||) (negb (role_eqb d0.rrole State)) (pf_pure (snd rp).pbody))
  | None -> false

(** val elem_rel : rel **)

let elem_rel =
  "%elem"

(** val elem_decl : reldecl **)

let elem_decl =
  { rname = elem_rel; rcols = (TInt :: []); rrole = Derived }

(** val elem_prop : prop **)

let elem_prop =
  { pvars0 = ("v" :: []); pbody = (PfGuard (EBin (OLe, (EConst ((VInt
    Big_int_Z.zero_big_int), TInt)), (EVar "v")))) }

(** val pfst : expr -> expr **)

let pfst e = match e with
| EPair (a, _) -> a
| _ -> EFst e

(** val psnd : expr -> expr **)

let psnd e = match e with
| EPair (_, b) -> b
| _ -> ESnd e

(** val subst_path : string -> expr -> expr -> expr option **)

let rec subst_path x e = function
| EVar y ->
  if (fun (a : string) b -> a == b || String.equal a b) y x
  then Some e
  else None
| EFst a -> option_map pfst (subst_path x e a)
| ESnd a -> option_map psnd (subst_path x e a)
| _ -> None

(** val fold_shape :
    prop ->
    (((((string * Big_int_Z.big_int) * Big_int_Z.big_int) * string) * string) * expr)
    option **)

let fold_shape pr =
  match pr.pbody with
  | PfGuard e ->
    (match e with
     | EBin (o, a0, b) ->
       (match o with
        | OLe ->
          (match a0 with
           | EConst (v, t0) ->
             (match v with
              | VInt z0 ->
                (match t0 with
                 | TInt ->
                   (match b with
                    | EFold (l0, i, x, a, b0) ->
                      (match l0 with
                       | EVar l1 ->
                         (match i with
                          | EConst (v0, t1) ->
                            (match v0 with
                             | VInt c ->
                               (match t1 with
                                | TInt ->
                                  (match b0 with
                                   | EBin (o0, a1, t2) ->
                                     (match o0 with
                                      | OAdd ->
                                        (match a1 with
                                         | EVar a' ->
                                           if (&&)
                                                ((&&)
                                                  ((fun (a : string) b -> a == b || String.equal a b)
                                                    a a')
                                                  (negb
                                                    ((fun (a : string) b -> a == b || String.equal a b)
                                                      x a)))
                                                (Z.leb z0 c)
                                           then Some (((((l1, z0), c), x),
                                                  a), t2)
                                           else None
                                         | _ -> None)
                                      | _ -> None)
                                   | _ -> None)
                                | _ -> None)
                             | _ -> None)
                          | _ -> None)
                       | _ -> None)
                    | _ -> None)
                 | _ -> None)
              | _ -> None)
           | _ -> None)
        | _ -> None)
     | _ -> None)
  | _ -> None

(** val last_is : string -> string list -> bool **)

let last_is l0 vs =
  match rev vs with
  | [] -> false
  | y :: rest ->
    (&&) ((fun (a : string) b -> a == b || String.equal a b) y l0)
      (negb
        (existsb ((fun (a : string) b -> a == b || String.equal a b) l0) rest))

(** val const_nonneg : expr -> bool **)

let const_nonneg = function
| EConst (v, t1) ->
  (match v with
   | VInt k ->
     (match t1 with
      | TInt -> Z.leb Big_int_Z.zero_big_int k
      | _ -> false)
   | _ -> false)
| _ -> false

(** val elem_ok :
    reldecl list -> props -> rule -> expr -> string -> expr -> bool **)

let elem_ok d i r e x t0 =
  match subst_path x e t0 with
  | Some te ->
    (match find_decl d elem_rel with
     | Some _ -> false
     | None ->
       (match check_body (app d (elem_decl :: [])) [] r.body with
        | Some g' ->
          (&&)
            ((&&)
              (match typeof g' te with
               | Some t1 -> (match t1 with
                             | TInt -> true
                             | _ -> false)
               | None -> false)
              (forallb (prop_wf (app d (elem_decl :: [])))
                (app i ((elem_rel, elem_prop) :: []))))
            (rule_props_ok0 (app d (elem_decl :: []))
              (app i ((elem_rel, elem_prop) :: [])) { head = elem_rel;
              head_args = (te :: []); rwhen = Now; body = r.body; ragg =
              None })
        | None -> false))
  | None -> false

(** val agg_fold_ok : reldecl list -> props -> rule -> prop -> bool **)

let agg_fold_ok d i r pr =
  match r.ragg with
  | Some e ->
    (match fold_shape pr with
     | Some p ->
       let (p0, t0) = p in
       let (p1, _) = p0 in
       let (p2, x) = p1 in
       let (p3, _) = p2 in
       let (l0, _) = p3 in
       (&&) (last_is l0 pr.pvars0)
         ((||) (const_nonneg t0) (elem_ok d i r e x t0))
     | None -> false)
  | None -> false

(** val pat_vars0 : pat list -> string list option **)

let rec pat_vars0 = function
| [] -> Some []
| p :: ps' ->
  (match p with
   | PVar x -> option_map (fun x0 -> x :: x0) (pat_vars0 ps')
   | _ -> None)

(** val pexpr_eq_dec : expr -> expr -> bool **)

let rec pexpr_eq_dec e x =
  match e with
  | EVar x0 -> (match x with
                | EVar x1 -> String.equal x0 x1
                | _ -> false)
  | EConst (v, t0) ->
    (match x with
     | EConst (v0, t1) -> if value_eq_dec v v0 then ty_eq_dec t0 t1 else false
     | _ -> false)
  | EUn (o, a) ->
    (match x with
     | EUn (o0, a0) -> if unop_eq_dec o o0 then pexpr_eq_dec a a0 else false
     | _ -> false)
  | EBin (o, a, b) ->
    (match x with
     | EBin (o0, a0, b0) ->
       if binop_eq_dec o o0
       then if pexpr_eq_dec a a0 then pexpr_eq_dec b b0 else false
       else false
     | _ -> false)
  | EPair (a, b) ->
    (match x with
     | EPair (a0, b0) ->
       if pexpr_eq_dec a a0 then pexpr_eq_dec b b0 else false
     | _ -> false)
  | EFst a -> (match x with
               | EFst a0 -> pexpr_eq_dec a a0
               | _ -> false)
  | ESnd a -> (match x with
               | ESnd a0 -> pexpr_eq_dec a a0
               | _ -> false)
  | EInl (tr0, a) ->
    (match x with
     | EInl (tr1, a0) ->
       if ty_eq_dec tr0 tr1 then pexpr_eq_dec a a0 else false
     | _ -> false)
  | EInr (tl0, a) ->
    (match x with
     | EInr (tl1, a0) ->
       if ty_eq_dec tl0 tl1 then pexpr_eq_dec a a0 else false
     | _ -> false)
  | ECase (a, x0, l0, y, r) ->
    (match x with
     | ECase (a0, x1, l1, y0, r0) ->
       if pexpr_eq_dec a a0
       then if String.equal x0 x1
            then if pexpr_eq_dec l0 l1
                 then if String.equal y y0 then pexpr_eq_dec r r0 else false
                 else false
            else false
       else false
     | _ -> false)
  | EIf (c, a, b) ->
    (match x with
     | EIf (c0, a0, b0) ->
       if pexpr_eq_dec c c0
       then if pexpr_eq_dec a a0 then pexpr_eq_dec b b0 else false
       else false
     | _ -> false)
  | ELet (x0, a, b) ->
    (match x with
     | ELet (x1, a0, b0) ->
       if String.equal x0 x1
       then if pexpr_eq_dec a a0 then pexpr_eq_dec b b0 else false
       else false
     | _ -> false)
  | ENil t0 -> (match x with
                | ENil t1 -> ty_eq_dec t0 t1
                | _ -> false)
  | ECons (h, tl0) ->
    (match x with
     | ECons (h0, tl1) ->
       if pexpr_eq_dec h h0 then pexpr_eq_dec tl0 tl1 else false
     | _ -> false)
  | EFold (l0, i, x0, acc, b) ->
    (match x with
     | EFold (l1, i0, x1, acc0, b0) ->
       if pexpr_eq_dec l0 l1
       then if pexpr_eq_dec i i0
            then if String.equal x0 x1
                 then if String.equal acc acc0
                      then pexpr_eq_dec b b0
                      else false
                 else false
            else false
       else false
     | _ -> false)

(** val is_const_int : expr -> bool **)

let is_const_int = function
| EConst (v, t1) ->
  (match v with
   | VInt _ -> (match t1 with
                | TInt -> true
                | _ -> false)
   | _ -> false)
| _ -> false

(** val elem_term : string -> expr -> bool **)

let elem_term x t0 =
  (||) (is_const_int t0)
    (match subst_path x (EVar x) t0 with
     | Some _ -> true
     | None -> false)

(** val fold_rule_shape :
    rule -> prop -> ((((((((rel * pat
    list) * string) * Big_int_Z.big_int) * string) * string) * expr) * Big_int_Z.big_int) * string)
    option **)

let fold_rule_shape r pr =
  match r.ragg with
  | Some _ -> None
  | None ->
    (match r.body with
     | [] -> None
     | l0 :: l1 ->
       (match l0 with
        | LPos (a, ps) ->
          (match l1 with
           | [] ->
             (match rev r.head_args with
              | [] -> None
              | e :: _ ->
                (match e with
                 | EFold (l2, i, x, a0, b) ->
                   (match l2 with
                    | EVar xr ->
                      (match i with
                       | EConst (v, t0) ->
                         (match v with
                          | VInt c ->
                            (match t0 with
                             | TInt ->
                               (match b with
                                | EBin (o, a1, t1) ->
                                  (match o with
                                   | OAdd ->
                                     (match a1 with
                                      | EVar a' ->
                                        (match pr.pbody with
                                         | PfGuard e0 ->
                                           (match e0 with
                                            | EBin (o0, a2, b0) ->
                                              (match o0 with
                                               | OLe ->
                                                 (match a2 with
                                                  | EConst (v0, t2) ->
                                                    (match v0 with
                                                     | VInt z0 ->
                                                       (match t2 with
                                                        | TInt ->
                                                          (match b0 with
                                                           | EVar sv ->
                                                             if (fun (a : string) b -> a == b || String.equal a b)
                                                                  a0 a'
                                                             then Some
                                                                    ((((((((a,
                                                                    ps), xr),
                                                                    c), x),
                                                                    a0), t1),
                                                                    z0), sv)
                                                             else None
                                                           | _ -> None)
                                                        | _ -> None)
                                                     | _ -> None)
                                                  | _ -> None)
                                               | _ -> None)
                                            | _ -> None)
                                         | _ -> None)
                                      | _ -> None)
                                   | _ -> None)
                                | _ -> None)
                             | _ -> None)
                          | _ -> None)
                       | _ -> None)
                    | _ -> None)
                 | _ -> None))
           | _ :: _ -> None)
        | _ -> None))

(** val fold_rule_ok : props -> rule -> prop -> bool **)

let fold_rule_ok i r pr =
  match fold_rule_shape r pr with
  | Some p ->
    let (p0, sv) = p in
    let (p1, z0) = p0 in
    let (p2, t0) = p1 in
    let (p3, a) = p2 in
    let (p4, x) = p3 in
    let (p5, c) = p4 in
    let (p6, xr) = p5 in
    let (a0, ps) = p6 in
    (&&)
      ((&&)
        ((&&)
          ((&&)
            (negb ((fun (a : string) b -> a == b || String.equal a b) x a))
            (elem_term x t0))
          (last_is sv pr.pvars0))
        (match pat_vars0 ps with
         | Some ys -> last_is xr ys
         | None -> false))
      (existsb (fun pa ->
        match fold_shape pa with
        | Some p7 ->
          let (p8, t') = p7 in
          let (p9, a2) = p8 in
          let (p10, x') = p9 in
          let (p11, c') = p10 in
          let (l0, z1) = p11 in
          (&&)
            ((&&)
              ((&&)
                ((&&) ((&&) (last_is l0 pa.pvars0) (Z.eqb c c'))
                  ((fun (a : string) b -> a == b || String.equal a b) x x'))
                ((fun (a : string) b -> a == b || String.equal a b) a a2))
              (if pexpr_eq_dec t0 t' then true else false))
            (Z.leb z0 z1)
        | None -> false) (props_of i a0))
  | None -> false

(** val alt_ok : reldecl list -> props -> rule -> prop -> bool **)

let alt_ok d i r pr =
  (||) (agg_fold_ok d i r pr) (fold_rule_ok i r pr)

(** val rule_props_ok : reldecl list -> props -> rule -> bool **)

let rule_props_ok d i r =
  match check_body d [] r.body with
  | Some g ->
    forallb (fun pr ->
      match prove_prop d i r g pr with
      | Some _ -> alt_ok d i r pr
      | None -> true) (props_of i r.head)
  | None -> false

(** val props_ok : prog -> props -> bool **)

let props_ok p i =
  (&&) (forallb (prop_wf p.decls) i)
    (forallb (rule_props_ok p.decls i) (app (concat p.strata) p.next_rules))

(** val pats_ok : env -> pat list -> value list -> bool **)

let rec pats_ok e ps vs =
  match ps with
  | [] -> (match vs with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match p with
     | PVar x ->
       (match vs with
        | [] -> false
        | v :: vs' ->
          (match lookup e x with
           | Some w -> (&&) (value_eqb w v) (pats_ok e ps' vs')
           | None -> false))
     | PWild -> (match vs with
                 | [] -> false
                 | _ :: vs' -> pats_ok e ps' vs')
     | PConst c ->
       (match vs with
        | [] -> false
        | v :: vs' -> (&&) (value_eqb c v) (pats_ok e ps' vs')))

(** val pf_check : db -> env -> pf -> bool **)

let rec pf_check d e = function
| PfGuard e0 ->
  (match eval e e0 with
   | Some v -> (match v with
                | VBool b -> b
                | _ -> false)
   | None -> false)
| PfAtom (r, ps) ->
  existsb (fun g ->
    (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst g) r)
      (pats_ok e ps (snd g)))
    d
| PfAnd (a, b) -> (&&) (pf_check d e a) (pf_check d e b)
| PfOr (a, b) -> (||) (pf_check d e a) (pf_check d e b)

(** val inv_check : props -> db -> db -> bool **)

let inv_check i d facts =
  forallb (fun f ->
    forallb (fun pr -> pf_check d (combine pr.pvars0 (snd f)) pr.pbody)
      (props_of i (fst f)))
    facts

(** val db_okb : reldecl list -> db -> bool **)

let db_okb d d0 =
  forallb (fun f ->
    match cols d (fst f) with
    | Some ts -> check_values (snd f) ts
    | None -> false) d0

(** val user_name : string -> bool **)

let user_name x =
  (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

    (fun _ -> true)
    (fun c _ -> negb ((=) c '%'))
    x

(** val ticks : int -> string **)

let rec ticks k =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> "")
    (fun k0 ->
    (* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ('\'', (ticks k0)))
    k

(** val tmp : int -> string **)

let tmp k =
  (* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ('%', (ticks k))

(** val wild : int -> string **)

let wild k =
  (* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ('%',
    ((* If this appears, you're using String internals. Please don't *)
  (fun (c, s) -> String.make 1 c ^ s)

    ('w', (ticks k))))

type sbin =
| SAdd
| SSub
| SMul
| SDiv
| SMod
| SLt
| SLe
| SGt
| SGe
| SEq
| SNe
| SAnd
| SOr
| SConcat
| SOp of binop

type sexpr =
| SVar of string
| SConst of value * ty
| SUn of unop * sexpr
| SBin of sbin * sexpr * sexpr
| SStarts of sexpr * sexpr
| SPair of sexpr * sexpr
| SFst of sexpr
| SSnd of sexpr
| SIf of sexpr * sexpr * sexpr
| SLet of string * sexpr * sexpr
| SNil of ty
| SCons of sexpr * sexpr
| SFold of sexpr * sexpr * string * string * sexpr
| SInl of ty * sexpr
| SInr of ty * sexpr
| SCase of sexpr * string * sexpr * string * sexpr
| SCall of string * sargs
and sargs =
| SANil
| SACons of sexpr * sargs

type sfns = (string * (string list * sexpr)) list

(** val sbin_eval : sbin -> value -> value -> value option **)

let sbin_eval o a b =
  match o with
  | SAdd ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.add x y))
                  | _ -> None)
     | _ -> None)
  | SSub ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.sub x y))
                  | _ -> None)
     | _ -> None)
  | SMul ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.mul x y))
                  | _ -> None)
     | _ -> None)
  | SDiv ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VInt (Z.div x y))
                  | _ -> None)
     | _ -> None)
  | SMod ->
    (match a with
     | VInt x ->
       (match b with
        | VInt y -> Some (VInt (Z.modulo x y))
        | _ -> None)
     | _ -> None)
  | SLt ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.ltb x y))
                  | _ -> None)
     | _ -> None)
  | SLe ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.leb x y))
                  | _ -> None)
     | _ -> None)
  | SGt ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.gtb x y))
                  | _ -> None)
     | _ -> None)
  | SGe ->
    (match a with
     | VInt x -> (match b with
                  | VInt y -> Some (VBool (Z.geb x y))
                  | _ -> None)
     | _ -> None)
  | SEq -> Some (VBool (value_eqb a b))
  | SNe -> Some (VBool (negb (value_eqb a b)))
  | SAnd ->
    (match a with
     | VBool x ->
       (match b with
        | VBool y -> Some (VBool ((&&) x y))
        | _ -> None)
     | _ -> None)
  | SOr ->
    (match a with
     | VBool x ->
       (match b with
        | VBool y -> Some (VBool ((||) x y))
        | _ -> None)
     | _ -> None)
  | SConcat ->
    (match a with
     | VStr x -> (match b with
                  | VStr y -> Some (VStr ((^) x y))
                  | _ -> None)
     | _ -> None)
  | SOp o0 -> eval_binop o0 a b

(** val fold_go :
    (value -> value -> value option) -> value -> value -> value option **)

let rec fold_go f vi = function
| VNil -> Some vi
| VCons (h, t0) ->
  (match fold_go f vi t0 with
   | Some va -> f h va
   | None -> None)
| _ -> None

(** val seval : sfns -> int -> env -> sexpr -> value option **)

let seval f =
  let rec seval0 n0 e e0 =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> None)
      (fun n1 ->
      match e0 with
      | SVar x -> lookup e x
      | SConst (v, _) -> Some v
      | SUn (o, a) ->
        (match seval0 n1 e a with
         | Some v -> eval_unop o v
         | None -> None)
      | SBin (o, a, b) ->
        (match seval0 n1 e a with
         | Some x ->
           (match seval0 n1 e b with
            | Some y -> sbin_eval o x y
            | None -> None)
         | None -> None)
      | SStarts (s, p) ->
        (match seval0 n1 e s with
         | Some v ->
           (match v with
            | VStr s0 ->
              (match seval0 n1 e p with
               | Some v0 ->
                 (match v0 with
                  | VStr p0 ->
                    Some (VBool
                      ((fun s1 s2 ->
     let l1 = String.length s1 and l2 = String.length s2 in
     l1 <= l2 && String.sub s2 0 l1 = s1)
                        p0 s0))
                  | _ -> None)
               | None -> None)
            | _ -> None)
         | None -> None)
      | SPair (a, b) ->
        (match seval0 n1 e a with
         | Some x ->
           (match seval0 n1 e b with
            | Some y -> Some (VPair (x, y))
            | None -> None)
         | None -> None)
      | SFst a ->
        (match seval0 n1 e a with
         | Some v -> (match v with
                      | VPair (x, _) -> Some x
                      | _ -> None)
         | None -> None)
      | SSnd a ->
        (match seval0 n1 e a with
         | Some v -> (match v with
                      | VPair (_, y) -> Some y
                      | _ -> None)
         | None -> None)
      | SIf (c, a, b) ->
        (match seval0 n1 e c with
         | Some v ->
           (match v with
            | VBool b0 -> if b0 then seval0 n1 e a else seval0 n1 e b
            | _ -> None)
         | None -> None)
      | SLet (x, a, b) ->
        (match seval0 n1 e a with
         | Some v -> seval0 n1 ((x, v) :: e) b
         | None -> None)
      | SNil _ -> Some VNil
      | SCons (h, tl0) ->
        (match seval0 n1 e h with
         | Some x ->
           (match seval0 n1 e tl0 with
            | Some y -> Some (VCons (x, y))
            | None -> None)
         | None -> None)
      | SFold (l0, i, x, acc, b) ->
        (match seval0 n1 e l0 with
         | Some vl ->
           (match seval0 n1 e i with
            | Some vi ->
              fold_go (fun h va -> seval0 n1 ((x, h) :: ((acc, va) :: e)) b)
                vi vl
            | None -> None)
         | None -> None)
      | SInl (_, a) ->
        (match seval0 n1 e a with
         | Some v -> Some (VInl v)
         | None -> None)
      | SInr (_, a) ->
        (match seval0 n1 e a with
         | Some v -> Some (VInr v)
         | None -> None)
      | SCase (a, x, l0, y, r) ->
        (match seval0 n1 e a with
         | Some v0 ->
           (match v0 with
            | VInl v -> seval0 n1 ((x, v) :: e) l0
            | VInr v -> seval0 n1 ((y, v) :: e) r
            | _ -> None)
         | None -> None)
      | SCall (f0, args) ->
        (match lookup f f0 with
         | Some p ->
           let (ps, body0) = p in
           (match seval_args n1 e args with
            | Some vs ->
              if (=) (length ps) (length vs)
              then seval0 n1 (combine ps vs) body0
              else None
            | None -> None)
         | None -> None))
      n0
  and seval_args n0 e a =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> None)
      (fun n1 ->
      match a with
      | SANil -> Some []
      | SACons (x, r) ->
        (match seval0 n1 e x with
         | Some v ->
           (match seval_args n1 e r with
            | Some vs -> Some (v :: vs)
            | None -> None)
         | None -> None))
      n0
  in seval0

(** val sfv : sexpr -> string list **)

let rec sfv = function
| SVar x -> x :: []
| SUn (_, a) -> sfv a
| SBin (_, a, b) -> app (sfv a) (sfv b)
| SStarts (a, b) -> app (sfv a) (sfv b)
| SPair (a, b) -> app (sfv a) (sfv b)
| SFst a -> sfv a
| SSnd a -> sfv a
| SIf (c, a, b) -> app (sfv c) (app (sfv a) (sfv b))
| SLet (x, a, b) ->
  app (sfv a)
    (filter (fun y ->
      negb ((fun (a : string) b -> a == b || String.equal a b) y x)) 
      (sfv b))
| SCons (a, b) -> app (sfv a) (sfv b)
| SFold (l0, i, x, acc, b) ->
  app (sfv l0)
    (app (sfv i)
      (filter (fun y ->
        (&&) (negb ((fun (a : string) b -> a == b || String.equal a b) y x))
          (negb ((fun (a : string) b -> a == b || String.equal a b) y acc)))
        (sfv b)))
| SInl (_, a) -> sfv a
| SInr (_, a) -> sfv a
| SCase (a, x, l0, y, r) ->
  app (sfv a)
    (app
      (filter (fun z0 ->
        negb ((fun (a : string) b -> a == b || String.equal a b) z0 x))
        (sfv l0))
      (filter (fun z0 ->
        negb ((fun (a : string) b -> a == b || String.equal a b) z0 y))
        (sfv r)))
| SCall (_, args) -> sfv_args args
| _ -> []

(** val sfv_args : sargs -> string list **)

and sfv_args = function
| SANil -> []
| SACons (x, r) -> app (sfv x) (sfv_args r)

(** val tr_bin : sbin -> expr -> expr -> expr **)

let tr_bin o a b =
  match o with
  | SAdd -> EBin (OAdd, a, b)
  | SSub -> EBin (OSub, a, b)
  | SMul -> EBin (OMul, a, b)
  | SDiv -> EBin (ODiv, a, b)
  | SMod -> EBin (OMod, a, b)
  | SLt -> EBin (OLt, a, b)
  | SLe -> EBin (OLe, a, b)
  | SGt -> EBin (OLt, b, a)
  | SGe -> EBin (OLe, b, a)
  | SEq -> EBin (OEq, a, b)
  | SNe -> EUn (ONot, (EBin (OEq, a, b)))
  | SAnd -> EBin (OAnd, a, b)
  | SOr -> EBin (OOr, a, b)
  | SConcat -> EBin (OConcat, a, b)
  | SOp o0 -> EBin (o0, a, b)

(** val bind_tmps : int -> expr list -> expr -> expr **)

let rec bind_tmps k args b =
  match args with
  | [] -> b
  | a :: r -> ELet ((tmp k), a, (bind_tmps (Stdlib.Int.succ k) r b))

(** val bind_params : int -> string list -> expr -> expr **)

let rec bind_params k ps b =
  match ps with
  | [] -> b
  | p :: r -> bind_params (Stdlib.Int.succ k) r (ELet (p, (EVar (tmp k)), b))

(** val closed_in : string list -> sexpr -> bool **)

let closed_in ps body0 =
  forallb (fun x ->
    existsb ((fun (a : string) b -> a == b || String.equal a b) x) ps)
    (sfv body0)

(** val sxtr : sfns -> int -> sexpr -> expr option **)

let sxtr f =
  let rec sxtr0 n0 e =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> None)
      (fun n1 ->
      match e with
      | SVar x -> if user_name x then Some (EVar x) else None
      | SConst (v, t0) -> Some (EConst (v, t0))
      | SUn (o, a) ->
        (match sxtr0 n1 a with
         | Some a' -> Some (EUn (o, a'))
         | None -> None)
      | SBin (o, a, b) ->
        (match sxtr0 n1 a with
         | Some a' ->
           (match sxtr0 n1 b with
            | Some b' -> Some (tr_bin o a' b')
            | None -> None)
         | None -> None)
      | SStarts (s, p) ->
        (match sxtr0 n1 s with
         | Some s' ->
           (match sxtr0 n1 p with
            | Some p' -> Some (EBin (OPrefix, p', s'))
            | None -> None)
         | None -> None)
      | SPair (a, b) ->
        (match sxtr0 n1 a with
         | Some a' ->
           (match sxtr0 n1 b with
            | Some b' -> Some (EPair (a', b'))
            | None -> None)
         | None -> None)
      | SFst a ->
        (match sxtr0 n1 a with
         | Some a' -> Some (EFst a')
         | None -> None)
      | SSnd a ->
        (match sxtr0 n1 a with
         | Some a' -> Some (ESnd a')
         | None -> None)
      | SIf (c, a, b) ->
        (match sxtr0 n1 c with
         | Some c' ->
           (match sxtr0 n1 a with
            | Some a' ->
              (match sxtr0 n1 b with
               | Some b' -> Some (EIf (c', a', b'))
               | None -> None)
            | None -> None)
         | None -> None)
      | SLet (x, a, b) ->
        if user_name x
        then (match sxtr0 n1 a with
              | Some a' ->
                (match sxtr0 n1 b with
                 | Some b' -> Some (ELet (x, a', b'))
                 | None -> None)
              | None -> None)
        else None
      | SNil t0 -> Some (ENil t0)
      | SCons (h, tl0) ->
        (match sxtr0 n1 h with
         | Some h' ->
           (match sxtr0 n1 tl0 with
            | Some t' -> Some (ECons (h', t'))
            | None -> None)
         | None -> None)
      | SFold (l0, i, x, acc, b) ->
        if (&&) (user_name x) (user_name acc)
        then (match sxtr0 n1 l0 with
              | Some l' ->
                (match sxtr0 n1 i with
                 | Some i' ->
                   (match sxtr0 n1 b with
                    | Some b' -> Some (EFold (l', i', x, acc, b'))
                    | None -> None)
                 | None -> None)
              | None -> None)
        else None
      | SInl (t0, a) ->
        (match sxtr0 n1 a with
         | Some a' -> Some (EInl (t0, a'))
         | None -> None)
      | SInr (t0, a) ->
        (match sxtr0 n1 a with
         | Some a' -> Some (EInr (t0, a'))
         | None -> None)
      | SCase (a, x, l0, y, r) ->
        if (&&) (user_name x) (user_name y)
        then (match sxtr0 n1 a with
              | Some a' ->
                (match sxtr0 n1 l0 with
                 | Some l' ->
                   (match sxtr0 n1 r with
                    | Some r' -> Some (ECase (a', x, l', y, r'))
                    | None -> None)
                 | None -> None)
              | None -> None)
        else None
      | SCall (f0, args) ->
        (match lookup f f0 with
         | Some p ->
           let (ps, body0) = p in
           if (&&) (forallb user_name ps) (closed_in ps body0)
           then (match sxtr0 n1 body0 with
                 | Some body' ->
                   (match sxtr_args n1 args with
                    | Some args' ->
                      if (=) (length ps) (length args')
                      then Some (bind_tmps 0 args' (bind_params 0 ps body'))
                      else None
                    | None -> None)
                 | None -> None)
           else None
         | None -> None))
      n0
  and sxtr_args n0 a =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> None)
      (fun n1 ->
      match a with
      | SANil -> Some []
      | SACons (x, r) ->
        (match sxtr0 n1 x with
         | Some x' ->
           (match sxtr_args n1 r with
            | Some r' -> Some (x' :: r')
            | None -> None)
         | None -> None))
      n0
  in sxtr0

type sarg =
| SAVar of string
| SAWild
| SAConst of value

type spf =
| SPGuard of sexpr
| SPAtom of rel * sarg list
| SPAnd of spf * spf
| SPOr of spf * spf

type sprop = string option list * spf

(** val tr_sarg : sarg -> pat option **)

let tr_sarg = function
| SAVar x -> if user_name x then Some (PVar x) else None
| SAWild -> Some PWild
| SAConst c -> Some (PConst c)

(** val tr_sargs : sarg list -> pat list option **)

let rec tr_sargs = function
| [] -> Some []
| a :: r ->
  (match tr_sarg a with
   | Some p ->
     (match tr_sargs r with
      | Some ps -> Some (p :: ps)
      | None -> None)
   | None -> None)

(** val tr_spf : sfns -> int -> spf -> pf option **)

let rec tr_spf f n0 = function
| SPGuard e ->
  (match sxtr f n0 e with
   | Some e' -> Some (PfGuard e')
   | None -> None)
| SPAtom (r, args) ->
  (match tr_sargs args with
   | Some ps -> Some (PfAtom (r, ps))
   | None -> None)
| SPAnd (a, b) ->
  (match tr_spf f n0 a with
   | Some a' ->
     (match tr_spf f n0 b with
      | Some b' -> Some (PfAnd (a', b'))
      | None -> None)
   | None -> None)
| SPOr (a, b) ->
  (match tr_spf f n0 a with
   | Some a' ->
     (match tr_spf f n0 b with
      | Some b' -> Some (PfOr (a', b'))
      | None -> None)
   | None -> None)

(** val col_names : int -> string option list -> string list **)

let rec col_names k = function
| [] -> []
| o :: cs ->
  (match o with
   | Some x -> x :: (col_names (Stdlib.Int.succ k) cs)
   | None -> (wild k) :: (col_names (Stdlib.Int.succ k) cs))

(** val tr_sprop : sfns -> int -> sprop -> prop option **)

let tr_sprop f n0 p =
  if forallb (fun c -> match c with
                       | Some x -> user_name x
                       | None -> true)
       (fst p)
  then (match tr_spf f n0 (snd p) with
        | Some b -> Some { pvars0 = (col_names 0 (fst p)); pbody = b }
        | None -> None)
  else None

(** val col_index : string list -> string -> int option **)

let rec col_index cols0 x =
  match cols0 with
  | [] -> None
  | c :: cs ->
    if (fun (a : string) b -> a == b || String.equal a b) x c
    then Some 0
    else (match col_index cs x with
          | Some i -> Some (Stdlib.Int.succ i)
          | None -> None)

(** val tr_cols : string list -> string list -> int list option **)

let rec tr_cols cols0 = function
| [] -> Some []
| x :: r ->
  (match col_index cols0 x with
   | Some i ->
     (match tr_cols cols0 r with
      | Some is -> Some (i :: is)
      | None -> None)
   | None -> None)

(** val l : string -> char list **)

let l =
  (fun s -> List.init (String.length s) (fun i -> s.[i]))

(** val wire_ty : ty -> bool **)

let wire_ty = function
| TBool -> true
| TInt -> true
| TStr -> true
| _ -> false

(** val enc_val : value -> string **)

let enc_val = function
| VBool b -> if b then "t" else "f"
| VInt z0 -> show_int z0
| VStr s ->
  (^) (show_int (Big_int_Z.big_int_of_int (String.length s))) ((^) ":" s)
| _ -> ""

(** val encode : string -> value list -> string **)

let encode name vs =
  (^) name (String.concat "" (map (fun v -> (^) " " (enc_val v)) vs))

(** val digit_of_ref : char -> int option **)

let digit_of_ref c =
  let n0 = nat_of_ascii c in
  if (&&)
       ((<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ 0))))))))))))))))))))))))))))))))))))))))))))))))
         n0)
       ((<=) n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ
         0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then Some
         (sub n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           0)))))))))))))))))))))))))))))))))))))))))))))))))
  else None

(** val digit_of : char -> int option **)

let digit_of = (fun c -> if c >= '0' && c <= '9' then Some (Char.code c - 48) else None)

(** val take_digits : char list -> int list * char list **)

let rec take_digits l0 = match l0 with
| [] -> ([], [])
| c :: r ->
  (match digit_of c with
   | Some d -> let (ds, rest) = take_digits r in ((d :: ds), rest)
   | None -> ([], l0))

(** val big_val : int list -> Big_int_Z.big_int **)

let big_val bs =
  fold_left (fun a d ->
    Z.add
      (Z.mul (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) a)
      (Big_int_Z.big_int_of_int d))
    bs Big_int_Z.zero_big_int

(** val canon_bs : int list -> bool **)

let canon_bs = function
| [] -> false
| n0 :: l0 ->
  ((fun fO fS n -> if n=0 then fO () else fS (n-1))
     (fun _ -> match l0 with
               | [] -> true
               | _ :: _ -> false)
     (fun _ -> true)
     n0)

(** val dec_nat : char list -> (Big_int_Z.big_int * char list) option **)

let dec_nat l0 =
  let (bs, rest) = take_digits l0 in
  if canon_bs bs then Some ((big_val bs), rest) else None

(** val dec_int : char list -> (Big_int_Z.big_int * char list) option **)

let dec_int l0 = match l0 with
| [] -> None
| c :: r ->
  if Char.equal c '-'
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
       if Char.equal c 't'
       then Some ((VBool true), r)
       else if Char.equal c 'f' then Some ((VBool false), r) else None)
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
          if Char.equal c ':'
          then let k = Z.to_nat n0 in
               if (<=) k (length rest)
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
       if Char.equal c ' '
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
  if Char.equal c ' '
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

(** val name_ok : string -> bool **)

let name_ok name =
  negb (existsb (fun c -> Char.equal c ' ') (l name))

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
      ((||) (Char.equal c ' ')
        (Char.equal c
          (ascii_of_nat (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))))
      (Char.equal c
        (ascii_of_nat (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))))))))
    (Char.equal c
      (ascii_of_nat (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))))))))))

(** val ws : char list -> char list **)

let rec ws l0 = match l0 with
| [] -> []
| c :: r -> if is_ws c then ws r else l0

(** val code : char -> Big_int_Z.big_int **)

let code c =
  Big_int_Z.big_int_of_int (nat_of_ascii c)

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

(** val byte : Big_int_Z.big_int -> char **)

let byte z0 =
  ascii_of_nat (Z.to_nat z0)

(** val utf8_of : Big_int_Z.big_int -> char list **)

let utf8_of cp =
  if Z.ltb cp (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
  then (byte cp) :: []
  else if Z.ltb cp (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            Big_int_Z.unit_big_int)))))))))))
       then (byte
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
              (byte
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
            then (byte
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
                       Big_int_Z.unit_big_int))))))))))))))) :: ((byte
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
                   (byte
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
            else (byte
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
                   (byte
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
                         Big_int_Z.unit_big_int))))))))) :: ((byte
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
                   (byte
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
  if Char.equal c '"'
  then Some '"'
  else if Char.equal c '\\'
       then Some '\\'
       else if Char.equal c '/'
            then Some '/'
            else if Char.equal c 'b'
                 then Some
                        (ascii_of_nat (Stdlib.Int.succ (Stdlib.Int.succ
                          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                          0)))))))))
                 else if Char.equal c 'f'
                      then Some
                             (ascii_of_nat (Stdlib.Int.succ (Stdlib.Int.succ
                               (Stdlib.Int.succ (Stdlib.Int.succ
                               (Stdlib.Int.succ (Stdlib.Int.succ
                               (Stdlib.Int.succ (Stdlib.Int.succ
                               (Stdlib.Int.succ (Stdlib.Int.succ
                               (Stdlib.Int.succ (Stdlib.Int.succ
                               0)))))))))))))
                      else if Char.equal c 'n'
                           then Some
                                  (ascii_of_nat (Stdlib.Int.succ
                                    (Stdlib.Int.succ (Stdlib.Int.succ
                                    (Stdlib.Int.succ (Stdlib.Int.succ
                                    (Stdlib.Int.succ (Stdlib.Int.succ
                                    (Stdlib.Int.succ (Stdlib.Int.succ
                                    (Stdlib.Int.succ 0)))))))))))
                           else if Char.equal c 'r'
                                then Some
                                       (ascii_of_nat (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         (Stdlib.Int.succ (Stdlib.Int.succ
                                         0))))))))))))))
                                else if Char.equal c 't'
                                     then Some
                                            (ascii_of_nat (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ
                                              (Stdlib.Int.succ 0))))))))))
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
  if Char.equal c '"'
  then Some ([], r)
  else if Char.equal c '\\'
       then (match r with
             | [] -> None
             | e :: r1 ->
               (match simple_esc e with
                | Some b -> cons_all (b :: []) (pstr r1)
                | None ->
                  if Char.equal e 'u'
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
                                                                  (Char.equal
                                                                    b1 '\\')
                                                                  (Char.equal
                                                                    b2 'u')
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
       else if Nat.ltb (nat_of_ascii c) (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 0))))))))))))))))))))))))))))))))
            then None
            else cons_all (c :: []) (pstr r)

(** val int_part : char list -> (Big_int_Z.big_int * char list) option **)

let int_part l0 = match l0 with
| [] -> None
| c :: r ->
  if Char.equal c '-'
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
      if Char.equal c '.'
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
        if (||) (Char.equal c 'e') (Char.equal c 'E')
        then let r' =
               match r with
               | [] -> r
               | s :: r2 ->
                 if (||) (Char.equal s '+') (Char.equal s '-') then r2 else r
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

(** val lit0 : char list -> char list -> char list option **)

let rec lit0 w l0 =
  match w with
  | [] -> Some l0
  | a :: w' ->
    (match l0 with
     | [] -> None
     | c :: l' -> if Char.equal a c then lit0 w' l' else None)

(** val opens : char -> bool **)

let opens c =
  (||)
    ((||)
      ((||)
        ((||) ((||) (Char.equal c '{') (Char.equal c '[')) (Char.equal c '"'))
        (Char.equal c 't'))
      (Char.equal c 'f'))
    (Char.equal c 'n')

(** val pv : int -> char list -> (json * char list) option **)

let rec pv n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n1 ->
    match ws l0 with
    | [] -> None
    | c :: r ->
      if opens c
      then if Char.equal c '{'
           then (match ws r with
                 | [] -> None
                 | d :: r' ->
                   if Char.equal d '}'
                   then Some ((JObj []), r')
                   else pmem n1 (d :: r') [])
           else if Char.equal c '['
                then (match ws r with
                      | [] -> None
                      | d :: r' ->
                        if Char.equal d ']'
                        then Some ((JArr []), r')
                        else pel n1 (d :: r') [])
                else if Char.equal c '"'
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
                     else if Char.equal c 't'
                          then (match lit0 ('r' :: ('u' :: ('e' :: []))) r with
                                | Some r' -> Some ((JBool true), r')
                                | None -> None)
                          else if Char.equal c 'f'
                               then (match lit0
                                             ('a' :: ('l' :: ('s' :: ('e' :: []))))
                                             r with
                                     | Some r' -> Some ((JBool false), r')
                                     | None -> None)
                               else (match lit0 ('u' :: ('l' :: ('l' :: [])))
                                             r with
                                     | Some r' -> Some (JNull, r')
                                     | None -> None)
      else pnum (c :: r))
    n0

(** val pel : int -> char list -> json list -> (json * char list) option **)

and pel n0 l0 acc =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n1 ->
    match pv n1 l0 with
    | Some p ->
      let (v, r) = p in
      (match ws r with
       | [] -> None
       | c :: r' ->
         if Char.equal c ','
         then pel n1 r' (v :: acc)
         else if Char.equal c ']'
              then Some ((JArr (rev (v :: acc))), r')
              else None)
    | None -> None)
    n0

(** val pmem :
    int -> char list -> (string * json) list -> (json * char list) option **)

and pmem n0 l0 acc =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n1 ->
    match ws l0 with
    | [] -> None
    | c :: r ->
      if Char.equal c '"'
      then (match pstr r with
            | Some p ->
              let (k, r1) = p in
              (match ws r1 with
               | [] -> None
               | d :: r2 ->
                 if Char.equal d ':'
                 then (match pv n1 r2 with
                       | Some p0 ->
                         let (v, r3) = p0 in
                         (match ws r3 with
                          | [] -> None
                          | e :: r4 ->
                            if Char.equal e ','
                            then pmem n1 r4
                                   ((((fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
                                       k),
                                   v) :: acc)
                            else if Char.equal e '}'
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
    n0

(** val jparse : string -> json option **)

let jparse s =
  let l0 = l s in
  (match pv (Stdlib.Int.succ (length l0)) l0 with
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
  filter (fun kv ->
    (fun (a : string) b -> a == b || String.equal a b) (fst kv) f) kvs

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

(** val json_get : (string * ty) list -> string -> value list option **)

let json_get fs s =
  match jparse s with
  | Some j -> (match j with
               | JObj kvs -> json_fields fs kvs
               | _ -> None)
  | None -> None

(** val hexd : int -> char **)

let hexd d =
  ascii_of_nat
    (if Nat.ltb d (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))
     then add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            0)))))))))))))))))))))))))))))))))))))))))))))))) d
     else add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
            0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            d)

(** val esc_char0 : char -> char list **)

let esc_char0 c =
  if Char.equal c '"'
  then '\\' :: ('"' :: [])
  else if Char.equal c '\\'
       then '\\' :: ('\\' :: [])
       else if Nat.ltb (nat_of_ascii c) (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                 0))))))))))))))))))))))))))))))))
            then '\\' :: ('u' :: ('0' :: ('0' :: ((hexd
                                                    (Nat.div (nat_of_ascii c)
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      (Stdlib.Int.succ
                                                      0)))))))))))))))))) :: (
                   (hexd
                     (Nat.modulo (nat_of_ascii c) (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       0)))))))))))))))))) :: [])))))
            else c :: []

(** val str_chars : string -> char list **)

let str_chars s =
  '"' :: (app (flat_map esc_char0 (l s)) ('"' :: []))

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
  if Char.equal x c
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

let str_split = (fun c s -> String.split_on_char c s)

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

(** val hexv0 : char -> int option **)

let hexv0 c =
  let n0 = nat_of_ascii c in
  if (&&)
       ((<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ 0))))))))))))))))))))))))))))))))))))))))))))))))
         n0)
       ((<=) n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ
         0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  then Some
         (sub n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
           0)))))))))))))))))))))))))))))))))))))))))))))))))
  else if (&&)
            ((<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ
              0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
              n0)
            ((<=) n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       then Some
              (sub n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
       else if (&&)
                 ((<=) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ
                   0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                   n0)
                 ((<=) n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                   (Stdlib.Int.succ
                   0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            then Some
                   (sub n0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     (Stdlib.Int.succ
                     0))))))))))))))))))))))))))))))))))))))))))))))))))))))))
            else None

(** val dec_chars : bool -> char list -> char list **)

let rec dec_chars plus = function
| [] -> []
| c :: r ->
  if (&&) plus (Char.equal c '+')
  then ' ' :: (dec_chars plus r)
  else if Char.equal c '%'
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
                            (mul (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              0)))))))))))))))) x)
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

let url_dec = (fun plus s ->
     let n = String.length s in
     let b = Buffer.create n in
     let hex c = match c with
       | '0'..'9' -> Char.code c - 48 | 'a'..'f' -> Char.code c - 87 | 'A'..'F' -> Char.code c - 55
       | _ -> -1 in
     let i = ref 0 in
     while !i < n do
       (match s.[!i] with
        | '+' when plus -> Buffer.add_char b ' '
        | '%' when !i + 2 < n && hex s.[!i + 1] >= 0 && hex s.[!i + 2] >= 0 ->
            Buffer.add_char b (Char.chr (16 * hex s.[!i + 1] + hex s.[!i + 2])); i := !i + 2
        | c -> Buffer.add_char b c);
       incr i
     done;
     Buffer.contents b)

type event =
| EvHttp of Big_int_Z.big_int * Big_int_Z.big_int * string * string * 
   string * string * (string * string) list * string
| EvBoot of Big_int_Z.big_int * Big_int_Z.big_int
| EvClock of Big_int_Z.big_int * Big_int_Z.big_int
| EvWsOpen of Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int
| EvWsMsg of Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int
   * string
| EvWsClose of Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int
| EvExtern of Big_int_Z.big_int * Big_int_Z.big_int * string

(** val numbered : int -> 'a1 list -> (int * 'a1) list **)

let rec numbered n0 = function
| [] -> []
| x :: r -> (n0, x) :: (numbered (Stdlib.Int.succ n0) r)

(** val nonempty : string list -> string list **)

let nonempty l0 =
  filter (fun w ->
    negb ((fun (a : string) b -> a == b || String.equal a b) w "")) l0

(** val form_pairs : string -> (string * string) list **)

let form_pairs s =
  flat_map (fun kv ->
    if (fun (a : string) b -> a == b || String.equal a b) kv ""
    then []
    else let (k, v) = str_cut '=' kv in
         ((url_dec true k), (url_dec true v)) :: [])
    (str_split '&' s)

(** val first_keys :
    string list -> (string * string) list -> (string * string) list **)

let rec first_keys seen = function
| [] -> []
| p :: r ->
  let (k, v) = p in
  if existsb ((fun (a : string) b -> a == b || String.equal a b) k) seen
  then first_keys seen r
  else (k, v) :: (first_keys (k :: seen) r)

(** val lower_key : (string * string) -> string * string **)

let lower_key kv =
  ((lower (fst kv)), (snd kv))

(** val ltrim_chars : char list -> char list **)

let rec ltrim_chars l0 = match l0 with
| [] -> []
| c :: r -> if (=) c ' ' then ltrim_chars r else l0

(** val ltrim : string -> string **)

let ltrim s =
  (fun l ->
      let a = Array.of_list l in
      String.init (Array.length a) (fun i -> a.(i)))
    (ltrim_chars ((fun s -> List.init (String.length s) (fun i -> s.[i])) s))

(** val cookie_piece : string -> (string * string) list **)

let cookie_piece p =
  let p' = ltrim p in
  let (k, v) = str_cut '=' p' in
  if (fun (a : string) b -> a == b || String.equal a b) k ""
  then []
  else (k, v) :: []

(** val cookie_pairs : (string * string) list -> (string * string) list **)

let cookie_pairs hs =
  flat_map (fun kv ->
    if (fun (a : string) b -> a == b || String.equal a b) (lower (fst kv))
         "cookie"
    then flat_map cookie_piece (str_split ';' (snd kv))
    else []) hs

(** val hdr_facts :
    Big_int_Z.big_int -> (string * string) list -> string -> db **)

let hdr_facts rid hs rnd =
  app
    (map (fun kv -> ("header", ((VInt rid) :: ((VStr (fst kv)) :: ((VStr
      (snd kv)) :: []))))) (first_keys [] (map lower_key hs)))
    (app
      (map (fun kv -> ("cookie", ((VInt rid) :: ((VStr (fst kv)) :: ((VStr
        (snd kv)) :: []))))) (first_keys [] (cookie_pairs hs)))
      (("random", ((VInt rid) :: ((VStr rnd) :: []))) :: []))

(** val max_words : int **)

let max_words =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val platform_names : string list **)

let platform_names =
  "request" :: ("segment" :: ("form" :: ("response" :: ("redirect" :: ("tick" :: ("boot" :: ("clock" :: ("ws_open" :: ("ws_msg" :: ("ws_arg" :: ("ws_close" :: ("ws_send" :: ("header" :: ("cookie" :: ("response_header" :: ("random" :: ("time" :: [])))))))))))))))))

(** val message_facts :
    (string * ty list) list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    string -> db **)

let message_facts s rid c text =
  match decode s text with
  | Some p ->
    let (name, vs) = p in
    if mem0 name platform_names
    then []
    else (name, ((VInt rid) :: ((VInt c) :: vs))) :: []
  | None -> []

type schema = { msgs : (string * ty list) list;
                exts : (string * ty list) list; contract : props;
                jsons : (string * (string * (string * ty) list)) list }

(** val last2 : value list -> ((value list * value) * value) option **)

let rec last2 = function
| [] -> None
| v :: r ->
  (match r with
   | [] ->
     (match last2 r with
      | Some p ->
        let (p0, b) = p in let (pre0, a) = p0 in Some (((v :: pre0), a), b)
      | None -> None)
   | b :: l0 ->
     (match l0 with
      | [] -> Some (([], v), b)
      | _ :: _ ->
        (match last2 r with
         | Some p ->
           let (p0, b0) = p in
           let (pre0, a) = p0 in Some (((v :: pre0), a), b0)
         | None -> None)))

(** val json_facts :
    (string * (string * (string * ty) list)) list -> string ->
    Big_int_Z.big_int -> value list -> db **)

let json_facts j name rid vs =
  match lookup j name with
  | Some p ->
    let (data, fs) = p in
    (match last2 vs with
     | Some p0 ->
       let (p1, v) = p0 in
       let (pre0, v0) = p1 in
       (match v0 with
        | VInt st ->
          (match v with
           | VStr body0 ->
             if (||)
                  ((||) (mem0 data platform_names)
                    ((fun (a : string) b -> a == b || String.equal a b) data
                      name))
                  (negb
                    ((&&)
                      (Z.leb (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int))))))) st)
                      (Z.ltb st (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))))))))))
             then []
             else (match json_get fs body0 with
                   | Some ws0 -> (data, ((VInt rid) :: (app pre0 ws0))) :: []
                   | None -> [])
           | _ -> [])
        | _ -> [])
     | None -> [])
  | None -> []

(** val ext_facts :
    (string * ty list) list -> (string * (string * (string * ty) list)) list
    -> Big_int_Z.big_int -> string -> db **)

let ext_facts x j rid text =
  match decode x text with
  | Some p ->
    let (name, vs) = p in
    if mem0 name platform_names
    then []
    else (name, ((VInt rid) :: vs)) :: (json_facts j name rid vs)
  | None -> []

(** val expand_event : schema -> event -> db **)

let expand_event s = function
| EvHttp (rid, _, meth, target, ctype, body0, hs, rnd) ->
  let (rawpath, query0) = str_cut '?' target in
  let path = url_dec false rawpath in
  let body_form =
    if (fun s1 s2 ->
     let l1 = String.length s1 and l2 = String.length s2 in
     l1 <= l2 && String.sub s2 0 l1 = s1)
         "application/x-www-form-urlencoded" ctype
    then form_pairs body0
    else []
  in
  ("request", ((VInt rid) :: ((VStr meth) :: ((VStr
  path) :: [])))) :: (app
                       (map (fun ns -> ("segment", ((VInt rid) :: ((VInt
                         (Big_int_Z.big_int_of_int (fst ns))) :: ((VStr
                         (snd ns)) :: [])))))
                         (numbered 0 (nonempty (str_split '/' path))))
                       (app
                         (map (fun kv -> ("form", ((VInt rid) :: ((VStr
                           (fst kv)) :: ((VStr (snd kv)) :: [])))))
                           (first_keys [] (app (form_pairs query0) body_form)))
                         (hdr_facts rid hs rnd)))
| EvBoot (rid, _) -> ("boot", ((VInt rid) :: [])) :: []
| EvClock (rid, _) -> ("clock", ((VInt rid) :: [])) :: []
| EvWsOpen (rid, _, c) -> ("ws_open", ((VInt rid) :: ((VInt c) :: []))) :: []
| EvWsMsg (rid, _, c, text) ->
  ("ws_msg", ((VInt rid) :: ((VInt c) :: ((VStr
    text) :: [])))) :: (app
                         (map (fun ns -> ("ws_arg", ((VInt rid) :: ((VInt
                           (Big_int_Z.big_int_of_int (fst ns))) :: ((VStr
                           (snd ns)) :: [])))))
                           (numbered 0
                             (firstn max_words
                               (nonempty (str_split ' ' text)))))
                         (message_facts s.msgs rid c text))
| EvWsClose (rid, _, c) ->
  ("ws_close", ((VInt rid) :: ((VInt c) :: []))) :: []
| EvExtern (rid, _, text) -> ext_facts s.exts s.jsons rid text

(** val text_ok : value -> bool **)

let text_ok = function
| VStr s -> utf8_valid s
| _ -> true

(** val input_ok : reldecl list -> fact -> bool **)

let input_ok d f =
  match find_decl d (fst f) with
  | Some d0 ->
    (&&) ((&&) (role_eqb d0.rrole Input) (check_values (snd f) d0.rcols))
      (forallb text_ok (snd f))
  | None -> false

(** val ev_rid : event -> Big_int_Z.big_int **)

let ev_rid = function
| EvHttp (rid, _, _, _, _, _, _, _) -> rid
| EvBoot (rid, _) -> rid
| EvClock (rid, _) -> rid
| EvWsOpen (rid, _, _) -> rid
| EvWsMsg (rid, _, _, _) -> rid
| EvWsClose (rid, _, _) -> rid
| EvExtern (rid, _, _) -> rid

(** val ev_time : event -> Big_int_Z.big_int **)

let ev_time = function
| EvHttp (_, tm0, _, _, _, _, _, _) -> tm0
| EvBoot (_, tm0) -> tm0
| EvClock (_, tm0) -> tm0
| EvWsOpen (_, tm0, _) -> tm0
| EvWsMsg (_, tm0, _, _) -> tm0
| EvWsClose (_, tm0, _) -> tm0
| EvExtern (_, tm0, _) -> tm0

(** val contract_ok : props -> fact -> bool **)

let contract_ok c f =
  forallb (fun pr ->
    (&&) (pf_pure pr.pbody) (pf_check [] (combine pr.pvars0 (snd f)) pr.pbody))
    (props_of c (fst f))

(** val inputs_of : reldecl list -> schema -> event -> db **)

let inputs_of d s ev =
  filter (fun f -> (&&) (input_ok d f) (contract_ok s.contract f)) (("tick",
    ((VInt (ev_rid ev)) :: [])) :: (("time", ((VInt (ev_rid ev)) :: ((VInt
    (ev_time ev)) :: []))) :: (expand_event s ev)))

(** val c_int : Big_int_Z.big_int -> expr **)

let c_int z0 =
  EConst ((VInt z0), TInt)

(** val nonblank : string -> expr **)

let nonblank x =
  EUn (ONot, (EBin (OEq, (EVar x), (EConst ((VStr ""), TStr)))))

(** val platform_props : props **)

let platform_props =
  ("ws_arg", { pvars0 = ("rid" :: ("pos" :: ("arg" :: []))); pbody = (PfGuard
    (EBin (OAnd, (EBin (OAnd, (EBin (OLe, (c_int Big_int_Z.zero_big_int),
    (EVar "pos"))), (EBin (OLt, (EVar "pos"),
    (c_int (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int))))))))))),
    (nonblank "arg")))) }) :: (("segment", { pvars0 =
    ("rid" :: ("pos" :: ("seg" :: []))); pbody = (PfGuard (EBin (OAnd, (EBin
    (OLe, (c_int Big_int_Z.zero_big_int), (EVar "pos"))),
    (nonblank "seg")))) }) :: [])

(** val platform_props_for : reldecl list -> props **)

let platform_props_for d =
  filter (prop_wf d) platform_props

(** val no_input_props : reldecl list -> props -> bool **)

let no_input_props d u =
  forallb (fun rp ->
    match find_decl d (fst rp) with
    | Some d0 -> negb (role_eqb d0.rrole Input)
    | None -> true) u

(** val add_name : rel -> string **)

let add_name r =
  (^) "+" r

(** val del_name : rel -> string **)

let del_name r =
  (^) "-" r

(** val rows_of : rel -> db -> db **)

let rows_of r d =
  filter (fun f ->
    (fun (a : string) b -> a == b || String.equal a b) (fst f) r) d

(** val fact_in : fact -> db -> bool **)

let fact_in f d =
  existsb (fact_eqb f) d

(** val removed : rel -> db -> db -> db **)

let removed r old new0 =
  filter (fun f -> negb (fact_in f new0))
    (fresh (rows_of r old) (rows_of r new0))

(** val added : rel -> db -> db -> db **)

let added r old new0 =
  filter (fun f -> negb (fact_in f old))
    (fresh (rows_of r new0) (rows_of r old))

(** val snapshot_texts : rel -> db -> string list **)

let snapshot_texts r st =
  map (fun f -> encode (add_name r) (snd f)) (rows_of r st)

(** val sync_texts : rel -> db -> db -> string list **)

let sync_texts r old new0 =
  app (map (fun f -> encode (del_name r) (snd f)) (removed r old new0))
    (map (fun f -> encode (add_name r) (snd f)) (added r old new0))

(** val vals_in : value list -> value list list -> bool **)

let vals_in vs rho =
  existsb (vals_eqb vs) rho

(** val apply_text :
    rel -> ty list -> value list list -> string -> value list list **)

let apply_text r ts rho t0 =
  match decode (((add_name r), ts) :: (((del_name r), ts) :: [])) t0 with
  | Some p ->
    let (n0, vs) = p in
    if (fun (a : string) b -> a == b || String.equal a b) n0 (add_name r)
    then if vals_in vs rho then rho else vs :: rho
    else filter (fun w -> negb (vals_eqb w vs)) rho
  | None -> rho

(** val wire_ok : rel -> ty list -> bool **)

let wire_ok r ts =
  (&&) ((&&) (forallb wire_ty ts) (name_ok (add_name r)))
    (name_ok (del_name r))

(** val scope_vals : rel -> Big_int_Z.big_int -> db -> value list **)

let scope_vals v c st =
  flat_map (fun f ->
    let (v', y) = f in
    (match y with
     | [] -> []
     | y0 :: l0 ->
       (match y0 with
        | VInt c' ->
          (match l0 with
           | [] -> []
           | x :: l1 ->
             (match l1 with
              | [] ->
                if (&&)
                     ((fun (a : string) b -> a == b || String.equal a b) v' v)
                     (Z.eqb c' c)
                then x :: []
                else []
              | _ :: _ -> []))
        | _ -> [])))
    st

(** val sees_in : value list -> int -> value list -> bool **)

let sees_in xs i vs =
  match nth_error vs i with
  | Some x -> existsb (value_eqb x) xs
  | None -> false

(** val scoped : rel -> rel -> int -> Big_int_Z.big_int -> db -> db **)

let scoped r v i c st =
  let xs = scope_vals v c st in
  filter (fun f -> sees_in xs i (snd f)) (rows_of r st)

(** val same_vals : value list -> value list -> bool **)

let same_vals xs ys =
  (&&) (forallb (fun x -> existsb (value_eqb x) ys) xs)
    (forallb (fun y -> existsb (value_eqb y) xs) ys)

(** val view_rows : int -> value list -> db -> db **)

let view_rows i xs d =
  filter (fun f -> sees_in xs i (snd f)) d

(** val rel_prep : rel -> db -> db -> ((db * db) * db) * db **)

let rel_prep r old new0 =
  ((((rows_of r old), (rows_of r new0)), (removed r old new0)),
    (added r old new0))

(** val conn_scope :
    rel -> Big_int_Z.big_int -> db -> db -> (value list * value list) * bool **)

let conn_scope v c vo vn =
  let xo = scope_vals v c vo in
  let xn = scope_vals v c vn in ((xo, xn), (same_vals xo xn))

(** val conn_sync :
    rel -> int -> ((value list * value list) * bool) ->
    (((db * db) * db) * db) -> string list **)

let conn_sync r i sc prep0 =
  let (p, same) = sc in
  let (xo, xn) = p in
  let (p0, add0) = prep0 in
  let (p1, rem) = p0 in
  let (ro, rn) = p1 in
  if same
  then (match rem with
        | [] ->
          (match add0 with
           | [] -> []
           | _ :: _ ->
             app
               (map (fun f -> encode (del_name r) (snd f))
                 (view_rows i xn rem))
               (map (fun f -> encode (add_name r) (snd f))
                 (view_rows i xn add0)))
        | _ :: _ ->
          app
            (map (fun f -> encode (del_name r) (snd f)) (view_rows i xn rem))
            (map (fun f -> encode (add_name r) (snd f)) (view_rows i xn add0)))
  else sync_texts r (view_rows i xo ro) (view_rows i xn rn)

(** val import_rule : rel -> rel -> string list -> rule **)

let import_rule imp r xs =
  mkRule imp (map (fun x -> EVar x) xs) Now ((LPos (r,
    (map (fun x -> PVar x) xs))) :: [])

(** val next_wf : reldecl list -> (rel * prop) -> bool **)

let next_wf d rp =
  match find_decl d (fst rp) with
  | Some d0 ->
    (&&)
      ((&&) (role_eqb d0.rrole State)
        ((=) (length (snd rp).pvars0) (length d0.rcols)))
      (pf_wf d (combine (snd rp).pvars0 d0.rcols) (snd rp).pbody)
  | None -> false

(** val next_ok : prog -> props -> props -> bool **)

let next_ok p i n0 =
  (&&) (forallb (next_wf p.decls) n0)
    (forallb (fun r ->
      match check_body p.decls [] r.body with
      | Some g ->
        forallb (fun pr ->
          match prove_prop p.decls i r g pr with
          | Some _ -> false
          | None -> true) (props_of n0 r.head)
      | None -> false) p.next_rules)

type query = rel * tm option list

(** val hor : lit list -> hf -> hf **)

let rec hor ls last0 =
  match ls with
  | [] -> last0
  | l0 :: ls' -> HO ((HL l0), (hor ls' last0))

(** val hand : lit list -> hf **)

let rec hand = function
| [] -> HT
| l0 :: ls' -> HA ((HL l0), (hand ls'))

(** val implied : (tm * tm) list -> hf -> hf **)

let implied eqs concl =
  hor (map (fun ab -> LFalse (TBin (OEq, (fst ab), (snd ab)))) eqs) concl

(** val nmap : (string -> atom) -> tmap **)

let nmap mkv x =
  Some (TA (mkv x))

(** val pat_eqs_n : (string -> atom) -> int -> int -> pat list -> hf list **)

let rec pat_eqs_n mkv j i = function
| [] -> []
| p :: ps' ->
  (match p with
   | PVar x ->
     (HL (LTrue (TBin (OEq, (TA (mkv x)), (TA (AF (j,
       i))))))) :: (pat_eqs_n mkv j (Stdlib.Int.succ i) ps')
   | PWild -> pat_eqs_n mkv j (Stdlib.Int.succ i) ps'
   | PConst c ->
     (HL (LTrue (TBin (OEq, (TC c), (TA (AF (j,
       i))))))) :: (pat_eqs_n mkv j (Stdlib.Int.succ i) ps'))

(** val inst_hyps_n :
    (string -> atom) -> props -> int -> rel -> pat list -> hf list **)

let inst_hyps_n mkv i j r ps =
  app (pat_eqs_n mkv j 0 ps)
    (map (fun pr -> pf_hyp (col_map (fun x -> AF (j, x)) pr.pvars0) pr.pbody)
      (props_of i r))

(** val body_hyps_n :
    (string -> atom) -> props -> int -> literal list -> hf list **)

let rec body_hyps_n mkv i j = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     app (inst_hyps_n mkv i j r ps)
       (body_hyps_n mkv i (Stdlib.Int.succ j) ls')
   | LBind (x, e) ->
     (match tr (nmap mkv) e with
      | Some t0 ->
        (HL (LTrue (TBin (OEq, (TA (mkv x)),
          t0)))) :: (body_hyps_n mkv i j ls')
      | None -> body_hyps_n mkv i j ls')
   | LGuard e -> (guard_hf (nmap mkv) e) :: (body_hyps_n mkv i j ls')
   | _ -> body_hyps_n mkv i j ls')

(** val head_eqs_n :
    (string -> atom) -> (int -> atom) -> int -> expr list -> hf list **)

let rec head_eqs_n mkv mkh i = function
| [] -> []
| e :: es' ->
  (match tr (nmap mkv) e with
   | Some t0 ->
     (HL (LTrue (TBin (OEq, (TA (mkh i)),
       t0)))) :: (head_eqs_n mkv mkh (Stdlib.Int.succ i) es')
   | None -> head_eqs_n mkv mkh (Stdlib.Int.succ i) es')

(** val pat_arg : (string -> atom) -> pat -> tm option **)

let pat_arg mkv = function
| PVar x -> Some (TA (mkv x))
| PWild -> None
| PConst c -> Some (TC c)

(** val neg_queries : (string -> atom) -> literal list -> query list **)

let rec neg_queries mkv = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LNeg (r, ps) -> (r, (map (pat_arg mkv) ps)) :: (neg_queries mkv ls')
   | _ -> neg_queries mkv ls')

(** val numbered_from : 'a1 list -> (int * 'a1) list **)

let numbered_from l0 =
  combine (seq 0 (length l0)) l0

(** val pairs_of0 : 'a1 list -> ('a1 * 'a1) list **)

let rec pairs_of0 = function
| [] -> []
| x :: l' -> app (map (fun y -> (x, y)) l') (pairs_of0 l')

(** val known_keys : (rel * int list) list -> rel -> int list list **)

let known_keys k r =
  map snd
    (filter (fun k0 ->
      (fun (a : string) b -> a == b || String.equal a b) (fst k0) r) k)

(** val col_pair : int -> int -> int -> tm * tm **)

let col_pair a b i =
  ((TA (AF (a, i))), (TA (AF (b, i))))

(** val key_hyps :
    (rel * int list) list -> (rel * pat list) list -> hf list **)

let key_hyps k all =
  flat_map (fun ab ->
    let (y, y0) = ab in
    let (a, y1) = y in
    let (ra, psa) = y1 in
    let (b, y2) = y0 in
    let (rb, psb) = y2 in
    if (&&) ((fun (a : string) b -> a == b || String.equal a b) ra rb)
         ((=) (length psa) (length psb))
    then map (fun ks ->
           implied (map (col_pair a b) ks)
             (hand
               (map (fun i -> LTrue (TBin (OEq, (TA (AF (a, i))), (TA (AF (b,
                 i)))))) (seq 0 (length psa)))))
           (known_keys k ra)
    else []) (pairs_of0 (numbered_from all))

(** val query_eqs : int -> tm option list -> (tm * tm) list **)

let query_eqs j args =
  flat_map (fun ia ->
    match snd ia with
    | Some t0 -> (t0, (TA (AF (j, (fst ia))))) :: []
    | None -> []) (numbered_from args)

(** val inst_query_hyps : (rel * pat list) list -> query list -> hf list **)

let inst_query_hyps all qs =
  flat_map (fun jr ->
    let (j, y) = jr in
    let (r, ps) = y in
    flat_map (fun kq ->
      let (k, y0) = kq in
      let (qr, args) = y0 in
      if (&&) ((fun (a : string) b -> a == b || String.equal a b) qr r)
           ((=) (length args) (length ps))
      then (implied (query_eqs j args) (HL (LTrue (TA (AE k))))) :: []
      else []) (numbered_from qs))
    (numbered_from all)

(** val cover_eqs :
    tm option list -> tm option list -> (tm * tm) list option **)

let rec cover_eqs args args' =
  match args with
  | [] -> (match args' with
           | [] -> Some []
           | _ :: _ -> None)
  | a :: r ->
    (match args' with
     | [] -> None
     | a' :: r' ->
       (match cover_eqs r r' with
        | Some eqs ->
          (match a with
           | Some t0 ->
             (match a' with
              | Some t' -> Some ((t0, t') :: eqs)
              | None -> Some eqs)
           | None -> (match a' with
                      | Some _ -> None
                      | None -> Some eqs))
        | None -> None))

(** val cover_hyps : query list -> hf list **)

let cover_hyps qs =
  flat_map (fun kk ->
    let (y, y0) = kk in
    let (k, y1) = y in
    let (r, args) = y1 in
    let (k', y2) = y0 in
    let (r', args') = y2 in
    if (fun (a : string) b -> a == b || String.equal a b) r r'
    then app
           (match cover_eqs args args' with
            | Some eqs ->
              (HO ((HL (LFalse (TA (AE k)))),
                (implied eqs (HL (LTrue (TA (AE k'))))))) :: []
            | None -> [])
           (match cover_eqs args' args with
            | Some eqs ->
              (HO ((HL (LFalse (TA (AE k')))),
                (implied eqs (HL (LTrue (TA (AE k))))))) :: []
            | None -> [])
    else []) (pairs_of0 (numbered_from qs))

(** val first_vars : pat list -> (string * int) list **)

let first_vars ps =
  flat_map (fun ip ->
    match snd ip with
    | PVar x -> (x, (fst ip)) :: []
    | _ -> []) (numbered_from ps)

(** val fv_map : int -> (string * int) list -> tmap **)

let fv_map j fvs0 x =
  match lookup fvs0 x with
  | Some i -> Some (TA (AF (j, i)))
  | None -> None

(** val match_conds :
    int -> int -> (string * int) list -> pat list -> (tm * tm) list **)

let rec match_conds j i fvs0 = function
| [] -> []
| p :: ps' ->
  (match p with
   | PVar x ->
     (match lookup fvs0 x with
      | Some i0 ->
        if (=) i0 i
        then match_conds j (Stdlib.Int.succ i) fvs0 ps'
        else ((TA (AF (j, i0))), (TA (AF (j,
               i)))) :: (match_conds j (Stdlib.Int.succ i) fvs0 ps')
      | None -> match_conds j (Stdlib.Int.succ i) fvs0 ps')
   | PWild -> match_conds j (Stdlib.Int.succ i) fvs0 ps'
   | PConst c ->
     ((TC c), (TA (AF (j,
       i)))) :: (match_conds j (Stdlib.Int.succ i) fvs0 ps'))

(** val head_q : tmap -> expr -> tm option option **)

let head_q m = function
| EVar x -> (match m x with
             | Some t0 -> Some (Some t0)
             | None -> None)
| EConst (v, _) -> Some (Some (TC v))
| _ -> None

(** val all_some : 'a1 option list -> 'a1 list option **)

let rec all_some = function
| [] -> Some []
| o :: l' ->
  (match o with
   | Some x -> (match all_some l' with
                | Some r -> Some (x :: r)
                | None -> None)
   | None -> None)

(** val guards_of : literal list -> expr list option **)

let rec guards_of = function
| [] -> Some []
| l0 :: ls' ->
  (match l0 with
   | LGuard e ->
     (match guards_of ls' with
      | Some es -> Some (e :: es)
      | None -> None)
   | _ -> None)

(** val closure_of : rule -> ((rel * pat list) * expr list) option **)

let closure_of rq =
  match rq.ragg with
  | Some _ -> None
  | None ->
    (match rq.body with
     | [] -> None
     | l0 :: rest ->
       (match l0 with
        | LPos (s, ps) ->
          (match guards_of rest with
           | Some gs -> Some ((s, ps), gs)
           | None -> None)
        | _ -> None))

(** val closure_entry :
    int -> rel -> pat list -> rule -> ((query * (tm * tm) list) * tm list)
    option **)

let closure_entry j r ps0 rq =
  match closure_of rq with
  | Some p ->
    let (p0, gs) = p in
    let (s, ps) = p0 in
    if (&&) ((fun (a : string) b -> a == b || String.equal a b) s r)
         ((=) (length ps) (length ps0))
    then let fvs0 = first_vars ps in
         let m = fv_map j fvs0 in
         (match all_some (map (head_q m) rq.head_args) with
          | Some args ->
            (match all_some (map (tr m) gs) with
             | Some ts ->
               Some (((rq.head, args), (match_conds j 0 fvs0 ps)), ts)
             | None -> None)
          | None -> None)
    else None
  | None -> None

(** val closures :
    rule list -> (rel * pat list) list -> ((query * (tm * tm) list) * tm
    list) list **)

let closures defs all =
  flat_map (fun jr ->
    let (j, y) = jr in
    let (r, ps) = y in
    flat_map (fun rq ->
      match closure_entry j r ps rq with
      | Some e -> e :: []
      | None -> []) defs)
    (numbered_from all)

(** val closure_hyps :
    int -> ((query * (tm * tm) list) * tm list) list -> hf list **)

let closure_hyps off cl =
  map (fun ke ->
    let (k, y) = ke in
    let (y0, ts) = y in
    let (_, eqs) = y0 in
    implied eqs
      (hor (map (fun x -> LFalse x) ts) (HL (LTrue (TA (AE (add off k)))))))
    (numbered_from cl)

(** val pair_aenv :
    reldecl list -> ctx -> ctx -> (rel * pat list) list -> rel -> int -> aenv **)

let pair_aenv d g1 g2 all h h2 = function
| AV x -> lookup g1 x
| AF (j, i) ->
  if (=) j h2
  then (match cols d h with
        | Some ts -> nth_error ts i
        | None -> None)
  else (match nth_error all j with
        | Some p ->
          let (r, _) = p in
          (match cols d r with
           | Some ts -> nth_error ts i
           | None -> None)
        | None -> None)
| AH i -> (match cols d h with
           | Some ts -> nth_error ts i
           | None -> None)
| AW x -> lookup g2 x
| AE _ -> None

(** val unop_eq_dec0 : unop -> unop -> bool **)

let unop_eq_dec0 a b =
  match a with
  | ONot -> (match b with
             | ONot -> true
             | _ -> false)
  | ONeg -> (match b with
             | ONeg -> true
             | _ -> false)
  | OStrLen -> (match b with
                | OStrLen -> true
                | _ -> false)
  | OShow -> (match b with
              | OShow -> true
              | _ -> false)
  | OEscape -> (match b with
                | OEscape -> true
                | _ -> false)
  | OJoin -> (match b with
              | OJoin -> true
              | _ -> false)
  | OParseInt -> (match b with
                  | OParseInt -> true
                  | _ -> false)
  | OChars -> (match b with
               | OChars -> true
               | _ -> false)
  | OLower -> (match b with
               | OLower -> true
               | _ -> false)
  | OUpper -> (match b with
               | OUpper -> true
               | _ -> false)
  | OCharLen -> (match b with
                 | OCharLen -> true
                 | _ -> false)
  | OFromByte -> (match b with
                  | OFromByte -> true
                  | _ -> false)
  | ORev -> (match b with
             | ORev -> true
             | _ -> false)

(** val binop_eq_dec0 : binop -> binop -> bool **)

let binop_eq_dec0 a b =
  match a with
  | OAdd -> (match b with
             | OAdd -> true
             | _ -> false)
  | OSub -> (match b with
             | OSub -> true
             | _ -> false)
  | OMul -> (match b with
             | OMul -> true
             | _ -> false)
  | ODiv -> (match b with
             | ODiv -> true
             | _ -> false)
  | OMod -> (match b with
             | OMod -> true
             | _ -> false)
  | OLt -> (match b with
            | OLt -> true
            | _ -> false)
  | OLe -> (match b with
            | OLe -> true
            | _ -> false)
  | OEq -> (match b with
            | OEq -> true
            | _ -> false)
  | OAnd -> (match b with
             | OAnd -> true
             | _ -> false)
  | OOr -> (match b with
            | OOr -> true
            | _ -> false)
  | OConcat -> (match b with
                | OConcat -> true
                | _ -> false)
  | OPrefix -> (match b with
                | OPrefix -> true
                | _ -> false)
  | OSlice -> (match b with
               | OSlice -> true
               | _ -> false)
  | OByte -> (match b with
              | OByte -> true
              | _ -> false)
  | OFind -> (match b with
              | OFind -> true
              | _ -> false)
  | OSplit -> (match b with
               | OSplit -> true
               | _ -> false)
  | ORepeat -> (match b with
                | ORepeat -> true
                | _ -> false)
  | OSliceChars -> (match b with
                    | OSliceChars -> true
                    | _ -> false)

(** val expr_eq_dec : expr -> expr -> bool **)

let rec expr_eq_dec e x =
  match e with
  | EVar x0 -> (match x with
                | EVar x1 -> String.equal x0 x1
                | _ -> false)
  | EConst (v, t0) ->
    (match x with
     | EConst (v0, t1) -> if value_eq_dec v v0 then ty_eq_dec t0 t1 else false
     | _ -> false)
  | EUn (o, a) ->
    (match x with
     | EUn (o0, a0) -> if unop_eq_dec0 o o0 then expr_eq_dec a a0 else false
     | _ -> false)
  | EBin (o, a, b) ->
    (match x with
     | EBin (o0, a0, b0) ->
       if binop_eq_dec0 o o0
       then if expr_eq_dec a a0 then expr_eq_dec b b0 else false
       else false
     | _ -> false)
  | EPair (a, b) ->
    (match x with
     | EPair (a0, b0) -> if expr_eq_dec a a0 then expr_eq_dec b b0 else false
     | _ -> false)
  | EFst a -> (match x with
               | EFst a0 -> expr_eq_dec a a0
               | _ -> false)
  | ESnd a -> (match x with
               | ESnd a0 -> expr_eq_dec a a0
               | _ -> false)
  | EInl (tr0, a) ->
    (match x with
     | EInl (tr1, a0) -> if ty_eq_dec tr0 tr1 then expr_eq_dec a a0 else false
     | _ -> false)
  | EInr (tl0, a) ->
    (match x with
     | EInr (tl1, a0) -> if ty_eq_dec tl0 tl1 then expr_eq_dec a a0 else false
     | _ -> false)
  | ECase (a, x0, l0, y, r) ->
    (match x with
     | ECase (a0, x1, l1, y0, r0) ->
       if expr_eq_dec a a0
       then if String.equal x0 x1
            then if expr_eq_dec l0 l1
                 then if String.equal y y0 then expr_eq_dec r r0 else false
                 else false
            else false
       else false
     | _ -> false)
  | EIf (c, a, b) ->
    (match x with
     | EIf (c0, a0, b0) ->
       if expr_eq_dec c c0
       then if expr_eq_dec a a0 then expr_eq_dec b b0 else false
       else false
     | _ -> false)
  | ELet (x0, a, b) ->
    (match x with
     | ELet (x1, a0, b0) ->
       if String.equal x0 x1
       then if expr_eq_dec a a0 then expr_eq_dec b b0 else false
       else false
     | _ -> false)
  | ENil t0 -> (match x with
                | ENil t1 -> ty_eq_dec t0 t1
                | _ -> false)
  | ECons (h, tl0) ->
    (match x with
     | ECons (h0, tl1) ->
       if expr_eq_dec h h0 then expr_eq_dec tl0 tl1 else false
     | _ -> false)
  | EFold (l0, i, x0, acc, b) ->
    (match x with
     | EFold (l1, i0, x1, acc0, b0) ->
       if expr_eq_dec l0 l1
       then if expr_eq_dec i i0
            then if String.equal x0 x1
                 then if String.equal acc acc0
                      then expr_eq_dec b b0
                      else false
                 else false
            else false
       else false
     | _ -> false)

(** val expr_vars : expr -> string list **)

let rec expr_vars = function
| EVar x -> x :: []
| EUn (_, a) -> expr_vars a
| EBin (_, a, b) -> app (expr_vars a) (expr_vars b)
| EPair (a, b) -> app (expr_vars a) (expr_vars b)
| EFst a -> expr_vars a
| ESnd a -> expr_vars a
| EInl (_, a) -> expr_vars a
| EInr (_, a) -> expr_vars a
| ECase (a, x, l0, y, r) ->
  app (expr_vars a) (x :: (app (expr_vars l0) (y :: (expr_vars r))))
| EIf (c, a, b) -> app (expr_vars c) (app (expr_vars a) (expr_vars b))
| ELet (x, a, b) -> x :: (app (expr_vars a) (expr_vars b))
| ECons (a, b) -> app (expr_vars a) (expr_vars b)
| EFold (l0, i, x, acc, b) ->
  app (expr_vars l0) (app (expr_vars i) (x :: (acc :: (expr_vars b))))
| _ -> []

(** val restrict : ctx -> expr -> ctx **)

let restrict g e =
  filter (fun xt ->
    existsb ((fun (a : string) b -> a == b || String.equal a b) (fst xt))
      (expr_vars e))
    g

(** val same_col_hyps : ctx -> ctx -> rule -> rule -> int -> hf list **)

let same_col_hyps g1 g2 r1 r2 h2 =
  flat_map (fun ie ->
    let (i, y) = ie in
    let (e1, e2) = y in
    if expr_eq_dec e1 e2
    then if forallb (fun xt ->
              match lookup g2 (fst xt) with
              | Some t0 -> ty_eqb t0 (snd xt)
              | None -> false) (restrict g1 e1)
         then (match typeof (restrict g1 e1) e1 with
               | Some _ ->
                 (implied
                   (map (fun xt -> ((TA (AV (fst xt))), (TA (AW (fst xt)))))
                     (restrict g1 e1))
                   (HL (LTrue (TBin (OEq, (TA (AH i)), (TA (AF (h2, i)))))))) :: []
               | None -> [])
         else []
    else []) (numbered_from (combine r1.head_args r2.head_args))

(** val binds : literal list -> (string * expr) list **)

let binds ls =
  flat_map (fun l0 -> match l0 with
                      | LBind (x, e) -> (x, e) :: []
                      | _ -> []) ls

(** val same_bind_hyps : ctx -> ctx -> rule -> rule -> hf list **)

let same_bind_hyps g1 g2 r1 r2 =
  flat_map (fun xe1 ->
    flat_map (fun xe2 ->
      if expr_eq_dec (snd xe1) (snd xe2)
      then if forallb (fun xt ->
                match lookup g2 (fst xt) with
                | Some t0 -> ty_eqb t0 (snd xt)
                | None -> false) (restrict g1 (snd xe1))
           then (match typeof (restrict g1 (snd xe1)) (snd xe1) with
                 | Some _ ->
                   (implied
                     (map (fun xt -> ((TA (AV (fst xt))), (TA (AW
                       (fst xt))))) (restrict g1 (snd xe1)))
                     (HL (LTrue (TBin (OEq, (TA (AV (fst xe1))), (TA (AW
                     (fst xe2)))))))) :: []
                 | None -> [])
           else []
      else []) (binds r2.body))
    (binds r1.body)

(** val enum_step : string -> string -> expr **)

let enum_step x a =
  EPair ((EBin (OSub, (EFst (EVar a)), (EConst ((VInt
    Big_int_Z.unit_big_int), TInt)))), (ECons ((EPair ((EFst (EVar a)), (EVar
    x))), (ESnd (EVar a)))))

(** val enum_shape : expr -> bool **)

let rec enum_shape = function
| ESnd a0 ->
  (match a0 with
   | EFold (_, i, x, a, b) ->
     (match i with
      | EPair (_, b0) ->
        (match b0 with
         | ENil _ ->
           (&&)
             (negb ((fun (a : string) b -> a == b || String.equal a b) x a))
             (if expr_eq_dec b (enum_step x a) then true else false)
         | _ -> false)
      | _ -> false)
   | _ -> false)
| ELet (_, _, b) -> enum_shape b
| _ -> false

(** val path_of : string -> expr -> bool list option **)

let rec path_of el = function
| EVar y ->
  if (fun (a : string) b -> a == b || String.equal a b) y el
  then Some []
  else None
| EFst a -> option_map (fun x -> true :: x) (path_of el a)
| ESnd a -> option_map (fun x -> false :: x) (path_of el a)
| _ -> None

(** val ins1 : literal list -> (string * expr) list **)

let ins1 ls =
  flat_map (fun l0 -> match l0 with
                      | LIn (x, e) -> (x, e) :: []
                      | _ -> []) ls

(** val vars_eq : ctx -> expr -> (tm * tm) list **)

let vars_eq g1 e =
  map (fun xt -> ((TA (AV (fst xt))), (TA (AW (fst xt))))) (restrict g1 e)

(** val reads_same : ctx -> ctx -> expr -> bool **)

let reads_same g1 g2 e =
  (&&)
    (forallb (fun xt ->
      match lookup g2 (fst xt) with
      | Some t0 -> ty_eqb t0 (snd xt)
      | None -> false) (restrict g1 e))
    (match typeof (restrict g1 e) e with
     | Some _ -> true
     | None -> false)

(** val at_eq : string -> string -> hf **)

let at_eq y1 y2 =
  HL (LTrue (TBin (OEq, (TA (AV y1)), (TA (AW y2)))))

(** val same_pos_hyps : ctx -> ctx -> rule -> rule -> hf list **)

let same_pos_hyps g1 g2 r1 r2 =
  let b1 = binds r1.body in
  let b2 = binds r2.body in
  flat_map (fun xe1 ->
    flat_map (fun xe2 ->
      let (el1, e) = xe1 in
      let (el2, e2) = xe2 in
      if expr_eq_dec e e2
      then if (&&) (enum_shape e) (reads_same g1 g2 e)
           then flat_map (fun kb1 ->
                  flat_map (fun kb2 ->
                    if expr_eq_dec (snd kb1) (EFst (EVar el1))
                    then if expr_eq_dec (snd kb2) (EFst (EVar el2))
                         then let pre0 =
                                app (vars_eq g1 e) (((TA (AV (fst kb1))), (TA
                                  (AW (fst kb2)))) :: [])
                              in
                              (implied pre0 (at_eq el1 el2)) :: (flat_map
                                                                  (fun yb1 ->
                                                                  flat_map
                                                                    (fun yb2 ->
                                                                    match 
                                                                    path_of
                                                                    el1
                                                                    (snd yb1) with
                                                                    | Some p1 ->
                                                                    (match 
                                                                    path_of
                                                                    el2
                                                                    (snd yb2) with
                                                                    | Some p2 ->
                                                                    if 
                                                                    list_eq_dec
                                                                    bool_dec
                                                                    p1 p2
                                                                    then 
                                                                    if 
                                                                    list_eq_dec
                                                                    bool_dec
                                                                    p1
                                                                    (true :: [])
                                                                    then []
                                                                    else 
                                                                    (implied
                                                                    pre0
                                                                    (at_eq
                                                                    (fst yb1)
                                                                    (fst yb2))) :: []
                                                                    else []
                                                                    | None ->
                                                                    [])
                                                                    | None ->
                                                                    []) b2)
                                                                  b1)
                         else []
                    else []) b2)
                  b1
           else []
      else []) (ins1 r2.body))
    (ins1 r1.body)

(** val key_pair0 :
    reldecl list -> props -> (rel * int list) list -> rule list -> int list
    -> rule -> rule -> lit list option **)

let key_pair0 d i k defs ks r1 r2 =
  match check_body d [] r1.body with
  | Some g1 ->
    (match check_body d [] r2.body with
     | Some g2 ->
       (match cols d r1.head with
        | Some ts ->
          let n1 = length (insts r1.body) in
          let all = app (insts r1.body) (insts r2.body) in
          let h2 = length all in
          let negs =
            app (neg_queries (fun x -> AV x) r1.body)
              (neg_queries (fun x -> AW x) r2.body)
          in
          let cl = closures defs all in
          let qs = app negs (map (fun e -> fst (fst e)) cl) in
          refute (Ol_budget.fuel ()) (pair_aenv d g1 g2 all r1.head h2) []
            (app
              (app (body_hyps_n (fun x -> AV x) i 0 r1.body)
                (app (body_hyps_n (fun x -> AW x) i n1 r2.body)
                  (app
                    (head_eqs_n (fun x -> AV x) (fun x -> AH x) 0
                      r1.head_args)
                    (app
                      (head_eqs_n (fun x -> AW x) (fun x -> AF (h2, x)) 0
                        r2.head_args)
                      (app
                        (map (fun i0 -> HL (LTrue (TBin (OEq, (TA (AH i0)),
                          (TA (AF (h2, i0))))))) ks)
                        (app (key_hyps k all)
                          (app
                            (map (fun k0 -> HL (LFalse (TA (AE k0))))
                              (seq 0 (length negs)))
                            (app (inst_query_hyps all qs)
                              (app (cover_hyps qs)
                                (app (closure_hyps (length negs) cl)
                                  (app (same_col_hyps g1 g2 r1 r2 h2)
                                    (app (same_bind_hyps g1 g2 r1 r2)
                                      (same_pos_hyps g1 g2 r1 r2)))))))))))))
              ((hor
                 (map (fun i0 -> LFalse (TBin (OEq, (TA (AH i0)), (TA (AF
                   (h2, i0)))))) (seq 0 (length ts)))
                 HF) :: []))
        | None -> Some [])
     | None -> Some [])
  | None -> Some []

(** val neg_rels : literal list -> rel list **)

let neg_rels ls =
  flat_map (fun l0 -> match l0 with
                      | LNeg (r, _) -> r :: []
                      | _ -> []) ls

(** val closure_rules :
    literal list -> literal list -> rule list -> rule list **)

let closure_rules b1 b2 defs =
  filter (fun rq ->
    existsb ((fun (a : string) b -> a == b || String.equal a b) rq.head)
      (app (neg_rels b1) (neg_rels b2)))
    defs

(** val key_pair :
    reldecl list -> props -> (rel * int list) list -> rule list -> int list
    -> rule -> rule -> lit list option **)

let key_pair d i k defs ks r1 r2 =
  key_pair0 d i k (closure_rules r1.body r2.body defs) ks r1 r2

(** val head_const : rule -> int -> value option **)

let head_const r i =
  match nth_error r.head_args i with
  | Some e -> (match e with
               | EConst (v, _) -> Some v
               | _ -> None)
  | None -> None

(** val const_clash : int list -> rule -> rule -> bool **)

let const_clash ks r1 r2 =
  existsb (fun i ->
    match head_const r1 i with
    | Some a ->
      (match head_const r2 i with
       | Some b -> negb (value_eqb a b)
       | None -> false)
    | None -> false) ks

(** val tri_ok : (rule -> rule -> bool) -> rule list -> bool **)

let rec tri_ok f = function
| [] -> true
| r :: rest -> (&&) ((&&) (f r r) (forallb (f r) rest)) (tri_ok f rest)

(** val key_pair_ok :
    reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
    list -> rule -> rule -> bool **)

let key_pair_ok d i k defs r ks r1 r2 =
  (||)
    (negb
      ((&&) ((fun (a : string) b -> a == b || String.equal a b) r1.head r)
        ((fun (a : string) b -> a == b || String.equal a b) r2.head r)))
    ((&&)
      (match r1.ragg with
       | Some _ -> false
       | None -> (match r2.ragg with
                  | Some _ -> false
                  | None -> true))
      ((||) (const_clash ks r1 r2)
        (match key_pair d i k defs ks r1 r2 with
         | Some _ -> false
         | None -> true)))

(** val key_rules_pairs_ok :
    reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
    list -> rule list -> bool **)

let key_rules_pairs_ok d i k defs r ks rs =
  tri_ok (key_pair_ok d i k defs r ks) rs

(** val agg_key_ok : rel -> int list -> rule list -> bool **)

let agg_key_ok r ks rs =
  match filter (fun r0 ->
          (fun (a : string) b -> a == b || String.equal a b) r0.head r) rs with
  | [] -> false
  | ra :: l0 ->
    (match l0 with
     | [] ->
       (match ra.ragg with
        | Some _ ->
          forallb (fun i -> existsb ((=) i) ks) (seq 0 (length ra.head_args))
        | None -> false)
     | _ :: _ -> false)

(** val key_rules_ok :
    reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
    list -> rule list -> bool **)

let key_rules_ok d i k defs r ks rs =
  (||) (agg_key_ok r ks rs) (key_rules_pairs_ok d i k defs r ks rs)

(** val single_rels : rel list **)

let single_rels =
  "tick" :: ("request" :: ("boot" :: ("clock" :: ("ws_open" :: ("ws_msg" :: ("ws_close" :: []))))))

(** val pos_keys : (rel * int list) list **)

let pos_keys =
  ("segment", (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("ws_arg",
    (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("form", (0 :: ((Stdlib.Int.succ
    0) :: []))) :: (("header", (0 :: ((Stdlib.Int.succ
    0) :: []))) :: (("cookie", (0 :: ((Stdlib.Int.succ 0) :: []))) :: []))))

(** val platform_keys : schema -> (rel * int list) list **)

let platform_keys s =
  app
    (map (fun r -> (r, []))
      (app single_rels
        (filter (fun n0 -> negb (mem0 n0 platform_names))
          (app (map fst s.msgs)
            (app (map fst s.exts) (map (fun j -> fst (snd j)) s.jsons))))))
    (app pos_keys (("random", []) :: (("time", []) :: [])))

(** val upre : string **)

let upre =
  "!u!"

(** val pre_of : string -> string -> bool **)

let rec pre_of pre0 x =
  (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

    (fun _ -> true)
    (fun a pre' ->
    (* If this appears, you're using String internals. Please don't *)
 (fun f0 f1 s ->
    let l = String.length s in
    if l = 0 then f0 () else f1 (String.get s 0) (String.sub s 1 (l-1)))

      (fun _ -> false)
      (fun b x' -> (&&) ((=) a b) (pre_of pre' x'))
      x)
    pre0

(** val rn_expr : expr -> expr **)

let rec rn_expr = function
| EVar x -> EVar ((^) upre x)
| EUn (o, a) -> EUn (o, (rn_expr a))
| EBin (o, a, b) -> EBin (o, (rn_expr a), (rn_expr b))
| EPair (a, b) -> EPair ((rn_expr a), (rn_expr b))
| EFst a -> EFst (rn_expr a)
| ESnd a -> ESnd (rn_expr a)
| EInl (t0, a) -> EInl (t0, (rn_expr a))
| EInr (t0, a) -> EInr (t0, (rn_expr a))
| ECase (a, x, l0, y, r) ->
  ECase ((rn_expr a), ((^) upre x), (rn_expr l0), ((^) upre y), (rn_expr r))
| EIf (c, a, b) -> EIf ((rn_expr c), (rn_expr a), (rn_expr b))
| ELet (x, a, b) -> ELet (((^) upre x), (rn_expr a), (rn_expr b))
| ECons (h, t0) -> ECons ((rn_expr h), (rn_expr t0))
| EFold (l0, i, x, acc, b) ->
  EFold ((rn_expr l0), (rn_expr i), ((^) upre x), ((^) upre acc), (rn_expr b))
| x -> x

(** val rn_pat : pat -> pat **)

let rn_pat p = match p with
| PVar x -> PVar ((^) upre x)
| _ -> p

(** val rn_lit : literal -> literal **)

let rn_lit = function
| LPos (r, ps) -> LPos (r, (map rn_pat ps))
| LNeg (r, ps) -> LNeg (r, (map rn_pat ps))
| LBind (x, e) -> LBind (((^) upre x), (rn_expr e))
| LGuard e -> LGuard (rn_expr e)
| LIn (x, e) -> LIn (((^) upre x), (rn_expr e))

(** val names_ok : (string -> bool) -> expr -> bool **)

let rec names_ok ok = function
| EVar x -> ok x
| EUn (_, a) -> names_ok ok a
| EBin (_, a, b) -> (&&) (names_ok ok a) (names_ok ok b)
| EPair (a, b) -> (&&) (names_ok ok a) (names_ok ok b)
| EFst a -> names_ok ok a
| ESnd a -> names_ok ok a
| EInl (_, a) -> names_ok ok a
| EInr (_, a) -> names_ok ok a
| ECase (a, x, l0, y, r) ->
  (&&) ((&&) ((&&) ((&&) (names_ok ok a) (ok x)) (names_ok ok l0)) (ok y))
    (names_ok ok r)
| EIf (c, a, b) -> (&&) ((&&) (names_ok ok c) (names_ok ok a)) (names_ok ok b)
| ELet (x, a, b) -> (&&) ((&&) (ok x) (names_ok ok a)) (names_ok ok b)
| ECons (a, b) -> (&&) (names_ok ok a) (names_ok ok b)
| EFold (l0, i, x, acc, b) ->
  (&&) ((&&) ((&&) ((&&) (names_ok ok l0) (names_ok ok i)) (ok x)) (ok acc))
    (names_ok ok b)
| _ -> true

(** val pat_ok : (string -> bool) -> pat -> bool **)

let pat_ok ok = function
| PVar x -> ok x
| _ -> true

(** val lit_ok : (string -> bool) -> literal -> bool **)

let lit_ok ok = function
| LPos (_, ps) -> forallb (pat_ok ok) ps
| LNeg (_, ps) -> forallb (pat_ok ok) ps
| LBind (x, e) -> (&&) (ok x) (names_ok ok e)
| LGuard e -> names_ok ok e
| LIn (x, e) -> (&&) (ok x) (names_ok ok e)

(** val plain_name : string -> bool **)

let plain_name x =
  negb (pre_of upre x)

(** val lit_binds : literal -> string list **)

let lit_binds = function
| LPos (_, ps) ->
  flat_map (fun p -> match p with
                     | PVar x -> x :: []
                     | _ -> []) ps
| LBind (x, _) -> x :: []
| LIn (x, _) -> x :: []
| _ -> []

(** val head_eqs_lits :
    string list -> pat list -> expr list -> ty list -> literal list **)

let rec head_eqs_lits bound ps es ts =
  match ps with
  | [] -> []
  | p :: ps' ->
    (match es with
     | [] -> []
     | e :: es' ->
       let t0 = hd TUnit ts in
       (match p with
        | PVar x ->
          if existsb ((fun (a : string) b -> a == b || String.equal a b) x)
               bound
          then (LGuard (EBin (OEq, (EVar x),
                 (rn_expr e)))) :: (head_eqs_lits bound ps' es' (tl ts))
          else (LBind (x,
                 (rn_expr e))) :: (head_eqs_lits (x :: bound) ps' es' (tl ts))
        | PWild -> head_eqs_lits bound ps' es' (tl ts)
        | PConst c ->
          (LGuard (EBin (OEq, (EConst (c, t0)),
            (rn_expr e)))) :: (head_eqs_lits bound ps' es' (tl ts))))

(** val view_rules : rule list -> rel -> rule list **)

let view_rules defs v =
  filter (fun r ->
    (fun (a : string) b -> a == b || String.equal a b) r.head v) defs

(** val derived_rel : reldecl list -> rel -> bool **)

let derived_rel d v =
  match find_decl d v with
  | Some d0 ->
    (match d0.rrole with
     | Input -> false
     | State -> false
     | _ -> true)
  | None -> false

(** val read_through :
    reldecl list -> rule list -> rel -> rel -> pat list -> (rule list * ty
    list) option **)

let read_through d defs self v ps =
  if (fun (a : string) b -> a == b || String.equal a b) v self
  then None
  else (match cols d v with
        | Some ts ->
          let rvs = view_rules defs v in
          if (&&) (derived_rel d v)
               (forallb (fun rv ->
                 match rv.ragg with
                 | Some _ -> false
                 | None -> (=) (length ps) (length rv.head_args)) rvs)
          then Some (rvs, ts)
          else None
        | None -> None)

(** val unfold_body :
    reldecl list -> rule list -> rel -> string list -> literal list ->
    literal list list option **)

let rec unfold_body d defs self bound = function
| [] -> None
| l0 :: rest ->
  (match l0 with
   | LPos (v, ps) ->
     (match read_through d defs self v ps with
      | Some p ->
        let (rvs, ts) = p in
        Some
        (map (fun rv -> (LPos (v,
          ps)) :: (app (map rn_lit rv.body)
                    (app
                      (head_eqs_lits (app (lit_binds (LPos (v, ps))) bound)
                        ps rv.head_args ts)
                      rest)))
          rvs)
      | None ->
        option_map (map (fun x -> (LPos (v, ps)) :: x))
          (unfold_body d defs self (app (lit_binds (LPos (v, ps))) bound)
            rest))
   | _ ->
     option_map (map (fun x -> l0 :: x))
       (unfold_body d defs self (app (lit_binds l0) bound) rest))

(** val unfold_rules : reldecl list -> rule list -> rule -> rule list **)

let unfold_rules d defs r =
  match r.ragg with
  | Some _ -> r :: []
  | None ->
    if (&&) (forallb (lit_ok plain_name) r.body)
         (forallb (names_ok plain_name) r.head_args)
    then (match unfold_body d defs r.head [] r.body with
          | Some bs ->
            map (fun b -> { head = r.head; head_args = r.head_args; rwhen =
              r.rwhen; body = b; ragg = None }) bs
          | None -> r :: [])
    else r :: []

(** val role_of : reldecl list -> rel -> role option **)

let role_of d r =
  option_map (fun r0 -> r0.rrole) (find_decl d r)

(** val unfolded : prog -> rule list **)

let unfolded p =
  flat_map (unfold_rules p.decls (concat p.strata)) (concat p.strata)

(** val derived_keys_ok :
    prog -> props -> (rel * int list) list -> (rel * int list) list -> bool **)

let rec derived_keys_ok p i k0 = function
| [] -> true
| p0 :: rest ->
  let (r, ks) = p0 in
  (&&)
    ((&&)
      (match role_of p.decls r with
       | Some r0 -> (match r0 with
                     | Input -> false
                     | State -> false
                     | _ -> true)
       | None -> false)
      ((||)
        (key_rules_ok p.decls i k0 (concat p.strata) r ks (concat p.strata))
        (key_rules_ok p.decls i k0 (concat p.strata) r ks (unfolded p))))
    (derived_keys_ok p i (app k0 ((r, ks) :: [])) rest)

(** val state_keys_ok :
    prog -> props -> (rel * int list) list -> (rel * int list) list -> bool **)

let state_keys_ok p i k ks =
  forallb (fun rk ->
    (&&)
      (match role_of p.decls (fst rk) with
       | Some r -> (match r with
                    | State -> true
                    | _ -> false)
       | None -> false)
      (key_rules_ok p.decls i k (concat p.strata) (fst rk) (snd rk)
        p.next_rules))
    ks

(** val value_ty : value -> ty option **)

let value_ty = function
| VUnit -> Some TUnit
| VBool _ -> Some TBool
| VInt _ -> Some TInt
| VStr _ -> Some TStr
| _ -> None

(** val tdef : aenv -> tm -> ty option **)

let rec tdef g = function
| TA a -> g a
| TC v -> value_ty v
| TUn (o, a) -> (match tdef g a with
                 | Some ta -> unop_ty o ta
                 | None -> None)
| TBin (o, a, b) ->
  (match tdef g a with
   | Some ta ->
     (match tdef g b with
      | Some tb -> binop_ty o ta tb
      | None -> None)
   | None -> None)
| TIf (c, a, b) ->
  (match tdef g c with
   | Some t1 ->
     (match t1 with
      | TBool ->
        (match tdef g a with
         | Some ta ->
           (match tdef g b with
            | Some tb -> if ty_eqb ta tb then Some ta else None
            | None -> None)
         | None -> None)
      | _ -> None)
   | None -> None)

(** val args_eqb : tm option list -> tm option list -> bool **)

let rec args_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: a' ->
    (match b with
     | [] -> false
     | y :: b' ->
       (&&)
         (match x with
          | Some t0 -> (match y with
                        | Some u -> tm_eqb t0 u
                        | None -> false)
          | None -> (match y with
                     | Some _ -> false
                     | None -> true))
         (args_eqb a' b'))

(** val q_eqb : query -> query -> bool **)

let q_eqb q q' =
  (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst q) (fst q'))
    (args_eqb (snd q) (snd q'))

(** val qfind : query list -> query -> int -> int option **)

let rec qfind qs q i =
  match qs with
  | [] -> None
  | x :: r -> if q_eqb x q then Some i else qfind r q (Stdlib.Int.succ i)

(** val qadd : query list -> query -> int * query list **)

let qadd qs q =
  match qfind qs q 0 with
  | Some i -> (i, qs)
  | None -> ((length qs), (app qs (q :: [])))

(** val base_ty : ty -> bool **)

let base_ty = function
| TProd (_, _) -> false
| TSum (_, _) -> false
| TList _ -> false
| _ -> true

(** val pos_of : string -> pat list -> int -> int option **)

let rec pos_of y ps j =
  match ps with
  | [] -> None
  | p :: ps' ->
    (match p with
     | PVar x ->
       if (fun (a : string) b -> a == b || String.equal a b) x y
       then Some j
       else pos_of y ps' (Stdlib.Int.succ j)
     | _ -> pos_of y ps' (Stdlib.Int.succ j))

(** val wext : pat list -> int -> tmap -> tmap **)

let wext ps k w y =
  match w y with
  | Some t0 -> Some t0
  | None ->
    (match pos_of y ps 0 with
     | Some i -> Some (TA (AF ((Stdlib.Int.succ k), i)))
     | None -> None)

(** val mw : tmap -> tmap -> tmap **)

let mw m w y =
  match m y with
  | Some t0 -> Some t0
  | None -> w y

(** val src_split :
    rel -> literal list -> (pat list * literal list) option **)

let rec src_split src = function
| [] -> None
| l0 :: ls' ->
  (match l0 with
   | LPos (x, ps) ->
     if (fun (a : string) b -> a == b || String.equal a b) x src
     then Some (ps, ls')
     else (match src_split src ls' with
           | Some p ->
             let (ps0, rest) = p in Some (ps0, ((LPos (x, ps)) :: rest))
           | None -> None)
   | _ ->
     (match src_split src ls' with
      | Some p -> let (ps0, rest) = p in Some (ps0, (l0 :: rest))
      | None -> None))

(** val is_pos : literal -> bool **)

let is_pos = function
| LPos (_, _) -> true
| _ -> false

(** val pvar_count : string -> pat list -> int **)

let rec pvar_count y = function
| [] -> 0
| p :: ps' ->
  (match p with
   | PVar x ->
     add
       (if (fun (a : string) b -> a == b || String.equal a b) x y
        then Stdlib.Int.succ 0
        else 0)
       (pvar_count y ps')
   | _ -> pvar_count y ps')

(** val ex_arg : tmap -> pat list -> pat -> tm option option **)

let ex_arg m ps = function
| PVar y ->
  (match m y with
   | Some t0 -> Some (Some t0)
   | None ->
     if (=) (pvar_count y ps) (Stdlib.Int.succ 0) then Some None else None)
| PWild -> Some None
| PConst c -> Some (Some (TC c))

(** val neg_arg : tmap -> pat -> tm option option **)

let neg_arg m = function
| PVar y -> (match m y with
             | Some t0 -> Some (Some t0)
             | None -> None)
| PWild -> Some None
| PConst c -> Some (Some (TC c))

(** val pos_pats : literal list -> pat list **)

let rec pos_pats = function
| [] -> []
| l0 :: ls' ->
  (match l0 with
   | LPos (_, ps) -> app ps (pos_pats ls')
   | _ -> pos_pats ls')

(** val pos_first : literal list -> literal list **)

let pos_first ls =
  app (filter is_pos ls) (filter (fun l0 -> negb (is_pos l0)) ls)

(** val fire_rest :
    tmap -> tmap -> pat list -> literal list -> query list -> (tm
    list * query list) option **)

let rec fire_rest m w allps ls qs =
  match ls with
  | [] -> Some ([], qs)
  | l0 :: ls' ->
    (match l0 with
     | LPos (x, ps) ->
       (match all_some (map (ex_arg m allps) ps) with
        | Some args ->
          let (k, qs1) = qadd qs (x, args) in
          (match fire_rest m (wext ps k w) allps ls' qs1 with
           | Some p -> let (cs, qs2) = p in Some (((TA (AE k)) :: cs), qs2)
           | None -> None)
        | None -> None)
     | LNeg (x, ps) ->
       (match all_some (map (neg_arg m) ps) with
        | Some args ->
          let (k, qs1) = qadd qs (x, args) in
          (match fire_rest m w allps ls' qs1 with
           | Some p ->
             let (cs, qs2) = p in
             Some (((TUn (ONot, (TA (AE k)))) :: cs), qs2)
           | None -> None)
        | None -> None)
     | LGuard e ->
       (match tr (mw m w) e with
        | Some t0 ->
          (match fire_rest m w allps ls' qs with
           | Some p -> let (cs, qs2) = p in Some ((t0 :: cs), qs2)
           | None -> None)
        | None -> None)
     | _ -> None)

(** val fire_src :
    rel -> int -> expr -> literal list -> (((string * int) list * (tm * tm)
    list) * literal list) option **)

let fire_src src kr ek ls =
  match src_split src ls with
  | Some p ->
    let (ps0, rest) = p in
    Some (((first_vars ps0), (match_conds 0 0 (first_vars ps0) ps0)), rest)
  | None ->
    (match ek with
     | EVar x -> Some ((((x, kr) :: []), []), ls)
     | _ -> None)

(** val fire :
    rel -> int -> int -> rule -> query list -> (tm list * query list) option **)

let fire src kr ko ra qs =
  match ra.ragg with
  | Some _ -> None
  | None ->
    (match nth_error ra.head_args ko with
     | Some ek ->
       (match fire_src src kr ek ra.body with
        | Some p ->
          let (p0, rest) = p in
          let (fvs0, eqs) = p0 in
          (match fire_rest (fv_map 0 fvs0) (fun _ -> None)
                   (pos_pats (pos_first rest)) (pos_first rest) qs with
           | Some p1 ->
             let (cs, qs1) = p1 in
             (match tr (fv_map 0 fvs0) ek with
              | Some tk ->
                Some
                  ((app (map (fun ab -> TBin (OEq, (fst ab), (snd ab))) eqs)
                     (app cs ((TBin (OEq, tk, (TA (AF (0, kr))))) :: []))),
                  qs1)
              | None -> None)
           | None -> None)
        | None -> None)
     | None -> None)

(** val fires :
    rel -> int -> (rel * int) list -> rule list -> query list ->
    ((rule * int) * tm list) list * query list **)

let rec fires src kr targets rs qs =
  match rs with
  | [] -> ([], qs)
  | ra :: rs' ->
    (match find (fun t0 ->
             (fun (a : string) b -> a == b || String.equal a b) (fst t0)
               ra.head)
             targets with
     | Some p ->
       let (_, ko) = p in
       (match fire src kr ko ra qs with
        | Some p0 ->
          let (cs, qs1) = p0 in
          let (fs, qs2) = fires src kr targets rs' qs1 in
          ((((ra, ko), cs) :: fs), qs2)
        | None -> fires src kr targets rs' qs)
     | None -> fires src kr targets rs' qs)

(** val wit_ty : ty list option list -> int -> int -> ty option **)

let wit_ty qcs k i =
  match nth_error qcs k with
  | Some o ->
    (match o with
     | Some ts ->
       (match nth_error ts i with
        | Some t0 -> if base_ty t0 then Some t0 else None
        | None -> None)
     | None -> None)
  | None -> None

(** val ans_aenv : ty list -> ty list option list -> int -> aenv **)

let ans_aenv ts qcs n0 = function
| AF (j, i) ->
  ((fun fO fS n -> if n=0 then fO () else fS (n-1))
     (fun _ -> nth_error ts i)
     (fun k -> wit_ty qcs k i)
     j)
| AE k -> if Nat.ltb k n0 then Some TBool else None
| _ -> None

(** val gconds : aenv -> tm list -> gf **)

let gconds g cs =
  if forallb (fun c ->
       match tdef g c with
       | Some t0 -> (match t0 with
                     | TBool -> true
                     | _ -> false)
       | None -> false) cs
  then fold_right (fun c acc -> GA ((GL c), acc)) GT0 cs
  else GF

(** val answer_goal : aenv -> ((rule * int) * tm list) list -> gf **)

let answer_goal g fs =
  fold_right (fun f acc -> GO ((gconds g (snd f)), acc)) GF fs

(** val answer_ok :
    reldecl list -> props -> rel -> int -> (rel * int) list -> rule list ->
    bool **)

let answer_ok d i src kr targets defs =
  match cols d src with
  | Some ts ->
    (&&) (Nat.ltb kr (length ts))
      (let (fs, qs) = fires src kr targets defs [] in
       let g = ans_aenv ts (map (fun q -> cols d (fst q)) qs) (length qs) in
       (match refute (Ol_budget.fuel ()) g []
                (app
                  (app
                    (map (fun pr ->
                      pf_hyp (col_map (fun x -> AF (0, x)) pr.pvars0) pr.pbody)
                      (props_of i src))
                    (app
                      (inst_query_hyps ((src,
                        (map (fun _ -> PWild) ts)) :: []) qs)
                      (cover_hyps qs)))
                  ((neg_goal (answer_goal g fs)) :: [])) with
        | Some _ -> false
        | None -> true))
  | None -> false

(** val answer_case :
    reldecl list -> props -> rel -> int -> (rel * int) list -> rule list ->
    (lit list * query list) option **)

let answer_case d i src kr targets defs =
  match cols d src with
  | Some ts ->
    let (fs, qs) = fires src kr targets defs [] in
    let g = ans_aenv ts (map (fun q -> cols d (fst q)) qs) (length qs) in
    (match refute (Ol_budget.fuel ()) g []
             (app
               (app
                 (map (fun pr ->
                   pf_hyp (col_map (fun x -> AF (0, x)) pr.pvars0) pr.pbody)
                   (props_of i src))
                 (app
                   (inst_query_hyps ((src, (map (fun _ -> PWild) ts)) :: [])
                     qs)
                   (cover_hyps qs)))
               ((neg_goal (answer_goal g fs)) :: [])) with
     | Some lits -> Some (lits, qs)
     | None -> None)
  | None -> None

(** val answers_ok :
    prog -> props -> ((rel * int) * (rel * int) list) list -> bool **)

let answers_ok p i a =
  forallb (fun a0 ->
    let (y, targets) = a0 in
    let (src, kr) = y in answer_ok p.decls i src kr targets (concat p.strata))
    a

(** val lit_rels : literal list -> rel list **)

let lit_rels ls =
  flat_map (fun l0 ->
    match l0 with
    | LPos (r, _) -> r :: []
    | LNeg (r, _) -> r :: []
    | _ -> []) ls

(** val reads : literal list -> rel list **)

let reads ls =
  map fst (insts ls)

(** val memr : rel list -> rel -> bool **)

let memr s r =
  existsb ((fun (a : string) b -> a == b || String.equal a b) r) s

(** val restrict_defs : rel list -> rule list -> rule list **)

let restrict_defs s defs =
  filter (fun rq ->
    match rq.ragg with
    | Some _ -> false
    | None ->
      (match rq.body with
       | [] -> false
       | l0 :: _ -> (match l0 with
                     | LPos (s0, _) -> memr s s0
                     | _ -> false)))
    defs

(** val targeted : (rel * int) list -> rule -> bool **)

let targeted targets ra =
  existsb (fun t0 ->
    (fun (a : string) b -> a == b || String.equal a b) (fst t0) ra.head)
    targets

(** val ans_rels : rel -> (rel * int) list -> rule list -> rel list **)

let ans_rels src targets defs =
  src :: (flat_map (fun r -> lit_rels r.body)
           (filter (targeted targets) defs))

(** val restrict_D : rel list -> reldecl list -> reldecl list **)

let restrict_D s d =
  filter (fun d0 -> memr s d0.rname) d

(** val restrict_I : rel list -> props -> props **)

let restrict_I s i =
  filter (fun p -> memr s (fst p)) i

(** val restrict_K :
    rel list -> (rel * int list) list -> (rel * int list) list **)

let restrict_K s k =
  filter (fun k0 -> memr s (fst k0)) k

type oblig =
| OProp of reldecl list * props * rule * prop
| OPair of reldecl list * props * (rel * int list) list * rule list
   * int list * rule * rule
| OAns of reldecl list * props * rel * int * (rel * int) list * rule list

(** val ob_ok : oblig -> bool **)

let ob_ok = function
| OProp (d, ip, r, pr) ->
  (match check_body d [] r.body with
   | Some g ->
     (match prove_prop d ip r g pr with
      | Some _ -> false
      | None -> true)
   | None -> false)
| OPair (d, ip, k, defs, ks, r1, r2) ->
  (match key_pair d ip k defs ks r1 r2 with
   | Some _ -> false
   | None -> true)
| OAns (d, ip, src, kr, targets, defs) -> answer_ok d ip src kr targets defs

(** val prop_ob : reldecl list -> props -> rule -> prop -> oblig **)

let prop_ob d i r pr =
  OProp ((restrict_D (r.head :: (lit_rels r.body)) d),
    (restrict_I (reads r.body) i), r, pr)

(** val pair_ob :
    reldecl list -> props -> (rel * int list) list -> rule list -> int list
    -> rule -> rule -> oblig **)

let pair_ob d i k defs ks r1 r2 =
  let s = app (reads r1.body) (reads r2.body) in
  OPair
  ((restrict_D (r1.head :: (app (lit_rels r1.body) (lit_rels r2.body))) d),
  (restrict_I s i), (restrict_K s k),
  (restrict_defs s (closure_rules r1.body r2.body defs)), ks, r1, r2)

(** val ans_ob :
    reldecl list -> props -> rel -> int -> (rel * int) list -> rule list ->
    oblig **)

let ans_ob d i src kr targets defs =
  OAns ((restrict_D (ans_rels src targets defs) d),
    (restrict_I (src :: []) i), src, kr, targets,
    (filter (targeted targets) defs))

type cache = oblig -> bool option

(** val cached : cache -> oblig -> bool **)

let cached c o =
  match c o with
  | Some b -> b
  | None -> ob_ok o

(** val props_ok_c : cache -> prog -> props -> bool **)

let props_ok_c c p i =
  (&&) (forallb (prop_wf p.decls) i)
    (forallb (fun r ->
      match check_body p.decls [] r.body with
      | Some _ ->
        forallb (fun pr ->
          (||) (cached c (prop_ob p.decls i r pr)) (alt_ok p.decls i r pr))
          (props_of i r.head)
      | None -> false) (app (concat p.strata) p.next_rules))

(** val next_ok_c : cache -> prog -> props -> props -> bool **)

let next_ok_c c p i n0 =
  (&&) (forallb (next_wf p.decls) n0)
    (forallb (fun r ->
      match check_body p.decls [] r.body with
      | Some _ ->
        forallb (fun pr -> cached c (prop_ob p.decls i r pr))
          (props_of n0 r.head)
      | None -> false) p.next_rules)

(** val key_rules_ok_c :
    cache -> reldecl list -> props -> (rel * int list) list -> rule list ->
    rel -> int list -> rule list -> bool **)

let key_rules_ok_c c d i k defs r ks rs =
  (||) (agg_key_ok r ks rs)
    (tri_ok (fun r1 r2 ->
      (||)
        (negb
          ((&&)
            ((fun (a : string) b -> a == b || String.equal a b) r1.head r)
            ((fun (a : string) b -> a == b || String.equal a b) r2.head r)))
        ((&&)
          (match r1.ragg with
           | Some _ -> false
           | None -> (match r2.ragg with
                      | Some _ -> false
                      | None -> true))
          ((||) (const_clash ks r1 r2)
            (cached c (pair_ob d i k defs ks r1 r2)))))
      rs)

(** val derived_keys_ok_c :
    cache -> prog -> props -> (rel * int list) list -> (rel * int list) list
    -> bool **)

let rec derived_keys_ok_c c p i k0 = function
| [] -> true
| p0 :: rest ->
  let (r, ks) = p0 in
  (&&)
    ((&&)
      (match role_of p.decls r with
       | Some r0 -> (match r0 with
                     | Input -> false
                     | State -> false
                     | _ -> true)
       | None -> false)
      ((||)
        (key_rules_ok_c c p.decls i k0 (concat p.strata) r ks
          (concat p.strata))
        (key_rules_ok_c c p.decls i k0 (concat p.strata) r ks (unfolded p))))
    (derived_keys_ok_c c p i (app k0 ((r, ks) :: [])) rest)

(** val state_keys_ok_c :
    cache -> prog -> props -> (rel * int list) list -> (rel * int list) list
    -> bool **)

let state_keys_ok_c c p i k ks =
  forallb (fun rk ->
    (&&)
      (match role_of p.decls (fst rk) with
       | Some r -> (match r with
                    | State -> true
                    | _ -> false)
       | None -> false)
      (key_rules_ok_c c p.decls i k (concat p.strata) (fst rk) (snd rk)
        p.next_rules))
    ks

(** val answers_ok_c :
    cache -> prog -> props -> ((rel * int) * (rel * int) list) list -> bool **)

let answers_ok_c c p i a =
  forallb (fun a0 ->
    let (y, targets) = a0 in
    let (src, kr) = y in
    cached c (ans_ob p.decls i src kr targets (concat p.strata))) a

type sfact = rel * tm list

type spat = rel * tm option list

type where_ =
| Here
| After

type goal = spat * where_

type cert =
| LDone of int * int
| LContra
| LClash of int * int
| LSplit of tm * cert * cert
| LExists of spat * cert * cert
| LDerive of bool * int * (string * tm) list * int list * cert
| LProp of int * cert
| LCases of int * cert
| LAlt of cert * cert
| LNoAlt

(** val gamma : reldecl list -> rel list -> aenv **)

let gamma d ats = function
| AF (j, i) ->
  (match nth_error ats j with
   | Some r -> (match cols d r with
                | Some ts -> nth_error ts i
                | None -> None)
   | None -> None)
| _ -> None

(** val tm_bnd : int -> tm -> bool **)

let tm_bnd n0 t0 =
  forallb (fun a -> match a with
                    | AF (j, _) -> Nat.ltb j n0
                    | _ -> false)
    (tm_atoms t0)

(** val lit_tm0 : lit -> tm **)

let lit_tm0 = function
| LTrue t0 -> t0
| LFalse t0 -> t0

(** val hf_bnd : int -> hf -> bool **)

let rec hf_bnd n0 = function
| HL l0 -> tm_bnd n0 (lit_tm0 l0)
| HA (a, b) -> (&&) (hf_bnd n0 a) (hf_bnd n0 b)
| HO (a, b) -> (&&) (hf_bnd n0 a) (hf_bnd n0 b)
| _ -> true

(** val opt_bnd : int -> tm option -> bool **)

let opt_bnd n0 = function
| Some t0 -> tm_bnd n0 t0
| None -> true

(** val typed : aenv -> tm -> bool **)

let typed g t0 =
  match tdef g t0 with
  | Some _ -> true
  | None -> false

(** val entails : aenv -> hf list -> tm -> bool **)

let entails g hs t0 =
  match tdef g t0 with
  | Some t1 ->
    (match t1 with
     | TBool ->
       (match refute (Ol_budget.fuel ()) g []
                (app hs ((HL (LFalse t0)) :: [])) with
        | Some _ -> false
        | None -> true)
     | _ -> false)
  | None -> false

(** val eq_entailed : aenv -> hf list -> tm -> tm -> bool **)

let eq_entailed g hs a b =
  entails g hs (TBin (OEq, a, b))

(** val pat_entailed :
    aenv -> hf list -> tm option list -> tm list -> bool **)

let rec pat_entailed g hs ps ts =
  match ps with
  | [] -> (match ts with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match ts with
     | [] -> false
     | t0 :: ts' ->
       (&&) (match p with
             | Some q -> eq_entailed g hs q t0
             | None -> true)
         (pat_entailed g hs ps' ts'))

(** val no_let : expr -> bool **)

let rec no_let = function
| EVar _ -> true
| EConst (_, _) -> true
| EUn (_, a) -> no_let a
| EBin (_, a, b) -> (&&) (no_let a) (no_let b)
| EPair (a, b) -> (&&) (no_let a) (no_let b)
| EFst a -> no_let a
| ESnd a -> no_let a
| EInl (_, a) -> no_let a
| EInr (_, a) -> no_let a
| EIf (a, b, c) -> (&&) ((&&) (no_let a) (no_let b)) (no_let c)
| ENil _ -> true
| ECons (a, b) -> (&&) (no_let a) (no_let b)
| _ -> false

(** val trc : tmap -> expr -> tm option **)

let trc m e =
  if no_let e then tr m e else None

(** val trcs : tmap -> expr list -> tm list option **)

let rec trcs m = function
| [] -> Some []
| e :: es' ->
  (match trc m e with
   | Some t0 ->
     (match trcs m es' with
      | Some ts -> Some (t0 :: ts)
      | None -> None)
   | None -> None)

(** val pats_ok0 : aenv -> hf list -> tmap -> pat list -> tm list -> bool **)

let rec pats_ok0 g hs m ps ts =
  match ps with
  | [] -> (match ts with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match ts with
     | [] -> false
     | t0 :: ts' ->
       (&&)
         (match p with
          | PVar x ->
            (match m x with
             | Some tx -> eq_entailed g hs tx t0
             | None -> false)
          | PWild -> true
          | PConst c -> eq_entailed g hs (TC c) t0)
         (pats_ok0 g hs m ps' ts'))

(** val covered :
    aenv -> hf list -> tmap -> pat list -> tm option list -> bool **)

let rec covered g hs m ps qs =
  match ps with
  | [] -> (match qs with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match qs with
     | [] -> false
     | q :: qs' ->
       (&&)
         (match q with
          | Some tq ->
            (match p with
             | PVar x ->
               (match m x with
                | Some tx -> eq_entailed g hs tx tq
                | None -> false)
             | PWild -> false
             | PConst c -> eq_entailed g hs (TC c) tq)
          | None -> true)
         (covered g hs m ps' qs'))

(** val body_ok :
    aenv -> hf list -> sfact list -> spat list -> tmap -> literal list -> int
    list -> bool **)

let rec body_ok g hs kn ab m ls uses =
  match ls with
  | [] -> (match uses with
           | [] -> true
           | _ :: _ -> false)
  | l0 :: ls' ->
    (match l0 with
     | LPos (x, ps) ->
       (match uses with
        | [] -> false
        | u :: us ->
          (match nth_error kn u with
           | Some s ->
             let (x', ts) = s in
             (&&)
               ((&&)
                 ((fun (a : string) b -> a == b || String.equal a b) x x')
                 (pats_ok0 g hs m ps ts))
               (body_ok g hs kn ab m ls' us)
           | None -> false))
     | LNeg (x, ps) ->
       (&&)
         (existsb (fun a ->
           (&&)
             ((fun (a : string) b -> a == b || String.equal a b) x (fst a))
             (covered g hs m ps (snd a)))
           ab)
         (body_ok g hs kn ab m ls' uses)
     | LBind (x, e) ->
       (match m x with
        | Some tx ->
          (match trc m e with
           | Some te ->
             (&&) (eq_entailed g hs tx te) (body_ok g hs kn ab m ls' uses)
           | None -> false)
        | None -> false)
     | LGuard e ->
       (match trc m e with
        | Some te -> (&&) (entails g hs te) (body_ok g hs kn ab m ls' uses)
        | None -> false)
     | LIn (_, _) -> false)

(** val fresh_cols : int -> int -> tm list **)

let fresh_cols n0 k =
  map (fun i -> TA (AF (n0, i))) (seq 0 k)

(** val pat_hyps : int -> tm option list -> hf list **)

let pat_hyps n0 ps =
  flat_map (fun ip ->
    match snd ip with
    | Some t0 -> (HL (LTrue (TBin (OEq, (TA (AF (n0, (fst ip)))), t0)))) :: []
    | None -> []) (combine (seq 0 (length ps)) ps)

(** val pats_cover : tmap -> pat list -> tm option list -> bool **)

let rec pats_cover m ps qs =
  match ps with
  | [] -> (match qs with
           | [] -> true
           | _ :: _ -> false)
  | p :: ps' ->
    (match qs with
     | [] -> false
     | q :: qs' ->
       (&&)
         (match q with
          | Some tq ->
            (match p with
             | PVar x ->
               (match m x with
                | Some t0 -> tm_eqb t0 tq
                | None -> false)
             | PWild -> false
             | PConst c -> tm_eqb (TC c) tq)
          | None -> true)
         (pats_cover m ps' qs'))

(** val atom_covered : tmap -> spat list -> rel -> pat list -> bool **)

let atom_covered m ab r ps =
  existsb (fun a ->
    (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst a) r)
      (pats_cover m ps (snd a)))
    ab

(** val pf_hyp_ab : tmap -> spat list -> pf -> hf **)

let rec pf_hyp_ab m ab = function
| PfGuard e -> guard_hf m e
| PfAtom (r, ps) -> if atom_covered m ab r ps then HF else HT
| PfAnd (a, b) -> HA ((pf_hyp_ab m ab a), (pf_hyp_ab m ab b))
| PfOr (a, b) -> HO ((pf_hyp_ab m ab a), (pf_hyp_ab m ab b))

(** val prop_hyps : props -> spat list -> rel -> tm list -> hf list **)

let prop_hyps i ab r ts =
  map (fun pr ->
    pf_hyp_ab (fun x -> lookup (combine pr.pvars0 ts) x) ab pr.pbody)
    (props_of i r)

(** val bind_new :
    int -> int -> (string * tm) list -> pat list -> (string * tm) list * hf
    list **)

let rec bind_new n0 i m = function
| [] -> (m, [])
| p :: ps' ->
  let col = TA (AF (n0, i)) in
  (match p with
   | PVar v ->
     (match lookup m v with
      | Some t0 ->
        let (m', hs) = bind_new n0 (Stdlib.Int.succ i) m ps' in
        (m', ((HL (LTrue (TBin (OEq, t0, col)))) :: hs))
      | None -> bind_new n0 (Stdlib.Int.succ i) ((v, col) :: m) ps')
   | PWild -> bind_new n0 (Stdlib.Int.succ i) m ps'
   | PConst c ->
     let (m', hs) = bind_new n0 (Stdlib.Int.succ i) m ps' in
     (m', ((HL (LTrue (TBin (OEq, (TC c), col)))) :: hs)))

(** val neg_pat : (string * tm) list -> pat list -> tm option list option **)

let rec neg_pat m = function
| [] -> Some []
| p :: ps' ->
  (match neg_pat m ps' with
   | Some q ->
     (match p with
      | PVar v ->
        (match lookup m v with
         | Some t0 -> Some ((Some t0) :: q)
         | None -> None)
      | PWild -> Some (None :: q)
      | PConst c -> Some ((Some (TC c)) :: q))
   | None -> None)

(** val intro :
    reldecl list -> rel list -> sfact list -> spat list -> hf list ->
    (string * tm) list -> literal list -> ((((rel list * sfact list) * spat
    list) * hf list) * (string * tm) list) option **)

let rec intro d ats kn ab hs m = function
| [] -> Some ((((ats, kn), ab), hs), m)
| l0 :: ls' ->
  (match l0 with
   | LPos (x, ps) ->
     (match cols d x with
      | Some cts ->
        if (=) (length ps) (length cts)
        then let n0 = length ats in
             let (m', eqs) = bind_new n0 0 m ps in
             intro d (app ats (x :: []))
               (app kn ((x, (fresh_cols n0 (length cts))) :: [])) ab
               (app hs eqs) m' ls'
        else None
      | None -> None)
   | LNeg (x, ps) ->
     (match neg_pat m ps with
      | Some q -> intro d ats kn (app ab ((x, q) :: [])) hs m ls'
      | None -> intro d ats kn ab hs m ls')
   | LBind (x, e) ->
     (match trc (fun y -> lookup m y) e with
      | Some t0 -> intro d ats kn ab hs ((x, t0) :: m) ls'
      | None -> intro d ats kn ab hs m ls')
   | LGuard e ->
     (match trc (fun y -> lookup m y) e with
      | Some t0 -> intro d ats kn ab (app hs ((HL (LTrue t0)) :: [])) m ls'
      | None -> intro d ats kn ab hs m ls')
   | LIn (_, _) -> intro d ats kn ab hs m ls')

(** val head_hyps : (string * tm) list -> expr list -> tm list -> hf list **)

let rec head_hyps m es ts =
  match es with
  | [] -> []
  | e :: es' ->
    (match ts with
     | [] -> []
     | t0 :: ts' ->
       (match trc (fun y -> lookup m y) e with
        | Some te ->
          (HL (LTrue (TBin (OEq, te, t0)))) :: (head_hyps m es' ts')
        | None -> head_hyps m es' ts'))

(** val made_by_rules : reldecl list -> rel -> bool **)

let made_by_rules d r =
  match find_decl d r with
  | Some dcl ->
    (match dcl.rrole with
     | Input -> false
     | State -> false
     | _ -> true)
  | None -> false

(** val lcheck :
    reldecl list -> props -> rule list -> rule list -> goal list -> cert ->
    rel list -> sfact list -> sfact list -> spat list -> hf list -> bool **)

let rec lcheck d i nows nexts goals c ats kn kn' ab hs =
  let g = gamma d ats in
  let n0 = length ats in
  (match c with
   | LDone (g0, i0) ->
     (match nth_error goals g0 with
      | Some g1 ->
        let (s, w) = g1 in
        let (r, ps) = s in
        (match nth_error (match w with
                          | Here -> kn
                          | After -> kn') i0 with
         | Some s0 ->
           let (r', ts) = s0 in
           (&&) ((fun (a : string) b -> a == b || String.equal a b) r r')
             (pat_entailed g hs ps ts)
         | None -> false)
      | None -> false)
   | LContra ->
     (match refute (Ol_budget.fuel ()) g [] hs with
      | Some _ -> false
      | None -> true)
   | LClash (i0, k) ->
     (match nth_error kn i0 with
      | Some s ->
        let (r, ts) = s in
        (match nth_error ab k with
         | Some s0 ->
           let (r', ps) = s0 in
           (&&) ((fun (a : string) b -> a == b || String.equal a b) r r')
             (pat_entailed g hs ps ts)
         | None -> false)
      | None -> false)
   | LSplit (t0, yes, no) ->
     (&&)
       ((&&)
         ((&&) (tm_bnd n0 t0)
           (match tdef g t0 with
            | Some t1 -> (match t1 with
                          | TBool -> true
                          | _ -> false)
            | None -> false))
         (lcheck d i nows nexts goals yes ats kn kn' ab
           (app hs ((HL (LTrue t0)) :: []))))
       (lcheck d i nows nexts goals no ats kn kn' ab
         (app hs ((HL (LFalse t0)) :: [])))
   | LExists (p, yes, no) ->
     let (r, ps) = p in
     (match cols d r with
      | Some cts ->
        (&&)
          ((&&)
            ((&&) ((=) (length ps) (length cts)) (forallb (opt_bnd n0) ps))
            (lcheck d i nows nexts goals yes (app ats (r :: []))
              (app kn ((r, (fresh_cols n0 (length cts))) :: [])) kn' ab
              (app hs (pat_hyps n0 ps))))
          (lcheck d i nows nexts goals no ats kn kn' (app ab ((r, ps) :: []))
            hs)
      | None -> false)
   | LDerive (here, ri, inst, uses, k) ->
     (match nth_error (if here then nows else nexts) ri with
      | Some ru ->
        let m = fun x -> lookup inst x in
        (match ru.ragg with
         | Some _ -> false
         | None ->
           (match trcs m ru.head_args with
            | Some ts ->
              (&&)
                ((&&)
                  ((&&)
                    (forallb (fun xt ->
                      (&&) (tm_bnd n0 (snd xt)) (typed g (snd xt))) inst)
                    (forallb (fun t0 -> (&&) (tm_bnd n0 t0) (typed g t0)) ts))
                  (body_ok g hs kn ab m ru.body uses))
                (if here
                 then lcheck d i nows nexts goals k ats
                        (app kn ((ru.head, ts) :: [])) kn' ab hs
                 else lcheck d i nows nexts goals k ats kn
                        (app kn' ((ru.head, ts) :: [])) ab hs)
            | None -> false))
      | None -> false)
   | LProp (i0, k) ->
     (match nth_error kn i0 with
      | Some s ->
        let (r, ts) = s in
        let hs' = prop_hyps i ab r ts in
        (&&) (forallb (hf_bnd n0) hs')
          (lcheck d i nows nexts goals k ats kn kn' ab (app hs hs'))
      | None -> false)
   | LCases (i0, bs) ->
     (match nth_error kn i0 with
      | Some s ->
        let (r, ts) = s in
        (&&) (made_by_rules d r)
          (let rec alts rs bs0 =
             match rs with
             | [] -> (match bs0 with
                      | LNoAlt -> true
                      | _ -> false)
             | ru :: rs' ->
               (match bs0 with
                | LAlt (c0, bs') ->
                  (&&)
                    (match ru.ragg with
                     | Some _ ->
                       lcheck d i nows nexts goals c0 ats kn kn' ab hs
                     | None ->
                       (match intro d ats kn ab hs [] ru.body with
                        | Some p ->
                          let (p0, m1) = p in
                          let (p1, hs1) = p0 in
                          let (p2, ab1) = p1 in
                          let (ats1, kn1) = p2 in
                          let heqs = head_hyps m1 ru.head_args ts in
                          (&&) (forallb (hf_bnd (length ats1)) heqs)
                            (lcheck d i nows nexts goals c0 ats1 kn1 kn' ab1
                              (app hs1 heqs))
                        | None -> false))
                    (alts rs' bs')
                | _ -> false)
           in alts
                (filter (fun ru ->
                  (fun (a : string) b -> a == b || String.equal a b) ru.head r)
                  nows)
                bs)
      | None -> false)
   | _ -> false)

type live = { lv_src : rel; lv_vars : string list; lv_conds : expr list;
              lv_deadline : expr; lv_trig : rel; lv_goals : goal list;
              lv_persist : cert; lv_due : cert }

(** val src_map : string list -> tmap **)

let src_map xs x =
  lookup (combine xs (map (fun i -> TA (AF (0, i))) (seq 0 (length xs)))) x

(** val trcs_all : tmap -> expr list -> tm list option **)

let rec trcs_all m = function
| [] -> Some []
| e :: es' ->
  (match trc m e with
   | Some t0 ->
     (match trcs_all m es' with
      | Some ts -> Some (t0 :: ts)
      | None -> None)
   | None -> None)

(** val start_kn : live -> sfact list **)

let start_kn lv =
  (lv.lv_src,
    (map (fun i -> TA (AF (0, i))) (seq 0 (length lv.lv_vars)))) :: (("tick",
    ((TA (AF ((Stdlib.Int.succ 0), 0))) :: [])) :: (("time", ((TA (AF
    ((Stdlib.Int.succ 0), 0))) :: ((TA (AF ((Stdlib.Int.succ (Stdlib.Int.succ
    0)), (Stdlib.Int.succ 0)))) :: []))) :: []))

(** val live_ats : live -> rel list **)

let live_ats lv =
  lv.lv_src :: ("tick" :: ("time" :: []))

(** val persist_goals : live -> goal list **)

let persist_goals lv =
  ((lv.lv_src,
    (map (fun i -> Some (TA (AF (0, i)))) (seq 0 (length lv.lv_vars)))),
    After) :: lv.lv_goals

(** val live_ok : reldecl list -> props -> prog -> live -> bool **)

let live_ok d i p lv =
  match cols d lv.lv_src with
  | Some ts ->
    (match cols d "tick" with
     | Some l0 ->
       (match l0 with
        | [] -> false
        | t0 :: l1 ->
          (match t0 with
           | TInt ->
             (match l1 with
              | [] ->
                (match cols d "time" with
                 | Some l2 ->
                   (match l2 with
                    | [] -> false
                    | t1 :: l3 ->
                      (match t1 with
                       | TInt ->
                         (match l3 with
                          | [] -> false
                          | t2 :: l4 ->
                            (match t2 with
                             | TInt ->
                               (match l4 with
                                | [] ->
                                  (match trcs_all (src_map lv.lv_vars)
                                           lv.lv_conds with
                                   | Some cs ->
                                     (match trc (src_map lv.lv_vars)
                                              lv.lv_deadline with
                                      | Some dl ->
                                        (&&)
                                          ((&&)
                                            ((&&)
                                              ((&&)
                                                ((&&)
                                                  ((=) (length ts)
                                                    (length lv.lv_vars))
                                                  (forallb (fun g ->
                                                    forallb
                                                      (opt_bnd
                                                        (Stdlib.Int.succ 0))
                                                      (snd (fst g)))
                                                    lv.lv_goals))
                                                (forallb
                                                  (tm_bnd (Stdlib.Int.succ 0))
                                                  cs))
                                              (tm_bnd (Stdlib.Int.succ 0) dl))
                                            (lcheck d i (concat p.strata)
                                              p.next_rules (persist_goals lv)
                                              lv.lv_persist (live_ats lv)
                                              (start_kn lv) [] []
                                              (map (fun c -> HL (LTrue c)) cs)))
                                          (lcheck d i (concat p.strata)
                                            p.next_rules lv.lv_goals
                                            lv.lv_due (live_ats lv)
                                            (app (start_kn lv) ((lv.lv_trig,
                                              ((TA (AF ((Stdlib.Int.succ 0),
                                              0))) :: [])) :: []))
                                            [] []
                                            (app
                                              (map (fun c -> HL (LTrue c)) cs)
                                              ((HL (LTrue (TBin (OLe, dl, (TA
                                              (AF ((Stdlib.Int.succ
                                              (Stdlib.Int.succ 0)),
                                              (Stdlib.Int.succ
                                              0)))))))) :: [])))
                                      | None -> false)
                                   | None -> false)
                                | _ :: _ -> false)
                             | _ -> false))
                       | _ -> false))
                 | None -> false)
              | _ :: _ -> false)
           | _ -> false))
     | None -> false)
  | None -> false

type rlab = { lrow : bool; lcols : bool list }

type plab = { pkey : int option; pparts : (value * rlab) list; pdef : rlab }

type labeling = (rel * plab) list

(** val high0 : rlab **)

let high0 =
  { lrow = false; lcols = [] }

(** val plab_of : labeling -> rel -> plab **)

let plab_of l0 r =
  match lookup l0 r with
  | Some p -> p
  | None -> { pkey = None; pparts = []; pdef = high0 }

(** val lab_of : labeling -> rel -> rlab **)

let lab_of l0 r =
  (plab_of l0 r).pdef

(** val part_find : value -> (value * rlab) list -> rlab option **)

let rec part_find v = function
| [] -> None
| p :: ps' ->
  let (w, l0) = p in if value_eqb w v then Some l0 else part_find v ps'

(** val hd_lab : bool list -> bool **)

let hd_lab = function
| [] -> false
| c :: _ -> c

(** val tl_lab : bool list -> bool list **)

let tl_lab = function
| [] -> []
| _ :: cs' -> cs'

(** val drop_lab : int -> bool list -> bool list **)

let rec drop_lab n0 cs =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> cs)
    (fun n' -> drop_lab n' (tl_lab cs))
    n0

(** val const_low : (string -> bool) -> value -> bool **)

let rec const_low ok = function
| VStr s -> ok s
| VPair (a, b) -> (&&) (const_low ok a) (const_low ok b)
| VInl a -> const_low ok a
| VInr a -> const_low ok a
| VCons (a, b) -> (&&) (const_low ok a) (const_low ok b)
| _ -> true

(** val low_e : (string -> bool) -> (string * bool) list -> expr -> bool **)

let rec low_e ok lv = function
| EVar x -> (match lookup lv x with
             | Some b -> b
             | None -> false)
| EConst (v, _) -> const_low ok v
| EUn (_, a) -> low_e ok lv a
| EBin (_, a, b) -> (&&) (low_e ok lv a) (low_e ok lv b)
| EPair (a, b) -> (&&) (low_e ok lv a) (low_e ok lv b)
| EFst a -> low_e ok lv a
| ESnd a -> low_e ok lv a
| EInl (_, a) -> low_e ok lv a
| EInr (_, a) -> low_e ok lv a
| ECase (a, x, l0, y, r) ->
  (&&) ((&&) (low_e ok lv a) (low_e ok ((x, true) :: lv) l0))
    (low_e ok ((y, true) :: lv) r)
| EIf (c, a, b) -> (&&) ((&&) (low_e ok lv c) (low_e ok lv a)) (low_e ok lv b)
| ELet (x, a, b) -> (&&) (low_e ok lv a) (low_e ok ((x, true) :: lv) b)
| ENil _ -> true
| ECons (a, b) -> (&&) (low_e ok lv a) (low_e ok lv b)
| EFold (l0, i, x, acc, b) ->
  (&&) ((&&) (low_e ok lv l0) (low_e ok lv i))
    (low_e ok ((x, true) :: ((acc, true) :: lv)) b)

(** val meet_cols : bool list -> bool list -> bool list **)

let rec meet_cols a b =
  match a with
  | [] -> []
  | x :: a' ->
    (match b with
     | [] -> []
     | y :: b' -> ((&&) x y) :: (meet_cols a' b'))

(** val rlab_meet : rlab -> rlab -> rlab **)

let rlab_meet a b =
  { lrow = ((&&) a.lrow b.lrow); lcols = (meet_cols a.lcols b.lcols) }

(** val atom_lab : (string -> bool) -> plab -> pat list -> rlab **)

let atom_lab ok p ps =
  match p.pkey with
  | Some k ->
    (match nth k ps PWild with
     | PConst c ->
       if const_low ok c
       then (match part_find c p.pparts with
             | Some l0 -> l0
             | None -> p.pdef)
       else fold_left rlab_meet (map snd p.pparts) p.pdef
     | _ -> fold_left rlab_meet (map snd p.pparts) p.pdef)
  | None -> p.pdef

(** val pats_flow :
    (string -> bool) -> bool list -> (string * bool) list -> pat list ->
    (string * bool) list option **)

let rec pats_flow ok cs lv = function
| [] -> Some lv
| p :: ps' ->
  (match p with
   | PVar x ->
     (match lookup lv x with
      | Some b ->
        if (&&) (hd_lab cs) b then pats_flow ok (tl_lab cs) lv ps' else None
      | None -> pats_flow ok (tl_lab cs) ((x, (hd_lab cs)) :: lv) ps')
   | PWild -> pats_flow ok (tl_lab cs) lv ps'
   | PConst v ->
     if (&&) (hd_lab cs) (const_low ok v)
     then pats_flow ok (tl_lab cs) lv ps'
     else None)

(** val neg_flow :
    (string -> bool) -> bool list -> (string * bool) list -> pat list -> bool **)

let rec neg_flow ok cs lv = function
| [] -> true
| p :: ps' ->
  (&&)
    (match p with
     | PVar x ->
       (&&) (hd_lab cs) (match lookup lv x with
                         | Some b -> b
                         | None -> false)
     | PWild -> true
     | PConst v -> (&&) (hd_lab cs) (const_low ok v))
    (neg_flow ok (tl_lab cs) lv ps')

(** val body_flow :
    (string -> bool) -> labeling -> (string * bool) list -> literal list ->
    (string * bool) list option **)

let rec body_flow ok l0 lv = function
| [] -> Some lv
| l1 :: ls' ->
  (match l1 with
   | LPos (x, ps) ->
     let lx = atom_lab ok (plab_of l0 x) ps in
     if lx.lrow
     then (match pats_flow ok lx.lcols lv ps with
           | Some lv' -> body_flow ok l0 lv' ls'
           | None -> None)
     else None
   | LNeg (x, ps) ->
     let lx = atom_lab ok (plab_of l0 x) ps in
     if (&&) lx.lrow (neg_flow ok lx.lcols lv ps)
     then body_flow ok l0 lv ls'
     else None
   | LBind (x, e) -> body_flow ok l0 ((x, (low_e ok lv e)) :: lv) ls'
   | LGuard e -> if low_e ok lv e then body_flow ok l0 lv ls' else None
   | LIn (x, e) ->
     if low_e ok lv e then body_flow ok l0 ((x, true) :: lv) ls' else None)

(** val args_flow :
    (string -> bool) -> bool list -> (string * bool) list -> expr list -> bool **)

let rec args_flow ok cs lv = function
| [] -> true
| e :: es' ->
  (&&) ((||) (negb (hd_lab cs)) (low_e ok lv e))
    (args_flow ok (tl_lab cs) lv es')

(** val head_flow :
    (string -> bool) -> bool list -> (string * bool) list -> rule -> bool **)

let head_flow ok cs lv r =
  (&&) (args_flow ok cs lv r.head_args)
    (match r.ragg with
     | Some e ->
       (||) (negb (hd_lab (drop_lab (length r.head_args) cs)))
         ((&&) (forallb (low_e ok lv) r.head_args) (low_e ok lv e))
     | None -> true)

(** val rule_flow : (string -> bool) -> labeling -> rule -> bool **)

let rule_flow ok l0 r =
  let lh = lab_of l0 r.head in
  (&&) (match (plab_of l0 r.head).pkey with
        | Some _ -> false
        | None -> true)
    ((||) (negb lh.lrow)
      (match body_flow ok l0 [] r.body with
       | Some lv -> head_flow ok lh.lcols lv r
       | None -> false))

(** val lab_wf : reldecl list -> labeling -> bool **)

let lab_wf d l0 =
  forallb (fun rp ->
    match (snd rp).pkey with
    | Some k ->
      (&&)
        (match cols d (fst rp) with
         | Some ts ->
           (match nth k ts TUnit with
            | TInt -> true
            | TStr -> true
            | _ -> false)
         | None -> false)
        (forallb (fun pl -> nth k (snd pl).lcols false) (snd rp).pparts)
    | None -> true) l0

(** val flow_ok : (string -> bool) -> labeling -> prog -> bool **)

let flow_ok ok l0 p =
  (&&)
    ((&&) (lab_wf p.decls l0) (forallb (rule_flow ok l0) (concat p.strata)))
    (forallb (rule_flow ok l0) p.next_rules)

type typed0 = __

(** val cols_low : (string -> bool) -> bool list -> value list -> bool **)

let rec cols_low ok cs = function
| [] -> true
| v :: vs' ->
  (&&) ((||) (negb (hd_lab cs)) (const_low ok v))
    (cols_low ok (tl_lab cs) vs')

(** val init_ok : (string -> bool) -> labeling -> db -> bool **)

let init_ok ok l0 init =
  forallb (fun f ->
    match (plab_of l0 (fst f)).pkey with
    | Some _ -> false
    | None ->
      (||) (negb (lab_of l0 (fst f)).lrow)
        (cols_low ok (lab_of l0 (fst f)).lcols (snd f)))
    init

(** val lits_ok : string list -> string -> bool **)

let lits_ok lits s =
  (||) ((fun (a : string) b -> a == b || String.equal a b) s "")
    (existsb ((fun (a : string) b -> a == b || String.equal a b) s) lits)

(** val opt_eqb : value option -> value option -> bool **)

let opt_eqb a b =
  match a with
  | Some x -> (match b with
               | Some y -> value_eqb x y
               | None -> false)
  | None -> (match b with
             | Some _ -> false
             | None -> true)

(** val src_plab :
    (rel * int) list -> (rel * value) list -> (rel * value option) list ->
    ((rel * value option) * int) list -> reldecl -> plab **)

let src_plab keys0 parts rows0 colsrc d =
  let r = d.rname in
  let key1 = lookup keys0 r in
  let row_of = fun sel ->
    existsb (fun x ->
      (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst x) r)
        ((||) (opt_eqb (snd x) sel) (opt_eqb (snd x) None)))
      rows0
  in
  let col_of = fun sel i ->
    (||)
      (existsb (fun x ->
        (&&)
          ((&&)
            ((fun (a : string) b -> a == b || String.equal a b) (fst (fst x))
              r)
            ((||) (opt_eqb (snd (fst x)) sel) (opt_eqb (snd (fst x)) None)))
          ((=) (snd x) i))
        colsrc)
      (match sel with
       | Some _ -> (match key1 with
                    | Some k -> (=) k i
                    | None -> false)
       | None -> false)
  in
  let lab = fun sel -> { lrow = (row_of sel); lcols =
    (map (col_of sel) (seq 0 (length d.rcols))) }
  in
  { pkey = key1; pparts =
  (map (fun c -> (c, (lab (Some c))))
    (map snd
      (filter (fun x ->
        (fun (a : string) b -> a == b || String.equal a b) (fst x) r) parts)));
  pdef = (lab None) }

(** val bools_eqb : bool list -> bool list -> bool **)

let rec bools_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: a' ->
    (match b with
     | [] -> false
     | y :: b' -> (&&) (eqb x y) (bools_eqb a' b'))

(** val rlab_eqb : rlab -> rlab -> bool **)

let rlab_eqb a b =
  (&&) (eqb a.lrow b.lrow) (bools_eqb a.lcols b.lcols)

(** val parts_eqb : (value * rlab) list -> (value * rlab) list -> bool **)

let rec parts_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | p :: a' ->
    let (v, l0) = p in
    (match b with
     | [] -> false
     | p0 :: b' ->
       let (w, m) = p0 in
       (&&) ((&&) (value_eqb v w) (rlab_eqb l0 m)) (parts_eqb a' b'))

(** val plab_eqb : plab -> plab -> bool **)

let plab_eqb a b =
  (&&)
    ((&&)
      (match a.pkey with
       | Some i -> (match b.pkey with
                    | Some j -> (=) i j
                    | None -> false)
       | None -> (match b.pkey with
                  | Some _ -> false
                  | None -> true))
      (parts_eqb a.pparts b.pparts))
    (rlab_eqb a.pdef b.pdef)

(** val inputs_ok :
    reldecl list -> (rel * int) list -> (rel * value) list -> (rel * value
    option) list -> ((rel * value option) * int) list -> labeling -> bool **)

let inputs_ok d keys0 parts rows0 colsrc l0 =
  forallb (fun d0 ->
    (||) (negb (role_eqb d0.rrole Input))
      (plab_eqb (plab_of l0 d0.rname) (src_plab keys0 parts rows0 colsrc d0)))
    d

(** val sink_ok : labeling -> rel -> int list -> bool **)

let sink_ok l0 s js =
  (&&)
    ((&&) (match (plab_of l0 s).pkey with
           | Some _ -> false
           | None -> true)
      (lab_of l0 s).lrow)
    (forallb (fun j -> nth j (lab_of l0 s).lcols false) js)

(** val flow_check :
    string list -> (rel * int) list -> (rel * value) list -> (rel * value
    option) list -> ((rel * value option) * int) list -> labeling -> prog ->
    db -> rel -> int list -> bool **)

let flow_check lits keys0 parts rows0 colsrc l0 p init s js =
  (&&)
    ((&&)
      ((&&) (flow_ok (lits_ok lits) l0 p)
        (inputs_ok p.decls keys0 parts rows0 colsrc l0))
      (init_ok (lits_ok lits) l0 init))
    (sink_ok l0 s js)

(** val step :
    (db -> db -> db -> bool) -> int -> prog -> db -> db -> (db * db) option **)

let step ok fuel p st inp =
  match tick fuel p st inp with
  | Some p0 ->
    let (st', out) = p0 in if ok inp st' out then Some (st', out) else None
  | None -> None

(** val after : db -> (db * db) option -> db **)

let after st = function
| Some p0 -> let (st', _) = p0 in st'
| None -> st

(** val db_eqb : db -> db -> bool **)

let rec db_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | f :: a' ->
    (match b with
     | [] -> false
     | g :: b' -> (match fact_cmp f g with
                   | Eq -> db_eqb a' b'
                   | _ -> false))

(** val commit_count : db -> (db * db) option list -> int **)

let rec commit_count st = function
| [] -> 0
| r :: rs' ->
  if db_eqb (after st r) st
  then Stdlib.Int.succ (commit_count st rs')
  else Stdlib.Int.succ 0

type scoped_share = (rel * rel) * int

(** val open_texts : rel list -> db -> db -> string list **)

let open_texts opens0 old new0 =
  flat_map (fun r -> sync_texts r old new0) opens0

(** val scoped_def :
    scoped_share list -> db -> db -> Big_int_Z.big_int -> string list **)

let scoped_def scs old new0 c =
  flat_map (fun s ->
    let (y, i) = s in
    let (r, v) = y in sync_texts r (scoped r v i c old) (scoped r v i c new0))
    scs

(** val opt_map : ('a1 -> 'a2 option) -> 'a1 list -> 'a2 list **)

let rec opt_map f = function
| [] -> []
| x :: l' ->
  (match f x with
   | Some y -> y :: (opt_map f l')
   | None -> opt_map f l')

(** val lookup0 : rel -> (rel * 'a1) list -> 'a1 option **)

let lookup0 k l0 =
  match find (fun p ->
          (fun (a : string) b -> a == b || String.equal a b) (fst p) k) l0 with
  | Some p -> let (_, x) = p in Some x
  | None -> None

(** val view_info : db -> db -> rel -> rel * ((db * db) * bool) **)

let view_info old new0 v =
  let vo = rows_of v old in
  let vn = rows_of v new0 in (v, ((vo, vn), (db_eqb vo vn)))

(** val share_prep :
    (rel * ((db * db) * bool)) list -> db -> db -> scoped_share ->
    (((rel * rel) * int) * (((db * db) * db) * db)) option **)

let share_prep vrows old new0 = function
| (p, i) ->
  let (r, v) = p in
  let prep0 = rel_prep r old new0 in
  let (p0, d) = prep0 in
  let (_, d0) = p0 in
  (match d0 with
   | [] ->
     (match d with
      | [] ->
        (match lookup0 v vrows with
         | Some p1 ->
           let (_, b) = p1 in if b then None else Some (((r, v), i), prep0)
         | None -> Some (((r, v), i), prep0))
      | _ :: _ -> Some (((r, v), i), prep0))
   | _ :: _ -> Some (((r, v), i), prep0))

(** val prep_view : (((rel * rel) * int) * (((db * db) * db) * db)) -> rel **)

let prep_view = function
| (p0, _) -> let (p2, _) = p0 in let (_, v) = p2 in v

(** val conn_texts :
    db -> db -> (rel * ((db * db) * bool)) list ->
    (((rel * rel) * int) * (((db * db) * db) * db)) list -> Big_int_Z.big_int
    -> string list **)

let conn_texts old new0 used preps c =
  let scopes =
    map (fun e ->
      let (v, y) = e in
      let (y0, _) = y in let (vo, vn) = y0 in (v, (conn_scope v c vo vn)))
      used
  in
  flat_map (fun p ->
    let (y, prep0) = p in
    let (y0, i) = y in
    let (r, v) = y0 in
    (match lookup0 v scopes with
     | Some sc -> conn_sync r i sc prep0
     | None ->
       conn_sync r i (conn_scope v c (rows_of v old) (rows_of v new0)) prep0))
    preps

(** val share_fast :
    scoped_share list -> db -> db -> string list -> Big_int_Z.big_int list ->
    (Big_int_Z.big_int * string list) list **)

let share_fast scs old new0 texts cs =
  let views =
    nodup String.equal
      (map (fun s -> let (y, _) = s in let (_, v) = y in v) scs)
  in
  let vrows = map (view_info old new0) views in
  let preps = opt_map (share_prep vrows old new0) scs in
  (match preps with
   | [] -> map (fun c -> (c, texts)) cs
   | _ :: _ ->
     let used =
       filter (fun e ->
         existsb (fun p ->
           (fun (a : string) b -> a == b || String.equal a b) (prep_view p)
             (fst e))
           preps)
         vrows
     in
     map (fun c -> (c, (app texts (conn_texts old new0 used preps c)))) cs)

(** val share_all :
    rel list -> scoped_share list -> db -> db -> Big_int_Z.big_int list ->
    (Big_int_Z.big_int * string list) list **)

let share_all opens0 scs old new0 cs =
  let texts = open_texts opens0 old new0 in
  (match scs with
   | [] -> map (fun c -> (c, texts)) cs
   | _ :: _ ->
     if (&&) (sorted_b old) (sorted_b new0)
     then share_fast scs old new0 texts cs
     else map (fun c -> (c, (app texts (scoped_def scs old new0 c)))) cs)

type pspec = (rel * int) list

(** val pcol : pspec -> rel -> int option **)

let pcol =
  lookup

(** val part_of : pspec -> fact -> value option **)

let part_of sp f =
  match pcol sp (fst f) with
  | Some i -> nth_error (snd f) i
  | None -> None

(** val lit_atom : literal -> (rel * pat list) option **)

let lit_atom = function
| LPos (x, ps) -> Some (x, ps)
| LNeg (x, ps) -> Some (x, ps)
| _ -> None

(** val body_var : pspec -> literal list -> string option option **)

let rec body_var sp = function
| [] -> Some None
| l0 :: ls' ->
  (match body_var sp ls' with
   | Some v ->
     (match lit_atom l0 with
      | Some p ->
        let (x, ps) = p in
        (match pcol sp x with
         | Some i ->
           (match nth_error ps i with
            | Some p0 ->
              (match p0 with
               | PVar y ->
                 (match v with
                  | Some z0 ->
                    if (fun (a : string) b -> a == b || String.equal a b) y z0
                    then Some v
                    else None
                  | None -> Some (Some y))
               | _ -> None)
            | None -> None)
         | None -> Some v)
      | None -> Some v)
   | None -> None)

(** val rule_local : pspec -> rule -> bool **)

let rule_local sp r =
  match body_var sp r.body with
  | Some o ->
    (match o with
     | Some x ->
       (match pcol sp r.head with
        | Some i ->
          (match nth_error r.head_args i with
           | Some e ->
             (match e with
              | EVar y ->
                (fun (a : string) b -> a == b || String.equal a b) y x
              | _ -> false)
           | None -> false)
        | None -> false)
     | None -> true)
  | None -> false

(** val pos_rels : literal list -> rel list **)

let pos_rels ls =
  flat_map (fun l0 -> match l0 with
                      | LPos (x, _) -> x :: []
                      | _ -> []) ls

(** val blocked : rel list -> rule -> bool **)

let blocked l0 r =
  existsb (fun x -> negb (mem0 x l0)) (pos_rels r.body)

(** val live_step : rule list -> rel list -> rel list **)

let live_step rs l0 =
  fold_left (fun acc r ->
    if (||) (blocked acc r) (mem0 r.head acc) then acc else r.head :: acc) rs
    l0

(** val live_iter : int -> rule list -> rel list -> rel list **)

let rec live_iter n0 rs l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> l0)
    (fun n' ->
    let l' = live_step rs l0 in
    if (=) (length l') (length l0) then l0 else live_iter n' rs l')
    n0

(** val all_rules : prog -> rule list **)

let all_rules p =
  app (concat p.strata) p.next_rules

(** val state_rels : reldecl list -> rel list **)

let state_rels d =
  map (fun r -> r.rname) (filter (fun d0 -> role_eqb d0.rrole State) d)

(** val live0 : prog -> db -> rel list **)

let live0 p inp =
  live_iter (Stdlib.Int.succ (length (all_rules p))) (all_rules p)
    (app (map fst inp) (state_rels p.decls))

(** val closed_b : rel list -> rule list -> bool **)

let closed_b l0 rs =
  forallb (fun r -> (||) (blocked l0 r) (mem0 r.head l0)) rs

(** val body_rels0 : literal list -> rel list **)

let body_rels0 ls =
  flat_map (fun l0 ->
    match lit_atom l0 with
    | Some p -> let (x, _) = p in x :: []
    | None -> []) ls

(** val proj_head : pspec -> prog -> rel -> bool **)

let proj_head sp p h =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) (has_role p.decls Output (h, []))
            (negb (mem0 h (state_rels p.decls))))
          (match pcol sp h with
           | Some _ -> false
           | None -> true))
        (forallb (fun r -> negb (mem0 h (body_rels0 r.body))) (all_rules p)))
      (forallb (fun r ->
        negb ((fun (a : string) b -> a == b || String.equal a b) r.head h))
        p.next_rules))
    (forallb (fun r ->
      (||)
        (negb ((fun (a : string) b -> a == b || String.equal a b) r.head h))
        (match r.ragg with
         | Some _ -> false
         | None -> true))
      (concat p.strata))

(** val tick_local : pspec -> prog -> db -> bool **)

let tick_local sp p inp =
  let l0 = live0 p inp in
  (&&)
    ((&&) (closed_b l0 (all_rules p))
      (forallb (fun r ->
        (||)
          ((||) (rule_local sp r)
            ((&&) (proj_head sp p r.head)
              (match body_var sp r.body with
               | Some _ -> true
               | None -> false)))
          (blocked l0 r))
        (all_rules p)))
    (forallb (fun x -> negb (proj_head sp p x)) (map fst inp))

(** val part_restrict : pspec -> value -> db -> db **)

let part_restrict sp q st =
  filter (fun f ->
    match part_of sp f with
    | Some v -> value_eqb v q
    | None -> true) st

(** val inst_part : pspec -> rule -> env -> value option **)

let inst_part sp r s =
  match body_var sp r.body with
  | Some o -> (match o with
               | Some x -> lookup s x
               | None -> None)
  | None -> None

(** val proj_sel : pspec -> (value option -> bool) -> db -> rule -> db **)

let proj_sel sp sel d r =
  flat_map (fun e ->
    if sel (inst_part sp r e)
    then (match eval_exprs e r.head_args with
          | Some vs -> (r.head, vs) :: []
          | None -> [])
    else []) (sols d r)

(** val proj_out : pspec -> prog -> (value option -> bool) -> db -> db **)

let proj_out sp p sel d =
  flat_map (fun r ->
    if proj_head sp p r.head then proj_sel sp sel d r else [])
    (concat p.strata)

(** val tick_d : int -> prog -> db -> db -> (db * (db * db)) option **)

let tick_d fuel p st inp =
  match run_strata fuel p.strata (add_facts inp st) with
  | Some d ->
    Some (d, ((fst (apply_all d p.next_rules [])), (outputs p.decls d)))
  | None -> None

(** val step_d :
    (db -> db -> db -> bool) -> int -> prog -> db -> db -> db
    option * (db * db) option **)

let step_d ok fuel p st inp =
  match tick_d fuel p st inp with
  | Some p0 ->
    let (d, p1) = p0 in
    let (st', out) = p1 in
    ((Some d), (if ok inp st' out then Some (st', out) else None))
  | None -> (None, None)

(** val parts_of : pspec -> db -> value list option **)

let rec parts_of sp = function
| [] -> Some []
| f :: fs' ->
  (match part_of sp f with
   | Some v ->
     (match parts_of sp fs' with
      | Some vs -> Some (v :: vs)
      | None -> None)
   | None -> None)

(** val dirty : pspec -> db -> db -> value list option **)

let dirty sp s cur =
  option_map canon (parts_of sp (app (fresh s cur) (fresh cur s)))

(** val in_vals : value -> value list -> bool **)

let in_vals v ds =
  existsb (value_eqb v) ds

(** val outside : pspec -> value list -> fact -> bool **)

let outside sp ds f =
  match part_of sp f with
  | Some v -> negb (in_vals v ds)
  | None -> true

(** val part_is : pspec -> value -> fact -> bool **)

let part_is sp q f =
  match part_of sp f with
  | Some v -> value_eqb v q
  | None -> false

(** val outside_sel : value list -> value option -> bool **)

let outside_sel ds = function
| Some v -> negb (in_vals v ds)
| None -> true

(** val at_sel : value -> value option -> bool **)

let at_sel q = function
| Some v -> value_eqb v q
| None -> false

(** val splice : pspec -> value list -> db -> (value * db) list -> db **)

let splice sp ds full parts =
  add_facts
    (flat_map (fun qd -> filter (part_is sp (fst qd)) (snd qd)) parts)
    (filter (outside sp ds) full)

(** val part_runs :
    int -> prog -> pspec -> value list -> db -> db ->
    (value * (db * (db * db))) list option **)

let rec part_runs fuel p sp ds cur inp =
  match ds with
  | [] -> Some []
  | q :: ds' ->
    (match tick_d fuel p (part_restrict sp q cur) inp with
     | Some r ->
       (match part_runs fuel p sp ds' cur inp with
        | Some rs -> Some ((q, r) :: rs)
        | None -> None)
     | None -> None)

(** val resolve :
    (db -> db -> db -> bool) -> int -> prog -> pspec -> bool -> db -> db ->
    db -> db option -> (db * db) option -> (db * db) option option **)

let resolve ok fuel p sp loc s cur inp dS r =
  if db_eqb cur s
  then Some r
  else if negb loc
       then None
       else (match r with
             | Some p0 ->
               let (st, out) = p0 in
               (match dS with
                | Some d ->
                  (match dirty sp s cur with
                   | Some ds ->
                     (match part_runs fuel p sp ds cur inp with
                      | Some rs ->
                        let st' =
                          splice sp ds st
                            (map (fun x -> ((fst x), (fst (snd (snd x))))) rs)
                        in
                        let out' =
                          add_facts
                            (app
                              (flat_map (fun x ->
                                filter (part_is sp (fst x))
                                  (snd (snd (snd x))))
                                rs)
                              (app (proj_out sp p (outside_sel ds) d)
                                (flat_map (fun x ->
                                  proj_out sp p (at_sel (fst x)) (fst (snd x)))
                                  rs)))
                            (filter (fun f ->
                              (&&) (outside sp ds f)
                                (negb (proj_head sp p (fst f))))
                              out)
                        in
                        Some
                        (if ok inp st' out' then Some (st', out') else None)
                      | None -> None)
                   | None -> None)
                | None -> None)
             | None -> None)

(** val relax : literal list -> literal list **)

let relax ls =
  filter (fun l0 -> match l0 with
                    | LNeg (_, _) -> false
                    | _ -> true) ls

(** val relax_rule : rule -> rule **)

let relax_rule r =
  { head = r.head; head_args = r.head_args; rwhen = r.rwhen; body =
    (relax r.body); ragg = None }

(** val glob_atoms : pspec -> literal list -> (rel * pat list) list **)

let glob_atoms sp ls =
  flat_map (fun l0 ->
    match lit_atom l0 with
    | Some p ->
      let (x, ps) = p in
      (match pcol sp x with
       | Some _ -> []
       | None -> (x, ps) :: [])
    | None -> []) ls

(** val rel_runs : db -> (rel * db) list **)

let rec rel_runs = function
| [] -> []
| f :: d' ->
  (match rel_runs d' with
   | [] -> ((fst f), (f :: [])) :: []
   | p :: rs ->
     let (x, fs) = p in
     if (fun (a : string) b -> a == b || String.equal a b) (fst f) x
     then (x, (f :: fs)) :: rs
     else ((fst f), (f :: [])) :: ((x, fs) :: rs))

(** val rels_facts : (rel * db) list -> rel list -> db **)

let rels_facts runs0 xs =
  flat_map (fun xr -> if mem0 (fst xr) xs then snd xr else []) runs0

(** val rule_src : (rel * db) list -> rule -> db **)

let rule_src runs0 r =
  rels_facts runs0 (pos_rels (relax r.body))

(** val differs : env -> db -> db -> (rel * pat list) -> bool **)

let differs e d1 d0 a =
  negb
    (eqb (existsb (matches e (fst a) (snd a)) d1)
      (existsb (matches e (fst a) (snd a)) d0))

(** val inst_val : pspec -> rule -> env -> value list option **)

let inst_val sp r e =
  match body_var sp r.body with
  | Some o ->
    (match o with
     | Some l0 ->
       (match lookup e l0 with
        | Some v -> Some (v :: [])
        | None -> None)
     | None ->
       (match pcol sp r.head with
        | Some i ->
          (match nth_error r.head_args i with
           | Some e0 ->
             (match eval e e0 with
              | Some v -> Some (v :: [])
              | None -> None)
           | None -> None)
        | None -> Some []))
  | None -> None

(** val is_nil : 'a1 list -> bool **)

let is_nil = function
| [] -> true
| _ :: _ -> false

(** val opt_cat :
    value list option -> value list option -> value list option **)

let opt_cat a b =
  match a with
  | Some x -> (match b with
               | Some y -> Some (app x y)
               | None -> None)
  | None -> None

(** val rule_sel :
    pspec -> (rel * db) list -> db -> db -> rule -> (rel * pat list) list ->
    value list option **)

let rule_sel sp runs0 d1 d0 r gas =
  let gx = map fst gas in
  let d1r = filter_rel (fun x -> mem0 x gx) (fun _ -> true) d1 in
  let d0r = filter_rel (fun x -> mem0 x gx) (fun _ -> true) d0 in
  fold_left (fun acc e ->
    if existsb (differs e d1r d0r) gas
    then opt_cat (inst_val sp r e) acc
    else acc) (sols (rule_src runs0 r) (relax_rule r)) (Some [])

(** val changed : db -> db -> rel list **)

let changed d1 d0 =
  map fst (app (fresh d1 d0) (fresh d0 d1))

(** val plan :
    pspec -> (rule * (rel * pat list) list) list -> db list -> db -> db ->
    value list option **)

let plan sp rs qfs d1 d0 =
  let ch = changed d1 d0 in
  let d1c = filter_rel (fun x -> mem0 x ch) (fun _ -> true) d1 in
  let d0c = filter_rel (fun x -> mem0 x ch) (fun _ -> true) d0 in
  let cands1 =
    filter (fun rg -> existsb (fun a -> mem0 (fst a) ch) (snd rg)) rs
  in
  let need = flat_map (fun rg -> pos_rels (relax (fst rg).body)) cands1 in
  let runs0 =
    rel_runs
      (flat_map (filter_rel (fun x -> mem0 x need) (fun _ -> true))
        (app qfs (d1 :: (d0 :: []))))
  in
  fold_left (fun acc rg ->
    if existsb (fun a -> mem0 (fst a) ch) (snd rg)
    then opt_cat (rule_sel sp runs0 d1c d0c (fst rg) (snd rg)) acc
    else acc) cands1 (Some [])

(** val prep : pspec -> prog -> (rule * (rel * pat list) list) list **)

let prep sp p =
  filter (fun rg -> negb (is_nil (snd rg)))
    (map (fun r -> (r, (glob_atoms sp r.body))) (all_rules p))

(** val has_glob : pspec -> rule -> bool **)

let has_glob sp r =
  match glob_atoms sp r.body with
  | [] -> false
  | _ :: _ -> true

(** val crels : pspec -> prog -> rel list **)

let crels sp p =
  flat_map (fun r ->
    if has_glob sp r
    then filter (fun x ->
           match pcol sp x with
           | Some _ -> true
           | None -> false) (pos_rels r.body)
    else []) (all_rules p)

(** val no_part : pspec -> fact -> bool **)

let no_part sp f =
  match part_of sp f with
  | Some _ -> false
  | None -> true

(** val parts_in : pspec -> db -> value list **)

let parts_in sp fs =
  flat_map (fun f -> match part_of sp f with
                     | Some v -> v :: []
                     | None -> [])
    fs

(** val proj_parts : pspec -> prog -> db -> value list **)

let proj_parts sp p d =
  flat_map (fun r ->
    if proj_head sp p r.head
    then flat_map (fun e ->
           match inst_part sp r e with
           | Some v -> v :: []
           | None -> []) (sols d r)
    else []) (concat p.strata)

(** val quiet_glob :
    int -> prog -> pspec -> db -> (db * value list) option **)

let quiet_glob fuel p sp g =
  match tick_d fuel p g [] with
  | Some p0 ->
    let (d, p1) = p0 in
    let (st, out) = p1 in
    Some (d,
    (app (parts_in sp st)
      (app (parts_in sp out)
        (if forallb (fun f -> negb (proj_head sp p (fst f))) out
         then []
         else proj_parts sp p d))))
  | None -> None

(** val part_filter_go :
    pspec -> (value option -> bool) -> rel -> int option -> db -> db **)

let rec part_filter_go sp g last0 c = function
| [] -> []
| f :: d' ->
  let c' =
    if (fun (a : string) b -> a == b || String.equal a b) (fst f) last0
    then c
    else pcol sp (fst f)
  in
  if g (match c' with
        | Some i -> nth_error (snd f) i
        | None -> None)
  then f :: (part_filter_go sp g (fst f) c' d')
  else part_filter_go sp g (fst f) c' d'

(** val part_filter : pspec -> (value option -> bool) -> db -> db **)

let part_filter sp g d = match d with
| [] -> []
| f :: _ -> part_filter_go sp g (fst f) (pcol sp (fst f)) d

(** val globals_of : pspec -> db -> db **)

let globals_of sp st =
  part_filter sp (fun o -> match o with
                           | Some _ -> false
                           | None -> true) st

(** val quiet_part :
    int -> prog -> pspec -> rel list -> value -> db -> bool * db **)

let quiet_part fuel p sp cr q base =
  match tick_d fuel p base [] with
  | Some p0 ->
    let (d, p1) = p0 in
    let (st, out) = p1 in
    (((&&)
       ((&&)
         (db_eqb (part_filter sp (at_sel q) st)
           (part_filter sp (at_sel q) base))
         (forallb (fun f -> negb (part_is sp q f)) out))
       ((||) (forallb (fun f -> negb (proj_head sp p (fst f))) out)
         (is_nil (proj_out sp p (at_sel q) d)))),
    (part_filter sp (at_sel q)
      (filter_rel (fun x -> mem0 x cr) (fun _ -> true) d)))
  | None -> (false, [])

(** val keep_in : pspec -> value list -> fact -> bool **)

let keep_in sp r f =
  match part_of sp f with
  | Some v -> in_vals v r
  | None -> true

(** val sel_in : value list -> value option -> bool **)

let sel_in r = function
| Some v -> in_vals v r
| None -> true

(** val pl_tick :
    int -> prog -> pspec -> (rule * (rel * pat list) list) list -> bool ->
    bool -> (db * value list) option -> (value * (bool * db)) list -> db ->
    db -> value list option * (db * db) option **)

let pl_tick fuel p sp rs loc loc0 ge0 entries s inp =
  match ge0 with
  | Some p0 ->
    let (d0, extra) = p0 in
    if (&&) ((&&) loc loc0) (forallb (no_part sp) inp)
    then (match tick_d fuel p (globals_of sp s) inp with
          | Some p1 ->
            let (d1, _) = p1 in
            (match plan sp rs (map (fun e -> snd (snd e)) entries) d1 d0 with
             | Some r0 ->
               let r =
                 canon
                   (app r0
                     (app extra
                       (map fst
                         (filter (fun e -> negb (fst (snd e))) entries))))
               in
               (match tick_d fuel p (part_filter sp (sel_in r) s) inp with
                | Some p2 ->
                  let (dR, p3) = p2 in
                  let (stR, outR) = p3 in
                  let pr = filter (fun f -> proj_head sp p (fst f)) outR in
                  ((Some r), (Some
                  ((add_facts (filter (keep_in sp r) stR)
                     (part_filter sp (fun o -> negb (sel_in r o)) s)),
                  (add_facts
                    (if is_nil pr then [] else proj_out sp p (sel_in r) dR)
                    (filter (fun f ->
                      (&&) (keep_in sp r f) (negb (proj_head sp p (fst f))))
                      outR)))))
                | None -> (None, (tick fuel p s inp)))
             | None -> (None, (tick fuel p s inp)))
          | None -> (None, (tick fuel p s inp)))
    else (None, (tick fuel p s inp))
  | None -> (None, (tick fuel p s inp))

(** val rfacts : rmap -> rel -> fact list **)

let rfacts m r =
  rm_get m (VStr r)

(** val rm_set : rmap -> rel -> fact list -> rmap **)

let rm_set m r fs =
  RMap.add (VStr r) (fs, None) m

(** val rm_clear : rel list -> rmap -> rmap **)

let rm_clear rs m =
  fold_left (fun m0 r -> rm_set m0 r []) rs m

(** val facts_eqb : fact list -> fact list -> bool **)

let rec facts_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: a' ->
    (match b with
     | [] -> false
     | y :: b' -> (match fact_cmp x y with
                   | Eq -> facts_eqb a' b'
                   | _ -> false))

(** val nonempty0 : 'a1 list -> bool **)

let nonempty0 = function
| [] -> false
| _ :: _ -> true

module EntryOrder =
 struct
  type t = value * rentry

  (** val leb : t -> t -> bool **)

  let leb a b =
    match value_cmp (fst a) (fst b) with
    | Gt -> false
    | _ -> true
 end

module EntrySort = Sort(EntryOrder)

(** val rm_facts : (rel -> bool) -> rmap -> db **)

let rm_facts keep m =
  norm
    (flat_map (fun p ->
      match fst p with
      | VStr r -> if keep r then fst (snd p) else []
      | _ -> []) (EntrySort.sort (RMap.elements m)))

type splan = { sp_rules : rule list; sp_reads : rel list;
               sp_heads : rel list; sp_ix : rel list; sp_own : bool;
               sp_all : rel list }

(** val ins_rel : rel -> rel list -> rel list **)

let rec ins_rel x l0 = match l0 with
| [] -> x :: []
| y :: l' ->
  (match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
           x y with
   | Eq -> l0
   | Lt -> x :: l0
   | Gt -> y :: (ins_rel x l'))

(** val sort_rels : rel list -> rel list **)

let sort_rels l0 =
  fold_left (fun acc x -> ins_rel x acc) l0 []

(** val splan_of : rule list -> splan **)

let splan_of s =
  let rd = flat_map (fun r -> body_rels r.body) s in
  { sp_rules = s; sp_reads = rd; sp_heads = (heads s); sp_ix =
  (rules_ix_rels s); sp_own = (reads_own s); sp_all =
  (sort_rels (app rd (heads s))) }

(** val stratum_m : int -> splan -> rmap -> rmap option **)

let stratum_m fuel sp m =
  if sp.sp_own
  then (match saturate fuel sp.sp_rules (norm (flat_map (rfacts m) sp.sp_all)) with
        | Some ds ->
          Some
            (rm_add
              (filter_rel (fun x -> mem0 x sp.sp_heads) (fun _ -> true) ds) m)
        | None -> None)
  else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> None)
          (fun _ ->
          let m1 = rm_index sp.sp_ix m in
          Some (rm_add (flat_map (flat_out m1) sp.sp_rules) m1))
          fuel)

type rset = RSet.t

(** val rs_mem : rel -> rset -> bool **)

let rs_mem x s =
  RSet.mem (VStr x) s

(** val rs_add_all : rel list -> rset -> rset **)

let rs_add_all l0 s =
  fold_left (fun s0 x -> RSet.add (VStr x) s0) l0 s

(** val rs_of : rel list -> rset **)

let rs_of l0 =
  rs_add_all l0 RSet.empty

(** val dirty_in : rset option -> rel list -> bool **)

let dirty_in dirty0 rs =
  match dirty0 with
  | Some ch -> existsb (fun x -> rs_mem x ch) rs
  | None -> true

(** val run_strata_c :
    int -> splan list -> rset option -> rmap -> rmap option **)

let rec run_strata_c fuel sps dirty0 m =
  match sps with
  | [] -> Some m
  | sp :: sps' ->
    if dirty_in dirty0 sp.sp_reads
    then (match stratum_m fuel sp (rm_clear sp.sp_heads m) with
          | Some m1 ->
            let ch =
              filter (fun r -> negb (facts_eqb (rfacts m r) (rfacts m1 r)))
                sp.sp_heads
            in
            run_strata_c fuel sps' (option_map (rs_add_all ch) dirty0) m1
          | None -> None)
    else run_strata_c fuel sps' dirty0 m

(** val keep_of : rule -> (string list * literal list) option **)

let keep_of r =
  match r.ragg with
  | Some _ -> None
  | None ->
    (match r.body with
     | [] -> None
     | l0 :: b ->
       (match l0 with
        | LPos (x, ps) ->
          (match pvars ps with
           | Some xs ->
             (match evars r.head_args with
              | Some ys ->
                if (&&)
                     ((&&)
                       ((&&)
                         ((fun (a : string) b -> a == b || String.equal a b)
                           r.head x)
                         (distinct xs))
                       (negb (existsb is_bind b)))
                     (if list_eq_dec String.equal xs ys then true else false)
                then Some (xs, b)
                else None
              | None -> None)
           | None -> None)
        | _ -> None))

(** val is_neg : literal -> bool **)

let is_neg = function
| LNeg (_, _) -> true
| _ -> false

(** val cand_rules : rel -> string list -> literal list -> rule list **)

let cand_rules x xs b =
  flat_map (fun l0 ->
    match l0 with
    | LNeg (y, ps) ->
      (mkRule x (map (fun x0 -> EVar x0) xs) Next ((LPos (y, ps)) :: ((LPos
        (x, (map (fun x0 -> PVar x0) xs))) :: []))) :: []
    | _ -> []) b

type kmode =
| KAll
| KAnti of rule list
| KScan

type nplan = { np_rel : rel; np_keeps : (string list * literal list) list;
               np_gens : rule list; np_mode : kmode }

(** val mode_of : rel -> (string list * literal list) list -> kmode **)

let mode_of x ks =
  if existsb (fun k -> negb (nonempty0 (snd k))) ks
  then KAll
  else (match find (fun k -> forallb is_neg (snd k)) ks with
        | Some p -> let (xs, b) = p in KAnti (cand_rules x xs b)
        | None -> KScan)

(** val nplan_of : rule list -> rel -> nplan **)

let nplan_of rs x =
  let rx =
    filter (fun r ->
      (fun (a : string) b -> a == b || String.equal a b) r.head x) rs
  in
  let ks =
    flat_map (fun r -> match keep_of r with
                       | Some k -> k :: []
                       | None -> []) rx
  in
  let gs =
    filter (fun r -> match keep_of r with
                     | Some _ -> false
                     | None -> true) rx
  in
  { np_rel = x; np_keeps = ks; np_gens = gs; np_mode = (mode_of x ks) }

(** val keep_holds : rmap -> fact -> (string list * literal list) -> bool **)

let keep_holds m f k =
  match match_pats [] (map (fun x -> PVar x) (fst k)) (snd f) with
  | Some e ->
    nonempty0
      (eval_body_ix (ix_rels (fst k) (snd k)) (body_rels (snd k)) { ix_map =
        m; ix_srels = [] } [] (snd k) e)
  | None -> false

(** val in_rmap : rmap -> fact -> bool **)

let in_rmap m f =
  existsb (fact_eqb f) (rm_first m (first_key f))

(** val rel_delta : rmap -> nplan -> db * db **)

let rel_delta m np =
  let gen0 = norm (flat_map (flat_out m) np.np_gens) in
  let added0 = filter (fun f -> negb (in_rmap m f)) gen0 in
  let lost0 = fun f -> negb (existsb (keep_holds m f) np.np_keeps) in
  let removed0 =
    match np.np_mode with
    | KAll -> []
    | KAnti cs -> fresh (filter lost0 (norm (flat_map (flat_out m) cs))) gen0
    | KScan -> fresh (filter lost0 (norm (rfacts m np.np_rel))) gen0
  in
  (added0, removed0)

(** val next_one :
    rmap -> (((rmap * db) * db) * rel list) -> nplan ->
    ((rmap * db) * db) * rel list **)

let next_one m st np =
  let (p, ch) = st in
  let (p0, rm) = p in
  let (acc, ad) = p0 in
  let (a, r) = rel_delta m np in
  if (||) (nonempty0 a) (nonempty0 r)
  then ((((rm_set acc np.np_rel
            (fst (merge0 a (fresh (norm (rfacts m np.np_rel)) r)))),
         (app a ad)), (app r rm)), (np.np_rel :: ch))
  else (((acc, ad), rm), ch)

(** val next_step :
    rmap -> nplan list -> rmap -> ((rmap * db) * db) * rel list **)

let next_step m nps acc =
  fold_left (next_one m) nps (((acc, []), []), [])

type pstate = { ps_map : rmap; ps_dirty : rel list option }

(** val pst_init : db -> pstate **)

let pst_init s =
  { ps_map = (build_rmap s); ps_dirty = None }

type iplan = { ip_prog : prog; ip_ok : bool; ip_strata : splan list;
               ip_hs : rel list; ip_nh : rel list; ip_next : nplan list;
               ip_nix : rel list; ip_outs : rel list }

(** val strata_sep : rule list list -> rel list -> bool **)

let rec strata_sep ss nh =
  match ss with
  | [] -> true
  | s :: ss' ->
    let later = flat_map heads ss' in
    (&&)
      ((&&)
        (forallb (fun h -> (&&) (negb (mem0 h later)) (negb (mem0 h nh)))
          (heads s))
        (forallb (fun x -> negb (mem0 x later))
          (flat_map (fun r -> body_rels r.body) s)))
      (strata_sep ss' nh)

(** val uniq : rel list -> rel list **)

let rec uniq = function
| [] -> []
| x :: l' -> if mem0 x l' then uniq l' else x :: (uniq l')

(** val iplan_of : prog -> iplan **)

let iplan_of p =
  let nh = uniq (heads p.next_rules) in
  let nps = map (nplan_of p.next_rules) nh in
  let cands1 =
    flat_map (fun np ->
      match np.np_mode with
      | KAll -> []
      | KAnti cs -> cs
      | KScan -> []) nps
  in
  { ip_prog = p; ip_ok = (strata_sep p.strata nh); ip_strata =
  (map splan_of p.strata); ip_hs = (flat_map heads p.strata); ip_nh = nh;
  ip_next = nps; ip_nix = (app nh (rules_ix_rels (app p.next_rules cands1)));
  ip_outs =
  (filter (fun x -> has_role p.decls Output (x, []))
    (map (fun r -> r.rname) p.decls)) }

(** val fact_rels : db -> rel list **)

let fact_rels fs =
  uniq (map fst fs)

(** val pst_db : iplan -> pstate -> db **)

let pst_db pl ps =
  match ps.ps_dirty with
  | Some _ -> rm_facts (fun r -> negb (mem0 r pl.ip_hs)) ps.ps_map
  | None -> rm_facts (fun _ -> true) ps.ps_map

(** val itick_full :
    iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option **)

let itick_full pl fuel ps inputs =
  let s = pst_db pl ps in
  (match tick fuel pl.ip_prog s inputs with
   | Some p ->
     let (s', outs) = p in
     Some ((((pst_init s'), (fresh s' s)), (fresh s s')), outs)
   | None -> None)

(** val itick_ok : iplan -> pstate -> db -> bool **)

let itick_ok pl ps inputs =
  (&&)
    ((&&) pl.ip_ok
      (negb
        (existsb (fun r -> (||) (mem0 r pl.ip_hs) (mem0 r pl.ip_nh))
          (fact_rels inputs))))
    (match ps.ps_dirty with
     | Some _ -> true
     | None ->
       negb (existsb (fun r -> nonempty0 (rfacts ps.ps_map r)) pl.ip_hs))

(** val junk_of : iplan -> pstate -> rel list **)

let junk_of pl ps =
  match ps.ps_dirty with
  | Some _ -> []
  | None ->
    filter (fun r ->
      (&&) (negb (mem0 r pl.ip_nh)) (nonempty0 (rfacts ps.ps_map r)))
      (RMap.fold (fun k _ acc -> match k with
                                 | VStr r -> r :: acc
                                 | _ -> acc)
        ps.ps_map [])

(** val itick_go :
    iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option **)

let itick_go pl fuel ps inputs =
  let irs = fact_rels inputs in
  let junk = junk_of pl ps in
  (match run_strata_c fuel pl.ip_strata
           (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty)
           (rm_add inputs ps.ps_map) with
   | Some mf ->
     let m1 = rm_index pl.ip_nix mf in
     let (p, ch) = next_step m1 pl.ip_next m1 in
     let (p0, rm) = p in
     let (m2, ad) = p0 in
     Some ((({ ps_map = (rm_clear (app junk irs) m2); ps_dirty = (Some
     (app junk (app ch irs))) }, (norm ad)),
     (norm (app (flat_map (rfacts ps.ps_map) junk) rm))),
     (norm (flat_map (rfacts mf) pl.ip_outs)))
   | None -> None)

(** val itick :
    iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option **)

let itick pl fuel ps inputs =
  if itick_ok pl ps inputs
  then itick_go pl fuel ps inputs
  else itick_full pl fuel ps inputs

(** val escoped : string list -> expr -> bool **)

let rec escoped b = function
| EVar x -> mem0 x b
| EUn (_, a) -> escoped b a
| EBin (_, a, b0) -> (&&) (escoped b a) (escoped b b0)
| EPair (a, b0) -> (&&) (escoped b a) (escoped b b0)
| EFst a -> escoped b a
| ESnd a -> escoped b a
| EInl (_, a) -> escoped b a
| EInr (_, a) -> escoped b a
| ECase (a, x, l0, y, r) ->
  (&&) ((&&) (escoped b a) (escoped (x :: b) l0)) (escoped (y :: b) r)
| EIf (c, a, b0) -> (&&) ((&&) (escoped b c) (escoped b a)) (escoped b b0)
| ELet (x, a, b0) -> (&&) (escoped b a) (escoped (x :: b) b0)
| ECons (h, t0) -> (&&) (escoped b h) (escoped b t0)
| EFold (l0, i, x, acc, b0) ->
  (&&) ((&&) (escoped b l0) (escoped b i)) (escoped (x :: (acc :: b)) b0)
| _ -> true

(** val bscoped : string list -> literal list -> string list option **)

let rec bscoped b = function
| [] -> Some b
| l0 :: ls' ->
  (match l0 with
   | LPos (_, ps) -> bscoped (app (pat_vars ps) b) ls'
   | LNeg (_, ps) ->
     if forallb (fun x -> mem0 x b) (pat_vars ps) then bscoped b ls' else None
   | LBind (x, e) ->
     if (&&) (negb (mem0 x b)) (escoped b e)
     then bscoped (x :: b) ls'
     else None
   | LGuard e -> if escoped b e then bscoped b ls' else None
   | LIn (x, e) ->
     if (&&) (negb (mem0 x b)) (escoped b e)
     then bscoped (x :: b) ls'
     else None)

(** val hpat : expr -> pat **)

let hpat = function
| EVar x -> PVar x
| EConst (c, _) -> PConst c
| _ -> PWild

(** val rule_scoped : rule -> bool **)

let rule_scoped r =
  match bscoped [] r.body with
  | Some b -> forallb (escoped b) r.head_args
  | None -> false

(** val ivm_ok : rule -> bool **)

let ivm_ok r =
  (&&) (match r.ragg with
        | Some _ -> false
        | None -> true) (rule_scoped r)

(** val evd_c :
    (env -> rel -> pat list -> fact list) -> db -> int option -> literal list
    -> env -> env list **)

let rec evd_c cU dl i ls e =
  let nx =
    match i with
    | Some n0 ->
      ((fun fO fS n -> if n=0 then fO () else fS (n-1))
         (fun _ -> None)
         (fun k -> Some k)
         n0)
    | None -> None
  in
  (match ls with
   | [] -> e :: []
   | l0 :: ls' ->
     (match l0 with
      | LPos (r, ps) ->
        flat_map (fun f ->
          if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
          then (match match_pats e ps (snd f) with
                | Some e' -> evd_c cU dl nx ls' e'
                | None -> [])
          else [])
          (match i with
           | Some n0 ->
             ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> dl)
                (fun _ -> cU e r ps)
                n0)
           | None -> cU e r ps)
      | LNeg (r, ps) ->
        (match i with
         | Some n0 ->
           ((fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              if existsb (matches e r ps) dl
              then evd_c cU dl None ls' e
              else [])
              (fun _ -> evd_c cU dl nx ls' e)
              n0)
         | None -> evd_c cU dl nx ls' e)
      | LBind (x, e0) ->
        (match eval e e0 with
         | Some v -> evd_c cU dl nx ls' ((x, v) :: e)
         | None -> [])
      | LGuard e0 ->
        (match eval e e0 with
         | Some v ->
           (match v with
            | VBool b -> if b then evd_c cU dl nx ls' e else []
            | _ -> [])
         | None -> [])
      | LIn (x, e0) ->
        (match eval e e0 with
         | Some l1 ->
           flat_map (fun v -> evd_c cU dl nx ls' ((x, v) :: e)) (elems l1)
         | None -> [])))

(** val cands_rm : rmap -> env -> rel -> pat list -> fact list **)

let cands_rm m e r = function
| [] -> rm_get m (VStr r)
| p0 :: _ ->
  (match bound_val e p0 with
   | Some v -> rm_first m (VPair ((VStr r), v))
   | None -> rm_get m (VStr r))

(** val cU2 : rmap -> rmap -> env -> rel -> pat list -> fact list **)

let cU2 p m e r ps =
  app (cands_rm p e r ps) (cands_rm m e r ps)

(** val dl_of : rmap -> rmap -> rel list -> db **)

let dl_of p m chs0 =
  flat_map (fun x ->
    let o = norm (rm_get p (VStr x)) in
    let n0 = norm (rm_get m (VStr x)) in app (fresh o n0) (fresh n0 o)) chs0

(** val recheck_m : rmap -> rule -> fact -> bool **)

let recheck_m m r h =
  (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst h) r.head)
    (match match_pats [] (map hpat r.head_args) (snd h) with
     | Some e0 ->
       existsb (fun f ->
         match eval_exprs f r.head_args with
         | Some vs -> vals_eqb vs (snd h)
         | None -> false)
         (eval_body_ix (body_rels r.body) (body_rels r.body) { ix_map = m;
           ix_srels = [] } [] r.body e0)
     | None -> false)

(** val cand_rule_s : rmap -> rmap -> db -> rel list -> rule -> db **)

let cand_rule_s p m dl chs0 r =
  flat_map (fun k ->
    match nth_error r.body k with
    | Some l0 ->
      (match l0 with
       | LPos (x, ps) ->
         if mem0 x chs0
         then flat_map (fun f ->
                if (fun (a : string) b -> a == b || String.equal a b) 
                     (fst f) x
                then (match match_pats [] ps (snd f) with
                      | Some e0 ->
                        plain_of (evd_c (cU2 p m) dl (Some k) r.body e0) r
                      | None -> [])
                else []) dl
         else []
       | LNeg (x, ps) ->
         if mem0 x chs0
         then flat_map (fun f ->
                if (fun (a : string) b -> a == b || String.equal a b) 
                     (fst f) x
                then (match match_pats [] ps (snd f) with
                      | Some e0 ->
                        plain_of (evd_c (cU2 p m) dl (Some k) r.body e0) r
                      | None -> [])
                else []) dl
         else []
       | _ -> [])
    | None -> []) (seq 0 (length r.body))

(** val ivm_out_cs : rmap -> rule list -> db -> db -> db **)

let ivm_out_cs m rs o c =
  fst
    (merge0 (filter (fun h -> existsb (fun r -> recheck_m m r h) rs) c)
      (fresh (norm o) c))

(** val ivm_agg_ok : rule -> bool **)

let ivm_agg_ok r =
  match r.ragg with
  | Some e ->
    (match bscoped [] r.body with
     | Some b -> (&&) (forallb (escoped b) r.head_args) (escoped b e)
     | None -> false)
  | None -> false

(** val grp_vals : env list -> rule -> expr -> value list -> value list **)

let grp_vals sl r e k =
  flat_map (fun f ->
    match eval_exprs f r.head_args with
    | Some k1 ->
      (match eval f e with
       | Some v -> if vals_eqb k1 k then v :: [] else []
       | None -> [])
    | None -> []) sl

(** val grp_fact : rel -> value list -> value list -> db **)

let grp_fact h k vs = match vs with
| [] -> []
| _ :: _ -> (h, (app k ((list_to_value (canon vs)) :: []))) :: []

(** val regroup_m : rmap -> rule -> expr -> value list -> db **)

let regroup_m m r e k =
  match match_pats [] (map hpat r.head_args) k with
  | Some e0 ->
    grp_fact r.head k
      (grp_vals
        (eval_body_ix (body_rels r.body) (body_rels r.body) { ix_map = m;
          ix_srels = [] } [] r.body e0)
        r e k)
  | None -> []

(** val key_set : db -> ValueSet.t **)

let key_set c =
  fold_left (fun s c0 -> ValueSet.add (list_to_value (snd c0)) s) c
    ValueSet.empty

(** val ivm_agg_out_cs : rmap -> rule -> expr -> db -> db -> db **)

let ivm_agg_out_cs m r e o c =
  let s = key_set c in
  app
    (filter (fun f ->
      negb
        (ValueSet.mem (list_to_value (firstn (length r.head_args) (snd f))) s))
      o)
    (flat_map (fun c0 -> regroup_m m r e (snd c0)) c)

(** val slot_of : string list -> string -> int option **)

let rec slot_of cx x =
  match cx with
  | [] -> None
  | y :: cx' ->
    if (fun (a : string) b -> a == b || String.equal a b) x y
    then Some 0
    else option_map (fun x0 -> Stdlib.Int.succ x0) (slot_of cx' x)

type cexpr =
| CVar of int
| CNone
| CConst of value
| CUn of unop * cexpr
| CBin of binop * cexpr * cexpr
| CPair of cexpr * cexpr
| CFst of cexpr
| CSnd of cexpr
| CInl of cexpr
| CInr of cexpr
| CCase of cexpr * cexpr * cexpr
| CIf of cexpr * cexpr * cexpr
| CLet of cexpr * cexpr
| CNil
| CCons of cexpr * cexpr
| CFold of cexpr * cexpr * cexpr

(** val ceval : value list -> cexpr -> value option **)

let rec ceval sv = function
| CVar i -> nth_error sv i
| CNone -> None
| CConst v -> Some v
| CUn (o, a) ->
  (match ceval sv a with
   | Some va -> eval_unop o va
   | None -> None)
| CBin (o, a, b) ->
  (match ceval sv a with
   | Some va ->
     (match ceval sv b with
      | Some vb -> eval_binop o va vb
      | None -> None)
   | None -> None)
| CPair (a, b) ->
  (match ceval sv a with
   | Some va ->
     (match ceval sv b with
      | Some vb -> Some (VPair (va, vb))
      | None -> None)
   | None -> None)
| CFst a ->
  (match ceval sv a with
   | Some v -> (match v with
                | VPair (va, _) -> Some va
                | _ -> None)
   | None -> None)
| CSnd a ->
  (match ceval sv a with
   | Some v -> (match v with
                | VPair (_, vb) -> Some vb
                | _ -> None)
   | None -> None)
| CInl a -> (match ceval sv a with
             | Some va -> Some (VInl va)
             | None -> None)
| CInr a -> (match ceval sv a with
             | Some va -> Some (VInr va)
             | None -> None)
| CCase (a, l0, r) ->
  (match ceval sv a with
   | Some v0 ->
     (match v0 with
      | VInl v -> ceval (v :: sv) l0
      | VInr v -> ceval (v :: sv) r
      | _ -> None)
   | None -> None)
| CIf (c, a, b) ->
  (match ceval sv c with
   | Some v ->
     (match v with
      | VBool b0 -> if b0 then ceval sv a else ceval sv b
      | _ -> None)
   | None -> None)
| CLet (a, b) ->
  (match ceval sv a with
   | Some va -> ceval (va :: sv) b
   | None -> None)
| CNil -> Some VNil
| CCons (h, t0) ->
  (match ceval sv h with
   | Some vh ->
     (match ceval sv t0 with
      | Some vt -> Some (VCons (vh, vt))
      | None -> None)
   | None -> None)
| CFold (l0, i, b) ->
  (match ceval sv l0 with
   | Some vl ->
     (match ceval sv i with
      | Some vi ->
        let rec go = function
        | VNil -> Some vi
        | VCons (h, t0) ->
          (match go t0 with
           | Some va -> ceval (h :: (va :: sv)) b
           | None -> None)
        | _ -> None
        in go vl
      | None -> None)
   | None -> None)

(** val cexp : string list -> expr -> cexpr **)

let rec cexp cx = function
| EVar x -> (match slot_of cx x with
             | Some i -> CVar i
             | None -> CNone)
| EConst (v, _) -> CConst v
| EUn (o, a) -> CUn (o, (cexp cx a))
| EBin (o, a, b) -> CBin (o, (cexp cx a), (cexp cx b))
| EPair (a, b) -> CPair ((cexp cx a), (cexp cx b))
| EFst a -> CFst (cexp cx a)
| ESnd a -> CSnd (cexp cx a)
| EInl (_, a) -> CInl (cexp cx a)
| EInr (_, a) -> CInr (cexp cx a)
| ECase (a, x, l0, y, r) ->
  CCase ((cexp cx a), (cexp (x :: cx) l0), (cexp (y :: cx) r))
| EIf (c, a, b) -> CIf ((cexp cx c), (cexp cx a), (cexp cx b))
| ELet (x, a, b) -> CLet ((cexp cx a), (cexp (x :: cx) b))
| ENil _ -> CNil
| ECons (h, t0) -> CCons ((cexp cx h), (cexp cx t0))
| EFold (l0, i, x, acc, b) ->
  CFold ((cexp cx l0), (cexp cx i), (cexp (x :: (acc :: cx)) b))

(** val ceval_list : value list -> cexpr list -> value list option **)

let rec ceval_list sv = function
| [] -> Some []
| e :: es' ->
  (match ceval sv e with
   | Some v ->
     (match ceval_list sv es' with
      | Some vs -> Some (v :: vs)
      | None -> None)
   | None -> None)

type colop =
| OSkip
| OConst of value
| OSlot of int
| OBind

(** val exec_cols :
    colop list -> value list -> value list -> value list option **)

let rec exec_cols os sv vs =
  match os with
  | [] -> (match vs with
           | [] -> Some sv
           | _ :: _ -> None)
  | o :: os' ->
    (match vs with
     | [] -> None
     | v :: vs' ->
       (match o with
        | OSkip -> exec_cols os' sv vs'
        | OConst c -> if value_eqb c v then exec_cols os' sv vs' else None
        | OSlot i ->
          (match nth_error sv i with
           | Some v' -> if value_eqb v' v then exec_cols os' sv vs' else None
           | None -> None)
        | OBind -> exec_cols os' (v :: sv) vs'))

(** val ccols : string list -> pat list -> colop list * string list **)

let rec ccols cx = function
| [] -> ([], cx)
| p :: ps' ->
  (match p with
   | PVar x ->
     (match slot_of cx x with
      | Some i -> let (os, cx') = ccols cx ps' in (((OSlot i) :: os), cx')
      | None -> let (os, cx') = ccols (x :: cx) ps' in ((OBind :: os), cx'))
   | PWild -> let (os, cx') = ccols cx ps' in ((OSkip :: os), cx')
   | PConst c -> let (os, cx') = ccols cx ps' in (((OConst c) :: os), cx'))

type kref =
| KNone
| KConst of value
| KSlot of int

(** val kval : value list -> kref -> value option **)

let kval sv = function
| KNone -> None
| KConst c -> Some c
| KSlot i -> nth_error sv i

(** val ckey : rel list -> string list -> rel -> pat list -> kref **)

let ckey rels cx r ps =
  if mem0 r rels
  then (match ps with
        | [] -> KNone
        | p :: _ ->
          (match p with
           | PVar x ->
             (match slot_of cx x with
              | Some i -> KSlot i
              | None -> KNone)
           | PWild -> KNone
           | PConst c -> KConst c))
  else KNone

type pstep =
| PScan of rel * kref * colop list
| PNot of rel * kref * colop list
| PLet of cexpr
| PIf of cexpr
| PIn of cexpr

type pplan = pstep list

(** val pcands : rmap -> value list -> rel -> kref -> fact list **)

let pcands m sv r k =
  match kval sv k with
  | Some v -> rm_first m (VPair ((VStr r), v))
  | None -> rm_get m (VStr r)

(** val matches_c : rel -> colop list -> value list -> fact -> bool **)

let matches_c r os sv f =
  (&&) ((fun (a : string) b -> a == b || String.equal a b) (fst f) r)
    (match exec_cols os sv (snd f) with
     | Some _ -> true
     | None -> false)

(** val exec : rmap -> pplan -> value list -> value list list **)

let rec exec m p sv =
  match p with
  | [] -> sv :: []
  | p0 :: p' ->
    (match p0 with
     | PScan (r, k, os) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match exec_cols os sv (snd f) with
               | Some sv' -> exec m p' sv'
               | None -> [])
         else []) (pcands m sv r k)
     | PNot (r, k, os) ->
       if existsb (matches_c r os sv) (pcands m sv r k)
       then []
       else exec m p' sv
     | PLet e ->
       (match ceval sv e with
        | Some v -> exec m p' (v :: sv)
        | None -> [])
     | PIf e ->
       (match ceval sv e with
        | Some v ->
          (match v with
           | VBool b -> if b then exec m p' sv else []
           | _ -> [])
        | None -> [])
     | PIn e ->
       (match ceval sv e with
        | Some l0 -> flat_map (fun v -> exec m p' (v :: sv)) (elems l0)
        | None -> []))

(** val cbody :
    rel list -> string list -> literal list -> pplan * string list **)

let rec cbody rels cx = function
| [] -> ([], cx)
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     let (os, cx1) = ccols cx ps in
     let (p, cx2) = cbody rels cx1 ls' in
     (((PScan (r, (ckey rels cx r ps), os)) :: p), cx2)
   | LNeg (r, ps) ->
     let (p, cx2) = cbody rels cx ls' in
     (((PNot (r, (ckey rels cx r ps), (fst (ccols cx ps)))) :: p), cx2)
   | LBind (x, e) ->
     let (p, cx2) = cbody rels (x :: cx) ls' in
     (((PLet (cexp cx e)) :: p), cx2)
   | LGuard e ->
     let (p, cx2) = cbody rels cx ls' in (((PIf (cexp cx e)) :: p), cx2)
   | LIn (x, e) ->
     let (p, cx2) = cbody rels (x :: cx) ls' in
     (((PIn (cexp cx e)) :: p), cx2))

type prule = { pr_head : rel; pr_copy : (rel * int) option; pr_plan : 
               pplan; pr_args : cexpr list; pr_agg : cexpr option;
               pr_ivm : bool; pr_join : bool }

(** val compile_rule : rule -> prule **)

let compile_rule r =
  let (p, cx) = cbody (ix_rels [] r.body) [] r.body in
  { pr_head = r.head; pr_copy = (copy_of r); pr_plan = p; pr_args =
  (map (cexp cx) r.head_args); pr_agg = (option_map (cexp cx) r.ragg);
  pr_ivm = (ivm_ok r); pr_join =
  ((||)
    ((||)
      ((||)
        (match body_rels r.body with
         | [] -> false
         | _ :: l0 -> (match l0 with
                       | [] -> false
                       | _ :: _ -> true))
        (negb (forallb copy_arg r.head_args)))
      (existsb is_bind r.body))
    (match r.ragg with
     | Some _ -> true
     | None -> false)) }

(** val heads_out : prule -> value list list -> db **)

let heads_out pr sl =
  match pr.pr_agg with
  | Some ce ->
    apply_agg_ps pr.pr_head
      (flat_map (fun sv ->
        match ceval_list sv pr.pr_args with
        | Some k ->
          (match ceval sv ce with
           | Some v -> (k, v) :: []
           | None -> [])
        | None -> []) sl)
  | None ->
    flat_map (fun sv ->
      match ceval_list sv pr.pr_args with
      | Some vs -> (pr.pr_head, vs) :: []
      | None -> []) sl

type rstep =
| RScan of rel * rentry option * kref * colop list
| RNot of rel * rentry option * kref * colop list
| RLet of cexpr
| RIf of cexpr
| RIn of cexpr

(** val resolve_plan : rmap -> pplan -> rstep list **)

let resolve_plan m p =
  map (fun st ->
    match st with
    | PScan (r, k, os) -> RScan (r, (RMap.find (VStr r) m), k, os)
    | PNot (r, k, os) -> RNot (r, (RMap.find (VStr r) m), k, os)
    | PLet e -> RLet e
    | PIf e -> RIf e
    | PIn e -> RIn e) p

(** val ecands : rentry option -> value list -> rel -> kref -> fact list **)

let ecands e sv r k =
  match kval sv k with
  | Some v ->
    (match e with
     | Some r0 ->
       let (fs, o) = r0 in
       (match o with
        | Some ki -> kix_find (VPair ((VStr r), v)) ki
        | None ->
          filter (fun f -> value_eqb (first_key f) (VPair ((VStr r), v))) fs)
     | None -> [])
  | None -> (match e with
             | Some r0 -> let (fs, _) = r0 in fs
             | None -> [])

(** val rexec : rstep list -> value list -> value list list **)

let rec rexec p sv =
  match p with
  | [] -> sv :: []
  | r0 :: p' ->
    (match r0 with
     | RScan (r, e, k, os) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match exec_cols os sv (snd f) with
               | Some sv' -> rexec p' sv'
               | None -> [])
         else []) (ecands e sv r k)
     | RNot (r, e, k, os) ->
       if existsb (matches_c r os sv) (ecands e sv r k)
       then []
       else rexec p' sv
     | RLet e ->
       (match ceval sv e with
        | Some v -> rexec p' (v :: sv)
        | None -> [])
     | RIf e ->
       (match ceval sv e with
        | Some v ->
          (match v with
           | VBool b -> if b then rexec p' sv else []
           | _ -> [])
        | None -> [])
     | RIn e ->
       (match ceval sv e with
        | Some l0 -> flat_map (fun v -> rexec p' (v :: sv)) (elems l0)
        | None -> []))

(** val entry_empty : rentry option -> bool **)

let entry_empty = function
| Some r ->
  let (l0, o) = r in
  (match l0 with
   | [] ->
     (match o with
      | Some k ->
        (match k with
         | IxTree (t0, rest) ->
           (match t0 with
            | IxLeaf -> (match rest with
                         | [] -> true
                         | _ :: _ -> false)
            | IxNode (_, _, _, _) -> false)
         | IxRuns _ -> false)
      | None -> true)
   | _ :: _ -> false)
| None -> true

(** val rp_empty : rstep list -> bool **)

let rp_empty p =
  existsb (fun st ->
    match st with
    | RScan (_, e, _, _) -> entry_empty e
    | _ -> false) p

(** val plan_out : rmap -> prule -> db **)

let plan_out m pr =
  match pr.pr_copy with
  | Some p ->
    let (x, n0) = p in
    filter (fun f -> (=) (length (snd f)) n0) (rm_get m (VStr x))
  | None ->
    let rp = resolve_plan m pr.pr_plan in
    if rp_empty rp then [] else heads_out pr (rexec rp [])

type xstep =
| XScan of rel * kref * bool * colop list
| XNot of rel * kref * bool * colop list
| XLet of cexpr
| XIf of cexpr
| XIn of cexpr

(** val xcands :
    index -> db -> value list -> rel -> kref -> bool -> fact list **)

let xcands ix d sv r k sr =
  match kval sv k with
  | Some v -> ix_find (VPair ((VStr r), v)) ix
  | None -> if sr then rel_find r ix else d

(** val xexec : index -> db -> xstep list -> value list -> value list list **)

let rec xexec ix d p sv =
  match p with
  | [] -> sv :: []
  | x :: p' ->
    (match x with
     | XScan (r, k, sr, os) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match exec_cols os sv (snd f) with
               | Some sv' -> xexec ix d p' sv'
               | None -> [])
         else []) (xcands ix d sv r k sr)
     | XNot (r, k, sr, os) ->
       if existsb (matches_c r os sv) (xcands ix d sv r k sr)
       then []
       else xexec ix d p' sv
     | XLet e ->
       (match ceval sv e with
        | Some v -> xexec ix d p' (v :: sv)
        | None -> [])
     | XIf e ->
       (match ceval sv e with
        | Some v ->
          (match v with
           | VBool b -> if b then xexec ix d p' sv else []
           | _ -> [])
        | None -> [])
     | XIn e ->
       (match ceval sv e with
        | Some l0 -> flat_map (fun v -> xexec ix d p' (v :: sv)) (elems l0)
        | None -> []))

(** val xbody :
    rel list -> rel list -> string list -> literal list -> xstep
    list * string list **)

let rec xbody rels srels cx = function
| [] -> ([], cx)
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     let (os, cx1) = ccols cx ps in
     let (p, cx2) = xbody rels srels cx1 ls' in
     (((XScan (r, (ckey rels cx r ps), (mem0 r srels), os)) :: p), cx2)
   | LNeg (r, ps) ->
     let (p, cx2) = xbody rels srels cx ls' in
     (((XNot (r, (ckey rels cx r ps), (mem0 r srels),
     (fst (ccols cx ps)))) :: p), cx2)
   | LBind (x, e) ->
     let (p, cx2) = xbody rels srels (x :: cx) ls' in
     (((XLet (cexp cx e)) :: p), cx2)
   | LGuard e ->
     let (p, cx2) = xbody rels srels cx ls' in (((XIf (cexp cx e)) :: p), cx2)
   | LIn (x, e) ->
     let (p, cx2) = xbody rels srels (x :: cx) ls' in
     (((XIn (cexp cx e)) :: p), cx2))

type xrule = { xr_rule : rule; xr_plan : xstep list; xr_args : cexpr list;
               xr_agg : cexpr option }

(** val xcompile : rel list -> rel list -> rule -> xrule **)

let xcompile rels srels r =
  let rels' = filter (fun x -> mem0 x rels) (ix_rels [] r.body) in
  let srels' = filter (fun x -> mem0 x srels) (body_rels r.body) in
  let (p, cx) = xbody rels' srels' [] r.body in
  { xr_rule = r; xr_plan = p; xr_args = (map (cexp cx) r.head_args); xr_agg =
  (option_map (cexp cx) r.ragg) }

(** val xheads : xrule -> value list list -> db **)

let xheads xr sl =
  match xr.xr_agg with
  | Some ce ->
    apply_agg_ps xr.xr_rule.head
      (flat_map (fun sv ->
        match ceval_list sv xr.xr_args with
        | Some k ->
          (match ceval sv ce with
           | Some v -> (k, v) :: []
           | None -> [])
        | None -> []) sl)
  | None ->
    flat_map (fun sv ->
      match ceval_list sv xr.xr_args with
      | Some vs -> (xr.xr_rule.head, vs) :: []
      | None -> []) sl

(** val xout : index -> db -> xrule -> db **)

let xout ix src xr =
  match copy_of xr.xr_rule with
  | Some p -> let (x, n0) = p in copy_out_ix ix src x n0
  | None -> xheads xr (xexec ix src xr.xr_plan [])

(** val xfall : xstep list -> rel list **)

let xfall p =
  flat_map (fun st ->
    match st with
    | XScan (r, _, sr, _) -> if sr then [] else r :: []
    | XNot (r, _, sr, _) -> if sr then [] else r :: []
    | _ -> []) p

(** val xlean : rule list -> rel list -> xrule -> bool **)

let xlean rs srels xr =
  match copy_of xr.xr_rule with
  | Some p -> let (x, _) = p in (||) (mem0 x srels) (negb (frozen_rel rs x))
  | None -> forallb (fun x -> negb (frozen_rel rs x)) (xfall xr.xr_plan)

type srule = { sr_x : xrule; sr_frozen : bool; sr_linear : bool;
               sr_lean : bool }

(** val scompile : rule list -> rel list -> rel list -> rule -> srule **)

let scompile rs rels srels r =
  let xr = xcompile rels srels r in
  { sr_x = xr; sr_frozen = (body_frozen rs r); sr_linear = (linear rs r);
  sr_lean = (xlean rs srels xr) }

(** val contrib_x : index -> db -> db option -> db -> srule -> db option **)

let contrib_x ix frz delta own s =
  let src = if s.sr_lean then own else app own frz in
  (match delta with
   | Some dl ->
     if s.sr_frozen
     then None
     else Some
            (xout ix
              (if s.sr_linear
               then if s.sr_lean then dl else app dl frz
               else src)
              s.sr_x)
   | None -> Some (xout ix src s.sr_x))

(** val sn_stepx :
    (srule -> db option) -> ((db * bool) * db) -> srule -> (db * bool) * db **)

let sn_stepx c st s =
  match c s with
  | Some x ->
    let (p, nd) = st in
    let (l0, ch) = p in
    let out = norm x in
    let (l', ch') = merge0 out l0 in
    ((l', ((||) ch ch')), (app (fresh out l0) nd))
  | None -> st

(** val sat_split_x :
    int -> index -> srule list -> db -> db option -> db -> db option **)

let rec sat_split_x fuel ix srs frz delta own =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun n0 ->
    let (p, nd) =
      fold_left (sn_stepx (contrib_x ix frz delta own)) srs ((own, false), [])
    in
    let (own', ch) = p in
    if ch
    then sat_split_x n0 ix srs frz (Some nd) own'
    else Some (fst (merge0 own frz)))
    fuel

(** val saturate_x : int -> rule list -> db -> db option **)

let saturate_x fuel rs d =
  let rels = stratum_ix_rels rs in
  let ix = build_index rels (stratum_rd_rels rs) d in
  if reads_own rs
  then if sorted_b d
       then sat_split_x fuel ix (map (scompile rs rels ix.ix_srels) rs)
              (filter_rel (frozen_rel rs) (fun _ -> true) d) None
              (filter_rel (fun x -> negb (frozen_rel rs x)) (fun _ -> true) d)
       else saturate_ref fuel rs d
  else sat_loop fuel rels ix rs [] None d

(** val stratum_mp : int -> splan -> prule list -> rmap -> rmap option **)

let stratum_mp fuel sp prs m =
  if sp.sp_own
  then (match saturate_x fuel sp.sp_rules
                (norm (flat_map (rfacts m) sp.sp_all)) with
        | Some ds ->
          Some
            (rm_add
              (filter_rel (fun x -> mem0 x sp.sp_heads) (fun _ -> true) ds) m)
        | None -> None)
  else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> None)
          (fun _ ->
          let m1 = rm_index sp.sp_ix m in
          Some (rm_add (flat_map (plan_out m1) prs) m1))
          fuel)

(** val run_strata_cp :
    int -> (splan * prule list) list -> rset option -> rmap -> rmap option **)

let rec run_strata_cp fuel sps dirty0 m =
  match sps with
  | [] -> Some m
  | p :: sps' ->
    let (sp, prs) = p in
    if dirty_in dirty0 sp.sp_reads
    then (match stratum_mp fuel sp prs (rm_clear sp.sp_heads m) with
          | Some m1 ->
            let ch =
              filter (fun r -> negb (facts_eqb (rfacts m r) (rfacts m1 r)))
                sp.sp_heads
            in
            run_strata_cp fuel sps' (option_map (rs_add_all ch) dirty0) m1
          | None -> None)
    else run_strata_cp fuel sps' dirty0 m

(** val plans_of : splan list -> (splan * prule list) list **)

let plans_of sps =
  map (fun sp -> (sp, (map compile_rule sp.sp_rules))) sps

module NatOT =
 struct
  type t = int

  (** val compare : int -> int -> comparison **)

  let compare x y =
    if Nat.ltb x y then Lt else if Nat.ltb y x then Gt else Eq

  (** val eq_dec : int -> int -> bool **)

  let eq_dec =
    (=)
 end

module NatSet = Make(NatOT)

type rdmap = int list RMap.t

(** val rd_get : rdmap -> rel -> int list **)

let rd_get rd x =
  match RMap.find (VStr x) rd with
  | Some l0 -> l0
  | None -> []

(** val rd_add1 : int -> rdmap -> rel -> rdmap **)

let rd_add1 i rd x =
  RMap.add (VStr x) (i :: (rd_get rd x)) rd

(** val readers_go : int -> (splan * prule list) list -> rdmap -> rdmap **)

let rec readers_go i sps rd =
  match sps with
  | [] -> rd
  | p :: sps' ->
    let (sp, _) = p in
    readers_go (Stdlib.Int.succ i) sps' (fold_left (rd_add1 i) sp.sp_reads rd)

(** val readers_of : (splan * prule list) list -> rdmap **)

let readers_of sps =
  readers_go 0 sps RMap.empty

(** val keep_holds_x :
    rel list -> rel list -> rmap -> fact -> (string list * literal list) ->
    bool **)

let keep_holds_x ixr br m f k =
  match match_pats [] (map (fun x -> PVar x) (fst k)) (snd f) with
  | Some e ->
    nonempty0 (eval_body_ix ixr br { ix_map = m; ix_srels = [] } [] (snd k) e)
  | None -> false

type cnplan = { cn_np : nplan; cn_gens : prule list; cn_cands : prule list;
                cn_keeps : ((rel list * rel list) * (string list * literal
                           list)) list }

(** val cnplan_of : nplan -> cnplan **)

let cnplan_of np =
  { cn_np = np; cn_gens = (map compile_rule np.np_gens); cn_cands =
    (match np.np_mode with
     | KAnti cs -> map compile_rule cs
     | _ -> []);
    cn_keeps =
    (map (fun k -> (((ix_rels (fst k) (snd k)), (body_rels (snd k))), k))
      np.np_keeps) }

(** val rel_delta_c : rmap -> cnplan -> db * db **)

let rel_delta_c m cn =
  let np = cn.cn_np in
  let gen0 = norm (flat_map (plan_out m) cn.cn_gens) in
  let added0 = filter (fun f -> negb (in_rmap m f)) gen0 in
  let lost0 = fun f ->
    negb
      (existsb (fun x ->
        keep_holds_x (fst (fst x)) (snd (fst x)) m f (snd x)) cn.cn_keeps)
  in
  let removed0 =
    match np.np_mode with
    | KAll -> []
    | KAnti _ ->
      fresh (filter lost0 (norm (flat_map (plan_out m) cn.cn_cands))) gen0
    | KScan -> fresh (filter lost0 (norm (rfacts m np.np_rel))) gen0
  in
  (added0, removed0)

(** val next_one_c :
    rmap -> (((rmap * db) * db) * rel list) -> cnplan ->
    ((rmap * db) * db) * rel list **)

let next_one_c m st cn =
  let (p, ch) = st in
  let (p0, rm) = p in
  let (acc, ad) = p0 in
  let (a, r) = rel_delta_c m cn in
  if (||) (nonempty0 a) (nonempty0 r)
  then ((((rm_set acc cn.cn_np.np_rel
            (fst (merge0 a (fresh (norm (rfacts m cn.cn_np.np_rel)) r)))),
         (app a ad)), (app r rm)), (cn.cn_np.np_rel :: ch))
  else (((acc, ad), rm), ch)

type cplan = { cp_ip : iplan; cp_strata : (splan * prule list) list;
               cp_rd : rdmap; cp_next : cnplan list; cp_hset : rset }

(** val cplan_of : prog -> cplan **)

let cplan_of p =
  let ip = iplan_of p in
  let sps = plans_of ip.ip_strata in
  { cp_ip = ip; cp_strata = sps; cp_rd = (readers_of sps); cp_next =
  (map cnplan_of ip.ip_next); cp_hset = (rs_of (app ip.ip_hs ip.ip_nh)) }

(** val itick_ok_c : cplan -> pstate -> db -> bool **)

let itick_ok_c cp ps inputs =
  (&&)
    ((&&) cp.cp_ip.ip_ok
      (negb (existsb (fun r -> rs_mem r cp.cp_hset) (fact_rels inputs))))
    (match ps.ps_dirty with
     | Some _ -> true
     | None ->
       negb (existsb (fun r -> nonempty0 (rfacts ps.ps_map r)) cp.cp_ip.ip_hs))

(** val citick_go :
    cplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option **)

let citick_go cp fuel ps inputs =
  let pl = cp.cp_ip in
  let irs = fact_rels inputs in
  let junk = junk_of pl ps in
  (match run_strata_cp fuel cp.cp_strata
           (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty)
           (rm_add inputs ps.ps_map) with
   | Some mf ->
     let m1 = rm_index pl.ip_nix mf in
     let (p, ch) = next_step m1 pl.ip_next m1 in
     let (p0, rm) = p in
     let (m2, ad) = p0 in
     Some ((({ ps_map = (rm_clear (app junk irs) m2); ps_dirty = (Some
     (app junk (app ch irs))) }, (norm ad)),
     (norm (app (flat_map (rfacts ps.ps_map) junk) rm))),
     (norm (flat_map (rfacts mf) pl.ip_outs)))
   | None -> None)

(** val citick :
    cplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option **)

let citick cp fuel ps inputs =
  if itick_ok cp.cp_ip ps inputs
  then citick_go cp fuel ps inputs
  else itick_full cp.cp_ip fuel ps inputs

type keys = (int * kref) list

type gstep =
| GScan of rel * keys * colop list
| GNot of rel * keys * colop list
| GLet of cexpr
| GIf of cexpr
| GIn of cexpr

type gplan = gstep list

(** val avail : string list -> int -> pat list -> keys **)

let rec avail cx i = function
| [] -> []
| p :: ps' ->
  (match p with
   | PVar x ->
     (match slot_of cx x with
      | Some j -> (i, (KSlot j)) :: (avail cx (Stdlib.Int.succ i) ps')
      | None -> avail cx (Stdlib.Int.succ i) ps')
   | PWild -> avail cx (Stdlib.Int.succ i) ps'
   | PConst c -> (i, (KConst c)) :: (avail cx (Stdlib.Int.succ i) ps'))

(** val gbody :
    (rel -> keys -> keys) -> string list -> literal list -> gplan * string
    list **)

let rec gbody sel cx = function
| [] -> ([], cx)
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) ->
     let (os, cx1) = ccols cx ps in
     let (p, cx2) = gbody sel cx1 ls' in
     (((GScan (r, (sel r (avail cx 0 ps)), os)) :: p), cx2)
   | LNeg (r, ps) ->
     let (p, cx2) = gbody sel cx ls' in
     (((GNot (r, (sel r (avail cx 0 ps)), (fst (ccols cx ps)))) :: p), cx2)
   | LBind (x, e) ->
     let (p, cx2) = gbody sel (x :: cx) ls' in
     (((GLet (cexp cx e)) :: p), cx2)
   | LGuard e ->
     let (p, cx2) = gbody sel cx ls' in (((GIf (cexp cx e)) :: p), cx2)
   | LIn (x, e) ->
     let (p, cx2) = gbody sel (x :: cx) ls' in (((GIn (cexp cx e)) :: p), cx2))

(** val agg_one : rule list -> bool **)

let agg_one = function
| [] -> false
| r :: l0 -> (match l0 with
              | [] -> ivm_agg_ok r
              | _ :: _ -> false)

(** val at_least : int -> 'a1 list -> bool **)

let rec at_least n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> true)
    (fun n' -> match l0 with
               | [] -> false
               | _ :: l' -> at_least n' l')
    n0

(** val ivm_min : int **)

let ivm_min =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))

(** val ivm_ratio : int **)

let ivm_ratio =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))

(** val ivm_enabled : bool **)

let ivm_enabled = (Sys.getenv_opt "OL_IVM" = Some "1")

(** val sp_ivm_p : splan -> prule list -> bool **)

let sp_ivm_p sp prs =
  (&&) (negb sp.sp_own)
    ((||) (forallb (fun p -> p.pr_ivm) prs) (agg_one sp.sp_rules))

(** val stratum_ivm :
    int -> splan -> prule list -> rmap -> rset -> rmap -> rmap option **)

let stratum_ivm fuel sp prs p d m =
  if (&&) ((&&) ivm_enabled (sp_ivm_p sp prs))
       (existsb (fun p0 -> p0.pr_join) prs)
  then let o = flat_map (rfacts m) (uniq sp.sp_heads) in
       if at_least ivm_min o
       then let m0 = rm_clear sp.sp_heads m in
            let m1 = rm_index sp.sp_ix m0 in
            let chs0 = filter (fun x -> rs_mem x d) sp.sp_reads in
            let dl = dl_of p m1 chs0 in
            let lim = Stdlib.Int.succ (div (length o) ivm_ratio) in
            if negb (at_least lim dl)
            then if forallb (fun p0 -> p0.pr_ivm) prs
                 then let c =
                        norm (flat_map (cand_rule_s p m1 dl chs0) sp.sp_rules)
                      in
                      if at_least lim c
                      then stratum_mp fuel sp prs m0
                      else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> None)
                              (fun _ -> Some
                              (rm_add (ivm_out_cs m1 sp.sp_rules o c) m1))
                              fuel)
                 else (match sp.sp_rules with
                       | [] -> stratum_mp fuel sp prs m0
                       | r :: l0 ->
                         (match l0 with
                          | [] ->
                            (match r.ragg with
                             | Some e ->
                               let c = norm (cand_rule_s p m1 dl chs0 r) in
                               if at_least lim c
                               then stratum_mp fuel sp prs m0
                               else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                                       (fun _ -> None)
                                       (fun _ -> Some
                                       (rm_add (ivm_agg_out_cs m1 r e o c) m1))
                                       fuel)
                             | None -> stratum_mp fuel sp prs m0)
                          | _ :: _ -> stratum_mp fuel sp prs m0))
            else stratum_mp fuel sp prs m0
       else stratum_mp fuel sp prs (rm_clear sp.sp_heads m)
  else stratum_mp fuel sp prs (rm_clear sp.sp_heads m)

(** val run_strata_ivm :
    int -> (splan * prule list) list -> rset -> rmap -> rmap -> rmap option **)

let rec run_strata_ivm fuel sps d p m =
  match sps with
  | [] -> Some m
  | p0 :: sps' ->
    let (sp, prs) = p0 in
    if dirty_in (Some d) sp.sp_reads
    then (match stratum_ivm fuel sp prs p d m with
          | Some m1 ->
            let ch =
              filter (fun r -> negb (facts_eqb (rfacts m r) (rfacts m1 r)))
                sp.sp_heads
            in
            run_strata_ivm fuel sps' (rs_add_all ch d) p m1
          | None -> None)
    else run_strata_ivm fuel sps' d p m

(** val np_reads : nplan -> rel list **)

let np_reads np =
  np.np_rel :: (app (flat_map (fun r -> body_rels r.body) np.np_gens)
                 (app (flat_map (fun k -> body_rels (snd k)) np.np_keeps)
                   (match np.np_mode with
                    | KAnti cs -> flat_map (fun r -> body_rels r.body) cs
                    | _ -> [])))

(** val next_step_q :
    (nplan -> bool) -> rmap -> nplan list -> rmap -> ((rmap * db) * db) * rel
    list **)

let next_step_q q m nps acc =
  fold_left (fun st np -> if q np then st else next_one m st np) nps (((acc,
    []), []), [])

(** val skip_q : rmap -> rel list -> rmap -> nplan -> bool **)

let skip_q p chp mf np =
  match np.np_mode with
  | KScan ->
    (&&) (negb (mem0 np.np_rel chp))
      (forallb (fun y -> facts_eqb (rm_get mf (VStr y)) (rm_get p (VStr y)))
        (np_reads np))
  | _ -> false

(** val nskip : rmap option -> pstate -> rmap -> nplan -> bool **)

let nskip po ps mf =
  match po with
  | Some p ->
    (match ps.ps_dirty with
     | Some chp -> skip_q p chp mf
     | None -> (fun _ -> false))
  | None -> (fun _ -> false)

(** val ds_add1 : rdmap -> rel -> NatSet.t -> NatSet.t **)

let ds_add1 rd x ds =
  fold_left (fun ds0 j -> NatSet.add j ds0) (rd_get rd x) ds

(** val ds_add : rdmap -> rel list -> NatSet.t -> NatSet.t **)

let ds_add rd l0 ds =
  fold_left (fun ds0 x -> ds_add1 rd x ds0) l0 ds

(** val ds_of : rdmap -> rset -> NatSet.t **)

let ds_of rd d =
  RSet.fold (fun v ds -> match v with
                         | VStr x -> ds_add1 rd x ds
                         | _ -> ds)
    d NatSet.empty

(** val run_strata_ivm_r :
    int -> rdmap -> int -> (splan * prule list) list -> NatSet.t -> rset ->
    rmap -> rmap -> rmap option **)

let rec run_strata_ivm_r fuel rd i sps dS d p m =
  match sps with
  | [] -> Some m
  | p0 :: sps' ->
    let (sp, prs) = p0 in
    if NatSet.mem i dS
    then (match stratum_ivm fuel sp prs p d m with
          | Some m1 ->
            let ch =
              filter (fun r -> negb (facts_eqb (rfacts m r) (rfacts m1 r)))
                sp.sp_heads
            in
            run_strata_ivm_r fuel rd (Stdlib.Int.succ i) sps'
              (ds_add rd ch dS) (rs_add_all ch d) p m1
          | None -> None)
    else run_strata_ivm_r fuel rd (Stdlib.Int.succ i) sps' dS d p m

(** val next_step_qc :
    (nplan -> bool) -> rmap -> cnplan list -> rmap ->
    ((rmap * db) * db) * rel list **)

let next_step_qc q m cns acc =
  fold_left (fun st cn -> if q cn.cn_np then st else next_one_c m st cn) cns
    (((acc, []), []), [])

(** val citick_go_ivm :
    cplan -> rmap option -> int -> pstate -> db ->
    ((((pstate * db) * db) * db) * rmap) option **)

let citick_go_ivm cp po fuel ps inputs =
  let pl = cp.cp_ip in
  let irs = fact_rels inputs in
  let junk = junk_of pl ps in
  let m = rm_add inputs ps.ps_map in
  let dirty0 = option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty in
  (match match po with
         | Some p ->
           (match dirty0 with
            | Some d ->
              run_strata_ivm_r fuel cp.cp_rd 0 cp.cp_strata
                (ds_of cp.cp_rd d) d p m
            | None -> run_strata_cp fuel cp.cp_strata dirty0 m)
         | None -> run_strata_cp fuel cp.cp_strata dirty0 m with
   | Some mf ->
     let m1 = rm_index pl.ip_nix mf in
     let (p, ch) = next_step_qc (nskip po ps mf) m1 cp.cp_next m1 in
     let (p0, rm) = p in
     let (m2, ad) = p0 in
     Some (((({ ps_map = (rm_clear (app junk irs) m2); ps_dirty = (Some
     (app junk (app ch irs))) }, (norm ad)),
     (norm (app (flat_map (rfacts ps.ps_map) junk) rm))),
     (norm (flat_map (rfacts mf) pl.ip_outs))), mf)
   | None -> None)

(** val citick_ivm :
    cplan -> rmap option -> int -> pstate -> db ->
    ((((pstate * db) * db) * db) * rmap option) option **)

let citick_ivm cp po fuel ps inputs =
  if itick_ok_c cp ps inputs
  then (match citick_go_ivm cp po fuel ps inputs with
        | Some p ->
          let (p0, mf) = p in
          Some (p0,
          (match po with
           | Some _ -> Some mf
           | None -> (match ps.ps_dirty with
                      | Some _ -> None
                      | None -> Some mf)))
        | None -> None)
  else (match itick_full cp.cp_ip fuel ps inputs with
        | Some p -> Some (p, None)
        | None -> None)

module NatOTF =
 struct
  type t = int

  (** val compare : int -> int -> int compare0 **)

  let compare x y =
    let b = Nat.ltb x y in
    if b then LT else let b0 = Nat.ltb y x in if b0 then GT else EQ

  (** val eq_dec : int -> int -> bool **)

  let eq_dec =
    (=)
 end

module NMap = Coq_Make(NatOTF)

type imap = rentry NMap.t

type itab = { it_ids : int RMap.t; it_next : int }

(** val tid : itab -> rel -> int option **)

let tid t0 r =
  RMap.find (VStr r) t0.it_ids

(** val ifind : itab -> imap -> rel -> rentry option **)

let ifind t0 m r =
  match tid t0 r with
  | Some i -> NMap.find i m
  | None -> None

(** val ientry_facts : rentry option -> fact list **)

let ientry_facts = function
| Some e -> fst e
| None -> []

(** val iget : imap -> int -> fact list **)

let iget m i =
  ientry_facts (NMap.find i m)

(** val tget : itab -> rel -> itab * int **)

let tget t0 r =
  match tid t0 r with
  | Some i -> (t0, i)
  | None ->
    ({ it_ids = (RMap.add (VStr r) t0.it_next t0.it_ids); it_next =
      (Stdlib.Int.succ t0.it_next) }, t0.it_next)

(** val iset : itab -> imap -> rel -> rentry -> itab * imap **)

let iset t0 m r e =
  let (t', i) = tget t0 r in (t', (NMap.add i e m))

(** val iset_id : imap -> int -> rentry -> imap **)

let iset_id m i e =
  NMap.add i e m

(** val imerge : (itab * imap) -> (value * fact list) -> itab * imap **)

let imerge st kr =
  let (t0, m) = st in
  (match fst kr with
   | VStr r ->
     iset t0 m r ((fst (merge0 (snd kr) (ientry_facts (ifind t0 m r)))), None)
   | _ -> st)

(** val iadd : db -> (itab * imap) -> itab * imap **)

let iadd fs st =
  fold_left imerge (key_runs rel_key (norm fs)) st

(** val iclear : int list -> imap -> imap **)

let iclear is m =
  fold_left (fun m0 i -> iset_id m0 i ([], None)) is m

(** val iindex1 : imap -> int -> imap **)

let iindex1 m i =
  match NMap.find i m with
  | Some r ->
    let (fs, o) = r in
    (match o with
     | Some _ -> m
     | None -> NMap.add i (fs, (Some (build_kindex first_key fs))) m)
  | None -> m

(** val iindex : int list -> imap -> imap **)

let iindex is m =
  fold_left iindex1 is m

(** val tids : itab -> rel list -> int list option **)

let tids t0 rs =
  fold_right (fun r acc ->
    match tid t0 r with
    | Some i -> (match acc with
                 | Some l0 -> Some (i :: l0)
                 | None -> None)
    | None -> None) (Some []) rs

(** val ilook : itab -> imap -> rel -> int option -> rentry option **)

let ilook t0 m r = function
| Some i -> NMap.find i m
| None -> ifind t0 m r

type istep =
| IScan of rel * int option * kref * colop list
| INot of rel * int option * kref * colop list
| ILet of cexpr
| IIf of cexpr
| IIn of cexpr

(** val istep_of : itab -> pstep -> istep **)

let istep_of t0 = function
| PScan (r, k, os) -> IScan (r, (tid t0 r), k, os)
| PNot (r, k, os) -> INot (r, (tid t0 r), k, os)
| PLet e -> ILet e
| PIf e -> IIf e
| PIn e -> IIn e

type iprule = { ipr_pr : prule; ipr_steps : istep list; ipr_copy : int option }

(** val iprule_of : itab -> prule -> iprule **)

let iprule_of t0 pr =
  { ipr_pr = pr; ipr_steps = (map (istep_of t0) pr.pr_plan); ipr_copy =
    (match pr.pr_copy with
     | Some p -> let (x, _) = p in tid t0 x
     | None -> None) }

(** val iresolve : itab -> imap -> istep list -> rstep list **)

let iresolve t0 m p =
  map (fun st ->
    match st with
    | IScan (r, oi, k, os) -> RScan (r, (ilook t0 m r oi), k, os)
    | INot (r, oi, k, os) -> RNot (r, (ilook t0 m r oi), k, os)
    | ILet e -> RLet e
    | IIf e -> RIf e
    | IIn e -> RIn e) p

(** val plan_out_i : itab -> imap -> iprule -> db **)

let plan_out_i t0 m ipr =
  match ipr.ipr_pr.pr_copy with
  | Some p ->
    let (x, n0) = p in
    filter (fun f -> (=) (length (snd f)) n0)
      (ientry_facts (ilook t0 m x ipr.ipr_copy))
  | None ->
    let rp = iresolve t0 m ipr.ipr_steps in
    if rp_empty rp then [] else heads_out ipr.ipr_pr (rexec rp [])

type isplan = { is_sp : splan; is_prs : prule list; is_iprs : iprule list;
                is_heads : int list; is_ix : int list; is_all : int list;
                is_hrd : (int * int list) list }

(** val isplan_of : itab -> rdmap -> (splan * prule list) -> isplan option **)

let isplan_of t0 rd = function
| (sp, prs) ->
  (match tids t0 sp.sp_heads with
   | Some hs ->
     (match tids t0 sp.sp_ix with
      | Some ix ->
        (match tids t0 sp.sp_all with
         | Some al ->
           Some { is_sp = sp; is_prs = prs; is_iprs =
             (map (iprule_of t0) prs); is_heads = hs; is_ix = ix; is_all =
             al; is_hrd =
             (map (fun h -> ((match tid t0 h with
                              | Some i -> i
                              | None -> 0),
               (rd_get rd h))) sp.sp_heads) }
         | None -> None)
      | None -> None)
   | None -> None)

(** val istratum : int -> isplan -> itab -> imap -> (itab * imap) option **)

let istratum fuel isp t0 m =
  let sp = isp.is_sp in
  if sp.sp_own
  then (match saturate_x fuel sp.sp_rules
                (norm (flat_map (iget m) isp.is_all)) with
        | Some ds ->
          Some
            (iadd
              (filter_rel (fun x -> mem0 x sp.sp_heads) (fun _ -> true) ds)
              (t0, m))
        | None -> None)
  else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> None)
          (fun _ ->
          let m1 = iindex isp.is_ix m in
          Some (iadd (flat_map (plan_out_i t0 m1) isp.is_iprs) (t0, m1)))
          fuel)

(** val ds_addl : int list -> NatSet.t -> NatSet.t **)

let ds_addl l0 ds =
  fold_left (fun ds0 j -> NatSet.add j ds0) l0 ds

(** val irun :
    int -> int -> isplan list -> NatSet.t -> itab -> imap -> (itab * imap)
    option **)

let rec irun fuel i isps dS t0 m =
  match isps with
  | [] -> Some (t0, m)
  | isp :: isps' ->
    if NatSet.mem i dS
    then (match istratum fuel isp t0 (iclear isp.is_heads m) with
          | Some p ->
            let (t1, m1) = p in
            let chh =
              filter (fun hr ->
                negb (facts_eqb (iget m (fst hr)) (iget m1 (fst hr))))
                isp.is_hrd
            in
            irun fuel (Stdlib.Int.succ i) isps'
              (fold_left (fun ds hr -> ds_addl (snd hr) ds) chh dS) t1 m1
          | None -> None)
    else irun fuel (Stdlib.Int.succ i) isps' dS t0 m

(** val efirst : rentry option -> value -> fact list **)

let efirst o k =
  match o with
  | Some r ->
    let (fs, o0) = r in
    (match o0 with
     | Some ki -> kix_find k ki
     | None -> filter (fun f -> value_eqb (first_key f) k) fs)
  | None -> []

(** val cands_f :
    (rel -> rentry option) -> rel list -> rel list -> db -> env -> rel -> pat
    list -> fact list **)

let cands_f fnd rels srels d e r ps =
  match if mem0 r rels
        then (match ps with
              | [] -> None
              | p0 :: _ -> bound_val e p0)
        else None with
  | Some v -> efirst (fnd r) (VPair ((VStr r), v))
  | None -> if mem0 r srels then ientry_facts (fnd r) else d

(** val eval_body_f :
    (rel -> rentry option) -> rel list -> rel list -> db -> literal list ->
    env -> env list **)

let rec eval_body_f fnd rels srels d ls e =
  match ls with
  | [] -> e :: []
  | l0 :: ls' ->
    (match l0 with
     | LPos (r, ps) ->
       flat_map (fun f ->
         if (fun (a : string) b -> a == b || String.equal a b) (fst f) r
         then (match match_pats e ps (snd f) with
               | Some e' -> eval_body_f fnd rels srels d ls' e'
               | None -> [])
         else []) (cands_f fnd rels srels d e r ps)
     | LNeg (r, ps) ->
       if existsb (matches e r ps) (cands_f fnd rels srels d e r ps)
       then []
       else eval_body_f fnd rels srels d ls' e
     | LBind (x, e0) ->
       (match eval e e0 with
        | Some v -> eval_body_f fnd rels srels d ls' ((x, v) :: e)
        | None -> [])
     | LGuard e0 ->
       (match eval e e0 with
        | Some v ->
          (match v with
           | VBool b -> if b then eval_body_f fnd rels srels d ls' e else []
           | _ -> [])
        | None -> [])
     | LIn (x, e0) ->
       (match eval e e0 with
        | Some l1 ->
          flat_map (fun v -> eval_body_f fnd rels srels d ls' ((x, v) :: e))
            (elems l1)
        | None -> []))

(** val alook :
    itab -> imap -> (rel * int option) list -> rel -> rentry option **)

let alook t0 m al r =
  match lookup al r with
  | Some oi -> ilook t0 m r oi
  | None -> ifind t0 m r

(** val ids_of : itab -> rel list -> (rel * int option) list **)

let ids_of t0 rs =
  map (fun r -> (r, (tid t0 r))) rs

(** val keep_holds_i :
    itab -> imap -> (rel * int option) list -> rel list -> rel list -> fact
    -> (string list * literal list) -> bool **)

let keep_holds_i t0 m al ixr br f k =
  match match_pats [] (map (fun x -> PVar x) (fst k)) (snd f) with
  | Some e -> nonempty0 (eval_body_f (alook t0 m al) ixr br [] (snd k) e)
  | None -> false

(** val in_imap : itab -> imap -> rel -> int option -> fact -> bool **)

let in_imap t0 m x oi f =
  existsb (fact_eqb f)
    (efirst
      (ilook t0 m (fst f)
        (if (fun (a : string) b -> a == b || String.equal a b) (fst f) x
         then oi
         else None))
      (first_key f))

type icnplan = { icn_cn : cnplan; icn_id : int option;
                 icn_gens : iprule list; icn_cands : iprule list;
                 icn_keeps : (((rel list * rel list) * (string list * literal
                             list)) * (rel * int option) list) list;
                 icn_reads : (rel * int option) list }

(** val icnplan_of : itab -> cnplan -> icnplan **)

let icnplan_of t0 cn =
  { icn_cn = cn; icn_id = (tid t0 cn.cn_np.np_rel); icn_gens =
    (map (iprule_of t0) cn.cn_gens); icn_cands =
    (map (iprule_of t0) cn.cn_cands); icn_keeps =
    (map (fun x -> (x, (ids_of t0 (snd (fst x))))) cn.cn_keeps); icn_reads =
    (ids_of t0 (np_reads cn.cn_np)) }

(** val rel_delta_i : itab -> imap -> icnplan -> db * db **)

let rel_delta_i t0 m icn =
  let np = icn.icn_cn.cn_np in
  let gen0 = norm (flat_map (plan_out_i t0 m) icn.icn_gens) in
  let added0 =
    filter (fun f -> negb (in_imap t0 m np.np_rel icn.icn_id f)) gen0
  in
  let lost0 = fun f ->
    negb
      (existsb (fun x ->
        keep_holds_i t0 m (snd x) (fst (fst (fst x))) (snd (fst (fst x))) f
          (snd (fst x)))
        icn.icn_keeps)
  in
  let removed0 =
    match np.np_mode with
    | KAll -> []
    | KAnti _ ->
      fresh (filter lost0 (norm (flat_map (plan_out_i t0 m) icn.icn_cands)))
        gen0
    | KScan ->
      fresh
        (filter lost0 (norm (ientry_facts (ilook t0 m np.np_rel icn.icn_id))))
        gen0
  in
  (added0, removed0)

(** val next_one_i :
    imap -> ((((itab * imap) * db) * db) * rel list) -> icnplan ->
    (((itab * imap) * db) * db) * rel list **)

let next_one_i m st icn =
  let (p, ch) = st in
  let (p0, rm) = p in
  let (p1, ad) = p0 in
  let (t0, a) = p1 in
  let (a0, r) = rel_delta_i t0 m icn in
  if (||) (nonempty0 a0) (nonempty0 r)
  then let x = icn.icn_cn.cn_np.np_rel in
       let e =
         ((fst
            (merge0 a0
              (fresh (norm (ientry_facts (ilook t0 m x icn.icn_id))) r))),
         None)
       in
       ((((match icn.icn_id with
           | Some i -> (t0, (iset_id a i e))
           | None -> iset t0 a x e),
       (app a0 ad)), (app r rm)), (x :: ch))
  else ((((t0, a), ad), rm), ch)

(** val skip_qi : itab -> imap -> rel list -> imap -> icnplan -> bool **)

let skip_qi t0 p chp m icn =
  match icn.icn_cn.cn_np.np_mode with
  | KScan ->
    (&&) (negb (mem0 icn.icn_cn.cn_np.np_rel chp))
      (forallb (fun y ->
        facts_eqb (ientry_facts (ilook t0 m (fst y) (snd y)))
          (ientry_facts (ilook t0 p (fst y) (snd y))))
        icn.icn_reads)
  | _ -> false

(** val next_step_qi :
    (icnplan -> bool) -> itab -> imap -> icnplan list -> imap ->
    (((itab * imap) * db) * db) * rel list **)

let next_step_qi q t0 m icns a =
  fold_left (fun st icn -> if q icn then st else next_one_i m st icn) icns
    ((((t0, a), []), []), [])

(** val iclear_n : itab -> rel list -> imap -> itab * imap **)

let iclear_n t0 rs m =
  fold_left (fun st r -> iset (fst st) (snd st) r ([], None)) rs (t0, m)

(** val tab_empty : itab **)

let tab_empty =
  { it_ids = RMap.empty; it_next = 0 }

(** val tab_of : rel list -> itab **)

let tab_of rs =
  fold_left (fun t0 r -> fst (tget t0 r)) rs tab_empty

(** val osequence : 'a1 option list -> 'a1 list option **)

let rec osequence = function
| [] -> Some []
| o :: l' ->
  (match o with
   | Some x ->
     (match osequence l' with
      | Some xs -> Some (x :: xs)
      | None -> None)
   | None -> None)

type icplan = { ic_cp : cplan; ic_T0 : itab; ic_isps : isplan list;
                ic_icns : icnplan list; ic_nix : int list;
                ic_outs : int list; ic_ok : bool }

(** val cp_rels : cplan -> rel list **)

let cp_rels cp =
  app (map (fun r -> r.rname) cp.cp_ip.ip_prog.decls)
    (app (flat_map (fun spr -> (fst spr).sp_all) cp.cp_strata)
      (app (flat_map (fun cn -> np_reads cn.cn_np) cp.cp_next)
        (app cp.cp_ip.ip_nix cp.cp_ip.ip_outs)))

(** val icplan_of : cplan -> icplan **)

let icplan_of cp =
  let t0 = tab_of (cp_rels cp) in
  let oisps = osequence (map (isplan_of t0 cp.cp_rd) cp.cp_strata) in
  let oix = tids t0 cp.cp_ip.ip_nix in
  let oouts = tids t0 cp.cp_ip.ip_outs in
  let nok =
    forallb (fun cn ->
      match tid t0 cn.cn_np.np_rel with
      | Some _ -> true
      | None -> false) cp.cp_next
  in
  (match oisps with
   | Some isps ->
     (match oix with
      | Some ix ->
        (match oouts with
         | Some outs ->
           { ic_cp = cp; ic_T0 = t0; ic_isps = isps; ic_icns =
             (map (icnplan_of t0) cp.cp_next); ic_nix = ix; ic_outs = outs;
             ic_ok = nok }
         | None ->
           { ic_cp = cp; ic_T0 = t0; ic_isps = []; ic_icns = []; ic_nix = [];
             ic_outs = []; ic_ok = false })
      | None ->
        { ic_cp = cp; ic_T0 = t0; ic_isps = []; ic_icns = []; ic_nix = [];
          ic_outs = []; ic_ok = false })
   | None ->
     { ic_cp = cp; ic_T0 = t0; ic_isps = []; ic_icns = []; ic_nix = [];
       ic_outs = []; ic_ok = false })

(** val citick_go_id :
    icplan -> imap option -> int -> itab -> imap -> rel list -> db ->
    ((((((itab * imap) * rel list) * db) * db) * db) * imap) option **)

let citick_go_id ic po fuel t0 m chd inputs =
  let cp = ic.ic_cp in
  let irs = fact_rels inputs in
  let (t1, m1) = iadd inputs (t0, m) in
  (match irun fuel 0 ic.ic_isps (ds_of cp.cp_rd (rs_of (app irs chd))) t1 m1 with
   | Some p ->
     let (t2, mf) = p in
     let mi = iindex ic.ic_nix mf in
     let q =
       match po with
       | Some p0 -> skip_qi t2 p0 chd mf
       | None -> (fun _ -> false)
     in
     let (p0, ch) = next_step_qi q t2 mi ic.ic_icns mi in
     let (p1, rm) = p0 in
     let (p2, ad) = p1 in
     let (t3, m2) = p2 in
     Some ((((((iclear_n t3 irs m2), (app [] (app ch irs))), (norm ad)),
     (norm (app [] rm))), (norm (flat_map (iget mf) ic.ic_outs))), mf)
   | None -> None)

(** val iconv_step : (itab * imap) -> (value * rentry) -> itab * imap **)

let iconv_step st kv =
  match fst kv with
  | VStr r -> iset (fst st) (snd st) r (snd kv)
  | _ -> st

(** val iconv : itab -> imap -> rmap -> itab * imap **)

let iconv t0 m m0 =
  fold_left iconv_step (RMap.elements m0) (t0, m)

type carry =
| CNone0
| COld of pstate * rmap option
| CId of itab * imap * rel list * imap option
| CIx of rmap

type ist = { ist_cplan : cplan; ist_icp : icplan; ist_fuel : int;
             ist_wf : bool; ist_db : db; ist_c : carry }

(** val ist_plan : ist -> iplan **)

let ist_plan i =
  i.ist_cplan.cp_ip

(** val ist_prog : ist -> prog **)

let ist_prog i =
  (ist_plan i).ip_prog

(** val ist_new : int -> prog -> db -> ist **)

let ist_new fuel p s =
  let cp = cplan_of p in
  { ist_cplan = cp; ist_icp = (icplan_of cp); ist_fuel = fuel; ist_wf =
  (wf_prog p); ist_db = s; ist_c = CNone0 }

(** val ist_with : ist -> db -> ist **)

let ist_with i s =
  { ist_cplan = i.ist_cplan; ist_icp = i.ist_icp; ist_fuel = i.ist_fuel;
    ist_wf = i.ist_wf; ist_db = s; ist_c = CNone0 }

(** val ist_carried : ist -> bool **)

let ist_carried i =
  match i.ist_c with
  | CNone0 -> false
  | _ -> true

(** val ist_start : ist -> (pstate * rmap option) option **)

let ist_start i =
  match i.ist_c with
  | COld (ps, po) -> Some (ps, po)
  | CId (_, _, _, _) -> None
  | _ ->
    if (&&) ((&&) i.ist_wf (sorted_b i.ist_db))
         (db_okb (ist_prog i).decls i.ist_db)
    then Some ((pst_init i.ist_db), None)
    else None

(** val ist_full : ist -> db -> (((ist * db) * db) * db) option **)

let ist_full i inputs =
  match tick i.ist_fuel (ist_prog i) i.ist_db inputs with
  | Some p ->
    let (s', outs) = p in
    Some ((((ist_with i s'), (fresh s' i.ist_db)), (fresh i.ist_db s')), outs)
  | None -> None

(** val apply_delta : db -> db -> db -> db **)

let apply_delta s adds dels =
  fst (merge0 adds (fresh s dels))

(** val ist_carry : icplan -> pstate -> rmap option -> carry **)

let ist_carry ic ps' p' =
  match ps'.ps_dirty with
  | Some d ->
    if (&&) ((&&) (negb ivm_enabled) (!Ol_budget.ids_on)) ic.ic_ok
    then let (t1, m1) = iconv ic.ic_T0 NMap.empty ps'.ps_map in
         (match p' with
          | Some p ->
            let (t2, p2) = iconv t1 NMap.empty p in CId (t2, m1, d, (Some p2))
          | None -> CId (t1, m1, d, None))
    else COld (ps', p')
  | None -> COld (ps', p')

(** val itick_ok_ci : cplan -> db -> bool **)

let itick_ok_ci cp inputs =
  (&&) cp.cp_ip.ip_ok
    (negb (existsb (fun r -> rs_mem r cp.cp_hset) (fact_rels inputs)))

(** val ist_tick : ist -> db -> (((ist * db) * db) * db) option **)

let ist_tick i inputs =
  if db_okb (ist_prog i).decls inputs
  then (match i.ist_c with
        | CId (t0, m, chd, po) ->
          if (&&) ((&&) (negb ivm_enabled) i.ist_icp.ic_ok)
               (itick_ok_ci i.ist_cplan inputs)
          then (match citick_go_id i.ist_icp po i.ist_fuel t0 m chd inputs with
                | Some p ->
                  let (p0, mf) = p in
                  let (p1, outs) = p0 in
                  let (p2, dels) = p1 in
                  let (p3, adds) = p2 in
                  let (p4, d') = p3 in
                  let (t', m') = p4 in
                  Some ((({ ist_cplan = i.ist_cplan; ist_icp = i.ist_icp;
                  ist_fuel = i.ist_fuel; ist_wf = i.ist_wf; ist_db =
                  (apply_delta i.ist_db adds dels); ist_c = (CId (t', m', d',
                  (match po with
                   | Some _ -> Some mf
                   | None -> None))) },
                  adds), dels), outs)
                | None -> None)
          else ist_full i inputs
        | _ ->
          (match ist_start i with
           | Some p ->
             let (ps, po) = p in
             (match citick_ivm i.ist_cplan po i.ist_fuel ps inputs with
              | Some p0 ->
                let (p1, p') = p0 in
                let (p2, outs) = p1 in
                let (p3, dels) = p2 in
                let (ps', adds) = p3 in
                Some ((({ ist_cplan = i.ist_cplan; ist_icp = i.ist_icp;
                ist_fuel = i.ist_fuel; ist_wf = i.ist_wf; ist_db =
                (apply_delta i.ist_db adds dels); ist_c =
                (ist_carry i.ist_icp ps' p') }, adds), dels), outs)
              | None -> None)
           | None -> ist_full i inputs))
  else ist_full i inputs

module ZOT =
 struct
  type t = Big_int_Z.big_int

  (** val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison **)

  let compare =
    Z.compare

  (** val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

  let eq_dec =
    Z.eq_dec
 end

module ZSet = Make(ZOT)

(** val zset_add : Big_int_Z.big_int list -> ZSet.t -> ZSet.t **)

let zset_add l0 s =
  fold_left (fun s0 x -> ZSet.add x s0) l0 s

(** val zset : Big_int_Z.big_int list -> Big_int_Z.big_int list **)

let zset l0 =
  ZSet.elements (zset_add l0 ZSet.empty)

(** val mget : 'a1 list VMap.t -> value -> 'a1 list **)

let mget m k =
  match VMap.find k m with
  | Some l0 -> l0
  | None -> []

(** val madd : value -> 'a1 -> 'a1 list VMap.t -> 'a1 list VMap.t **)

let madd k x m =
  VMap.add k (x :: (mget m k)) m

(** val mdel :
    ('a1 -> 'a1 -> bool) -> value -> 'a1 -> 'a1 list VMap.t -> 'a1 list VMap.t **)

let mdel eqb0 k x m =
  VMap.add k (filter (fun y -> negb (eqb0 y x)) (mget m k)) m

(** val vfact_of : rel -> fact -> (Big_int_Z.big_int * value) option **)

let vfact_of v = function
| (r, l0) ->
  (match l0 with
   | [] -> None
   | v0 :: l1 ->
     (match v0 with
      | VInt c ->
        (match l1 with
         | [] -> None
         | x :: l2 ->
           (match l2 with
            | [] ->
              if (fun (a : string) b -> a == b || String.equal a b) r v
              then Some (c, x)
              else None
            | _ :: _ -> None))
      | _ -> None))

type view = { vw_rel : rel; vw_fwd : value list VMap.t;
              vw_rev : Big_int_Z.big_int list VMap.t }

(** val vw_fact : bool -> view -> fact -> view **)

let vw_fact b vw f =
  match vfact_of vw.vw_rel f with
  | Some p ->
    let (c, x) = p in
    if b
    then { vw_rel = vw.vw_rel; vw_fwd = (madd (VInt c) x vw.vw_fwd); vw_rev =
           (madd x c vw.vw_rev) }
    else { vw_rel = vw.vw_rel; vw_fwd =
           (mdel value_eqb (VInt c) x vw.vw_fwd); vw_rev =
           (mdel Z.eqb x c vw.vw_rev) }
  | None -> vw

(** val view_build : rel -> db -> view **)

let view_build v s =
  fold_left (vw_fact true) s { vw_rel = v; vw_fwd = VMap.empty; vw_rev =
    VMap.empty }

(** val vw_update : view -> db -> db -> view **)

let vw_update vw adds dels =
  fold_left (vw_fact true) adds (fold_left (vw_fact false) dels vw)

(** val ps_rows : ist -> pstate -> rel -> db **)

let ps_rows i ps r =
  match ps.ps_dirty with
  | Some _ ->
    if mem0 r (ist_plan i).ip_hs then [] else norm (rm_get ps.ps_map (VStr r))
  | None -> norm (rm_get ps.ps_map (VStr r))

(** val ist_rows : ist -> rel -> db **)

let ist_rows i r =
  match i.ist_c with
  | CNone0 -> rows_of r i.ist_db
  | COld (ps, _) -> ps_rows i ps r
  | CId (t0, m, _, _) ->
    if mem0 r (ist_plan i).ip_hs
    then []
    else norm (ientry_facts (ifind t0 m r))
  | CIx m -> rfacts m r

(** val ix_build : db -> rmap **)

let ix_build s =
  fold_left (fun m r -> rm_set m r (rows_of r s)) (fact_rels s) RMap.empty

(** val ix_upd : rmap -> db -> db -> rmap **)

let ix_upd m adds dels =
  fold_left (fun m' r ->
    rm_set m' r (apply_delta (rfacts m r) (rows_of r adds) (rows_of r dels)))
    (fact_rels (app adds dels)) m

(** val ix_next : ist -> db -> db -> rmap **)

let ix_next i adds dels =
  ix_upd (match i.ist_c with
          | CIx m -> m
          | _ -> ix_build i.ist_db) adds dels

type key0 = rel * int list

(** val key_dec : key0 -> key0 -> bool **)

let key_dec a b =
  let (r, l0) = a in
  let (r0, l1) = b in
  let s = String.equal r r0 in if s then list_eq_dec (=) l0 l1 else false

(** val kmem : key0 -> key0 list -> bool **)

let kmem k l0 =
  existsb (fun k' -> if key_dec k k' then true else false) l0

(** val key_inc : db -> db -> rel -> int list -> bool **)

let key_inc a n0 r ks =
  forallb (fun a0 ->
    forallb (fun b ->
      implb (proj_eqb (project ks a0) (project ks b)) (vals_eqb a0 b))
      (rows n0 r))
    (rows a r)

type cst = { cs_ist : ist; cs_viewers : rel list; cs_vs : view list option;
             cs_keys : key0 list; cs_kok : key0 list }

(** val cst_db : cst -> db **)

let cst_db c =
  c.cs_ist.ist_db

(** val cst_prog : cst -> prog **)

let cst_prog c =
  ist_prog c.cs_ist

(** val cst_fuel : cst -> int **)

let cst_fuel c =
  c.cs_ist.ist_fuel

(** val cst_rows : cst -> rel -> db **)

let cst_rows c r =
  ist_rows c.cs_ist r

(** val cst_carried : cst -> bool **)

let cst_carried c =
  ist_carried c.cs_ist

(** val views_of : rel list -> db -> view list option **)

let views_of vs s =
  if sorted_b s then Some (map (fun v -> view_build v s) vs) else None

(** val keys_of : key0 list -> db -> key0 list **)

let keys_of keys0 s =
  filter (fun k -> key_check s (fst k) (snd k)) keys0

(** val cst_new : int -> prog -> rel list -> key0 list -> db -> cst **)

let cst_new fuel p viewers keys0 s =
  { cs_ist = (ist_new fuel p s); cs_viewers = viewers; cs_vs =
    (views_of viewers s); cs_keys = keys0; cs_kok = (keys_of keys0 s) }

type cstep = { sp_old : cst; sp_new : cst; sp_adds : db; sp_dels : db }

(** val cst_set : cst -> db -> cstep **)

let cst_set c s =
  let old = cst_db c in
  { sp_old = c; sp_new = { cs_ist = (ist_with c.cs_ist s); cs_viewers =
  c.cs_viewers; cs_vs = (views_of c.cs_viewers s); cs_keys = c.cs_keys;
  cs_kok = (keys_of c.cs_keys s) }; sp_adds = (fresh s old); sp_dels =
  (fresh old s) }

(** val tick_views : cst -> ist -> db -> db -> view list option **)

let tick_views c i' adds dels =
  match c.cs_vs with
  | Some vs -> Some (map (fun vw -> vw_update vw adds dels) vs)
  | None -> views_of c.cs_viewers i'.ist_db

(** val key_inc_x : db -> ist -> rel -> int list -> bool **)

let key_inc_x adds i' r ks =
  match rows adds r with
  | [] -> true
  | _ :: _ -> key_inc adds (ist_rows i' r) r ks

(** val tick_kok : cst -> ist -> db -> key0 list **)

let tick_kok c i' adds =
  filter (fun k -> key_inc_x adds i' (fst k) (snd k)) c.cs_kok

(** val cst_tick : cst -> db -> (cstep * db) option **)

let cst_tick c inputs =
  match ist_tick c.cs_ist inputs with
  | Some p ->
    let (p0, outs) = p in
    let (p1, dels) = p0 in
    let (i', adds) = p1 in
    Some ({ sp_old = c; sp_new = { cs_ist = i'; cs_viewers = c.cs_viewers;
    cs_vs = (tick_views c i' adds dels); cs_keys = c.cs_keys; cs_kok =
    (tick_kok c i' adds) }; sp_adds = adds; sp_dels = dels }, outs)
  | None -> None

(** val key_step : cstep -> rel -> int list -> bool **)

let key_step sp r ks =
  if kmem (r, ks) sp.sp_old.cs_kok
  then kmem (r, ks) sp.sp_new.cs_kok
  else key_check (cst_db sp.sp_new) r ks

(** val answers_rows :
    cst -> db -> rel -> int list -> rel -> int list -> bool **)

let answers_rows c d1 r kr o ko =
  answers_check d1 (cst_rows c o) r kr o ko

(** val dtexts : rel -> db -> db -> string list **)

let dtexts r dels adds =
  app (map (fun f -> encode (del_name r) (snd f)) dels)
    (map (fun f -> encode (add_name r) (snd f)) adds)

(** val vlookup : rel -> view list -> view option **)

let vlookup v vs =
  find (fun w ->
    (fun (a : string) b -> a == b || String.equal a b) w.vw_rel v) vs

(** val conns_of : rel -> db -> Big_int_Z.big_int list **)

let conns_of v l0 =
  flat_map (fun f ->
    match vfact_of v f with
    | Some p -> let (c, _) = p in c :: []
    | None -> []) l0

(** val seers : view -> int -> db -> Big_int_Z.big_int list **)

let seers w i l0 =
  flat_map (fun f ->
    match nth_error (snd f) i with
    | Some x -> mget w.vw_rev x
    | None -> []) l0

(** val rindex_step : int -> fact list VMap.t -> fact -> fact list VMap.t **)

let rindex_step i m f =
  match nth_error (snd f) i with
  | Some x -> madd x f m
  | None -> m

(** val rindex : int -> db -> fact list VMap.t **)

let rindex i l0 =
  fold_left (rindex_step i) l0 VMap.empty

(** val route : fact list VMap.t -> value list -> db **)

let route m xs =
  norm (flat_map (mget m) xs)

(** val full_entries :
    cst -> cst -> view -> view -> rel -> int -> Big_int_Z.big_int list ->
    (Big_int_Z.big_int * string list) list **)

let full_entries o n0 wo wn r i ch = match ch with
| [] -> []
| _ :: _ ->
  let ro = cst_rows o r in
  let rn = cst_rows n0 r in
  if (<=) (length ch) (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ 0))))
  then map (fun c -> (c,
         (sync_texts r (view_rows i (mget wo.vw_fwd (VInt c)) ro)
           (view_rows i (mget wn.vw_fwd (VInt c)) rn))))
         ch
  else let mo = rindex i ro in
       let mn = rindex i rn in
       map (fun c -> (c,
         (sync_texts r (route mo (mget wo.vw_fwd (VInt c)))
           (route mn (mget wn.vw_fwd (VInt c))))))
         ch

(** val part_entries :
    view -> rel -> int -> db -> db -> Big_int_Z.big_int list ->
    (Big_int_Z.big_int * string list) list **)

let part_entries wn r i dd da cs = match cs with
| [] -> []
| _ :: _ ->
  let md = rindex i dd in
  let ma = rindex i da in
  map (fun c ->
    let xs = mget wn.vw_fwd (VInt c) in
    (c, (dtexts r (route md xs) (route ma xs)))) cs

(** val scoped_entries :
    cst -> cst -> view list -> view list -> db -> db -> Big_int_Z.big_int
    list -> scoped_share -> (Big_int_Z.big_int * string list) list **)

let scoped_entries o n0 vo vn dels adds cs s = match s with
| (p, i) ->
  let (r, v) = p in
  (match vlookup v vo with
   | Some wo ->
     (match vlookup v vn with
      | Some wn ->
        let dd = rows_of r dels in
        let da = rows_of r adds in
        let chs0 =
          zset_add (app (conns_of v dels) (conns_of v adds)) ZSet.empty
        in
        app (full_entries o n0 wo wn r i (ZSet.elements chs0))
          (part_entries wn r i dd da
            (filter (fun c -> negb (ZSet.mem c chs0))
              (zset (seers wn i (app dd da)))))
      | None ->
        map (fun c -> (c, (scoped_def (s :: []) (cst_db o) (cst_db n0) c)))
          (zset cs))
   | None ->
     map (fun c -> (c, (scoped_def (s :: []) (cst_db o) (cst_db n0) c)))
       (zset cs))

(** val share_step :
    rel list -> scoped_share list -> Big_int_Z.big_int list -> cstep ->
    string list * (Big_int_Z.big_int * string list) list **)

let share_step opens0 scs cs sp =
  match sp.sp_old.cs_vs with
  | Some vo ->
    (match sp.sp_new.cs_vs with
     | Some vn ->
       ((flat_map (fun r ->
          dtexts r (rows_of r sp.sp_dels) (rows_of r sp.sp_adds)) opens0),
         (flat_map
           (scoped_entries sp.sp_old sp.sp_new vo vn sp.sp_dels sp.sp_adds cs)
           scs))
     | None ->
       ([],
         (share_all opens0 scs (cst_db sp.sp_old) (cst_db sp.sp_new)
           (zset cs))))
  | None ->
    ([],
      (share_all opens0 scs (cst_db sp.sp_old) (cst_db sp.sp_new) (zset cs)))

(** val msgs_for :
    Big_int_Z.big_int -> (Big_int_Z.big_int * string list) list -> string list **)

let msgs_for c per =
  flat_map snd (filter (fun e -> Z.eqb (fst e) c) per)

(** val snap_step :
    cst -> rel -> (rel * int) option -> Big_int_Z.big_int -> string list **)

let snap_step c r sc conn =
  match sc with
  | Some p ->
    let (v, i) = p in
    (match option_map (vlookup v) c.cs_vs with
     | Some o ->
       (match o with
        | Some w ->
          snapshot_texts r
            (view_rows i (mget w.vw_fwd (VInt conn)) (cst_rows c r))
        | None -> snapshot_texts r (scoped r v i conn (cst_db c)))
     | None -> snapshot_texts r (scoped r v i conn (cst_db c)))
  | None -> snapshot_texts r (cst_rows c r)

(** val all_pvars : pat list -> string list option **)

let rec all_pvars = function
| [] -> Some []
| p :: ps' ->
  (match p with
   | PVar x -> option_map (fun x0 -> x :: x0) (all_pvars ps')
   | _ -> None)

(** val all_evars : expr list -> string list option **)

let rec all_evars = function
| [] -> Some []
| e :: es' ->
  (match e with
   | EVar x -> option_map (fun x0 -> x :: x0) (all_evars es')
   | _ -> None)

(** val nodupb : string list -> bool **)

let rec nodupb = function
| [] -> true
| x :: xs' ->
  (&&)
    (negb
      (existsb ((fun (a : string) b -> a == b || String.equal a b) x) xs'))
    (nodupb xs')

(** val strs_eqb : string list -> string list -> bool **)

let rec strs_eqb a b =
  match a with
  | [] -> (match b with
           | [] -> true
           | _ :: _ -> false)
  | x :: a' ->
    (match b with
     | [] -> false
     | y :: b' ->
       (&&) ((fun (a : string) b -> a == b || String.equal a b) x y)
         (strs_eqb a' b'))

(** val is_neg0 : literal -> bool **)

let is_neg0 = function
| LNeg (_, _) -> true
| _ -> false

(** val keep_vars : rule -> string list option **)

let keep_vars r =
  match r.ragg with
  | Some _ -> None
  | None ->
    (match r.body with
     | [] -> None
     | l0 :: negs ->
       (match l0 with
        | LPos (r0, ps) ->
          if (fun (a : string) b -> a == b || String.equal a b) r0 r.head
          then (match all_pvars ps with
                | Some xs ->
                  (match all_evars r.head_args with
                   | Some ys ->
                     if (&&) ((&&) (strs_eqb xs ys) (nodupb xs))
                          (forallb is_neg0 negs)
                     then Some xs
                     else None
                   | None -> None)
                | None -> None)
          else None
        | _ -> None))

(** val keep_rule : prog -> rel -> rel list -> bool **)

let keep_rule p r negs =
  existsb (fun r0 ->
    (&&) ((fun (a : string) b -> a == b || String.equal a b) r0.head r)
      (match keep_vars r0 with
       | Some _ ->
         strs_eqb
           (map (fun l0 -> match l0 with
                           | LNeg (a, _) -> a
                           | _ -> "")
             (tl r0.body))
           negs
       | None -> false))
    p.next_rules

module SortCost =
 functor (X:TotalLeBool') ->
 struct
  module S = Sort(X)

  (** val merge_cost : (X.t -> X.t -> int) -> X.t list -> X.t list -> int **)

  let rec merge_cost c l1 l2 =
    let rec aux l3 =
      match l1 with
      | [] -> Stdlib.Int.succ 0
      | a1 :: l1' ->
        (match l3 with
         | [] -> Stdlib.Int.succ 0
         | a2 :: l2' ->
           add (add (Stdlib.Int.succ 0) (c a1 a2))
             (if X.leb a1 a2 then merge_cost c l1' l3 else aux l2'))
    in aux l2

  (** val mlts_cost :
      (X.t -> X.t -> int) -> X.t list option list -> X.t list -> int **)

  let rec mlts_cost c stack l0 =
    match stack with
    | [] -> Stdlib.Int.succ 0
    | o :: stack' ->
      (match o with
       | Some l' ->
         add (add (Stdlib.Int.succ 0) (merge_cost c l' l0))
           (mlts_cost c stack' (S.merge l' l0))
       | None -> Stdlib.Int.succ 0)

  (** val mstack_cost : (X.t -> X.t -> int) -> X.t list option list -> int **)

  let rec mstack_cost c = function
  | [] -> Stdlib.Int.succ 0
  | o :: stack' ->
    (match o with
     | Some l0 ->
       add (add (Stdlib.Int.succ 0) (mstack_cost c stack'))
         (merge_cost c l0 (S.merge_stack stack'))
     | None -> add (Stdlib.Int.succ 0) (mstack_cost c stack'))

  (** val iter_cost :
      (X.t -> X.t -> int) -> X.t list option list -> X.t list -> int **)

  let rec iter_cost c stack = function
  | [] -> mstack_cost c stack
  | a :: l' ->
    add (mlts_cost c stack (a :: []))
      (iter_cost c (S.merge_list_to_stack stack (a :: [])) l')

  (** val sort_cost : (X.t -> X.t -> int) -> X.t list -> int **)

  let sort_cost c l0 =
    iter_cost c [] l0

  (** val pot : int -> int -> X.t list option list -> int **)

  let rec pot k k0 = function
  | [] -> 0
  | o :: s' ->
    (match o with
     | Some l0 ->
       add (mul (length l0) (sub k k0)) (pot k (Stdlib.Int.succ k0) s')
     | None -> pot k (Stdlib.Int.succ k0) s')

  (** val ssize : X.t list option list -> int **)

  let rec ssize = function
  | [] -> 0
  | o :: s' ->
    (match o with
     | Some l0 -> add (length l0) (ssize s')
     | None -> ssize s')
 end

(** val vcmp_c : value -> value -> int **)

let vcmp_c a b =
  Nat.min (vsize a) (vsize b)

(** val scmp_c : string -> string -> int **)

let scmp_c s t0 =
  add (Stdlib.Int.succ 0) (Nat.min (String.length s) (String.length t0))

(** val vals_c : value list -> value list -> int **)

let rec vals_c a b =
  match a with
  | [] -> Stdlib.Int.succ 0
  | x :: a' ->
    (match b with
     | [] -> Stdlib.Int.succ 0
     | y :: b' -> add (add (Stdlib.Int.succ 0) (vcmp_c x y)) (vals_c a' b'))

(** val fcmp_c : fact -> fact -> int **)

let fcmp_c f g =
  add (scmp_c (fst f) (fst g)) (vals_c (snd f) (snd g))

(** val vlsize : value list -> int **)

let vlsize vs =
  add (Stdlib.Int.succ 0)
    (list_sum (map (fun v -> add (Stdlib.Int.succ 0) (vsize v)) vs))

(** val merge_c : db -> db -> int **)

let rec merge_c = function
| [] -> (fun _ -> Stdlib.Int.succ 0)
| x :: a' ->
  let rec merge_cb b = match b with
  | [] -> Stdlib.Int.succ 0
  | y :: b' ->
    add (add (Stdlib.Int.succ 0) (fcmp_c x y))
      (match fact_cmp x y with
       | Eq -> merge_c a' b'
       | Lt -> merge_c a' b
       | Gt -> merge_cb b')
  in merge_cb

(** val fresh_c : db -> db -> int **)

let rec fresh_c = function
| [] -> (fun _ -> Stdlib.Int.succ 0)
| x :: a' ->
  let rec fresh_cb b = match b with
  | [] -> Stdlib.Int.succ 0
  | y :: b' ->
    add (add (Stdlib.Int.succ 0) (fcmp_c x y))
      (match fact_cmp x y with
       | Eq -> fresh_c a' b'
       | Lt -> fresh_c a' b
       | Gt -> fresh_cb b')
  in fresh_cb

(** val sorted_c : db -> int **)

let rec sorted_c = function
| [] -> Stdlib.Int.succ 0
| x :: t0 ->
  (match t0 with
   | [] -> Stdlib.Int.succ 0
   | y :: _ ->
     add (add (Stdlib.Int.succ 0) (fcmp_c x y))
       (match fact_cmp x y with
        | Lt -> sorted_c t0
        | _ -> 0))

(** val dedup_c : db -> int **)

let rec dedup_c = function
| [] -> Stdlib.Int.succ 0
| x :: t0 ->
  (match t0 with
   | [] -> Stdlib.Int.succ 0
   | y :: _ -> add (add (Stdlib.Int.succ 0) (fcmp_c x y)) (dedup_c t0))

module FSC = SortCost(FactOrder)

(** val norm_c : db -> int **)

let norm_c fs =
  add (sorted_c fs)
    (if sorted_b fs
     then 0
     else add (FSC.sort_cost fcmp_c fs) (dedup_c (FactSort.sort fs)))

(** val facts_eqb_c : fact list -> fact list -> int **)

let rec facts_eqb_c a b =
  match a with
  | [] -> Stdlib.Int.succ 0
  | x :: a' ->
    (match b with
     | [] -> Stdlib.Int.succ 0
     | y :: b' ->
       add (add (Stdlib.Int.succ 0) (fcmp_c x y))
         (match fact_cmp x y with
          | Eq -> facts_eqb_c a' b'
          | _ -> 0))

(** val key_runs_c : (fact -> int) -> (fact -> value) -> db -> int **)

let rec key_runs_c kc0 key1 = function
| [] -> Stdlib.Int.succ 0
| f :: d' ->
  add (add (add (Stdlib.Int.succ 0) (key_runs_c kc0 key1 d')) (kc0 f))
    (match key_runs key1 d' with
     | [] -> 0
     | p :: _ -> let (k, _) = p in vcmp_c (key1 f) k)

(** val bAL : int **)

let bAL =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))

(** val tfind_c : value -> 'a1 RMap.Raw.tree -> int **)

let rec tfind_c x = function
| RMap.Raw.Leaf -> Stdlib.Int.succ 0
| RMap.Raw.Node (l0, y, _, r, _) ->
  add (add (Stdlib.Int.succ 0) (vcmp_c x y))
    (match rk_cmp x y with
     | Eq -> 0
     | Lt -> tfind_c x l0
     | Gt -> tfind_c x r)

(** val tadd_c : value -> 'a1 RMap.Raw.tree -> int **)

let rec tadd_c x = function
| RMap.Raw.Leaf -> Stdlib.Int.succ 0
| RMap.Raw.Node (l0, y, _, r, _) ->
  add (add (add (Stdlib.Int.succ 0) (vcmp_c x y)) bAL)
    (match rk_cmp x y with
     | Eq -> 0
     | Lt -> tadd_c x l0
     | Gt -> tadd_c x r)

(** val tall_c : 'a1 RMap.Raw.tree -> int **)

let tall_c t0 =
  add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (RMap.Raw.cardinal t0))
    (Stdlib.Int.succ 0)

(** val find_c : value -> 'a1 RMap.t -> int **)

let find_c x m =
  tfind_c x (RMap.this m)

(** val add_c : value -> 'a1 RMap.t -> int **)

let add_c x m =
  tadd_c x (RMap.this m)

(** val all_c : 'a1 RMap.t -> int **)

let all_c m =
  tall_c (RMap.this m)

(** val sfind_c : value -> RSet.Raw.tree -> int **)

let rec sfind_c x = function
| RSet.Raw.Leaf -> Stdlib.Int.succ 0
| RSet.Raw.Node (_, l0, y, r) ->
  add (add (Stdlib.Int.succ 0) (vcmp_c x y))
    (match rk_cmp x y with
     | Eq -> 0
     | Lt -> sfind_c x l0
     | Gt -> sfind_c x r)

(** val sins_c : value -> RSet.Raw.tree -> int **)

let rec sins_c x = function
| RSet.Raw.Leaf -> Stdlib.Int.succ 0
| RSet.Raw.Node (_, l0, y, r) ->
  add (add (add (Stdlib.Int.succ 0) (vcmp_c x y)) bAL)
    (match rk_cmp x y with
     | Eq -> 0
     | Lt -> sins_c x l0
     | Gt -> sins_c x r)

(** val smem_c : value -> RSet.t -> int **)

let smem_c x s =
  sfind_c x (RSet.this s)

(** val sadd_c : value -> RSet.t -> int **)

let sadd_c x s =
  add (sins_c x (RSet.this s)) bAL

(** val fold_c :
    ('a1 -> 'a2 -> int) -> ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> int **)

let rec fold_c sc st l0 m =
  match l0 with
  | [] -> Stdlib.Int.succ 0
  | x :: l' -> add (sc m x) (fold_c sc st l' (st m x))

(** val ixt_find_c : value -> ixt -> int **)

let rec ixt_find_c k = function
| IxLeaf -> Stdlib.Int.succ 0
| IxNode (l0, k', _, r) ->
  add (add (Stdlib.Int.succ 0) (vcmp_c k k'))
    (match value_cmp k k' with
     | Eq -> 0
     | Lt -> ixt_find_c k l0
     | Gt -> ixt_find_c k r)

(** val runs_find_c : value -> (value * fact list) list -> int **)

let rec runs_find_c k = function
| [] -> Stdlib.Int.succ 0
| p :: l' ->
  let (k', fs) = p in
  add
    (add (add (Stdlib.Int.succ 0) (vcmp_c k k'))
      (match value_cmp k k' with
       | Eq -> add (length fs) (Stdlib.Int.succ 0)
       | _ -> 0))
    (runs_find_c k l')

(** val kix_find_c : value -> kindex -> int **)

let kix_find_c k = function
| IxTree (t0, rest) ->
  add
    (add (add (ixt_find_c k t0) (runs_find_c k rest))
      (length (ixt_find k t0)))
    (Stdlib.Int.succ 0)
| IxRuns l0 -> runs_find_c k l0

(** val keys_sorted_c : (value * fact list) list -> int **)

let rec keys_sorted_c = function
| [] -> Stdlib.Int.succ 0
| p :: t0 ->
  let (k, _) = p in
  (match t0 with
   | [] -> Stdlib.Int.succ 0
   | p0 :: _ ->
     let (k', _) = p0 in
     add (add (Stdlib.Int.succ 0) (vcmp_c k k'))
       (match value_cmp k k' with
        | Lt -> keys_sorted_c t0
        | _ -> 0))

(** val ixt_mk_c : int -> int -> (value * fact list) list -> int **)

let rec ixt_mk_c fuel n0 l0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Stdlib.Int.succ 0)
    (fun f ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> Stdlib.Int.succ 0)
      (fun _ ->
      let nl = Nat.div2 n0 in
      add (add (Stdlib.Int.succ 0) (ixt_mk_c f nl l0))
        (match snd (ixt_mk f nl l0) with
         | [] -> 0
         | _ :: rest' ->
           add (Stdlib.Int.succ 0)
             (ixt_mk_c f (sub (sub n0 (Stdlib.Int.succ 0)) nl) rest')))
      n0)
    fuel

(** val build_kindex_c : (fact -> value) -> db -> int **)

let build_kindex_c key1 d =
  let rs = key_runs key1 d in
  add
    (add
      (key_runs_c (fun _ -> Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        0))) key1 d)
      (keys_sorted_c rs))
    (if keys_sorted rs
     then add (add (length rs) (Stdlib.Int.succ 0))
            (ixt_mk_c (length rs) (length rs) rs)
     else Stdlib.Int.succ 0)

(** val rm_get_c : rmap -> value -> int **)

let rm_get_c m k =
  add (Stdlib.Int.succ 0) (find_c k m)

(** val rm_first_c : rmap -> value -> int **)

let rm_first_c m k =
  add (Stdlib.Int.succ 0)
    (match k with
     | VPair (rk, _) ->
       add (find_c rk m)
         (match RMap.find rk m with
          | Some r ->
            let (fs, o) = r in
            (match o with
             | Some ki -> kix_find_c k ki
             | None ->
               add (Stdlib.Int.succ 0)
                 (list_sum
                   (map (fun f ->
                     add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       0))) (vcmp_c (first_key f) k))
                     fs)))
          | None -> 0)
     | _ -> 0)

(** val rm_put_c : rmap -> (value * fact list) -> int **)

let rm_put_c m kr =
  add (add (add (rm_get_c m (fst kr)) (length (snd kr))) (Stdlib.Int.succ 0))
    (add_c (fst kr) m)

(** val build_rmap_c : db -> int **)

let build_rmap_c d =
  add (key_runs_c (fun _ -> Stdlib.Int.succ (Stdlib.Int.succ 0)) rel_key d)
    (fold_c rm_put_c rm_put (key_runs rel_key d) RMap.empty)

(** val rm_index1_c : rmap -> rel -> int **)

let rm_index1_c m r =
  add (find_c (VStr r) m)
    (match RMap.find (VStr r) m with
     | Some r0 ->
       let (fs, o) = r0 in
       (match o with
        | Some _ -> Stdlib.Int.succ 0
        | None -> add (build_kindex_c first_key fs) (add_c (VStr r) m))
     | None -> Stdlib.Int.succ 0)

(** val rm_index_c : rel list -> rmap -> int **)

let rm_index_c rels m =
  fold_c rm_index1_c rm_index1 rels m

(** val rm_merge_c : rmap -> (value * fact list) -> int **)

let rm_merge_c m kr =
  add (add (rm_get_c m (fst kr)) (merge_c (snd kr) (rm_get m (fst kr))))
    (add_c (fst kr) m)

(** val rm_add_c : db -> rmap -> int **)

let rm_add_c fs m =
  add
    (add (norm_c fs)
      (key_runs_c (fun _ -> Stdlib.Int.succ (Stdlib.Int.succ 0)) rel_key
        (norm fs)))
    (fold_c rm_merge_c rm_merge (key_runs rel_key (norm fs)) m)

(** val rm_set_c : rmap -> rel -> int **)

let rm_set_c m r =
  add (Stdlib.Int.succ 0) (add_c (VStr r) m)

(** val rm_clear_c : rel list -> rmap -> int **)

let rm_clear_c rs m =
  fold_c rm_set_c (fun m0 r -> rm_set m0 r []) rs m

(** val rfacts_c : rmap -> rel -> int **)

let rfacts_c m r =
  rm_get_c m (VStr r)

(** val mC : value list -> int -> int **)

let mC kS l0 =
  mul (add (length kS) (Stdlib.Int.succ 0))
    (add (add l0 bAL) (Stdlib.Int.succ 0))

(** val veq_c : value -> value -> int **)

let rec veq_c x y =
  add (Stdlib.Int.succ 0)
    (match x with
     | VInt p -> (match y with
                  | VInt _ -> zwords p
                  | _ -> 0)
     | VStr s -> (match y with
                  | VStr _ -> String.length s
                  | _ -> 0)
     | VPair (a1, a2) ->
       (match y with
        | VPair (c1, c2) ->
          add (veq_c a1 c1) (if value_eqb a1 c1 then veq_c a2 c2 else 0)
        | _ -> 0)
     | VInl a -> (match y with
                  | VInl c -> veq_c a c
                  | _ -> 0)
     | VInr a -> (match y with
                  | VInr c -> veq_c a c
                  | _ -> 0)
     | VCons (a1, a2) ->
       (match y with
        | VCons (c1, c2) ->
          add (veq_c a1 c1) (if value_eqb a1 c1 then veq_c a2 c2 else 0)
        | _ -> 0)
     | _ -> 0)

(** val strs_c : value -> int **)

let rec strs_c v =
  add (Stdlib.Int.succ 0)
    (match v with
     | VCons (h, t0) ->
       (match h with
        | VStr s -> add (String.length s) (strs_c t0)
        | _ -> 0)
     | _ -> 0)

(** val uc : unop -> value -> int **)

let uc o v =
  match o with
  | ONot -> 0
  | ONeg -> (match v with
             | VInt z0 -> zwords z0
             | _ -> 0)
  | OStrLen -> 0
  | OShow -> (match v with
              | VInt z0 -> show_cost (zwords z0)
              | _ -> 0)
  | OJoin -> strs_c v
  | OParseInt ->
    (match v with
     | VStr s -> parse_cost (String.length s)
     | _ -> 0)
  | OChars ->
    (match v with
     | VStr s ->
       mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))
         (String.length s)
     | _ -> 0)
  | OCharLen -> (match v with
                 | VStr s -> String.length s
                 | _ -> 0)
  | OFromByte ->
    (match eval_unop o v with
     | Some r -> add (vbytes v) (vbytes r)
     | None -> 0)
  | ORev ->
    (match eval_unop o v with
     | Some r -> add (vbytes v) (vbytes r)
     | None -> 0)
  | _ ->
    (match v with
     | VStr s -> mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (String.length s)
     | _ -> 0)

(** val bc : binop -> value -> value -> int **)

let bc o x y =
  match o with
  | OAdd ->
    (match x with
     | VInt p -> (match y with
                  | VInt q -> add (zwords p) (zwords q)
                  | _ -> 0)
     | _ -> 0)
  | OSub ->
    (match x with
     | VInt p -> (match y with
                  | VInt q -> add (zwords p) (zwords q)
                  | _ -> 0)
     | _ -> 0)
  | OMul ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
        | _ -> 0)
     | _ -> 0)
  | ODiv ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
        | _ -> 0)
     | _ -> 0)
  | OMod ->
    (match x with
     | VInt p ->
       (match y with
        | VInt q ->
          add (add (mul (zwords p) (zwords q)) (zwords p)) (zwords q)
        | _ -> 0)
     | _ -> 0)
  | OLt ->
    (match x with
     | VInt p -> (match y with
                  | VInt q -> add (zwords p) (zwords q)
                  | _ -> 0)
     | _ -> 0)
  | OLe ->
    (match x with
     | VInt p -> (match y with
                  | VInt q -> add (zwords p) (zwords q)
                  | _ -> 0)
     | _ -> 0)
  | OEq -> veq_c x y
  | OAnd -> 0
  | OOr -> 0
  | OConcat ->
    (match x with
     | VStr s ->
       (match y with
        | VStr t0 -> add (String.length s) (String.length t0)
        | _ -> 0)
     | _ -> 0)
  | OPrefix ->
    (match x with
     | VStr s -> (match y with
                  | VStr _ -> String.length s
                  | _ -> 0)
     | _ -> 0)
  | _ ->
    (match eval_binop o x y with
     | Some r -> add (add (vbytes x) (vbytes y)) (vbytes r)
     | None -> 0)

(** val ccost : value list -> cexpr -> int **)

let rec ccost sv e =
  add (Stdlib.Int.succ 0)
    (match e with
     | CVar i -> i
     | CUn (o, a) ->
       add (ccost sv a) (match ceval sv a with
                         | Some va -> uc o va
                         | None -> 0)
     | CBin (o, a, d) ->
       add (ccost sv a)
         (match ceval sv a with
          | Some va ->
            add (ccost sv d)
              (match ceval sv d with
               | Some vd -> bc o va vd
               | None -> 0)
          | None -> 0)
     | CPair (a, d) ->
       add (ccost sv a)
         (match ceval sv a with
          | Some _ -> ccost sv d
          | None -> 0)
     | CFst a -> ccost sv a
     | CSnd a -> ccost sv a
     | CInl a -> ccost sv a
     | CInr a -> ccost sv a
     | CCase (a, l0, r) ->
       add (ccost sv a)
         (match ceval sv a with
          | Some v ->
            (match v with
             | VInl w -> ccost (w :: sv) l0
             | VInr w -> ccost (w :: sv) r
             | _ -> 0)
          | None -> 0)
     | CIf (c, a, d) ->
       add (ccost sv c)
         (match ceval sv c with
          | Some v ->
            (match v with
             | VBool b -> if b then ccost sv a else ccost sv d
             | _ -> 0)
          | None -> 0)
     | CLet (a, d) ->
       add (ccost sv a)
         (match ceval sv a with
          | Some va -> ccost (va :: sv) d
          | None -> 0)
     | CCons (a, d) ->
       add (ccost sv a)
         (match ceval sv a with
          | Some _ -> ccost sv d
          | None -> 0)
     | CFold (l0, i, body0) ->
       add (ccost sv l0)
         (match ceval sv l0 with
          | Some vl ->
            add (ccost sv i)
              (match ceval sv i with
               | Some vi ->
                 let rec fc v =
                   add (Stdlib.Int.succ 0)
                     (match v with
                      | VCons (h, t0) ->
                        add (fc t0)
                          (match fold_o (fun h0 va ->
                                   ceval (h0 :: (va :: sv)) body0) vi t0 with
                           | Some va -> ccost (h :: (va :: sv)) body0
                           | None -> 0)
                      | _ -> 0)
                 in fc vl
               | None -> 0)
          | None -> 0)
     | _ -> 0)

(** val bdepth : expr -> int **)

let rec bdepth = function
| EUn (_, a) -> bdepth a
| EBin (_, a, d) -> Nat.max (bdepth a) (bdepth d)
| EPair (a, d) -> Nat.max (bdepth a) (bdepth d)
| EFst a -> bdepth a
| ESnd a -> bdepth a
| EInl (_, a) -> bdepth a
| EInr (_, a) -> bdepth a
| ECase (a, _, l0, _, r) ->
  Nat.max (bdepth a) (Stdlib.Int.succ (Nat.max (bdepth l0) (bdepth r)))
| EIf (c, a, d) -> Nat.max (bdepth c) (Nat.max (bdepth a) (bdepth d))
| ELet (_, a, d) -> Nat.max (bdepth a) (Stdlib.Int.succ (bdepth d))
| ECons (a, d) -> Nat.max (bdepth a) (bdepth d)
| EFold (l0, i, _, _, b) ->
  Nat.max (bdepth l0)
    (Nat.max (bdepth i) (Stdlib.Int.succ (Stdlib.Int.succ (bdepth b))))
| _ -> 0

(** val kval_c : value list -> kref -> int **)

let kval_c sv = function
| KSlot i -> add (Stdlib.Int.succ 0) (Nat.min i (length sv))
| _ -> Stdlib.Int.succ 0

(** val ecands_c : rentry option -> value list -> rel -> kref -> int **)

let ecands_c e sv r k =
  add (add (Stdlib.Int.succ 0) (kval_c sv k))
    (match kval sv k with
     | Some v ->
       (match e with
        | Some r0 ->
          let (fs, o) = r0 in
          (match o with
           | Some ki -> kix_find_c (VPair ((VStr r), v)) ki
           | None ->
             add (Stdlib.Int.succ 0)
               (list_sum
                 (map (fun f ->
                   add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     0))) (vcmp_c (first_key f) (VPair ((VStr r), v))))
                   fs)))
        | None -> Stdlib.Int.succ 0)
     | None -> Stdlib.Int.succ 0)

(** val bpat : (string * shape) list -> pat -> bool **)

let bpat g = function
| PVar x -> (match lookup g x with
             | Some _ -> true
             | None -> false)
| PWild -> false
| PConst _ -> true

(** val pshapes :
    (rel -> int -> shape) -> rel -> int -> pat list -> (string * shape) list **)

let rec pshapes cs r k = function
| [] -> []
| p :: ps' ->
  (match p with
   | PVar x -> (x, (cs r k)) :: (pshapes cs r (Stdlib.Int.succ k) ps')
   | _ -> pshapes cs r (Stdlib.Int.succ k) ps')

(** val kpats : (string * shape) list -> pat list -> int list -> bool **)

let kpats g ps k =
  forallb (fun k0 ->
    match nth_error ps k0 with
    | Some p -> bpat g p
    | None -> false) k

(** val keyed :
    (rel -> int list list) -> (string * shape) list -> rel -> pat list -> bool **)

let keyed kz g r ps =
  (||) (forallb (bpat g) ps) (existsb (kpats g ps) (kz r))

(** val exec_cols_c : colop list -> value list -> value list -> int **)

let rec exec_cols_c os sv vs =
  match os with
  | [] -> Stdlib.Int.succ 0
  | o :: os' ->
    (match vs with
     | [] -> Stdlib.Int.succ 0
     | v :: vs' ->
       add (Stdlib.Int.succ 0)
         (match o with
          | OSkip -> exec_cols_c os' sv vs'
          | OConst c ->
            add (vcmp_c c v)
              (if value_eqb c v then exec_cols_c os' sv vs' else 0)
          | OSlot i ->
            add (add (Stdlib.Int.succ 0) (Nat.min i (length sv)))
              (match nth_error sv i with
               | Some v' ->
                 add (vcmp_c v' v)
                   (if value_eqb v' v then exec_cols_c os' sv vs' else 0)
               | None -> 0)
          | OBind -> exec_cols_c os' (v :: sv) vs'))

(** val rexec_c : rstep list -> value list -> int **)

let rec rexec_c p sv =
  match p with
  | [] -> Stdlib.Int.succ 0
  | r0 :: p' ->
    (match r0 with
     | RScan (r, e, k, os) ->
       add (add (Stdlib.Int.succ 0) (ecands_c e sv r k))
         (list_sum
           (map (fun f ->
             add
               (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (scmp_c (fst f) r))
               (if (fun (a : string) b -> a == b || String.equal a b) 
                     (fst f) r
                then add (exec_cols_c os sv (snd f))
                       (match exec_cols os sv (snd f) with
                        | Some sv' ->
                          add (rexec_c p' sv') (length (rexec p' sv'))
                        | None -> 0)
                else 0))
             (ecands e sv r k)))
     | RNot (r, e, k, os) ->
       add
         (add (add (Stdlib.Int.succ 0) (ecands_c e sv r k))
           (list_sum
             (map (fun f ->
               add
                 (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
                   (scmp_c (fst f) r))
                 (exec_cols_c os sv (snd f)))
               (ecands e sv r k))))
         (if existsb (matches_c r os sv) (ecands e sv r k)
          then 0
          else rexec_c p' sv)
     | RLet ce ->
       add (add (Stdlib.Int.succ 0) (ccost sv ce))
         (match ceval sv ce with
          | Some v -> rexec_c p' (v :: sv)
          | None -> 0)
     | RIf ce ->
       add (add (Stdlib.Int.succ 0) (ccost sv ce))
         (match ceval sv ce with
          | Some v ->
            (match v with
             | VBool b -> if b then rexec_c p' sv else 0
             | _ -> 0)
          | None -> 0)
     | RIn ce ->
       add (add (Stdlib.Int.succ 0) (ccost sv ce))
         (match ceval sv ce with
          | Some l0 ->
            add (add (Stdlib.Int.succ 0) (length (elems l0)))
              (list_sum
                (map (fun v ->
                  add (add (Stdlib.Int.succ 0) (rexec_c p' (v :: sv)))
                    (length (rexec p' (v :: sv))))
                  (elems l0)))
          | None -> 0))

(** val fkey :
    (rel -> int list list) -> (string * shape) list -> rel -> pat list -> bool **)

let fkey kz g r ps =
  (&&) (match ps with
        | [] -> false
        | p0 :: _ -> bpat g p0)
    (existsb (fun k ->
      match k with
      | [] -> false
      | y :: l0 ->
        ((fun fO fS n -> if n=0 then fO () else fS (n-1))
           (fun _ -> match l0 with
                     | [] -> true
                     | _ :: _ -> false)
           (fun _ -> false)
           y))
      (kz r))

(** val lbinds : literal -> string list **)

let lbinds = function
| LBind (x, _) -> x :: []
| LIn (x, _) -> x :: []
| _ -> []

(** val bvar : (string * shape) list -> string -> bool **)

let bvar g z0 =
  match lookup g z0 with
  | Some _ -> true
  | None -> false

(** val nob : literal list -> string -> bool **)

let nob ls z0 =
  forallb (fun l0 ->
    negb
      (existsb ((fun (a : string) b -> a == b || String.equal a b) z0)
        (lbinds l0)))
    ls

(** val pexp : string -> expr -> bool **)

let pexp y = function
| EVar z0 -> (fun (a : string) b -> a == b || String.equal a b) z0 y
| EUn (o, a) ->
  (match o with
   | OShow ->
     (match a with
      | EVar z0 -> (fun (a : string) b -> a == b || String.equal a b) z0 y
      | _ -> false)
   | _ -> false)
| _ -> false

(** val pin_of :
    (string * shape) list -> literal list -> string -> literal -> bool **)

let pin_of g ls y = function
| LGuard e ->
  (match e with
   | EBin (o, a, b) ->
     (match o with
      | OEq ->
        (match a with
         | EVar s -> (&&) ((&&) (bvar g s) (nob ls s)) (pexp y b)
         | _ ->
           (match b with
            | EVar s -> (&&) ((&&) (bvar g s) (nob ls s)) (pexp y a)
            | _ -> false))
      | _ -> false)
   | _ -> false)
| _ -> false

(** val pinned :
    (rel -> int list list) -> (string * shape) list -> rel -> pat list ->
    literal list -> bool **)

let pinned kz g r ps ls =
  match ps with
  | [] -> false
  | p :: _ ->
    (match p with
     | PVar y ->
       (&&)
         ((&&)
           (existsb (fun k ->
             match k with
             | [] -> false
             | y0 :: l0 ->
               ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  match l0 with
                  | [] -> true
                  | _ :: _ -> false)
                  (fun _ -> false)
                  y0))
             (kz r))
           (nob ls y))
         (existsb (pin_of g ls y) ls)
     | _ -> false)

(** val glen : expr -> (string * int) option **)

let glen = function
| EBin (o, a, b) ->
  (match o with
   | OLe ->
     (match a with
      | EUn (o0, a0) ->
        (match o0 with
         | OStrLen ->
           (match a0 with
            | EVar x ->
              (match b with
               | EConst (v, _) ->
                 (match v with
                  | VInt z0 ->
                    if Z.leb Big_int_Z.zero_big_int z0
                    then Some (x, (Z.to_nat z0))
                    else None
                  | _ -> None)
               | _ -> None)
            | _ -> None)
         | _ -> None)
      | _ -> None)
   | _ -> None)
| _ -> None

(** val gref : (string * shape) list -> expr -> (string * shape) list **)

let gref g g0 =
  match glen g0 with
  | Some p -> let (x, c) = p in (x, (SL (BC (Stdlib.Int.succ c)))) :: g
  | None -> g

(** val fZ : (rel -> int -> shape) -> int -> rel -> bexp **)

let fZ cols0 l0 r =
  BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) l0)),
    (flat (cols0 r 0)))

(** val eC :
    (rel -> bexp) -> (rel -> int -> shape) -> int -> int -> int -> rel -> bexp **)

let eC ct cols0 l0 k mCc r =
  BAdd ((BC
    (add
      (add k (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0)))))
      mCc)),
    (BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))),
    (BMul ((BAdd ((ct r), (BC (Stdlib.Int.succ 0)))), (BAdd ((fZ cols0 l0 r),
    (BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))))))

(** val rOW : (rel -> bexp) -> int -> int -> int -> rel -> bexp **)

let rOW sz a l0 k r =
  BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) l0)), (BMul
    ((BC (add a (Stdlib.Int.succ 0))), (BAdd ((BC
    (add (add k a) (Stdlib.Int.succ (Stdlib.Int.succ 0)))), (sz r))))))

(** val lbound :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> int -> (string * shape) list ->
    literal list -> (bexp * bexp) option **)

let rec lbound ct sz kz cols0 a l0 k mCc n0 g = function
| [] -> Some ((BC (Stdlib.Int.succ 0)), (BC (Stdlib.Int.succ 0)))
| l1 :: ls' ->
  (match l1 with
   | LPos (r, ps) ->
     (match lbound ct sz kz cols0 a l0 k mCc n0
              (app (pshapes cols0 r 0 ps) g) ls' with
      | Some p ->
        let (cb, sb) = p in
        if keyed kz g r ps
        then if fkey kz g r ps
             then Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eC ct cols0 l0 k mCc r), (BAdd ((BMul ((BC
                    (Stdlib.Int.succ (Stdlib.Int.succ 0))),
                    (rOW sz a l0 k r))), (BAdd (cb, sb)))))))), sb)
             else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eC ct cols0 l0 k mCc r), (BAdd ((BMul ((ct r),
                    (rOW sz a l0 k r))), (BAdd (cb, sb)))))))), sb)
        else if pinned kz g r ps ls'
             then Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eC ct cols0 l0 k mCc r), (BMul ((ct r), (BAdd
                    ((rOW sz a l0 k r), (BAdd (cb, sb)))))))))), sb)
             else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eC ct cols0 l0 k mCc r), (BMul ((ct r), (BAdd
                    ((rOW sz a l0 k r), (BAdd (cb, sb)))))))))), (BMul
                    ((ct r), sb)))
      | None -> None)
   | LNeg (r, ps) ->
     (match lbound ct sz kz cols0 a l0 k mCc n0 g ls' with
      | Some p ->
        let (cb, sb) = p in
        if fkey kz g r ps
        then Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               ((eC ct cols0 l0 k mCc r), (BAdd ((BMul ((BC (Stdlib.Int.succ
               (Stdlib.Int.succ 0))), (rOW sz a l0 k r))), cb)))))), sb)
        else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               ((eC ct cols0 l0 k mCc r), (BAdd ((BMul ((ct r),
               (rOW sz a l0 k r))), cb)))))), sb)
      | None -> None)
   | LBind (x, e) ->
     (match ebound n0 g e with
      | Some p ->
        let (s, ce) = p in
        (match lbound ct sz kz cols0 a l0 k mCc n0 ((x, s) :: g) ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((BMul ((BC k), ce)),
           cb)))), sb)
         | None -> None)
      | None -> None)
   | LGuard e ->
     (match ebound n0 g e with
      | Some p ->
        let (_, ce) = p in
        (match lbound ct sz kz cols0 a l0 k mCc n0 g ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((BMul ((BC k), ce)),
           cb)))), sb)
         | None -> None)
      | None -> None)
   | LIn (x, e) ->
     (match ebound n0 g e with
      | Some p ->
        let (s, ce) = p in
        (match lbound ct sz kz cols0 a l0 k mCc n0 ((x, (SL (flat s))) :: g)
                 ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BAdd
           ((BMul ((BC k), ce)), (BMul ((flat s), (BAdd ((BC (Stdlib.Int.succ
           (Stdlib.Int.succ 0))), (BAdd (cb, sb)))))))))), (BMul ((flat s),
           sb)))
         | None -> None)
      | None -> None))

(** val lvars : literal list -> int **)

let rec lvars = function
| [] -> 0
| l0 :: ls' ->
  (match l0 with
   | LPos (_, ps) -> add (length (pat_vars ps)) (lvars ls')
   | LNeg (_, _) -> lvars ls'
   | LBind (_, e) -> add (add (Stdlib.Int.succ 0) (bdepth e)) (lvars ls')
   | LGuard e -> add (bdepth e) (lvars ls')
   | LIn (_, e) -> add (add (Stdlib.Int.succ 0) (bdepth e)) (lvars ls'))

(** val lgamma :
    (rel -> int -> shape) -> int -> (string * shape) list -> literal list ->
    (string * shape) list option **)

let rec lgamma cols0 n0 g = function
| [] -> Some g
| l0 :: ls' ->
  (match l0 with
   | LPos (r, ps) -> lgamma cols0 n0 (app (pshapes cols0 r 0 ps) g) ls'
   | LNeg (_, _) -> lgamma cols0 n0 g ls'
   | LBind (x, e) ->
     (match ebound n0 g e with
      | Some p -> let (s, _) = p in lgamma cols0 n0 ((x, s) :: g) ls'
      | None -> None)
   | LGuard g0 -> lgamma cols0 n0 (gref g g0) ls'
   | LIn (x, e) ->
     (match ebound n0 g e with
      | Some p ->
        let (s, _) = p in lgamma cols0 n0 ((x, (SL (flat s))) :: g) ls'
      | None -> None))

(** val kc : (value list * value) -> (value list * value) -> int **)

let kc a b =
  vals_c (fst a) (fst b)

(** val kmerge_c :
    (value list * value) list -> (value list * value) list -> int **)

let rec kmerge_c l1 l2 =
  let rec aux l3 =
    match l1 with
    | [] -> Stdlib.Int.succ 0
    | a :: l1' ->
      (match l3 with
       | [] -> Stdlib.Int.succ 0
       | b :: l2' ->
         add (add (Stdlib.Int.succ 0) (kc a b))
           (if KeyOrder.leb a b then kmerge_c l1' l3 else aux l2'))
  in aux l2

(** val kpairs_c : (value list * value) list list -> int **)

let rec kpairs_c = function
| [] -> Stdlib.Int.succ 0
| a :: l0 ->
  (match l0 with
   | [] -> Stdlib.Int.succ 0
   | b :: rest -> add (add (Stdlib.Int.succ 0) (kmerge_c a b)) (kpairs_c rest))

(** val kall_c : int -> (value list * value) list list -> int **)

let rec kall_c fuel ls =
  add (Stdlib.Int.succ 0)
    (match ls with
     | [] -> 0
     | _ :: l0 ->
       (match l0 with
        | [] -> 0
        | _ :: _ ->
          ((fun fO fS n -> if n=0 then fO () else fS (n-1))
             (fun _ -> add (length (concat ls)) (length ls))
             (fun f -> add (kpairs_c ls) (kall_c f (kpairs ls)))
             fuel)))

(** val ksort_c : (value list * value) list -> int **)

let ksort_c l0 =
  add (length l0) (kall_c (length l0) (map (fun x -> x :: []) l0))

(** val runs_c : (value list * value) list -> int **)

let rec runs_c = function
| [] -> Stdlib.Int.succ 0
| p :: ps' ->
  let (k, _) = p in
  add (add (Stdlib.Int.succ 0) (runs_c ps'))
    (match runs ps' with
     | [] -> 0
     | p0 :: _ -> let (k', _) = p0 in vals_c k k')

module VSC = SortCost(ValueOrder)

(** val vsorted_c : value list -> int **)

let rec vsorted_c = function
| [] -> Stdlib.Int.succ 0
| x :: t0 ->
  (match t0 with
   | [] -> Stdlib.Int.succ 0
   | y :: _ ->
     add (add (Stdlib.Int.succ 0) (vcmp_c x y))
       (match value_cmp x y with
        | Lt -> vsorted_c t0
        | _ -> 0))

(** val vdedup_c : value list -> int **)

let rec vdedup_c = function
| [] -> Stdlib.Int.succ 0
| x :: t0 ->
  (match t0 with
   | [] -> Stdlib.Int.succ 0
   | y :: _ -> add (add (Stdlib.Int.succ 0) (vcmp_c x y)) (vdedup_c t0))

(** val canon_c : value list -> int **)

let canon_c l0 =
  add (vsorted_c l0)
    (if vsorted_b l0
     then 0
     else add (VSC.sort_cost vcmp_c l0) (vdedup_c (ValueSort.sort l0)))

(** val apply_agg_c : (value list * value) list -> int **)

let apply_agg_c ps = match ps with
| [] -> Stdlib.Int.succ 0
| p :: _ ->
  let (k0, _) = p in
  add
    (add (Stdlib.Int.succ 0)
      (list_sum
        (map (fun p0 -> add (Stdlib.Int.succ 0) (vals_c (fst p0) k0)) ps)))
    (if forallb (fun p0 -> vals_eqb (fst p0) k0) ps
     then add
            (add
              (add
                (add (length k0)
                  (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length ps)))
                (canon_c (map snd ps)))
              (length (canon (map snd ps))))
            (Stdlib.Int.succ (Stdlib.Int.succ 0))
     else add (add (ksort_c ps) (runs_c (ksort ps)))
            (list_sum
              (map (fun kvs ->
                add
                  (add
                    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      0))) (length (fst kvs)))
                    (canon_c (snd kvs)))
                  (length (canon (snd kvs))))
                (runs (ksort ps)))))

(** val lookup_c : (string * 'a1) list -> string -> int **)

let rec lookup_c e x =
  match e with
  | [] -> Stdlib.Int.succ 0
  | p :: e' ->
    let (y, _) = p in
    add (add (Stdlib.Int.succ 0) (scmp_c x y))
      (if (fun (a : string) b -> a == b || String.equal a b) x y
       then 0
       else lookup_c e' x)

(** val emaxn : expr -> int **)

let rec emaxn = function
| EVar x -> String.length x
| EUn (_, a) -> emaxn a
| EBin (_, a, d) -> Nat.max (emaxn a) (emaxn d)
| EPair (a, d) -> Nat.max (emaxn a) (emaxn d)
| EFst a -> emaxn a
| ESnd a -> emaxn a
| EInl (_, a) -> emaxn a
| EInr (_, a) -> emaxn a
| ECase (a, _, l0, _, r) -> Nat.max (emaxn a) (Nat.max (emaxn l0) (emaxn r))
| EIf (c, a, d) -> Nat.max (emaxn c) (Nat.max (emaxn a) (emaxn d))
| ELet (_, a, d) -> Nat.max (emaxn a) (emaxn d)
| ECons (a, d) -> Nat.max (emaxn a) (emaxn d)
| EFold (l0, i, _, _, b) -> Nat.max (emaxn l0) (Nat.max (emaxn i) (emaxn b))
| _ -> 0

(** val icost : env -> expr -> int **)

let rec icost e e0 =
  add (Stdlib.Int.succ 0)
    (match e0 with
     | EVar x -> lookup_c e x
     | EUn (o, a) ->
       add (icost e a) (match eval e a with
                        | Some va -> uc o va
                        | None -> 0)
     | EBin (o, a, d) ->
       add (icost e a)
         (match eval e a with
          | Some va ->
            add (icost e d)
              (match eval e d with
               | Some vd -> bc o va vd
               | None -> 0)
          | None -> 0)
     | EPair (a, d) ->
       add (icost e a) (match eval e a with
                        | Some _ -> icost e d
                        | None -> 0)
     | EFst a -> icost e a
     | ESnd a -> icost e a
     | EInl (_, a) -> icost e a
     | EInr (_, a) -> icost e a
     | ECase (a, x, l0, y, r) ->
       add (icost e a)
         (match eval e a with
          | Some v ->
            (match v with
             | VInl w -> icost ((x, w) :: e) l0
             | VInr w -> icost ((y, w) :: e) r
             | _ -> 0)
          | None -> 0)
     | EIf (c, a, d) ->
       add (icost e c)
         (match eval e c with
          | Some v ->
            (match v with
             | VBool b -> if b then icost e a else icost e d
             | _ -> 0)
          | None -> 0)
     | ELet (x, a, d) ->
       add (icost e a)
         (match eval e a with
          | Some va -> icost ((x, va) :: e) d
          | None -> 0)
     | ECons (a, d) ->
       add (icost e a) (match eval e a with
                        | Some _ -> icost e d
                        | None -> 0)
     | EFold (l0, i, x, acc, body0) ->
       add (icost e l0)
         (match eval e l0 with
          | Some vl ->
            add (icost e i)
              (match eval e i with
               | Some vi ->
                 let rec fc v =
                   add (Stdlib.Int.succ 0)
                     (match v with
                      | VCons (h, t0) ->
                        add (fc t0)
                          (match fold_o (fun h0 va ->
                                   eval ((x, h0) :: ((acc, va) :: e)) body0)
                                   vi t0 with
                           | Some va ->
                             icost ((x, h) :: ((acc, va) :: e)) body0
                           | None -> 0)
                      | _ -> 0)
                 in fc vl
               | None -> 0)
          | None -> 0)
     | _ -> 0)

(** val mp_c : env -> pat list -> value list -> int **)

let rec mp_c e ps vs =
  match ps with
  | [] -> Stdlib.Int.succ 0
  | p :: ps' ->
    (match vs with
     | [] -> Stdlib.Int.succ 0
     | v :: vs' ->
       add (Stdlib.Int.succ 0)
         (match p with
          | PVar x ->
            add (lookup_c e x)
              (match lookup e x with
               | Some v' ->
                 add (vcmp_c v' v)
                   (if value_eqb v' v then mp_c e ps' vs' else 0)
               | None -> mp_c ((x, v) :: e) ps' vs')
          | PWild -> mp_c e ps' vs'
          | PConst c ->
            add (vcmp_c c v) (if value_eqb c v then mp_c e ps' vs' else 0)))

(** val pmaxn : pat list -> int **)

let rec pmaxn = function
| [] -> 0
| p :: ps' ->
  (match p with
   | PVar x -> Nat.max (String.length x) (pmaxn ps')
   | _ -> pmaxn ps')

(** val mem_c : rel -> rel list -> int **)

let mem_c r l0 =
  add (Stdlib.Int.succ 0)
    (list_sum (map (fun y -> add (Stdlib.Int.succ 0) (scmp_c r y)) l0))

(** val bv_c : env -> pat -> int **)

let bv_c e = function
| PVar x -> lookup_c e x
| _ -> Stdlib.Int.succ 0

(** val cands_c :
    rel list -> rel list -> index -> env -> rel -> pat list -> int **)

let cands_c rels srels ix e r ps =
  add
    (add (add (Stdlib.Int.succ 0) (mem_c r rels))
      (if mem0 r rels
       then (match ps with
             | [] -> 0
             | p0 :: _ -> bv_c e p0)
       else 0))
    (match if mem0 r rels
           then (match ps with
                 | [] -> None
                 | p0 :: _ -> bound_val e p0)
           else None with
     | Some v -> rm_first_c ix.ix_map (VPair ((VStr r), v))
     | None ->
       add (mem_c r srels)
         (if mem0 r srels
          then rm_get_c ix.ix_map (VStr r)
          else Stdlib.Int.succ 0))

(** val ebix_c :
    rel list -> rel list -> index -> db -> literal list -> env -> int **)

let rec ebix_c rels srels ix d ls e =
  match ls with
  | [] -> Stdlib.Int.succ 0
  | l0 :: ls' ->
    (match l0 with
     | LPos (r, ps) ->
       add (add (Stdlib.Int.succ 0) (cands_c rels srels ix e r ps))
         (list_sum
           (map (fun f ->
             add
               (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (scmp_c (fst f) r))
               (if (fun (a : string) b -> a == b || String.equal a b) 
                     (fst f) r
                then add (mp_c e ps (snd f))
                       (match match_pats e ps (snd f) with
                        | Some e' ->
                          add (ebix_c rels srels ix d ls' e')
                            (length (eval_body_ix rels srels ix d ls' e'))
                        | None -> 0)
                else 0))
             (cands rels srels ix d e r ps)))
     | LNeg (r, ps) ->
       add
         (add (add (Stdlib.Int.succ 0) (cands_c rels srels ix e r ps))
           (list_sum
             (map (fun f ->
               add
                 (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
                   (scmp_c (fst f) r))
                 (mp_c e ps (snd f)))
               (cands rels srels ix d e r ps))))
         (if existsb (matches e r ps) (cands rels srels ix d e r ps)
          then 0
          else ebix_c rels srels ix d ls' e)
     | LBind (x, e0) ->
       add (add (Stdlib.Int.succ 0) (icost e e0))
         (match eval e e0 with
          | Some v -> ebix_c rels srels ix d ls' ((x, v) :: e)
          | None -> 0)
     | LGuard e0 ->
       add (add (Stdlib.Int.succ 0) (icost e e0))
         (match eval e e0 with
          | Some v ->
            (match v with
             | VBool b -> if b then ebix_c rels srels ix d ls' e else 0
             | _ -> 0)
          | None -> 0)
     | LIn (x, e0) ->
       add (add (Stdlib.Int.succ 0) (icost e e0))
         (match eval e e0 with
          | Some l1 ->
            add (add (Stdlib.Int.succ 0) (length (elems l1)))
              (list_sum
                (map (fun v ->
                  add
                    (add (Stdlib.Int.succ 0)
                      (ebix_c rels srels ix d ls' ((x, v) :: e)))
                    (length (eval_body_ix rels srels ix d ls' ((x, v) :: e))))
                  (elems l1)))
          | None -> 0))

(** val lmaxn : literal list -> int **)

let rec lmaxn = function
| [] -> 0
| l0 :: ls' ->
  (match l0 with
   | LPos (_, ps) -> Nat.max (pmaxn ps) (lmaxn ls')
   | LNeg (_, ps) -> Nat.max (pmaxn ps) (lmaxn ls')
   | LBind (x, e) -> Nat.max (String.length x) (Nat.max (emaxn e) (lmaxn ls'))
   | LGuard e -> Nat.max (emaxn e) (lmaxn ls')
   | LIn (x, e) -> Nat.max (String.length x) (Nat.max (emaxn e) (lmaxn ls')))

(** val eCI :
    (rel -> bexp) -> (rel -> int -> shape) -> int -> int -> int -> int -> int
    -> rel -> bexp **)

let eCI ct cols0 l0 k mCc nL r r0 =
  BAdd ((BC
    (add
      (add
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          0)))))))
          (mul (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) r)
            (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))
        (mul k (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) nL)))
      mCc)),
    (BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))),
    (BMul ((BAdd ((ct r0), (BC (Stdlib.Int.succ 0)))), (BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))) l0)),
    (flat (cols0 r0 0)))))))))

(** val rOWI : (rel -> bexp) -> int -> int -> int -> int -> rel -> bexp **)

let rOWI sz a l0 k nL r =
  BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) l0)), (BMul
    ((BC (add a (Stdlib.Int.succ 0))), (BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
      (mul (add k a) (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) nL)))),
    (sz r))))))

(** val qI : int -> int -> int **)

let qI k nL =
  add (Stdlib.Int.succ (Stdlib.Int.succ 0))
    (mul k (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) nL))

(** val ibound :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> int -> int -> int ->
    (string * shape) list -> literal list -> (bexp * bexp) option **)

let rec ibound ct sz kz cols0 a l0 k mCc n0 nL r g = function
| [] -> Some ((BC (Stdlib.Int.succ 0)), (BC (Stdlib.Int.succ 0)))
| l1 :: ls' ->
  (match l1 with
   | LPos (r0, ps) ->
     (match ibound ct sz kz cols0 a l0 k mCc n0 nL r
              (app (pshapes cols0 r0 0 ps) g) ls' with
      | Some p ->
        let (cb, sb) = p in
        if keyed kz g r0 ps
        then if fkey kz g r0 ps
             then Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eCI ct cols0 l0 k mCc nL r r0), (BAdd ((BMul ((BC
                    (Stdlib.Int.succ (Stdlib.Int.succ 0))),
                    (rOWI sz a l0 k nL r0))), (BAdd (cb, sb)))))))), sb)
             else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
                    ((eCI ct cols0 l0 k mCc nL r r0), (BAdd ((BMul ((ct r0),
                    (rOWI sz a l0 k nL r0))), (BAdd (cb, sb)))))))), sb)
        else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               ((eCI ct cols0 l0 k mCc nL r r0), (BMul ((ct r0), (BAdd
               ((rOWI sz a l0 k nL r0), (BAdd (cb, sb)))))))))), (BMul
               ((ct r0), sb)))
      | None -> None)
   | LNeg (r0, ps) ->
     (match ibound ct sz kz cols0 a l0 k mCc n0 nL r g ls' with
      | Some p ->
        let (cb, sb) = p in
        if fkey kz g r0 ps
        then Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               ((eCI ct cols0 l0 k mCc nL r r0), (BAdd ((BMul ((BC
               (Stdlib.Int.succ (Stdlib.Int.succ 0))),
               (rOWI sz a l0 k nL r0))), cb)))))), sb)
        else Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd
               ((eCI ct cols0 l0 k mCc nL r r0), (BAdd ((BMul ((ct r0),
               (rOWI sz a l0 k nL r0))), cb)))))), sb)
      | None -> None)
   | LBind (x, e) ->
     (match ebound n0 g e with
      | Some p ->
        let (s, ce) = p in
        (match ibound ct sz kz cols0 a l0 k mCc n0 nL r ((x, s) :: g) ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((BMul ((BC
           (qI k nL)), ce)), cb)))), sb)
         | None -> None)
      | None -> None)
   | LGuard e ->
     (match ebound n0 g e with
      | Some p ->
        let (_, ce) = p in
        (match ibound ct sz kz cols0 a l0 k mCc n0 nL r g ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((BMul ((BC
           (qI k nL)), ce)), cb)))), sb)
         | None -> None)
      | None -> None)
   | LIn (x, e) ->
     (match ebound n0 g e with
      | Some p ->
        let (s, ce) = p in
        (match ibound ct sz kz cols0 a l0 k mCc n0 nL r ((x, (SL
                 (flat s))) :: g) ls' with
         | Some p0 ->
           let (cb, sb) = p0 in
           Some ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BAdd
           ((BMul ((BC (qI k nL)), ce)), (BMul ((flat s), (BAdd ((BC
           (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BAdd (cb, sb)))))))))),
           (BMul ((flat s), sb)))
         | None -> None)
      | None -> None))

(** val ceval_list_c : value list -> cexpr list -> int **)

let ceval_list_c sv es =
  add (Stdlib.Int.succ 0)
    (list_sum (map (fun e -> add (Stdlib.Int.succ 0) (ccost sv e)) es))

(** val heads_out_c : prule -> value list list -> int **)

let heads_out_c pr sl =
  match pr.pr_agg with
  | Some ce ->
    add
      (add (Stdlib.Int.succ 0)
        (list_sum
          (map (fun sv ->
            add
              (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
                (ceval_list_c sv pr.pr_args))
              (ccost sv ce))
            sl)))
      (apply_agg_c
        (flat_map (fun sv ->
          match ceval_list sv pr.pr_args with
          | Some k ->
            (match ceval sv ce with
             | Some v -> (k, v) :: []
             | None -> [])
          | None -> []) sl))
  | None ->
    add (Stdlib.Int.succ 0)
      (list_sum
        (map (fun sv ->
          add (Stdlib.Int.succ (Stdlib.Int.succ 0))
            (ceval_list_c sv pr.pr_args))
          sl))

(** val resolve_c : rmap -> pplan -> int **)

let resolve_c m p =
  add (Stdlib.Int.succ 0)
    (list_sum
      (map (fun st ->
        add (Stdlib.Int.succ 0)
          (match st with
           | PScan (r, _, _) -> find_c (VStr r) m
           | PNot (r, _, _) -> find_c (VStr r) m
           | _ -> 0))
        p))

(** val plan_out_c : rmap -> prule -> int **)

let plan_out_c m pr =
  match pr.pr_copy with
  | Some p ->
    let (x, _) = p in
    add (add (rm_get_c m (VStr x)) (Stdlib.Int.succ 0))
      (list_sum
        (map (fun f ->
          add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length (snd f)))
          (rm_get m (VStr x))))
  | None ->
    let rp = resolve_plan m pr.pr_plan in
    add (add (add (resolve_c m pr.pr_plan) (Stdlib.Int.succ 0)) (length rp))
      (if rp_empty rp
       then 0
       else add (rexec_c rp []) (heads_out_c pr (rexec rp [])))

(** val maxb : bexp list -> bexp **)

let rec maxb = function
| [] -> BC 0
| b :: l' -> BMax (b, (maxb l'))

(** val sumb : bexp list -> bexp **)

let rec sumb = function
| [] -> BC 0
| b :: l' -> BAdd (b, (sumb l'))

(** val ebounds :
    int -> (string * shape) list -> expr list -> (shape * bexp) list option **)

let rec ebounds n0 g = function
| [] -> Some []
| e :: es' ->
  (match ebound n0 g e with
   | Some p ->
     (match ebounds n0 g es' with
      | Some ps -> Some (p :: ps)
      | None -> None)
   | None -> None)

(** val rule_K : rule -> int **)

let rule_K r =
  add
    (add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (lvars r.body))
      (list_sum (map bdepth r.head_args)))
    (match r.ragg with
     | Some e -> bdepth e
     | None -> 0)

(** val pis : string -> pat -> bool **)

let pis y = function
| PVar z0 -> (fun (a : string) b -> a == b || String.equal a b) z0 y
| _ -> false

(** val key_lit : string list -> literal list -> (rel * pat list) option **)

let rec key_lit ys = function
| [] -> None
| l0 :: ls' ->
  (match l0 with
   | LPos (x, ps) ->
     if forallb (fun y -> existsb (pis y) ps) ys
     then Some (x, ps)
     else key_lit ys ls'
   | _ -> key_lit ys ls')

(** val key_src : rule -> rel option **)

let key_src r =
  match evars r.head_args with
  | Some ys ->
    if forallb (fun l0 ->
         forallb (fun y ->
           negb
             (existsb ((fun (a : string) b -> a == b || String.equal a b) y)
               (lbinds l0)))
           ys)
         r.body
    then option_map fst (key_lit ys r.body)
    else None
  | None -> None

(** val pidx : string -> pat list -> int **)

let rec pidx y = function
| [] -> 0
| p :: ps' -> if pis y p then 0 else Stdlib.Int.succ (pidx y ps')

(** val vsrc : rule -> string -> (rel * int) option **)

let vsrc r y =
  if forallb (fun l0 ->
       negb
         (existsb ((fun (a : string) b -> a == b || String.equal a b) y)
           (lbinds l0)))
       r.body
  then (match key_lit (y :: []) r.body with
        | Some p -> let (x, ps) = p in Some (x, (pidx y ps))
        | None -> None)
  else None

(** val csrc : rule -> int -> (rel * int) option **)

let csrc r k =
  match copy_of r with
  | Some p -> let (x, _) = p in Some (x, k)
  | None ->
    (match nth_error r.head_args k with
     | Some e -> (match e with
                  | EVar y -> vsrc r y
                  | _ -> None)
     | None -> None)

(** val rbound :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp ->
    rule -> ((bexp * bexp) * bexp) option **)

let rbound ct sz kz cols0 dm a l0 mCc n0 lg r =
  let k = rule_K r in
  (match copy_of r with
   | Some p ->
     let (x, _) = p in
     Some (((BAdd ((BC
     (add mCc (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))),
     (BMul ((ct x), (BC (add a (Stdlib.Int.succ (Stdlib.Int.succ 0)))))))),
     (ct x)), (sz x))
   | None ->
     (match lbound ct sz kz cols0 a l0 k mCc n0 [] r.body with
      | Some p ->
        let (cb, sb) = p in
        (match lgamma cols0 n0 [] r.body with
         | Some gf0 ->
           (match ebounds n0 gf0 r.head_args with
            | Some hs ->
              let argc =
                sumb
                  (map (fun p0 -> BAdd ((BC (Stdlib.Int.succ 0)), (BMul ((BC
                    k), (snd p0))))) hs)
              in
              let argz = BAdd ((BC (Stdlib.Int.succ 0)),
                (sumb
                  (map (fun p0 -> BAdd ((BC (Stdlib.Int.succ 0)),
                    (flat (fst p0)))) hs)))
              in
              let res0 = BC
                (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
                  (mul
                    (mul (Stdlib.Int.succ (Stdlib.Int.succ 0))
                      (length r.body))
                    (add mCc (Stdlib.Int.succ (Stdlib.Int.succ 0)))))
              in
              (match r.ragg with
               | Some e ->
                 (match ebound n0 gf0 e with
                  | Some p0 ->
                    let (se, ce) = p0 in
                    let kzb = BAdd ((BC (Stdlib.Int.succ 0)),
                      (sumb
                        (map (fun p1 -> BAdd ((BC (Stdlib.Int.succ 0)),
                          (flat (fst p1)))) hs)))
                    in
                    let vz = flat se in
                    Some (((BAdd (res0, (BAdd (cb, (BAdd ((BC
                    (Stdlib.Int.succ 0)), (BAdd ((BMul (sb, (BAdd ((BC
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ 0))))), (BAdd (argc, (BMul ((BC k),
                    ce)))))))), (BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                    0))))))))))))))))))))), (BMul ((BAdd (kzb, (BAdd (vz, (BC
                    (Stdlib.Int.succ (Stdlib.Int.succ 0))))))), (BMul (lg,
                    (BAdd (sb, (BC (Stdlib.Int.succ 0)))))))))))))))))),
                    (match r.head_args with
                     | [] -> BC (Stdlib.Int.succ 0)
                     | _ :: l1 ->
                       (match l1 with
                        | [] ->
                          (match csrc r 0 with
                           | Some p1 -> let (x, j) = p1 in dm x j
                           | None ->
                             (match key_src r with
                              | Some x -> ct x
                              | None -> sb))
                        | _ :: _ ->
                          (match key_src r with
                           | Some x -> ct x
                           | None -> sb)))),
                    (BAdd (argz, (BAdd ((BC (Stdlib.Int.succ 0)), (BAdd ((BC
                    (Stdlib.Int.succ 0)), (BMul (sb, (BAdd ((BC
                    (Stdlib.Int.succ 0)), vz)))))))))))
                  | None -> None)
               | None ->
                 Some (((BAdd (res0, (BAdd (cb, (BAdd ((BC (Stdlib.Int.succ
                   0)), (BMul (sb, (BAdd ((BC (Stdlib.Int.succ
                   (Stdlib.Int.succ (Stdlib.Int.succ 0)))), argc)))))))))),
                   sb), argz))
            | None -> None)
         | None -> None)
      | None -> None))

(** val rcol : (rel -> int -> shape) -> int -> rule -> int -> shape **)

let rcol cols0 n0 r k =
  match copy_of r with
  | Some p -> let (x, _) = p in cols0 x k
  | None ->
    (match lgamma cols0 n0 [] r.body with
     | Some gf0 ->
       (match ebounds n0 gf0 r.head_args with
        | Some hs ->
          (match nth_error hs k with
           | Some p -> let (s, _) = p in s
           | None -> SL (BC 0))
        | None -> SL (BC 0))
     | None -> SL (BC 0))

(** val rsols :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> rule -> bexp **)

let rsols ct sz kz cols0 a l0 mCc n0 r =
  match lbound ct sz kz cols0 a l0 (rule_K r) mCc n0 [] r.body with
  | Some p -> let (_, sb) = p in sb
  | None -> BC 0

(** val racol :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> rule -> shape **)

let racol ct sz kz cols0 a l0 mCc n0 r =
  match r.ragg with
  | Some e ->
    (match lgamma cols0 n0 [] r.body with
     | Some gf0 ->
       (match ebound n0 gf0 e with
        | Some p ->
          let (se, _) = p in SV ((rsols ct sz kz cols0 a l0 mCc n0 r), se)
        | None -> SL (BC 0))
     | None -> SL (BC 0))
  | None -> SL (BC 0)

(** val stratum_c : splan -> prule list -> rmap -> int **)

let stratum_c sp prs m =
  let m1 = rm_index sp.sp_ix m in
  add
    (add (add (rm_index_c sp.sp_ix m) (Stdlib.Int.succ 0))
      (list_sum
        (map (fun pr -> add (plan_out_c m1 pr) (length (plan_out m1 pr))) prs)))
    (rm_add_c (flat_map (plan_out m1) prs) m1)

(** val rule_KI : rule -> int **)

let rule_KI r =
  add (add (lvars r.body) (list_sum (map bdepth r.head_args)))
    (match r.ragg with
     | Some e -> bdepth e
     | None -> 0)

(** val rule_NL : rule -> int **)

let rule_NL r =
  Nat.max (lmaxn r.body)
    (Nat.max (fold_right Nat.max 0 (map emaxn r.head_args))
      (match r.ragg with
       | Some e -> emaxn e
       | None -> 0))

(** val isols :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> rule -> bexp **)

let isols ct sz kz cols0 a l0 mCc n0 r =
  match ibound ct sz kz cols0 a l0 (rule_KI r) mCc n0 (rule_NL r)
          (length r.body) [] r.body with
  | Some p -> let (_, sb) = p in sb
  | None -> BC 0

(** val keep_holds_c : rmap -> fact -> (string list * literal list) -> int **)

let keep_holds_c m f k =
  add (mp_c [] (map (fun x -> PVar x) (fst k)) (snd f))
    (match match_pats [] (map (fun x -> PVar x) (fst k)) (snd f) with
     | Some e ->
       add (Stdlib.Int.succ 0)
         (ebix_c (ix_rels (fst k) (snd k)) (body_rels (snd k)) { ix_map = m;
           ix_srels = [] } [] (snd k) e)
     | None -> 0)

(** val lost_c : rmap -> (string list * literal list) list -> fact -> int **)

let lost_c m keeps f =
  add (Stdlib.Int.succ 0)
    (list_sum
      (map (fun k -> add (Stdlib.Int.succ 0) (keep_holds_c m f k)) keeps))

(** val in_rmap_c : rmap -> fact -> int **)

let in_rmap_c m f =
  add
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
      (rm_first_c m (first_key f)))
    (list_sum
      (map (fun g -> add (Stdlib.Int.succ 0) (fcmp_c f g))
        (rm_first m (first_key f))))

(** val outs_c : rmap -> rule list -> int **)

let outs_c m rs =
  add (Stdlib.Int.succ 0)
    (list_sum
      (map (fun r ->
        add (plan_out_c m (compile_rule r)) (length (flat_out m r))) rs))

(** val lost : rmap -> nplan -> fact -> bool **)

let lost m np f =
  negb (existsb (keep_holds m f) np.np_keeps)

(** val rel_delta_c0 : rmap -> nplan -> int **)

let rel_delta_c0 m np =
  let outs = flat_map (flat_out m) np.np_gens in
  let gen0 = norm outs in
  add
    (add (add (add (outs_c m np.np_gens) (norm_c outs)) (Stdlib.Int.succ 0))
      (list_sum
        (map (fun f ->
          add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (in_rmap_c m f)) gen0)))
    (match np.np_mode with
     | KAll -> Stdlib.Int.succ 0
     | KAnti cs ->
       let outs' = flat_map (flat_out m) cs in
       add
         (add (add (add (outs_c m cs) (norm_c outs')) (Stdlib.Int.succ 0))
           (list_sum (map (lost_c m np.np_keeps) (norm outs'))))
         (fresh_c (filter (lost m np) (norm outs')) gen0)
     | KScan ->
       add
         (add
           (add (add (rfacts_c m np.np_rel) (norm_c (rfacts m np.np_rel)))
             (Stdlib.Int.succ 0))
           (list_sum (map (lost_c m np.np_keeps) (norm (rfacts m np.np_rel)))))
         (fresh_c (filter (lost m np) (norm (rfacts m np.np_rel))) gen0))

(** val next_one_c0 :
    rmap -> (((rmap * db) * db) * rel list) -> nplan -> int **)

let next_one_c0 m st np =
  let (p, _) = st in
  let (p0, _) = p in
  let (acc, _) = p0 in
  let (a, r) = rel_delta m np in
  add (add (rel_delta_c0 m np) (Stdlib.Int.succ (Stdlib.Int.succ 0)))
    (if (||) (nonempty0 a) (nonempty0 r)
     then add
            (add
              (add
                (add
                  (add
                    (add
                      (add (rm_set_c acc np.np_rel) (rfacts_c m np.np_rel))
                      (norm_c (rfacts m np.np_rel)))
                    (fresh_c (norm (rfacts m np.np_rel)) r))
                  (merge_c a (fresh (norm (rfacts m np.np_rel)) r)))
                (length a))
              (length r))
            (Stdlib.Int.succ (Stdlib.Int.succ 0))
     else 0)

(** val skip_c : rmap -> rel list -> rmap -> nplan -> int **)

let skip_c p chp mf np =
  add (Stdlib.Int.succ 0)
    (match np.np_mode with
     | KScan ->
       add (add (mem_c np.np_rel chp) (Stdlib.Int.succ 0))
         (list_sum
           (map (fun y ->
             add
               (add
                 (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
                   (rm_get_c mf (VStr y)))
                 (rm_get_c p (VStr y)))
               (facts_eqb_c (rm_get mf (VStr y)) (rm_get p (VStr y))))
             (np_reads np)))
     | _ -> 0)

(** val nskip_c : rmap option -> pstate -> rmap -> nplan -> int **)

let nskip_c po ps mf np =
  match po with
  | Some p ->
    (match ps.ps_dirty with
     | Some chp -> skip_c p chp mf np
     | None -> Stdlib.Int.succ 0)
  | None -> Stdlib.Int.succ 0

(** val next_step_q_c :
    (nplan -> int) -> (nplan -> bool) -> rmap -> nplan list -> rmap -> int **)

let next_step_q_c qc q m nps acc =
  fold_c (fun st np -> add (qc np) (if q np then 0 else next_one_c0 m st np))
    (fun st np -> if q np then st else next_one m st np) nps (((acc, []),
    []), [])

(** val kbound :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> bexp -> (string list * literal
    list) -> bexp option **)

let kbound ct sz kz cols0 a l0 mCc n0 z0 k =
  let nL = Nat.max (pmaxn (map (fun x -> PVar x) (fst k))) (lmaxn (snd k)) in
  (match ibound ct sz kz cols0 a l0 (add (length (fst k)) (lvars (snd k)))
           mCc n0 nL (length (snd k)) (map (fun y -> (y, (SL z0))) (fst k))
           (snd k) with
   | Some p ->
     let (cb, _) = p in
     Some (BAdd ((BC
     (add (Stdlib.Int.succ 0)
       (mul (add a (Stdlib.Int.succ 0))
         (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
           (mul a (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) nL)))))),
     (BAdd ((BMul ((BC (add a (Stdlib.Int.succ 0))), z0)), cb))))
   | None -> None)

(** val kbounds :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> int -> int -> int -> int -> bexp -> (string list * literal
    list) list -> bexp option **)

let rec kbounds ct sz kz cols0 a l0 mCc n0 z0 = function
| [] -> Some (BC (Stdlib.Int.succ 0))
| k :: ks' ->
  (match kbound ct sz kz cols0 a l0 mCc n0 z0 k with
   | Some c ->
     (match kbounds ct sz kz cols0 a l0 mCc n0 z0 ks' with
      | Some cs -> Some (BAdd ((BAdd ((BC (Stdlib.Int.succ 0)), c)), cs))
      | None -> None)
   | None -> None)

(** val gbounds :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp ->
    rule list -> ((bexp * bexp) * bexp) list option **)

let rec gbounds ct sz kz cols0 dm a l0 mCc n0 lg = function
| [] -> Some []
| r :: rs' ->
  (match rbound ct sz kz cols0 dm a l0 mCc n0 lg r with
   | Some p ->
     (match gbounds ct sz kz cols0 dm a l0 mCc n0 lg rs' with
      | Some bs -> Some (p :: bs)
      | None -> None)
   | None -> None)

(** val gcost : ((bexp * bexp) * bexp) list -> bexp **)

let gcost bs =
  sumb (map (fun t0 -> let (y, _) = t0 in let (c, k) = y in BAdd (c, k)) bs)

(** val gcnt : ((bexp * bexp) * bexp) list -> bexp **)

let gcnt bs =
  sumb (map (fun t0 -> let (y, _) = t0 in let (_, k) = y in k) bs)

(** val gsz : ((bexp * bexp) * bexp) list -> bexp **)

let gsz bs =
  maxb (map (fun t0 -> let (_, z0) = t0 in z0) bs)

(** val fXb : (rel -> bexp) -> int -> rel -> bexp -> bexp **)

let fXb sz l0 x z0 =
  BAdd ((BC (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)), (BMax ((sz x),
    z0)))

(** val normb : bexp -> bexp -> bexp -> bexp **)

let normb lg k f =
  BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))), (BMul ((BAdd
    (f, (BC (Stdlib.Int.succ 0)))), (BMul (lg, (BAdd (k, (BC (Stdlib.Int.succ
    0)))))))))

(** val in_rmapb :
    (rel -> bexp) -> (rel -> int list list) -> (rel -> int -> shape) -> int
    -> int -> rel -> bexp -> bexp **)

let in_rmapb ct kz cols0 l0 mCc x f =
  BAdd ((BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0)))) mCc)),
    (BAdd ((BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))), (BMul ((BAdd ((ct x), (BC (Stdlib.Int.succ 0)))), (BAdd
    ((flat (cols0 x 0)), (BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))) l0)))))))),
    (BMul
    ((if existsb (fun k ->
           match k with
           | [] -> false
           | y :: l1 ->
             ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                match l1 with
                | [] -> true
                | _ :: _ -> false)
                (fun _ -> false)
                y))
           (kz x)
      then BC (Stdlib.Int.succ (Stdlib.Int.succ 0))
      else ct x),
    (BAdd ((BC (Stdlib.Int.succ 0)), f)))))))

(** val dbound :
    (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int
    -> shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp ->
    nplan -> (((bexp * bexp) * bexp) * bexp) option **)

let dbound ct sz kz cols0 dm a l0 mCc n0 lg np =
  let x = np.np_rel in
  (match gbounds ct sz kz cols0 dm a l0 mCc n0 lg np.np_gens with
   | Some gs ->
     let nG = gcnt gs in
     let f = fXb sz l0 x (gsz gs) in
     let gen0 = BAdd ((BAdd ((BC (Stdlib.Int.succ 0)), (gcost gs))), (BAdd
       ((normb lg nG f), (BAdd ((BC (Stdlib.Int.succ 0)), (BMul (nG, (BAdd
       ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))),
       (in_rmapb ct kz cols0 l0 mCc x f))))))))))
     in
     (match np.np_mode with
      | KAll ->
        Some ((((BAdd (gen0, (BC (Stdlib.Int.succ 0)))), nG), (BC 0)), f)
      | KAnti cs ->
        (match gbounds ct sz kz cols0 dm a l0 mCc n0 lg cs with
         | Some gc ->
           let nC = gcnt gc in
           let f' = fXb sz l0 x (BMax ((gsz gs), (gsz gc))) in
           (match kbounds ct sz kz cols0 a l0 mCc n0 (BMax ((sz x),
                    (gsz gc))) np.np_keeps with
            | Some kc0 ->
              Some ((((BAdd (gen0, (BAdd ((BAdd ((BC (Stdlib.Int.succ 0)),
                (gcost gc))), (BAdd ((normb lg nC f'), (BAdd ((BC
                (Stdlib.Int.succ 0)), (BAdd ((BMul (nC, kc0)), (BMul ((BAdd
                (nC, (BAdd (nG, (BC (Stdlib.Int.succ 0)))))), (BAdd (f', (BC
                (Stdlib.Int.succ 0)))))))))))))))), nG), nC), f')
            | None -> None)
         | None -> None)
      | KScan ->
        (match kbounds ct sz kz cols0 a l0 mCc n0 (sz x) np.np_keeps with
         | Some kc0 ->
           Some ((((BAdd (gen0, (BAdd ((BC (add mCc (Stdlib.Int.succ 0))),
             (BAdd ((BMul ((BAdd ((ct x), (BC (Stdlib.Int.succ 0)))), (BAdd
             (f, (BC (Stdlib.Int.succ 0)))))), (BAdd ((BC (Stdlib.Int.succ
             0)), (BAdd ((BMul ((ct x), kc0)), (BMul ((BAdd ((ct x), (BAdd
             (nG, (BC (Stdlib.Int.succ 0)))))), (BAdd (f, (BC
             (Stdlib.Int.succ 0)))))))))))))))), nG), (ct x)), f)
         | None -> None))
   | None -> None)

(** val dirty_c : rset -> rel list -> int **)

let dirty_c d rs =
  add (Stdlib.Int.succ 0)
    (list_sum (map (fun x -> add (Stdlib.Int.succ 0) (smem_c (VStr x) d)) rs))

(** val dirty_in_c : rset option -> rel list -> int **)

let dirty_in_c dirty0 rs =
  match dirty0 with
  | Some d -> dirty_c d rs
  | None -> Stdlib.Int.succ 0

(** val ch_c : rmap -> rmap -> rel list -> int **)

let ch_c m m1 hs =
  add (Stdlib.Int.succ 0)
    (list_sum
      (map (fun r ->
        add
          (add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (rfacts_c m r))
            (rfacts_c m1 r))
          (facts_eqb_c (rfacts m r) (rfacts m1 r)))
        hs))

(** val rs_add_all_c : rel list -> rset -> int **)

let rs_add_all_c l0 d =
  fold_c (fun s x -> add (Stdlib.Int.succ 0) (sadd_c (VStr x) s)) (fun s x ->
    RSet.add (VStr x) s) l0 d

(** val chs : rmap -> rmap -> splan -> rel list **)

let chs m m1 sp =
  filter (fun r -> negb (facts_eqb (rfacts m r) (rfacts m1 r))) sp.sp_heads

(** val run_strata_cp_c :
    int -> (splan * prule list) list -> rset option -> rmap -> int **)

let rec run_strata_cp_c fuel sps dirty0 m =
  match sps with
  | [] -> Stdlib.Int.succ 0
  | p :: sps' ->
    let (sp, prs) = p in
    add (add (dirty_in_c dirty0 sp.sp_reads) (Stdlib.Int.succ 0))
      (if dirty_in dirty0 sp.sp_reads
       then add
              (add (rm_clear_c sp.sp_heads m)
                (stratum_c sp prs (rm_clear sp.sp_heads m)))
              (match stratum_mp fuel sp prs (rm_clear sp.sp_heads m) with
               | Some m1 ->
                 add
                   (add (ch_c m m1 sp.sp_heads)
                     (match dirty0 with
                      | Some d -> rs_add_all_c (chs m m1 sp) d
                      | None -> 0))
                   (run_strata_cp_c fuel sps'
                     (option_map (rs_add_all (chs m m1 sp)) dirty0) m1)
               | None -> 0)
       else run_strata_cp_c fuel sps' dirty0 m)

(** val nfind_c : int -> NatSet.Raw.tree -> int **)

let rec nfind_c x = function
| NatSet.Raw.Leaf -> Stdlib.Int.succ 0
| NatSet.Raw.Node (_, l0, y, r) ->
  add (Stdlib.Int.succ (Stdlib.Int.succ 0))
    (match NatOT.compare x y with
     | Eq -> 0
     | Lt -> nfind_c x l0
     | Gt -> nfind_c x r)

(** val nins_c : int -> NatSet.Raw.tree -> int **)

let rec nins_c x = function
| NatSet.Raw.Leaf -> Stdlib.Int.succ 0
| NatSet.Raw.Node (_, l0, y, r) ->
  add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) bAL)
    (match NatOT.compare x y with
     | Eq -> 0
     | Lt -> nins_c x l0
     | Gt -> nins_c x r)

(** val nmem_c : int -> NatSet.t -> int **)

let nmem_c x s =
  nfind_c x (NatSet.this s)

(** val nadd_c : int -> NatSet.t -> int **)

let nadd_c x s =
  add (nins_c x (NatSet.this s)) bAL

(** val ds_add1_c : rdmap -> rel -> NatSet.t -> int **)

let ds_add1_c rd x ds =
  add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (find_c (VStr x) rd))
    (fold_c (fun ds0 j -> add (Stdlib.Int.succ 0) (nadd_c j ds0))
      (fun ds0 j -> NatSet.add j ds0) (rd_get rd x) ds)

(** val ds_add_c : rdmap -> rel list -> NatSet.t -> int **)

let ds_add_c rd l0 ds =
  fold_c (fun ds0 x -> add (Stdlib.Int.succ 0) (ds_add1_c rd x ds0))
    (fun ds0 x -> ds_add1 rd x ds0) l0 ds

(** val ds_of_c : rdmap -> rset -> int **)

let ds_of_c rd d =
  add
    (add (Stdlib.Int.succ 0)
      (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (RSet.cardinal d)))
    (fold_c (fun ds v ->
      add (Stdlib.Int.succ 0)
        (match v with
         | VStr x -> ds_add1_c rd x ds
         | _ -> 0))
      (fun ds v -> match v with
                   | VStr x -> ds_add1 rd x ds
                   | _ -> ds)
      (RSet.elements d) NatSet.empty)

(** val run_strata_ivm_r_c :
    int -> rdmap -> int -> (splan * prule list) list -> NatSet.t -> rset ->
    rmap -> rmap -> int **)

let rec run_strata_ivm_r_c fuel rd i sps dS d p m =
  match sps with
  | [] -> Stdlib.Int.succ 0
  | p0 :: sps' ->
    let (sp, prs) = p0 in
    add (add (nmem_c i dS) (Stdlib.Int.succ 0))
      (if NatSet.mem i dS
       then add
              (add (rm_clear_c sp.sp_heads m)
                (stratum_c sp prs (rm_clear sp.sp_heads m)))
              (match stratum_ivm fuel sp prs p d m with
               | Some m1 ->
                 add
                   (add
                     (add (ch_c m m1 sp.sp_heads)
                       (ds_add_c rd (chs m m1 sp) dS))
                     (rs_add_all_c (chs m m1 sp) d))
                   (run_strata_ivm_r_c fuel rd (Stdlib.Int.succ i) sps'
                     (ds_add rd (chs m m1 sp) dS)
                     (rs_add_all (chs m m1 sp) d) p m1)
               | None -> 0)
       else run_strata_ivm_r_c fuel rd (Stdlib.Int.succ i) sps' dS d p m)

(** val rdn : (splan * prule list) list -> int **)

let rdn sps =
  list_sum (map (fun p -> length (fst p).sp_reads) sps)

(** val sM : int -> value list -> int **)

let sM l0 kS =
  mul (add (length kS) (Stdlib.Int.succ (Stdlib.Int.succ 0)))
    (add (add l0 bAL) (Stdlib.Int.succ 0))

(** val fINDC : int -> value list -> int **)

let fINDC l0 kS =
  mul (add (length kS) (Stdlib.Int.succ 0)) (add l0 (Stdlib.Int.succ 0))

(** val nADD : int -> int **)

let nADD nS =
  add
    (mul (add nS (Stdlib.Int.succ 0))
      (add bAL (Stdlib.Int.succ (Stdlib.Int.succ 0))))
    bAL

(** val dA1 : int -> value list -> int -> int -> int **)

let dA1 l0 kS nS rN =
  add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (fINDC l0 kS))
    (add (Stdlib.Int.succ 0) (mul rN (add (Stdlib.Int.succ 0) (nADD nS))))

(** val dsof_b : int -> value list -> int -> int -> int **)

let dsof_b l0 kS nS rN =
  add
    (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length kS)))
    (mul (length kS) (add (Stdlib.Int.succ 0) (dA1 l0 kS nS rN)))

(** val uniq_c : rel list -> int **)

let rec uniq_c = function
| [] -> Stdlib.Int.succ 0
| x :: l' -> add (add (Stdlib.Int.succ 0) (mem_c x l')) (uniq_c l')

(** val fact_rels_c : db -> int **)

let fact_rels_c fs =
  add (length fs) (uniq_c (map fst fs))

(** val db_okb_c : reldecl list -> db -> int **)

let db_okb_c d d0 =
  add (Stdlib.Int.succ 0)
    (list_sum
      (map (fun f ->
        add
          (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
            (mul (length d)
              (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
                (String.length (fst f)))))
          (vlsize (snd f)))
        d0))

(** val itick_cc : cplan -> pstate -> db -> int **)

let itick_cc cp ps inputs =
  add
    (add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (fact_rels_c inputs))
      (list_sum
        (map (fun r ->
          add (Stdlib.Int.succ (Stdlib.Int.succ 0))
            (smem_c (VStr r) cp.cp_hset))
          (fact_rels inputs))))
    (match ps.ps_dirty with
     | Some _ -> Stdlib.Int.succ 0
     | None ->
       add (Stdlib.Int.succ 0)
         (list_sum
           (map (fun r ->
             add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (rfacts_c ps.ps_map r))
             cp.cp_ip.ip_hs)))

(** val junk_c : iplan -> pstate -> int **)

let junk_c pl ps =
  match ps.ps_dirty with
  | Some _ -> Stdlib.Int.succ 0
  | None ->
    add (all_c ps.ps_map)
      (list_sum
        (map (fun r ->
          add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (mem_c r pl.ip_nh))
            (rfacts_c ps.ps_map r))
          (RMap.fold (fun k _ acc ->
            match k with
            | VStr r -> r :: acc
            | _ -> acc) ps.ps_map [])))

(** val itick_ok_c0 : iplan -> pstate -> db -> int **)

let itick_ok_c0 pl ps inputs =
  add
    (add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (fact_rels_c inputs))
      (list_sum
        (map (fun r ->
          add (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (mem_c r pl.ip_hs))
            (mem_c r pl.ip_nh))
          (fact_rels inputs))))
    (match ps.ps_dirty with
     | Some _ -> Stdlib.Int.succ 0
     | None ->
       add (Stdlib.Int.succ 0)
         (list_sum
           (map (fun r ->
             add (Stdlib.Int.succ (Stdlib.Int.succ 0)) (rfacts_c ps.ps_map r))
             pl.ip_hs)))

(** val rs_of_c : rel list -> int **)

let rs_of_c l0 =
  rs_add_all_c l0 RSet.empty

(** val after_c : cplan -> rmap option -> pstate -> db -> rmap -> int **)

let after_c cp po ps inputs mf =
  let pl = cp.cp_ip in
  let irs = fact_rels inputs in
  let junk = junk_of pl ps in
  let m1 = rm_index pl.ip_nix mf in
  add
    (add (rm_index_c pl.ip_nix mf)
      (next_step_q_c (nskip_c po ps mf) (nskip po ps mf) m1 pl.ip_next m1))
    (let (p, ch) = next_step_q (nskip po ps mf) m1 pl.ip_next m1 in
     let (p0, rm) = p in
     let (m2, ad) = p0 in
     add
       (add
         (add
           (add
             (add
               (add
                 (add
                   (add
                     (add (add (length junk) (rm_clear_c (app junk irs) m2))
                       (length junk))
                     (length ch))
                   (Stdlib.Int.succ (Stdlib.Int.succ 0)))
                 (norm_c ad))
               (add (Stdlib.Int.succ 0)
                 (list_sum
                   (map (fun r ->
                     add (rfacts_c ps.ps_map r) (length (rfacts ps.ps_map r)))
                     junk))))
             (length (flat_map (rfacts ps.ps_map) junk)))
           (norm_c (app (flat_map (rfacts ps.ps_map) junk) rm)))
         (add (Stdlib.Int.succ 0)
           (list_sum
             (map (fun r -> add (rfacts_c mf r) (length (rfacts mf r)))
               pl.ip_outs))))
       (norm_c (flat_map (rfacts mf) pl.ip_outs)))

(** val citick_go_ivm_c :
    cplan -> rmap option -> int -> pstate -> db -> int **)

let citick_go_ivm_c cp po fuel ps inputs =
  let pl = cp.cp_ip in
  let irs = fact_rels inputs in
  let m = rm_add inputs ps.ps_map in
  add
    (add
      (add
        (add (add (fact_rels_c inputs) (junk_c pl ps))
          (rm_add_c inputs ps.ps_map))
        (match ps.ps_dirty with
         | Some ch -> add (length irs) (rs_of_c (app irs ch))
         | None -> Stdlib.Int.succ 0))
      (match po with
       | Some p ->
         (match option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty with
          | Some d ->
            add (ds_of_c cp.cp_rd d)
              (run_strata_ivm_r_c fuel cp.cp_rd 0 cp.cp_strata
                (ds_of cp.cp_rd d) d p m)
          | None ->
            run_strata_cp_c fuel cp.cp_strata
              (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty) m)
       | None ->
         run_strata_cp_c fuel cp.cp_strata
           (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty) m))
    (match match po with
           | Some p ->
             (match option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty with
              | Some d -> run_strata_ivm fuel cp.cp_strata d p m
              | None ->
                run_strata_cp fuel cp.cp_strata
                  (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty) m)
           | None ->
             run_strata_cp fuel cp.cp_strata
               (option_map (fun ch -> rs_of (app irs ch)) ps.ps_dirty) m with
     | Some mf -> after_c cp po ps inputs mf
     | None -> 0)

(** val citick_ivm_c : cplan -> rmap option -> int -> pstate -> db -> int **)

let citick_ivm_c cp po fuel ps inputs =
  add (itick_cc cp ps inputs)
    (if itick_ok_c cp ps inputs
     then add (citick_go_ivm_c cp po fuel ps inputs) (Stdlib.Int.succ
            (Stdlib.Int.succ 0))
     else 0)

(** val ist_start_c : ist -> int **)

let ist_start_c i =
  match i.ist_c with
  | CNone0 ->
    add
      (add
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
          (sorted_c i.ist_db))
        (db_okb_c (ist_prog i).decls i.ist_db))
      (build_rmap_c i.ist_db)
  | CIx _ ->
    add
      (add
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
          (sorted_c i.ist_db))
        (db_okb_c (ist_prog i).decls i.ist_db))
      (build_rmap_c i.ist_db)
  | _ -> Stdlib.Int.succ 0

(** val apply_delta_c : db -> db -> db -> int **)

let apply_delta_c s adds dels =
  add (fresh_c s dels) (merge_c adds (fresh s dels))

(** val ist_tick_c : ist -> db -> int **)

let ist_tick_c i inputs =
  add (add (db_okb_c (ist_prog i).decls inputs) (Stdlib.Int.succ 0))
    (match i.ist_c with
     | CId (_, _, _, _) -> 0
     | _ ->
       (match ist_start i with
        | Some p ->
          let (ps, po) = p in
          add
            (add (ist_start_c i)
              (citick_ivm_c i.ist_cplan po i.ist_fuel ps inputs))
            (match citick_ivm i.ist_cplan po i.ist_fuel ps inputs with
             | Some p0 ->
               let (p1, _) = p0 in
               let (p2, _) = p1 in
               let (p3, dels) = p2 in
               let (_, adds) = p3 in
               add (apply_delta_c i.ist_db adds dels) (Stdlib.Int.succ 0)
             | None -> 0)
        | None -> 0))

(** val fast_path : ist -> db -> bool **)

let fast_path i inputs =
  (&&) (db_okb (ist_prog i).decls inputs)
    (match i.ist_c with
     | CId (_, _, _, _) -> false
     | _ ->
       (match ist_start i with
        | Some p -> let (ps, _) = p in itick_ok i.ist_cplan.cp_ip ps inputs
        | None -> false))

(** val fast_path_c : ist -> db -> int **)

let fast_path_c i inputs =
  add (add (db_okb_c (ist_prog i).decls inputs) (Stdlib.Int.succ 0))
    (if db_okb (ist_prog i).decls inputs
     then add
            (add (ist_start_c i)
              (match ist_start i with
               | Some p ->
                 let (ps, _) = p in itick_ok_c0 i.ist_cplan.cp_ip ps inputs
               | None -> 0))
            (Stdlib.Int.succ 0)
     else 0)

(** val index_of : rel -> rel list -> int option **)

let rec index_of x = function
| [] -> None
| y :: l' ->
  if (fun (a : string) b -> a == b || String.equal a b) x y
  then Some 0
  else option_map (fun x0 -> Stdlib.Int.succ x0) (index_of x l')

(** val ctb : rel list -> rel -> bexp **)

let ctb r x =
  match index_of x r with
  | Some i ->
    BV
      (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
        (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) i))
  | None -> BC 0

(** val szb : rel list -> rel -> bexp **)

let szb r x =
  match index_of x r with
  | Some i ->
    BV
      (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0))))
        (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) i))
  | None -> BC 0

(** val ilb : rel list -> rel -> bexp **)

let ilb r x =
  match index_of x r with
  | Some i ->
    BV
      (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ (Stdlib.Int.succ 0)))))
        (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) i))
  | None -> BC 0

(** val lgsym : rel list -> int **)

let lgsym r =
  add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
    (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) (length r))

(** val lgb : rel list -> bexp **)

let lgb r =
  BV (lgsym r)

(** val izsym : rel list -> int **)

let izsym r =
  add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))
    (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) (length r))

(** val slgsym : rel list -> int -> int **)

let slgsym r j =
  add
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) (length r)))
    j

(** val nfresh : rel list -> int -> int **)

let nfresh r ns =
  add
    (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0)))))
      (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) (length r)))
    ns

type bcon =
| CGe of int * bexp
| CLog of int * bexp

(** val fSb : int -> bexp -> bexp **)

let fSb l0 z0 =
  BAdd ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BC l0))), z0)

(** val fRb : (rel -> bexp) -> int -> rel -> bexp **)

let fRb sz l0 r =
  fSb l0 (sz r)

(** val rdB : (rel -> bexp) -> (rel -> bexp) -> int -> int -> rel -> bexp **)

let rdB ct sz l0 mCc r =
  BAdd ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))), (BC
    (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) mCc)))), (BMul ((BAdd (
    (ct r), (BC (Stdlib.Int.succ 0)))), (BAdd ((fRb sz l0 r), (BC
    (Stdlib.Int.succ 0)))))))

(** val ixB : (rel -> bexp) -> (rel -> bexp) -> int -> int -> rel -> bexp **)

let ixB ct sz l0 mCc r =
  BAdd ((BC (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) mCc)), (BMul ((BMul
    ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))), (BAdd
    ((ct r), (BC (Stdlib.Int.succ 0)))))), (BAdd ((fRb sz l0 r), (BC
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ 0))))))))))))

(** val sKBb :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> bexp -> nplan -> bexp **)

let sKBb ct sz l0 mCc dLb np =
  BAdd ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))),
    (BMul (dLb, (BC (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))))),
    (sumb (map (rdB ct sz l0 mCc) (np_reads np))))

(** val nbcB :
    (rel -> bexp) -> int -> (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan
    -> bexp **)

let nbcB ct mCc nb np =
  let x = np.np_rel in
  let (p, f) = nb np in
  let (p0, nr) = p in
  let (c, na) = p0 in
  BAdd ((BAdd ((BAdd ((BAdd ((BAdd (c, (BC
  (add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) mCc) (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0)))))))))),
  (BMul ((BAdd ((ct x), (BC (Stdlib.Int.succ 0)))), (BAdd (f, (BC
  (Stdlib.Int.succ 0)))))))), (BMul ((BAdd ((BAdd ((ct x), nr)), (BC
  (Stdlib.Int.succ 0)))), (BAdd (f, (BC (Stdlib.Int.succ 0)))))))), (BMul
  ((BAdd (na, (BAdd ((ct x), (BC (Stdlib.Int.succ 0)))))), (BAdd (f, (BC
  (Stdlib.Int.succ 0)))))))), (BAdd (na, nr)))

(** val naB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp **)

let naB nb np =
  let (p, _) = nb np in let (p0, _) = p in let (_, na) = p0 in na

(** val nrB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp **)

let nrB nb np =
  let (p, _) = nb np in let (_, nr) = p in nr

(** val nfB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp **)

let nfB nb np =
  let (_, f) = nb np in f

(** val afterB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
    ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
    iplan -> bexp **)

let afterB ct sz l0 mCc kS nb lGb dLb nIb fDb fOb pl =
  let nps = pl.ip_next in
  let nA = sumb (map (naB nb) nps) in
  let nR = sumb (map (nrB nb) nps) in
  let k = BC (length kS) in
  let sixD = BMul ((BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))))), (BAdd (fDb, (BC (Stdlib.Int.succ 0)))))), lGb)
  in
  let sixO = BMul ((BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0))))))), (BAdd (fOb, (BC (Stdlib.Int.succ 0)))))), lGb)
  in
  sumb ((BAdd ((BC (Stdlib.Int.succ 0)),
    (sumb (map (ixB ct sz l0 mCc) pl.ip_nix)))) :: ((BAdd ((BC
    (Stdlib.Int.succ 0)),
    (sumb
      (map (fun np -> BAdd ((sKBb ct sz l0 mCc dLb np), (nbcB ct mCc nb np)))
        nps)))) :: (k :: ((BAdd
    ((BC (Stdlib.Int.succ 0)), (BMul ((BAdd (k, nIb)), (BC
    (add mCc (Stdlib.Int.succ 0))))))) :: (k :: ((BC (length nps)) :: ((BC
    (Stdlib.Int.succ (Stdlib.Int.succ 0))) :: ((BMul (sixD, (BAdd (nA, (BC
    (Stdlib.Int.succ 0)))))) :: ((BC (Stdlib.Int.succ 0)) :: ((BMul (sixD,
    (BAdd (nR, (BC (Stdlib.Int.succ 0)))))) :: ((BAdd ((BC (Stdlib.Int.succ
    0)),
    (sumb
      (map (fun r -> BAdd ((BC (add mCc (Stdlib.Int.succ 0))), (ct r)))
        pl.ip_outs)))) :: ((BMul
    (sixO, (BAdd ((sumb (map ct pl.ip_outs)), (BC (Stdlib.Int.succ
    0)))))) :: []))))))))))))

(** val stepB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> splan ->
    bexp -> bexp **)

let stepB ct sz l0 mCc kS sp scb =
  let sMb = BC (add (Stdlib.Int.succ 0) (sM l0 kS)) in
  sumb ((BC (Stdlib.Int.succ 0)) :: ((BMul ((BC (length sp.sp_reads)),
    sMb)) :: ((BC (Stdlib.Int.succ 0)) :: ((BAdd ((BC (Stdlib.Int.succ 0)),
    (BMul ((BC (length sp.sp_heads)), (BC
    (add mCc (Stdlib.Int.succ 0))))))) :: (scb :: ((BAdd ((BC
    (Stdlib.Int.succ 0)),
    (sumb (map (rdB ct sz l0 mCc) sp.sp_heads)))) :: ((BAdd ((BC
    (Stdlib.Int.succ 0)), (BMul ((BC (length sp.sp_heads)),
    sMb)))) :: [])))))))

(** val stepRB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> int -> int
    -> splan -> bexp -> bexp **)

let stepRB ct sz l0 mCc kS nS rN sp scb =
  sumb ((stepB ct sz l0 mCc kS sp scb) :: ((BC
    (add
      (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (add nS (Stdlib.Int.succ 0)))
      (Stdlib.Int.succ 0))) :: ((BC
    (mul (length sp.sp_heads) (add (Stdlib.Int.succ 0) (dA1 l0 kS nS rN)))) :: [])))

(** val goB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
    ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
    bexp -> iplan -> (splan * prule list) list -> bexp list -> bexp **)

let goB ct sz l0 mCc kS nb lGb dLb nIb fIb fDb fOb pl sps scbs =
  let k = BC (length kS) in
  let nI1 = BAdd (nIb, (BC (Stdlib.Int.succ 0))) in
  sumb ((BMul (nI1, (BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ 0)))), (BMul (nIb, (BC
    (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))))))) :: ((BAdd ((BAdd
    ((BC (Stdlib.Int.succ 0)), (BC
    (add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (length kS))
      (Stdlib.Int.succ 0))))),
    (BMul (k, (BC
    (add
      (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
        (Stdlib.Int.succ 0))))
        (mul (length pl.ip_nh) (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))
      mCc)))))) :: ((sumb ((BMul ((BMul ((BMul ((BC (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ 0))))))), (BAdd (fIb,
                      (BC (Stdlib.Int.succ 0)))))), lGb)), nI1)) :: ((BMul
                      (nI1, (BC
                      (add l0 (Stdlib.Int.succ (Stdlib.Int.succ
                        (Stdlib.Int.succ 0))))))) :: ((BC
                      (Stdlib.Int.succ 0)) :: ((BMul (nIb, (BAdd ((BC
                      (add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) mCc)
                        (Stdlib.Int.succ 0))),
                      (BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))),
                      (BAdd (fIb, (BC (Stdlib.Int.succ 0)))))))))) :: []))))) :: ((BAdd
    (nI1, (BMul ((BAdd (nIb, dLb)), (BC
    (add (Stdlib.Int.succ 0) (sM l0 kS))))))) :: ((BAdd ((BC
    (dsof_b l0 kS (length sps) (rdn sps))), (BAdd ((BC (Stdlib.Int.succ 0)),
    (sumb
      (map (fun p ->
        stepRB ct sz l0 mCc kS (length sps) (rdn sps) (fst (fst p)) (snd p))
        (combine sps scbs))))))) :: ((afterB ct sz l0 mCc kS nb lGb dLb nIb
                                       fDb fOb pl) :: []))))))

(** val istB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
    ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
    bexp -> bexp -> reldecl list -> iplan -> (splan * prule list) list ->
    bexp list -> bexp **)

let istB ct sz l0 mCc kS nb lGb dLb nIb nSb fIb fDb fOb d pl sps scbs =
  let nA = sumb (map (naB nb) pl.ip_next) in
  let nR = sumb (map (nrB nb) pl.ip_next) in
  let dmI = BAdd ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BMul
    ((BC (length d)), (BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))),
    fIb)))))), fIb)
  in
  let dmD = BAdd ((BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BMul
    ((BC (length d)), (BAdd ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))),
    fDb)))))), fDb)
  in
  let nS1 = BAdd (nSb, (BC (Stdlib.Int.succ 0))) in
  let fD1 = BAdd (fDb, (BC (Stdlib.Int.succ 0))) in
  sumb ((BAdd ((BC (Stdlib.Int.succ 0)), (BMul (nIb, dmI)))) :: ((BC
    (Stdlib.Int.succ
    0)) :: ((sumb ((BC (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
              0)))) :: ((BMul (nS1, fD1)) :: ((BAdd ((BC (Stdlib.Int.succ
              0)), (BMul (nSb, dmD)))) :: ((BMul (nS1, (BC
              (add l0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))) :: ((BC
              (Stdlib.Int.succ 0)) :: ((BMul (nSb, (BC
              (add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) (mC kS l0))
                (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))) :: []))))))) :: (
    (sumb ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))) :: ((BMul ((BAdd (nIb,
      (BC (Stdlib.Int.succ 0)))), (BAdd ((BC (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ 0)))), (BMul (nIb, (BC
      (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))))))) :: ((BMul (nIb,
      (BC
      (add
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
          (Stdlib.Int.succ 0))))
          (mul (length pl.ip_hs)
            (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))
        (mul (length pl.ip_nh) (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))))) :: ((BAdd
      ((BC (Stdlib.Int.succ 0)), (BC
      (mul (length pl.ip_hs)
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) mCc))))) :: []))))) :: (
    (sumb ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))) :: ((BMul ((BAdd (nIb,
      (BC (Stdlib.Int.succ 0)))), (BAdd ((BC (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ 0)))), (BMul (nIb, (BC
      (add (Stdlib.Int.succ (Stdlib.Int.succ 0)) l0)))))))) :: ((BMul (nIb,
      (BC
      (add (Stdlib.Int.succ (Stdlib.Int.succ 0))
        (mul
          (add (add (length pl.ip_hs) (length pl.ip_nh)) (Stdlib.Int.succ 0))
          (add l0 (Stdlib.Int.succ 0))))))) :: ((BAdd
      ((BC (Stdlib.Int.succ 0)), (BC
      (mul (length pl.ip_hs)
        (add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) mCc))))) :: []))))) :: (
    (goB ct sz l0 mCc kS nb lGb dLb nIb fIb fDb fOb pl sps scbs) :: ((BC
    (Stdlib.Int.succ (Stdlib.Int.succ 0))) :: ((BMul ((BAdd ((BAdd (nSb,
    nR)), (BC (Stdlib.Int.succ 0)))), fD1)) :: ((BMul ((BAdd ((BAdd (nA,
    nSb)), (BC (Stdlib.Int.succ 0)))), fD1)) :: ((BC (Stdlib.Int.succ
    0)) :: []))))))))))

(** val rcB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp **)

let rcB rb r =
  fst (fst (rb r))

(** val rkB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp **)

let rkB rb r =
  snd (fst (rb r))

(** val rzB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp **)

let rzB rb r =
  snd (rb r)

(** val nfS : (rule -> (bexp * bexp) * bexp) -> splan -> bexp **)

let nfS rb sp =
  sumb (map (rkB rb) sp.sp_rules)

(** val stratB :
    (rel -> bexp) -> (rel -> bexp) -> int -> int -> (rule ->
    (bexp * bexp) * bexp) -> bexp -> splan -> bexp **)

let stratB ct sz l0 mCc rb lg sp =
  let rs = sp.sp_rules in
  let nF = nfS rb sp in
  let fO = fSb l0 (maxb (map (rzB rb) rs)) in
  sumb ((BC (Stdlib.Int.succ
    0)) :: ((sumb (map (ixB ct sz l0 mCc) sp.sp_ix)) :: ((BC (Stdlib.Int.succ
    0)) :: ((sumb (map (fun r -> BAdd ((rcB rb r), (rkB rb r))) rs)) :: (
    (sumb ((BMul ((BMul ((BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
      0))))))), (BAdd (fO, (BC (Stdlib.Int.succ 0)))))), lg)), (BAdd (nF, (BC
      (Stdlib.Int.succ 0)))))) :: ((BMul ((BAdd (nF, (BC (Stdlib.Int.succ
      0)))), (BC
      (add l0 (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))))) :: ((BC
      (Stdlib.Int.succ 0)) :: ((BMul (nF, (BAdd ((BC
      (add (mul (Stdlib.Int.succ (Stdlib.Int.succ 0)) mCc) (Stdlib.Int.succ
        0))),
      (BMul ((BC (Stdlib.Int.succ (Stdlib.Int.succ 0))), (BAdd (fO, (BC
      (Stdlib.Int.succ 0)))))))))) :: []))))) :: [])))))

(** val joinl : shape -> shape list -> shape **)

let rec joinl d = function
| [] -> d
| s :: l' -> (match l' with
              | [] -> s
              | _ :: _ -> join0 s (joinl d l'))

(** val strat_okb : splan list -> bool **)

let rec strat_okb sps = match sps with
| [] -> true
| sp :: sps' ->
  (&&)
    ((&&)
      (forallb (fun h ->
        forallb (fun sp' -> negb (mem0 h sp'.sp_heads)) sps') sp.sp_heads)
      (forallb (fun r ->
        forallb (fun x ->
          forallb (fun sp' -> negb (mem0 x sp'.sp_heads)) sps)
          (body_rels r.body))
        sp.sp_rules))
    (strat_okb sps')

(** val rbd : ((bexp * bexp) * bexp) option -> (bexp * bexp) * bexp **)

let rbd = function
| Some t0 -> t0
| None -> (((BC 0), (BC 0)), (BC 0))

(** val nbd :
    (((bexp * bexp) * bexp) * bexp) option -> ((bexp * bexp) * bexp) * bexp **)

let nbd = function
| Some t0 -> t0
| None -> ((((BC 0), (BC 0)), (BC 0)), (BC 0))

(** val is_some : 'a1 option -> bool **)

let is_some = function
| Some _ -> true
| None -> false

(** val cands0 : nplan -> rule list **)

let cands0 np =
  match np.np_mode with
  | KAnti cs -> cs
  | _ -> []

(** val an_pl : cplan -> iplan **)

let an_pl cp =
  cp.cp_ip

(** val an_D : cplan -> reldecl list **)

let an_D cp =
  (an_pl cp).ip_prog.decls

(** val an_R : cplan -> rel list **)

let an_R cp =
  map (fun r -> r.rname) (an_D cp)

(** val an_KS : cplan -> value list **)

let an_KS cp =
  map (fun x -> VStr x) (an_R cp)

(** val an_L : cplan -> int **)

let an_L cp =
  fold_right Nat.max 0 (map vsize (an_KS cp))

(** val an_MC : cplan -> int **)

let an_MC cp =
  mC (an_KS cp) (an_L cp)

(** val an_srules : cplan -> rule list **)

let an_srules cp =
  flat_map (fun p -> (fst p).sp_rules) cp.cp_strata

(** val an_nrules : cplan -> rule list **)

let an_nrules cp =
  flat_map (fun np -> app np.np_gens (cands0 np)) (an_pl cp).ip_next

(** val an_A : cplan -> int **)

let an_A cp =
  Stdlib.Int.succ
    (Nat.max (fold_right Nat.max 0 (map (fun d -> length d.rcols) (an_D cp)))
      (fold_right Nat.max 0
        (map (fun r -> length r.head_args)
          (app (an_srules cp) (an_nrules cp)))))

(** val an_ct : cplan -> rel -> bexp **)

let an_ct cp =
  ctb (an_R cp)

(** val an_sz : cplan -> rel -> bexp **)

let an_sz cp =
  szb (an_R cp)

(** val an_lg : cplan -> bexp **)

let an_lg cp =
  lgb (an_R cp)

(** val an_n : cplan -> int **)

let an_n cp =
  nfresh (an_R cp) (length cp.cp_strata)

(** val int_col : cplan -> rel -> int -> bool **)

let int_col cp r k =
  (&&) (negb (mem0 r (an_pl cp).ip_hs))
    (match cols (an_D cp) r with
     | Some ts ->
       (match nth_error ts k with
        | Some t0 -> (match t0 with
                      | TInt -> true
                      | _ -> false)
        | None -> false)
     | None -> false)

(** val an_iz : cplan -> bexp **)

let an_iz cp =
  BV (izsym (an_R cp))

(** val col_lim :
    cplan -> ((rel * int) * int) list -> rel -> int -> int option **)

let col_lim cp lims r k =
  if mem0 r (an_pl cp).ip_hs
  then None
  else option_map snd
         (find (fun l0 ->
           (&&)
             ((fun (a : string) b -> a == b || String.equal a b)
               (fst (fst l0)) r)
             ((=) (snd (fst l0)) k))
           lims)

(** val an_ukz : (rel * int list) list -> rel -> int list list **)

let an_ukz keys0 r =
  map snd
    (filter (fun k ->
      (fun (a : string) b -> a == b || String.equal a b) (fst k) r) keys0)

(** val agg_key : cplan -> rel -> int list list **)

let agg_key cp h =
  match filter (fun r ->
          (fun (a : string) b -> a == b || String.equal a b) r.head h)
          (an_srules cp) with
  | [] -> []
  | r :: l0 ->
    (match l0 with
     | [] ->
       (match r.ragg with
        | Some _ -> (seq 0 (length r.head_args)) :: []
        | None -> [])
     | _ :: _ -> [])

(** val ar1_key : cplan -> rel -> int list list **)

let ar1_key cp r =
  if mem0 r (an_pl cp).ip_hs
  then if forallb (fun ru ->
            (||)
              (negb
                ((fun (a : string) b -> a == b || String.equal a b) ru.head r))
              ((&&) (negb (is_some ru.ragg))
                ((=) (length ru.head_args) (Stdlib.Int.succ 0))))
            (an_srules cp)
       then (0 :: []) :: []
       else []
  else (match cols (an_D cp) r with
        | Some l0 ->
          (match l0 with
           | [] -> []
           | _ :: l1 -> (match l1 with
                         | [] -> (0 :: []) :: []
                         | _ :: _ -> []))
        | None -> [])

(** val an_kz : cplan -> (rel * int list) list -> rel -> int list list **)

let an_kz cp keys0 r =
  app (an_ukz keys0 r) (app (agg_key cp r) (ar1_key cp r))

(** val unit_col : cplan -> rel -> int -> bool **)

let unit_col cp r k =
  (&&) (negb (mem0 r (an_pl cp).ip_hs))
    (match cols (an_D cp) r with
     | Some ts ->
       (match nth_error ts k with
        | Some t0 -> (match t0 with
                      | TUnit -> true
                      | TBool -> true
                      | _ -> false)
        | None -> false)
     | None -> false)

(** val an_cs0 : cplan -> ((rel * int) * int) list -> rel -> int -> shape **)

let an_cs0 cp lims r k =
  if int_col cp r k
  then SN (an_iz cp)
  else if unit_col cp r k
       then SL (BC (Stdlib.Int.succ 0))
       else (match col_lim cp lims r k with
             | Some b -> SL (BC b)
             | None ->
               if mem0 r (an_pl cp).ip_hs then SL (an_sz cp r) else SL (BV 0))

(** val arity : cplan -> rel -> int **)

let arity cp r =
  match cols (an_D cp) r with
  | Some ts -> length ts
  | None -> 0

(** val rowb : cplan -> ((rel * int) * int) list -> rel -> bexp **)

let rowb cp lims r =
  BAdd ((BC (Stdlib.Int.succ 0)),
    (sumb
      (map (fun k -> BAdd ((BC (Stdlib.Int.succ 0)),
        (flat (an_cs0 cp lims r k)))) (seq 0 (arity cp r)))))

(** val an_rz0 : cplan -> ((rel * int) * int) list -> rel -> bexp **)

let an_rz0 cp lims r =
  if mem0 r (an_pl cp).ip_hs then BC 0 else rowb cp lims r

(** val rcolz :
    cplan -> (rel * int list) list -> (rel -> int -> shape) -> rule -> int ->
    shape **)

let rcolz cp keys0 c r k =
  if Nat.ltb k (length r.head_args)
  then rcol c (an_n cp) r k
  else if (&&) ((=) k (length r.head_args)) (is_some r.ragg)
       then racol (an_ct cp) (an_sz cp) (an_kz cp keys0) c (an_A cp)
              (an_L cp) (an_MC cp) (an_n cp) r
       else SL (an_sz cp r.head)

(** val hcol :
    cplan -> (rel * int list) list -> (rel -> int -> shape) -> splan -> rel
    -> int -> shape **)

let hcol cp keys0 c sp h k =
  joinl (SL (an_sz cp h))
    (map (fun r -> rcolz cp keys0 c r k)
      (filter (fun r ->
        (fun (a : string) b -> a == b || String.equal a b) r.head h)
        sp.sp_rules))

(** val tcol :
    cplan -> ((rel * int) * int) list -> (rel * shape list) list -> rel ->
    int -> shape **)

let tcol cp lims t0 r k =
  match find (fun p ->
          (fun (a : string) b -> a == b || String.equal a b) (fst p) r) t0 with
  | Some p -> let (_, ss) = p in nth k ss (an_cs0 cp lims r k)
  | None -> an_cs0 cp lims r k

(** val tab_upto :
    cplan -> (rel * int list) list -> ((rel * int) * int) list ->
    (rel * shape list) list -> splan list -> (rel * shape list) list **)

let rec tab_upto cp keys0 lims t0 = function
| [] -> t0
| sp :: sps' ->
  tab_upto cp keys0 lims
    (app
      (map (fun h -> (h,
        (map (fun k -> hcol cp keys0 (tcol cp lims t0) sp h k)
          (seq 0 (an_A cp)))))
        sp.sp_heads)
      t0)
    sps'

(** val an_tab :
    cplan -> (rel * int list) list -> ((rel * int) * int) list ->
    (rel * shape list) list **)

let an_tab cp keys0 lims =
  tab_upto cp keys0 lims [] (map fst cp.cp_strata)

(** val an_cs :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> rel -> int
    -> shape **)

let an_cs cp keys0 lims r k =
  tcol cp lims (an_tab cp keys0 lims) r k

(** val rdomb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel -> int
    -> bexp) -> rule -> int -> bexp **)

let rdomb cp keys0 lims d r k =
  match csrc r k with
  | Some p -> let (x, j) = p in d x j
  | None ->
    snd
      (fst
        (rbd
          (rbound (an_ct cp) (an_sz cp) (an_kz cp keys0)
            (an_cs cp keys0 lims) d (an_A cp) (an_L cp) (an_MC cp) (an_n cp)
            (an_lg cp) r)))

(** val hdom :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel -> int
    -> bexp) -> splan -> rel -> int -> bexp **)

let hdom cp keys0 lims d sp h k =
  sumb
    (map (fun r -> rdomb cp keys0 lims d r k)
      (filter (fun r ->
        (fun (a : string) b -> a == b || String.equal a b) r.head h)
        sp.sp_rules))

(** val tdom : cplan -> (rel * bexp list) list -> rel -> int -> bexp **)

let tdom cp t0 r k =
  match find (fun p ->
          (fun (a : string) b -> a == b || String.equal a b) (fst p) r) t0 with
  | Some p -> let (_, ds) = p in nth k ds (an_ct cp r)
  | None -> an_ct cp r

(** val dtab_upto :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * bexp
    list) list -> splan list -> (rel * bexp list) list **)

let rec dtab_upto cp keys0 lims t0 = function
| [] -> t0
| sp :: sps' ->
  dtab_upto cp keys0 lims
    (app
      (map (fun h -> (h,
        (map (fun k -> hdom cp keys0 lims (tdom cp t0) sp h k)
          (seq 0 (an_A cp)))))
        sp.sp_heads)
      t0)
    sps'

(** val an_dm :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> rel -> int
    -> bexp **)

let an_dm cp keys0 lims r k =
  tdom cp (dtab_upto cp keys0 lims [] (map fst cp.cp_strata)) r k

(** val an_rbl :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp ->
    rule -> (bexp * bexp) * bexp **)

let an_rbl cp keys0 lims l0 r =
  rbd
    (rbound (an_ct cp) (an_sz cp) (an_kz cp keys0) (an_cs cp keys0 lims)
      (an_dm cp keys0 lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) l0 r)

(** val an_rb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> rule ->
    (bexp * bexp) * bexp **)

let an_rb cp keys0 lims r =
  an_rbl cp keys0 lims (an_lg cp) r

(** val an_nb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> nplan ->
    ((bexp * bexp) * bexp) * bexp **)

let an_nb cp keys0 lims np =
  nbd
    (dbound (an_ct cp) (an_sz cp) (an_kz cp keys0) (an_cs cp keys0 lims)
      (an_dm cp keys0 lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)
      (an_lg cp) np)

(** val an_slb : cplan -> int -> bexp **)

let an_slb cp j =
  BV (slgsym (an_R cp) j)

(** val an_scbs :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp list **)

let an_scbs cp keys0 lims =
  map (fun j ->
    match nth_error cp.cp_strata j with
    | Some p ->
      stratB (an_ct cp) (an_sz cp) (an_L cp) (an_MC cp)
        (an_rbl cp keys0 lims (an_slb cp j)) (an_slb cp j) (fst p)
    | None -> BC 0) (seq 0 (length cp.cp_strata))

(** val an_NI : bexp **)

let an_NI =
  BV (Stdlib.Int.succ 0)

(** val an_NS : bexp **)

let an_NS =
  BV (Stdlib.Int.succ (Stdlib.Int.succ 0))

(** val an_FI : cplan -> bexp **)

let an_FI cp =
  fSb (an_L cp) (BAdd ((BC (Stdlib.Int.succ 0)), (BMul ((BC (an_A cp)), (BAdd
    ((BC (Stdlib.Int.succ 0)), (BV 0)))))))

(** val an_RZ : cplan -> ((rel * int) * int) list -> bexp **)

let an_RZ cp lims =
  maxb (map (an_rz0 cp lims) (an_pl cp).ip_nh)

(** val an_FD :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp **)

let an_FD cp keys0 lims =
  BMax ((fSb (an_L cp) (an_RZ cp lims)),
    (maxb (map (nfB (an_nb cp keys0 lims)) (an_pl cp).ip_next)))

(** val an_FO : cplan -> bexp **)

let an_FO cp =
  maxb (map (fRb (an_sz cp) (an_L cp)) (an_pl cp).ip_outs)

(** val an_DL : cplan -> bexp **)

let an_DL cp =
  BAdd ((BC (add (length (an_KS cp)) (length (an_pl cp).ip_next))), an_NI)

(** val an_W :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp **)

let an_W cp keys0 lims =
  istB (an_ct cp) (an_sz cp) (an_L cp) (an_MC cp) (an_KS cp)
    (an_nb cp keys0 lims) (an_lg cp) (an_DL cp) an_NI an_NS (an_FI cp)
    (an_FD cp keys0 lims) (an_FO cp) (an_D cp) (an_pl cp) cp.cp_strata
    (an_scbs cp keys0 lims)

(** val gcntb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> rule list
    -> bexp **)

let gcntb cp keys0 lims rs =
  match gbounds (an_ct cp) (an_sz cp) (an_kz cp keys0) (an_cs cp keys0 lims)
          (an_dm cp keys0 lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp)
          (an_lg cp) rs with
  | Some gs -> gcnt gs
  | None -> BC 0

(** val an_TB :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp **)

let an_TB cp keys0 lims =
  sumb
    (an_NI :: ((sumb (map (naB (an_nb cp keys0 lims)) (an_pl cp).ip_next)) :: (
    (sumb (map (nrB (an_nb cp keys0 lims)) (an_pl cp).ip_next)) :: ((sumb
                                                                    (map
                                                                    (an_ct cp)
                                                                    (an_pl cp).ip_outs)) :: (
    (sumb
      (map
        (rsols (an_ct cp) (an_sz cp) (an_kz cp keys0) (an_cs cp keys0 lims)
          (an_A cp) (an_L cp) (an_MC cp) (an_n cp))
        (an_srules cp))) :: ((sumb
                               (map (fun p ->
                                 nfS (an_rb cp keys0 lims) (fst p))
                                 cp.cp_strata)) :: ((sumb
                                                      (map (fun r -> BAdd
                                                        ((isols (an_ct cp)
                                                           (an_sz cp)
                                                           (an_kz cp keys0)
                                                           (an_cs cp keys0
                                                             lims)
                                                           (an_A cp)
                                                           (an_L cp)
                                                           (an_MC cp)
                                                           (an_n cp) r),
                                                        (rsols (an_ct cp)
                                                          (an_sz cp)
                                                          (an_kz cp keys0)
                                                          (an_cs cp keys0
                                                            lims)
                                                          (an_A cp) (an_L cp)
                                                          (an_MC cp)
                                                          (an_n cp) r)))
                                                        (an_nrules cp))) :: (
    (sumb
      (map (fun np -> BAdd ((gcntb cp keys0 lims np.np_gens),
        (gcntb cp keys0 lims (cands0 np)))) (an_pl cp).ip_next)) :: []))))))))

(** val ctc : cplan -> rel -> bexp -> bcon list **)

let ctc cp x b =
  match index_of x (an_R cp) with
  | Some i ->
    (CGe
      ((add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0)))
         (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) i)),
      b)) :: []
  | None -> []

(** val szc : cplan -> rel -> bexp -> bcon list **)

let szc cp x b =
  match index_of x (an_R cp) with
  | Some i ->
    (CGe
      ((add (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ 0))))
         (mul (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))) i)),
      b)) :: []
  | None -> []

(** val capb : (rel * int) list -> rel -> int option **)

let capb caps x =
  option_map snd
    (find (fun c ->
      (fun (a : string) b -> a == b || String.equal a b) (fst c) x) caps)

(** val an_base :
    cplan -> ((rel * int) * int) list -> (rel * int) list -> bcon list **)

let an_base cp lims caps =
  flat_map (fun x ->
    app (szc cp x (an_rz0 cp lims x))
      (ctc cp x
        (if mem0 x (an_pl cp).ip_nh
         then (match capb caps x with
               | Some c -> BC c
               | None -> BV (Stdlib.Int.succ (Stdlib.Int.succ 0)))
         else if mem0 x (an_pl cp).ip_hs then BC 0 else ilb (an_R cp) x)))
    (an_R cp)

(** val nocol : splan -> rel -> bool **)

let nocol sp h =
  forallb (fun r ->
    (||) (negb ((fun (a : string) b -> a == b || String.equal a b) r.head h))
      ((&&) (negb (is_some r.ragg)) ((=) (length r.head_args) 0)))
    sp.sp_rules

(** val hcnt :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> splan ->
    rel -> bexp **)

let hcnt cp keys0 lims sp h =
  if nocol sp h
  then BC (Stdlib.Int.succ 0)
  else sumb
         (map (rkB (an_rb cp keys0 lims))
           (filter (fun r ->
             (fun (a : string) b -> a == b || String.equal a b) r.head h)
             sp.sp_rules))

(** val an_derived :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bcon list **)

let an_derived cp keys0 lims =
  flat_map (fun p ->
    let sp = fst p in
    app (flat_map (fun h -> ctc cp h (hcnt cp keys0 lims sp h)) sp.sp_heads)
      (flat_map (fun r -> szc cp r.head (rzB (an_rb cp keys0 lims) r))
        sp.sp_rules))
    cp.cp_strata

(** val an_sbody :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> int -> bexp **)

let an_sbody cp keys0 lims j =
  match nth_error cp.cp_strata j with
  | Some p ->
    BAdd ((nfS (an_rb cp keys0 lims) (fst p)),
      (sumb
        (map
          (rsols (an_ct cp) (an_sz cp) (an_kz cp keys0) (an_cs cp keys0 lims)
            (an_A cp) (an_L cp) (an_MC cp) (an_n cp))
          (fst p).sp_rules)))
  | None -> BC 0

(** val an_slog :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bcon list **)

let an_slog cp keys0 lims =
  map (fun j -> CLog ((slgsym (an_R cp) j), (an_sbody cp keys0 lims j)))
    (seq 0 (length cp.cp_strata))

(** val an_cons :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
    list -> bcon list **)

let an_cons cp keys0 lims caps =
  app (an_base cp lims caps)
    (app (an_derived cp keys0 lims)
      (app (an_slog cp keys0 lims) ((CLog ((lgsym (an_R cp)),
        (an_TB cp keys0 lims))) :: [])))

(** val subR : cplan -> rel list -> bool **)

let subR cp l0 =
  forallb (fun x -> mem0 x (an_R cp)) l0

(** val rule_okb : cplan -> rel option -> rule -> bool **)

let rule_okb cp x r =
  (&&)
    ((&&) ((&&) (subR cp (body_rels r.body)) (mem0 r.head (an_R cp)))
      ((<=) (add (length r.head_args) (Stdlib.Int.succ 0)) (an_A cp)))
    (match x with
     | Some h -> (fun (a : string) b -> a == b || String.equal a b) r.head h
     | None -> true)

(** val sp_okb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> splan ->
    bool **)

let sp_okb cp keys0 lims sp =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&) ((&&) (negb sp.sp_own) (subR cp sp.sp_reads))
            (subR cp sp.sp_heads))
          (subR cp sp.sp_ix))
        (forallb (fun h ->
          negb
            (existsb (fun k ->
              (fun (a : string) b -> a == b || String.equal a b) (fst k) h)
              keys0))
          sp.sp_heads))
      (forallb (fun h -> mem0 h (an_pl cp).ip_hs) sp.sp_heads))
    (forallb (fun r ->
      (&&) ((&&) (rule_okb cp None r) (mem0 r.head sp.sp_heads))
        (is_some
          (rbound (an_ct cp) (an_sz cp) (an_kz cp keys0)
            (an_cs cp keys0 lims) (an_dm cp keys0 lims) (an_A cp) (an_L cp)
            (an_MC cp) (an_n cp) (an_lg cp) r)))
      sp.sp_rules)

(** val np_okb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> nplan ->
    bool **)

let np_okb cp keys0 lims np =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          (is_some
            (dbound (an_ct cp) (an_sz cp) (an_kz cp keys0)
              (an_cs cp keys0 lims) (an_dm cp keys0 lims) (an_A cp) (an_L cp)
              (an_MC cp) (an_n cp) (an_lg cp) np))
          (mem0 np.np_rel (an_R cp)))
        (subR cp (np_reads np)))
      (forallb (rule_okb cp (Some np.np_rel)) (app np.np_gens (cands0 np))))
    (forallb (fun k -> subR cp (body_rels (snd k))) np.np_keeps)

(** val an_ok :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> bool **)

let an_ok cp keys0 lims =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&)
            ((&&)
              ((&&)
                ((&&)
                  ((&&)
                    (forallb (fun p -> sp_okb cp keys0 lims (fst p))
                      cp.cp_strata)
                    (forallb (np_okb cp keys0 lims) (an_pl cp).ip_next))
                  (subR cp (an_pl cp).ip_nix))
                (subR cp (an_pl cp).ip_outs))
              (subR cp (an_pl cp).ip_hs))
            (subR cp (an_pl cp).ip_nh))
          (forallb (fun k -> negb (mem0 (fst k) (an_pl cp).ip_hs)) keys0))
        (forallb (fun d -> (<=) (length d.rcols) (an_A cp)) (an_D cp)))
      (strat_okb (map fst cp.cp_strata)))
    (forallb (fun x -> negb (mem0 x (an_pl cp).ip_hs)) (an_pl cp).ip_nh)

(** val ints_vals :
    cplan -> ((rel * int) * int) list -> Big_int_Z.big_int -> rel -> int ->
    value list -> bool **)

let rec ints_vals cp lims zl r k = function
| [] -> true
| v :: vs' ->
  (&&)
    ((&&)
      ((||) (negb (int_col cp r k))
        (match v with
         | VInt z0 -> Z.leb (Z.abs z0) zl
         | _ -> false))
      (match col_lim cp lims r k with
       | Some b -> (<=) (vsize v) b
       | None -> true))
    (ints_vals cp lims zl r (Stdlib.Int.succ k) vs')

type inputs_ok0 = __

(** val logkN : Big_int_Z.big_int -> Big_int_Z.big_int **)

let logkN x =
  N.add (N.log2 x) (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val updN :
    (int -> Big_int_Z.big_int) -> bcon -> int -> Big_int_Z.big_int **)

let updN sg = function
| CGe (i, b) ->
  let v = N.max (sg i) (bevalN sg b) in (fun j -> if (=) j i then v else sg j)
| CLog (i, b) ->
  let v = N.max (sg i) (logkN (bevalN sg b)) in
  (fun j -> if (=) j i then v else sg j)

(** val solveN :
    bcon list -> (int -> Big_int_Z.big_int) -> int -> Big_int_Z.big_int **)

let rec solveN cs sg =
  match cs with
  | [] -> sg
  | c :: cs' -> solveN cs' (updN sg c)

(** val checkN : bcon list -> (int -> Big_int_Z.big_int) -> bool **)

let checkN cs sg =
  forallb (fun c ->
    match c with
    | CGe (i, b) -> N.leb (bevalN sg b) (sg i)
    | CLog (i, b) -> N.leb (logkN (bevalN sg b)) (sg i)) cs

(** val one_per_event : rel list **)

let one_per_event =
  "tick" :: ("time" :: ("request" :: ("boot" :: ("clock" :: ("ws_open" :: ("ws_msg" :: ("ws_close" :: ("random" :: []))))))))

(** val input_keys : (rel * int list) list **)

let input_keys =
  ("segment", (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("form",
    (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("ws_arg",
    (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("header",
    (0 :: ((Stdlib.Int.succ 0) :: []))) :: (("cookie",
    (0 :: ((Stdlib.Int.succ 0) :: []))) :: []))))

(** val limitsN :
    cplan -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> rel list -> int -> Big_int_Z.big_int **)

let limitsN cp s nin nst zl one0 j =
  if (=) j (izsym (an_R cp))
  then zl
  else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> s)
          (fun n0 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> nin)
            (fun n1 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> nst)
              (fun _ ->
              if (=)
                   (Nat.modulo
                     (sub j (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ 0))))
                     (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ 0))))
                   (Stdlib.Int.succ (Stdlib.Int.succ 0))
              then (match nth_error (an_R cp)
                            (Nat.div
                              (sub j (Stdlib.Int.succ (Stdlib.Int.succ
                                (Stdlib.Int.succ 0))))
                              (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ 0)))) with
                    | Some r ->
                      if mem0 r one0 then Big_int_Z.unit_big_int else nin
                    | None -> Big_int_Z.zero_big_int)
              else Big_int_Z.zero_big_int)
              n1)
            n0)
          j)

(** val sandbox_symbols :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
    list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> int -> Big_int_Z.big_int **)

let sandbox_symbols cp keys0 lims caps s nin nst zl =
  solveN (an_cons cp keys0 lims caps) (limitsN cp s nin nst zl one_per_event)

(** val sandbox_ok :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
    list -> (int -> Big_int_Z.big_int) -> bool **)

let sandbox_ok cp keys0 lims caps sg =
  (&&) (an_ok cp keys0 lims) (checkN (an_cons cp keys0 lims caps) sg)

(** val sandbox_W :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (int ->
    Big_int_Z.big_int) -> Big_int_Z.big_int **)

let sandbox_W cp keys0 lims sg =
  bevalN sg (an_W cp keys0 lims)

(** val vals_okb : (int -> Big_int_Z.big_int) -> value list -> bool **)

let vals_okb sg vs =
  forallb (fun v -> N.leb (N.of_nat (vsize v)) (sg 0)) vs

(** val keys_okb : (rel * int list) list -> db -> bool **)

let keys_okb keys0 d =
  forallb (fun k -> key_check d (fst k) (snd k)) keys0

(** val ints_okb :
    cplan -> ((rel * int) * int) list -> (int -> Big_int_Z.big_int) -> db ->
    bool **)

let ints_okb cp lims sg d =
  forallb (fun f ->
    ints_vals cp lims (Z.of_N (sg (izsym (an_R cp)))) (fst f) 0 (snd f)) d

(** val inputs_okb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (int ->
    Big_int_Z.big_int) -> db -> bool **)

let inputs_okb cp keys0 lims sg inputs =
  (&&)
    ((&&)
      ((&&)
        ((&&) (N.leb (N.of_nat (length inputs)) (sg (Stdlib.Int.succ 0)))
          (forallb (fun r ->
            N.leb
              (N.of_nat
                (length
                  (filter (fun f ->
                    (fun (a : string) b -> a == b || String.equal a b)
                      (fst f) r)
                    inputs)))
              (bevalN sg (ilb (an_R cp) r)))
            (an_R cp)))
        (keys_okb keys0 inputs))
      (ints_okb cp lims sg inputs))
    (forallb (fun f ->
      (&&) ((&&) (mem0 (fst f) (an_R cp)) ((<=) (length (snd f)) (an_A cp)))
        (vals_okb sg (snd f)))
      inputs)

(** val capsb : (rel * int) list -> db -> bool **)

let capsb caps d =
  forallb (fun c ->
    (<=)
      (length
        (filter (fun f ->
          (fun (a : string) b -> a == b || String.equal a b) (fst f) (fst c))
          d))
      (snd c))
    caps

(** val commit_okb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
    list -> (int -> Big_int_Z.big_int) -> db -> db -> bool **)

let commit_okb cp keys0 lims caps sg s' adds =
  (&&) (forallb (fun k -> key_inc adds s' (fst k) (snd k)) keys0)
    (match adds with
     | [] -> true
     | _ :: _ ->
       (&&)
         ((&&)
           ((&&)
             (N.leb (N.of_nat (length s'))
               (sg (Stdlib.Int.succ (Stdlib.Int.succ 0))))
             (capsb caps s'))
           (forallb (fun f -> vals_okb sg (snd f)) adds))
         (ints_okb cp lims sg adds))

(** val state_okb :
    cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
    list -> (int -> Big_int_Z.big_int) -> db -> bool **)

let state_okb cp keys0 lims caps sg s =
  (&&)
    ((&&)
      ((&&)
        ((&&)
          ((&&)
            (N.leb (N.of_nat (length s))
              (sg (Stdlib.Int.succ (Stdlib.Int.succ 0))))
            (db_okb (an_D cp) s))
          (keys_okb keys0 s))
        (ints_okb cp lims sg s))
      (forallb (fun f ->
        (&&) (mem0 (fst f) (an_pl cp).ip_nh) (vals_okb sg (snd f))) s))
    (capsb caps s)

(** val int_min : Big_int_Z.big_int **)

let int_min =
  Z.opp
    (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))

(** val int_max : Big_int_Z.big_int **)

let int_max =
  Z.sub
    (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))
    Big_int_Z.unit_big_int

(** val in_range0 : Big_int_Z.big_int -> bool **)

let in_range0 z0 =
  (&&) (Z.leb int_min z0) (Z.leb z0 int_max)

type gv =
| GU
| GB of bool
| GI of Big_int_Z.big_int
| GS of string
| GT1 of gv list
| GInl of gv
| GInr of gv
| GL0 of gv list
| GA0 of gv list
| GRaw of value
| GRef of int * gv list

(** val dec : gv -> value option **)

let rec dec = function
| GU -> Some VUnit
| GB b -> Some (VBool b)
| GI n0 -> Some (VInt n0)
| GS s -> Some (VStr s)
| GT1 l0 ->
  (match l0 with
   | [] -> None
   | a :: l1 ->
     (match l1 with
      | [] -> None
      | b :: l2 ->
        (match l2 with
         | [] ->
           (match dec a with
            | Some x ->
              (match dec b with
               | Some y -> Some (VPair (x, y))
               | None -> None)
            | None -> None)
         | _ :: _ -> None)))
| GInl a -> (match dec a with
             | Some x -> Some (VInl x)
             | None -> None)
| GInr a -> (match dec a with
             | Some x -> Some (VInr x)
             | None -> None)
| GL0 l0 ->
  let rec go = function
  | [] -> Some VNil
  | h :: t0 ->
    (match dec h with
     | Some x ->
       (match go t0 with
        | Some y -> Some (VCons (x, y))
        | None -> None)
     | None -> None)
  in go l0
| _ -> None

(** val enc : value -> gv option **)

let rec enc = function
| VUnit -> Some GU
| VBool b -> Some (GB b)
| VInt z0 -> if in_range0 z0 then Some (GI z0) else None
| VStr s -> Some (GS s)
| VPair (a, b) ->
  (match enc a with
   | Some x ->
     (match enc b with
      | Some y -> Some (GT1 (x :: (y :: [])))
      | None -> None)
   | None -> None)
| VInl a -> (match enc a with
             | Some x -> Some (GInl x)
             | None -> None)
| VInr a -> (match enc a with
             | Some x -> Some (GInr x)
             | None -> None)
| VNil -> Some (GL0 [])
| VCons (h, t0) ->
  (match enc h with
   | Some x ->
     (match enc t0 with
      | Some g -> (match g with
                   | GL0 l0 -> Some (GL0 (x :: l0))
                   | _ -> None)
      | None -> None)
   | None -> None)

(** val enc_ty : ty -> value -> gv option **)

let rec enc_ty t0 v =
  match t0 with
  | TUnit -> (match v with
              | VUnit -> Some GU
              | _ -> None)
  | TBool -> (match v with
              | VBool b -> Some (GB b)
              | _ -> None)
  | TInt ->
    (match v with
     | VInt z0 -> if in_range0 z0 then Some (GI z0) else None
     | _ -> None)
  | TStr -> (match v with
             | VStr s -> Some (GS s)
             | _ -> None)
  | TProd (ta, tb) ->
    (match v with
     | VPair (a, b) ->
       (match enc_ty ta a with
        | Some x ->
          (match enc_ty tb b with
           | Some y -> Some (GT1 (x :: (y :: [])))
           | None -> None)
        | None -> None)
     | _ -> None)
  | TSum (ta, tb) ->
    (match v with
     | VInl a ->
       (match enc_ty ta a with
        | Some x -> Some (GInl x)
        | None -> None)
     | VInr b ->
       (match enc_ty tb b with
        | Some x -> Some (GInr x)
        | None -> None)
     | _ -> None)
  | TList te ->
    (match v with
     | VNil -> Some (GL0 [])
     | VCons (h, tl0) ->
       (match enc_ty te h with
        | Some x ->
          (match enc_ty t0 tl0 with
           | Some g ->
             (match g with
              | GL0 l0 -> Some (GL0 (x :: l0))
              | _ -> None)
           | None -> None)
        | None -> None)
     | _ -> None)

(** val dec_ty : ty -> gv -> value option **)

let rec dec_ty t0 g =
  match t0 with
  | TUnit -> (match g with
              | GU -> Some VUnit
              | _ -> None)
  | TBool -> (match g with
              | GB b -> Some (VBool b)
              | _ -> None)
  | TInt -> (match g with
             | GI n0 -> Some (VInt n0)
             | _ -> None)
  | TStr -> (match g with
             | GS s -> Some (VStr s)
             | _ -> None)
  | TProd (ta, tb) ->
    (match g with
     | GT1 l0 ->
       (match l0 with
        | [] -> None
        | a :: l1 ->
          (match l1 with
           | [] -> None
           | b :: l2 ->
             (match l2 with
              | [] ->
                (match dec_ty ta a with
                 | Some x ->
                   (match dec_ty tb b with
                    | Some y -> Some (VPair (x, y))
                    | None -> None)
                 | None -> None)
              | _ :: _ -> None)))
     | _ -> None)
  | TSum (ta, tb) ->
    (match g with
     | GInl a ->
       (match dec_ty ta a with
        | Some x -> Some (VInl x)
        | None -> None)
     | GInr b ->
       (match dec_ty tb b with
        | Some x -> Some (VInr x)
        | None -> None)
     | _ -> None)
  | TList te ->
    (match g with
     | GL0 l0 ->
       let rec go = function
       | [] -> Some VNil
       | h :: r ->
         (match dec_ty te h with
          | Some x ->
            (match go r with
             | Some y -> Some (VCons (x, y))
             | None -> None)
          | None -> None)
       in go l0
     | _ -> None)

(** val all_some0 : 'a1 option list -> 'a1 list option **)

let rec all_some0 = function
| [] -> Some []
| o :: r ->
  (match o with
   | Some x ->
     (match all_some0 r with
      | Some xs -> Some (x :: xs)
      | None -> None)
   | None -> None)

(** val decs : gv list -> value list option **)

let decs l0 =
  all_some0 (map dec l0)

(** val row_enc : ty list -> value list -> gv list option **)

let rec row_enc ts vs =
  match ts with
  | [] -> (match vs with
           | [] -> Some []
           | _ :: _ -> None)
  | t0 :: ts' ->
    (match vs with
     | [] -> None
     | v :: vs' ->
       (match enc_ty t0 v with
        | Some g ->
          (match row_enc ts' vs' with
           | Some gs -> Some (g :: gs)
           | None -> None)
        | None -> None))

(** val row_dec : ty list -> gv list -> value list option **)

let rec row_dec ts gs =
  match ts with
  | [] -> (match gs with
           | [] -> Some []
           | _ :: _ -> None)
  | t0 :: ts' ->
    (match gs with
     | [] -> None
     | g :: gs' ->
       (match dec_ty t0 g with
        | Some v ->
          (match row_dec ts' gs' with
           | Some vs -> Some (v :: vs)
           | None -> None)
        | None -> None))

(** val gcmp : gv -> gv -> comparison **)

let gcmp a b =
  match dec a with
  | Some x -> (match dec b with
               | Some y -> value_cmp x y
               | None -> Eq)
  | None -> Eq

(** val row_cmp : gv -> gv -> comparison **)

let row_cmp a b =
  match a with
  | GT1 x ->
    (match b with
     | GT1 y ->
       (match decs x with
        | Some u -> (match decs y with
                     | Some w -> vals_cmp u w
                     | None -> Eq)
        | None -> Eq)
     | _ -> Eq)
  | _ -> Eq

(** val pair_cmp : gv -> gv -> comparison **)

let pair_cmp a b =
  match a with
  | GT1 l0 ->
    (match l0 with
     | [] -> Eq
     | ka :: l1 ->
       (match l1 with
        | [] -> Eq
        | va :: l2 ->
          (match l2 with
           | [] ->
             (match b with
              | GT1 l3 ->
                (match l3 with
                 | [] -> Eq
                 | kb :: l4 ->
                   (match l4 with
                    | [] -> Eq
                    | vb :: l5 ->
                      (match l5 with
                       | [] ->
                         (match row_cmp ka kb with
                          | Eq -> gcmp va vb
                          | x -> x)
                       | _ :: _ -> Eq)))
              | _ -> Eq)
           | _ :: _ -> Eq)))
  | _ -> Eq

(** val cmp_int : comparison -> Big_int_Z.big_int **)

let cmp_int = function
| Eq -> Big_int_Z.zero_big_int
| Lt -> Big_int_Z.minus_big_int Big_int_Z.unit_big_int
| Gt -> Big_int_Z.unit_big_int

(** val gins : (gv -> gv -> comparison) -> gv -> gv list -> gv list **)

let rec gins cmp x l0 = match l0 with
| [] -> x :: []
| y :: r ->
  (match cmp x y with
   | Eq -> l0
   | Lt -> x :: l0
   | Gt -> y :: (gins cmp x r))

(** val gsorted : (gv -> gv -> comparison) -> gv list -> bool **)

let rec gsorted cmp = function
| [] -> true
| x :: r ->
  (match r with
   | [] -> true
   | y :: _ -> (match cmp x y with
                | Lt -> gsorted cmp r
                | _ -> false))

(** val sort_dedup : (gv -> gv -> comparison) -> gv list -> gv list **)

let sort_dedup cmp l0 =
  if gsorted cmp l0 then l0 else fold_right (gins cmp) [] l0

(** val gmerge : (gv -> gv -> comparison) -> gv list -> gv list -> gv list **)

let rec gmerge cmp a = match a with
| [] -> (fun b -> b)
| x :: a' ->
  let rec mb b = match b with
  | [] -> a
  | y :: b' ->
    (match cmp x y with
     | Eq -> x :: (gmerge cmp a' b')
     | Lt -> x :: (gmerge cmp a' b)
     | Gt -> y :: (mb b'))
  in mb

(** val gminus : (gv -> gv -> comparison) -> gv list -> gv list -> gv list **)

let rec gminus cmp a = match a with
| [] -> (fun _ -> [])
| x :: a' ->
  let rec mb b = match b with
  | [] -> a
  | y :: b' ->
    (match cmp x y with
     | Eq -> gminus cmp a' b'
     | Lt -> x :: (gminus cmp a' b)
     | Gt -> mb b')
  in mb

(** val gbs : int -> (gv -> bool) -> gv list -> int -> int -> int option **)

let rec gbs fuel below0 t0 lo hi =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> None)
    (fun f ->
    if Nat.ltb lo hi
    then let m = Nat.div2 (add lo hi) in
         (match nth_error t0 m with
          | Some x ->
            if below0 x
            then gbs f below0 t0 (Stdlib.Int.succ m) hi
            else gbs f below0 t0 lo m
          | None -> None)
    else Some lo)
    fuel

(** val bs_fuel : int **)

let bs_fuel =
  Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
    0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val first_below : bool -> gv -> gv -> bool **)

let first_below upper0 k = function
| GT1 l0 ->
  (match l0 with
   | [] -> true
   | x0 :: _ ->
     (match dec x0 with
      | Some a ->
        (match dec k with
         | Some b ->
           (match value_cmp a b with
            | Eq -> upper0
            | Lt -> true
            | Gt -> false)
         | None -> false)
      | None -> false))
| _ -> false

(** val row_below : gv -> gv -> bool **)

let row_below k x =
  match row_cmp x k with
  | Lt -> true
  | _ -> false

(** val tab_rows : gv -> gv list option **)

let tab_rows = function
| GA0 t0 -> Some t0
| GRef (_, t0) -> Some t0
| _ -> None

(** val tabs_eqb : gv list -> gv list -> bool **)

let rec tabs_eqb x y =
  match x with
  | [] -> (match y with
           | [] -> true
           | _ :: _ -> false)
  | a :: x' ->
    (match y with
     | [] -> false
     | b :: y' -> (match row_cmp a b with
                   | Eq -> tabs_eqb x' y'
                   | _ -> false))

(** val bs_result : int option -> gv option **)

let bs_result = function
| Some lo ->
  if in_range0 (Big_int_Z.big_int_of_int lo)
  then Some (GI (Big_int_Z.big_int_of_int lo))
  else None
| None -> None

(** val gmem : (gv -> gv -> comparison) -> gv -> gv list -> bool **)

let gmem cmp x l0 =
  existsb (fun y -> match cmp x y with
                    | Eq -> true
                    | _ -> false) l0

type prim =
| PUn of unop
| PBin of binop
| PCmp
| PSortRows of ty list
| PSortPairs of ty list * ty
| PMergeRows of ty list
| PMinusRows of ty list
| PRowEq
| PArr
| PToList
| PLen
| PGet
| PRowEnc of ty list
| PRowDec of ty list
| PInsRows of ty list
| PRowCmp of ty list
| PBsearch of int * bool
| PRBsearch of ty list
| PTabEq of ty list
| PArith of cexpr

(** val raws : gv list -> value list option **)

let raws l0 =
  all_some0 (map (fun g -> match g with
                           | GRaw v -> Some v
                           | _ -> None) l0)

(** val prim_sem : prim -> gv list -> gv option **)

let prim_sem p vs =
  match p with
  | PUn o ->
    (match vs with
     | [] -> None
     | a :: l0 ->
       (match l0 with
        | [] ->
          (match dec a with
           | Some x ->
             (match eval_unop o x with
              | Some r -> enc r
              | None -> None)
           | None -> None)
        | _ :: _ -> None))
  | PBin o ->
    (match vs with
     | [] -> None
     | a :: l0 ->
       (match l0 with
        | [] -> None
        | b :: l1 ->
          (match l1 with
           | [] ->
             (match dec a with
              | Some x ->
                (match dec b with
                 | Some y ->
                   (match eval_binop o x y with
                    | Some r -> enc r
                    | None -> None)
                 | None -> None)
              | None -> None)
           | _ :: _ -> None)))
  | PCmp ->
    (match vs with
     | [] -> None
     | a :: l0 ->
       (match l0 with
        | [] -> None
        | b :: l1 ->
          (match l1 with
           | [] ->
             (match dec a with
              | Some x ->
                (match dec b with
                 | Some y -> Some (GI (cmp_int (value_cmp x y)))
                 | None -> None)
              | None -> None)
           | _ :: _ -> None)))
  | PSortRows _ ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 l1 ->
          (match l0 with
           | [] -> Some (GL0 (sort_dedup row_cmp l1))
           | _ :: _ -> None)
        | _ -> None))
  | PSortPairs (_, _) ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 l1 ->
          (match l0 with
           | [] -> Some (GL0 (sort_dedup pair_cmp l1))
           | _ :: _ -> None)
        | _ -> None))
  | PMergeRows _ ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 a ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GL0 b ->
                (match l1 with
                 | [] -> Some (GL0 (gmerge row_cmp a b))
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PMinusRows _ ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 a ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GL0 b ->
                (match l1 with
                 | [] -> Some (GL0 (gminus row_cmp a b))
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PRowEq ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GT1 x ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GT1 y ->
                (match l1 with
                 | [] ->
                   (match decs x with
                    | Some u ->
                      (match decs y with
                       | Some w -> Some (GB (vals_eqb u w))
                       | None -> None)
                    | None -> None)
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PArr ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 l1 -> (match l0 with
                     | [] -> Some (GA0 l1)
                     | _ :: _ -> None)
        | _ -> None))
  | PToList ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GA0 l1 -> (match l0 with
                     | [] -> Some (GL0 l1)
                     | _ :: _ -> None)
        | GRef (_, l1) -> (match l0 with
                           | [] -> Some (GL0 l1)
                           | _ :: _ -> None)
        | _ -> None))
  | PLen ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GA0 l1 ->
          (match l0 with
           | [] ->
             if in_range0 (Big_int_Z.big_int_of_int (length l1))
             then Some (GI (Big_int_Z.big_int_of_int (length l1)))
             else None
           | _ :: _ -> None)
        | GRef (_, l1) ->
          (match l0 with
           | [] ->
             if in_range0 (Big_int_Z.big_int_of_int (length l1))
             then Some (GI (Big_int_Z.big_int_of_int (length l1)))
             else None
           | _ :: _ -> None)
        | _ -> None))
  | PGet ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GA0 l1 ->
          (match l0 with
           | [] -> None
           | g0 :: l2 ->
             (match g0 with
              | GI i ->
                (match l2 with
                 | [] ->
                   if Z.leb Big_int_Z.zero_big_int i
                   then nth_error l1 (Z.to_nat i)
                   else None
                 | _ :: _ -> None)
              | _ -> None))
        | GRef (_, l1) ->
          (match l0 with
           | [] -> None
           | g0 :: l2 ->
             (match g0 with
              | GI i ->
                (match l2 with
                 | [] ->
                   if Z.leb Big_int_Z.zero_big_int i
                   then nth_error l1 (Z.to_nat i)
                   else None
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PRowEnc ts ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GL0 l1 ->
          (match l0 with
           | [] ->
             (match raws l1 with
              | Some vs0 ->
                (match row_enc ts vs0 with
                 | Some gs -> Some (GT1 gs)
                 | None -> None)
              | None -> None)
           | _ :: _ -> None)
        | _ -> None))
  | PRowDec ts ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GT1 gs ->
          (match l0 with
           | [] ->
             (match row_dec ts gs with
              | Some vs0 -> Some (GL0 (map (fun x -> GRaw x) vs0))
              | None -> None)
           | _ :: _ -> None)
        | _ -> None))
  | PInsRows _ ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GA0 t0 ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GL0 ins2 ->
                (match l1 with
                 | [] ->
                   if (&&) (gsorted row_cmp ins2)
                        (forallb (fun x -> negb (gmem row_cmp x t0)) ins2)
                   then Some (GA0 (gmerge row_cmp t0 ins2))
                   else None
                 | _ :: _ -> None)
              | _ -> None))
        | GRef (c, t0) ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GL0 ins2 ->
                (match l1 with
                 | [] ->
                   if (&&) (gsorted row_cmp ins2)
                        (forallb (fun x -> negb (gmem row_cmp x t0)) ins2)
                   then Some (GRef (c, (gmerge row_cmp t0 ins2)))
                   else None
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PRowCmp _ ->
    (match vs with
     | [] -> None
     | g :: l0 ->
       (match g with
        | GT1 x ->
          (match l0 with
           | [] -> None
           | g0 :: l1 ->
             (match g0 with
              | GT1 y ->
                (match l1 with
                 | [] ->
                   (match decs x with
                    | Some u ->
                      (match decs y with
                       | Some w -> Some (GI (cmp_int (vals_cmp u w)))
                       | None -> None)
                    | None -> None)
                 | _ :: _ -> None)
              | _ -> None))
        | _ -> None))
  | PBsearch (_, upper0) ->
    (match vs with
     | [] -> None
     | tg :: l0 ->
       (match l0 with
        | [] -> None
        | k :: l1 ->
          (match l1 with
           | [] ->
             (match tab_rows tg with
              | Some t0 ->
                bs_result
                  (gbs bs_fuel (first_below upper0 k) t0 0 (length t0))
              | None -> None)
           | _ :: _ -> None)))
  | PRBsearch _ ->
    (match vs with
     | [] -> None
     | tg :: l0 ->
       (match l0 with
        | [] -> None
        | k :: l1 ->
          (match l1 with
           | [] ->
             (match tab_rows tg with
              | Some t0 ->
                bs_result (gbs bs_fuel (row_below k) t0 0 (length t0))
              | None -> None)
           | _ :: _ -> None)))
  | PTabEq _ ->
    (match vs with
     | [] -> None
     | a :: l0 ->
       (match l0 with
        | [] -> None
        | b :: l1 ->
          (match l1 with
           | [] ->
             (match tab_rows a with
              | Some x ->
                (match tab_rows b with
                 | Some y -> Some (GB (tabs_eqb x y))
                 | None -> None)
              | None -> None)
           | _ :: _ -> None)))
  | PArith t0 ->
    (match decs vs with
     | Some vs0 -> (match ceval vs0 t0 with
                    | Some r -> enc r
                    | None -> None)
     | None -> None)

type ge =
| XVar of int
| XGlob of int
| XConst of gv
| XLet0 of ge * ge
| XWith of ge list * ge
| XIf0 of ge * ge * ge
| XTup of ge list
| XProj of int * int * ge
| XInl of ge
| XInr of ge
| XCase of ge * ge * ge
| XNil
| XCons of ge * ge
| XFoldR of ge * ge * ge
| XRange of ge * ge * ge * ge
| XWhile of ge * ge * ge * ge
| XGLet of ge * ge
| XMatchL of ge * ge * ge
| XPrim of prim * ge list
| XBail

(** val geval : gv list -> gv list -> ge -> gv option **)

let rec geval g rho e =
  let evals =
    let rec evals = function
    | [] -> Some []
    | e0 :: es' ->
      (match geval g rho e0 with
       | Some v ->
         (match evals es' with
          | Some vs -> Some (v :: vs)
          | None -> None)
       | None -> None)
    in evals
  in
  (match e with
   | XVar i -> nth_error rho i
   | XGlob i -> nth_error g i
   | XConst c -> Some c
   | XLet0 (a, b) ->
     (match geval g rho a with
      | Some v -> geval g (v :: rho) b
      | None -> None)
   | XWith (es, b) ->
     (match evals es with
      | Some vs -> geval g vs b
      | None -> None)
   | XIf0 (c, a, b) ->
     (match geval g rho c with
      | Some g0 ->
        (match g0 with
         | GB b0 -> if b0 then geval g rho a else geval g rho b
         | _ -> None)
      | None -> None)
   | XTup es -> (match evals es with
                 | Some vs -> Some (GT1 vs)
                 | None -> None)
   | XProj (n0, i, a) ->
     (match geval g rho a with
      | Some g0 ->
        (match g0 with
         | GT1 l0 -> if (=) (length l0) n0 then nth_error l0 i else None
         | _ -> None)
      | None -> None)
   | XInl a ->
     (match geval g rho a with
      | Some v -> Some (GInl v)
      | None -> None)
   | XInr a ->
     (match geval g rho a with
      | Some v -> Some (GInr v)
      | None -> None)
   | XCase (a, l0, r) ->
     (match geval g rho a with
      | Some g0 ->
        (match g0 with
         | GInl v -> geval g (v :: rho) l0
         | GInr v -> geval g (v :: rho) r
         | _ -> None)
      | None -> None)
   | XNil -> Some (GL0 [])
   | XCons (h, t0) ->
     (match geval g rho h with
      | Some x ->
        (match geval g rho t0 with
         | Some g0 ->
           (match g0 with
            | GL0 l0 -> Some (GL0 (x :: l0))
            | _ -> None)
         | None -> None)
      | None -> None)
   | XFoldR (l0, i, b) ->
     (match geval g rho l0 with
      | Some g0 ->
        (match g0 with
         | GL0 xs ->
           (match geval g rho i with
            | Some vi ->
              let rec go = function
              | [] -> Some vi
              | x :: r ->
                (match go r with
                 | Some acc -> geval g (x :: (acc :: rho)) b
                 | None -> None)
              in go xs
            | None -> None)
         | _ -> None)
      | None -> None)
   | XRange (lo, hi, i, b) ->
     (match geval g rho lo with
      | Some g0 ->
        (match g0 with
         | GI l0 ->
           (match geval g rho hi with
            | Some g1 ->
              (match g1 with
               | GI h ->
                 (match geval g rho i with
                  | Some vi ->
                    let rec go k =
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> Some vi)
                        (fun k' ->
                        match go k' with
                        | Some acc ->
                          geval g ((GI
                            (Z.sub h
                              (Big_int_Z.big_int_of_int (Stdlib.Int.succ k')))) :: (acc :: rho))
                            b
                        | None -> None)
                        k
                    in go (Z.to_nat (Z.sub h l0))
                  | None -> None)
               | _ -> None)
            | None -> None)
         | _ -> None)
      | None -> None)
   | XWhile (n0, s, c, b) ->
     (match geval g rho n0 with
      | Some g0 ->
        (match g0 with
         | GI k ->
           (match geval g rho s with
            | Some s0 ->
              let rec go k0 st =
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> None)
                  (fun k' ->
                  match geval g (st :: rho) c with
                  | Some g1 ->
                    (match g1 with
                     | GB b0 ->
                       if b0
                       then (match geval g (st :: rho) b with
                             | Some st' -> go k' st'
                             | None -> None)
                       else Some st
                     | _ -> None)
                  | None -> None)
                  k0
              in go (Z.to_nat k) s0
            | None -> None)
         | _ -> None)
      | None -> None)
   | XGLet (a, b) ->
     (match geval g rho a with
      | Some v -> geval (app g (v :: [])) rho b
      | None -> None)
   | XMatchL (l0, n0, c) ->
     (match geval g rho l0 with
      | Some g0 ->
        (match g0 with
         | GL0 l1 ->
           (match l1 with
            | [] -> geval g rho n0
            | h :: t0 -> geval g (h :: ((GL0 t0) :: rho)) c)
         | _ -> None)
      | None -> None)
   | XPrim (p, es) ->
     (match evals es with
      | Some vs -> prim_sem p vs
      | None -> None)
   | XBail -> None)

type gprog = { gp_defs : ge list; gp_main : ge }

(** val run_defs : gv list -> ge list -> gv list option **)

let rec run_defs g = function
| [] -> Some g
| d :: ds' ->
  (match geval g [] d with
   | Some v -> run_defs (app g (v :: [])) ds'
   | None -> None)

(** val run_prog : gprog -> gv list -> gv option **)

let run_prog p inputs =
  match run_defs inputs p.gp_defs with
  | Some g -> geval g [] p.gp_main
  | None -> None

(** val obind : 'a1 option -> ('a1 -> 'a2 option) -> 'a2 option **)

let obind o f =
  match o with
  | Some x -> f x
  | None -> None

(** val lift : (int -> int) -> int -> int **)

let lift pos i =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> 0)
    (fun j -> Stdlib.Int.succ (pos j))
    i

(** val is_arith : binop -> bool **)

let is_arith = function
| OAdd -> true
| OSub -> true
| OMul -> true
| ODiv -> true
| OMod -> true
| _ -> false

(** val as_arith : ge -> (cexpr * ge list) option **)

let as_arith = function
| XPrim (p0, xs) ->
  (match p0 with
   | PBin o ->
     (match xs with
      | [] -> None
      | p :: l0 ->
        (match l0 with
         | [] -> None
         | q :: l1 ->
           (match l1 with
            | [] ->
              if is_arith o
              then Some ((CBin (o, (CVar 0), (CVar (Stdlib.Int.succ 0)))),
                     (p :: (q :: [])))
              else None
            | _ :: _ -> None)))
   | PArith t0 -> Some (t0, xs)
   | _ -> None)
| _ -> None

(** val arith_part : ge -> cexpr * ge list **)

let arith_part x =
  match as_arith x with
  | Some r -> r
  | None -> ((CVar 0), (x :: []))

(** val tshift : int -> cexpr -> cexpr **)

let rec tshift k t0 = match t0 with
| CVar i -> CVar (add k i)
| CBin (o, a, b) -> CBin (o, (tshift k a), (tshift k b))
| _ -> t0

(** val cg_expr : int -> (int -> int) -> cexpr -> ge option **)

let rec cg_expr ns pos = function
| CVar i -> Some (if Nat.ltb i ns then XVar (pos i) else XBail)
| CNone -> Some XBail
| CConst v -> (match enc v with
               | Some g -> Some (XConst g)
               | None -> None)
| CUn (o, a) ->
  obind (cg_expr ns pos a) (fun a' -> Some (XPrim ((PUn o), (a' :: []))))
| CBin (o, a, b) ->
  obind (cg_expr ns pos a) (fun a' ->
    obind (cg_expr ns pos b) (fun b' -> Some
      (if is_arith o
       then (match as_arith a' with
             | Some _ ->
               XPrim ((PArith (CBin (o, (fst (arith_part a')),
                 (tshift (length (snd (arith_part a'))) (fst (arith_part b')))))),
                 (app (snd (arith_part a')) (snd (arith_part b'))))
             | None ->
               (match as_arith b' with
                | Some _ ->
                  XPrim ((PArith (CBin (o, (fst (arith_part a')),
                    (tshift (length (snd (arith_part a')))
                      (fst (arith_part b')))))),
                    (app (snd (arith_part a')) (snd (arith_part b'))))
                | None -> XPrim ((PBin o), (a' :: (b' :: [])))))
       else XPrim ((PBin o), (a' :: (b' :: []))))))
| CPair (a, b) ->
  obind (cg_expr ns pos a) (fun a' ->
    obind (cg_expr ns pos b) (fun b' -> Some (XTup (a' :: (b' :: [])))))
| CFst a ->
  obind (cg_expr ns pos a) (fun a' -> Some (XProj ((Stdlib.Int.succ
    (Stdlib.Int.succ 0)), 0, a')))
| CSnd a ->
  obind (cg_expr ns pos a) (fun a' -> Some (XProj ((Stdlib.Int.succ
    (Stdlib.Int.succ 0)), (Stdlib.Int.succ 0), a')))
| CInl a -> obind (cg_expr ns pos a) (fun a' -> Some (XInl a'))
| CInr a -> obind (cg_expr ns pos a) (fun a' -> Some (XInr a'))
| CCase (a, l0, r) ->
  obind (cg_expr ns pos a) (fun a' ->
    obind (cg_expr (Stdlib.Int.succ ns) (lift pos) l0) (fun l' ->
      obind (cg_expr (Stdlib.Int.succ ns) (lift pos) r) (fun r' -> Some
        (XCase (a', l', r')))))
| CIf (c, a, b) ->
  obind (cg_expr ns pos c) (fun c' ->
    obind (cg_expr ns pos a) (fun a' ->
      obind (cg_expr ns pos b) (fun b' -> Some (XIf0 (c', a', b')))))
| CLet (a, b) ->
  obind (cg_expr ns pos a) (fun a' ->
    obind (cg_expr (Stdlib.Int.succ ns) (lift pos) b) (fun b' -> Some (XLet0
      (a', b'))))
| CNil -> Some XNil
| CCons (h, t0) ->
  obind (cg_expr ns pos h) (fun h' ->
    obind (cg_expr ns pos t0) (fun t' -> Some (XCons (h', t'))))
| CFold (l0, i, b) ->
  obind (cg_expr ns pos l0) (fun l' ->
    obind (cg_expr ns pos i) (fun i' ->
      obind
        (cg_expr (Stdlib.Int.succ (Stdlib.Int.succ ns)) (lift (lift pos)) b)
        (fun b' -> Some (XFoldR (l', i', b')))))

type cctx = { cc_tab : (rel * int) list; cc_ty : (rel * ty list) list }

(** val tabof : cctx -> rel -> int option **)

let tabof c r =
  lookup c.cc_tab r

(** val tyof : cctx -> rel -> ty list option **)

let tyof c r =
  lookup c.cc_ty r

(** val sel0 : rel -> keys -> keys **)

let sel0 _ ks =
  match find (fun k -> (=) (fst k) 0) ks with
  | Some k -> k :: []
  | None -> []

(** val key_code : int -> keys -> ge option option **)

let key_code ns = function
| [] -> Some None
| p :: l0 ->
  let (n0, k) = p in
  ((fun fO fS n -> if n=0 then fO () else fS (n-1))
     (fun _ ->
     match k with
     | KNone -> None
     | KConst c ->
       (match l0 with
        | [] ->
          (match enc c with
           | Some g -> Some (Some (XConst g))
           | None -> None)
        | _ :: _ -> None)
     | KSlot j ->
       (match l0 with
        | [] ->
          Some (Some
            (if Nat.ltb j ns then XVar (Stdlib.Int.succ j) else XBail))
        | _ :: _ -> None))
     (fun _ -> None)
     n0)

(** val bsearch : int -> int -> bool -> ge **)

let bsearch t0 n0 upper0 =
  XPrim ((PBsearch (n0, upper0)), ((XGlob t0) :: ((XVar 0) :: [])))

(** val cand_range : int -> int -> ge option -> ge * ge **)

let cand_range t0 n0 = function
| Some k ->
  ((XLet0 (k, (bsearch t0 n0 false))), (XLet0 (k, (bsearch t0 n0 true))))
| None ->
  ((XConst (GI Big_int_Z.zero_big_int)), (XPrim (PLen, ((XGlob t0) :: []))))

(** val cg_cols :
    int -> int -> int -> int -> int -> colop list -> (int -> ge) -> (int ->
    ge) -> ge option **)

let rec cg_cols n0 i nb ns off os fl sc =
  match os with
  | [] -> Some (sc nb)
  | o :: os' ->
    let col = XProj (n0, i, (XVar nb)) in
    (match o with
     | OSkip -> cg_cols n0 (Stdlib.Int.succ i) nb ns off os' fl sc
     | OConst c ->
       (match enc c with
        | Some g ->
          obind (cg_cols n0 (Stdlib.Int.succ i) nb ns off os' fl sc)
            (fun r -> Some (XIf0 ((XPrim ((PBin OEq), (col :: ((XConst
            g) :: [])))), r, (fl nb))))
        | None -> None)
     | OSlot j ->
       obind (cg_cols n0 (Stdlib.Int.succ i) nb ns off os' fl sc) (fun r ->
         Some
         (if Nat.ltb j (add nb ns)
          then XIf0 ((XPrim ((PBin OEq), (col :: ((XVar
                 (if Nat.ltb j nb then j else add j off)) :: [])))), r,
                 (fl nb))
          else fl nb))
     | OBind ->
       obind
         (cg_cols n0 (Stdlib.Int.succ i) (Stdlib.Int.succ nb) ns off os' fl
           sc)
         (fun r -> Some (XLet0 (col, r))))

(** val nbinds : colop list -> int **)

let nbinds os =
  length (filter (fun o -> match o with
                           | OBind -> true
                           | _ -> false) os)

(** val cg_plan : cctx -> int -> gplan -> (int -> ge option) -> ge option **)

let rec cg_plan c ns p hd0 =
  match p with
  | [] -> hd0 ns
  | g :: p' ->
    (match g with
     | GScan (r, ks, os) ->
       obind (tabof c r) (fun t0 ->
         obind (tyof c r) (fun ts ->
           if negb ((=) (length os) (length ts))
           then None
           else obind (cg_plan c (add ns (nbinds os)) p' hd0) (fun rest ->
                  obind
                    (cg_cols (length ts) 0 0 ns (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      0)))) os (fun nb -> XVar
                      (add nb (Stdlib.Int.succ (Stdlib.Int.succ 0))))
                      (fun nb -> XWith (((XVar
                      (add nb (Stdlib.Int.succ (Stdlib.Int.succ 0)))) :: 
                      (app (map (fun x -> XVar x) (seq 0 nb))
                        (map (fun j -> XVar
                          (add
                            (add nb (Stdlib.Int.succ (Stdlib.Int.succ
                              (Stdlib.Int.succ (Stdlib.Int.succ 0)))))
                            j))
                          (seq 0 ns)))),
                      rest)))
                    (fun body0 ->
                    obind (key_code ns ks) (fun kx -> Some (XRange
                      ((fst (cand_range t0 (length ts) kx)),
                      (snd (cand_range t0 (length ts) kx)), (XVar 0), (XLet0
                      ((XPrim (PGet, ((XGlob t0) :: ((XVar 0) :: [])))),
                      body0)))))))))
     | GNot (r, ks, os) ->
       obind (tabof c r) (fun t0 ->
         obind (tyof c r) (fun ts ->
           if negb ((=) (length os) (length ts))
           then None
           else obind (cg_plan c ns p' hd0) (fun rest ->
                  obind
                    (cg_cols (length ts) 0 0 ns (Stdlib.Int.succ
                      (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                      0)))) os (fun nb -> XVar
                      (add nb (Stdlib.Int.succ (Stdlib.Int.succ 0))))
                      (fun _ -> XConst (GB true)))
                    (fun test ->
                    obind (key_code ns ks) (fun kx -> Some (XIf0 ((XRange
                      ((fst (cand_range t0 (length ts) kx)),
                      (snd (cand_range t0 (length ts) kx)), (XConst (GB
                      false)), (XLet0 ((XPrim (PGet, ((XGlob t0) :: ((XVar
                      0) :: [])))), test)))), (XVar 0), rest)))))))
     | GLet e ->
       obind (cg_expr ns (fun x -> Stdlib.Int.succ x) e) (fun e' ->
         obind (cg_plan c (Stdlib.Int.succ ns) p' hd0) (fun rest -> Some
           (XWith (((XVar
           0) :: (e' :: (map (fun j -> XVar (Stdlib.Int.succ j)) (seq 0 ns)))),
           rest))))
     | GIf e ->
       obind (cg_expr ns (fun x -> Stdlib.Int.succ x) e) (fun e' ->
         obind (cg_plan c ns p' hd0) (fun rest -> Some (XIf0 (e', rest, (XVar
           0)))))
     | GIn e ->
       obind (cg_expr ns (fun x -> Stdlib.Int.succ x) e) (fun e' ->
         obind (cg_plan c (Stdlib.Int.succ ns) p' hd0) (fun rest -> Some
           (XFoldR (e', (XVar 0), (XWith (((XVar (Stdlib.Int.succ
           0)) :: ((XVar
           0) :: (map (fun j -> XVar
                   (add j (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                     0)))))
                   (seq 0 ns)))),
           rest)))))))

(** val group_code : ge -> ge **)

let group_code sorted =
  XFoldR (sorted, XNil, (XMatchL ((XVar (Stdlib.Int.succ 0)), (XCons ((XTup
    ((XProj ((Stdlib.Int.succ (Stdlib.Int.succ 0)), 0, (XVar 0))) :: ((XCons
    ((XProj ((Stdlib.Int.succ (Stdlib.Int.succ 0)), (Stdlib.Int.succ 0),
    (XVar 0))), XNil)) :: []))), XNil)), (XIf0 ((XPrim (PRowEq, ((XProj
    ((Stdlib.Int.succ (Stdlib.Int.succ 0)), 0, (XVar 0))) :: ((XProj
    ((Stdlib.Int.succ (Stdlib.Int.succ 0)), 0, (XVar (Stdlib.Int.succ
    (Stdlib.Int.succ 0))))) :: [])))), (XCons ((XTup ((XProj
    ((Stdlib.Int.succ (Stdlib.Int.succ 0)), 0, (XVar 0))) :: ((XCons ((XProj
    ((Stdlib.Int.succ (Stdlib.Int.succ 0)), (Stdlib.Int.succ 0), (XVar
    (Stdlib.Int.succ (Stdlib.Int.succ 0))))), (XProj ((Stdlib.Int.succ
    (Stdlib.Int.succ 0)), (Stdlib.Int.succ 0), (XVar 0))))) :: []))), (XVar
    (Stdlib.Int.succ 0)))), (XCons ((XTup ((XProj ((Stdlib.Int.succ
    (Stdlib.Int.succ 0)), 0, (XVar (Stdlib.Int.succ (Stdlib.Int.succ
    0))))) :: ((XCons ((XProj ((Stdlib.Int.succ (Stdlib.Int.succ 0)),
    (Stdlib.Int.succ 0), (XVar (Stdlib.Int.succ (Stdlib.Int.succ 0))))),
    XNil)) :: []))), (XCons ((XVar 0), (XVar (Stdlib.Int.succ 0)))))))))))

(** val rows_of_groups : int -> ge -> ge **)

let rows_of_groups nk groups =
  XFoldR (groups, XNil, (XCons ((XTup
    (app
      (map (fun i -> XProj (nk, i, (XProj ((Stdlib.Int.succ (Stdlib.Int.succ
        0)), 0, (XVar 0))))) (seq 0 nk))
      ((XProj ((Stdlib.Int.succ (Stdlib.Int.succ 0)), (Stdlib.Int.succ 0),
      (XVar 0))) :: []))),
    (XVar (Stdlib.Int.succ 0)))))

(** val elem_ty : ty -> ty **)

let elem_ty = function
| TList te -> te
| _ -> TUnit

(** val cg_rule : cctx -> rule -> ge option **)

let cg_rule c r =
  let (p, cx) = gbody sel0 [] r.body in
  obind (tyof c r.head) (fun ts ->
    match r.ragg with
    | Some e ->
      let nk = length r.head_args in
      if negb ((=) (Stdlib.Int.succ nk) (length ts))
      then None
      else obind
             (cg_plan c 0 p (fun ns ->
               obind
                 (all_some0
                   (map (cg_expr ns (fun x -> Stdlib.Int.succ x))
                     (map (cexp cx) r.head_args)))
                 (fun ks ->
                 obind (cg_expr ns (fun x -> Stdlib.Int.succ x) (cexp cx e))
                   (fun v -> Some (XCons ((XTup ((XTup ks) :: (v :: []))),
                   (XVar 0)))))))
             (fun pc -> Some (XFoldR
             ((rows_of_groups nk
                (group_code (XPrim ((PSortPairs ((firstn nk ts),
                  (elem_ty (last ts TUnit)))), ((XWith ((XNil :: []),
                  pc)) :: []))))),
             (XVar 0), (XCons ((XVar 0), (XVar (Stdlib.Int.succ 0)))))))
    | None ->
      if negb ((=) (length r.head_args) (length ts))
      then None
      else cg_plan c 0 p (fun ns ->
             obind
               (all_some0
                 (map (cg_expr ns (fun x -> Stdlib.Int.succ x))
                   (map (cexp cx) r.head_args)))
               (fun args -> Some (XCons ((XTup args), (XVar 0))))))

(** val cg_merge :
    (rule -> cctx) -> ty list -> rule list -> ge -> ge option **)

let rec cg_merge ctx0 ts rs base =
  match rs with
  | [] -> Some base
  | r :: rs' ->
    obind (cg_rule (ctx0 r) r) (fun c ->
      cg_merge ctx0 ts rs' (XPrim ((PMergeRows ts), (base :: ((XPrim
        ((PSortRows ts), ((XWith ((XNil :: []), c)) :: []))) :: [])))))

(** val rules_of0 : rule list -> rel -> rule list **)

let rules_of0 rs h =
  filter (fun r ->
    (fun (a : string) b -> a == b || String.equal a b) r.head h) rs

(** val cg_head : cctx -> rule list -> rel -> ge -> ge option **)

let cg_head c rs h base =
  obind (tyof c h) (fun ts ->
    obind (cg_merge (fun _ -> c) ts (rules_of0 rs h) base) (fun m -> Some
      (XPrim (PArr, (m :: [])))))

(** val dedup_rels : rel list -> rel list **)

let rec dedup_rels = function
| [] -> []
| x :: r -> if mem0 x r then dedup_rels r else x :: (dedup_rels r)

type gstate = { gs_defs : ge list; gs_ng : int; gs_ctx : cctx }

(** val add_def : gstate -> ge -> gstate **)

let add_def s d =
  { gs_defs = (app s.gs_defs (d :: [])); gs_ng = (Stdlib.Int.succ s.gs_ng);
    gs_ctx = s.gs_ctx }

(** val set_tab : cctx -> rel -> int -> cctx **)

let set_tab c r i =
  { cc_tab = ((r, i) :: c.cc_tab); cc_ty = c.cc_ty }

(** val cg_heads :
    cctx -> rule list -> rel list -> gstate -> gstate option **)

let rec cg_heads c0 rs hs s =
  match hs with
  | [] -> Some s
  | h :: hs' ->
    obind (tabof c0 h) (fun t0 ->
      obind (cg_head c0 rs h (XPrim (PToList, ((XGlob t0) :: [])))) (fun d ->
        cg_heads c0 rs hs' { gs_defs = (app s.gs_defs (d :: [])); gs_ng =
          (Stdlib.Int.succ s.gs_ng); gs_ctx = (set_tab s.gs_ctx h s.gs_ng) }))

(** val own_ctx : cctx -> rel list -> int list -> cctx **)

let own_ctx c hs gs =
  { cc_tab = (app (combine hs gs) c.cc_tab); cc_ty = c.cc_ty }

(** val sn_news :
    cctx -> cctx -> rule list -> rel list -> int list -> bool -> ge list
    option **)

let rec sn_news cl cn rs hs tots first =
  match hs with
  | [] -> (match tots with
           | [] -> Some []
           | _ :: _ -> None)
  | h :: hs' ->
    (match tots with
     | [] -> None
     | t0 :: tots' ->
       obind (tyof cn h) (fun ts ->
         let rh =
           filter (fun r -> (||) first (negb (body_frozen rs r)))
             (rules_of0 rs h)
         in
         obind
           (cg_merge (fun r ->
             if first then cn else if linear rs r then cl else cn) ts rh XNil)
           (fun outs ->
           obind (sn_news cl cn rs hs' tots' first) (fun rest -> Some ((XPrim
             ((PMinusRows ts), (outs :: ((XPrim (PToList, ((XGlob
             t0) :: []))) :: [])))) :: rest)))))

(** val lets : ge list -> ge -> ge **)

let rec lets ds b =
  match ds with
  | [] -> b
  | d :: ds' -> XLet0 (d, (lets ds' b))

(** val any_new : int -> int -> ge **)

let rec any_new k j =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> XConst (GB false))
    (fun j' -> XMatchL ((XVar (sub k j)), (any_new k j'), (XConst (GB
    true))))
    j

(** val round_tup : int -> ty list list -> int list -> ge **)

let round_tup k tss tabs =
  XTup
    ((any_new k k) :: (app
                        (map (fun jt -> XPrim (PArr, ((XPrim ((PMergeRows
                          (snd (snd jt))), ((XPrim (PToList, ((XGlob
                          (fst (snd jt))) :: []))) :: ((XVar
                          (sub k (Stdlib.Int.succ (fst jt)))) :: [])))) :: [])))
                          (combine (seq 0 k) (combine tabs tss)))
                        (map (fun j -> XPrim (PArr, ((XVar
                          (sub k (Stdlib.Int.succ j))) :: []))) (seq 0 k))))

(** val xglets : int -> int -> ge -> ge **)

let rec xglets n0 i b =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> b)
    (fun i' -> XGLet ((XProj ((Stdlib.Int.succ n0), (sub n0 i'), (XVar 0))),
    (xglets n0 i' b)))
    i

(** val cg_rec : int -> rule list -> rel list -> gstate -> gstate option **)

let cg_rec fuel rs hs s =
  let k = length hs in
  let ng = s.gs_ng in
  let c = s.gs_ctx in
  obind (all_some0 (map (tabof c) hs)) (fun tabs ->
    obind (all_some0 (map (tyof c) hs)) (fun tss ->
      obind (sn_news c c rs hs tabs true) (fun news1 ->
        let round1 = lets news1 (round_tup k tss tabs) in
        let tots = seq (Stdlib.Int.succ ng) k in
        let dels = seq (add (Stdlib.Int.succ ng) k) k in
        obind
          (sn_news (own_ctx c hs dels) (own_ctx c hs tots) rs hs tots false)
          (fun news ->
          let body0 =
            xglets (add k k) (add k k) (lets news (round_tup k tss tots))
          in
          let loop = XWhile ((XConst (GI
            (Big_int_Z.big_int_of_int (sub fuel (Stdlib.Int.succ 0))))),
            (XGlob ng), (XProj ((Stdlib.Int.succ (add k k)), 0, (XVar 0))),
            body0)
          in
          let s2 = add_def (add_def s round1) loop in
          Some
          (fold_left (fun st hi -> { gs_defs =
            (app st.gs_defs ((XProj ((Stdlib.Int.succ (add k k)),
              (Stdlib.Int.succ (snd hi)), (XGlob (Stdlib.Int.succ
              ng)))) :: []));
            gs_ng = (Stdlib.Int.succ st.gs_ng); gs_ctx =
            (set_tab st.gs_ctx (fst hi) st.gs_ng) }) (combine hs (seq 0 k))
            s2)))))

(** val cg_stratum : int -> gstate -> rule list -> gstate option **)

let cg_stratum fuel s rs =
  let hs = dedup_rels (map (fun r -> r.head) rs) in
  if reads_own rs then cg_rec fuel rs hs s else cg_heads s.gs_ctx rs hs s

(** val cg_strata : int -> gstate -> rule list list -> gstate option **)

let rec cg_strata fuel s = function
| [] -> Some s
| rs :: ss' -> obind (cg_stratum fuel s rs) (fun s' -> cg_strata fuel s' ss')

(** val rins : rel -> rel list -> rel list **)

let rec rins x l0 = match l0 with
| [] -> x :: []
| y :: r ->
  (match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
           x y with
   | Gt -> y :: (rins x r)
   | _ -> x :: l0)

(** val rsort : rel list -> rel list **)

let rsort l0 =
  fold_right rins [] l0

(** val rstrict : rel list -> bool **)

let rec rstrict = function
| [] -> true
| x :: r ->
  (match r with
   | [] -> true
   | y :: _ ->
     (match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
              x y with
      | Lt -> rstrict r
      | _ -> false))

(** val grole_of : reldecl list -> rel -> role option **)

let grole_of d r =
  option_map (fun r0 -> r0.rrole) (find_decl d r)

(** val dec_table : int -> ty list -> ge **)

let dec_table t0 ts =
  XRange ((XConst (GI Big_int_Z.zero_big_int)), (XPrim (PLen, ((XGlob
    t0) :: []))), XNil, (XCons ((XPrim ((PRowDec ts), ((XPrim (PGet, ((XGlob
    t0) :: ((XVar 0) :: [])))) :: []))), (XVar (Stdlib.Int.succ 0)))))

type gcode = { gc_prog : gprog; gc_rels : rel list; gc_outs : rel list;
               gc_states : rel list }

(** val cg_next :
    cctx -> rule list -> rel list -> gstate -> (int * ty list) list ->
    (gstate * (int * ty list) list) option **)

let rec cg_next c rs hs s acc =
  match hs with
  | [] -> Some (s, acc)
  | h :: hs' ->
    obind (tyof c h) (fun ts ->
      obind (cg_head c rs h XNil) (fun d ->
        cg_next c rs hs' (add_def s d) (app acc ((s.gs_ng, ts) :: []))))

(** val gen : int -> prog -> gcode option **)

let gen fuel p =
  let d = p.decls in
  let r = rsort (map (fun r -> r.rname) d) in
  if negb ((&&) ((&&) (wf_prog p) (rstrict r)) (Nat.ltb 0 fuel))
  then None
  else let n0 = length r in
       obind
         (all_some0
           (map (fun r0 -> option_map (fun ts -> (r0, ts)) (cols d r0)) r))
         (fun tys ->
         let c0 = { cc_tab = (combine r (seq n0 n0)); cc_ty = tys } in
         let encs =
           map (fun ir ->
             match lookup tys (fst ir) with
             | Some ts ->
               XPrim (PArr, ((XFoldR ((XGlob (snd ir)), XNil, (XCons ((XPrim
                 ((PRowEnc ts), ((XVar 0) :: []))), (XVar (Stdlib.Int.succ
                 0)))))) :: []))
             | None -> XBail) (combine r (seq 0 n0))
         in
         let s0 = { gs_defs = encs; gs_ng = (add n0 n0); gs_ctx = c0 } in
         obind (cg_strata fuel s0 p.strata) (fun s1 ->
           let outs =
             filter (fun r0 ->
               match grole_of d r0 with
               | Some r1 -> (match r1 with
                             | Output -> true
                             | _ -> false)
               | None -> false) r
           in
           let states =
             filter (fun r0 ->
               match grole_of d r0 with
               | Some r1 -> (match r1 with
                             | State -> true
                             | _ -> false)
               | None -> false) r
           in
           obind (cg_next s1.gs_ctx p.next_rules states s1 []) (fun s2n ->
             let (s2, nexts) = s2n in
             obind
               (all_some0
                 (map (fun r0 ->
                   match tabof s2.gs_ctx r0 with
                   | Some t0 ->
                     (match lookup tys r0 with
                      | Some ts -> Some (t0, ts)
                      | None -> None)
                   | None -> None) outs))
               (fun outt -> Some { gc_prog = { gp_defs = s2.gs_defs;
               gp_main = (XTup
               (map (fun tt -> dec_table (fst tt) (snd tt)) (app outt nexts))) };
               gc_rels = r; gc_outs = outs; gc_states = states }))))

(** val take_rel : rel -> db -> value list list * db **)

let rec take_rel r d = match d with
| [] -> ([], [])
| f :: d' ->
  (match (fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)
           (fst f) r with
   | Eq -> let (a, d'') = take_rel r d' in (((snd f) :: a), d'')
   | Lt -> take_rel r d'
   | Gt -> ([], d))

(** val split_rels : rel list -> db -> value list list list **)

let rec split_rels rs d =
  match rs with
  | [] -> []
  | r :: rs' -> let (a, d') = take_rel r d in a :: (split_rels rs' d')

(** val unrows : gv -> value list list option **)

let unrows = function
| GL0 rows0 ->
  all_some0
    (map (fun row -> match row with
                     | GL0 l0 -> raws l0
                     | _ -> None) rows0)
| _ -> None

(** val ir_exec_ref :
    gprog -> value list list list -> value list list list option **)

let ir_exec_ref p ins2 =
  match run_prog p
          (map (fun rows0 -> GL0
            (map (fun vs -> GL0 (map (fun x -> GRaw x) vs)) rows0)) ins2) with
  | Some g ->
    (match g with
     | GT1 outs -> all_some0 (map unrows outs)
     | _ -> None)
  | None -> None

(** val ir_exec :
    gprog -> value list list list -> value list list list option **)

let ir_exec = (fun p ins -> match Gir_hook.find Gir_hook.Exec (Obj.repr p) with Some f -> (Obj.obj (f (Obj.repr ins))) | None -> ir_exec_ref p ins)

(** val facts_of : rel list -> value list list list -> db **)

let rec facts_of rs rows0 =
  match rs with
  | [] -> []
  | r :: rs' ->
    (match rows0 with
     | [] -> []
     | vs :: rows' -> app (map (fun a -> (r, a)) vs) (facts_of rs' rows'))

(** val gen_run : gcode -> db -> db -> (db * db) option **)

let gen_run g state inputs =
  let d = add_facts inputs state in
  (match ir_exec g.gc_prog (split_rels g.gc_rels d) with
   | Some res0 ->
     let no = length g.gc_outs in
     Some ((facts_of g.gc_states (skipn no res0)),
     (facts_of g.gc_outs (firstn no res0)))
   | None -> None)

(** val gen_tick : gcode -> db -> db -> (((db * db) * db) * db) option **)

let gen_tick g state inputs =
  match gen_run g state inputs with
  | Some p ->
    let (s', outs) = p in
    Some (((s', (fresh s' state)), (fresh state s')), outs)
  | None -> None

(** val enc_rows : int -> ty list -> ge **)

let enc_rows i ts =
  XFoldR ((XGlob i), XNil, (XCons ((XPrim ((PRowEnc ts), ((XVar 0) :: []))),
    (XVar (Stdlib.Int.succ 0)))))

(** val dec_rows : ge -> ty list -> ge **)

let dec_rows e ts =
  XFoldR (e, XNil, (XCons ((XPrim ((PRowDec ts), ((XVar 0) :: []))), (XVar
    (Stdlib.Int.succ 0)))))

type gcodec = { gk_step : gprog; gk_load : gprog; gk_dump : gprog;
                gk_rels : rel list; gk_outs : rel list; gk_states : rel list }

(** val copy_n : int -> rule -> bool **)

let copy_n m r =
  match copy_of r with
  | Some p -> let (_, n0) = p in (=) n0 m
  | None -> false

(** val cgc_next :
    cctx -> rule list -> (rel * (int * int)) list -> gstate ->
    (int * (ge * ge)) list -> (gstate * (int * (ge * ge)) list) option **)

let rec cgc_next c rs hs s acc =
  match hs with
  | [] -> Some (s, acc)
  | p :: hs' ->
    let (h, p0) = p in
    let (c0, i) = p0 in
    obind (tyof c h) (fun ts ->
      obind (tabof c h) (fun t0 ->
        let rh = rules_of0 rs h in
        if existsb (copy_n (length ts)) rh
        then obind
               (cg_merge (fun _ -> c) ts
                 (filter (fun r -> negb (copy_n (length ts) r)) rh) XNil)
               (fun da ->
               let gA = s.gs_ng in
               let s1 = add_def s da in
               let gN = s1.gs_ng in
               let s2 =
                 add_def s1 (XMatchL ((XGlob gA), (XGlob t0), (XPrim (PArr,
                   ((XPrim ((PMergeRows ts), ((XPrim (PToList, ((XGlob
                   t0) :: []))) :: ((XGlob gA) :: [])))) :: [])))))
               in
               let addg =
                 dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList, ((XGlob
                   gN) :: []))) :: ((XPrim (PToList, ((XGlob
                   c0) :: []))) :: [])))) ts
               in
               cgc_next c rs hs' s2
                 (app acc ((gN, ((XMatchL ((XGlob gA), (XMatchL ((XGlob i),
                   XNil, addg)), addg)), XNil)) :: [])))
        else obind (cg_head c rs h XNil) (fun d ->
               let gN = s.gs_ng in
               cgc_next c rs hs' (add_def s d)
                 (app acc ((gN,
                   ((dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList,
                      ((XGlob gN) :: []))) :: ((XPrim (PToList, ((XGlob
                      c0) :: []))) :: [])))) ts),
                   (dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList,
                     ((XGlob c0) :: []))) :: ((XPrim (PToList, ((XGlob
                     gN) :: []))) :: [])))) ts))) :: [])))))

(** val genc : int -> prog -> gcodec option **)

let genc fuel p =
  let d = p.decls in
  let r = rsort (map (fun r -> r.rname) d) in
  if negb ((&&) ((&&) (wf_prog p) (rstrict r)) (Nat.ltb 0 fuel))
  then None
  else let n0 = length r in
       obind
         (all_some0
           (map (fun r0 -> option_map (fun ts -> (r0, ts)) (cols d r0)) r))
         (fun tys ->
         let outs =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | Output -> true
                           | _ -> false)
             | None -> false) r
         in
         let states =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | State -> true
                           | _ -> false)
             | None -> false) r
         in
         let k = length states in
         obind (all_some0 (map (lookup tys) states)) (fun stys ->
           let cidx = combine states (seq n0 k) in
           let ridx = combine r (seq 0 n0) in
           obind (all_some0 (map (lookup ridx) states)) (fun sins ->
             let c0 = { cc_tab = (combine r (seq (add n0 k) n0)); cc_ty =
               tys }
             in
             let encs =
               map (fun ir ->
                 match lookup tys (fst ir) with
                 | Some ts ->
                   (match lookup cidx (fst ir) with
                    | Some c ->
                      XMatchL ((XGlob (snd ir)), (XGlob c), (XPrim (PArr,
                        ((XPrim ((PMergeRows ts), ((XPrim (PToList, ((XGlob
                        c) :: []))) :: ((enc_rows (snd ir) ts) :: [])))) :: []))))
                    | None -> XPrim (PArr, ((enc_rows (snd ir) ts) :: [])))
                 | None -> XBail) (combine r (seq 0 n0))
             in
             let s0 = { gs_defs = encs; gs_ng = (add (add n0 k) n0); gs_ctx =
               c0 }
             in
             obind (cg_strata fuel s0 p.strata) (fun s1 ->
               obind
                 (cgc_next s1.gs_ctx p.next_rules
                   (combine states (combine (seq n0 k) sins)) s1 [])
                 (fun s2n ->
                 let (s2, nexts) = s2n in
                 obind
                   (all_some0
                     (map (fun r0 ->
                       match tabof s2.gs_ctx r0 with
                       | Some t0 ->
                         (match lookup tys r0 with
                          | Some ts -> Some (t0, ts)
                          | None -> None)
                       | None -> None) outs))
                   (fun outt ->
                   let step0 = { gp_defs = s2.gs_defs; gp_main = (XTup
                     (app (map (fun tt -> dec_table (fst tt) (snd tt)) outt)
                       (app (map (fun x -> fst (snd x)) nexts)
                         (app (map (fun x -> snd (snd x)) nexts)
                           (map (fun x -> XGlob (fst x)) nexts))))) }
                   in
                   let load = { gp_defs =
                     (map (fun jt -> XPrim (PArr,
                       ((enc_rows (fst jt) (snd jt)) :: [])))
                       (combine (seq 0 k) stys));
                     gp_main = (XTup (map (fun x -> XGlob x) (seq k k))) }
                   in
                   let dump = { gp_defs = []; gp_main = (XTup
                     (map (fun jt -> dec_table (fst jt) (snd jt))
                       (combine (seq 0 k) stys))) }
                   in
                   Some { gk_step = step0; gk_load = load; gk_dump = dump;
                   gk_rels = r; gk_outs = outs; gk_states = states }))))))

(** val raw_rows : value list list -> gv **)

let raw_rows rows0 =
  GL0 (map (fun vs -> GL0 (map (fun x -> GRaw x) vs)) rows0)

type ctabs = gv list

(** val ir_step_ref :
    gprog -> value list list list -> ctabs -> (value list list list * ctabs)
    option **)

let ir_step_ref p ins2 tabs =
  match run_prog p (app (map raw_rows ins2) tabs) with
  | Some g ->
    (match g with
     | GT1 res0 ->
       let nr = sub (length res0) (length tabs) in
       (match all_some0 (map unrows (firstn nr res0)) with
        | Some rows0 -> Some (rows0, (skipn nr res0))
        | None -> None)
     | _ -> None)
  | None -> None

(** val ir_load_ref : gprog -> value list list list -> ctabs option **)

let ir_load_ref p ins2 =
  match run_prog p (map raw_rows ins2) with
  | Some g -> (match g with
               | GT1 tabs -> Some tabs
               | _ -> None)
  | None -> None

(** val ir_dump_ref : gprog -> ctabs -> value list list list option **)

let ir_dump_ref p tabs =
  match run_prog p tabs with
  | Some g ->
    (match g with
     | GT1 res0 -> all_some0 (map unrows res0)
     | _ -> None)
  | None -> None

(** val ir_step :
    gprog -> value list list list -> ctabs -> (value list list list * ctabs)
    option **)

let ir_step = (fun p ins tabs -> Obj.obj (Gir_hook.step (Obj.repr p) (Obj.repr ins) (Obj.magic tabs) (fun () -> Obj.repr (ir_step_ref p ins tabs))))

(** val ir_load : gprog -> value list list list -> ctabs option **)

let ir_load = (fun p ins -> Obj.obj (Gir_hook.load (Obj.repr p) (Obj.repr ins) (fun () -> Obj.repr (ir_load_ref p ins))))

(** val ir_dump : gprog -> ctabs -> value list list list option **)

let ir_dump = (fun p tabs -> Obj.obj (Gir_hook.dump (Obj.repr p) (Obj.magic tabs) (fun () -> Obj.repr (ir_dump_ref p tabs))))

(** val genc_load : gcodec -> db -> ctabs option **)

let genc_load g s =
  ir_load g.gk_load (split_rels g.gk_states s)

(** val genc_dump : gcodec -> ctabs -> db option **)

let genc_dump g tabs =
  option_map (facts_of g.gk_states) (ir_dump g.gk_dump tabs)

(** val genc_tick :
    gcodec -> ctabs -> db -> (((ctabs * db) * db) * db) option **)

let genc_tick g tabs inputs =
  match ir_step g.gk_step (split_rels g.gk_rels (norm inputs)) tabs with
  | Some p ->
    let (rows0, tabs') = p in
    let no = length g.gk_outs in
    let k = length g.gk_states in
    Some (((tabs', (facts_of g.gk_states (firstn k (skipn no rows0)))),
    (facts_of g.gk_states (skipn (add no k) rows0))),
    (facts_of g.gk_outs (firstn no rows0)))
  | None -> None

(** val rbsearch : int -> ty list -> ge **)

let rbsearch t0 ts =
  XPrim ((PRBsearch ts), ((XGlob t0) :: ((XVar 0) :: [])))

(** val mem_row : int -> ty list -> ge **)

let mem_row t0 ts =
  XLet0 ((rbsearch t0 ts), (XIf0 ((XPrim ((PBin OLt), ((XVar 0) :: ((XPrim
    (PLen, ((XGlob t0) :: []))) :: [])))), (XPrim ((PBin OEq), ((XPrim
    ((PRowCmp ts), ((XPrim (PGet, ((XGlob t0) :: ((XVar
    0) :: [])))) :: ((XVar (Stdlib.Int.succ 0)) :: [])))) :: ((XConst (GI
    Big_int_Z.zero_big_int)) :: [])))), (XConst (GB false)))))

(** val not_in : int -> ty list -> ge -> ge **)

let not_in t0 ts l0 =
  XFoldR (l0, XNil, (XIf0 ((mem_row t0 ts), (XVar (Stdlib.Int.succ 0)),
    (XCons ((XVar 0), (XVar (Stdlib.Int.succ 0)))))))

(** val cgh_next :
    cctx -> rule list -> (rel * (int * int)) list -> gstate ->
    (ge * (ge * ge)) list -> (gstate * (ge * (ge * ge)) list) option **)

let rec cgh_next c rs hs s acc =
  match hs with
  | [] -> Some (s, acc)
  | p :: hs' ->
    let (h, p0) = p in
    let (c0, i) = p0 in
    obind (tyof c h) (fun ts ->
      let rh = rules_of0 rs h in
      if existsb (copy_n (length ts)) rh
      then obind
             (cg_merge (fun _ -> c) ts
               (filter (fun r -> negb (copy_n (length ts) r)) rh) XNil)
             (fun da ->
             let gI = s.gs_ng in
             let s1 =
               add_def s
                 (not_in c0 ts (XPrim ((PMergeRows ts),
                   ((enc_rows i ts) :: (da :: [])))))
             in
             cgh_next c rs hs' s1
               (app acc (((XPrim ((PInsRows ts), ((XGlob c0) :: ((XGlob
                 gI) :: [])))), ((dec_rows (XGlob gI) ts), XNil)) :: [])))
      else obind (cg_head c rs h XNil) (fun d ->
             let gN = s.gs_ng in
             cgh_next c rs hs' (add_def s d)
               (app acc (((XGlob gN),
                 ((dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList,
                    ((XGlob gN) :: []))) :: ((XPrim (PToList, ((XGlob
                    c0) :: []))) :: [])))) ts),
                 (dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList, ((XGlob
                   c0) :: []))) :: ((XPrim (PToList, ((XGlob
                   gN) :: []))) :: [])))) ts))) :: []))))

(** val genh : int -> prog -> gcodec option **)

let genh fuel p =
  let d = p.decls in
  let r = rsort (map (fun r -> r.rname) d) in
  if negb ((&&) ((&&) (wf_prog p) (rstrict r)) (Nat.ltb 0 fuel))
  then None
  else let n0 = length r in
       obind
         (all_some0
           (map (fun r0 -> option_map (fun ts -> (r0, ts)) (cols d r0)) r))
         (fun tys ->
         let outs =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | Output -> true
                           | _ -> false)
             | None -> false) r
         in
         let states =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | State -> true
                           | _ -> false)
             | None -> false) r
         in
         let k = length states in
         obind (all_some0 (map (lookup tys) states)) (fun stys ->
           let cidx = combine states (seq n0 k) in
           let ridx = combine r (seq 0 n0) in
           obind (all_some0 (map (lookup ridx) states)) (fun sins ->
             let c0 = { cc_tab = (combine r (seq (add n0 k) n0)); cc_ty =
               tys }
             in
             let encs =
               map (fun ir ->
                 match lookup tys (fst ir) with
                 | Some ts ->
                   (match lookup cidx (fst ir) with
                    | Some c ->
                      XMatchL ((XGlob (snd ir)), (XGlob c), (XPrim (PArr,
                        ((XPrim ((PMergeRows ts), ((XPrim (PToList, ((XGlob
                        c) :: []))) :: ((enc_rows (snd ir) ts) :: [])))) :: []))))
                    | None -> XPrim (PArr, ((enc_rows (snd ir) ts) :: [])))
                 | None -> XBail) ridx
             in
             let s0 = { gs_defs = encs; gs_ng = (add (add n0 k) n0); gs_ctx =
               c0 }
             in
             obind (cg_strata fuel s0 p.strata) (fun s1 ->
               obind
                 (cgh_next s1.gs_ctx p.next_rules
                   (combine states (combine (seq n0 k) sins)) s1 [])
                 (fun s2n ->
                 let (s2, nexts) = s2n in
                 obind
                   (all_some0
                     (map (fun r0 ->
                       match tabof s2.gs_ctx r0 with
                       | Some t0 ->
                         (match lookup tys r0 with
                          | Some ts -> Some (t0, ts)
                          | None -> None)
                       | None -> None) outs))
                   (fun outt ->
                   let step0 = { gp_defs = s2.gs_defs; gp_main = (XTup
                     (app (map (fun tt -> dec_table (fst tt) (snd tt)) outt)
                       (app (map (fun x -> fst (snd x)) nexts)
                         (app (map (fun x -> snd (snd x)) nexts)
                           (map fst nexts))))) }
                   in
                   let load = { gp_defs =
                     (map (fun jt -> XPrim (PArr,
                       ((enc_rows (fst jt) (snd jt)) :: [])))
                       (combine (seq 0 k) stys));
                     gp_main = (XTup (map (fun x -> XGlob x) (seq k k))) }
                   in
                   let dump = { gp_defs = []; gp_main = (XTup
                     (map (fun jt -> dec_table (fst jt) (snd jt))
                       (combine (seq 0 k) stys))) }
                   in
                   Some { gk_step = step0; gk_load = load; gk_dump = dump;
                   gk_rels = r; gk_outs = outs; gk_states = states }))))))

(** val refree : gv -> bool **)

let rec refree g =
  let es =
    let rec es = function
    | [] -> true
    | x :: r -> (&&) (refree x) (es r)
    in es
  in
  (match g with
   | GT1 l0 -> es l0
   | GInl a -> refree a
   | GInr a -> refree a
   | GL0 l0 -> es l0
   | GA0 l0 -> es l0
   | GRef (_, _) -> false
   | _ -> true)

(** val refree_ge : ge -> bool **)

let rec refree_ge e =
  let es =
    let rec es = function
    | [] -> true
    | x :: r -> (&&) (refree_ge x) (es r)
    in es
  in
  (match e with
   | XConst c -> refree c
   | XLet0 (a, b) -> (&&) (refree_ge a) (refree_ge b)
   | XWith (l0, b) -> (&&) (es l0) (refree_ge b)
   | XIf0 (a, b, c) -> (&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c)
   | XTup l0 -> es l0
   | XProj (_, _, a) -> refree_ge a
   | XInl a -> refree_ge a
   | XInr a -> refree_ge a
   | XCase (a, b, c) -> (&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c)
   | XCons (a, b) -> (&&) (refree_ge a) (refree_ge b)
   | XFoldR (a, b, c) -> (&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c)
   | XRange (a, b, c, d) ->
     (&&) ((&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c))
       (refree_ge d)
   | XWhile (a, b, c, d) ->
     (&&) ((&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c))
       (refree_ge d)
   | XGLet (a, b) -> (&&) (refree_ge a) (refree_ge b)
   | XMatchL (a, b, c) ->
     (&&) ((&&) (refree_ge a) (refree_ge b)) (refree_ge c)
   | XPrim (_, l0) -> es l0
   | _ -> true)

(** val refree_prog : gprog -> bool **)

let refree_prog p =
  (&&) (forallb refree_ge p.gp_defs) (refree_ge p.gp_main)

(** val tab_ok : int -> int -> int -> ge list -> ge -> bool **)

let tab_ok nr nin j ds = function
| XGlob g ->
  (&&) ((<=) nin g)
    (match nth_error ds (sub g nin) with
     | Some g0 ->
       (match g0 with
        | XPrim (p, es) ->
          (match p with
           | PArr ->
             (match es with
              | [] -> false
              | _ :: l0 -> (match l0 with
                            | [] -> true
                            | _ :: _ -> false))
           | _ -> false)
        | _ -> false)
     | None -> false)
| XPrim (p, es) ->
  (match p with
   | PInsRows _ ->
     (match es with
      | [] -> false
      | g :: l0 ->
        (match g with
         | XGlob c ->
           (match l0 with
            | [] -> false
            | g0 :: l1 ->
              (match g0 with
               | XGlob _ ->
                 (match l1 with
                  | [] -> (=) c (add nr j)
                  | _ :: _ -> false)
               | _ -> false))
         | _ -> false))
   | _ -> false)
| _ -> false

(** val frame_ok : gprog -> int -> int -> bool **)

let frame_ok p nr k =
  match p.gp_main with
  | XTup es ->
    (&&) ((<=) k (length es))
      (forallb (fun je -> tab_ok nr (add nr k) (fst je) p.gp_defs (snd je))
        (combine (seq 0 k) (skipn (sub (length es) k) es)))
  | _ -> false

(** val genh_checked : int -> prog -> gcodec option **)

let genh_checked fuel p =
  match genh fuel p with
  | Some g ->
    if (&&) (refree_prog g.gk_step)
         (frame_ok g.gk_step (length g.gk_rels) (length g.gk_states))
    then Some g
    else None
  | None -> None

(** val states_of : prog -> rel list **)

let states_of p =
  filter (fun r ->
    match grole_of p.decls r with
    | Some r0 -> (match r0 with
                  | State -> true
                  | _ -> false)
    | None -> false) (rsort (map (fun r -> r.rname) p.decls))

(** val glets : ge list -> ge -> ge **)

let rec glets ds b =
  match ds with
  | [] -> b
  | d :: ds' -> XGLet (d, (glets ds' b))

(** val gtrue : ge **)

let gtrue =
  XConst (GB true)

(** val gfalse : ge **)

let gfalse =
  XConst (GB false)

(** val gor : ge -> ge -> ge **)

let gor a b =
  XIf0 (a, gtrue, b)

(** val nonempty_in : int -> ge **)

let nonempty_in i =
  XMatchL ((XGlob i), gfalse, gtrue)

(** val flag_of : (rel * int) list -> rel -> ge **)

let flag_of f x =
  match lookup f x with
  | Some f0 -> XGlob f0
  | None -> gtrue

(** val any_flag : (rel * int) list -> rel list -> ge **)

let any_flag f xs =
  fold_right (fun x acc -> gor (flag_of f x) acc) gfalse xs

(** val stratum_rels : rule list -> rel list **)

let stratum_rels rs =
  dedup_rels (app (flat_map (fun r -> body_rels r.body) rs) (heads rs))

(** val head_tup : cctx -> rel list -> ge option **)

let head_tup c hs =
  obind (all_some0 (map (tabof c) hs)) (fun ts -> Some (XTup
    (map (fun x -> XGlob x) ts)))

type mstate = { ms_g : gstate; ms_flags : (rel * int) list;
                ms_cache : (rel * int) list; ms_valid : int }

(** val head_flag : int -> int -> int -> ty list -> ge **)

let head_flag gvalid t0 c ts =
  XIf0 ((XGlob gvalid), (XIf0 ((XPrim ((PTabEq ts), ((XGlob t0) :: ((XGlob
    c) :: [])))), gfalse, gtrue)), gtrue)

(** val proj_defs : int -> int -> ge list **)

let proj_defs n0 g =
  map (fun j -> XProj (n0, j, (XGlob g))) (seq 0 n0)

(** val skip_stratum : int -> mstate -> rule list -> mstate option **)

let skip_stratum fuel ms rs =
  let s = ms.ms_g in
  let hs = dedup_rels (map (fun r -> r.head) rs) in
  let nh = length hs in
  let gd = s.gs_ng in
  let s1 =
    add_def s (XIf0 ((XGlob ms.ms_valid),
      (any_flag ms.ms_flags (stratum_rels rs)), gtrue))
  in
  obind (cg_stratum fuel s1 rs) (fun s2 ->
    obind (head_tup s2.gs_ctx hs) (fun run ->
      obind (all_some0 (map (lookup ms.ms_cache) hs)) (fun cs ->
        obind (all_some0 (map (tyof s.gs_ctx) hs)) (fun tss ->
          let ds = skipn (length s1.gs_defs) s2.gs_defs in
          let gb = s1.gs_ng in
          let s3 =
            add_def s1 (XIf0 ((XGlob gd), (glets ds run), (XTup
              (map (fun x -> XGlob x) cs))))
          in
          let gh = s3.gs_ng in
          let s4 = { gs_defs = (app s3.gs_defs (proj_defs nh gb)); gs_ng =
            (add gh nh); gs_ctx =
            (fold_left (fun c hj -> set_tab c (fst hj) (snd hj))
              (combine hs (seq gh nh)) s3.gs_ctx) }
          in
          let gf0 = s4.gs_ng in
          let fl =
            map (fun j ->
              head_flag ms.ms_valid (add gh j) (nth j cs 0) (nth j tss []))
              (seq 0 nh)
          in
          let s5 = { gs_defs = (app s4.gs_defs fl); gs_ng = (add gf0 nh);
            gs_ctx = s4.gs_ctx }
          in
          Some { ms_g = s5; ms_flags =
          (app (combine hs (seq gf0 nh)) ms.ms_flags); ms_cache =
          ms.ms_cache; ms_valid = ms.ms_valid }))))

(** val skip_strata : int -> mstate -> rule list list -> mstate option **)

let rec skip_strata fuel ms = function
| [] -> Some ms
| rs :: ss' ->
  obind (skip_stratum fuel ms rs) (fun ms' -> skip_strata fuel ms' ss')

(** val skip_heads : prog -> rel list **)

let skip_heads p =
  flat_map (fun rs -> dedup_rels (map (fun r -> r.head) rs)) p.strata

(** val next_reads : rule list -> rel -> rel list **)

let next_reads rs h =
  dedup_rels (flat_map (fun r -> body_rels r.body) (rules_of0 rs h))

(** val keep_rules : rule list -> rel -> rule list **)

let keep_rules rs h =
  filter (fun r -> match keep_of r with
                   | Some _ -> true
                   | None -> false)
    (rules_of0 rs h)

(** val anti_ok : rel -> int -> (string list * literal list) list -> bool **)

let anti_ok h n0 ks =
  (&&) (match ks with
        | [] -> false
        | _ :: _ -> true)
    (forallb (fun k ->
      (&&) ((=) (length (fst k)) n0)
        (forallb (fun l0 ->
          match l0 with
          | LPos (y, _) ->
            negb ((fun (a : string) b -> a == b || String.equal a b) y h)
          | LNeg (y, _) ->
            negb ((fun (a : string) b -> a == b || String.equal a b) y h)
          | _ -> true) (snd k)))
      ks)

(** val cgk_one :
    cctx -> rule list -> rel -> int -> int -> gstate ->
    (gstate * (int * (ge * ge)) list) option **)

let cgk_one c rs h c0 i s =
  let np = nplan_of rs h in
  (match np.np_mode with
   | KAnti cs ->
     (match tyof c h with
      | Some ts ->
        if anti_ok h (length ts) np.np_keeps
        then obind (tabof c h) (fun t0 ->
               obind (cg_merge (fun _ -> c) ts np.np_gens XNil) (fun eG ->
                 obind (cg_merge (fun _ -> c) ts cs XNil) (fun eC0 ->
                   obind
                     (cg_merge (fun _ ->
                       set_tab c h (Stdlib.Int.succ (Stdlib.Int.succ s.gs_ng)))
                       ts (keep_rules rs h) XNil)
                     (fun eK ->
                     let gG = s.gs_ng in
                     let gC = Stdlib.Int.succ gG in
                     let gK = Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ gG))
                     in
                     let gR = Stdlib.Int.succ gK in
                     let gA = Stdlib.Int.succ gR in
                     let gN = Stdlib.Int.succ gA in
                     let full = XPrim (PArr, ((XPrim ((PMergeRows ts),
                       ((XPrim ((PMinusRows ts), ((XPrim (PToList, ((XGlob
                       t0) :: []))) :: ((XGlob gR) :: [])))) :: ((XGlob
                       gG) :: [])))) :: []))
                     in
                     let ds = eG :: (eC0 :: ((XPrim (PArr, ((XGlob
                       gC) :: []))) :: (eK :: ((XPrim ((PMinusRows ts),
                       ((XPrim ((PMinusRows ts), ((XGlob gC) :: ((XGlob
                       gK) :: [])))) :: ((XGlob
                       gG) :: [])))) :: ((not_in t0 ts (XGlob gG)) :: ((XMatchL
                       ((XGlob gR), (XMatchL ((XGlob gA), (XGlob t0), full)),
                       full)) :: []))))))
                     in
                     let fa =
                       dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList,
                         ((XGlob gN) :: []))) :: ((XPrim (PToList, ((XGlob
                         c0) :: []))) :: [])))) ts
                     in
                     let fd =
                       dec_rows (XPrim ((PMinusRows ts), ((XPrim (PToList,
                         ((XGlob c0) :: []))) :: ((XPrim (PToList, ((XGlob
                         gN) :: []))) :: [])))) ts
                     in
                     Some ({ gs_defs = (app s.gs_defs ds); gs_ng =
                     (add s.gs_ng (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                       (Stdlib.Int.succ (Stdlib.Int.succ 0))))))));
                     gs_ctx = s.gs_ctx }, ((gN, ((XMatchL ((XGlob i),
                     (dec_rows (XGlob gA) ts), fa)), (XMatchL ((XGlob i),
                     (dec_rows (XGlob gR) ts), fd)))) :: []))))))
        else cgc_next c rs ((h, (c0, i)) :: []) s []
      | None -> cgc_next c rs ((h, (c0, i)) :: []) s [])
   | _ -> cgc_next c rs ((h, (c0, i)) :: []) s [])

(** val skip_next :
    cctx -> int -> (rel * int) list -> rule list -> (rel * (int * int)) list
    -> gstate -> ((int * int) * int) list -> (gstate * ((int * int) * int)
    list) option **)

let rec skip_next c gvalid f rs hs s acc =
  match hs with
  | [] -> Some (s, acc)
  | p :: hs' ->
    let (h, p0) = p in
    let (c0, i) = p0 in
    let gd = s.gs_ng in
    let s1 =
      add_def s (XIf0 ((XGlob gvalid), (any_flag f (next_reads rs h)), gtrue))
    in
    obind (cgk_one c rs h c0 i s1) (fun r ->
      let (s2, l0) = r in
      (match l0 with
       | [] -> None
       | p1 :: l1 ->
         let (gN, p2) = p1 in
         let (ad, dl) = p2 in
         (match l1 with
          | [] ->
            let ds = skipn (length s1.gs_defs) s2.gs_defs in
            let gb = s1.gs_ng in
            let s3 =
              add_def s1 (XIf0 ((XGlob gd),
                (glets ds (XTup ((XGlob gN) :: (ad :: (dl :: []))))), (XTup
                ((XGlob c0) :: (XNil :: (XNil :: []))))))
            in
            let s4 = { gs_defs =
              (app s3.gs_defs
                (proj_defs (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
                  0))) gb));
              gs_ng =
              (add s3.gs_ng (Stdlib.Int.succ (Stdlib.Int.succ
                (Stdlib.Int.succ 0))));
              gs_ctx = s3.gs_ctx }
            in
            skip_next c gvalid f rs hs' s4
              (app acc (((s3.gs_ng, (Stdlib.Int.succ s3.gs_ng)),
                (Stdlib.Int.succ (Stdlib.Int.succ s3.gs_ng))) :: []))
          | _ :: _ -> None)))

(** val genm : int -> prog -> gcodec option **)

let genm fuel p =
  let d = p.decls in
  let r = rsort (map (fun r -> r.rname) d) in
  if negb
       ((&&) ((&&) ((&&) (wf_prog p) (rstrict r)) (Nat.ltb 0 fuel))
         (strata_sep p.strata []))
  then None
  else let n0 = length r in
       obind
         (all_some0
           (map (fun r0 -> option_map (fun ts -> (r0, ts)) (cols d r0)) r))
         (fun tys ->
         let outs =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | Output -> true
                           | _ -> false)
             | None -> false) r
         in
         let states =
           filter (fun r0 ->
             match grole_of d r0 with
             | Some r1 -> (match r1 with
                           | State -> true
                           | _ -> false)
             | None -> false) r
         in
         let k = length states in
         let h = skip_heads p in
         let m = length h in
         let nc = add (add (add k m) n0) (Stdlib.Int.succ 0) in
         obind (all_some0 (map (lookup tys) states)) (fun stys ->
           let cidx = combine states (seq n0 k) in
           let ridx = combine r (seq 0 n0) in
           obind (all_some0 (map (lookup ridx) states)) (fun sins ->
             let gvalid = add (add (add n0 k) m) n0 in
             let encs =
               map (fun ir ->
                 match lookup tys (fst ir) with
                 | Some ts ->
                   (match lookup cidx (fst ir) with
                    | Some c ->
                      XMatchL ((XGlob (snd ir)), (XGlob c), (XPrim (PArr,
                        ((XPrim ((PMergeRows ts), ((XPrim (PToList, ((XGlob
                        c) :: []))) :: ((enc_rows (snd ir) ts) :: [])))) :: []))))
                    | None -> XPrim (PArr, ((enc_rows (snd ir) ts) :: [])))
                 | None -> XBail) ridx
             in
             let bflags =
               map (fun q -> XIf0 ((XGlob gvalid),
                 (gor (XGlob (add (add (add n0 k) m) q)) (nonempty_in q)),
                 gtrue)) (seq 0 n0)
             in
             let c0 = { cc_tab = (combine r (seq (add n0 nc) n0)); cc_ty =
               tys }
             in
             let s0 = { gs_defs = (app encs bflags); gs_ng =
               (add (add (add n0 nc) n0) n0); gs_ctx = c0 }
             in
             let ms0 = { ms_g = s0; ms_flags =
               (combine r (seq (add (add n0 nc) n0) n0)); ms_cache =
               (combine h (seq (add n0 k) m)); ms_valid = gvalid }
             in
             obind (skip_strata fuel ms0 p.strata) (fun ms1 ->
               let s1 = ms1.ms_g in
               obind
                 (skip_next s1.gs_ctx gvalid ms1.ms_flags p.next_rules
                   (combine states (combine (seq n0 k) sins)) s1 [])
                 (fun s2n ->
                 let (s2, nexts) = s2n in
                 obind
                   (all_some0
                     (map (fun r0 ->
                       match tabof s2.gs_ctx r0 with
                       | Some t0 ->
                         (match lookup tys r0 with
                          | Some ts -> Some (t0, ts)
                          | None -> None)
                       | None -> None) outs))
                   (fun outt ->
                   obind (all_some0 (map (tabof s2.gs_ctx) h)) (fun hT ->
                     let sidx = combine states nexts in
                     let oflags =
                       map (fun ir ->
                         match lookup sidx (fst ir) with
                         | Some p0 ->
                           let (p1, gl) = p0 in
                           let (_, ga) = p1 in
                           gor (nonempty_in (snd ir))
                             (gor (XMatchL ((XGlob ga), gfalse, gtrue))
                               (XMatchL ((XGlob gl), gfalse, gtrue)))
                         | None -> nonempty_in (snd ir)) ridx
                     in
                     let step0 = { gp_defs = s2.gs_defs; gp_main = (XTup
                       (app
                         (map (fun tt -> dec_table (fst tt) (snd tt)) outt)
                         (app (map (fun x -> XGlob (snd (fst x))) nexts)
                           (app (map (fun x -> XGlob (snd x)) nexts)
                             (app (map (fun x -> XGlob (fst (fst x))) nexts)
                               (app (map (fun x -> XGlob x) hT)
                                 (app oflags (gtrue :: [])))))))) }
                     in
                     let load = { gp_defs =
                       (map (fun jt -> XPrim (PArr,
                         ((enc_rows (fst jt) (snd jt)) :: [])))
                         (combine (seq 0 k) stys));
                       gp_main = (XTup
                       (app (map (fun x -> XGlob x) (seq k k))
                         (app (map (fun _ -> XPrim (PArr, (XNil :: []))) h)
                           (app (map (fun _ -> gtrue) r) (gfalse :: []))))) }
                     in
                     let dump = { gp_defs = []; gp_main = (XTup
                       (map (fun jt -> dec_table (fst jt) (snd jt))
                         (combine (seq 0 k) stys))) }
                     in
                     Some { gk_step = step0; gk_load = load; gk_dump = dump;
                     gk_rels = r; gk_outs = outs; gk_states = states })))))))

(** val erase : gv -> gv **)

let rec erase g =
  let es = let rec es = function
           | [] -> []
           | x :: r -> (erase x) :: (es r)
           in es
  in
  (match g with
   | GT1 l0 -> GT1 (es l0)
   | GInl a -> GInl (erase a)
   | GInr a -> GInr (erase a)
   | GL0 l0 -> GL0 (es l0)
   | GA0 l0 -> GA0 (es l0)
   | GRef (_, l0) -> GA0 (es l0)
   | _ -> g)

(** val tagged : gv list list -> gv list **)

let tagged rows0 =
  map (fun jl -> GRef ((fst jl), (snd jl)))
    (combine (seq 0 (length rows0)) rows0)

(** val ist_after : ist -> db -> db -> ist **)

let ist_after i adds dels =
  { ist_cplan = i.ist_cplan; ist_icp = i.ist_icp; ist_fuel = i.ist_fuel;
    ist_wf = i.ist_wf; ist_db = (apply_delta i.ist_db adds dels); ist_c =
    (CIx (ix_next i adds dels)) }

(** val cst_after : cst -> db -> db -> cst **)

let cst_after c adds dels =
  let i' = ist_after c.cs_ist adds dels in
  { cs_ist = i'; cs_viewers = c.cs_viewers; cs_vs =
  (tick_views c i' adds dels); cs_keys = c.cs_keys; cs_kok =
  (tick_kok c i' adds) }

type gkind =
| KC
| KH
| KM

(** val gmode : int -> prog -> gkind -> (gcodec * gkind) option **)

let gmode fuel p = function
| KC -> option_map (fun g -> (g, KC)) (genc fuel p)
| KH -> option_map (fun g -> (g, KH)) (genh_checked fuel p)
| KM -> option_map (fun g -> (g, KM)) (genm fuel p)

type gst = { gs_c : cst; gs_mode : (gcodec * gkind) option;
             gs_tabs : ctabs option }

type gstep0 = { gp_old : gst; gp_new : gst; gp_step : cstep }

(** val gst_new :
    int -> prog -> rel list -> key0 list -> db -> gkind option -> gst **)

let gst_new fuel p viewers keys0 s mode =
  { gs_c = (cst_new fuel p viewers keys0 s); gs_mode =
    (match mode with
     | Some kd -> gmode fuel p kd
     | None -> None);
    gs_tabs = None }

(** val gst_set : gst -> db -> gstep0 **)

let gst_set c s =
  let sp = cst_set c.gs_c s in
  { gp_old = c; gp_new = { gs_c = sp.sp_new; gs_mode = c.gs_mode; gs_tabs =
  None }; gp_step = sp }

(** val loadable : prog -> db -> bool **)

let loadable p s =
  let st = states_of p in
  (&&) (sorted_b s)
    (forallb (fun f ->
      existsb ((fun (a : string) b -> a == b || String.equal a b) (fst f)) st)
      s)

(** val gst_tabs : gst -> gcodec -> bool -> ctabs option **)

let gst_tabs c g own =
  match if own then c.gs_tabs else None with
  | Some t0 -> Some t0
  | None ->
    if loadable (cst_prog c.gs_c) (cst_db c.gs_c)
    then genc_load g (cst_db c.gs_c)
    else None

(** val retag_ref : ctabs -> ctabs **)

let retag_ref t0 =
  tagged (map (fun x -> match erase x with
                        | GA0 l0 -> l0
                        | _ -> []) t0)

(** val retag : ctabs -> ctabs **)

let retag = (fun t -> if Gir_hook.carried (Obj.magic t) = Gir_hook.Native_tabs then t else retag_ref t)

(** val pre : gkind -> ctabs -> ctabs **)

let pre kd t0 =
  match kd with
  | KH -> retag t0
  | _ -> t0

(** val gst_tick : gst -> bool -> db -> (gstep0 * db) option **)

let gst_tick c own inputs =
  let fallback = fun _ ->
    match cst_tick c.gs_c inputs with
    | Some p ->
      let (sp, outs) = p in
      Some ({ gp_old = c; gp_new = { gs_c = sp.sp_new; gs_mode = c.gs_mode;
      gs_tabs = None }; gp_step = sp }, outs)
    | None -> None
  in
  (match c.gs_mode with
   | Some p ->
     let (g, kd) = p in
     (match gst_tabs c g own with
      | Some t0 ->
        (match genc_tick g (pre kd t0) inputs with
         | Some p0 ->
           let (p1, outs) = p0 in
           let (p2, dels) = p1 in
           let (t', adds) = p2 in
           let c' = cst_after c.gs_c adds dels in
           Some ({ gp_old = c; gp_new = { gs_c = c'; gs_mode = c.gs_mode;
           gs_tabs = (Some t') }; gp_step = { sp_old = c.gs_c; sp_new = c';
           sp_adds = adds; sp_dels = dels } }, outs)
         | None -> fallback ())
      | None -> fallback ())
   | None -> fallback ())
