
type __ = Obj.t

val implb : bool -> bool -> bool

val negb : bool -> bool

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

type compareSpecT =
| CompEqT
| CompLtT
| CompGtT

val compareSpec2Type : comparison -> compareSpecT

type 'a compSpecT = compareSpecT

val compSpec2Type : 'a1 -> 'a1 -> comparison -> 'a1 compSpecT

val pred : int -> int

val add : int -> int -> int

val mul : int -> int -> int

val sub : int -> int -> int

val divmod : int -> int -> int -> int -> int * int

val div : int -> int -> int

val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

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

module OT_to_Full :
 functor (O:OrderedType') ->
 sig
  type t = O.t

  val compare : t -> t -> comparison

  val eq_dec : t -> t -> bool
 end

module type TotalLeBool' =
 sig
  type t

  val leb : t -> t -> bool
 end

module MakeOrderTac :
 functor (O:EqLtLe) ->
 functor (P:sig
 end) ->
 sig
 end

module OT_to_OrderTac :
 functor (OT:OrderedType) ->
 sig
  module OTF :
   sig
    type t = OT.t

    val compare : t -> t -> comparison

    val eq_dec : t -> t -> bool
   end

  module TO :
   sig
    type t = OTF.t

    val compare : t -> t -> comparison

    val eq_dec : t -> t -> bool
   end
 end

module OrderedTypeFacts :
 functor (O:OrderedType') ->
 sig
  module OrderTac :
   sig
    module OTF :
     sig
      type t = O.t

      val compare : t -> t -> comparison

      val eq_dec : t -> t -> bool
     end

    module TO :
     sig
      type t = OTF.t

      val compare : t -> t -> comparison

      val eq_dec : t -> t -> bool
     end
   end

  val eq_dec : O.t -> O.t -> bool

  val lt_dec : O.t -> O.t -> bool

  val eqb : O.t -> O.t -> bool
 end

module Nat :
 sig
  val sub : int -> int -> int

  val ltb : int -> int -> bool

  val compare : int -> int -> comparison

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int

  val div2 : int -> int
 end

module Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1

  val compare_cont :
    comparison -> Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1

  val to_nat : Big_int_Z.big_int -> int

  val of_succ_nat : int -> Big_int_Z.big_int
 end

module Coq_Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module N :
 sig
  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_nat : Big_int_Z.big_int -> int

  val of_nat : int -> Big_int_Z.big_int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val firstn : int -> 'a1 list -> 'a1 list

val skipn : int -> 'a1 list -> 'a1 list

val hd : 'a1 -> 'a1 list -> 'a1

val tl : 'a1 list -> 'a1 list

val in_dec : ('a1 -> 'a1 -> bool) -> 'a1 -> 'a1 list -> bool

val nth_error : 'a1 list -> int -> 'a1 option

val last : 'a1 list -> 'a1 -> 'a1

val rev : 'a1 list -> 'a1 list

val rev_append : 'a1 list -> 'a1 list -> 'a1 list

val concat : 'a1 list list -> 'a1 list

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

module Z :
 sig
  val double : Big_int_Z.big_int -> Big_int_Z.big_int

  val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pos_sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val opp : Big_int_Z.big_int -> Big_int_Z.big_int

  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pow_pos : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pow : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val max : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val min : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_nat : Big_int_Z.big_int -> int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val geb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val gtb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val to_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val zero : char

val one : char

val shift : bool -> char -> char

val ascii_of_pos : Big_int_Z.big_int -> char

val ascii_of_N : Big_int_Z.big_int -> char

val ascii_of_nat : int -> char

val n_of_digits : bool list -> Big_int_Z.big_int

val n_of_ascii : char -> Big_int_Z.big_int

val nat_of_ascii : char -> int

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

val ty_eq_dec : ty -> ty -> bool

val value_eq_dec : value -> value -> bool

val ty_eqb : ty -> ty -> bool

val value_eqb : value -> value -> bool

val check_value : value -> ty -> bool

val check_values : value list -> ty list -> bool

val lookup : (string * 'a1) list -> string -> 'a1 option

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

module Coq_OrderedTypeFacts :
 functor (O:Coq_OrderedType) ->
 sig
  module TO :
   sig
    type t = O.t
   end

  module IsTO :
   sig
   end

  module OrderTac :
   sig
   end

  val eq_dec : O.t -> O.t -> bool

  val lt_dec : O.t -> O.t -> bool

  val eqb : O.t -> O.t -> bool
 end

module KeyOrderedType :
 functor (O:Coq_OrderedType) ->
 sig
  module MO :
   sig
    module TO :
     sig
      type t = O.t
     end

    module IsTO :
     sig
     end

    module OrderTac :
     sig
     end

    val eq_dec : O.t -> O.t -> bool

    val lt_dec : O.t -> O.t -> bool

    val eqb : O.t -> O.t -> bool
   end
 end

module MakeListOrdering :
 functor (O:OrderedType) ->
 sig
  module MO :
   sig
    module OrderTac :
     sig
      module OTF :
       sig
        type t = O.t

        val compare : t -> t -> comparison

        val eq_dec : t -> t -> bool
       end

      module TO :
       sig
        type t = OTF.t

        val compare : t -> t -> comparison

        val eq_dec : t -> t -> bool
       end
     end

    val eq_dec : O.t -> O.t -> bool

    val lt_dec : O.t -> O.t -> bool

    val eqb : O.t -> O.t -> bool
   end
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

module Z_as_Int :
 sig
  type t = Big_int_Z.big_int

  val _0 : Big_int_Z.big_int

  val _1 : Big_int_Z.big_int

  val _2 : Big_int_Z.big_int

  val _3 : Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val opp : Big_int_Z.big_int -> Big_int_Z.big_int

  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val max : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val gt_le_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ge_lt_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val i2z : t -> Big_int_Z.big_int
 end

type color =
| Red
| Black

module Color :
 sig
  type t = color
 end

module Make :
 functor (X:OrderedType) ->
 sig
  module Raw :
   sig
    type elt = X.t

    type tree =
    | Leaf
    | Node of Color.t * tree * X.t * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : X.t -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : X.t list -> tree -> X.t list

    val elements : tree -> X.t list

    val rev_elements_aux : X.t list -> tree -> X.t list

    val rev_elements : tree -> X.t list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      X.t -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> X.t -> tree -> bool

    val subsetr : (tree -> bool) -> X.t -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> X.t -> tree -> tree

    val rbal : tree -> X.t -> tree -> tree

    val rbal' : tree -> X.t -> tree -> tree

    val lbalS : tree -> X.t -> tree -> tree

    val rbalS : tree -> X.t -> tree -> tree

    val ins : X.t -> tree -> tree

    val add : X.t -> tree -> tree

    val append : tree -> tree -> tree

    val del : X.t -> tree -> tree

    val remove : X.t -> tree -> tree

    val delmin : tree -> elt -> tree -> elt * tree

    val remove_min : tree -> (elt * tree) option

    val bogus : tree * elt list

    val treeify_zero : elt list -> tree * elt list

    val treeify_one : elt list -> tree * elt list

    val treeify_cont :
      (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
      list -> tree * elt list

    val treeify_aux : bool -> Big_int_Z.big_int -> elt list -> tree * elt list

    val plength_aux : elt list -> Big_int_Z.big_int -> Big_int_Z.big_int

    val plength : elt list -> Big_int_Z.big_int

    val treeify : elt list -> tree

    val filter_aux : (elt -> bool) -> tree -> X.t list -> X.t list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> X.t list -> X.t list -> X.t list * X.t list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list : X.t list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : X.t -> tree -> bool

    val gtb_tree : X.t -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = X.t

          val compare : t -> t -> comparison

          val eq_dec : t -> t -> bool
         end

        module TO :
         sig
          type t = OTF.t

          val compare : t -> t -> comparison

          val eq_dec : t -> t -> bool
         end
       end

      val eq_dec : X.t -> X.t -> bool

      val lt_dec : X.t -> X.t -> bool

      val eqb : X.t -> X.t -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = X.t

            val compare : t -> t -> comparison

            val eq_dec : t -> t -> bool
           end

          module TO :
           sig
            type t = OTF.t

            val compare : t -> t -> comparison

            val eq_dec : t -> t -> bool
           end
         end

        val eq_dec : X.t -> X.t -> bool

        val lt_dec : X.t -> X.t -> bool

        val eqb : X.t -> X.t -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase : (tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1

    val rrcase :
      (tree -> X.t -> tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree ->
      'a1

    val rrcase' :
      (tree -> X.t -> tree -> X.t -> tree -> 'a1) -> (tree -> 'a1) -> tree ->
      'a1
   end

  module E :
   sig
    type t = X.t

    val compare : t -> t -> comparison

    val eq_dec : t -> t -> bool
   end

  type elt = X.t

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val mk_opt_t : (elt * Raw.t) option -> (elt * t) option

  val remove_min : t_ -> (elt * t) option
 end

module Sort :
 functor (X:TotalLeBool') ->
 sig
  val merge : X.t list -> X.t list -> X.t list

  val merge_list_to_stack :
    X.t list option list -> X.t list -> X.t list option list

  val merge_stack : X.t list option list -> X.t list

  val iter_merge : X.t list option list -> X.t list -> X.t list

  val sort : X.t list -> X.t list

  val flatten_stack : X.t list option list -> X.t list
 end

module Raw :
 functor (X:Coq_OrderedType) ->
 sig
  module MX :
   sig
    module TO :
     sig
      type t = X.t
     end

    module IsTO :
     sig
     end

    module OrderTac :
     sig
     end

    val eq_dec : X.t -> X.t -> bool

    val lt_dec : X.t -> X.t -> bool

    val eqb : X.t -> X.t -> bool
   end

  module PX :
   sig
    module MO :
     sig
      module TO :
       sig
        type t = X.t
       end

      module IsTO :
       sig
       end

      module OrderTac :
       sig
       end

      val eq_dec : X.t -> X.t -> bool

      val lt_dec : X.t -> X.t -> bool

      val eqb : X.t -> X.t -> bool
     end
   end

  type key = X.t

  type 'elt t = (X.t * 'elt) list

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val elements : 'a1 t -> 'a1 t

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val option_cons : key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

  val map2_l : ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

  val map2_r : ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

  val fold_right_pair :
    ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

  val map2_alt :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> (key * 'a3)
    list

  val at_least_one :
    'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

  val at_least_one_then_f :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2 option ->
    'a3 option
 end

module Coq_Raw :
 functor (I:Int) ->
 functor (X:Coq_OrderedType) ->
 sig
  type key = X.t

  type 'elt tree =
  | Leaf
  | Node of 'elt tree * key * 'elt * 'elt tree * I.t

  val tree_rect :
    'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
    -> 'a1 tree -> 'a2

  val tree_rec :
    'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
    -> 'a1 tree -> 'a2

  val height : 'a1 tree -> I.t

  val cardinal : 'a1 tree -> int

  val empty : 'a1 tree

  val is_empty : 'a1 tree -> bool

  val mem : X.t -> 'a1 tree -> bool

  val find : X.t -> 'a1 tree -> 'a1 option

  val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

  val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

  val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

  val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

  val remove_min :
    'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

  val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

  val remove : X.t -> 'a1 tree -> 'a1 tree

  val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

  type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                       t_right : 'elt tree }

  val t_left : 'a1 triple -> 'a1 tree

  val t_opt : 'a1 triple -> 'a1 option

  val t_right : 'a1 triple -> 'a1 tree

  val split : X.t -> 'a1 tree -> 'a1 triple

  val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

  val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

  val elements : 'a1 tree -> (key * 'a1) list

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

  type 'elt enumeration =
  | End
  | More of key * 'elt * 'elt tree * 'elt enumeration

  val enumeration_rect :
    'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
    enumeration -> 'a2

  val enumeration_rec :
    'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
    enumeration -> 'a2

  val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

  val equal_more :
    ('a1 -> 'a1 -> bool) -> X.t -> 'a1 -> ('a1 enumeration -> bool) -> 'a1
    enumeration -> bool

  val equal_cont :
    ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
    enumeration -> bool

  val equal_end : 'a1 enumeration -> bool

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

  val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

  val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

  val map2_opt :
    (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
    ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
    tree

  module Proofs :
   sig
    module MX :
     sig
      module TO :
       sig
        type t = X.t
       end

      module IsTO :
       sig
       end

      module OrderTac :
       sig
       end

      val eq_dec : X.t -> X.t -> bool

      val lt_dec : X.t -> X.t -> bool

      val eqb : X.t -> X.t -> bool
     end

    module PX :
     sig
      module MO :
       sig
        module TO :
         sig
          type t = X.t
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : X.t -> X.t -> bool

        val lt_dec : X.t -> X.t -> bool

        val eqb : X.t -> X.t -> bool
       end
     end

    module L :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = X.t
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : X.t -> X.t -> bool

        val lt_dec : X.t -> X.t -> bool

        val eqb : X.t -> X.t -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = X.t
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : X.t -> X.t -> bool

          val lt_dec : X.t -> X.t -> bool

          val eqb : X.t -> X.t -> bool
         end
       end

      type key = X.t

      type 'elt t = (X.t * 'elt) list

      val empty : 'a1 t

      val is_empty : 'a1 t -> bool

      val mem : key -> 'a1 t -> bool

      val find : key -> 'a1 t -> 'a1 option

      val add : key -> 'a1 -> 'a1 t -> 'a1 t

      val remove : key -> 'a1 t -> 'a1 t

      val elements : 'a1 t -> 'a1 t

      val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

      val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

      val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

      val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

      val option_cons :
        key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

      val map2_l : ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

      val map2_r : ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

      val map2 :
        ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

      val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

      val fold_right_pair :
        ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

      val map2_alt :
        ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
        (key * 'a3) list

      val at_least_one :
        'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

      val at_least_one_then_f :
        ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2 option
        -> 'a3 option
     end

    val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    val flatten_e : 'a1 enumeration -> (key * 'a1) list
   end
 end

module IntMake :
 functor (I:Int) ->
 functor (X:Coq_OrderedType) ->
 sig
  module E :
   sig
    type t = X.t

    val compare : t -> t -> t compare0

    val eq_dec : t -> t -> bool
   end

  module Raw :
   sig
    type key = X.t

    type 'elt tree =
    | Leaf
    | Node of 'elt tree * key * 'elt * 'elt tree * I.t

    val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
      -> 'a1 tree -> 'a2

    val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> I.t -> 'a2)
      -> 'a1 tree -> 'a2

    val height : 'a1 tree -> I.t

    val cardinal : 'a1 tree -> int

    val empty : 'a1 tree

    val is_empty : 'a1 tree -> bool

    val mem : X.t -> 'a1 tree -> bool

    val find : X.t -> 'a1 tree -> 'a1 option

    val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

    val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

    val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

    val remove : X.t -> 'a1 tree -> 'a1 tree

    val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                         t_right : 'elt tree }

    val t_left : 'a1 triple -> 'a1 tree

    val t_opt : 'a1 triple -> 'a1 option

    val t_right : 'a1 triple -> 'a1 tree

    val split : X.t -> 'a1 tree -> 'a1 triple

    val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

    val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

    val elements : 'a1 tree -> (key * 'a1) list

    val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    type 'elt enumeration =
    | End
    | More of key * 'elt * 'elt tree * 'elt enumeration

    val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

    val equal_more :
      ('a1 -> 'a1 -> bool) -> X.t -> 'a1 -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_end : 'a1 enumeration -> bool

    val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

    val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

    val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

    val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree

    module Proofs :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = X.t
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : X.t -> X.t -> bool

        val lt_dec : X.t -> X.t -> bool

        val eqb : X.t -> X.t -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = X.t
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : X.t -> X.t -> bool

          val lt_dec : X.t -> X.t -> bool

          val eqb : X.t -> X.t -> bool
         end
       end

      module L :
       sig
        module MX :
         sig
          module TO :
           sig
            type t = X.t
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : X.t -> X.t -> bool

          val lt_dec : X.t -> X.t -> bool

          val eqb : X.t -> X.t -> bool
         end

        module PX :
         sig
          module MO :
           sig
            module TO :
             sig
              type t = X.t
             end

            module IsTO :
             sig
             end

            module OrderTac :
             sig
             end

            val eq_dec : X.t -> X.t -> bool

            val lt_dec : X.t -> X.t -> bool

            val eqb : X.t -> X.t -> bool
           end
         end

        type key = X.t

        type 'elt t = (X.t * 'elt) list

        val empty : 'a1 t

        val is_empty : 'a1 t -> bool

        val mem : key -> 'a1 t -> bool

        val find : key -> 'a1 t -> 'a1 option

        val add : key -> 'a1 -> 'a1 t -> 'a1 t

        val remove : key -> 'a1 t -> 'a1 t

        val elements : 'a1 t -> 'a1 t

        val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

        val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

        val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

        val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

        val option_cons :
          key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

        val map2_l :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

        val map2_r :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

        val map2 :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

        val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

        val fold_right_pair :
          ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

        val map2_alt :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
          (key * 'a3) list

        val at_least_one :
          'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

        val at_least_one_then_f :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2
          option -> 'a3 option
       end

      val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

      val flatten_e : 'a1 enumeration -> (key * 'a1) list
     end
   end

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  val this : 'a1 bst -> 'a1 Raw.tree

  type 'elt t = 'elt bst

  type key = E.t

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val elements : 'a1 t -> (key * 'a1) list

  val cardinal : 'a1 t -> int

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool
 end

module Coq_Make :
 functor (X:Coq_OrderedType) ->
 sig
  module E :
   sig
    type t = X.t

    val compare : t -> t -> t compare0

    val eq_dec : t -> t -> bool
   end

  module Raw :
   sig
    type key = X.t

    type 'elt tree =
    | Leaf
    | Node of 'elt tree * key * 'elt * 'elt tree * Z_as_Int.t

    val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val height : 'a1 tree -> Z_as_Int.t

    val cardinal : 'a1 tree -> int

    val empty : 'a1 tree

    val is_empty : 'a1 tree -> bool

    val mem : X.t -> 'a1 tree -> bool

    val find : X.t -> 'a1 tree -> 'a1 option

    val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

    val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

    val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

    val remove : X.t -> 'a1 tree -> 'a1 tree

    val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                         t_right : 'elt tree }

    val t_left : 'a1 triple -> 'a1 tree

    val t_opt : 'a1 triple -> 'a1 option

    val t_right : 'a1 triple -> 'a1 tree

    val split : X.t -> 'a1 tree -> 'a1 triple

    val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

    val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

    val elements : 'a1 tree -> (key * 'a1) list

    val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    type 'elt enumeration =
    | End
    | More of key * 'elt * 'elt tree * 'elt enumeration

    val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

    val equal_more :
      ('a1 -> 'a1 -> bool) -> X.t -> 'a1 -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_end : 'a1 enumeration -> bool

    val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

    val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

    val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

    val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree

    module Proofs :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = X.t
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : X.t -> X.t -> bool

        val lt_dec : X.t -> X.t -> bool

        val eqb : X.t -> X.t -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = X.t
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : X.t -> X.t -> bool

          val lt_dec : X.t -> X.t -> bool

          val eqb : X.t -> X.t -> bool
         end
       end

      module L :
       sig
        module MX :
         sig
          module TO :
           sig
            type t = X.t
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : X.t -> X.t -> bool

          val lt_dec : X.t -> X.t -> bool

          val eqb : X.t -> X.t -> bool
         end

        module PX :
         sig
          module MO :
           sig
            module TO :
             sig
              type t = X.t
             end

            module IsTO :
             sig
             end

            module OrderTac :
             sig
             end

            val eq_dec : X.t -> X.t -> bool

            val lt_dec : X.t -> X.t -> bool

            val eqb : X.t -> X.t -> bool
           end
         end

        type key = X.t

        type 'elt t = (X.t * 'elt) list

        val empty : 'a1 t

        val is_empty : 'a1 t -> bool

        val mem : key -> 'a1 t -> bool

        val find : key -> 'a1 t -> 'a1 option

        val add : key -> 'a1 -> 'a1 t -> 'a1 t

        val remove : key -> 'a1 t -> 'a1 t

        val elements : 'a1 t -> 'a1 t

        val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

        val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

        val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

        val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

        val option_cons :
          key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

        val map2_l :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

        val map2_r :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

        val map2 :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

        val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

        val fold_right_pair :
          ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

        val map2_alt :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
          (key * 'a3) list

        val at_least_one :
          'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

        val at_least_one_then_f :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2
          option -> 'a3 option
       end

      val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

      val flatten_e : 'a1 enumeration -> (key * 'a1) list
     end
   end

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  val this : 'a1 bst -> 'a1 Raw.tree

  type 'elt t = 'elt bst

  type key = E.t

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val elements : 'a1 t -> (key * 'a1) list

  val cardinal : 'a1 t -> int

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool
 end

val chars_cmp : char list -> char list -> comparison

val tag : value -> int

val bool_cmp : bool -> bool -> comparison

val value_cmp : value -> value -> comparison

module ValueOT :
 sig
  type t = value

  val compare : value -> value -> comparison

  val eq_dec : value -> value -> bool
 end

module ValueSet :
 sig
  module Raw :
   sig
    type elt = value

    type tree =
    | Leaf
    | Node of Color.t * tree * value * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : value -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : value list -> tree -> value list

    val elements : tree -> value list

    val rev_elements_aux : value list -> tree -> value list

    val rev_elements : tree -> value list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      value -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> value -> tree -> bool

    val subsetr : (tree -> bool) -> value -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> value -> tree -> tree

    val rbal : tree -> value -> tree -> tree

    val rbal' : tree -> value -> tree -> tree

    val lbalS : tree -> value -> tree -> tree

    val rbalS : tree -> value -> tree -> tree

    val ins : value -> tree -> tree

    val add : value -> tree -> tree

    val append : tree -> tree -> tree

    val del : value -> tree -> tree

    val remove : value -> tree -> tree

    val delmin : tree -> elt -> tree -> elt * tree

    val remove_min : tree -> (elt * tree) option

    val bogus : tree * elt list

    val treeify_zero : elt list -> tree * elt list

    val treeify_one : elt list -> tree * elt list

    val treeify_cont :
      (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
      list -> tree * elt list

    val treeify_aux : bool -> Big_int_Z.big_int -> elt list -> tree * elt list

    val plength_aux : elt list -> Big_int_Z.big_int -> Big_int_Z.big_int

    val plength : elt list -> Big_int_Z.big_int

    val treeify : elt list -> tree

    val filter_aux : (elt -> bool) -> tree -> value list -> value list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> value list -> value list -> value list * value
      list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list : value list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : value -> tree -> bool

    val gtb_tree : value -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = value

          val compare : value -> value -> comparison

          val eq_dec : value -> value -> bool
         end

        module TO :
         sig
          type t = value

          val compare : value -> value -> comparison

          val eq_dec : value -> value -> bool
         end
       end

      val eq_dec : value -> value -> bool

      val lt_dec : value -> value -> bool

      val eqb : value -> value -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = value

            val compare : value -> value -> comparison

            val eq_dec : value -> value -> bool
           end

          module TO :
           sig
            type t = value

            val compare : value -> value -> comparison

            val eq_dec : value -> value -> bool
           end
         end

        val eq_dec : value -> value -> bool

        val lt_dec : value -> value -> bool

        val eqb : value -> value -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase : (tree -> value -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1

    val rrcase :
      (tree -> value -> tree -> value -> tree -> 'a1) -> (tree -> 'a1) ->
      tree -> 'a1

    val rrcase' :
      (tree -> value -> tree -> value -> tree -> 'a1) -> (tree -> 'a1) ->
      tree -> 'a1
   end

  module E :
   sig
    type t = value

    val compare : value -> value -> comparison

    val eq_dec : value -> value -> bool
   end

  type elt = value

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val mk_opt_t : (elt * Raw.t) option -> (elt * t) option

  val remove_min : t_ -> (elt * t) option
 end

val vsorted_b : value list -> bool

val cle : ('a1 -> 'a1 -> comparison) -> 'a1 -> 'a1 -> bool

val dedup : ('a1 -> 'a1 -> comparison) -> 'a1 list -> 'a1 list

module ValueOrder :
 sig
  type t = value

  val leb : value -> value -> bool
 end

module ValueSort :
 sig
  val merge : value list -> value list -> value list

  val merge_list_to_stack :
    value list option list -> value list -> value list option list

  val merge_stack : value list option list -> value list

  val iter_merge : value list option list -> value list -> value list

  val sort : value list -> value list

  val flatten_stack : value list option list -> value list
 end

val canon : value list -> value list

val list_to_value : value list -> value

module ValueOTF :
 sig
  type t = value

  val compare : value -> value -> value compare0

  val eq_dec : value -> value -> bool
 end

module VMap :
 sig
  module E :
   sig
    type t = value

    val compare : value -> value -> value compare0

    val eq_dec : value -> value -> bool
   end

  module Raw :
   sig
    type key = value

    type 'elt tree =
    | Leaf
    | Node of 'elt tree * key * 'elt * 'elt tree * Z_as_Int.t

    val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val height : 'a1 tree -> Z_as_Int.t

    val cardinal : 'a1 tree -> int

    val empty : 'a1 tree

    val is_empty : 'a1 tree -> bool

    val mem : value -> 'a1 tree -> bool

    val find : value -> 'a1 tree -> 'a1 option

    val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

    val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

    val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

    val remove : value -> 'a1 tree -> 'a1 tree

    val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                         t_right : 'elt tree }

    val t_left : 'a1 triple -> 'a1 tree

    val t_opt : 'a1 triple -> 'a1 option

    val t_right : 'a1 triple -> 'a1 tree

    val split : value -> 'a1 tree -> 'a1 triple

    val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

    val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

    val elements : 'a1 tree -> (key * 'a1) list

    val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    type 'elt enumeration =
    | End
    | More of key * 'elt * 'elt tree * 'elt enumeration

    val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

    val equal_more :
      ('a1 -> 'a1 -> bool) -> value -> 'a1 -> ('a1 enumeration -> bool) ->
      'a1 enumeration -> bool

    val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_end : 'a1 enumeration -> bool

    val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

    val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

    val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

    val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree

    module Proofs :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = value
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : value -> value -> bool

        val lt_dec : value -> value -> bool

        val eqb : value -> value -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = value
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : value -> value -> bool

          val lt_dec : value -> value -> bool

          val eqb : value -> value -> bool
         end
       end

      module L :
       sig
        module MX :
         sig
          module TO :
           sig
            type t = value
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : value -> value -> bool

          val lt_dec : value -> value -> bool

          val eqb : value -> value -> bool
         end

        module PX :
         sig
          module MO :
           sig
            module TO :
             sig
              type t = value
             end

            module IsTO :
             sig
             end

            module OrderTac :
             sig
             end

            val eq_dec : value -> value -> bool

            val lt_dec : value -> value -> bool

            val eqb : value -> value -> bool
           end
         end

        type key = value

        type 'elt t = (value * 'elt) list

        val empty : 'a1 t

        val is_empty : 'a1 t -> bool

        val mem : key -> 'a1 t -> bool

        val find : key -> 'a1 t -> 'a1 option

        val add : key -> 'a1 -> 'a1 t -> 'a1 t

        val remove : key -> 'a1 t -> 'a1 t

        val elements : 'a1 t -> 'a1 t

        val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

        val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

        val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

        val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

        val option_cons :
          key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

        val map2_l :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

        val map2_r :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

        val map2 :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

        val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

        val fold_right_pair :
          ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

        val map2_alt :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
          (key * 'a3) list

        val at_least_one :
          'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

        val at_least_one_then_f :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2
          option -> 'a3 option
       end

      val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

      val flatten_e : 'a1 enumeration -> (key * 'a1) list
     end
   end

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  val this : 'a1 bst -> 'a1 Raw.tree

  type 'elt t = 'elt bst

  type key = value

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val elements : 'a1 t -> (key * 'a1) list

  val cardinal : 'a1 t -> int

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool
 end

val rk_cmp : value -> value -> comparison

module RelKeyOT :
 sig
  type t = value

  val compare : value -> value -> comparison

  val eq_dec : value -> value -> bool
 end

module RSet :
 sig
  module Raw :
   sig
    type elt = value

    type tree =
    | Leaf
    | Node of Color.t * tree * value * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : value -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : value list -> tree -> value list

    val elements : tree -> value list

    val rev_elements_aux : value list -> tree -> value list

    val rev_elements : tree -> value list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      value -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> value -> tree -> bool

    val subsetr : (tree -> bool) -> value -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> value -> tree -> tree

    val rbal : tree -> value -> tree -> tree

    val rbal' : tree -> value -> tree -> tree

    val lbalS : tree -> value -> tree -> tree

    val rbalS : tree -> value -> tree -> tree

    val ins : value -> tree -> tree

    val add : value -> tree -> tree

    val append : tree -> tree -> tree

    val del : value -> tree -> tree

    val remove : value -> tree -> tree

    val delmin : tree -> elt -> tree -> elt * tree

    val remove_min : tree -> (elt * tree) option

    val bogus : tree * elt list

    val treeify_zero : elt list -> tree * elt list

    val treeify_one : elt list -> tree * elt list

    val treeify_cont :
      (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
      list -> tree * elt list

    val treeify_aux : bool -> Big_int_Z.big_int -> elt list -> tree * elt list

    val plength_aux : elt list -> Big_int_Z.big_int -> Big_int_Z.big_int

    val plength : elt list -> Big_int_Z.big_int

    val treeify : elt list -> tree

    val filter_aux : (elt -> bool) -> tree -> value list -> value list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> value list -> value list -> value list * value
      list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list : value list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : value -> tree -> bool

    val gtb_tree : value -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = value

          val compare : value -> value -> comparison

          val eq_dec : value -> value -> bool
         end

        module TO :
         sig
          type t = value

          val compare : value -> value -> comparison

          val eq_dec : value -> value -> bool
         end
       end

      val eq_dec : value -> value -> bool

      val lt_dec : value -> value -> bool

      val eqb : value -> value -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = value

            val compare : value -> value -> comparison

            val eq_dec : value -> value -> bool
           end

          module TO :
           sig
            type t = value

            val compare : value -> value -> comparison

            val eq_dec : value -> value -> bool
           end
         end

        val eq_dec : value -> value -> bool

        val lt_dec : value -> value -> bool

        val eqb : value -> value -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase : (tree -> value -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1

    val rrcase :
      (tree -> value -> tree -> value -> tree -> 'a1) -> (tree -> 'a1) ->
      tree -> 'a1

    val rrcase' :
      (tree -> value -> tree -> value -> tree -> 'a1) -> (tree -> 'a1) ->
      tree -> 'a1
   end

  module E :
   sig
    type t = value

    val compare : value -> value -> comparison

    val eq_dec : value -> value -> bool
   end

  type elt = value

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val mk_opt_t : (elt * Raw.t) option -> (elt * t) option

  val remove_min : t_ -> (elt * t) option
 end

module RelKeyOTF :
 sig
  type t = value

  val compare : value -> value -> value compare0

  val eq_dec : value -> value -> bool
 end

module RMap :
 sig
  module E :
   sig
    type t = value

    val compare : value -> value -> value compare0

    val eq_dec : value -> value -> bool
   end

  module Raw :
   sig
    type key = value

    type 'elt tree =
    | Leaf
    | Node of 'elt tree * key * 'elt * 'elt tree * Z_as_Int.t

    val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val height : 'a1 tree -> Z_as_Int.t

    val cardinal : 'a1 tree -> int

    val empty : 'a1 tree

    val is_empty : 'a1 tree -> bool

    val mem : value -> 'a1 tree -> bool

    val find : value -> 'a1 tree -> 'a1 option

    val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

    val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

    val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

    val remove : value -> 'a1 tree -> 'a1 tree

    val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                         t_right : 'elt tree }

    val t_left : 'a1 triple -> 'a1 tree

    val t_opt : 'a1 triple -> 'a1 option

    val t_right : 'a1 triple -> 'a1 tree

    val split : value -> 'a1 tree -> 'a1 triple

    val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

    val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

    val elements : 'a1 tree -> (key * 'a1) list

    val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    type 'elt enumeration =
    | End
    | More of key * 'elt * 'elt tree * 'elt enumeration

    val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

    val equal_more :
      ('a1 -> 'a1 -> bool) -> value -> 'a1 -> ('a1 enumeration -> bool) ->
      'a1 enumeration -> bool

    val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_end : 'a1 enumeration -> bool

    val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

    val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

    val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

    val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree

    module Proofs :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = value
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : value -> value -> bool

        val lt_dec : value -> value -> bool

        val eqb : value -> value -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = value
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : value -> value -> bool

          val lt_dec : value -> value -> bool

          val eqb : value -> value -> bool
         end
       end

      module L :
       sig
        module MX :
         sig
          module TO :
           sig
            type t = value
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : value -> value -> bool

          val lt_dec : value -> value -> bool

          val eqb : value -> value -> bool
         end

        module PX :
         sig
          module MO :
           sig
            module TO :
             sig
              type t = value
             end

            module IsTO :
             sig
             end

            module OrderTac :
             sig
             end

            val eq_dec : value -> value -> bool

            val lt_dec : value -> value -> bool

            val eqb : value -> value -> bool
           end
         end

        type key = value

        type 'elt t = (value * 'elt) list

        val empty : 'a1 t

        val is_empty : 'a1 t -> bool

        val mem : key -> 'a1 t -> bool

        val find : key -> 'a1 t -> 'a1 option

        val add : key -> 'a1 -> 'a1 t -> 'a1 t

        val remove : key -> 'a1 t -> 'a1 t

        val elements : 'a1 t -> 'a1 t

        val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

        val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

        val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

        val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

        val option_cons :
          key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

        val map2_l :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

        val map2_r :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

        val map2 :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

        val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

        val fold_right_pair :
          ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

        val map2_alt :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
          (key * 'a3) list

        val at_least_one :
          'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

        val at_least_one_then_f :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2
          option -> 'a3 option
       end

      val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

      val flatten_e : 'a1 enumeration -> (key * 'a1) list
     end
   end

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  val this : 'a1 bst -> 'a1 Raw.tree

  type 'elt t = 'elt bst

  type key = value

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val elements : 'a1 t -> (key * 'a1) list

  val cardinal : 'a1 t -> int

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool
 end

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

val in_range : int -> int -> int -> bool

val cont : char -> bool

val utf8_bytes : char list -> bool

val utf8_valid : string -> bool

val char_count_l : char list -> int

val char_count : string -> int

val dbl_add : int list -> int -> int list

val pos_digits : Big_int_Z.big_int -> int list

val digit_char : int -> char

val digits_str : int list -> string

val z_1 : Big_int_Z.big_int

val z_2 : Big_int_Z.big_int

val z_3 : Big_int_Z.big_int

val z_4 : Big_int_Z.big_int

val z_5 : Big_int_Z.big_int

val z_6 : Big_int_Z.big_int

val z_7 : Big_int_Z.big_int

val z_8 : Big_int_Z.big_int

val z_ten : Big_int_Z.big_int

val digit_char_z : Big_int_Z.big_int -> char

val dec_digits : int -> Big_int_Z.big_int -> char list -> char list

val dec_bound : Big_int_Z.big_int

val show_pos : Big_int_Z.big_int -> string

val show_int : Big_int_Z.big_int -> string

val parse_digits : char list -> Big_int_Z.big_int -> Big_int_Z.big_int

val parse_int : string -> Big_int_Z.big_int

val escape_chars : char list -> char list

val escape_ref : string -> string

val str_rewrite : (char -> string option) -> string -> string

val esc_char : char -> string option

val escape : string -> string

val chars_val : char list -> value

val letter_bits : bool -> bool -> bool -> bool -> bool -> bool -> bool -> bool

val low_char : char -> string option

val up_char : char -> string option

val lower : string -> string

val upper : string -> string

val slice_l : char list -> Big_int_Z.big_int -> Big_int_Z.big_int -> char list

val str_slice : string -> Big_int_Z.big_int -> Big_int_Z.big_int -> string

val cslice_l :
  char list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  char list

val str_slice_chars :
  string -> Big_int_Z.big_int -> Big_int_Z.big_int -> string

val byte_l : char list -> Big_int_Z.big_int -> Big_int_Z.big_int

val str_byte : string -> Big_int_Z.big_int -> Big_int_Z.big_int

val of_byte_l : Big_int_Z.big_int -> char list

val str_of_byte : Big_int_Z.big_int -> string

val pre_l : char list -> char list -> bool

val find_l :
  char list -> char list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val str_find : string -> string -> Big_int_Z.big_int -> Big_int_Z.big_int

val split_go : char list -> char list -> int -> char list -> char list list

val split_l : char list -> char list -> char list list

val str_splits : string -> string -> string list

val repeat_l : int -> char list -> char list

val str_repeat : string -> Big_int_Z.big_int -> string

val strs_val : string list -> value

val rev_val : value -> value -> value option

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

val unop_ty : unop -> ty -> ty option

val binop_ty : binop -> ty -> ty -> ty option

val typeof : ctx -> expr -> ty option

val strs_of : value -> string list option

val eval_unop : unop -> value -> value option

val eval_binop : binop -> value -> value -> value option

val eval : env -> expr -> value option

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

val elems : value -> value list

type when0 =
| Now
| Next

type rule = { head : rel; head_args : expr list; rwhen : when0;
              body : literal list; ragg : expr option }

val mkRule : rel -> expr list -> when0 -> literal list -> rule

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

val role_eqb : role -> role -> bool

val find_decl : reldecl list -> rel -> reldecl option

val cols : reldecl list -> rel -> ty list option

val check_pats : ctx -> pat list -> ty list -> ctx option

val check_neg_pats : ctx -> pat list -> ty list -> bool

val check_body : reldecl list -> ctx -> literal list -> ctx option

val check_exprs : ctx -> expr list -> ty list -> bool

val head_role_ok : when0 -> role -> bool

val check_agg_cols : ctx -> expr list -> ty -> ty list -> bool

val check_head : ctx -> rule -> ty list -> bool

val check_rule : reldecl list -> rule -> bool

val heads : rule list -> rel list

val mem0 : rel -> rel list -> bool

val copy_arg : expr -> bool

val is_bind : literal -> bool

val generative : rule -> bool

val strat_ok_rule : rel list -> rel list -> rule -> bool

val strat_ok : rule list list -> bool

val wf_prog : prog -> bool

val match_pats : env -> pat list -> value list -> env option

val matches : env -> rel -> pat list -> fact -> bool

val eval_body : db -> literal list -> env -> env list

val eval_exprs : env -> expr list -> value list option

val filter_rel_go : (rel -> bool) -> (fact -> bool) -> rel -> bool -> db -> db

val filter_rel : (rel -> bool) -> (fact -> bool) -> db -> db

val first_key : fact -> value

val rel_key : fact -> value

type ixt =
| IxLeaf
| IxNode of ixt * value * fact list * ixt

val ixt_find : value -> ixt -> fact list

val runs_find : value -> (value * fact list) list -> fact list

val ixt_mk :
  int -> int -> (value * fact list) list -> ixt * (value * fact list) list

val key_runs : (fact -> value) -> db -> (value * fact list) list

val keys_sorted : (value * fact list) list -> bool

type kindex =
| IxTree of ixt * (value * fact list) list
| IxRuns of (value * fact list) list
| IxCols of kindex * (int list * kindex) list

val build_kindex : (fact -> value) -> db -> kindex

val kix_find : value -> kindex -> fact list

val cols_key : int list -> fact -> value

val cols_assoc : int list -> (int list * kindex) list -> kindex option

val kix_cols : int list -> kindex -> kindex option

val build_cols : int list -> fact list -> kindex

val prefix_len : int list -> int -> int

val add_cols : int list -> kindex -> kindex -> kindex

type rentry = fact list * kindex option

type rmap = rentry RMap.t

val rm_get : rmap -> value -> fact list

val rm_first : rmap -> value -> fact list

val rm_put : rmap -> (value * fact list) -> rmap

val build_rmap : db -> rmap

val rm_index1 : rmap -> rel -> rmap

val rm_index : rel list -> rmap -> rmap

val ixt_size : ixt -> int

val kix_runs : kindex -> int

val cols_pay : fact list -> kindex -> bool

val rm_index_cols1 : rmap -> (rel * int list) -> rmap

val rm_index_cols : (rel * int list) list -> rmap -> rmap

val rm_cols : rmap -> rel -> int list -> value list -> fact list

val rm_has_cols : rmap -> rel -> int list -> bool

type index = { ix_map : rmap; ix_srels : rel list }

val build_index : rel list -> rel list -> db -> index

val rel_find : rel -> index -> fact list

val bound_val : env -> pat -> value option

val pat_vars : pat list -> string list

val first_bound : string list -> pat list -> bool

val ix_rels : string list -> literal list -> rel list

val body_rels : literal list -> rel list

val first2_e : rentry option -> rel -> value -> value option -> fact list

val first2 : rmap -> rel -> value -> value option -> fact list

val second_val : env -> pat list -> value option

val cands :
  rel list -> rel list -> index -> db -> env -> rel -> pat list -> fact list

val eval_body_ix :
  rel list -> rel list -> index -> db -> literal list -> env -> env list

val sols : db -> rule -> env list

val apply_plain : db -> rule -> db

val vals_eqb : value list -> value list -> bool

val agg_pairs : db -> rule -> expr -> (value list * value) list

val vals_cmp : value list -> value list -> comparison

module KeyOrder :
 sig
  type t = value list * value

  val leb : t -> t -> bool
 end

val kmerge :
  (value list * value) list -> (value list * value) list -> (value
  list * value) list

val kpairs : (value list * value) list list -> (value list * value) list list

val kall : int -> (value list * value) list list -> (value list * value) list

val ksort : (value list * value) list -> (value list * value) list

val runs : (value list * value) list -> (value list * value list) list

val apply_agg_ps : rel -> (value list * value) list -> db

val apply_agg : db -> rule -> expr -> db

val apply_rule : db -> rule -> db

val fact_eq_dec : fact -> fact -> bool

val fact_eqb : fact -> fact -> bool

val fact_cmp_def : fact -> fact -> comparison

val fact_cmp : fact -> fact -> comparison

val sorted_b : db -> bool

module FactOrder :
 sig
  type t = fact

  val leb : fact -> fact -> bool
 end

module FactSort :
 sig
  val merge : fact list -> fact list -> fact list

  val merge_list_to_stack :
    fact list option list -> fact list -> fact list option list

  val merge_stack : fact list option list -> fact list

  val iter_merge : fact list option list -> fact list -> fact list

  val sort : fact list -> fact list

  val flatten_stack : fact list option list -> fact list
 end

val norm : db -> db

val merge0 : db -> db -> db * bool

val add_facts : db -> db -> db

val fresh : db -> db -> db

val pvars : pat list -> string list option

val evars : expr list -> string list option

val distinct : string list -> bool

val copy_of : rule -> (rel * int) option

val copy_out : db -> rel -> int -> db

val rule_out : db -> rule -> db

val apply_all : db -> rule list -> db -> db * bool

val reads_own : rule list -> bool

val saturate_ref : int -> rule list -> db -> db option

val frozen_rel : rule list -> rel -> bool

val body_frozen : rule list -> rule -> bool

val stratum_ix_rels : rule list -> rel list

val stratum_rd_rels : rule list -> rel list

val plain_of : env list -> rule -> db

val pairs_of : env list -> rule -> expr -> (value list * value) list

val rule_of : env list -> rule -> db

val sols_c : rel list -> index -> db -> rule -> env list

val copy_out_ix : index -> db -> rel -> int -> db

val fast_out : rel list -> index -> db -> rule -> db

val count_own : (rel -> bool) -> literal list -> int

val own_neg : (rel -> bool) -> literal list -> bool

val linear : rule list -> rule -> bool

val contrib :
  rel list -> index -> rule list -> db -> db option -> db -> rule -> db option

val sn_step :
  (rule -> db option) -> ((db * bool) * db) -> rule -> (db * bool) * db

val apply_all_sn :
  rel list -> index -> rule list -> db -> db option -> db -> (db * bool) * db

val sat_loop :
  int -> rel list -> index -> rule list -> db -> db option -> db -> db option

val sat_split :
  int -> rel list -> index -> rule list -> db -> db option -> db -> db option

val saturate : int -> rule list -> db -> db option

val run_strata : int -> rule list list -> db -> db option

val rm_merge : rmap -> (value * fact list) -> rmap

val rm_add : db -> rmap -> rmap

val flat_out : rmap -> rule -> db

val rules_ix_rels : rule list -> rel list

val run_strata_p :
  int -> rule list list -> db -> db -> rmap -> (db * rmap) option

val strata_m : int -> rule list list -> db -> (db * rmap) option

module RuleOrder :
 sig
  type t = rule

  val leb : rule -> rule -> bool
 end

module RuleSort :
 sig
  val merge : rule list -> rule list -> rule list

  val merge_list_to_stack :
    rule list option list -> rule list -> rule list option list

  val merge_stack : rule list option list -> rule list

  val iter_merge : rule list option list -> rule list -> rule list

  val sort : rule list -> rule list

  val flatten_stack : rule list option list -> rule list
 end

val next_state_m : rule list -> rmap -> db

val has_role : reldecl list -> role -> fact -> bool

val outputs : reldecl list -> db -> db

val tick : int -> prog -> db -> db -> (db * db) option

val project : int list -> value list -> value option list

val ov_eq_dec : value option -> value option -> bool

val proj_eqb : value option list -> value option list -> bool

val rows : db -> rel -> value list list

val key_check : db -> rel -> int list -> bool

val answers_check : db -> db -> rel -> int list -> rel -> int list -> bool

type pf =
| PfGuard of expr
| PfAtom of rel * pat list
| PfAnd of pf * pf
| PfOr of pf * pf

type prop = { pvars0 : string list; pbody : pf }

type props = (rel * prop) list

val pf_pure : pf -> bool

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

val unop_eq_dec : unop -> unop -> bool

val binop_eq_dec : binop -> binop -> bool

val atom_eq_dec : atom -> atom -> bool

val tm_eq_dec : tm -> tm -> bool

val tm_eqb : tm -> tm -> bool

type tmap = string -> tm option

val tr : tmap -> expr -> tm option

type lit =
| LTrue of tm
| LFalse of tm

type hf =
| HT
| HF
| HL of lit
| HA of hf * hf
| HO of hf * hf

val guard_lit : tmap -> expr -> hf

val guard_hf : tmap -> expr -> hf

type aenv = atom -> ty option

val is_int : aenv -> tm -> bool

val expand : aenv -> lit -> hf option

val lit_of : bool -> tm -> lit

val if_split : bool -> (tm -> tm) -> tm -> tm -> tm -> hf

val expand_if : lit -> hf option

val expand_any : aenv -> lit -> hf option

val extract : tm -> tm list list -> tm list * tm list list

val tc_first : tm list -> bool

val add_eq : (tm * tm) -> tm list list -> tm list list

val eq_pairs : lit list -> (tm * tm) list

val classes : lit list -> tm list list

val consts : tm list -> value list

val cls_clash : tm list -> bool

val same_cls : tm list list -> tm -> tm -> bool

val diseq_clash : tm list list -> lit list -> bool

val subterms : tm -> tm list

val lit_tm : lit -> tm

val with_subterms : tm list list -> tm list -> tm list list

val cong : tm list list -> tm -> tm -> bool

val cls_cong : tm list list -> tm list -> tm list -> bool

val pick :
  (tm list -> bool) -> tm list list -> (tm list * tm list list) option

val merge_one : tm list list -> tm list list -> tm list list option

val close : int -> tm list list -> tm list list

val cc_classes : lit list -> tm list list

val theory_cc : lit list -> bool

type poly = (tm * Big_int_Z.big_int) list * Big_int_Z.big_int

val padd : poly -> poly -> poly

val pscale : Big_int_Z.big_int -> poly -> poly

val pvar : tm -> poly

val lin : tm -> poly

val ins0 :
  tm -> Big_int_Z.big_int -> (tm * Big_int_Z.big_int) list ->
  (tm * Big_int_Z.big_int) list

val pnorm : poly -> poly

val coef : tm -> poly -> Big_int_Z.big_int

val combine_c : tm -> poly -> poly -> poly

val fm_elim : tm -> poly list -> poly list

val p_absurd : poly -> bool

val fm_limit : int

val fm_run : tm list -> poly list -> bool

val sub_p : tm -> tm -> Big_int_Z.big_int -> poly

val lit_cons : lit -> poly list

val cls_cons : aenv -> tm list -> poly list

val dedup0 : tm list -> tm list

val fm_contra : aenv -> tm list list -> lit list -> bool

val theory0 : aenv -> lit list -> bool

val is_tc : tm -> bool

val rep : tm list list -> tm -> tm

val const_of : tm list list -> tm -> tm

val fold_un : tm list list -> unop -> tm -> tm

val fold_bin : tm list list -> binop -> tm -> tm -> tm

val canon0 : tm list list -> tm -> tm

val canon_top : tm list list -> tm -> tm

val canon_lit : tm list list -> lit -> lit

val canon_lits : lit list -> lit list

val theory : aenv -> lit list -> bool

val is_app : tm -> bool

val cc_worth : lit list -> bool

val theory_full : aenv -> lit list -> bool

val is_or : hf -> bool

val is_hf : hf -> bool

val tm_atoms : tm -> atom list

val lit_atoms : lit -> atom list

val atom_in : atom -> atom list -> bool

val touches : atom list -> lit -> bool

val atom_reach : int -> atom list -> lit list -> atom list

val near : lit -> lit list -> lit list

val prune : aenv -> lit list -> hf -> hf

val gave_up : lit

val width : hf -> int

val pick_small : hf list -> hf list

type bnd = (tm * Big_int_Z.big_int option) * Big_int_Z.big_int option

val const_int : tm -> Big_int_Z.big_int option

val right_bound : bool -> binop -> tm -> Big_int_Z.big_int -> bnd option

val left_bound : bool -> binop -> Big_int_Z.big_int -> tm -> bnd option

val split_off : tm -> tm * Big_int_Z.big_int

val diff_bound : aenv -> bool -> binop -> tm -> tm -> bnd option

val cmp_bound : aenv -> bool -> binop -> tm -> tm -> bnd option

val bmin :
  Big_int_Z.big_int option -> Big_int_Z.big_int option -> Big_int_Z.big_int
  option

val bmax :
  Big_int_Z.big_int option -> Big_int_Z.big_int option -> Big_int_Z.big_int
  option

val bfind : tm -> bnd list -> bnd option

val bjoin : bnd list -> bnd list -> bnd list

val tm_bound : aenv -> bool -> tm -> bnd list

val lit_bound : aenv -> lit -> bnd list

val hull : aenv -> hf -> bnd list

val bnd_lits : bnd -> lit list

val lit_eqb : lit -> lit -> bool

val new_bounds : aenv -> lit list -> hf list -> lit list

val hf_atoms : hf -> atom list

val touches_h : atom list -> hf -> bool

val comp_reach : int -> atom list -> lit list -> hf list -> atom list

val split_comp :
  lit list -> hf list -> ((lit list * hf list) * hf list) option

val refute_go :
  int -> int -> aenv -> lit list -> hf list -> lit list option * int

val refute : int -> aenv -> lit list -> hf list -> lit list option

val insts : literal list -> (rel * pat list) list

val rule_map : tmap

val pat_eqs : int -> int -> pat list -> hf list

val col_map : (int -> atom) -> string list -> tmap

val pf_hyp : tmap -> pf -> hf

val props_of : props -> rel -> prop list

val inst_hyps : props -> int -> rel -> pat list -> hf list

val body_hyps : props -> int -> literal list -> hf list

val head_eqs : int -> expr list -> hf list

type gf =
| GT0
| GF
| GL of tm
| GA of gf * gf
| GO of gf * gf

val neg_goal : gf -> hf

val wit_eqs : tmap -> int -> int -> pat list -> gf

val wit : tmap -> rel -> pat list -> int -> (rel * pat list) list -> gf

val pf_goal : tmap -> (rel * pat list) list -> pf -> gf

val rule_aenv : reldecl list -> ctx -> (rel * pat list) list -> rel -> aenv

val prove_prop :
  reldecl list -> props -> rule -> ctx -> prop -> lit list option

val rule_props_ok0 : reldecl list -> props -> rule -> bool

val pf_wf : reldecl list -> ctx -> pf -> bool

val prop_wf : reldecl list -> (rel * prop) -> bool

val elem_rel : rel

val elem_decl : reldecl

val elem_prop : prop

val pfst : expr -> expr

val psnd : expr -> expr

val subst_path : string -> expr -> expr -> expr option

val fold_shape :
  prop ->
  (((((string * Big_int_Z.big_int) * Big_int_Z.big_int) * string) * string) * expr)
  option

val last_is : string -> string list -> bool

val const_nonneg : expr -> bool

val elem_ok : reldecl list -> props -> rule -> expr -> string -> expr -> bool

val agg_fold_ok : reldecl list -> props -> rule -> prop -> bool

val pat_vars0 : pat list -> string list option

val pexpr_eq_dec : expr -> expr -> bool

val is_const_int : expr -> bool

val elem_term : string -> expr -> bool

val fold_rule_shape :
  rule -> prop -> ((((((((rel * pat
  list) * string) * Big_int_Z.big_int) * string) * string) * expr) * Big_int_Z.big_int) * string)
  option

val fold_rule_ok : props -> rule -> prop -> bool

val alt_ok : reldecl list -> props -> rule -> prop -> bool

val rule_props_ok : reldecl list -> props -> rule -> bool

val props_ok : prog -> props -> bool

val pats_ok : env -> pat list -> value list -> bool

val pf_check : db -> env -> pf -> bool

val inv_check : props -> db -> db -> bool

val db_okb : reldecl list -> db -> bool

val user_name : string -> bool

val ticks : int -> string

val tmp : int -> string

val wild : int -> string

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

val sbin_eval : sbin -> value -> value -> value option

val fold_go :
  (value -> value -> value option) -> value -> value -> value option

val seval : sfns -> int -> env -> sexpr -> value option

val sfv : sexpr -> string list

val sfv_args : sargs -> string list

val tr_bin : sbin -> expr -> expr -> expr

val bind_tmps : int -> expr list -> expr -> expr

val bind_params : int -> string list -> expr -> expr

val closed_in : string list -> sexpr -> bool

val sxtr : sfns -> int -> sexpr -> expr option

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

val tr_sarg : sarg -> pat option

val tr_sargs : sarg list -> pat list option

val tr_spf : sfns -> int -> spf -> pf option

val col_names : int -> string option list -> string list

val tr_sprop : sfns -> int -> sprop -> prop option

val col_index : string list -> string -> int option

val tr_cols : string list -> string list -> int list option

val l : string -> char list

val wire_ty : ty -> bool

val enc_val : value -> string

val encode : string -> value list -> string

val digit_of_ref : char -> int option

val digit_of : char -> int option

val take_digits : char list -> int list * char list

val big_val : int list -> Big_int_Z.big_int

val canon_bs : int list -> bool

val dec_nat : char list -> (Big_int_Z.big_int * char list) option

val dec_int : char list -> (Big_int_Z.big_int * char list) option

val dec_val : ty -> char list -> (value * char list) option

val dec_fields : ty list -> char list -> value list option

val take_name : char list -> char list * char list

val decode : (string * ty list) list -> string -> (string * value list) option

val int_chars : Big_int_Z.big_int -> char list

val name_ok : string -> bool

type json =
| JNull
| JBool of bool
| JNum of Big_int_Z.big_int option
| JStr of string
| JArr of json list
| JObj of (string * json) list

val is_ws : char -> bool

val ws : char list -> char list

val code : char -> Big_int_Z.big_int

val hexv : char -> Big_int_Z.big_int option

val hex4 : char -> char -> char -> char -> Big_int_Z.big_int option

val byte : Big_int_Z.big_int -> char

val utf8_of : Big_int_Z.big_int -> char list

val simple_esc : char -> char option

val cons_all :
  char list -> (char list * char list) option -> (char list * char list)
  option

val high : Big_int_Z.big_int -> bool

val low : Big_int_Z.big_int -> bool

val pstr : char list -> (char list * char list) option

val int_part : char list -> (Big_int_Z.big_int * char list) option

val digits1 : char list -> char list option

val frac_exp : char list -> (bool * char list) option

val pnum : char list -> (json * char list) option

val lit0 : char list -> char list -> char list option

val opens : char -> bool

val pv : int -> char list -> (json * char list) option

val pel : int -> char list -> json list -> (json * char list) option

val pmem :
  int -> char list -> (string * json) list -> (json * char list) option

val jparse : string -> json option

val jval : ty -> json -> value option

val named : string -> (string * json) list -> (string * json) list

val json_fields :
  (string * ty) list -> (string * json) list -> value list option

val json_get : (string * ty) list -> string -> value list option

val hexd : int -> char

val esc_char0 : char -> char list

val str_chars : string -> char list

val val_chars : value -> char list

val mem_chars : string list -> value list -> char list

val json_enc : (string * ty) list -> value list -> string

val split_chars : char -> char list -> char list list

val split_ref : char -> string -> string list

val str_split : char -> string -> string list

val str_cut : char -> string -> string * string

val hexv0 : char -> int option

val dec_chars : bool -> char list -> char list

val url_dec_ref : bool -> string -> string

val url_dec : bool -> string -> string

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

val numbered : int -> 'a1 list -> (int * 'a1) list

val nonempty : string list -> string list

val form_pairs : string -> (string * string) list

val first_keys :
  string list -> (string * string) list -> (string * string) list

val lower_key : (string * string) -> string * string

val ltrim_chars : char list -> char list

val ltrim : string -> string

val cookie_piece : string -> (string * string) list

val cookie_pairs : (string * string) list -> (string * string) list

val hdr_facts : Big_int_Z.big_int -> (string * string) list -> string -> db

val max_words : int

val platform_names : string list

val message_facts :
  (string * ty list) list -> Big_int_Z.big_int -> Big_int_Z.big_int -> string
  -> db

type schema = { msgs : (string * ty list) list;
                exts : (string * ty list) list; contract : props;
                jsons : (string * (string * (string * ty) list)) list }

val last2 : value list -> ((value list * value) * value) option

val json_facts :
  (string * (string * (string * ty) list)) list -> string ->
  Big_int_Z.big_int -> value list -> db

val ext_facts :
  (string * ty list) list -> (string * (string * (string * ty) list)) list ->
  Big_int_Z.big_int -> string -> db

val expand_event : schema -> event -> db

val text_ok : value -> bool

val input_ok : reldecl list -> fact -> bool

val ev_rid : event -> Big_int_Z.big_int

val ev_time : event -> Big_int_Z.big_int

val contract_ok : props -> fact -> bool

val inputs_of : reldecl list -> schema -> event -> db

val c_int : Big_int_Z.big_int -> expr

val nonblank : string -> expr

val platform_props : props

val platform_props_for : reldecl list -> props

val no_input_props : reldecl list -> props -> bool

val add_name : rel -> string

val del_name : rel -> string

val rows_of : rel -> db -> db

val fact_in : fact -> db -> bool

val removed : rel -> db -> db -> db

val added : rel -> db -> db -> db

val snapshot_texts : rel -> db -> string list

val sync_texts : rel -> db -> db -> string list

val vals_in : value list -> value list list -> bool

val apply_text :
  rel -> ty list -> value list list -> string -> value list list

val wire_ok : rel -> ty list -> bool

val scope_vals : rel -> Big_int_Z.big_int -> db -> value list

val sees_in : value list -> int -> value list -> bool

val scoped : rel -> rel -> int -> Big_int_Z.big_int -> db -> db

val same_vals : value list -> value list -> bool

val view_rows : int -> value list -> db -> db

val rel_prep : rel -> db -> db -> ((db * db) * db) * db

val conn_scope :
  rel -> Big_int_Z.big_int -> db -> db -> (value list * value list) * bool

val conn_sync :
  rel -> int -> ((value list * value list) * bool) -> (((db * db) * db) * db)
  -> string list

val import_rule : rel -> rel -> string list -> rule

val next_wf : reldecl list -> (rel * prop) -> bool

val next_ok : prog -> props -> props -> bool

type query = rel * tm option list

val hor : lit list -> hf -> hf

val hand : lit list -> hf

val implied : (tm * tm) list -> hf -> hf

val nmap : (string -> atom) -> tmap

val pat_eqs_n : (string -> atom) -> int -> int -> pat list -> hf list

val inst_hyps_n :
  (string -> atom) -> props -> int -> rel -> pat list -> hf list

val body_hyps_n : (string -> atom) -> props -> int -> literal list -> hf list

val head_eqs_n :
  (string -> atom) -> (int -> atom) -> int -> expr list -> hf list

val pat_arg : (string -> atom) -> pat -> tm option

val neg_queries : (string -> atom) -> literal list -> query list

val numbered_from : 'a1 list -> (int * 'a1) list

val pairs_of0 : 'a1 list -> ('a1 * 'a1) list

val known_keys : (rel * int list) list -> rel -> int list list

val col_pair : int -> int -> int -> tm * tm

val key_hyps : (rel * int list) list -> (rel * pat list) list -> hf list

val query_eqs : int -> tm option list -> (tm * tm) list

val inst_query_hyps : (rel * pat list) list -> query list -> hf list

val cover_eqs : tm option list -> tm option list -> (tm * tm) list option

val cover_hyps : query list -> hf list

val first_vars : pat list -> (string * int) list

val fv_map : int -> (string * int) list -> tmap

val match_conds :
  int -> int -> (string * int) list -> pat list -> (tm * tm) list

val head_q : tmap -> expr -> tm option option

val all_some : 'a1 option list -> 'a1 list option

val guards_of : literal list -> expr list option

val closure_of : rule -> ((rel * pat list) * expr list) option

val closure_entry :
  int -> rel -> pat list -> rule -> ((query * (tm * tm) list) * tm list)
  option

val closures :
  rule list -> (rel * pat list) list -> ((query * (tm * tm) list) * tm list)
  list

val closure_hyps : int -> ((query * (tm * tm) list) * tm list) list -> hf list

val pair_aenv :
  reldecl list -> ctx -> ctx -> (rel * pat list) list -> rel -> int -> aenv

val unop_eq_dec0 : unop -> unop -> bool

val binop_eq_dec0 : binop -> binop -> bool

val expr_eq_dec : expr -> expr -> bool

val expr_vars : expr -> string list

val restrict : ctx -> expr -> ctx

val same_col_hyps : ctx -> ctx -> rule -> rule -> int -> hf list

val binds : literal list -> (string * expr) list

val same_bind_hyps : ctx -> ctx -> rule -> rule -> hf list

val enum_step : string -> string -> expr

val enum_shape : expr -> bool

val path_of : string -> expr -> bool list option

val ins1 : literal list -> (string * expr) list

val vars_eq : ctx -> expr -> (tm * tm) list

val reads_same : ctx -> ctx -> expr -> bool

val at_eq : string -> string -> hf

val same_pos_hyps : ctx -> ctx -> rule -> rule -> hf list

val key_pair0 :
  reldecl list -> props -> (rel * int list) list -> rule list -> int list ->
  rule -> rule -> lit list option

val neg_rels : literal list -> rel list

val closure_rules : literal list -> literal list -> rule list -> rule list

val key_pair :
  reldecl list -> props -> (rel * int list) list -> rule list -> int list ->
  rule -> rule -> lit list option

val head_const : rule -> int -> value option

val const_clash : int list -> rule -> rule -> bool

val tri_ok : (rule -> rule -> bool) -> rule list -> bool

val key_pair_ok :
  reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
  list -> rule -> rule -> bool

val key_rules_pairs_ok :
  reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
  list -> rule list -> bool

val agg_key_ok : rel -> int list -> rule list -> bool

val key_rules_ok :
  reldecl list -> props -> (rel * int list) list -> rule list -> rel -> int
  list -> rule list -> bool

val single_rels : rel list

val pos_keys : (rel * int list) list

val platform_keys : schema -> (rel * int list) list

val upre : string

val pre_of : string -> string -> bool

val rn_expr : expr -> expr

val rn_pat : pat -> pat

val rn_lit : literal -> literal

val names_ok : (string -> bool) -> expr -> bool

val pat_ok : (string -> bool) -> pat -> bool

val lit_ok : (string -> bool) -> literal -> bool

val plain_name : string -> bool

val lit_binds : literal -> string list

val head_eqs_lits :
  string list -> pat list -> expr list -> ty list -> literal list

val view_rules : rule list -> rel -> rule list

val derived_rel : reldecl list -> rel -> bool

val read_through :
  reldecl list -> rule list -> rel -> rel -> pat list -> (rule list * ty
  list) option

val unfold_body :
  reldecl list -> rule list -> rel -> string list -> literal list -> literal
  list list option

val unfold_rules : reldecl list -> rule list -> rule -> rule list

val role_of : reldecl list -> rel -> role option

val unfolded : prog -> rule list

val derived_keys_ok :
  prog -> props -> (rel * int list) list -> (rel * int list) list -> bool

val state_keys_ok :
  prog -> props -> (rel * int list) list -> (rel * int list) list -> bool

val value_ty : value -> ty option

val tdef : aenv -> tm -> ty option

val args_eqb : tm option list -> tm option list -> bool

val q_eqb : query -> query -> bool

val qfind : query list -> query -> int -> int option

val qadd : query list -> query -> int * query list

val base_ty : ty -> bool

val pos_of : string -> pat list -> int -> int option

val wext : pat list -> int -> tmap -> tmap

val mw : tmap -> tmap -> tmap

val src_split : rel -> literal list -> (pat list * literal list) option

val is_pos : literal -> bool

val pvar_count : string -> pat list -> int

val ex_arg : tmap -> pat list -> pat -> tm option option

val neg_arg : tmap -> pat -> tm option option

val pos_pats : literal list -> pat list

val pos_first : literal list -> literal list

val fire_rest :
  tmap -> tmap -> pat list -> literal list -> query list -> (tm list * query
  list) option

val fire_src :
  rel -> int -> expr -> literal list -> (((string * int) list * (tm * tm)
  list) * literal list) option

val fire :
  rel -> int -> int -> rule -> query list -> (tm list * query list) option

val fires :
  rel -> int -> (rel * int) list -> rule list -> query list ->
  ((rule * int) * tm list) list * query list

val wit_ty : ty list option list -> int -> int -> ty option

val ans_aenv : ty list -> ty list option list -> int -> aenv

val gconds : aenv -> tm list -> gf

val answer_goal : aenv -> ((rule * int) * tm list) list -> gf

val answer_ok :
  reldecl list -> props -> rel -> int -> (rel * int) list -> rule list -> bool

val answer_case :
  reldecl list -> props -> rel -> int -> (rel * int) list -> rule list ->
  (lit list * query list) option

val answers_ok :
  prog -> props -> ((rel * int) * (rel * int) list) list -> bool

val lit_rels : literal list -> rel list

val reads : literal list -> rel list

val memr : rel list -> rel -> bool

val restrict_defs : rel list -> rule list -> rule list

val targeted : (rel * int) list -> rule -> bool

val ans_rels : rel -> (rel * int) list -> rule list -> rel list

val restrict_D : rel list -> reldecl list -> reldecl list

val restrict_I : rel list -> props -> props

val restrict_K : rel list -> (rel * int list) list -> (rel * int list) list

type oblig =
| OProp of reldecl list * props * rule * prop
| OPair of reldecl list * props * (rel * int list) list * rule list
   * int list * rule * rule
| OAns of reldecl list * props * rel * int * (rel * int) list * rule list

val ob_ok : oblig -> bool

val prop_ob : reldecl list -> props -> rule -> prop -> oblig

val pair_ob :
  reldecl list -> props -> (rel * int list) list -> rule list -> int list ->
  rule -> rule -> oblig

val ans_ob :
  reldecl list -> props -> rel -> int -> (rel * int) list -> rule list ->
  oblig

type cache = oblig -> bool option

val cached : cache -> oblig -> bool

val props_ok_c : cache -> prog -> props -> bool

val next_ok_c : cache -> prog -> props -> props -> bool

val key_rules_ok_c :
  cache -> reldecl list -> props -> (rel * int list) list -> rule list -> rel
  -> int list -> rule list -> bool

val derived_keys_ok_c :
  cache -> prog -> props -> (rel * int list) list -> (rel * int list) list ->
  bool

val state_keys_ok_c :
  cache -> prog -> props -> (rel * int list) list -> (rel * int list) list ->
  bool

val answers_ok_c :
  cache -> prog -> props -> ((rel * int) * (rel * int) list) list -> bool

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

val gamma : reldecl list -> rel list -> aenv

val tm_bnd : int -> tm -> bool

val lit_tm0 : lit -> tm

val hf_bnd : int -> hf -> bool

val opt_bnd : int -> tm option -> bool

val typed : aenv -> tm -> bool

val entails : aenv -> hf list -> tm -> bool

val eq_entailed : aenv -> hf list -> tm -> tm -> bool

val pat_entailed : aenv -> hf list -> tm option list -> tm list -> bool

val no_let : expr -> bool

val trc : tmap -> expr -> tm option

val trcs : tmap -> expr list -> tm list option

val pats_ok0 : aenv -> hf list -> tmap -> pat list -> tm list -> bool

val covered : aenv -> hf list -> tmap -> pat list -> tm option list -> bool

val body_ok :
  aenv -> hf list -> sfact list -> spat list -> tmap -> literal list -> int
  list -> bool

val fresh_cols : int -> int -> tm list

val pat_hyps : int -> tm option list -> hf list

val pats_cover : tmap -> pat list -> tm option list -> bool

val atom_covered : tmap -> spat list -> rel -> pat list -> bool

val pf_hyp_ab : tmap -> spat list -> pf -> hf

val prop_hyps : props -> spat list -> rel -> tm list -> hf list

val bind_new :
  int -> int -> (string * tm) list -> pat list -> (string * tm) list * hf list

val neg_pat : (string * tm) list -> pat list -> tm option list option

val intro :
  reldecl list -> rel list -> sfact list -> spat list -> hf list ->
  (string * tm) list -> literal list -> ((((rel list * sfact list) * spat
  list) * hf list) * (string * tm) list) option

val head_hyps : (string * tm) list -> expr list -> tm list -> hf list

val made_by_rules : reldecl list -> rel -> bool

val lcheck :
  reldecl list -> props -> rule list -> rule list -> goal list -> cert -> rel
  list -> sfact list -> sfact list -> spat list -> hf list -> bool

type live = { lv_src : rel; lv_vars : string list; lv_conds : expr list;
              lv_deadline : expr; lv_trig : rel; lv_goals : goal list;
              lv_persist : cert; lv_due : cert }

val src_map : string list -> tmap

val trcs_all : tmap -> expr list -> tm list option

val start_kn : live -> sfact list

val live_ats : live -> rel list

val persist_goals : live -> goal list

val live_ok : reldecl list -> props -> prog -> live -> bool

type rlab = { lrow : bool; lcols : bool list }

type plab = { pkey : int option; pparts : (value * rlab) list; pdef : rlab }

type labeling = (rel * plab) list

val high0 : rlab

val plab_of : labeling -> rel -> plab

val lab_of : labeling -> rel -> rlab

val part_find : value -> (value * rlab) list -> rlab option

val hd_lab : bool list -> bool

val tl_lab : bool list -> bool list

val drop_lab : int -> bool list -> bool list

val const_low : (string -> bool) -> value -> bool

val low_e : (string -> bool) -> (string * bool) list -> expr -> bool

val meet_cols : bool list -> bool list -> bool list

val rlab_meet : rlab -> rlab -> rlab

val atom_lab : (string -> bool) -> plab -> pat list -> rlab

val pats_flow :
  (string -> bool) -> bool list -> (string * bool) list -> pat list ->
  (string * bool) list option

val neg_flow :
  (string -> bool) -> bool list -> (string * bool) list -> pat list -> bool

val body_flow :
  (string -> bool) -> labeling -> (string * bool) list -> literal list ->
  (string * bool) list option

val args_flow :
  (string -> bool) -> bool list -> (string * bool) list -> expr list -> bool

val head_flow :
  (string -> bool) -> bool list -> (string * bool) list -> rule -> bool

val rule_flow : (string -> bool) -> labeling -> rule -> bool

val lab_wf : reldecl list -> labeling -> bool

val flow_ok : (string -> bool) -> labeling -> prog -> bool

type typed0 = __

val cols_low : (string -> bool) -> bool list -> value list -> bool

val init_ok : (string -> bool) -> labeling -> db -> bool

val lits_ok : string list -> string -> bool

val opt_eqb : value option -> value option -> bool

val src_plab :
  (rel * int) list -> (rel * value) list -> (rel * value option) list ->
  ((rel * value option) * int) list -> reldecl -> plab

val bools_eqb : bool list -> bool list -> bool

val rlab_eqb : rlab -> rlab -> bool

val parts_eqb : (value * rlab) list -> (value * rlab) list -> bool

val plab_eqb : plab -> plab -> bool

val inputs_ok :
  reldecl list -> (rel * int) list -> (rel * value) list -> (rel * value
  option) list -> ((rel * value option) * int) list -> labeling -> bool

val sink_ok : labeling -> rel -> int list -> bool

val flow_check :
  string list -> (rel * int) list -> (rel * value) list -> (rel * value
  option) list -> ((rel * value option) * int) list -> labeling -> prog -> db
  -> rel -> int list -> bool

val step :
  (db -> db -> db -> bool) -> int -> prog -> db -> db -> (db * db) option

val after : db -> (db * db) option -> db

val db_eqb : db -> db -> bool

val commit_count : db -> (db * db) option list -> int

type scoped_share = (rel * rel) * int

val open_texts : rel list -> db -> db -> string list

val scoped_def :
  scoped_share list -> db -> db -> Big_int_Z.big_int -> string list

val opt_map : ('a1 -> 'a2 option) -> 'a1 list -> 'a2 list

val lookup0 : rel -> (rel * 'a1) list -> 'a1 option

val view_info : db -> db -> rel -> rel * ((db * db) * bool)

val share_prep :
  (rel * ((db * db) * bool)) list -> db -> db -> scoped_share ->
  (((rel * rel) * int) * (((db * db) * db) * db)) option

val prep_view : (((rel * rel) * int) * (((db * db) * db) * db)) -> rel

val conn_texts :
  db -> db -> (rel * ((db * db) * bool)) list ->
  (((rel * rel) * int) * (((db * db) * db) * db)) list -> Big_int_Z.big_int
  -> string list

val share_fast :
  scoped_share list -> db -> db -> string list -> Big_int_Z.big_int list ->
  (Big_int_Z.big_int * string list) list

val share_all :
  rel list -> scoped_share list -> db -> db -> Big_int_Z.big_int list ->
  (Big_int_Z.big_int * string list) list

type pspec = (rel * int) list

val pcol : pspec -> rel -> int option

val part_of : pspec -> fact -> value option

val lit_atom : literal -> (rel * pat list) option

val body_var : pspec -> literal list -> string option option

val rule_local : pspec -> rule -> bool

val pos_rels : literal list -> rel list

val blocked : rel list -> rule -> bool

val live_step : rule list -> rel list -> rel list

val live_iter : int -> rule list -> rel list -> rel list

val all_rules : prog -> rule list

val state_rels : reldecl list -> rel list

val live0 : prog -> db -> rel list

val closed_b : rel list -> rule list -> bool

val body_rels0 : literal list -> rel list

val proj_head : pspec -> prog -> rel -> bool

val tick_local : pspec -> prog -> db -> bool

val part_restrict : pspec -> value -> db -> db

val inst_part : pspec -> rule -> env -> value option

val proj_sel : pspec -> (value option -> bool) -> db -> rule -> db

val proj_out : pspec -> prog -> (value option -> bool) -> db -> db

val tick_d : int -> prog -> db -> db -> (db * (db * db)) option

val step_d :
  (db -> db -> db -> bool) -> int -> prog -> db -> db -> db
  option * (db * db) option

val parts_of : pspec -> db -> value list option

val dirty : pspec -> db -> db -> value list option

val in_vals : value -> value list -> bool

val outside : pspec -> value list -> fact -> bool

val part_is : pspec -> value -> fact -> bool

val outside_sel : value list -> value option -> bool

val at_sel : value -> value option -> bool

val splice : pspec -> value list -> db -> (value * db) list -> db

val part_runs :
  int -> prog -> pspec -> value list -> db -> db ->
  (value * (db * (db * db))) list option

val resolve :
  (db -> db -> db -> bool) -> int -> prog -> pspec -> bool -> db -> db -> db
  -> db option -> (db * db) option -> (db * db) option option

val relax : literal list -> literal list

val relax_rule : rule -> rule

val glob_atoms : pspec -> literal list -> (rel * pat list) list

val rel_runs : db -> (rel * db) list

val rels_facts : (rel * db) list -> rel list -> db

val rule_src : (rel * db) list -> rule -> db

val differs : env -> db -> db -> (rel * pat list) -> bool

val inst_val : pspec -> rule -> env -> value list option

val is_nil : 'a1 list -> bool

val opt_cat : value list option -> value list option -> value list option

val rule_sel :
  pspec -> (rel * db) list -> db -> db -> rule -> (rel * pat list) list ->
  value list option

val changed : db -> db -> rel list

val plan :
  pspec -> (rule * (rel * pat list) list) list -> db list -> db -> db ->
  value list option

val prep : pspec -> prog -> (rule * (rel * pat list) list) list

val has_glob : pspec -> rule -> bool

val crels : pspec -> prog -> rel list

val no_part : pspec -> fact -> bool

val parts_in : pspec -> db -> value list

val proj_parts : pspec -> prog -> db -> value list

val quiet_glob : int -> prog -> pspec -> db -> (db * value list) option

val part_filter_go :
  pspec -> (value option -> bool) -> rel -> int option -> db -> db

val part_filter : pspec -> (value option -> bool) -> db -> db

val globals_of : pspec -> db -> db

val quiet_part : int -> prog -> pspec -> rel list -> value -> db -> bool * db

val keep_in : pspec -> value list -> fact -> bool

val sel_in : value list -> value option -> bool

val pl_tick :
  int -> prog -> pspec -> (rule * (rel * pat list) list) list -> bool -> bool
  -> (db * value list) option -> (value * (bool * db)) list -> db -> db ->
  value list option * (db * db) option

val rfacts : rmap -> rel -> fact list

val rm_set : rmap -> rel -> fact list -> rmap

val rm_clear : rel list -> rmap -> rmap

val facts_eqb : fact list -> fact list -> bool

val nonempty0 : 'a1 list -> bool

module EntryOrder :
 sig
  type t = value * rentry

  val leb : t -> t -> bool
 end

module EntrySort :
 sig
  val merge :
    (value * rentry) list -> (value * rentry) list -> (value * rentry) list

  val merge_list_to_stack :
    (value * rentry) list option list -> (value * rentry) list ->
    (value * rentry) list option list

  val merge_stack : (value * rentry) list option list -> (value * rentry) list

  val iter_merge :
    (value * rentry) list option list -> (value * rentry) list ->
    (value * rentry) list

  val sort : (value * rentry) list -> (value * rentry) list

  val flatten_stack :
    (value * rentry) list option list -> (value * rentry) list
 end

val rm_facts : (rel -> bool) -> rmap -> db

type splan = { sp_rules : rule list; sp_reads : rel list;
               sp_heads : rel list; sp_ix : rel list; sp_own : bool;
               sp_all : rel list; sp_cix : (rel * int list) list }

val ins_rel : rel -> rel list -> rel list

val sort_rels : rel list -> rel list

val bound_pos : string list -> pat list -> int -> int list

val body_cols :
  string list -> int option -> literal list -> (rel * int list) list

val head_vars : rule -> string list

val rule_cols : rule -> (rel * int list) list

val cols_worth : int list -> bool

val cols_prefix : int list -> int list

val dedup_rc : (rel * int list) list -> (rel * int list) list

val rules_cix : rule list -> (rel * int list) list

val splan_of : rule list -> splan

val sp_index : splan -> rmap -> rmap

val stratum_m : int -> splan -> rmap -> rmap option

type rset = RSet.t

val rs_mem : rel -> rset -> bool

val rs_add_all : rel list -> rset -> rset

val rs_of : rel list -> rset

val dirty_in : rset option -> rel list -> bool

val run_strata_c : int -> splan list -> rset option -> rmap -> rmap option

val keep_of : rule -> (string list * literal list) option

val is_neg : literal -> bool

val cand_rules : rel -> string list -> literal list -> rule list

type kmode =
| KAll
| KAnti of rule list
| KScan

type nplan = { np_rel : rel; np_keeps : (string list * literal list) list;
               np_gens : rule list; np_mode : kmode }

val mode_of : rel -> (string list * literal list) list -> kmode

val nplan_of : rule list -> rel -> nplan

val keep_holds : rmap -> fact -> (string list * literal list) -> bool

val in_rmap : rmap -> fact -> bool

val rel_delta : rmap -> nplan -> db * db

val next_one :
  rmap -> (((rmap * db) * db) * rel list) -> nplan ->
  ((rmap * db) * db) * rel list

val next_step : rmap -> nplan list -> rmap -> ((rmap * db) * db) * rel list

type pstate = { ps_map : rmap; ps_dirty : rel list option }

val pst_init : db -> pstate

type iplan = { ip_prog : prog; ip_ok : bool; ip_strata : splan list;
               ip_hs : rel list; ip_nh : rel list; ip_next : nplan list;
               ip_nix : rel list; ip_outs : rel list }

val strata_sep : rule list list -> rel list -> bool

val uniq : rel list -> rel list

val iplan_of : prog -> iplan

val fact_rels : db -> rel list

val pst_db : iplan -> pstate -> db

val itick_full :
  iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option

val itick_ok : iplan -> pstate -> db -> bool

val junk_of : iplan -> pstate -> rel list

val itick_go :
  iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option

val itick : iplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option

val escoped : string list -> expr -> bool

val bscoped : string list -> literal list -> string list option

val hpat : expr -> pat

val rule_scoped : rule -> bool

val ivm_ok : rule -> bool

val evd_c :
  (env -> rel -> pat list -> fact list) -> db -> int option -> literal list
  -> env -> env list

val cands_rm : rmap -> env -> rel -> pat list -> fact list

val bound_cols : env -> pat list -> int -> int list * value list

val cands_c : rmap -> env -> rel -> pat list -> fact list

val cUd : rmap -> rmap -> env -> rel -> pat list -> fact list

val dl_map : db -> rel list -> rmap

val eval_body_c :
  (env -> rel -> pat list -> fact list) -> literal list -> env -> env list

val dl1 : rmap -> rmap -> rel -> db

val recheck_m : rmap -> rule -> fact -> bool

val cand_rule_s :
  (env -> rel -> pat list -> fact list) -> db -> rel list -> rule -> db

val ivm_agg_ok : rule -> bool

val grp_vals : env list -> rule -> expr -> value list -> value list

val grp_fact : rel -> value list -> value list -> db

val regroup_m : rmap -> rule -> expr -> value list -> db

val key_set : db -> ValueSet.t

val ivm_agg_out_cs : rmap -> rule -> expr -> db -> db -> db

val slot_of : string list -> string -> int option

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

val ceval : value list -> cexpr -> value option

val cexp : string list -> expr -> cexpr

val ceval_list : value list -> cexpr list -> value list option

type colop =
| OSkip
| OConst of value
| OSlot of int
| OBind

val exec_cols : colop list -> value list -> value list -> value list option

val ccols : string list -> pat list -> colop list * string list

type kref =
| KNone
| KConst of value
| KSlot of int
| K2 of kref * kref

val kval : value list -> kref -> value option

val kval2 : value list -> kref -> value option

val pkref : string list -> pat -> kref

val ckey : rel list -> string list -> rel -> pat list -> kref

type pstep =
| PScan of rel * kref * colop list
| PNot of rel * kref * colop list
| PLet of cexpr
| PIf of cexpr
| PIn of cexpr

type pplan = pstep list

val pcands : rmap -> value list -> rel -> kref -> fact list

val matches_c : rel -> colop list -> value list -> fact -> bool

val exec : rmap -> pplan -> value list -> value list list

val cbody : rel list -> string list -> literal list -> pplan * string list

type prule = { pr_head : rel; pr_copy : (rel * int) option; pr_plan : 
               pplan; pr_args : cexpr list; pr_agg : cexpr option;
               pr_ivm : bool; pr_join : bool }

val compile_rule : rule -> prule

val heads_out : prule -> value list list -> db

type rstep =
| RScan of rel * rentry option * kref * colop list
| RNot of rel * rentry option * kref * colop list
| RLet of cexpr
| RIf of cexpr
| RIn of cexpr

val resolve_plan : rmap -> pplan -> rstep list

val ecands : rentry option -> value list -> rel -> kref -> fact list

val rexec : rstep list -> value list -> value list list

val entry_empty : rentry option -> bool

val rp_empty : rstep list -> bool

val plan_out : rmap -> prule -> db

type xstep =
| XScan of rel * kref * bool * colop list
| XNot of rel * kref * bool * colop list
| XLet of cexpr
| XIf of cexpr
| XIn of cexpr

val xcands : index -> db -> value list -> rel -> kref -> bool -> fact list

val xexec : index -> db -> xstep list -> value list -> value list list

val xbody :
  rel list -> rel list -> string list -> literal list -> xstep list * string
  list

type xrule = { xr_rule : rule; xr_plan : xstep list; xr_args : cexpr list;
               xr_agg : cexpr option }

val xcompile : rel list -> rel list -> rule -> xrule

val xheads : xrule -> value list list -> db

val xout : index -> db -> xrule -> db

val xfall : xstep list -> rel list

val xlean : rule list -> rel list -> xrule -> bool

type srule = { sr_x : xrule; sr_frozen : bool; sr_linear : bool;
               sr_lean : bool }

val scompile : rule list -> rel list -> rel list -> rule -> srule

val contrib_x : index -> db -> db option -> db -> srule -> db option

val sn_stepx :
  (srule -> db option) -> ((db * bool) * db) -> srule -> (db * bool) * db

val sat_split_x :
  int -> index -> srule list -> db -> db option -> db -> db option

val saturate_x : int -> rule list -> db -> db option

val stratum_mp : int -> splan -> prule list -> rmap -> rmap option

val run_strata_cp :
  int -> (splan * prule list) list -> rset option -> rmap -> rmap option

val plans_of : splan list -> (splan * prule list) list

module NatOT :
 sig
  type t = int

  val compare : int -> int -> comparison

  val eq_dec : int -> int -> bool
 end

module NatSet :
 sig
  module Raw :
   sig
    type elt = int

    type tree =
    | Leaf
    | Node of Color.t * tree * int * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : int -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : int list -> tree -> int list

    val elements : tree -> int list

    val rev_elements_aux : int list -> tree -> int list

    val rev_elements : tree -> int list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      int -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> int -> tree -> bool

    val subsetr : (tree -> bool) -> int -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> int -> tree -> tree

    val rbal : tree -> int -> tree -> tree

    val rbal' : tree -> int -> tree -> tree

    val lbalS : tree -> int -> tree -> tree

    val rbalS : tree -> int -> tree -> tree

    val ins : int -> tree -> tree

    val add : int -> tree -> tree

    val append : tree -> tree -> tree

    val del : int -> tree -> tree

    val remove : int -> tree -> tree

    val delmin : tree -> elt -> tree -> elt * tree

    val remove_min : tree -> (elt * tree) option

    val bogus : tree * elt list

    val treeify_zero : elt list -> tree * elt list

    val treeify_one : elt list -> tree * elt list

    val treeify_cont :
      (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
      list -> tree * elt list

    val treeify_aux : bool -> Big_int_Z.big_int -> elt list -> tree * elt list

    val plength_aux : elt list -> Big_int_Z.big_int -> Big_int_Z.big_int

    val plength : elt list -> Big_int_Z.big_int

    val treeify : elt list -> tree

    val filter_aux : (elt -> bool) -> tree -> int list -> int list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> int list -> int list -> int list * int list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list : int list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : int -> tree -> bool

    val gtb_tree : int -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = int

          val compare : int -> int -> comparison

          val eq_dec : int -> int -> bool
         end

        module TO :
         sig
          type t = int

          val compare : int -> int -> comparison

          val eq_dec : int -> int -> bool
         end
       end

      val eq_dec : int -> int -> bool

      val lt_dec : int -> int -> bool

      val eqb : int -> int -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = int

            val compare : int -> int -> comparison

            val eq_dec : int -> int -> bool
           end

          module TO :
           sig
            type t = int

            val compare : int -> int -> comparison

            val eq_dec : int -> int -> bool
           end
         end

        val eq_dec : int -> int -> bool

        val lt_dec : int -> int -> bool

        val eqb : int -> int -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase : (tree -> int -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1

    val rrcase :
      (tree -> int -> tree -> int -> tree -> 'a1) -> (tree -> 'a1) -> tree ->
      'a1

    val rrcase' :
      (tree -> int -> tree -> int -> tree -> 'a1) -> (tree -> 'a1) -> tree ->
      'a1
   end

  module E :
   sig
    type t = int

    val compare : int -> int -> comparison

    val eq_dec : int -> int -> bool
   end

  type elt = int

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val mk_opt_t : (elt * Raw.t) option -> (elt * t) option

  val remove_min : t_ -> (elt * t) option
 end

type rdmap = int list RMap.t

val rd_get : rdmap -> rel -> int list

val rd_add1 : int -> rdmap -> rel -> rdmap

val readers_go : int -> (splan * prule list) list -> rdmap -> rdmap

val readers_of : (splan * prule list) list -> rdmap

val keep_holds_x :
  rel list -> rel list -> rmap -> fact -> (string list * literal list) -> bool

type cnplan = { cn_np : nplan; cn_gens : prule list; cn_cands : prule list;
                cn_keeps : ((rel list * rel list) * (string list * literal
                           list)) list }

val cnplan_of : nplan -> cnplan

val rel_delta_c : rmap -> cnplan -> db * db

val next_one_c :
  rmap -> (((rmap * db) * db) * rel list) -> cnplan ->
  ((rmap * db) * db) * rel list

type cplan = { cp_ip : iplan; cp_strata : (splan * prule list) list;
               cp_rd : rdmap; cp_next : cnplan list; cp_hset : rset }

val cplan_of : prog -> cplan

val itick_ok_c : cplan -> pstate -> db -> bool

val citick_go :
  cplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option

val citick :
  cplan -> int -> pstate -> db -> (((pstate * db) * db) * db) option

type keys = (int * kref) list

type gstep =
| GScan of rel * keys * colop list
| GNot of rel * keys * colop list
| GLet of cexpr
| GIf of cexpr
| GIn of cexpr

type gplan = gstep list

val avail : string list -> int -> pat list -> keys

val gbody :
  (rel -> keys -> keys) -> string list -> literal list -> gplan * string list

val rm_add_s : db -> rmap -> rmap

val rm_out : rel list -> db -> rmap -> rmap

val old_out : rmap -> rel list -> db

val ivm_out_cs2 : rmap -> rule list -> db -> db -> db

val agg_one : rule list -> bool

val at_least : int -> 'a1 list -> bool

val ivm_min : int

val ivm_ratio : int

val ivm_enabled : bool

val sp_ivm_p : splan -> prule list -> bool

val stratum_ivm :
  int -> splan -> prule list -> rmap -> rset -> rmap -> (rel -> db) -> rmap
  option

val cfind : rel -> (rel * db) list -> db option

val cdl : rmap -> rmap -> (rel * db) list -> rel -> db

val dl1s : rmap -> rmap -> rel -> db

val np_reads : nplan -> rel list

val skip_q : rmap -> rel list -> rmap -> nplan -> bool

val nskip : rmap option -> pstate -> rmap -> nplan -> bool

val ds_add1 : rdmap -> rel -> NatSet.t -> NatSet.t

val ds_add : rdmap -> rel list -> NatSet.t -> NatSet.t

val ds_of : rdmap -> rset -> NatSet.t

val run_strata_ivm_r :
  int -> rdmap -> int -> (splan * prule list) list -> NatSet.t -> rset ->
  rmap -> rmap -> (rel * db) list -> rmap option

val next_step_qc :
  (nplan -> bool) -> rmap -> cnplan list -> rmap -> ((rmap * db) * db) * rel
  list

val citick_go_ivm :
  cplan -> rmap option -> int -> pstate -> db ->
  ((((pstate * db) * db) * db) * rmap) option

val citick_ivm :
  cplan -> rmap option -> int -> pstate -> db ->
  ((((pstate * db) * db) * db) * rmap option) option

module NatOTF :
 sig
  type t = int

  val compare : int -> int -> int compare0

  val eq_dec : int -> int -> bool
 end

module NMap :
 sig
  module E :
   sig
    type t = int

    val compare : int -> int -> int compare0

    val eq_dec : int -> int -> bool
   end

  module Raw :
   sig
    type key = int

    type 'elt tree =
    | Leaf
    | Node of 'elt tree * key * 'elt * 'elt tree * Z_as_Int.t

    val tree_rect :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val tree_rec :
      'a2 -> ('a1 tree -> 'a2 -> key -> 'a1 -> 'a1 tree -> 'a2 -> Z_as_Int.t
      -> 'a2) -> 'a1 tree -> 'a2

    val height : 'a1 tree -> Z_as_Int.t

    val cardinal : 'a1 tree -> int

    val empty : 'a1 tree

    val is_empty : 'a1 tree -> bool

    val mem : int -> 'a1 tree -> bool

    val find : int -> 'a1 tree -> 'a1 option

    val create : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val assert_false : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val bal : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    val add : key -> 'a1 -> 'a1 tree -> 'a1 tree

    val remove_min :
      'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree * (key * 'a1)

    val merge : 'a1 tree -> 'a1 tree -> 'a1 tree

    val remove : int -> 'a1 tree -> 'a1 tree

    val join : 'a1 tree -> key -> 'a1 -> 'a1 tree -> 'a1 tree

    type 'elt triple = { t_left : 'elt tree; t_opt : 'elt option;
                         t_right : 'elt tree }

    val t_left : 'a1 triple -> 'a1 tree

    val t_opt : 'a1 triple -> 'a1 option

    val t_right : 'a1 triple -> 'a1 tree

    val split : int -> 'a1 tree -> 'a1 triple

    val concat : 'a1 tree -> 'a1 tree -> 'a1 tree

    val elements_aux : (key * 'a1) list -> 'a1 tree -> (key * 'a1) list

    val elements : 'a1 tree -> (key * 'a1) list

    val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

    type 'elt enumeration =
    | End
    | More of key * 'elt * 'elt tree * 'elt enumeration

    val enumeration_rect :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val enumeration_rec :
      'a2 -> (key -> 'a1 -> 'a1 tree -> 'a1 enumeration -> 'a2 -> 'a2) -> 'a1
      enumeration -> 'a2

    val cons : 'a1 tree -> 'a1 enumeration -> 'a1 enumeration

    val equal_more :
      ('a1 -> 'a1 -> bool) -> int -> 'a1 -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_cont :
      ('a1 -> 'a1 -> bool) -> 'a1 tree -> ('a1 enumeration -> bool) -> 'a1
      enumeration -> bool

    val equal_end : 'a1 enumeration -> bool

    val equal : ('a1 -> 'a1 -> bool) -> 'a1 tree -> 'a1 tree -> bool

    val map : ('a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val mapi : (key -> 'a1 -> 'a2) -> 'a1 tree -> 'a2 tree

    val map_option : (key -> 'a1 -> 'a2 option) -> 'a1 tree -> 'a2 tree

    val map2_opt :
      (key -> 'a1 -> 'a2 option -> 'a3 option) -> ('a1 tree -> 'a3 tree) ->
      ('a2 tree -> 'a3 tree) -> 'a1 tree -> 'a2 tree -> 'a3 tree

    val map2 :
      ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 tree -> 'a2 tree -> 'a3
      tree

    module Proofs :
     sig
      module MX :
       sig
        module TO :
         sig
          type t = int
         end

        module IsTO :
         sig
         end

        module OrderTac :
         sig
         end

        val eq_dec : int -> int -> bool

        val lt_dec : int -> int -> bool

        val eqb : int -> int -> bool
       end

      module PX :
       sig
        module MO :
         sig
          module TO :
           sig
            type t = int
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : int -> int -> bool

          val lt_dec : int -> int -> bool

          val eqb : int -> int -> bool
         end
       end

      module L :
       sig
        module MX :
         sig
          module TO :
           sig
            type t = int
           end

          module IsTO :
           sig
           end

          module OrderTac :
           sig
           end

          val eq_dec : int -> int -> bool

          val lt_dec : int -> int -> bool

          val eqb : int -> int -> bool
         end

        module PX :
         sig
          module MO :
           sig
            module TO :
             sig
              type t = int
             end

            module IsTO :
             sig
             end

            module OrderTac :
             sig
             end

            val eq_dec : int -> int -> bool

            val lt_dec : int -> int -> bool

            val eqb : int -> int -> bool
           end
         end

        type key = int

        type 'elt t = (int * 'elt) list

        val empty : 'a1 t

        val is_empty : 'a1 t -> bool

        val mem : key -> 'a1 t -> bool

        val find : key -> 'a1 t -> 'a1 option

        val add : key -> 'a1 -> 'a1 t -> 'a1 t

        val remove : key -> 'a1 t -> 'a1 t

        val elements : 'a1 t -> 'a1 t

        val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

        val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool

        val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

        val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

        val option_cons :
          key -> 'a1 option -> (key * 'a1) list -> (key * 'a1) list

        val map2_l :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a3 t

        val map2_r :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a2 t -> 'a3 t

        val map2 :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

        val combine : 'a1 t -> 'a2 t -> ('a1 option * 'a2 option) t

        val fold_right_pair :
          ('a1 -> 'a2 -> 'a3 -> 'a3) -> ('a1 * 'a2) list -> 'a3 -> 'a3

        val map2_alt :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t ->
          (key * 'a3) list

        val at_least_one :
          'a1 option -> 'a2 option -> ('a1 option * 'a2 option) option

        val at_least_one_then_f :
          ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 option -> 'a2
          option -> 'a3 option
       end

      val fold' : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 tree -> 'a2 -> 'a2

      val flatten_e : 'a1 enumeration -> (key * 'a1) list
     end
   end

  type 'elt bst =
    'elt Raw.tree
    (* singleton inductive, whose constructor was Bst *)

  val this : 'a1 bst -> 'a1 Raw.tree

  type 'elt t = 'elt bst

  type key = int

  val empty : 'a1 t

  val is_empty : 'a1 t -> bool

  val add : key -> 'a1 -> 'a1 t -> 'a1 t

  val remove : key -> 'a1 t -> 'a1 t

  val mem : key -> 'a1 t -> bool

  val find : key -> 'a1 t -> 'a1 option

  val map : ('a1 -> 'a2) -> 'a1 t -> 'a2 t

  val mapi : (key -> 'a1 -> 'a2) -> 'a1 t -> 'a2 t

  val map2 :
    ('a1 option -> 'a2 option -> 'a3 option) -> 'a1 t -> 'a2 t -> 'a3 t

  val elements : 'a1 t -> (key * 'a1) list

  val cardinal : 'a1 t -> int

  val fold : (key -> 'a1 -> 'a2 -> 'a2) -> 'a1 t -> 'a2 -> 'a2

  val equal : ('a1 -> 'a1 -> bool) -> 'a1 t -> 'a1 t -> bool
 end

type imap = rentry NMap.t

type itab = { it_ids : int RMap.t; it_next : int }

val tid : itab -> rel -> int option

val ifind : itab -> imap -> rel -> rentry option

val ientry_facts : rentry option -> fact list

val iget : imap -> int -> fact list

val tget : itab -> rel -> itab * int

val iset : itab -> imap -> rel -> rentry -> itab * imap

val iset_id : imap -> int -> rentry -> imap

val imerge : (itab * imap) -> (value * fact list) -> itab * imap

val iadd : db -> (itab * imap) -> itab * imap

val iclear : int list -> imap -> imap

val iindex1 : imap -> int -> imap

val iindex : int list -> imap -> imap

val iindex_cols1 : imap -> (int * int list) -> imap

val iindex_cols : (int * int list) list -> imap -> imap

val tcix : itab -> (rel * int list) list -> (int * int list) list option

val tids : itab -> rel list -> int list option

val ilook : itab -> imap -> rel -> int option -> rentry option

type istep =
| IScan of rel * int option * kref * colop list
| INot of rel * int option * kref * colop list
| ILet of cexpr
| IIf of cexpr
| IIn of cexpr

val istep_of : itab -> pstep -> istep

type iprule = { ipr_pr : prule; ipr_steps : istep list; ipr_copy : int option }

val iprule_of : itab -> prule -> iprule

val iresolve : itab -> imap -> istep list -> rstep list

val plan_out_i : itab -> imap -> iprule -> db

type isplan = { is_sp : splan; is_prs : prule list; is_iprs : iprule list;
                is_heads : int list; is_ix : int list; is_all : int list;
                is_hrd : (int * int list) list; is_cix : (int * int list) list }

val isplan_of : itab -> rdmap -> (splan * prule list) -> isplan option

val istratum : int -> isplan -> itab -> imap -> (itab * imap) option

val ds_addl : int list -> NatSet.t -> NatSet.t

val irun :
  int -> int -> isplan list -> NatSet.t -> itab -> imap -> (itab * imap)
  option

val efirst : rentry option -> value -> fact list

val cands_f :
  (rel -> rentry option) -> rel list -> rel list -> db -> env -> rel -> pat
  list -> fact list

val eval_body_f :
  (rel -> rentry option) -> rel list -> rel list -> db -> literal list -> env
  -> env list

val alook : itab -> imap -> (rel * int option) list -> rel -> rentry option

val ids_of : itab -> rel list -> (rel * int option) list

val keep_holds_i :
  itab -> imap -> (rel * int option) list -> rel list -> rel list -> fact ->
  (string list * literal list) -> bool

val in_imap : itab -> imap -> rel -> int option -> fact -> bool

type icnplan = { icn_cn : cnplan; icn_id : int option;
                 icn_gens : iprule list; icn_cands : iprule list;
                 icn_keeps : (((rel list * rel list) * (string list * literal
                             list)) * (rel * int option) list) list;
                 icn_reads : (rel * int option) list }

val icnplan_of : itab -> cnplan -> icnplan

val rel_delta_i : itab -> imap -> icnplan -> db * db

val next_one_i :
  imap -> ((((itab * imap) * db) * db) * rel list) -> icnplan ->
  (((itab * imap) * db) * db) * rel list

val skip_qi : itab -> imap -> rel list -> imap -> icnplan -> bool

val next_step_qi :
  (icnplan -> bool) -> itab -> imap -> icnplan list -> imap ->
  (((itab * imap) * db) * db) * rel list

val iclear_n : itab -> rel list -> imap -> itab * imap

val tab_empty : itab

val tab_of : rel list -> itab

val osequence : 'a1 option list -> 'a1 list option

type icplan = { ic_cp : cplan; ic_T0 : itab; ic_isps : isplan list;
                ic_icns : icnplan list; ic_nix : int list;
                ic_outs : int list; ic_ok : bool }

val cp_rels : cplan -> rel list

val icplan_of : cplan -> icplan

val citick_go_id :
  icplan -> imap option -> int -> itab -> imap -> rel list -> db ->
  ((((((itab * imap) * rel list) * db) * db) * db) * imap) option

val iconv_step : (itab * imap) -> (value * rentry) -> itab * imap

val iconv : itab -> imap -> rmap -> itab * imap

type carry =
| CNone0
| COld of pstate * rmap option
| CId of itab * imap * rel list * imap option

type ist = { ist_cplan : cplan; ist_icp : icplan; ist_fuel : int;
             ist_wf : bool; ist_db : db; ist_c : carry }

val ist_plan : ist -> iplan

val ist_prog : ist -> prog

val ist_new : int -> prog -> db -> ist

val ist_with : ist -> db -> ist

val ist_carried : ist -> bool

val ist_start : ist -> (pstate * rmap option) option

val ist_full : ist -> db -> (((ist * db) * db) * db) option

val apply_delta : db -> db -> db -> db

val ist_carry : icplan -> pstate -> rmap option -> carry

val itick_ok_ci : cplan -> db -> bool

val ist_tick : ist -> db -> (((ist * db) * db) * db) option

module ZOT :
 sig
  type t = Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module ZSet :
 sig
  module Raw :
   sig
    type elt = Big_int_Z.big_int

    type tree =
    | Leaf
    | Node of Color.t * tree * Big_int_Z.big_int * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : Big_int_Z.big_int -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux :
      Big_int_Z.big_int list -> tree -> Big_int_Z.big_int list

    val elements : tree -> Big_int_Z.big_int list

    val rev_elements_aux :
      Big_int_Z.big_int list -> tree -> Big_int_Z.big_int list

    val rev_elements : tree -> Big_int_Z.big_int list

    val cardinal : tree -> int

    val maxdepth : tree -> int

    val mindepth : tree -> int

    val for_all : (elt -> bool) -> tree -> bool

    val exists_ : (elt -> bool) -> tree -> bool

    type enumeration =
    | End
    | More of elt * tree * enumeration

    val cons : tree -> enumeration -> enumeration

    val compare_more :
      Big_int_Z.big_int -> (enumeration -> comparison) -> enumeration ->
      comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> Big_int_Z.big_int -> tree -> bool

    val subsetr : (tree -> bool) -> Big_int_Z.big_int -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> Big_int_Z.big_int -> tree -> tree

    val rbal : tree -> Big_int_Z.big_int -> tree -> tree

    val rbal' : tree -> Big_int_Z.big_int -> tree -> tree

    val lbalS : tree -> Big_int_Z.big_int -> tree -> tree

    val rbalS : tree -> Big_int_Z.big_int -> tree -> tree

    val ins : Big_int_Z.big_int -> tree -> tree

    val add : Big_int_Z.big_int -> tree -> tree

    val append : tree -> tree -> tree

    val del : Big_int_Z.big_int -> tree -> tree

    val remove : Big_int_Z.big_int -> tree -> tree

    val delmin : tree -> elt -> tree -> elt * tree

    val remove_min : tree -> (elt * tree) option

    val bogus : tree * elt list

    val treeify_zero : elt list -> tree * elt list

    val treeify_one : elt list -> tree * elt list

    val treeify_cont :
      (elt list -> tree * elt list) -> (elt list -> tree * elt list) -> elt
      list -> tree * elt list

    val treeify_aux : bool -> Big_int_Z.big_int -> elt list -> tree * elt list

    val plength_aux : elt list -> Big_int_Z.big_int -> Big_int_Z.big_int

    val plength : elt list -> Big_int_Z.big_int

    val treeify : elt list -> tree

    val filter_aux :
      (elt -> bool) -> tree -> Big_int_Z.big_int list -> Big_int_Z.big_int
      list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> Big_int_Z.big_int list -> Big_int_Z.big_int
      list -> Big_int_Z.big_int list * Big_int_Z.big_int list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list :
      Big_int_Z.big_int list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : Big_int_Z.big_int -> tree -> bool

    val gtb_tree : Big_int_Z.big_int -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = Big_int_Z.big_int

          val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

          val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
         end

        module TO :
         sig
          type t = Big_int_Z.big_int

          val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

          val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
         end
       end

      val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

      val lt_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

      val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = Big_int_Z.big_int

            val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

            val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
           end

          module TO :
           sig
            type t = Big_int_Z.big_int

            val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

            val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
           end
         end

        val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

        val lt_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

        val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase :
      (tree -> Big_int_Z.big_int -> tree -> 'a1) -> (tree -> 'a1) -> tree ->
      'a1

    val rrcase :
      (tree -> Big_int_Z.big_int -> tree -> Big_int_Z.big_int -> tree -> 'a1)
      -> (tree -> 'a1) -> tree -> 'a1

    val rrcase' :
      (tree -> Big_int_Z.big_int -> tree -> Big_int_Z.big_int -> tree -> 'a1)
      -> (tree -> 'a1) -> tree -> 'a1
   end

  module E :
   sig
    type t = Big_int_Z.big_int

    val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

    val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
   end

  type elt = Big_int_Z.big_int

  type t_ = Raw.t
    (* singleton inductive, whose constructor was Mkt *)

  val this : t_ -> Raw.t

  type t = t_

  val mem : elt -> t -> bool

  val add : elt -> t -> t

  val remove : elt -> t -> t

  val singleton : elt -> t

  val union : t -> t -> t

  val inter : t -> t -> t

  val diff : t -> t -> t

  val equal : t -> t -> bool

  val subset : t -> t -> bool

  val empty : t

  val is_empty : t -> bool

  val elements : t -> elt list

  val choose : t -> elt option

  val fold : (elt -> 'a1 -> 'a1) -> t -> 'a1 -> 'a1

  val cardinal : t -> int

  val filter : (elt -> bool) -> t -> t

  val for_all : (elt -> bool) -> t -> bool

  val exists_ : (elt -> bool) -> t -> bool

  val partition : (elt -> bool) -> t -> t * t

  val eq_dec : t -> t -> bool

  val compare : t -> t -> comparison

  val min_elt : t -> elt option

  val max_elt : t -> elt option

  val mk_opt_t : (elt * Raw.t) option -> (elt * t) option

  val remove_min : t_ -> (elt * t) option
 end

val zset_add : Big_int_Z.big_int list -> ZSet.t -> ZSet.t

val zset : Big_int_Z.big_int list -> Big_int_Z.big_int list

val mget : 'a1 list VMap.t -> value -> 'a1 list

val madd : value -> 'a1 -> 'a1 list VMap.t -> 'a1 list VMap.t

val mdel :
  ('a1 -> 'a1 -> bool) -> value -> 'a1 -> 'a1 list VMap.t -> 'a1 list VMap.t

val vfact_of : rel -> fact -> (Big_int_Z.big_int * value) option

type view = { vw_rel : rel; vw_fwd : value list VMap.t;
              vw_rev : Big_int_Z.big_int list VMap.t }

val vw_fact : bool -> view -> fact -> view

val view_build : rel -> db -> view

val vw_update : view -> db -> db -> view

val ps_rows : ist -> pstate -> rel -> db

val ist_rows : ist -> rel -> db

type key0 = rel * int list

val key_dec : key0 -> key0 -> bool

val kmem : key0 -> key0 list -> bool

val key_inc : db -> db -> rel -> int list -> bool

type cst = { cs_ist : ist; cs_viewers : rel list; cs_vs : view list option;
             cs_keys : key0 list; cs_kok : key0 list }

val cst_db : cst -> db

val cst_prog : cst -> prog

val cst_fuel : cst -> int

val cst_rows : cst -> rel -> db

val cst_carried : cst -> bool

val views_of : rel list -> db -> view list option

val keys_of : key0 list -> db -> key0 list

val cst_new : int -> prog -> rel list -> key0 list -> db -> cst

type cstep = { sp_old : cst; sp_new : cst; sp_adds : db; sp_dels : db }

val cst_set : cst -> db -> cstep

val tick_views : cst -> ist -> db -> db -> view list option

val key_inc_x : db -> ist -> rel -> int list -> bool

val tick_kok : cst -> ist -> db -> key0 list

val cst_tick : cst -> db -> (cstep * db) option

val key_step : cstep -> rel -> int list -> bool

val answers_rows : cst -> db -> rel -> int list -> rel -> int list -> bool

val dtexts : rel -> db -> db -> string list

val vlookup : rel -> view list -> view option

val conns_of : rel -> db -> Big_int_Z.big_int list

val seers : view -> int -> db -> Big_int_Z.big_int list

val rindex_step : int -> fact list VMap.t -> fact -> fact list VMap.t

val rindex : int -> db -> fact list VMap.t

val route : fact list VMap.t -> value list -> db

val full_entries :
  cst -> cst -> view -> view -> rel -> int -> Big_int_Z.big_int list ->
  (Big_int_Z.big_int * string list) list

val part_entries :
  view -> rel -> int -> db -> db -> Big_int_Z.big_int list ->
  (Big_int_Z.big_int * string list) list

val scoped_entries :
  cst -> cst -> view list -> view list -> db -> db -> Big_int_Z.big_int list
  -> scoped_share -> (Big_int_Z.big_int * string list) list

val share_step :
  rel list -> scoped_share list -> Big_int_Z.big_int list -> cstep -> string
  list * (Big_int_Z.big_int * string list) list

val msgs_for :
  Big_int_Z.big_int -> (Big_int_Z.big_int * string list) list -> string list

val snap_step :
  cst -> rel -> (rel * int) option -> Big_int_Z.big_int -> string list

val all_pvars : pat list -> string list option

val all_evars : expr list -> string list option

val nodupb : string list -> bool

val strs_eqb : string list -> string list -> bool

val is_neg0 : literal -> bool

val keep_vars : rule -> string list option

val keep_rule : prog -> rel -> rel list -> bool

val int_min : Big_int_Z.big_int

val int_max : Big_int_Z.big_int

val in_range0 : Big_int_Z.big_int -> bool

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

val dec : gv -> value option

val enc : value -> gv option

val enc_ty : ty -> value -> gv option

val dec_ty : ty -> gv -> value option

val all_some0 : 'a1 option list -> 'a1 list option

val decs : gv list -> value list option

val row_enc : ty list -> value list -> gv list option

val row_dec : ty list -> gv list -> value list option

val gcmp : gv -> gv -> comparison

val row_cmp : gv -> gv -> comparison

val pair_cmp : gv -> gv -> comparison

val cmp_int : comparison -> Big_int_Z.big_int

val gins : (gv -> gv -> comparison) -> gv -> gv list -> gv list

val gsorted : (gv -> gv -> comparison) -> gv list -> bool

val sort_dedup : (gv -> gv -> comparison) -> gv list -> gv list

val gmerge : (gv -> gv -> comparison) -> gv list -> gv list -> gv list

val gminus : (gv -> gv -> comparison) -> gv list -> gv list -> gv list

val gbs : int -> (gv -> bool) -> gv list -> int -> int -> int option

val bs_fuel : int

val first_below : bool -> gv -> gv -> bool

val row_below : gv -> gv -> bool

val tab_rows : gv -> gv list option

val bs_result : int option -> gv option

val gmem : (gv -> gv -> comparison) -> gv -> gv list -> bool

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

val raws : gv list -> value list option

val prim_sem : prim -> gv list -> gv option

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

val geval : gv list -> gv list -> ge -> gv option

type gprog = { gp_defs : ge list; gp_main : ge }

val run_defs : gv list -> ge list -> gv list option

val run_prog : gprog -> gv list -> gv option

val obind : 'a1 option -> ('a1 -> 'a2 option) -> 'a2 option

val lift : (int -> int) -> int -> int

val cg_expr : int -> (int -> int) -> cexpr -> ge option

type cctx = { cc_tab : (rel * int) list; cc_ty : (rel * ty list) list }

val tabof : cctx -> rel -> int option

val tyof : cctx -> rel -> ty list option

val sel0 : rel -> keys -> keys

val kstrip : kref -> kref

val kstrips : keys -> keys

val key_code0 : int -> keys -> ge option option

val key_code : int -> keys -> ge option option

val bsearch : int -> int -> bool -> ge

val cand_range : int -> int -> ge option -> ge * ge

val cg_cols :
  int -> int -> int -> int -> int -> colop list -> (int -> ge) -> (int -> ge)
  -> ge option

val nbinds : colop list -> int

val cg_plan : cctx -> int -> gplan -> (int -> ge option) -> ge option

val group_code : ge -> ge

val rows_of_groups : int -> ge -> ge

val elem_ty : ty -> ty

val cg_rule : cctx -> rule -> ge option

val cg_merge : (rule -> cctx) -> ty list -> rule list -> ge -> ge option

val rules_of : rule list -> rel -> rule list

val cg_head : cctx -> rule list -> rel -> ge -> ge option

val dedup_rels : rel list -> rel list

type gstate = { gs_defs : ge list; gs_ng : int; gs_ctx : cctx }

val add_def : gstate -> ge -> gstate

val set_tab : cctx -> rel -> int -> cctx

val cg_heads : cctx -> rule list -> rel list -> gstate -> gstate option

val own_ctx : cctx -> rel list -> int list -> cctx

val sn_news :
  cctx -> cctx -> rule list -> rel list -> int list -> bool -> ge list option

val lets : ge list -> ge -> ge

val any_new : int -> int -> ge

val round_tup : int -> ty list list -> int list -> ge

val xglets : int -> int -> ge -> ge

val cg_rec : int -> rule list -> rel list -> gstate -> gstate option

val cg_stratum : int -> gstate -> rule list -> gstate option

val cg_strata : int -> gstate -> rule list list -> gstate option

val rins : rel -> rel list -> rel list

val rsort : rel list -> rel list

val rstrict : rel list -> bool

val grole_of : reldecl list -> rel -> role option

val dec_table : int -> ty list -> ge

type gcode = { gc_prog : gprog; gc_rels : rel list; gc_outs : rel list;
               gc_states : rel list }

val cg_next :
  cctx -> rule list -> rel list -> gstate -> (int * ty list) list ->
  (gstate * (int * ty list) list) option

val gen : int -> prog -> gcode option

val take_rel : rel -> db -> value list list * db

val split_rels : rel list -> db -> value list list list

val unrows : gv -> value list list option

val ir_exec_ref : gprog -> value list list list -> value list list list option

val ir_exec : gprog -> value list list list -> value list list list option

val facts_of : rel list -> value list list list -> db

val gen_run : gcode -> db -> db -> (db * db) option

val gen_tick : gcode -> db -> db -> (((db * db) * db) * db) option

val enc_rows : int -> ty list -> ge

val dec_rows : ge -> ty list -> ge

type gcodec = { gk_step : gprog; gk_load : gprog; gk_dump : gprog;
                gk_rels : rel list; gk_outs : rel list; gk_states : rel list }

val copy_n : int -> rule -> bool

val cgc_next :
  cctx -> rule list -> (rel * (int * int)) list -> gstate ->
  (int * (ge * ge)) list -> (gstate * (int * (ge * ge)) list) option

val genc : int -> prog -> gcodec option

val raw_rows : value list list -> gv

type ctabs = gv list

val ir_step_ref :
  gprog -> value list list list -> ctabs -> (value list list list * ctabs)
  option

val ir_load_ref : gprog -> value list list list -> ctabs option

val ir_dump_ref : gprog -> ctabs -> value list list list option

val ir_step :
  gprog -> value list list list -> ctabs -> (value list list list * ctabs)
  option

val ir_load : gprog -> value list list list -> ctabs option

val ir_dump : gprog -> ctabs -> value list list list option

val genc_load : gcodec -> db -> ctabs option

val genc_dump : gcodec -> ctabs -> db option

val genc_tick : gcodec -> ctabs -> db -> (((ctabs * db) * db) * db) option

val rbsearch : int -> ty list -> ge

val mem_row : int -> ty list -> ge

val not_in : int -> ty list -> ge -> ge

val cgh_next :
  cctx -> rule list -> (rel * (int * int)) list -> gstate -> (ge * (ge * ge))
  list -> (gstate * (ge * (ge * ge)) list) option

val genh : int -> prog -> gcodec option

val refree : gv -> bool

val refree_ge : ge -> bool

val refree_prog : gprog -> bool

val tab_ok : int -> int -> int -> ge list -> ge -> bool

val frame_ok : gprog -> int -> int -> bool

val genh_checked : int -> prog -> gcodec option
