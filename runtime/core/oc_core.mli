
type __ = Obj.t

val implb : bool -> bool -> bool

val negb : bool -> bool

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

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

type uint =
| Nil
| D0 of uint
| D1 of uint
| D2 of uint
| D3 of uint
| D4 of uint
| D5 of uint
| D6 of uint
| D7 of uint
| D8 of uint
| D9 of uint

type uint0 =
| Nil0
| D10 of uint0
| D11 of uint0
| D12 of uint0
| D13 of uint0
| D14 of uint0
| D15 of uint0
| D16 of uint0
| D17 of uint0
| D18 of uint0
| D19 of uint0
| Da of uint0
| Db of uint0
| Dc of uint0
| Dd of uint0
| De of uint0
| Df of uint0

type uint1 =
| UIntDecimal of uint
| UIntHexadecimal of uint0

val pred : int -> int

val add : int -> int -> int

val mul : int -> int -> int

val sub : int -> int -> int

val eqb : int -> int -> bool

val leb : int -> int -> bool

val ltb : int -> int -> bool

val tail_add : int -> int -> int

val tail_addmul : int -> int -> int -> int

val tail_mul : int -> int -> int

val of_uint_acc : uint -> int -> int

val of_uint : uint -> int

val of_hex_uint_acc : uint0 -> int -> int

val of_hex_uint : uint0 -> int

val of_num_uint : uint1 -> int

val divmod : int -> int -> int -> int -> int * int

val div : int -> int -> int

val modulo : int -> int -> int

val bool_dec : bool -> bool -> bool

val eqb0 : bool -> bool -> bool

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
  val pred : int -> int

  val add : int -> int -> int

  val mul : int -> int -> int

  val sub : int -> int -> int

  val compare : int -> int -> comparison

  val pow : int -> int -> int

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int

  val log2_iter : int -> int -> int -> int -> int

  val log2 : int -> int

  val div2 : int -> int
 end

module Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  type mask =
  | IsNul
  | IsPos of Big_int_Z.big_int
  | IsNeg

  val succ_double_mask : mask -> mask

  val double_mask : mask -> mask

  val double_pred_mask : Big_int_Z.big_int -> mask

  val sub_mask : Big_int_Z.big_int -> Big_int_Z.big_int -> mask

  val sub_mask_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> mask

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val div2_up : Big_int_Z.big_int -> Big_int_Z.big_int

  val compare_cont :
    comparison -> Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val coq_Nsucc_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_Ndouble : Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1

  val to_nat : Big_int_Z.big_int -> int

  val of_succ_nat : int -> Big_int_Z.big_int
 end

module Coq_Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1

  val pow : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val size : Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module N :
 sig
  val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val double : Big_int_Z.big_int -> Big_int_Z.big_int

  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val min : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val max : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val pow : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val log2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val to_nat : Big_int_Z.big_int -> int

  val of_nat : int -> Big_int_Z.big_int

  val iter : Big_int_Z.big_int -> ('a1 -> 'a1) -> 'a1 -> 'a1

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val seq : int -> int -> int list

val repeat : 'a1 -> int -> 'a1 list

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

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val nodup : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list

val list_sum : int list -> int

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

  val of_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val geb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val gtb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val abs : Big_int_Z.big_int -> Big_int_Z.big_int

  val to_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val odd : Big_int_Z.big_int -> bool

  val log2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val of_N0 : Big_int_Z.big_int -> char option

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

val w32 : Big_int_Z.big_int

val mask32 : Big_int_Z.big_int

val add32 : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val rotr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val shr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val ch :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val maj :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val bsig0 : Big_int_Z.big_int -> Big_int_Z.big_int

val bsig1 : Big_int_Z.big_int -> Big_int_Z.big_int

val ssig0 : Big_int_Z.big_int -> Big_int_Z.big_int

val ssig1 : Big_int_Z.big_int -> Big_int_Z.big_int

val k : Big_int_Z.big_int list

val h0 : Big_int_Z.big_int list

val bytes_of : string -> Big_int_Z.big_int list

val string_of : Big_int_Z.big_int list -> string

val be_bytes : Big_int_Z.big_int -> Big_int_Z.big_int list

val be_word :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val words : Big_int_Z.big_int list -> Big_int_Z.big_int list

val pad : Big_int_Z.big_int list -> Big_int_Z.big_int list

val blocks : int -> Big_int_Z.big_int list -> Big_int_Z.big_int list list

val sched : int -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val round :
  Big_int_Z.big_int list -> (Big_int_Z.big_int * Big_int_Z.big_int) ->
  Big_int_Z.big_int list

val compress :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val sha256 : string -> string

val xor_bytes :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val hmac_key : string -> Big_int_Z.big_int list

val hmac : string -> string -> string

val pbkdf2 : string -> string -> Big_int_Z.big_int -> string

val hex_digit : Big_int_Z.big_int -> char

val hex : string -> string

val sha256_hex_ref : string -> string

val hmac_hex_ref : string -> string -> string

val pbkdf2_hex_ref : string -> string -> Big_int_Z.big_int -> string

val sha256_hex : string -> string

val hmac_hex : string -> string -> string

val pbkdf2_hex : string -> string -> Big_int_Z.big_int -> string

val pw_iterations : Big_int_Z.big_int

val password_hash_hex : string -> string -> string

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
| OSha256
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

val show_int_ref : Big_int_Z.big_int -> string

val z_1 : Big_int_Z.big_int

val z_2 : Big_int_Z.big_int

val z_3 : Big_int_Z.big_int

val z_4 : Big_int_Z.big_int

val z_5 : Big_int_Z.big_int

val z_6 : Big_int_Z.big_int

val z_7 : Big_int_Z.big_int

val z_8 : Big_int_Z.big_int

val z_9 : Big_int_Z.big_int

val z_ten : Big_int_Z.big_int

val digit_char_z : Big_int_Z.big_int -> char

val dec_digits : int -> Big_int_Z.big_int -> char list -> char list

val dec_bound : Big_int_Z.big_int

val big_fuel : int

val halve_go :
  Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list ->
  Big_int_Z.big_int list

val big_digits :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int list
  option

val pair_go :
  Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list ->
  Big_int_Z.big_int list

val big_value_ref :
  Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int

val big_value :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int

val show_pos : Big_int_Z.big_int -> string

val show_int : Big_int_Z.big_int -> string

val parse_digits : char list -> Big_int_Z.big_int -> Big_int_Z.big_int

val parse_int_ref : string -> Big_int_Z.big_int

val digit_z : char -> Big_int_Z.big_int option

val scan_digits :
  char list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val short_digits : int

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
| OHmac
| OPwHash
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

type 'a res =
| ROk of 'a * int
| RStuck of int
| ROver

val zwords_def : Big_int_Z.big_int -> int

val z62 : Big_int_Z.big_int

val n64 : Big_int_Z.big_int

val fuel64 : int

val below : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val wup :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int option

val wbin :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int option

val zwords : Big_int_Z.big_int -> int

val k_show1 : int

val k_show : int

val show_cost : int -> int

val k16 : int

val parse_cost : int -> int

val veq_b : value -> value -> int -> bool res

val strs_of_b : value -> int -> string list res

val vbytes : value -> int

val opu : unop -> value -> int -> value res

val opb : binop -> value -> value -> int -> value res

val unop_b : unop -> value -> int -> value res

val binop_b : binop -> value -> value -> int -> value res

val fold_b :
  (value -> value -> int -> value res) -> value -> value -> int -> value res

val eval_b : env -> expr -> int -> value res

val eval : env -> expr -> value option

val fold_o :
  (value -> value -> value option) -> value -> value -> value option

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

type drows = __drows Lazy.t
and __drows =
| Rows of db

val rows_force : drows -> fact list

val ready_rows : db -> drows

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

val length_tr : 'a1 list -> int

val kr_step :
  (fact -> value) -> (value * fact list) list -> fact -> (value * fact list)
  list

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

type rentry = drows * kindex option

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

val cols_entry : int list -> fact list -> kindex -> kindex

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

val c01 : int list

val first2_e : rentry option -> rel -> value -> value option -> fact list

val first2 : rmap -> rel -> value -> value option -> fact list

val second_val : env -> pat list -> value option

val first2_E : rentry option -> rel -> value -> env -> pat list -> fact list

val first2M : rmap -> rel -> value -> env -> pat list -> fact list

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

module FactOT :
 sig
  type t = fact

  val compare : fact -> fact -> comparison

  val eq_dec : fact -> fact -> bool
 end

module FactSet :
 sig
  module Raw :
   sig
    type elt = fact

    type tree =
    | Leaf
    | Node of Color.t * tree * fact * tree

    val empty : tree

    val is_empty : tree -> bool

    val mem : fact -> tree -> bool

    val min_elt : tree -> elt option

    val max_elt : tree -> elt option

    val choose : tree -> elt option

    val fold : (elt -> 'a1 -> 'a1) -> tree -> 'a1 -> 'a1

    val elements_aux : fact list -> tree -> fact list

    val elements : tree -> fact list

    val rev_elements_aux : fact list -> tree -> fact list

    val rev_elements : tree -> fact list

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
      fact -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_cont :
      tree -> (enumeration -> comparison) -> enumeration -> comparison

    val compare_end : enumeration -> comparison

    val compare : tree -> tree -> comparison

    val equal : tree -> tree -> bool

    val subsetl : (tree -> bool) -> fact -> tree -> bool

    val subsetr : (tree -> bool) -> fact -> tree -> bool

    val subset : tree -> tree -> bool

    type t = tree

    val singleton : elt -> tree

    val makeBlack : tree -> tree

    val makeRed : tree -> tree

    val lbal : tree -> fact -> tree -> tree

    val rbal : tree -> fact -> tree -> tree

    val rbal' : tree -> fact -> tree -> tree

    val lbalS : tree -> fact -> tree -> tree

    val rbalS : tree -> fact -> tree -> tree

    val ins : fact -> tree -> tree

    val add : fact -> tree -> tree

    val append : tree -> tree -> tree

    val del : fact -> tree -> tree

    val remove : fact -> tree -> tree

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

    val filter_aux : (elt -> bool) -> tree -> fact list -> fact list

    val filter : (elt -> bool) -> t -> t

    val partition_aux :
      (elt -> bool) -> tree -> fact list -> fact list -> fact list * fact list

    val partition : (elt -> bool) -> t -> t * t

    val union_list : elt list -> elt list -> elt list -> elt list

    val linear_union : tree -> tree -> tree

    val inter_list : fact list -> elt list -> elt list -> elt list

    val linear_inter : tree -> tree -> tree

    val diff_list : elt list -> elt list -> elt list -> elt list

    val linear_diff : tree -> tree -> tree

    val skip_red : tree -> tree

    val skip_black : tree -> tree

    val compare_height : tree -> tree -> tree -> tree -> comparison

    val union : t -> t -> t

    val diff : t -> t -> t

    val inter : t -> t -> t

    val ltb_tree : fact -> tree -> bool

    val gtb_tree : fact -> tree -> bool

    val isok : tree -> bool

    module MX :
     sig
      module OrderTac :
       sig
        module OTF :
         sig
          type t = fact

          val compare : fact -> fact -> comparison

          val eq_dec : fact -> fact -> bool
         end

        module TO :
         sig
          type t = fact

          val compare : fact -> fact -> comparison

          val eq_dec : fact -> fact -> bool
         end
       end

      val eq_dec : fact -> fact -> bool

      val lt_dec : fact -> fact -> bool

      val eqb : fact -> fact -> bool
     end

    module L :
     sig
      module MO :
       sig
        module OrderTac :
         sig
          module OTF :
           sig
            type t = fact

            val compare : fact -> fact -> comparison

            val eq_dec : fact -> fact -> bool
           end

          module TO :
           sig
            type t = fact

            val compare : fact -> fact -> comparison

            val eq_dec : fact -> fact -> bool
           end
         end

        val eq_dec : fact -> fact -> bool

        val lt_dec : fact -> fact -> bool

        val eqb : fact -> fact -> bool
       end
     end

    val flatten_e : enumeration -> elt list

    val rcase : (tree -> fact -> tree -> 'a1) -> (tree -> 'a1) -> tree -> 'a1

    val rrcase :
      (tree -> fact -> tree -> fact -> tree -> 'a1) -> (tree -> 'a1) -> tree
      -> 'a1

    val rrcase' :
      (tree -> fact -> tree -> fact -> tree -> 'a1) -> (tree -> 'a1) -> tree
      -> 'a1
   end

  module E :
   sig
    type t = fact

    val compare : fact -> fact -> comparison

    val eq_dec : fact -> fact -> bool
   end

  type elt = fact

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

type sm_res =
| SmDone of db
| SmNext of db * db

val sm_step : fact -> db -> db -> sm_res

val smerge_go : db -> db -> db -> db

val smerge : db -> db -> db

val smerge_list_to_stack : db option list -> db -> db option list

val smerge_stack : db option list -> db

val siter_merge : db option list -> db -> db

val fact_sort : db -> db

val dedup_go : db -> db -> db

val norm : db -> db

type mg_res =
| MgDone of db
| MgAdd of db * db
| MgSame of db * db

val mg_step : fact -> db -> db -> mg_res

val merge_go : db -> bool -> db -> db -> db * bool

val merge0 : db -> db -> db * bool

val add_facts : db -> db -> db

type fr_res =
| FrDone
| FrKeep of db
| FrDrop of db

val fr_step : fact -> db -> fr_res

val fresh_go : db -> db -> db -> db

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

val vsize : value -> int

type bexp =
| BC of int
| BV of int
| BAdd of bexp * bexp
| BMul of bexp * bexp
| BMax of bexp * bexp
| BW of bexp
| BDiv16 of bexp
| BShowC of bexp

val wds : int -> int

val bment : int -> bexp -> bool

val bfresh : int -> bexp -> bool

val bsubst : int -> bexp -> bexp -> bexp

val bpred : bexp -> bexp

val lin : int -> bexp -> bexp option

val ldec : int -> bexp -> (bexp * bexp) option

val ldsplit : int -> bexp -> bexp -> bexp * bexp

val sdec : int -> bexp -> bexp * bexp

val uok : unop -> bool

val bok : binop -> bool

val usize : unop -> bexp -> bexp

val ucost : unop -> bexp -> bexp

val bsize : binop -> bexp -> bexp -> bexp

val bcost : binop -> bexp -> bexp -> bexp

type shape =
| SL of bexp
| SP of shape * shape
| SN of bexp
| SV of bexp * shape

val flat : shape -> bexp

val sfresh : int -> shape -> bool

val bzero : bexp -> bool

val join0 : shape -> shape -> shape

val cshape : shape -> shape -> shape

val big_base : Big_int_Z.big_int

val big_unit : int

val zbound : Big_int_Z.big_int -> bexp option

val shape_of : value -> shape

val sfst : shape -> shape

val ssnd : shape -> shape

val desn : shape -> shape

val nleaves : shape -> int

val leaves : shape -> bexp list

val absh : shape -> int -> shape

val comps : shape -> shape -> bexp list option

val fill : shape -> bexp list -> shape

val msubst : int -> bexp list -> bexp -> bexp

val lins : int -> int -> bexp list -> bexp list option

val fstep : int -> bexp -> bexp list -> bexp list -> bexp list -> bexp list

val iter0 : int -> (bexp list -> bexp list) -> bexp list -> bexp list

val bexp_eq_dec : bexp -> bexp -> bool

val simpl_limit : int

val badd_s : bexp -> bexp -> bexp

val bmul_s : bexp -> bexp -> bexp

val bmax_has : bexp -> bexp -> bool

val bmax_s : bexp -> bexp -> bexp

val bword_s : bexp -> bexp

val bdiv16_s : bexp -> bexp

val bshowc_s : bexp -> bexp

val bsimpl : bexp -> bexp

val ssimpl : shape -> shape

val bexps_eqb : bexp list -> bexp list -> bool

val fcheck : int -> bexp -> bexp list -> bexp list -> bexp list -> bool

val payload_bound : bexp -> bexp

val ushape : unop -> shape -> shape

val bshape : binop -> shape -> shape -> shape

val fold_try :
  int -> (string * shape) list -> shape -> bexp -> shape -> bexp -> string ->
  string -> (int -> (string * shape) list -> (shape * bexp) option) ->
  (shape * bexp) option

val fold_v :
  int -> (string * shape) list -> bexp -> shape -> bexp -> shape -> bexp ->
  string -> string -> (int -> (string * shape) list -> (shape * bexp) option)
  -> (shape * bexp) option

val istep : int -> bexp list -> bexp list -> bexp list -> bexp list

val icheck : int -> bexp list -> bexp list -> bexp list -> bool

val fold_fixed :
  int -> (string * shape) list -> bexp -> shape -> bexp -> shape -> bexp ->
  string -> string -> (int -> (string * shape) list -> (shape * bexp) option)
  -> (shape * bexp) option

val memo_eb :
  (int -> (string * shape) list -> (shape * bexp) option) -> int ->
  (string * shape) list -> (shape * bexp) option

val collecting : string -> string -> expr -> bool

val empty_shape : shape -> bool

val fold_collect :
  int -> (string * shape) list -> bexp -> shape -> bexp -> shape -> bexp ->
  string -> string -> expr -> (int -> (string * shape) list -> (shape * bexp)
  option) -> (shape * bexp) option

val shape_eq_dec : shape -> shape -> bool

val fold_list :
  int -> (string * shape) list -> bexp -> shape -> bexp -> shape -> bexp ->
  string -> string -> (int -> (string * shape) list -> (shape * bexp) option)
  -> (shape * bexp) option

val fold_fallback :
  int -> (string * shape) list -> shape -> bexp -> shape -> bexp -> string ->
  string -> (int -> (string * shape) list -> (shape * bexp) option) ->
  (shape * bexp) option

val fold_all :
  int -> (string * shape) list -> shape -> bexp -> shape -> bexp -> string ->
  string -> expr -> (int -> (string * shape) list -> (shape * bexp) option)
  -> (shape * bexp) option

val bound_expr_eq_dec : expr -> expr -> bool

val bound_enum_step : string -> string -> expr

val enum_refine :
  shape -> shape -> expr -> string -> string -> expr -> shape -> shape

val ebound : int -> (string * shape) list -> expr -> (shape * bexp) option

val fvs : string list -> expr -> string list

val lit_exprs : literal -> expr list

val rule_exprs : rule -> expr list

val lit_vars : literal -> string list

val rule_vars : rule -> string list

val gsyms : int -> string list -> (string * shape) list

val sum_costs : int -> (string * shape) list -> expr list -> bexp option

val rule_bound : rule -> bexp option

val rules_of : prog -> rule list

val prog_bounded : prog -> bool

type mono = int list

type poly = (mono * int) list

val minsert : int -> mono -> mono

val mmul : mono -> mono -> mono

val pmul : poly -> poly -> poly

val mono_eqb : mono -> mono -> bool

val padd1 : (mono * int) -> poly -> poly

val pnorm : poly -> poly

val bpoly : bexp -> poly

val rule_poly : rule -> poly option

val vmax : value list -> int

val dsize : db -> int

val amax : db -> int

val nmax : db -> int

val within : db -> int -> int -> int -> int -> bool

val db_fits : db -> int -> int -> int -> bool

val wdsN : Big_int_Z.big_int -> Big_int_Z.big_int

val show_costN : Big_int_Z.big_int -> Big_int_Z.big_int

val bevalN : (int -> Big_int_Z.big_int) -> bexp -> Big_int_Z.big_int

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
| TPr of tm * tm
| TE of string * expr * tm

val unop_eq_dec : unop -> unop -> bool

val binop_eq_dec : binop -> binop -> bool

val pexpr_eq_dec : expr -> expr -> bool

val atom_eq_dec : atom -> atom -> bool

val tm_eq_dec : tm -> tm -> bool

val tm_eqb : tm -> tm -> bool

type tmap = string -> tm option

val tx_fv : string list -> expr -> string list

val tx_var : string

val tx_tuple : tm list -> tm

val tx_lets : string list -> expr -> expr

val bticks : int -> string

val cn : int -> string

val rn : (string * string) list -> string -> string

val var_of : expr -> string option

val anorm : int -> (string * string) list -> expr -> expr

val tm_total : tm -> bool

val tx_terms : string list -> tmap -> string list -> tm list option

val opaque : string list -> tmap -> expr -> tm option

val trs : string list -> tmap -> expr -> tm option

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

val is_str : aenv -> tm -> bool

val expand : aenv -> lit -> hf option

val lit_of : bool -> tm -> lit

val if_split : bool -> (tm -> tm) -> tm -> tm -> tm -> hf

val find_if : tm -> ((((tm -> tm) * tm) * tm) * tm) option

val expand_if : lit -> hf option

val expand_any : aenv -> lit -> hf option

val extract : tm -> tm list list -> tm list * tm list list

val tc_first : tm list -> bool

val add_eq : (tm * tm) -> tm list list -> tm list list

val eq_pairs : lit list -> (tm * tm) list

val classes : lit list -> tm list list

val consts : tm list -> value list

type cshape0 =
| CSAny
| CSAtom of int
| CSInl of cshape0
| CSInr of cshape0

val val_cshape : value -> cshape0

val expr_cshape : expr -> cshape0

val tm_cshape : tm -> cshape0

val cshape_compat : cshape0 -> cshape0 -> bool

val cshapes : tm list -> cshape0 list

val cshape_list_clash : cshape0 list -> bool

val is_show_tm : tm -> bool

val is_empty_str_tm : tm -> bool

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

type poly0 = (tm * Big_int_Z.big_int) list * Big_int_Z.big_int

val padd : poly0 -> poly0 -> poly0

val pscale : Big_int_Z.big_int -> poly0 -> poly0

val pvar : tm -> poly0

val lin0 : tm -> poly0

val ins0 :
  tm -> Big_int_Z.big_int -> (tm * Big_int_Z.big_int) list ->
  (tm * Big_int_Z.big_int) list

val pnorm0 : poly0 -> poly0

val coef : tm -> poly0 -> Big_int_Z.big_int

val combine_c : tm -> poly0 -> poly0 -> poly0

val fm_elim : tm -> poly0 list -> poly0 list

val p_absurd : poly0 -> bool

val fm_limit : int

val fm_size : tm -> poly0 list -> int

val fm_pick : poly0 list -> tm list -> tm option

val terms_eqb :
  (tm * Big_int_Z.big_int) list -> (tm * Big_int_Z.big_int) list -> bool

val peqb : poly0 -> poly0 -> bool

val p_trivial : poly0 -> bool

val ptidy : poly0 list -> poly0 list

val fm_run : int -> tm list -> poly0 list -> bool

val pterms : poly0 -> tm list

val ptouches : tm list -> poly0 -> bool

val pgrow : int -> tm list -> poly0 list -> tm list

val pgroups : int -> poly0 list -> poly0 list list

val sub_p : tm -> tm -> Big_int_Z.big_int -> poly0

val lit_cons : lit -> poly0 list

val cls_cons : aenv -> tm list -> poly0 list

val dedup : tm list -> tm list

val length_cons : tm -> poly0 list

val concat_len_cons : tm -> tm -> tm -> poly0 list

val show_len_cons : tm -> poly0 list

val def_tm_cons : tm -> poly0 list

val cls_str_cons : tm list -> poly0 list

val lit_str_cons : aenv -> lit -> poly0 list

val with_lengths : poly0 list -> poly0 list

val fm_vars : poly0 list -> tm list

val fm_solve : poly0 list -> bool

type lia_cert =
| LCFarkas of (int * Big_int_Z.big_int) list
| LCCut of (int * Big_int_Z.big_int) list * Big_int_Z.big_int * lia_cert
| LCSplit of int * Big_int_Z.big_int * lia_cert * lia_cert

val pcomb_go :
  (int * Big_int_Z.big_int) list -> poly0 list -> poly0 -> poly0 option

val pcomb : (int * Big_int_Z.big_int) list -> poly0 list -> poly0 option

val pdiv_cut : Big_int_Z.big_int -> poly0 -> poly0 option

val lia_cert_ok : tm list -> poly0 list -> lia_cert -> bool

type lia_oracle_result =
| LiaUnsat of lia_cert
| LiaSat
| LiaUnknown

val lia_oracle : tm list -> poly0 list -> lia_oracle_result

val lia_polys : aenv -> tm list list -> lit list -> poly0 list

val fm_contra : aenv -> tm list list -> lit list -> bool

val theory0 : aenv -> lit list -> bool

val is_tc : tm -> bool

val rep : tm list list -> tm -> tm

val const_of : tm list list -> tm -> tm

val fold_un : tm list list -> unop -> tm -> tm

val fold_bin_const : tm list list -> binop -> tm -> tm -> tm

val mod_literal : tm -> tm

val mod_match : tm list list -> Big_int_Z.big_int -> tm -> tm -> bool

val mod_lookup :
  tm list list -> Big_int_Z.big_int -> tm -> Big_int_Z.big_int option

val mod_known :
  tm list list -> Big_int_Z.big_int -> tm -> Big_int_Z.big_int option

val mod_eval :
  tm list list -> Big_int_Z.big_int -> tm -> Big_int_Z.big_int option

val mod_arg : tm list list -> tm -> tm

val fold_bin : tm list list -> binop -> tm -> tm -> tm

val fold_pr : tm list list -> tm -> tm -> tm

val fold_te : tm list list -> string -> expr -> tm -> tm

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

type refutation =
| RFTheory
| RFFalse
| RFStep of refutation
| RFDelay of refutation
| RFBounds of refutation
| RFPrune of refutation
| RFSort of refutation
| RFLeft of refutation
| RFRight of refutation
| RFSmall of refutation
| RFSplit of refutation * refutation
| RFLia of bool * lia_cert

val refutation_ok : aenv -> lit list -> hf list -> refutation -> bool

val pos_limbs_go : int -> Big_int_Z.big_int -> int list

val z_tokens : Big_int_Z.big_int -> int list -> int list

val read_limbs :
  int -> int list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  (Big_int_Z.big_int * int list) option

val read_z : int list -> (Big_int_Z.big_int * int list) option

val ws_tokens_body : (int * Big_int_Z.big_int) list -> int list -> int list

val ws_tokens : (int * Big_int_Z.big_int) list -> int list -> int list

val read_ws_body :
  int -> int list -> ((int * Big_int_Z.big_int) list * int list) option

val read_ws : int list -> ((int * Big_int_Z.big_int) list * int list) option

val lia_cert_tokens : lia_cert -> int list -> int list

val read_lia_cert : int -> int list -> (lia_cert * int list) option

val refutation_tokens : refutation -> int list -> int list

val read_refutation : int -> int list -> (refutation * int list) option

val try_lia_refutation : aenv -> lit list -> refutation option

val produce_refutation :
  int -> int -> aenv -> lit list -> hf list -> refutation option * int

type refutation_mode =
| RFSearch
| RFRecord
| RFCheck of refutation list

val refutation_mode_for : lit list -> hf list -> refutation_mode

val record_refutation : lit list -> hf list -> refutation -> refutation

val refute : int -> aenv -> lit list -> hf list -> lit list option

val insts : literal list -> (rel * pat list) list

val rule_map : tmap

val pat_eqs : int -> int -> pat list -> hf list

val col_map : (int -> atom) -> string list -> tmap

val pf_hyp : tmap -> pf -> hf

val props_of : props -> rel -> prop list

val inst_hyps : props -> int -> rel -> pat list -> hf list

val const_list : int -> expr -> value list option

val hor_hf : lit list -> hf -> hf

val in_const_hyps : (string -> atom) -> string -> expr -> hf list

val var_in_expr : string -> expr -> bool

val enum_pairs_step : string -> string -> expr

val enum_nonneg_shape : expr -> bool

val enum_pos_hyps : (string -> atom) -> string -> literal list -> hf list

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

val big_val_ref : int list -> Big_int_Z.big_int

val big_val : int list -> Big_int_Z.big_int

val canon_bs : int list -> bool

val dec_nat : char list -> (Big_int_Z.big_int * char list) option

val dec_int : char list -> (Big_int_Z.big_int * char list) option

val dec_len : char list -> (int * char list) option

val dec_len_ref : char list -> (int * char list) option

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

val byte0 : Big_int_Z.big_int -> char

val utf8_of : Big_int_Z.big_int -> char list

val simple_esc : char -> char option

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

type jstep =
| JKey of string
| JIdx of int
| JParse

type jpath = jstep list

type jshape =
| JScalar of ty
| JList of (jpath * ty) list

val jget : jpath -> json -> json option

val tuple_ty : ty list -> ty

val tuple_val : value list -> value

val shape_ty : jshape -> ty

val parts_val : (jpath * ty) list -> json -> value list option

val elems_val : (jpath * ty) list -> json list -> value list option

val list_val : value list -> value

val shape_val : jshape -> json -> value option

val json_paths : (jpath * jshape) list -> json -> value list option

val json_get_at : (jpath * jshape) list -> string -> value list option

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
                jsons : (string * (string * (jpath * jshape) list)) list }

val last2 : value list -> ((value list * value) * value) option

val json_facts :
  (string * (string * (jpath * jshape) list)) list -> string ->
  Big_int_Z.big_int -> value list -> db

val ext_facts :
  (string * ty list) list -> (string * (string * (jpath * jshape) list)) list
  -> Big_int_Z.big_int -> string -> db

val expand_event : schema -> event -> db

val text_ok : value -> bool

val input_ok : reldecl list -> fact -> bool

val ev_rid : event -> Big_int_Z.big_int

val ev_time : event -> Big_int_Z.big_int

val contract_ok : props -> fact -> bool

val input_contracts_ok : props -> (rel * int list) list -> db -> bool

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

val apply_set : rel -> ty list -> FactSet.t -> string -> FactSet.t

val replica_set : rel -> ty list -> string list -> FactSet.t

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

val key_detail : bool -> expr -> bool

val key_term : (string -> atom) -> bool -> expr -> tm option

val body_hyps_n :
  (string -> atom) -> bool -> props -> int -> literal list -> hf list

val head_eqs_n :
  (string -> atom) -> bool -> (int -> atom) -> int -> expr list -> hf list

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

val key_pair_pass :
  bool -> reldecl list -> props -> (rel * int list) list -> rule list -> int
  list -> rule -> rule -> lit list option

val deep_lets : int -> expr -> bool

val uses_deep_lets : rule -> bool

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

val vle_sorted : (value * rule) list -> bool

val rmerge :
  int -> (value * rule) list -> (value * rule) list -> (value * rule) list

val rmerge_pairs : (value * rule) list list -> (value * rule) list list

val rsort_runs : int -> (value * rule) list list -> (value * rule) list

val rsort : (value * rule) list -> (value * rule) list

val group_sorted_acc :
  value -> rule list -> (value * rule) list -> rule list list

val group_sorted : (value * rule) list -> rule list list

val partition_col : int -> rule list -> rule list * (value * rule) list

val bucket_pairs_ok : int list -> (rule -> rule -> bool) -> rule list -> bool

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

val high : rlab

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
               sp_all : rel list; sp_cix : (rel * int list) list;
               sp_vix : (rel * int list) list }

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

val cix_of :
  (rule -> (rel * int list) list) -> rule list -> (rel * int list) list

val rules_cix : rule list -> (rel * int list) list

val rules_vix : rule list -> (rel * int list) list

val rules_ixo : rule list -> rel list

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

type ctree =
| CVar of int
| CNone
| CConst of value
| CUn of unop * ctree
| CBin of binop * ctree * ctree
| CPair of ctree * ctree
| CFst of ctree
| CSnd of ctree
| CInl of ctree
| CInr of ctree
| CCase of ctree * ctree * ctree
| CIf of ctree * ctree * ctree
| CLet of ctree * ctree
| CNil
| CCons of ctree * ctree
| CFold of ctree * ctree * ctree

val teval : value list -> ctree -> value option

val texp : string list -> expr -> ctree

val field_value : int -> bool -> value -> value option

val field_slot : int -> int -> bool -> value list -> value option

type ftree =
| FVar of int
| FNone
| FConst of value
| FUn of unop * ftree
| FBin of binop * ftree * ftree
| FPair of ftree * ftree
| FField of int * bool * ftree
| FInl of ftree
| FInr of ftree
| FCase of ftree * ftree * ftree
| FIf of ftree * ftree * ftree
| FLet of ftree * ftree
| FNil
| FCons of ftree * ftree
| FFold of ftree * ftree * ftree

val ffst : ftree -> ftree

val fsnd : ftree -> ftree

val fuse : ctree -> ftree

val vfold_collect : value -> value list -> value list option

val vfold_run :
  (value -> value -> value option) -> value -> value list -> value option

val vfold : (value -> value -> value option) -> value -> value -> value option

val fcomp : ftree -> value list -> value option

val ccompile : ctree -> value list -> value option

type cexpr = { ce_t : ctree; ce_f : (value list -> value option) }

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

val first2K : rentry option -> rel -> value -> value list -> kref -> fact list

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

val cache_next :
  rmap -> rmap -> rel list -> (rel * db) list -> (rel * db) list

val run_strata_ivm :
  int -> (splan * prule list) list -> rset -> rmap -> rmap -> (rel * db) list
  -> rmap option

val np_reads : nplan -> rel list

val next_step_q :
  (nplan -> bool) -> rmap -> nplan list -> rmap -> ((rmap * db) * db) * rel
  list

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

type guard_value =
| GuardConst of value
| GuardSlot of int

type scan_guard = (int * guard_value) option

val guard_shift : scan_guard -> scan_guard

val guard_of : int -> colop list -> scan_guard

val guard_prepare : scan_guard -> value list -> (int * value option) option

val guard_lookup : int -> value -> value list -> bool

val guard_test : (int * value option) option -> value list -> bool

val scan_guard_for : kref -> colop list -> scan_guard

val guarded_rexec : rstep list -> value list -> value list list

val read_wanted : rstep list -> bool

val read_rexec : rstep list -> value list -> value list list

type grid_map = value list VMap.t

val grid_get : grid_map -> value -> value list

val grid_build_from : (value -> value) -> value list -> grid_map -> grid_map

val grid_build : (value -> value) -> value list -> grid_map

val grid_pick : grid_map -> value list -> value list

val grid_payload : value -> value

val grid_width : Big_int_Z.big_int -> Big_int_Z.big_int

val grid_cell : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val grid_key : Big_int_Z.big_int -> Big_int_Z.big_int list -> value

val grid_cell_limit : int

val grid_axis :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int list option

val grid_box :
  Big_int_Z.big_int -> (Big_int_Z.big_int * Big_int_Z.big_int) list -> value
  list option

val grid_outer : int -> ctree -> ctree option

val grid_nbinds : colop list -> int

val grid_binds : colop list -> value list -> value list option

type grid_half = { gh_slot : int; gh_expr : cexpr; gh_strict : bool }

val grid_lower : int -> ctree -> grid_half option

val grid_upper : int -> ctree -> grid_half option

val grid_low : grid_half -> value list -> Big_int_Z.big_int option

val grid_high : grid_half -> value list -> Big_int_Z.big_int option

type grid_dim = grid_half * grid_half

val grid_pair1 : int -> cexpr -> cexpr -> grid_dim option

val grid_pair : int -> cexpr -> cexpr -> grid_dim option

val grid_hints : int -> int -> rstep list -> grid_dim list

val grid_limits :
  grid_dim list -> value list -> (Big_int_Z.big_int * Big_int_Z.big_int) list
  option

val grid_points : grid_dim list -> value list -> Big_int_Z.big_int list option

val grid_fact : fact -> value

val grid_unfact : value -> fact

val grid_row_key : colop list -> grid_dim list -> value -> value

val grid_encode_tags : db -> Big_int_Z.big_int -> value list -> value list

val grid_tagged_facts : db -> value list

val grid_table : colop list -> grid_dim list -> db -> grid_map

val grid_lookup :
  colop list -> grid_dim list -> db -> grid_map -> value list -> db

type grid_access = { ga_cols : colop list; ga_hints : grid_dim list;
                     ga_rows : db; ga_map : grid_map }

val grid_access_of : rstep -> rstep list -> grid_access option

val grid_prepare : rstep list -> (rstep * grid_access option) list

val grid_exec :
  (rstep * grid_access option) list -> value list -> value list list

val grid_wanted : rstep list -> bool

val grid_rexec : rstep list -> value list -> value list list

val grid_plan_out : rmap -> prule -> db

val ord_reads : string list -> expr -> string list

val ord_ready : string list -> string list -> bool

val ord_state : reldecl list -> rel -> bool

val ord_score :
  reldecl list -> rel list -> string list -> literal -> int option

val ord_binds : string list -> literal -> string list

val ord_best :
  reldecl list -> rel list -> string list -> int -> literal list ->
  (int * int) option -> (int * int) option

val remove_at : int -> 'a1 list -> 'a1 list

val ord_go :
  int -> reldecl list -> rel list -> string list -> literal list -> literal
  list

val ord_body : reldecl list -> rel list -> literal list -> literal list

val ord_scans : reldecl list -> rel list -> string list -> literal list -> int

val ord_with : rule -> literal list -> rule

val ord_rule : reldecl list -> rel list -> rule -> rule

val ord_input : reldecl list -> rel -> bool

val any_bound : string list -> pat list -> bool

val sord_score :
  reldecl list -> rel list -> rel list -> string list -> literal -> int option

val sbest :
  (string list -> literal -> int option) -> string list -> int -> literal
  list -> (int * int) option -> (int * int) option

val sgo :
  (string list -> literal -> int option) -> int -> string list -> literal
  list -> literal list

val sord_slow :
  reldecl list -> rel list -> rel list -> string list -> literal list -> int

val sord_body :
  reldecl list -> rel list -> rel list -> literal list -> literal list

val sord_rule : reldecl list -> rel list -> rel list -> rule -> rule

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

type istep0 =
| IScan of rel * int option * kref * colop list
| INot of rel * int option * kref * colop list
| ILet of cexpr
| IIf of cexpr
| IIn of cexpr

val istep_of : itab -> pstep -> istep0

type iprule = { ipr_pr : prule; ipr_steps : istep0 list; ipr_copy : int option }

val iprule_of : itab -> prule -> iprule

val iresolve : itab -> imap -> istep0 list -> rstep list

val plan_out_i : itab -> imap -> iprule -> db

type isplan = { is_sp : splan; is_prs : prule list; is_iprs : iprule list;
                is_heads : int list; is_ix : int list; is_all : int list;
                is_hrd : (int * int list) list; is_cix : (int * int list) list }

val sp_ixr : rel list -> splan -> rel list

val sp_prs : reldecl list -> rel list -> splan -> prule list -> prule list

val isplan_of :
  reldecl list -> rel list -> itab -> rdmap -> (splan * prule list) -> isplan
  option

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

val ord_prs : reldecl list -> rel list -> rule list -> prule list

val icnplan_of : reldecl list -> rel list -> itab -> cnplan -> icnplan

val icn_of : cplan -> itab -> cnplan -> icnplan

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

type rcache = (db * kindex) RMap.t

val rcache_empty : rcache

val cached_index : rel -> db -> rcache -> kindex

val memo_index1 : rel -> rmap -> rcache -> rmap * rcache

val memo_index : rel list -> rmap -> rcache -> rmap * rcache

val build_index_memo : rel list -> rel list -> db -> rcache -> index * rcache

val saturate_memo : int -> rule list -> db -> rcache -> db option * rcache

val istratum_memo :
  int -> isplan -> itab -> imap -> rcache -> (itab * imap) option * rcache

val irun_memo :
  int -> int -> isplan list -> NatSet.t -> itab -> imap -> rcache ->
  (itab * imap) option * rcache

type id_result = (((((itab * imap) * rel list) * db) * db) * db) * imap

val citick_go_memo :
  icplan -> imap option -> int -> itab -> imap -> rel list -> db -> rcache ->
  id_result option * rcache

val tree_keys : ixt -> value list

val index_keys : kindex -> value list

val tree_runs : ixt -> (value * db) list -> (value * db) list

val index_listing : kindex -> db

val index_rows : kindex -> db

val tree_edit : value -> (db -> db) -> ixt -> ixt option

val bucket_edit : bool -> fact -> db -> db

val tree_edits : bool -> db -> ixt -> ixt option

val small_delta : int -> db -> db -> bool

val patch_index : drows -> kindex -> db -> db -> kindex

val repair_entry : bool -> rentry option -> rentry -> db -> db -> rentry

val rel_rows : rel -> db -> (string * value list) list

val needs_index_repair : rel -> rentry -> db -> db -> bool

val repair_one :
  (rel -> bool) -> itab -> imap -> db -> db -> itab -> rel -> imap -> imap

val repair_maps :
  (rel -> bool) -> rel list -> itab -> imap -> db -> db -> itab -> imap ->
  imap

val id_state_rows : rel list -> itab -> imap -> db

val snapshot_rows : rel list -> itab -> imap -> drows

val okey : colop list -> int -> fact -> Big_int_Z.big_int option

module ZFOrder :
 sig
  type t = Big_int_Z.big_int * fact

  val leb : t -> t -> bool
 end

module ZFSort :
 sig
  val merge :
    (Big_int_Z.big_int * fact) list -> (Big_int_Z.big_int * fact) list ->
    (Big_int_Z.big_int * fact) list

  val merge_list_to_stack :
    (Big_int_Z.big_int * fact) list option list -> (Big_int_Z.big_int * fact)
    list -> (Big_int_Z.big_int * fact) list option list

  val merge_stack :
    (Big_int_Z.big_int * fact) list option list -> (Big_int_Z.big_int * fact)
    list

  val iter_merge :
    (Big_int_Z.big_int * fact) list option list -> (Big_int_Z.big_int * fact)
    list -> (Big_int_Z.big_int * fact) list

  val sort :
    (Big_int_Z.big_int * fact) list -> (Big_int_Z.big_int * fact) list

  val flatten_stack :
    (Big_int_Z.big_int * fact) list option list -> (Big_int_Z.big_int * fact)
    list
 end

val okeyed : colop list -> int -> db -> (Big_int_Z.big_int * fact) list

val obuild : colop list -> int -> db -> (Big_int_Z.big_int * fact) list

val take_le : Big_int_Z.big_int -> (Big_int_Z.big_int * fact) list -> db

val orows : Big_int_Z.big_int -> (Big_int_Z.big_int * fact) list -> db

type order_map = (Big_int_Z.big_int * fact) list VMap.t

type order_table = { ot_column : int; ot_rows : db; ot_os : colop list;
                     ot_slot : int; ot_map : order_map }

val order_make : int -> db -> colop list -> int -> db VMap.t -> order_table

val colops_eqb : colop list -> colop list -> bool

type secondary_map = db VMap.t

val secondary_get : secondary_map -> value -> db

val secondary_build_step : int -> secondary_map -> fact -> secondary_map

val secondary_build : int -> db -> secondary_map

type secondary_table = { secondary_column : int; secondary_rows : db;
                         secondary_buckets : secondary_map;
                         secondary_sorted : bool }

val secondary_make : int -> db -> secondary_table

val secondary_same : db -> db -> bool

type secondary_entry = { se_relation : rel; se_column : int; se_rows : 
                         db; se_wait : int; se_size : int;
                         se_table : secondary_table option;
                         se_order : order_table option; se_owait : int;
                         se_oneed : int }

type secondary_cache = secondary_entry list

val secondary_at_least : int -> db -> bool

val secondary_size_go : int -> int -> db -> int option

val secondary_size : int -> db -> int option

val secondary_used : secondary_cache -> int

val secondary_find : rel -> secondary_cache -> secondary_entry option

val secondary_without : rel list -> secondary_cache -> secondary_cache

val secondary_fit : int -> secondary_cache -> secondary_cache

val secondary_store :
  int -> secondary_entry -> secondary_cache -> secondary_cache

val secondary_fresh : rel -> int -> db -> secondary_entry

val secondary_advance :
  int -> secondary_cache -> secondary_entry -> secondary_entry

val secondary_checked :
  int -> db -> secondary_table option -> secondary_table option

val secondary_obtain :
  int -> rel -> int -> db -> secondary_cache -> secondary_table
  option * secondary_cache

type secondary_step =
| SOrd of rstep
| SIndexed of rel * guard_value * colop list * secondary_table
| SRanged of rel * guard_value * colop list * secondary_table * grid_half
   * order_table

val secondary_prepare_one :
  int -> (rel -> bool) -> rstep -> secondary_cache ->
  secondary_step * secondary_cache

val range_hint : colop list -> rstep list -> grid_half option

val order_checked :
  secondary_table -> colop list -> grid_half -> order_table -> bool

val entry_with_order :
  secondary_entry -> order_table option -> int -> secondary_entry

val secondary_order :
  int -> rel -> secondary_table -> colop list -> grid_half -> secondary_cache
  -> order_table option * secondary_cache

val secondary_ranged :
  int -> rstep list -> secondary_step -> secondary_cache ->
  secondary_step * secondary_cache

val secondary_prepare :
  int -> (rel -> bool) -> rstep list -> secondary_cache -> secondary_step
  list * secondary_cache

val secondary_lookup : guard_value -> secondary_table -> value list -> db

val guard_key : guard_value -> value list -> value option

val ranged_lookup :
  guard_value -> secondary_table -> grid_half -> order_table -> value list ->
  db

val secondary_exec : secondary_step list -> value list -> value list list

val secondary_run :
  int -> (rel -> bool) -> rstep list -> secondary_cache -> value list
  list * secondary_cache

val contrib_o : index -> db option -> db -> srule -> db option

val sat_own : int -> index -> srule list -> db option -> db -> db option

val part_okb : rel -> db -> bool

type rpart = { rp_rel : rel; rp_rows : db; rp_ix : kindex option;
               rp_size : int }

val rp_index : rpart -> kindex

val rpart_make : rel -> db -> bool -> rpart option

val rpart_indexed : rpart -> rpart

type rec_cache = (int * rpart) list

val rec_limit : int

val rec_small : int

val rec_find : int -> rec_cache -> (int * rpart) option

val rec_without : int -> rec_cache -> rec_cache

val rec_fit : int -> rec_cache -> rec_cache

val rec_store : int -> int -> rpart -> rec_cache -> rec_cache

val rpart_fresh :
  int -> rec_cache -> int -> rel -> db -> bool -> bool -> rpart
  option * rec_cache

val rpart_get :
  int -> rec_cache -> int -> rel -> db -> bool -> rpart option * rec_cache

val rec_entry : rel list -> rpart -> rentry

val rec_keep : rel list -> rpart -> bool

val rec_index : rel list -> rel list -> rpart list -> index

val rec_parts :
  int -> rel list -> imap -> (rel * int) list -> rec_cache -> rpart list
  option * rec_cache

val rels_inc : rel list -> bool

val rels_eqb : rel list -> rel list -> bool

val rec_static : isplan -> srule list -> bool

val istratum_rec :
  int -> int -> isplan -> itab -> imap -> rec_cache -> (itab * imap) option
  option * rec_cache

val secondary_rule_wanted : (rel -> bool) -> prule -> bool

val secondary_allowed : icplan -> rel -> bool

val secondary_wanted : icplan -> bool

val rec_wanted : icplan -> bool

val secondary_plan_out :
  int -> (rel -> bool) -> itab -> imap -> iprule -> secondary_cache ->
  db * secondary_cache

val secondary_outputs :
  int -> (rel -> bool) -> itab -> imap -> iprule list -> secondary_cache ->
  db * secondary_cache

val istratum_secondary :
  int -> (rel -> bool) -> int -> isplan -> itab -> imap -> rcache ->
  secondary_cache -> rec_cache -> (((itab * imap)
  option * rcache) * secondary_cache) * rec_cache

val irun_secondary :
  int -> (rel -> bool) -> int -> int -> isplan list -> NatSet.t -> itab ->
  imap -> rcache -> secondary_cache -> rec_cache -> (((itab * imap)
  option * rcache) * secondary_cache) * rec_cache

val sorted_known : secondary_cache -> rel -> db -> bool

val norm_known : secondary_cache -> rel -> db -> db

val next_one_k :
  secondary_cache -> imap -> ((((itab * imap) * db) * db) * rel list) ->
  icnplan -> (((itab * imap) * db) * db) * rel list

val next_step_qk :
  secondary_cache -> (icnplan -> bool) -> itab -> imap -> icnplan list ->
  imap -> (((itab * imap) * db) * db) * rel list

val citick_go_secondary :
  int -> icplan -> imap option -> int -> itab -> imap -> rel list -> db ->
  rcache -> secondary_cache -> rec_cache -> ((id_result
  option * rcache) * secondary_cache) * rec_cache

val rows_del : fact -> db -> db

val rows_add : fact -> db -> db

val bucket_set : value -> db -> secondary_map -> secondary_map

val patch_step :
  bool -> int -> (secondary_map * int) -> fact -> (secondary_map * int) option

val patch_steps :
  bool -> int -> db -> (secondary_map * int) -> (secondary_map * int) option

val apply_rows : db -> db -> db -> db

val patch_all :
  int -> db -> db -> (secondary_map * int) -> (secondary_map * int) option

val patch_ready : secondary_table -> db -> db -> bool

val table_patch_with :
  secondary_table -> int -> db -> db -> (secondary_map * int) option ->
  (secondary_table * int) option

val table_patch :
  secondary_table -> int -> db -> db -> (secondary_table * int) option

val iset_rows : int -> db -> imap -> imap

val spatch_entry :
  rel list -> itab -> imap -> itab -> db -> db -> (imap * secondary_cache) ->
  secondary_entry -> imap * secondary_cache

val spatch :
  rel list -> int -> itab -> imap -> itab -> db -> db -> imap ->
  secondary_cache -> imap * secondary_cache

type ashape = { sh_rel : rel; sh_pats : pat list; sh_rest : literal list;
                sh_args : expr list; sh_val : expr }

type oracle = env -> rel -> pat list -> bool

val rest_lit_ok : literal -> bool

val rest_eval : oracle -> literal list -> env -> env option

val pair_at : oracle -> ashape -> fact -> (value list * value) option

val shape_of0 : rule -> ashape option

val fval : bool -> value -> Big_int_Z.big_int option

val zval : bool -> value -> Big_int_Z.big_int

val isbad : bool -> value -> bool

type grp = { g_set : ValueSet.t; g_more : int VMap.t; g_n : int;
             g_sum : Big_int_Z.big_int; g_bad : int; g_fact : fact option }

val g_empty : grp

val ginc : bool -> grp -> value -> grp

val gdec : bool -> grp -> value -> grp

type gmap = grp VMap.t

val gfind : gmap -> value list -> grp

val minc : bool -> gmap -> value list -> value -> gmap

val mdec : bool -> gmap -> value list -> value -> gmap

val agstep : oracle -> ashape -> bool -> bool -> gmap -> fact -> gmap

val gadd : oracle -> ashape -> bool -> gmap -> fact list -> gmap

type fkind =
| FCount of Big_int_Z.big_int * Big_int_Z.big_int
| FSum of Big_int_Z.big_int * bool
| FMin of bool
| FMax of bool

val fk_proj : fkind -> bool

val fv_expr : bool -> string -> expr

val fold_res : fkind -> grp -> Big_int_Z.big_int option

val mm_body : bool -> bool -> string -> string -> ty -> expr

val a_unop_eq_dec : unop -> unop -> bool

val a_binop_eq_dec : binop -> binop -> bool

val a_expr_eq_dec : expr -> expr -> bool

val expr_eqb : expr -> expr -> bool

val recognize_fold : string -> expr -> fkind option

val split_last : 'a1 list -> ('a1 list * 'a1) option

val recog_frule : rel -> int -> rule -> (rel * fkind) option

val render_f : rel -> fkind -> gmap -> db

val recog_zero : rel -> rule -> value option

val zero_out : rel -> value -> gmap -> db

val negs : literal list -> (rel * pat list) list

val lets_fresh : pat list -> literal list -> bool

val hits : env -> db -> (rel * pat list) -> bool

val crit : ashape -> db -> fact -> bool

val fin : fact -> db -> bool

val rrows : rel -> db -> db

val cands_old : ashape -> db -> db -> db -> db

val cands_new : ashape -> db -> db -> db -> db

val render_c : rel -> gmap -> db

val gsame : grp option -> grp option -> bool

val a_same : gmap -> gmap -> value list -> bool

val fres : fkind -> grp option -> Big_int_Z.big_int option

val oz_eqb : Big_int_Z.big_int option -> Big_int_Z.big_int option -> bool

val f_same : fkind -> gmap -> gmap -> value list -> bool

val rsome : fkind -> grp VMap.Raw.tree -> bool

val agstep_k :
  oracle -> ashape -> bool -> bool -> (gmap * value list) -> fact ->
  gmap * value list

val rvmap :
  (value -> fact list -> fact list) -> (value * fact list) list ->
  (value * fact list) list

val ixt_set : value -> fact list -> ixt -> ixt

val kset : value -> fact list -> kindex -> kindex

val gfact : rel -> value -> Big_int_Z.big_int -> fact

val kstep : rel -> fkind -> gmap -> kindex -> value -> kindex

val kpatch : rel -> fkind -> gmap -> value list -> kindex -> kindex

val pres_same : fkind -> gmap -> gmap -> value list -> bool

type fstatic = { fs_pos : int; fs_rules : rule list; fs_head : rel;
                 fs_kind : fkind; fs_zero : value option; fs_hid : int }

type astatic = { as_pos : int; as_rule : rule; as_sh : ashape; as_pid : 
                 int; as_aid : int; as_f : fstatic option }

val as_head : astatic -> rel

val as_proj : astatic -> bool

val recog_fstratum :
  rel -> int -> rule list -> ((rel * fkind) * value option) option

val nh_of : icplan -> rel list

val hd_ok : icplan -> rel -> bool

val hid_of : icplan -> rel -> int option

val find_f :
  (rel -> int option) -> rel -> int -> int -> isplan list -> fstatic option

val shape_ok : icplan -> ashape -> bool

val arecog : icplan -> int -> astatic option

val aplan_of : icplan -> int list

val ecands0 : rentry option -> env -> rel -> pat list -> fact list

val icands : itab -> imap -> env -> rel -> pat list -> fact list

val ioracle : itab -> imap -> oracle

val ioracle_old : itab -> imap -> db -> db -> oracle

val acands : itab -> imap -> ashape -> db -> fact list

type aentry = { ae_st : astatic; ae_groups : gmap; ae_size : int;
                ae_async : (gmap * value list) option;
                ae_hsync : ((gmap * value list) * kindex option) option }

type acache = { ac_entries : aentry list; ac_refused : int list }

val acache_empty : acache

type aconf = { cf_hints : int list; cf_budget : int }

val aconf_of : icplan -> int -> aconf

val aused : aentry list -> int

val mem_nat : int -> int list -> bool

val sel_a : int -> aentry -> bool

val sel_f : int -> aentry -> bool

val find_a : int -> aentry list -> aentry option

val find_fe : int -> aentry list -> aentry option

val aupd :
  (aentry -> bool) -> (aentry -> aentry) -> (aentry -> aentry) -> aentry list
  -> aentry list

val fo : fstatic -> gmap -> db

val fo_nil : fstatic -> gmap -> bool

val a_put_rows : itab -> imap -> rel -> gmap -> db -> itab * imap

val a_put : itab -> imap -> rel -> gmap -> itab * imap

val f_put_rows : itab -> imap -> fstatic -> gmap -> db -> itab * imap

val f_put : itab -> imap -> fstatic -> gmap -> itab * imap

val a_eq : aentry -> imap -> imap -> int -> bool

val h_eq : fstatic -> aentry -> imap -> imap -> int -> bool

val e_inval : int list -> aentry -> aentry

val e_hits : int list -> aentry -> bool

val ainval : int list -> acache -> acache

val e_seta : int list -> aentry -> aentry

val e_seth : int list -> kindex option -> aentry -> aentry

val hix :
  fstatic -> int -> ((gmap * value list) * kindex option) option -> gmap ->
  kindex option

val abuild : int -> int -> astatic -> itab -> imap -> aentry option

val sp_ix_of : isplan -> imap -> imap

val aserve :
  aconf -> icplan -> int -> isplan -> itab -> imap -> imap -> acache -> int
  list -> (((itab * imap) * (int -> bool)) * int list) option * acache

val ahint : aentry list -> int list -> int -> kindex option

val iindex1_h : (int -> kindex option) -> imap -> int -> imap

val iindex_h : (int -> kindex option) -> int list -> imap -> imap

val istratum_secondary_h :
  int -> (rel -> bool) -> int -> isplan -> itab -> imap -> rcache ->
  secondary_cache -> rec_cache -> (int -> kindex option) -> (((itab * imap)
  option * rcache) * secondary_cache) * rec_cache

type 'x srun =
  int -> isplan -> itab -> imap -> rcache -> 'x -> secondary_cache ->
  rec_cache -> (int -> kindex option) -> ((((itab * imap)
  option * rcache) * 'x) * secondary_cache) * rec_cache

val irun_agg :
  'a1 srun -> aconf -> icplan -> int -> int -> isplan list -> NatSet.t ->
  itab -> imap -> rcache -> 'a1 -> secondary_cache -> rec_cache -> acache ->
  int list -> (((((itab * imap)
  option * rcache) * 'a1) * secondary_cache) * rec_cache) * acache

val irun_agg_sec :
  aconf -> icplan -> int -> (rel -> bool) -> int -> int -> isplan list ->
  NatSet.t -> itab -> imap -> rcache -> secondary_cache -> rec_cache ->
  acache -> int list -> ((((itab * imap)
  option * rcache) * secondary_cache) * rec_cache) * acache

val citick_go_aggx :
  'a1 srun -> aconf -> icplan -> imap option -> int -> itab -> imap -> rel
  list -> db -> rcache -> 'a1 -> secondary_cache -> rec_cache -> acache ->
  ((((id_result
  option * rcache) * 'a1) * secondary_cache) * rec_cache) * acache

val citick_go_agg :
  aconf -> int -> icplan -> imap option -> int -> itab -> imap -> rel list ->
  db -> rcache -> secondary_cache -> rec_cache -> acache -> (((id_result
  option * rcache) * secondary_cache) * rec_cache) * acache

val sync_add :
  value list -> (gmap * value list) option -> (gmap * value list) option

val hsync_add :
  value list -> ((gmap * value list) * kindex option) option ->
  ((gmap * value list) * kindex option) option

val apatch_entry : itab -> imap -> db -> db -> aentry -> aentry

val afit : int -> aentry list -> aentry list

val apatch : aconf -> itab -> imap -> db -> db -> acache -> acache

val split_last0 : 'a1 list -> ('a1 list * 'a1) option

val noslot : colop list -> bool

val last_bind : colop list -> bool

val inner_only : int -> ctree -> bool

val outer_args : int -> cexpr list -> ctree list option

val tevals : value list -> ctree list -> value list option

val inner_pres : rel -> colop list -> db -> value list list

val inner_vals : rel -> colop list -> ctree -> db -> value list

val inner_vals_c : rel -> colop list -> cexpr -> db -> value list

type dnat = __dnat Lazy.t
and __dnat =
| DNat of int

val dforce : dnat -> int

val vlen : int -> value -> int

type coll = { co_rel : rel; co_os : colop list; co_t : ctree; co_rows : 
              db; co_val : value; co_len : dnat; co_sorted : bool }

val coll_make : rel -> colop list -> cexpr -> db -> coll

type klist = { kl_val : value; kl_len : dnat }

val coll_kl : coll -> klist

val coll_rows : coll -> db -> coll

val tk_unop_dec : unop -> unop -> bool

val tk_binop_dec : binop -> binop -> bool

val ctree_eq_dec : ctree -> ctree -> bool

val ctree_eqb : ctree -> ctree -> bool

val coll_key : rel -> colop list -> ctree -> coll -> bool

type dcoll = __dcoll Lazy.t
and __dcoll =
| DColl of coll

val dc_force : dcoll -> coll

type centry = (rel * int) * dcoll

val centry_key : rel -> colop list -> ctree -> centry -> bool

val coll_store :
  rel -> colop list -> ctree -> coll -> centry list -> centry list

val coll_obtain :
  rel -> colop list -> cexpr -> db -> centry list -> coll * centry list

val noskip : colop list -> bool

val recov : ctree -> int -> (value -> value option) option

val inj_ok : colop list -> ctree -> bool

val entry_rows : rentry option -> db

type wentry = { we_rel : rel; we_rows : db; we_co : klist }

val wentry_one : rel -> value list -> klist -> db * wentry

val we_has : wentry -> fact -> bool

type scoll = { sc_rel : rel; sc_os : colop list; sc_t : ctree; sc_kl : klist }

type dscoll = __dscoll Lazy.t
and __dscoll =
| DScoll of scoll

val ds_force : dscoll -> scoll

type sentry = (rel * int) * dscoll

val skey : rel -> colop list -> ctree -> sentry -> bool

val sc_store :
  rel -> colop list -> ctree -> scoll -> sentry list -> sentry list

val scoll_make : rel -> colop list -> cexpr -> db -> scoll

val scoll_obtain :
  rel -> colop list -> cexpr -> rentry option -> sentry list ->
  (scoll * sentry list) option

val collect_out :
  rel -> rstep list -> ctree list -> klist -> (db * wentry option) option

val collect_fast :
  rel list -> centry list -> sentry list -> rel list -> prule -> rstep list
  -> (((db * centry list) * sentry list) * wentry option) option

val count_body : ctree

val pairs_body : ctree

val enum_tree : ctree

val enum_win :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> value list
  -> value list

val vskip : int -> value -> value

val venum_win :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> value ->
  value list

val win_read : Big_int_Z.big_int -> Big_int_Z.big_int -> klist -> value list

val is_fst_of : int -> ctree -> bool

val half_at : int -> grid_half option -> grid_half option

val wb_go :
  rstep list -> int -> int -> int option -> grid_half option -> grid_half
  option -> grid_half option * grid_half option

val win_elems : grid_half -> grid_half -> klist -> value list -> value list

type tstep =
| TOrd of rstep
| TWin of rel * rentry option * kref * colop list * wentry * cexpr
   * grid_half * grid_half

val tw_exec : tstep list -> value list -> value list list

val we_find : rel -> wentry list -> wentry option

val tw_prepare : wentry list -> rstep list -> tstep list * bool

val window_fast : wentry list -> prule -> rstep list -> db option

type tk_cache = { tk_heads : rel list; tk_colls : centry list;
                  tk_wins : wentry list; tk_state : sentry list }

val tk_reset : tk_cache -> tk_cache

val collect_wanted : tk_cache -> prule -> bool

val topk_plan_out :
  int -> (rel -> bool) -> rel list -> itab -> imap -> iprule -> tk_cache ->
  secondary_cache -> (db * tk_cache) * secondary_cache

val topk_outputs :
  int -> (rel -> bool) -> rel list -> itab -> imap -> iprule list -> tk_cache
  -> secondary_cache -> (db * tk_cache) * secondary_cache

val istratum_topk :
  int -> (rel -> bool) -> rel list -> int -> isplan -> itab -> imap -> rcache
  -> tk_cache -> secondary_cache -> rec_cache -> ((((itab * imap)
  option * rcache) * tk_cache) * secondary_cache) * rec_cache

val irun_topk :
  int -> (rel -> bool) -> rel list -> int -> int -> isplan list -> NatSet.t
  -> itab -> imap -> rcache -> tk_cache -> secondary_cache -> rec_cache ->
  ((((itab * imap) option * rcache) * tk_cache) * secondary_cache) * rec_cache

val citick_go_topk :
  int -> icplan -> imap option -> int -> itab -> imap -> rel list -> db ->
  rcache -> tk_cache -> secondary_cache -> rec_cache -> (((id_result
  option * rcache) * tk_cache) * secondary_cache) * rec_cache

val vins : value -> value -> value

val vdel : value -> value -> value

val vins_all : value list -> value -> value

val vdel_all : value list -> value -> value

val patch_ready0 : coll -> db -> db -> bool

val coll_patch_with : coll -> db -> db -> coll

val coll_patch : coll -> db -> db -> coll option

val coll_follow : db -> db -> centry -> centry list

val vins_c : value -> value -> value * bool

val vdel_c : value -> value -> value * bool

val vins_n : (value * int) -> value -> value * int

val vdel_n : (value * int) -> value -> value * int

val vpatch : value list -> value list -> value -> int -> value * int

val kl_patch : value list -> value list -> klist -> klist

val scoll_patch : scoll -> db -> db -> scoll

val sc_follow : db -> db -> sentry -> sentry list

val tk_patch : db -> db -> tk_cache -> tk_cache

val enum_heads : pplan -> rel list

val topk_heads : icplan -> rel list

val tk_init : icplan -> tk_cache

val istratum_topk_h :
  int -> (rel -> bool) -> rel list -> int -> isplan -> itab -> imap -> rcache
  -> tk_cache -> secondary_cache -> rec_cache -> (int -> kindex option) ->
  ((((itab * imap) option * rcache) * tk_cache) * secondary_cache) * rec_cache

val run_topk : int -> (rel -> bool) -> rel list -> tk_cache srun

val citick_go_aggtk :
  aconf -> int -> icplan -> imap option -> int -> itab -> imap -> rel list ->
  db -> rcache -> tk_cache -> secondary_cache -> rec_cache -> acache ->
  ((((id_result
  option * rcache) * tk_cache) * secondary_cache) * rec_cache) * acache

val citick_go_pages :
  aconf -> int -> icplan -> imap option -> int -> itab -> imap -> rel list ->
  db -> rcache -> tk_cache -> secondary_cache -> rec_cache -> acache ->
  ((((id_result
  option * rcache) * tk_cache) * secondary_cache) * rec_cache) * acache

type first_buckets = rel list * db VMap.t

type carry =
| CNone0
| COld of pstate * rmap option
| CId of itab * imap * rel list * imap option * rcache
| CIx of rmap * first_buckets

type ist = { ist_cplan : cplan; ist_icp : icplan; ist_fuel : int;
             ist_wf : bool; ist_ids : bool; ist_sbudget : int;
             ist_secondary : secondary_cache; ist_rec : rec_cache;
             ist_topk : tk_cache; ist_store : drows; ist_c : carry;
             ist_aconf : aconf; ist_agg : acache }

val ist_db : ist -> db

val ist_plan : ist -> iplan

val ist_prog : ist -> prog

val ist_new_config : bool -> int -> int -> prog -> db -> ist

val ist_new_with : bool -> int -> prog -> db -> ist

val ist_new_secondary : int -> int -> prog -> db -> ist

val ist_new : int -> prog -> db -> ist

val ist_with : ist -> db -> ist

val ist_carried : ist -> bool

val ist_start : ist -> (pstate * rmap option) option

val ist_full : ist -> db -> (((ist * db) * db) * db) option

val apply_delta : db -> db -> db -> db

val state_view : drows -> drows -> db -> db -> drows

val ist_carry : bool -> icplan -> pstate -> rmap option -> carry

val itick_ok_ci : cplan -> db -> bool

val strict_rows : rel -> bool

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

val ix_build : db -> rmap

val ix_upd : rmap -> db -> db -> rmap

val ix_next : ist -> db -> db -> rmap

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

val cst_new_with : bool -> int -> prog -> rel list -> key0 list -> db -> cst

val cst_new_config :
  bool -> int -> int -> prog -> rel list -> key0 list -> db -> cst

val cst_new : int -> prog -> rel list -> key0 list -> db -> cst

type cstep = { sp_old : cst; sp_new : cst; sp_adds : db; sp_dels : db }

val cst_set : cst -> db -> cstep

val tick_views : cst -> ist -> db -> db -> view list option

val ist_first : ist -> rel -> value list -> db

val key_inc_first : db -> ist -> rel -> int list -> bool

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

module SortCost :
 functor (X:TotalLeBool') ->
 sig
  module S :
   sig
    val merge : X.t list -> X.t list -> X.t list

    val merge_list_to_stack :
      X.t list option list -> X.t list -> X.t list option list

    val merge_stack : X.t list option list -> X.t list

    val iter_merge : X.t list option list -> X.t list -> X.t list

    val sort : X.t list -> X.t list

    val flatten_stack : X.t list option list -> X.t list
   end

  val merge_cost : (X.t -> X.t -> int) -> X.t list -> X.t list -> int

  val mlts_cost :
    (X.t -> X.t -> int) -> X.t list option list -> X.t list -> int

  val mstack_cost : (X.t -> X.t -> int) -> X.t list option list -> int

  val iter_cost :
    (X.t -> X.t -> int) -> X.t list option list -> X.t list -> int

  val sort_cost : (X.t -> X.t -> int) -> X.t list -> int

  val pot : int -> int -> X.t list option list -> int

  val ssize : X.t list option list -> int
 end

val vcmp_c : value -> value -> int

val scmp_c : string -> string -> int

val vals_c : value list -> value list -> int

val fcmp_c : fact -> fact -> int

val vlsize : value list -> int

val merge_c : db -> db -> int

val fresh_c : db -> db -> int

val sorted_c : db -> int

val dedup_c : db -> int

module FSC :
 sig
  module S :
   sig
    val merge : fact list -> fact list -> fact list

    val merge_list_to_stack :
      fact list option list -> fact list -> fact list option list

    val merge_stack : fact list option list -> fact list

    val iter_merge : fact list option list -> fact list -> fact list

    val sort : fact list -> fact list

    val flatten_stack : fact list option list -> fact list
   end

  val merge_cost : (fact -> fact -> int) -> fact list -> fact list -> int

  val mlts_cost :
    (fact -> fact -> int) -> fact list option list -> fact list -> int

  val mstack_cost : (fact -> fact -> int) -> fact list option list -> int

  val iter_cost :
    (fact -> fact -> int) -> fact list option list -> fact list -> int

  val sort_cost : (fact -> fact -> int) -> fact list -> int

  val pot : int -> int -> fact list option list -> int

  val ssize : fact list option list -> int
 end

val norm_c : db -> int

val facts_eqb_c : fact list -> fact list -> int

val key_runs_c : (fact -> int) -> (fact -> value) -> db -> int

val bAL : int

val tfind_c : value -> 'a1 RMap.Raw.tree -> int

val tadd_c : value -> 'a1 RMap.Raw.tree -> int

val tall_c : 'a1 RMap.Raw.tree -> int

val find_c : value -> 'a1 RMap.t -> int

val add_c : value -> 'a1 RMap.t -> int

val all_c : 'a1 RMap.t -> int

val sfind_c : value -> RSet.Raw.tree -> int

val sins_c : value -> RSet.Raw.tree -> int

val smem_c : value -> RSet.t -> int

val sadd_c : value -> RSet.t -> int

val fold_c :
  ('a1 -> 'a2 -> int) -> ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> int

val ixt_find_c : value -> ixt -> int

val runs_find_c : value -> (value * fact list) list -> int

val kix_find_c : value -> kindex -> int

val keys_sorted_c : (value * fact list) list -> int

val ixt_mk_c : int -> int -> (value * fact list) list -> int

val build_kindex_c : (fact -> value) -> db -> int

val rm_get_c : rmap -> value -> int

val rm_first_c : rmap -> value -> int

val rm_put_c : rmap -> (value * fact list) -> int

val build_rmap_c : db -> int

val rm_index1_c : rmap -> rel -> int

val rm_index_c : rel list -> rmap -> int

val rm_merge_c : rmap -> (value * fact list) -> int

val rm_add_c : db -> rmap -> int

val rm_set_c : rmap -> rel -> int

val rm_clear_c : rel list -> rmap -> int

val rfacts_c : rmap -> rel -> int

val mC : value list -> int -> int

val veq_c : value -> value -> int

val strs_c : value -> int

val uc : unop -> value -> int

val bc : binop -> value -> value -> int

val tcost : value list -> ctree -> int

val bdepth : expr -> int

val ccost : value list -> cexpr -> int

val each_count : shape -> bexp

val each_shape : shape -> shape

val kval_c : value list -> kref -> int

val kix_cols_c : kindex -> int

val first2_e_c : rentry option -> rel -> value -> value option -> int

val ecands_c : rentry option -> value list -> rel -> kref -> int

val bpat : (string * shape) list -> pat -> bool

val pshapes :
  (rel -> int -> shape) -> rel -> int -> pat list -> (string * shape) list

val kpats : (string * shape) list -> pat list -> int list -> bool

val keyed :
  (rel -> int list list) -> (string * shape) list -> rel -> pat list -> bool

val exec_cols_c : colop list -> value list -> value list -> int

val rexec_c : rstep list -> value list -> int

val fkey :
  (rel -> int list list) -> (string * shape) list -> rel -> pat list -> bool

val lbinds : literal -> string list

val bvar : (string * shape) list -> string -> bool

val nob : literal list -> string -> bool

val pexp : string -> expr -> bool

val pin_of :
  (string * shape) list -> literal list -> string -> literal -> bool

val pinned :
  (rel -> int list list) -> (string * shape) list -> rel -> pat list ->
  literal list -> bool

val glen : expr -> (string * int) option

val gshape : (string * shape) list -> string -> int -> (string * shape) list

val gref : (string * shape) list -> expr -> (string * shape) list

val fZ : (rel -> int -> shape) -> int -> rel -> bexp

val eC :
  (rel -> bexp) -> (rel -> int -> shape) -> int -> int -> int -> rel -> bexp

val rOW : (rel -> bexp) -> int -> int -> int -> rel -> bexp

val lbound :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> int -> (string * shape) list ->
  literal list -> (bexp * bexp) option

val lvars : literal list -> int

val lgamma :
  (rel -> int -> shape) -> int -> (string * shape) list -> literal list ->
  (string * shape) list option

val kc : (value list * value) -> (value list * value) -> int

val kmerge_c : (value list * value) list -> (value list * value) list -> int

val kpairs_c : (value list * value) list list -> int

val kall_c : int -> (value list * value) list list -> int

val ksort_c : (value list * value) list -> int

val runs_c : (value list * value) list -> int

module VSC :
 sig
  module S :
   sig
    val merge : value list -> value list -> value list

    val merge_list_to_stack :
      value list option list -> value list -> value list option list

    val merge_stack : value list option list -> value list

    val iter_merge : value list option list -> value list -> value list

    val sort : value list -> value list

    val flatten_stack : value list option list -> value list
   end

  val merge_cost : (value -> value -> int) -> value list -> value list -> int

  val mlts_cost :
    (value -> value -> int) -> value list option list -> value list -> int

  val mstack_cost : (value -> value -> int) -> value list option list -> int

  val iter_cost :
    (value -> value -> int) -> value list option list -> value list -> int

  val sort_cost : (value -> value -> int) -> value list -> int

  val pot : int -> int -> value list option list -> int

  val ssize : value list option list -> int
 end

val vsorted_c : value list -> int

val vdedup_c : value list -> int

val canon_c : value list -> int

val apply_agg_c : (value list * value) list -> int

val lookup_c : (string * 'a1) list -> string -> int

val emaxn : expr -> int

val icost : env -> expr -> int

val mp_c : env -> pat list -> value list -> int

val pmaxn : pat list -> int

val mem_c : rel -> rel list -> int

val bv_c : env -> pat -> int

val first2_c : rmap -> rel -> value -> value option -> int

val cands_c0 : rel list -> rel list -> index -> env -> rel -> pat list -> int

val ebix_c : rel list -> rel list -> index -> db -> literal list -> env -> int

val lmaxn : literal list -> int

val eCI :
  (rel -> bexp) -> (rel -> int -> shape) -> int -> int -> int -> int -> int
  -> rel -> bexp

val rOWI : (rel -> bexp) -> int -> int -> int -> int -> rel -> bexp

val qI : int -> int -> int

val ibound :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> int -> int -> int -> (string * shape)
  list -> literal list -> (bexp * bexp) option

val ceval_list_c : value list -> cexpr list -> int

val heads_out_c : prule -> value list list -> int

val resolve_c : rmap -> pplan -> int

val plan_out_c : rmap -> prule -> int

val maxb : bexp list -> bexp

val sumb : bexp list -> bexp

val ebounds :
  int -> (string * shape) list -> expr list -> (shape * bexp) list option

val rule_K : rule -> int

val pis : string -> pat -> bool

val key_lit : string list -> literal list -> (rel * pat list) option

val key_src : rule -> rel option

val pidx : string -> pat list -> int

val vsrc : rule -> string -> (rel * int) option

val csrc : rule -> int -> (rel * int) option

val rbound :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp -> rule
  -> ((bexp * bexp) * bexp) option

val rcol : (rel -> int -> shape) -> int -> rule -> int -> shape

val rsols :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> rule -> bexp

val racol :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> rule -> shape

val dep_pat : string list -> pat -> bool

val dep_lookup :
  (rel -> int list list) -> string list -> rel -> pat list -> bool

val dep_pass :
  (rel -> int list list) -> string list -> literal list -> string list

val dep_close :
  int -> (rel -> int list list) -> string list -> literal list -> string list

val dep_seed : expr list -> int list -> string list

val dep_plain : literal list -> bool

val dep_one : (rel -> int list list) -> string list -> literal list -> bool

val dep_rule : (rel -> int list list) -> rule -> int list -> bool

val dep_head : (rel -> int list list) -> rule list -> rel -> int list -> bool

val kix_runs_c : kindex -> int

val cols_pay_c : fact list -> kindex -> int

val build_cols_c : int list -> fact list -> int

val cols_entry_c : int list -> fact list -> kindex -> int

val rm_index_cols1_c : rmap -> (rel * int list) -> int

val rm_index_cols_c : (rel * int list) list -> rmap -> int

val stratum_c : splan -> prule list -> rmap -> int

val rule_KI : rule -> int

val rule_NL : rule -> int

val isols :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> rule -> bexp

val keep_holds_c : rmap -> fact -> (string list * literal list) -> int

val lost_c : rmap -> (string list * literal list) list -> fact -> int

val in_rmap_c : rmap -> fact -> int

val outs_c : rmap -> rule list -> int

val lost : rmap -> nplan -> fact -> bool

val rel_delta_c0 : rmap -> nplan -> int

val next_one_c0 : rmap -> (((rmap * db) * db) * rel list) -> nplan -> int

val skip_c : rmap -> rel list -> rmap -> nplan -> int

val nskip_c : rmap option -> pstate -> rmap -> nplan -> int

val next_step_q_c :
  (nplan -> int) -> (nplan -> bool) -> rmap -> nplan list -> rmap -> int

val kbound :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> bexp -> (string list * literal list)
  -> bexp option

val kbounds :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> int -> int -> int -> int -> bexp -> (string list * literal list)
  list -> bexp option

val gbounds :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp -> rule
  list -> ((bexp * bexp) * bexp) list option

val gcost : ((bexp * bexp) * bexp) list -> bexp

val gcnt : ((bexp * bexp) * bexp) list -> bexp

val gsz : ((bexp * bexp) * bexp) list -> bexp

val fXb : (rel -> bexp) -> int -> rel -> bexp -> bexp

val normb : bexp -> bexp -> bexp -> bexp

val in_rmapb :
  (rel -> bexp) -> (rel -> int list list) -> (rel -> int -> shape) -> int ->
  int -> rel -> bexp -> bexp

val dbound :
  (rel -> bexp) -> (rel -> bexp) -> (rel -> int list list) -> (rel -> int ->
  shape) -> (rel -> int -> bexp) -> int -> int -> int -> int -> bexp -> nplan
  -> (((bexp * bexp) * bexp) * bexp) option

val dirty_c : rset -> rel list -> int

val dirty_in_c : rset option -> rel list -> int

val ch_c : rmap -> rmap -> rel list -> int

val rs_add_all_c : rel list -> rset -> int

val chs : rmap -> rmap -> splan -> rel list

val run_strata_cp_c :
  int -> (splan * prule list) list -> rset option -> rmap -> int

val nfind_c : int -> NatSet.Raw.tree -> int

val nins_c : int -> NatSet.Raw.tree -> int

val nmem_c : int -> NatSet.t -> int

val nadd_c : int -> NatSet.t -> int

val ds_add1_c : rdmap -> rel -> NatSet.t -> int

val ds_add_c : rdmap -> rel list -> NatSet.t -> int

val ds_of_c : rdmap -> rset -> int

val run_strata_ivm_r_c :
  int -> rdmap -> int -> (splan * prule list) list -> NatSet.t -> rset ->
  rmap -> rmap -> int

val rdn : (splan * prule list) list -> int

val sM : int -> value list -> int

val fINDC : int -> value list -> int

val nADD : int -> int

val dA1 : int -> value list -> int -> int -> int

val dsof_b : int -> value list -> int -> int -> int

val uniq_c : rel list -> int

val fact_rels_c : db -> int

val db_okb_c : reldecl list -> db -> int

val itick_cc : cplan -> pstate -> db -> int

val junk_c : iplan -> pstate -> int

val itick_ok_c0 : iplan -> pstate -> db -> int

val rs_of_c : rel list -> int

val after_c : cplan -> rmap option -> pstate -> db -> rmap -> int

val citick_go_ivm_c : cplan -> rmap option -> int -> pstate -> db -> int

val citick_ivm_c : cplan -> rmap option -> int -> pstate -> db -> int

val ist_start_c : ist -> int

val apply_delta_c : db -> db -> db -> int

val ist_tick_c : ist -> db -> int

val fast_path : ist -> db -> bool

val fast_path_c : ist -> db -> int

val index_of : rel -> rel list -> int option

val ctb : rel list -> rel -> bexp

val szb : rel list -> rel -> bexp

val ilb : rel list -> rel -> bexp

val lgsym : rel list -> int

val lgb : rel list -> bexp

val izsym : rel list -> int

val slgsym : rel list -> int -> int

val nfresh : rel list -> int -> int

type bcon =
| CGe of int * bexp
| CLog of int * bexp

val fSb : int -> bexp -> bexp

val fRb : (rel -> bexp) -> int -> rel -> bexp

val rdB : (rel -> bexp) -> (rel -> bexp) -> int -> int -> rel -> bexp

val ixB : (rel -> bexp) -> (rel -> bexp) -> int -> int -> rel -> bexp

val cixB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> (rel * int list) -> bexp

val sKBb :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> bexp -> nplan -> bexp

val nbcB :
  (rel -> bexp) -> int -> (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan
  -> bexp

val naB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp

val nrB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp

val nfB : (nplan -> ((bexp * bexp) * bexp) * bexp) -> nplan -> bexp

val afterB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
  ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
  iplan -> bexp

val stepB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> splan -> bexp
  -> bexp

val stepRB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> int -> int ->
  splan -> bexp -> bexp

val goB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
  ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
  bexp -> iplan -> (splan * prule list) list -> bexp list -> bexp

val istB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> value list -> (nplan ->
  ((bexp * bexp) * bexp) * bexp) -> bexp -> bexp -> bexp -> bexp -> bexp ->
  bexp -> bexp -> reldecl list -> iplan -> (splan * prule list) list -> bexp
  list -> bexp

val rcB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp

val rkB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp

val rzB : (rule -> (bexp * bexp) * bexp) -> rule -> bexp

val nfS : (rule -> (bexp * bexp) * bexp) -> splan -> bexp

val stratB :
  (rel -> bexp) -> (rel -> bexp) -> int -> int -> (rule ->
  (bexp * bexp) * bexp) -> bexp -> splan -> bexp

val joinl : shape -> shape list -> shape

val strat_okb : splan list -> bool

val rbd : ((bexp * bexp) * bexp) option -> (bexp * bexp) * bexp

val nbd :
  (((bexp * bexp) * bexp) * bexp) option -> ((bexp * bexp) * bexp) * bexp

val is_some : 'a1 option -> bool

val cands0 : nplan -> rule list

val an_pl : cplan -> iplan

val an_D : cplan -> reldecl list

val an_R : cplan -> rel list

val an_KS : cplan -> value list

val an_L : cplan -> int

val an_MC : cplan -> int

val an_srules : cplan -> rule list

val an_nrules : cplan -> rule list

val an_A : cplan -> int

val an_ct : cplan -> rel -> bexp

val an_sz : cplan -> rel -> bexp

val an_lg : cplan -> bexp

val an_n : cplan -> int

val int_col : cplan -> rel -> int -> bool

val an_iz : cplan -> bexp

val col_lim : cplan -> ((rel * int) * int) list -> rel -> int -> int option

val an_ukz : (rel * int list) list -> rel -> int list list

val agg_key : cplan -> rel -> int list list

val ar1_key : cplan -> rel -> int list list

val base_keys : cplan -> (rel * int list) list -> rel -> int list list

val dep_keys_at : (rel * int list list) list -> rel -> int list list

val dep_keys_upto :
  cplan -> (rel * int list) list -> (rel * int list list) list -> splan list
  -> (rel * int list list) list

val an_deptab : cplan -> (rel * int list) list -> (rel * int list list) list

val dep_keys : cplan -> (rel * int list) list -> rel -> int list list

val auto_keys : cplan -> (rel * int list) list -> rel -> int list list

val an_kz : cplan -> (rel * int list) list -> rel -> int list list

val unit_col : cplan -> rel -> int -> bool

val an_cs0 : cplan -> ((rel * int) * int) list -> rel -> int -> shape

val arity : cplan -> rel -> int

val rowb : cplan -> ((rel * int) * int) list -> rel -> bexp

val an_rz0 : cplan -> ((rel * int) * int) list -> rel -> bexp

val rcolz :
  cplan -> (rel * int list) list -> (rel -> int -> shape) -> rule -> int ->
  shape

val hcol :
  cplan -> (rel * int list) list -> (rel -> int -> shape) -> splan -> rel ->
  int -> shape

val tcol :
  cplan -> ((rel * int) * int) list -> (rel * shape list) list -> rel -> int
  -> shape

val tab_upto :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * shape
  list) list -> splan list -> (rel * shape list) list

val an_tab :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * shape
  list) list

val an_cs :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> rel -> int ->
  shape

val rdomb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel -> int
  -> bexp) -> rule -> int -> bexp

val hdom :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel -> int
  -> bexp) -> splan -> rel -> int -> bexp

val tdom : cplan -> (rel * bexp list) list -> rel -> int -> bexp

val dtab_upto :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * bexp
  list) list -> splan list -> (rel * bexp list) list

val an_dm :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> rel -> int ->
  bexp

val an_rbl :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp -> rule
  -> (bexp * bexp) * bexp

val an_rb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> rule ->
  (bexp * bexp) * bexp

val an_nb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> nplan ->
  ((bexp * bexp) * bexp) * bexp

val an_slb : cplan -> int -> bexp

val an_scbs :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp list

val an_NI : bexp

val an_NS : bexp

val an_FI : cplan -> bexp

val an_RZ : cplan -> ((rel * int) * int) list -> bexp

val an_FD : cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp

val an_FO : cplan -> bexp

val an_DL : cplan -> bexp

val an_W : cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp

val gcntb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> rule list ->
  bexp

val an_TB : cplan -> (rel * int list) list -> ((rel * int) * int) list -> bexp

val ctc : cplan -> rel -> bexp -> bcon list

val szc : cplan -> rel -> bexp -> bcon list

val capb : (rel * int) list -> rel -> int option

val an_base :
  cplan -> ((rel * int) * int) list -> (rel * int) list -> bcon list

val nocol : splan -> rel -> bool

val hcnt :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> splan -> rel
  -> bexp

val an_derived :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> bcon list

val an_sbody :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> int -> bexp

val an_slog :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> bcon list

val an_cons :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> bcon list

val cols01 : int list -> bool

val subR : cplan -> rel list -> bool

val rule_okb : cplan -> rel option -> rule -> bool

val sp_okb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> splan -> bool

val np_okb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> nplan -> bool

val an_ok : cplan -> (rel * int list) list -> ((rel * int) * int) list -> bool

val ints_vals :
  cplan -> ((rel * int) * int) list -> Big_int_Z.big_int -> rel -> int ->
  value list -> bool

type inputs_ok0 = __

val logkN : Big_int_Z.big_int -> Big_int_Z.big_int

val updN : (int -> Big_int_Z.big_int) -> bcon -> int -> Big_int_Z.big_int

val solveN :
  bcon list -> (int -> Big_int_Z.big_int) -> int -> Big_int_Z.big_int

val within0 : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val checkN : bcon list -> (int -> Big_int_Z.big_int) -> bool

val one_per_event : rel list

val input_keys : (rel * int list) list

val limitsN :
  cplan -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rel list -> int -> Big_int_Z.big_int

val sandbox_symbols :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> int -> Big_int_Z.big_int

val sandbox_W :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (int ->
  Big_int_Z.big_int) -> Big_int_Z.big_int

val sandbox_ok :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> (int -> Big_int_Z.big_int) -> bool

val vals_okb : (int -> Big_int_Z.big_int) -> value list -> bool

val keys_okb : (rel * int list) list -> db -> bool

val ints_okb :
  cplan -> ((rel * int) * int) list -> (int -> Big_int_Z.big_int) -> db ->
  bool

val inputs_okb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (int ->
  Big_int_Z.big_int) -> db -> bool

val capsb : (rel * int) list -> db -> bool

val commit_okb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> (int -> Big_int_Z.big_int) -> db -> db -> bool

val state_okb :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> (int -> Big_int_Z.big_int) -> db -> bool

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

val key_is : gv -> gv -> bool

val row_sat : (gv -> bool) -> gv list -> int -> bool

val lk_halve : int -> (int -> bool) -> int -> int -> int * int

val lk_search : int -> (int -> bool) -> int -> int -> int

val lk_first : (int -> bool) -> int -> int

val lk_run : int -> (int -> bool) -> int -> int -> int -> int

val lookup_first : gv -> gv list -> int

val lookup_count : gv -> gv list -> int

val lookup_rows : gv -> gv list -> gv list

val row_below : gv -> gv -> bool

val tab_rows : gv -> gv list option

val tabs_eqb : gv list -> gv list -> bool

val bs_result : int option -> gv option

val gmem : (gv -> gv -> comparison) -> gv -> gv list -> bool

val grow_eqb : gv -> gv -> bool

val ggstep : gv -> gv list -> gv list

val ggroup : gv list -> gv list

val growg : gv -> gv

val kdec1 : gv -> bool

val pgf_step : ctree -> gv -> gv -> gv option

val cfold : ctree -> value -> gv list -> gv option

val grefold : ctree -> value -> gv -> gv

val gfold_sem : ctree -> value -> gv list -> gv option

val tpair : int -> int -> int -> int -> gv -> gv option

val tpairs : int -> int -> int -> int -> gv list -> gv list option

val cl_adj : gv list -> gv -> gv list

val cl_join : gv list -> gv list -> gv list

val cl_pair : gv -> bool

val cl_dpair : gv -> bool

val cl_edges_ok : gv list -> bool

val cl_go : gv list -> int -> gv list -> gv list -> gv list option

type rpiece =
| RLit of string
| RStr of int
| RShow of int
| REsc of int
| RIf0 of int * string * string

val piece : gv list -> rpiece -> string option

val render : gv list -> rpiece list -> string option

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
| PLookup of int
| PArith of ctree
| PAppend of rpiece list
| PGroupFold of ty list * ty * ctree * value
| PGroupFoldT of ctree * value * int * int * int * int
| PClosure of ty list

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

val is_arith : binop -> bool

val as_arith : ge -> (ctree * ge list) option

val arith_part : ge -> ctree * ge list

val tshift : int -> ctree -> ctree

val cg_expr : int -> (int -> int) -> ctree -> ge option

val cg_ce : int -> (int -> int) -> cexpr -> ge option

type cctx = { cc_tab : (rel * int) list; cc_ty : (rel * ty list) list }

val tabof : cctx -> rel -> int option

val tyof : cctx -> rel -> ty list option

val sel0 : rel -> keys -> keys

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

val rules_of0 : rule list -> rel -> rule list

val typed_empty_rows : ty list -> ge -> ge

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

val rsort0 : rel list -> rel list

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

val cgh_next_b :
  bool -> cctx -> rule list -> (rel * (int * int)) list -> gstate ->
  (ge * (ge * ge)) list -> (gstate * (ge * (ge * ge)) list) option

val genh_b : bool -> int -> prog -> gcodec option

val genh : int -> prog -> gcodec option

val refree : gv -> bool

val refree_ge : ge -> bool

val refree_prog : gprog -> bool

val tab_ok : int -> int -> int -> ge list -> ge -> bool

val frame_ok : gprog -> int -> int -> bool

val genh_checked_b : bool -> int -> prog -> gcodec option

val genh_checked : int -> prog -> gcodec option

val genh_st_checked : int -> prog -> gcodec option

val states_of : prog -> rel list

val enc_c : (rel * ty list) list -> (rel * int) list -> (rel * int) -> ge

val glets : ge list -> ge -> ge

val gtrue : ge

val gfalse : ge

val gor : ge -> ge -> ge

val nonempty_in : int -> ge

val flag_of : (rel * int) list -> rel -> ge

val any_flag : (rel * int) list -> rel list -> ge

val stratum_rels : rule list -> rel list

val head_tup : cctx -> rel list -> ge option

type mstate = { ms_g : gstate; ms_flags : (rel * int) list;
                ms_cache : (rel * int) list; ms_valid : int }

val head_flag : int -> int -> int -> ty list -> ge

val proj_defs : int -> int -> ge list

val skip_stratum : int -> mstate -> rule list -> mstate option

val skip_strata : int -> mstate -> rule list list -> mstate option

val skip_heads : prog -> rel list

val next_reads : rule list -> rel -> rel list

val keep_rules : rule list -> rel -> rule list

val anti_ok : rel -> int -> (string list * literal list) list -> bool

val cgk_one :
  cctx -> rule list -> rel -> int -> int -> gstate ->
  (gstate * (int * (ge * ge)) list) option

val skip_next :
  cctx -> int -> (rel * int) list -> rule list -> (rel * (int * int)) list ->
  gstate -> ((int * int) * int) list -> (gstate * ((int * int) * int) list)
  option

val genm : int -> prog -> gcodec option

val tildes : int -> string

val wnames : int -> rel list

val flat_ty : ty -> bool

val elem_ok0 : ty -> bool

val cache_ty : ty -> bool

val heads_ok : reldecl list -> (ty -> bool) -> rule list -> bool

val reads_input : reldecl list -> rule list -> bool

val agg_rel : rel -> bool

val cacheable : reldecl list -> rule list -> bool

val plain_stratum : int -> mstate -> rule list -> mstate option

val wstratum : int -> reldecl list -> mstate -> rule list -> mstate option

val wstrata : int -> reldecl list -> mstate -> rule list list -> mstate option

val wheads : prog -> rel list

val view0 : int -> ge

val one_row : ge list -> ge

val nils : int -> ge list

val genw : int -> prog -> gcodec option

val genw_sts : prog -> ty list list option

val ixname : rel -> bool

val ix_strip : db -> db

type ixspec = { ixs_r : rel; ixs_c : int; ixs_ts : ty list; ixs_x : rel }

val ixs_n : ixspec -> int

val ixperm : int -> 'a1 list -> 'a1 list

val ix_vars : int -> string list

val ix_rule : ixspec -> rule

val ix_decl : ixspec -> reldecl

val ixknown : string list -> pat -> bool

val ix_first_known : string list -> int -> pat list -> int option

val ix_col : string list -> pat list -> int option

val ix_lookup : ixspec list -> rel -> int -> int -> ixspec option

val ix_atom : ixspec list -> string list -> rel -> pat list -> rel * pat list

val ix_body : ixspec list -> string list -> literal list -> literal list

val ix_rr : ixspec list -> rule -> rule

val ix_with : ixspec list -> prog -> prog

val ix_name : rel -> int -> rel

val ix_static : prog -> rel -> bool

val ix_cand : reldecl list -> (rel -> bool) -> rel -> ty list option

val ix_atom_spec :
  reldecl list -> (rel -> bool) -> string list -> rel -> pat list -> ixspec
  list

val ix_body_specs :
  reldecl list -> (rel -> bool) -> string list -> literal list -> ixspec list

val ix_dedup_specs : ixspec list -> ixspec list

val ix_specs_by : bool -> prog -> ixspec list

val ix_hyg : prog -> bool

val ix_spec_ok_b : ixspec list -> prog -> bool

val ix_sel_by : bool -> prog -> ixspec list

val ix_prog_by : bool -> prog -> prog

val ix_prog : prog -> prog

val genwx_by : bool -> int -> prog -> gcodec option

val genwx_sts_by : bool -> prog -> ty list list option

val genwx : int -> prog -> gcodec option

val genwx_sts : prog -> ty list list option

val map_rules : (rule -> rule) -> prog -> prog

val ord_ixable : prog -> rel list

val ord_rr : prog -> rule -> rule

val ord_prog : prog -> prog

val genwo_by : bool -> int -> prog -> gcodec option

val genwo_sts_by : bool -> prog -> ty list list option

val genwo : int -> prog -> gcodec option

val genwo_sts : prog -> ty list list option

val uses : int -> ge -> bool

val up : (int -> int) -> int -> int

val ren : (int -> int) -> ge -> ge

val pok : int -> rpiece -> bool

val shiftp : int -> rpiece -> rpiece

val lit1 : ge -> string option

val app_parts : ge -> (rpiece list * ge list) option

val join_parts : ge -> (ge * ge) option

val pc : int -> ge -> rpiece list * ge list

val writes : rpiece -> bool

val chain_rw : ge -> ge

val jf : int -> int

val jbody : ge -> ge

val len_minus_1_minus : ge -> ge -> ge

val jstep0 : ge -> ge

val join_loop : ge -> ge -> ge

val join_rw : ge -> ge

val abody_parts : ge -> ((ge * rpiece list) * ge list) option

val abody : ge -> bool

val seed_r : ge -> string -> ge option

val seed : ge -> string -> ge option

val pge1 : rpiece -> bool

val unshiftp : rpiece -> rpiece

val seed_parts :
  rpiece list -> ge list -> (((string * rpiece list) * ge) * ge list) option

val seed_rw : ge -> ge option

val wpos : int -> ge list -> int option

val sh2 : ge -> ge

val rix : ge -> ge -> ge

val rw : ge -> ge

val fz : ge -> ge

val fuse_prog : gprog -> gprog

val lbeq : (ge -> ge -> bool) -> ge list -> ge list -> bool

val peq : ge -> ge -> bool

val gbody0 : ge

val mbody : int -> ge

val vars_eq0 : ge list -> int list -> bool

val fpos : int -> ge list -> int option

val vpos : ge list -> int list -> int list option

val vstep : int -> ge -> ge

val emit : ge -> ((ge list * ge) * int) option

val vsub : int -> int list -> ge -> ge option

val xvars : ge list -> int list option

val ekey : int -> ge -> int list option

val kt : int -> int list -> ge

val rk : int -> int -> ge -> ge

val gpt : int -> int -> ge -> ge

val tag0 : int list -> ge -> int

val lead_ok : int list -> ge -> bool

val vgood : int list -> ge -> bool

val gp : int -> ty list -> int list -> int -> ge -> ge option

val gsub : int -> ty list -> int list -> bool -> int -> ge -> ge option

val gparts : ge -> ((((ty list * ty) * ge) * ge) * ge) option

val grw : ge -> ge option

val gz : ge -> ge

val gz_prog : gprog -> gprog

val fuse_all : gprog -> gprog

val nelit : rpiece list -> bool

val pmerge : int -> ge -> ge option

val emv : int list -> ge -> (ge * ge) option

val lo0 : ge -> bool

val rixp : ge -> ge -> ge

val psub : bool -> ge -> int -> int list -> ge -> ge option

val lsi : ge

val lsg : ge

type ovl = { ov_b : int; ov_p : int; ov_m : int; ov_ts : ty list }

val ovl_of : ovl list -> int -> ovl option

val flist : ovl -> ge

val mat : ovl -> ge

val shf : int -> int -> int -> int

val obnd : int option -> int -> bool -> int -> ge

val rlist : int -> ge -> ge -> ge

val oevents : ovl -> int option -> ge

val seg : int -> ge -> ge -> ge -> ge -> ge

val at_b : int -> ty list -> ge

val oev : ovl -> ge -> ge

val ocore_ev : ovl -> int option -> ge -> ge

val owin_empty : ovl -> int option -> ge

val ocore : ovl -> int option -> ge -> ge

val omax : ge -> ge -> ge

val oevarr : ovl -> int option -> ge

val oxe : ge

val orow : int -> ge

val oitem : ovl -> ge -> ge

val ocore1 : ovl -> int option -> ge -> ge

val owl : int option -> int -> ge

val olrows : ovl -> int option -> ge

val lsh : int -> int

val olist : ovl -> int option -> ge -> ge

val okrows : ovl -> int -> ge

val okey0 : ovl -> int -> ge -> ge

type oform =
| OFive
| OOnce
| OList
| OKey

val ocoref : oform -> ovl -> int option -> ge -> ge

val oscan : oform -> ovl -> int option -> ge -> ge -> ge -> ge -> ge

val gsize : ge -> int

val ocap : int

val olean : int

val oform_of : ovl list -> ge -> oform

val var_of0 : ge -> int option

val same_key : ge -> ge -> bool

val okform : ovl list -> ge -> ge -> ge -> oform

val dsub : ovl list -> ge -> ge

val omem : ovl -> ge

val onot_in : ovl -> ge -> ge

val is_delta : prog -> rel -> bool

val delta_states : prog -> rel list

val empty_tab : ty list -> ge

val compact_test : int -> int -> int -> ge

val cgd_core : ovl list -> ty list -> ge -> ge -> ge -> int -> ge list

val cgd_full : int -> int -> ty list -> ge

val cgd_upd : ovl -> ty list -> int -> int -> ge list

val cgd_ad : ty list -> int -> int -> int -> int -> int -> ge

val cgd_dl : ty list -> int -> int -> int -> int -> int -> ge

val cgd_one :
  cctx -> rule list -> ovl list -> rel -> ovl -> int -> int -> int -> int ->
  gstate -> (gstate * ((((int * int) * int) * ge) * ge)) option

val dnext :
  cctx -> int -> (rel * int) list -> rule list -> ovl list ->
  (rel * (int * int)) list -> (rel * (ovl * (int * int))) list -> gstate ->
  (((int * int) * int) * (int * int) option) list ->
  (gstate * (((int * int) * int) * (int * int) option) list) option

val dindex : rel list -> rel -> int

val lk0 : (rel * int) list -> rel -> int

val tsof : (rel * ty list) list -> rel -> ty list

val gend : int -> prog -> gcodec option

val gend_sts : prog -> ty list list option

val gendx : int -> prog -> gcodec option

val gendx_sts : prog -> ty list list option

val body_pos : literal list -> rel list

val inp_step : reldecl list -> rel list -> rule list -> rel list

val inp_rels : prog -> rel list

val iord_score :
  reldecl list -> rel list -> rel list -> string list -> literal -> int option

val iord_slow :
  reldecl list -> rel list -> rel list -> string list -> literal list -> int

val iord_rule : reldecl list -> rel list -> rel list -> rule -> rule

val iord_prog : prog -> prog

val gendo : int -> prog -> gcodec option

val gendo_sts : prog -> ty list list option

val gendo_prog : prog -> prog

type leaf =
| LCol of int
| LSub of Big_int_Z.big_int * int

val leaf_col : leaf -> int

val leaf_of : string list -> expr -> leaf option

val leaves_of : string list -> expr -> leaf list option

val covers : int -> leaf list -> bool

val leaf_ty : ty list -> leaf -> ty option

val leaf_ge : int -> ge -> leaf -> ge

val fmap : int -> leaf list -> ge

val smap : int -> leaf list -> ty list -> ge -> ge

val smap_raw : int -> leaf list -> ty list -> ty list -> ge -> ge

val key_at : string -> int -> pat list -> int option

val coll_parts :
  rule -> ((((((rel * rel) * int) * int) * rel) * int) * leaf list) option

type hsrc =
| HIn of int
| HRank
| HLeaf of int

val count_snds : expr -> int * expr

val bind_of : int -> string -> expr -> int option option

val binds_of :
  int -> string -> literal list -> ((string * int option) list * literal
  list) option

val simple_expr : string list -> expr -> bool

val head_src :
  string list -> (string * int option) list -> expr -> hsrc option

val win_parts :
  rel -> rel -> int -> int -> rule -> ((((rel * int) * ctree) * ctree) * hsrc
  list) option

type pspec0 = { ps_hc : rel; ps_hw : rel; ps_in : rel; ps_ka : int;
                ps_np : int; ps_src : rel; ps_ns : int; ps_ts : ty list;
                ps_lv : leaf list; ps_kts : ty list; ps_lo : ctree;
                ps_hi : ctree; ps_hs : hsrc list; ps_hts : ty list }

val reads0 : rule -> rel -> bool

val pspec_of : prog -> rule -> rule -> pspec0 option

val pspecs : prog -> pspec0 list

val pspecs_ok : pspec0 list -> bool

val leaf_eqb : leaf -> leaf -> bool

val leaves_eqb : leaf list -> leaf list -> bool

val coll_is : pspec0 -> rule -> bool

val hsrc_eqb : hsrc -> hsrc -> bool

val hsrcs_eqb : hsrc list -> hsrc list -> bool

val win_is : pspec0 -> rule -> bool

val hs_okb : int -> int -> hsrc list -> bool

val single : rule list -> bool

val list_eq_dec_b : ty list -> ty list -> bool

val pk_okb : reldecl list -> pspec0 list -> rule list list -> bool

val cc_drop : rel -> cctx -> cctx

val kcoll : mstate -> rule list -> rel -> int -> mstate

type kglob = { kg_b : int; kg_p : int; kg_m : int; kg_in : int }

val gmax0 : ge -> ge

val gmin : ge -> ge -> ge

val kprefix : kglob -> ty list -> ge -> ge

val ktable_empty : int -> ge

val kwindow_table : kglob -> ty list -> ge -> ge

val hsrc_ge : int -> hsrc -> ge

val kwin_row : pspec0 -> kglob -> int -> ge -> ge -> ge

val kwin :
  mstate -> rule list -> pspec0 -> kglob -> int -> int -> mstate option

val kstratum :
  int -> reldecl list -> (pspec0 * kglob) list -> mstate -> rule list ->
  mstate option

val kstrata :
  int -> reldecl list -> (pspec0 * kglob) list -> mstate -> rule list list ->
  mstate option

val ordered_patch : ty list -> int -> int -> int -> int -> ge -> ge -> ge list

val ordered_next :
  int -> leaf list -> ty list -> ty list -> int -> int -> int -> int -> int
  -> int -> ge list

val knext : pspec0 -> int -> int -> int -> int -> int -> int -> ge list

val knexts : (pspec0 * (int * int)) list -> int -> int -> ge list

type access_store = { access_src : rel; access_types : ty list;
                      access_order : int list }

val access_key_types : access_store -> ty list

val gendk_with :
  access_store list -> (cctx -> int -> ge list -> ge list) -> int -> prog ->
  gcodec option

val gendk : int -> prog -> gcodec option

val gendk_sts : prog -> ty list list option

val gendkx : int -> prog -> gcodec option

val gendkx_sts : prog -> ty list list option

val gendko : int -> prog -> gcodec option

val gendko_sts : prog -> ty list list option

val gendko_pages : prog -> int

val erase : gv -> gv

val tagged : gv list list -> gv list

val rdc : int -> ge -> bool

val gok : (int -> bool) -> ge -> bool

val gren : (int -> int) -> ge -> ge

val xnil_arr : ge

val vsig : int -> int -> int -> int

val inl : int -> int -> int -> ge list -> ge -> ge list option

val vshape : ge -> bool

val readers : int -> int -> ge list -> int list

val vpick_go : int -> int -> ge list -> ge list -> ge -> (int * int) option

val view_prog : int -> gprog -> gprog

val fuse_view : int -> gprog -> gprog

type sagg = { sa_rA : rule; sa_hs : rule list }

val sa_A : sagg -> rel

val recog_fst :
  rel -> int -> rule list -> ((rel * fkind) * value option) option

val dummy_sh : ashape

val sa_sh : sagg -> ashape

val sa_nk : sagg -> int

val sa_rec : sagg -> ((rel * fkind) * value option) option

val sa_h : sagg -> rel

val sa_fk : sagg -> fkind

val sa_zero : sagg -> value option

val sa_src : sagg -> rel list

val defines : rel list -> rule list -> bool

val reads1 : rel -> rule list -> bool

val pat_eq_dec : pat -> pat -> bool

val lit_eq_dec : literal -> literal -> bool

val when_eq_dec : when0 -> when0 -> bool

val rule_eq_dec : rule -> rule -> bool

val rules_eqb : rule list -> rule list -> bool

val sa_scan : sagg -> int -> rule list list -> bool

val derived_in : reldecl list -> rel -> bool

val sa_static1 : prog -> sagg -> bool

val keep_s : sagg -> rule list -> bool

val strip1 : sagg -> prog -> prog

val strip : sagg list -> prog -> prog

val saggs_ok : prog -> sagg list -> bool

val ecov : expr -> string list

val pat_ok0 : pat -> bool

val inj_ok0 : ashape -> bool

val sa_ok : sagg -> bool

val sum_kind : fkind -> bool

val tld : int -> string

val vnames : int -> string list

val wpats : int -> int -> string -> pat list

val xrule0 : rel -> rel -> int -> int -> int -> rule

val link : string -> pat list -> int option

val key_cells : int -> ge -> ge list

val row_key : int -> ge -> ge

val zc_of : fkind -> ge -> ge

val supd : int -> ty list -> fkind -> Big_int_Z.big_int -> ge

val hres : fkind -> int -> ge -> ge

val hbuild : int -> fkind -> gv option -> ge -> ge

val pairs_code : cctx -> rule -> expr -> ty list -> ty -> ge option

val nlookup : (int * ge) list -> int -> ge option

val is_ne : (int * ge) list -> ge -> ge -> ge -> ge option

val vsh : (int * ge) list -> int -> int -> ge -> ge

val vok : (int * ge) list -> ge -> bool

val vmapr :
  (int * ge) list -> (int * ge) list -> int -> int -> ge list -> ge list

val fold_of : rel -> rule list list -> rule list option

val sagg_cands : rule list list -> sagg list

val is_state : reldecl list -> rel -> bool

val flat_cols : reldecl list -> rel -> bool

val first_var : ashape -> string option

val a_types : reldecl list -> sagg -> (ty list * ty) option

val store_ok : reldecl list -> sagg -> bool

val saggs : prog -> sagg list

val ne_any : int list -> ge

type nglob = { ng_N : rel; ng_ts : ty list; ng_len : int; ng_c : int;
               ng_add : int; ng_del : int; ng_old : int;
               ng_oldo : (int * int) option; ng_new : int;
               ng_newo : (int * int) option }

type aglob = { ag_qin : int list; ag_dP : int; ag_aP : int; ag_Pold : 
               int; ag_S : int; ag_H : int; ag_negs : nglob list }

val ovl_old : nglob -> ovl list

val ovl_new : nglob -> ovl list

val reenc : ty list -> ge -> ge

val kbody : nglob -> ge

val kdef : nglob list -> ty -> ge

val krel : rel

val xdef : sagg -> ty list -> aglob -> int -> ge

val sgen :
  sagg -> ty list -> ty list -> ty list -> ty -> gv option -> aglob -> int ->
  ge list option

val sgen_len : int

val zc_elem : fkind -> ge -> ge

val srow_of : int -> fkind -> ge -> ge

val lgen :
  sagg -> ty list -> ty list -> ty list -> ty -> gv option -> int ->
  ((rel * ty list) * int) list -> int -> ge list option

val lgen_len : int -> int

val glob_of : ge -> int option

val is_enc : int -> ty list -> ge -> bool

val oeqb : (int * int) option -> (int * int) option -> bool

val apart_b : nglob list -> bool

val ne_tab : int -> ge

val genda_with :
  bool -> (sagg -> ty list -> ty list -> ty list -> ty -> gv option -> aglob
  -> int -> ge list option) -> (sagg -> ty list -> ty list -> ty list -> ty
  -> gv option -> int -> ((rel * ty list) * int) list -> int -> ge list
  option) -> sagg list -> (int -> prog -> gcodec option) -> int -> prog ->
  gcodec option

val genda_by : (int -> prog -> gcodec option) -> int -> prog -> gcodec option

val genda : int -> prog -> gcodec option

val gendkb : int -> prog -> gcodec option

val gendak : int -> prog -> gcodec option

val genda_prog : prog -> prog

val genda_sts_by :
  (prog -> ty list list option) -> prog -> ty list list option

val genda_sts : prog -> ty list list option

val gendkb_sts : int -> prog -> ty list list option

val gendak_sts : int -> prog -> ty list list option

val ix_names : rmap -> rel list

val ix_snapshot : rmap -> drows

val set_bucket : value -> db -> db VMap.t -> db VMap.t

val edit_bucket : rel list -> bool -> db VMap.t -> fact -> db VMap.t

val build_buckets : rel list -> drows -> first_buckets

val start_buckets : key0 list -> ist -> first_buckets

val next_buckets : first_buckets -> db -> db -> first_buckets

val ist_after_keys : key0 list -> ist -> db -> db -> ist

val ist_after : ist -> db -> db -> ist

val cst_after : cst -> db -> db -> cst

type gkind =
| KC
| KH
| KHS
| KM
| KW
| KD
| KK
| KA
| KAK

val gmode : int -> prog -> gkind -> (gcodec * gkind) option

type gst = { gs_c : cst; gs_mode : (gcodec * gkind) option;
             gs_tabs : ctabs option }

type gstep0 = { gp_old : gst; gp_new : gst; gp_step : cstep }

val gst_new_with :
  bool -> int -> prog -> rel list -> key0 list -> db -> gkind option -> gst

val gst_new_config :
  bool -> int -> int -> prog -> rel list -> key0 list -> db -> gkind option
  -> gst

val gst_new :
  int -> prog -> rel list -> key0 list -> db -> gkind option -> gst

val gst_set : gst -> db -> gstep0

val loadable : prog -> db -> bool

val gst_tabs : gst -> gcodec -> bool -> ctabs option

val retag_ref : ctabs -> ctabs

val retag : ctabs -> ctabs

val pre : gkind -> ctabs -> ctabs

val pre_in : gkind -> db -> db

val gst_tick : gst -> bool -> db -> (gstep0 * db) option

val gst_tick_compiled : gst -> bool -> db -> (gstep0 * db) option

val wc_zeros : int -> char list

val b_of : Big_int_Z.big_int -> char

val b_val : char -> Big_int_Z.big_int

val le_bytes : int -> Big_int_Z.big_int -> char list

val le_val : char list -> Big_int_Z.big_int

val enc_i64 : Big_int_Z.big_int -> char list

val s64 : Big_int_Z.big_int -> Big_int_Z.big_int

val enc_u32 : int -> char list

val dec_u32 : char list -> int

val wc_read_rev :
  (int -> char option) -> int -> int -> char list -> char list option

val wc_read : (int -> char option) -> int -> int -> char list option

val wc_flat : ty -> bool

val t_size : ty -> int

val t_align : ty -> int

val wc_up : int -> int -> int

val cols_end : ty list -> int -> int

val col_offs : ty list -> int -> int list

val row_size : ty list -> int

val row_layout : ty list -> Big_int_Z.big_int list * Big_int_Z.big_int

val enc_field : ty -> value -> int -> (char list * char list) option

val enc_cols :
  ty list -> value list -> int -> int -> (char list * char list) option

val enc_row : ty list -> value list -> int -> (char list * char list) option

val enc_rows0 :
  ty list -> value list list -> int -> (char list * char list) option

val wc_ok : ty list -> int -> bool

val encode_facts :
  ty list -> value list list -> int -> (char list * (int * int)) option

val enc_hdr : (int * int) list -> char list

val enc_rels_at :
  ty list list -> value list list list -> int -> (char list * (int * int)
  list) option

val encode_rels :
  ty list list -> value list list list -> int -> char list option

val encode_facts_s :
  ty list -> value list list -> int -> (string * (int * int)) option

val encode_rels_s :
  ty list list -> value list list list -> int -> string option

val dec_field : (int -> char option) -> ty -> int -> value option

val dec_cols :
  (int -> char option) -> ty list -> int -> int -> value list option

val dec_rows0 :
  (int -> char option) -> ty list -> int -> int -> value list list option

val decode_facts :
  (int -> char option) -> ty list -> int -> int -> value list list option

val decode_rels :
  (int -> char option) -> ty list list -> int -> value list list list option

val encode_rels_n :
  ty list list -> value list list list -> int -> string option

val decode_rels_n :
  (int -> int) -> (int -> int) -> (int -> int -> string option) -> ty list
  list -> int -> value list list list option

type vt =
| I32
| I64

val vt_eqb : vt -> vt -> bool

val width0 : vt -> Big_int_Z.big_int

val modulus : vt -> Big_int_Z.big_int

val wrap : vt -> Big_int_Z.big_int -> Big_int_Z.big_int

val signed : vt -> Big_int_Z.big_int -> Big_int_Z.big_int

type binop0 =
| BAdd0
| BSub
| BMul0
| BDivS
| BDivU
| BRemS
| BRemU
| BAnd
| BOr
| BXor
| BShl
| BShrS
| BShrU

type relop =
| REq
| RNe
| RLtS
| RLtU
| RLeS
| RLeU
| RGtS
| RGtU
| RGeS
| RGeU

val page_size : Big_int_Z.big_int

val max_pages : Big_int_Z.big_int

val byte_of_Z : Big_int_Z.big_int -> char

type packsize =
| P8
| P16
| P32

type sx =
| SX_S
| SX_U

type blocktype = vt option

type instr =
| IConst of vt * Big_int_Z.big_int
| IBin of vt * binop0
| IRel of vt * relop
| IEqz of vt
| IWrap
| IExtendS
| IExtendU
| IDrop
| ISelect
| INop
| ILocalGet of int
| ILocalSet of int
| ILocalTee of int
| IGlobalGet of int
| IGlobalSet of int
| ILoad of vt * (packsize * sx) option * Big_int_Z.big_int
| IStore of vt * packsize option * Big_int_Z.big_int
| IMemSize
| IMemGrow
| IMemFill
| IMemCopy
| IBlock of blocktype * instr list
| ILoop of blocktype * instr list
| IIf0 of blocktype * instr list * instr list
| IBr of int
| IBrIf of int
| IReturn
| ICall of int
| IUnreachable

type func = { fn_params : vt list; fn_results : vt list; fn_locals : 
              vt list; fn_body : instr list }

type global = { gl_type : vt; gl_mut : bool; gl_init : Big_int_Z.big_int }

type data = { d_offset : Big_int_Z.big_int; d_bytes : char list }

type export_desc =
| EFunc of int
| EMem
| EGlobal of int

type wmodule = { wm_funcs : func list; wm_globals : global list;
                 wm_mem_min : Big_int_Z.big_int;
                 wm_mem_max : Big_int_Z.big_int option; wm_data : data list;
                 wm_exports : (string * export_desc) list }

type functype = vt list * vt list

val wm_types : wmodule -> functype list

val find_export : string -> (string * export_desc) list -> export_desc option

val b : Big_int_Z.big_int -> char

val uleb_aux : int -> Big_int_Z.big_int -> char list

val uleb : Big_int_Z.big_int -> char list

val ulebN : Big_int_Z.big_int -> char list

val ulebn : int -> char list

val sleb_aux : int -> Big_int_Z.big_int -> char list

val sleb : Big_int_Z.big_int -> char list

val vec : ('a1 -> char list) -> 'a1 list -> char list

val name : string -> char list

val valtype : vt -> char

val blocktype_b : blocktype -> char

val functype_b : functype -> char list

val binop_index : binop0 -> Big_int_Z.big_int

val binop_op : vt -> binop0 -> Big_int_Z.big_int

val relop_index : relop -> Big_int_Z.big_int

val relop_op : vt -> relop -> Big_int_Z.big_int

val eqz_op : vt -> Big_int_Z.big_int

val load_op :
  vt -> (packsize * sx) option -> (Big_int_Z.big_int * Big_int_Z.big_int)
  option

val store_op :
  vt -> packsize option -> (Big_int_Z.big_int * Big_int_Z.big_int) option

val u32_max : Big_int_Z.big_int

val memarg : Big_int_Z.big_int -> Big_int_Z.big_int -> char list option

val obind0 : 'a1 option -> ('a1 -> 'a2 option) -> 'a2 option

val all_some1 : char list option list -> char list option

val end_b : char

val mem_op :
  (Big_int_Z.big_int * Big_int_Z.big_int) option -> Big_int_Z.big_int -> char
  list option

val instr_b : instr -> char list option

val expr_b : instr list -> char list option

val section : Big_int_Z.big_int -> char list -> char list

val runs0 : vt list -> (int * vt) list

val local_decl : (int * vt) -> char list

val code_b : func -> char list option

val limits_b :
  Big_int_Z.big_int -> Big_int_Z.big_int option -> char list option

val const_b : vt -> Big_int_Z.big_int -> char list

val global_b : global -> char list

val export_b : (string * export_desc) -> char list

val data_b : data -> char list option

val header : char list

val encode0 : wmodule -> char list option

type gty =
| YBot
| YU
| YB
| YI
| YS
| YT of gty list
| YSum of gty * gty
| YL of gty
| YA of gty
| YV of gty
| YRef of gty
| YRaw of ty list

val ty_gty : ty -> gty

val tys_eqb : ty list -> ty list -> bool

val join_list :
  (gty -> gty -> gty option) -> gty list -> gty list -> gty list option

val eqb_list : (gty -> gty -> bool) -> gty list -> gty list -> bool

val gty_eqb : gty -> gty -> bool

val join1 : gty -> gty -> gty option

val jc : gty -> gty -> gty option

val sub0 : gty -> gty -> bool

val up0 : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val talign : ty -> Big_int_Z.big_int

val msize_ty : ty -> Big_int_Z.big_int

val ty_end : ty list -> Big_int_Z.big_int -> Big_int_Z.big_int

val galign : gty -> Big_int_Z.big_int

val msize : gty -> Big_int_Z.big_int

val flat0 : gty -> vt list

val offsets : Big_int_Z.big_int -> gty list -> Big_int_Z.big_int list

val payload : Big_int_Z.big_int

val tab_base : Big_int_Z.big_int

val tab_hdr : int -> Big_int_Z.big_int

val str_bytes : string -> char list

val heap_base : int -> Big_int_Z.big_int

type prim_lib = { pl_funcs : func list;
                  pl_inst : (prim -> gty list -> (gty * func) option) }

val is_tab : gty -> gty option

val prim_rt : prim -> gty list -> gty option

val alloc_body : instr list

val alloc : func

val get_vars : int -> int -> instr list

val set_vars : int -> int -> instr list

val nflat : gty -> int

val coerce : gty -> gty -> int -> instr list

val load_at : int -> Big_int_Z.big_int -> gty -> instr list

val store_at : int -> Big_int_Z.big_int -> gty -> int -> instr list

val alloc_into : Big_int_Z.big_int -> int -> instr list

val alloc_dyn : int -> int -> instr list

val range_check : int -> instr list

type cst0 = { c_locals : vt list; c_data : char list; c_insts : func list }

val fresh0 : gty -> cst0 -> int * cst0

val fresh_vt : vt -> cst0 -> int * cst0

val fresh_many : gty list -> cst0 -> int list * cst0

val set_all : gty list -> int list -> instr list

val store_fields :
  int -> Big_int_Z.big_int -> gty list -> int list -> instr list

val mk_record : gty list -> cst0 -> instr list * cst0

val mk_sum : Big_int_Z.big_int -> gty -> cst0 -> instr list * cst0

val mk_cell : gty -> cst0 -> instr list * cst0

val add_data : char list -> cst0 -> cst0

val elem : gty -> gty option

val data_at : Big_int_Z.big_int -> cst0 -> Big_int_Z.big_int

val cconst :
  Big_int_Z.big_int -> gv -> cst0 -> ((gty * instr list) * cst0) option

val inst_base : prim_lib -> int

val add_inst : func -> cst0 -> cst0

val int_op : binop -> cst0 -> (instr list * cst0) option

val ring_tmpl : ctree -> bool

val has_mul : ctree -> bool

val mod_form : binop -> ctree -> ctree -> int option

val add_fix : int -> int -> instr list

val neg_fix : int -> int -> instr list

val mul_round :
  int -> int -> int -> int -> int -> Big_int_Z.big_int -> instr list

val mul_rounds : int -> int -> int -> int -> int -> int -> instr list

val mul_mod : int -> int -> int -> int -> int -> instr list

val mod_code :
  int list -> int -> int -> int -> int -> int -> ctree -> instr list option

val mod_tmpl : int list -> ctree -> int -> cst0 -> (instr list * cst0) option

val tmpl_code : int list -> ctree -> cst0 -> (instr list * cst0) option

val all_int : gty list -> bool

val lib_call :
  prim_lib -> prim -> gty list -> cst0 -> ((gty * instr list) * cst0) option

val cprim0 :
  prim_lib -> prim -> gty list -> cst0 -> ((gty * instr list) * cst0) option

val concat_code : int list -> int -> int -> int -> int -> instr list

val is_ref : gty -> bool

val as_arr : gty -> gty

val view_args : gty list -> cst0 -> instr list * cst0

val reads_tables : prim -> bool

val cprim :
  prim_lib -> prim -> gty list -> cst0 -> ((gty * instr list) * cst0) option

val uses0 : int -> ge -> bool

val is_scalar : gty -> bool

val map_code :
  gty -> int -> int -> int -> int -> int -> int -> instr list -> instr list
  -> instr list

val memo_body : ('a1 -> 'a2) -> 'a1 -> 'a2

val max_iter : int

val acc_fix : int -> (gty -> gty option) -> gty -> gty option

val fst4 : ((('a1 * 'a2) * 'a3) * 'a4) -> 'a1

val cexp0 :
  prim_lib -> Big_int_Z.big_int -> (gty * int) list -> (gty * int) list -> ge
  -> cst0 -> ((gty * instr list) * cst0) option

val cdefs :
  prim_lib -> Big_int_Z.big_int -> (gty * int) list -> ge list -> cst0 ->
  (((gty * int) list * instr list) * cst0) option

val flat_col : ty -> bool

val in_globals :
  int -> ty list list -> cst0 -> ((gty * int) list * instr list) * cst0

val out_code :
  int -> int -> int -> int -> int -> int -> int -> int -> int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> instr list

val outs_code :
  int -> int -> int -> int -> int -> int -> int -> int -> int -> gty list ->
  Big_int_Z.big_int list -> ty list list -> instr list

val out_ok : (gty * ty list) -> bool

val ctick :
  prim_lib -> Big_int_Z.big_int -> gprog -> ty list list -> ty list list ->
  (func * cst0) option

val tab_globals :
  int -> ty list list -> cst0 -> ((gty * int) list * instr list) * cst0

val tab_out :
  int -> int -> int -> gty -> Big_int_Z.big_int -> instr list option

val tabs_out :
  int -> int -> int -> gty list -> Big_int_Z.big_int list -> instr list option

val rows_epi :
  int -> gty list -> ty list list -> cst0 -> ((instr list * int) * cst0)
  option

val str_offs : ty list -> Big_int_Z.big_int list

val keep_str :
  int -> int -> int -> int -> int -> Big_int_Z.big_int -> instr list

val keep_tab :
  int -> int -> int -> int -> int -> int -> int -> ty list -> instr list

val move_tab : int -> int -> int -> int -> int -> ty list -> instr list

val counts_pro : int -> int list -> instr list

val keep_tabs :
  int -> int -> int -> int -> int -> int -> int -> int -> gty list -> ty list
  list -> instr list

val fresh_i32s : int -> cst0 -> int list * cst0

val tab_type_ok : (gty * ty list) -> bool

val row_size_ok : ty list -> bool

val cstep0 :
  prim_lib -> Big_int_Z.big_int -> gprog -> ty list list -> ty list list ->
  ty list list -> cst0 -> (func * cst0) option

val cload :
  prim_lib -> Big_int_Z.big_int -> gprog -> ty list list -> cst0 ->
  (func * cst0) option

val cdump :
  prim_lib -> Big_int_Z.big_int -> gprog -> ty list list -> cst0 ->
  (func * cst0) option

val tick_name : string

val alloc_name : string

val reset_name : string

val hp_name : string

val mem_name : string

val round8 : Big_int_Z.big_int -> Big_int_Z.big_int

val reset_func : Big_int_Z.big_int -> func

val compile_tick :
  prim_lib -> int -> gprog -> ty list list -> ty list list -> wmodule option

val entry_index : wmodule -> int

val compile_value : prim_lib -> gprog -> (wmodule * gty) option

val clear_func : Big_int_Z.big_int -> func

val reset_carried : func

val load_name : string

val step_name : string

val dump_name : string

val clear_name : string

val compile_carried :
  prim_lib -> gprog -> gprog -> gprog -> ty list list -> ty list list -> ty
  list list -> wmodule option

val mkfn : vt list -> vt list -> (cst0 -> instr list * cst0) -> func

val get : int -> instr

val set : int -> instr

val i32 : Big_int_Z.big_int -> instr

val i64 : Big_int_Z.big_int -> instr

val add0 : instr

val sub32 : instr

val mul32 : instr

val ld32 : Big_int_Z.big_int -> instr

val st32 : Big_int_Z.big_int -> instr

val sz : gty -> Big_int_Z.big_int

val sign3 : vt -> relop -> relop -> instr list -> instr list -> instr list

val str_cmp_code : int -> int -> cst0 -> instr list * cst0

val cmp_fields :
  (gty -> int -> int -> cst0 -> instr list * cst0) -> gty list ->
  Big_int_Z.big_int -> int -> int -> int -> cst0 -> instr list * cst0

val cmp_code : gty -> int -> int -> cst0 -> instr list * cst0

val spill : gty -> int -> cst0 -> (instr list * int) * cst0

val count_cells : int -> int -> int -> instr list

val sort_gen : bool -> gty -> func

val cur_end : gty -> int -> instr list

val cur_elem : gty -> int -> instr list

val cur_next : gty -> gty -> int -> instr list

val cur_len : gty -> int -> int -> int -> instr list

val merge_arr_fn : bool -> gty -> gty -> gty -> func

val ins_fn : gty -> gty -> func

val arr_fn : gty -> func

val get_fn : gty -> func

val bsearch_body :
  Big_int_Z.big_int -> instr list -> bool -> int -> int -> int -> int -> int
  -> int -> int -> instr list

val bsearch_fn : gty -> bool -> gty -> func option

val rbsearch_fn : gty -> func

val cmp2_fn : gty -> bool -> func

val concat_fn : func

val show_fn : func

val esc_len : int -> instr list

val put_bytes : int -> Big_int_Z.big_int list -> instr list

val escape_fn : func

val lower_fn : func

val chars_fn : func

val join_fn : func

val str_zs : string -> Big_int_Z.big_int list

val arg_offs : int -> gty list -> int list

val piece_ty : gty list -> rpiece -> bool

val lit_max : rpiece -> Big_int_Z.big_int

val show_into : int -> int -> int -> int -> int -> int -> instr list

val le_val0 : Big_int_Z.big_int list -> Big_int_Z.big_int

val sgn : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val put_lit_go :
  int -> int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> instr list

val put_lit : int -> Big_int_Z.big_int list -> instr list

val esc_mask : Big_int_Z.big_int

val esc_into : int -> int -> int -> int -> instr list

val append_fn : rpiece list -> gty list -> func option

val ld8 : instr

val max62 : Big_int_Z.big_int

val parse_int_fn : func

val char_len_fn : func

val bytes_eq : int -> int -> int -> int -> instr list

val prefix_fn : func

val byte_fn : func

val from_byte_fn : func

val slice_fn : func

val find_fn : func

val repeat_fn : func

val emit_str : int -> int -> int -> int -> int -> instr list

val split_fn : func

val rev_fn : gty -> func

val strlen_fn : func

val len_fn : func

val arr_id_fn : func

val bench_inst : prim -> gty list -> (gty * func) option

val bench_lib : prim_lib

val inner : string -> string -> ge -> ge -> ge -> ge

val lchoose : ty -> ge * ge

val gveq : gv -> gv -> bool

val primeq : prim -> prim -> bool

val teq : ge -> ge -> bool

val loopt : string -> ge

val rowexp : gv -> gv -> gv -> ge -> ge

val rowexp2 : gv -> gv -> ge

val r1g : int -> ge -> ge

val r1t : int -> gv -> gv -> gv -> ge -> ge

val memt : int -> int -> int -> int -> int -> bool -> bool -> gv -> gv -> ge

val r1p : ge -> (gv * gv) option

val r1m : int -> (string * string) -> ge -> (gv * gv) option

val mmp :
  ge -> (((((((int * int) * int) * int) * bool) * bool) * gv) * gv) option

val mm : int -> ge -> bool

val sel : int -> (string * string) -> ge -> ge -> ge

val rwt : int -> (string * string) -> ge -> ge

val selb : int -> (string * string) -> ge -> bool -> bool

val okc : int -> (string * string) -> ge -> bool

val ip :
  ge -> (((((((((((ty list * ty list) * int) * ty
  list) * ty) * ge) * ge) * ge) * ge) * ge) * ge) * ge) option

val r1o : ge -> (string * string) option

val findo : ge -> (string * string) option

val chk9 : int -> ge

val rrw : int -> ge -> ge option

val rdefs : int -> ge list -> ge list

val resp_prog : int -> gprog -> gprog

val fuse_resp : int -> gprog -> gprog

val fstep0 : ge

val cadd : ctree

val foldF : Big_int_Z.big_int -> ge

val caseF : ge

val tailt : rpiece list -> ge -> ge

val bodyt : int -> rpiece list -> ge -> ge

val bnd0 : int -> int -> bool -> ge

val innert : int -> int -> int -> bool -> bool -> rpiece list -> ge -> ge

val linet : ty list -> ty list -> int -> int -> ge -> ge

val tyl_eqb : ty list -> ty list -> bool

val rp_eq_dec : rpiece -> rpiece -> bool

val rpl_eqb : rpiece list -> rpiece list -> bool

val primeq2 : prim -> prim -> bool

val teq2 : ge -> ge -> bool

val ip2 :
  ge -> (((((((ty list * ty list) * int) * ty list) * ty) * ge) * ge) * ge)
  option

val lpar :
  ge -> (((((((((ty list * ty
  list) * int) * int) * int) * int) * bool) * bool) * rpiece
  list) * Big_int_Z.big_int) option

val fchoose : ty list -> ty -> bool

val frw : int -> ge -> ge option

val fdefs : int -> ge list -> ge list

val fold_prog : int -> gprog -> gprog

val fuse_fold : int -> gprog -> gprog

val innp : int -> int -> int -> int -> ge

val gtree : ge list -> ge -> ge

val outp : int -> ge list -> ge -> ge

val gtest : ge list -> ge

val gcond : int -> ge list -> ge

val tgf :
  ctree -> value -> ty list -> ty -> int -> int -> int -> int -> int -> ge
  list -> ge

val gcs : ge -> (ge list * ge) option

val tpar : ge -> (((((int * int) * int) * int) * int) * ge list) option

val tchoose : int -> int -> int -> bool

val tsub : ge -> ge option

val trw : ge -> ge option

val tdef0 : ge -> ge

val tab_prog : gprog -> gprog

val fuse_tab : int -> gprog -> gprog

val strcmp_loop : instr list

val word_loop : instr list

val four_step : instr list

val same_start : instr list

val f_strcmp : func

val concat_pre : instr list

val concat_post : instr list

val f_concat : int -> func

val flat_col0 : gty -> bool

val ccol : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr list

val ccols0 :
  int -> int -> int -> int -> gty list -> Big_int_Z.big_int -> instr list

val cmpb : int -> int -> int -> int -> gty list -> instr

val bs_pre : int -> int -> int -> instr list

val bs_post : int -> int -> int -> instr list

val bs_loop : instr list -> int -> int -> int -> instr list

val bs_body : int -> instr list -> instr list

val bs_locals : vt list

val flat_key : gty -> bool

val kcol : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr list

val kcmpb : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr

val raddr_set : Big_int_Z.big_int -> int -> int -> instr list

val rbs_test : int -> gty list -> instr list

val pbs_test : int -> gty -> Big_int_Z.big_int -> bool -> instr list

val f_rbs : gty list -> func

val f_pbs : gty -> gty -> bool -> func

val is_sub : prim -> bool

val primeq3 : prim -> prim -> bool

val teq3 : ge -> ge -> bool

val blk : ge -> ge -> ge -> ge -> ge -> ge list

val bcond : int -> ge -> ge list -> ge -> bool

val lbody : int -> rpiece list -> ge

val ainner : int -> int -> int -> bool -> bool -> rpiece list -> ge

val around : int -> int -> int -> int -> bool -> bool -> rpiece list -> ge

val aloop : int -> int -> int -> int -> bool -> bool -> rpiece list -> ge

val kstep0 : int -> ge

val kchk : int -> ge

val aroundF : int -> int -> rpiece list -> ge

val aloopF : int -> int -> rpiece list -> ge

val astep : int -> int -> ge

val achk : int -> int -> ge

val bodyx : int -> int -> int -> int -> bool -> bool -> rpiece list -> ge

val jloop : ge

val rowj : gv -> gv -> ge

val d11t : ty list -> ty list -> int -> int -> gv -> gv -> ge

val gtree3 : ge list -> ge -> ge

val scan19 : int -> ge

val tkt : int -> int -> int -> int -> ge

val a1t : int -> ge

val a2t : ge

val pc10t : int -> ge list -> int -> int -> int -> int -> ge

val gcond10 : int -> ge list -> int -> ge

val ct : int -> int -> int -> int -> int -> ge list -> ge list -> int -> ge

val fresp : gv -> gv -> ge

val ft :
  int -> Big_int_Z.big_int -> int -> int -> int -> int -> int -> ge -> gv ->
  gv -> ge

val d9par :
  ge -> (((((int * ty list) * ty) * Big_int_Z.big_int) * ge) * ge) option

val lpar2 :
  ge -> ((((((((ty list * ty
  list) * int) * int) * int) * int) * bool) * bool) * rpiece list) option

val gcs3 : ge -> (ge list * ge) option

val d10p : ge -> (((((int * ge list) * int) * int) * int) * int) option

val d10par :
  ge -> (((((((((((ty list * ty list) * int) * ty
  list) * ty) * ge) * int) * ge list) * int) * int) * int) * int) option

val d11par : ge -> ((((ty list * ty list) * int) * gv) * gv) option

val lsel :
  bool -> int -> int -> int -> int -> bool -> bool -> rpiece list -> ge

val lrw : bool -> int -> ge -> ge -> ge -> (ge * ge) option

val lscan : bool -> int -> ge list -> ge list -> ge -> ge list option

val lines_prog : bool -> int -> gprog -> gprog

val fuse_lines : bool -> int -> gprog -> gprog

val gveqr : gv -> gv -> bool

val tyleq : ty list -> ty list -> bool

val primeqr : prim -> prim -> bool

val lbr : (ge -> ge -> bool) -> ge list -> ge list -> bool

val teqr : ge -> ge -> bool

val bst0 : int -> bool -> ge

val edget : int -> ge

val joint : int -> int -> ge

val newst : ty list -> int -> int -> ge

val roundt : ty list -> int -> ge

val bodyt0 : ty list -> int -> int -> ge

val condt : ge

val fastt : ty list -> Big_int_Z.big_int -> ge -> int -> ge

val tcpar : ge -> (ty list * int) option

val epar : ge -> int option

val rrw0 : int -> ge -> ge option

val rdefs0 : int -> ge list -> ge list

val reach_prog : int -> gprog -> gprog

val fuse_reach : int -> gprog -> gprog

val retain_body : ge

val same_table : ge -> ge -> ge

val retain_array : int -> ge -> ge

val retain_candidate : int -> ge -> int option

val retain_def : ge -> int -> ge -> ge

val retain_defs : ge -> int -> ge list -> ge list

val retain_prog : int -> gprog -> gprog

val show_loop : instr list

val show_set : instr list

val show_end : instr list

val show_pre : instr list

val f_show : int -> func

val cw1 : int -> int -> Big_int_Z.big_int -> Big_int_Z.big_int -> instr list

val copy_words :
  int -> int -> int -> Big_int_Z.big_int -> Big_int_Z.big_int -> instr list

val copy_row_w :
  Big_int_Z.big_int -> int -> int -> Big_int_Z.big_int -> instr list

val copy_row : Big_int_Z.big_int -> int -> instr list

val adv : Big_int_Z.big_int -> int -> instr list

val mv_body : bool -> gty list -> instr list

val mv_pre : Big_int_Z.big_int -> instr list

val copy_rest : int -> int -> instr list

val mv_tail : bool -> Big_int_Z.big_int -> instr list

val f_mergev : bool -> gty list -> func

val mtail : bool -> instr list

val mvg : Big_int_Z.big_int -> instr -> bool -> instr list

val scan : Big_int_Z.big_int -> instr -> int -> instr list

val scanblk : Big_int_Z.big_int -> instr -> int -> instr

val mergeblk : Big_int_Z.big_int -> instr -> bool -> instr

val pass_a1 : Big_int_Z.big_int -> instr list

val pass_a2 : Big_int_Z.big_int -> instr list

val pass_a3 : instr list

val pass_b2 : instr list

val pass_body : Big_int_Z.big_int -> instr -> instr list

val passblk : Big_int_Z.big_int -> instr -> instr

val outer_body : Big_int_Z.big_int -> instr -> instr list

val ph1_body : instr -> instr list

val ph_alloc : Big_int_Z.big_int -> instr list

val ph2_body : Big_int_Z.big_int -> instr list

val ph1blk : instr -> instr

val ph2blk : Big_int_Z.big_int -> instr

val ph3blk : Big_int_Z.big_int -> instr -> instr

val ph3 : Big_int_Z.big_int -> instr -> instr list

val sort_body : Big_int_Z.big_int -> instr -> instr list

val f_sortv : gty -> instr -> func

val f_sortrows : gty list -> func

val flat_val : gty -> bool

val vcode : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr list

val pcmpb : int -> int -> int -> int -> gty list -> gty -> instr

val f_sortpairs : gty list -> gty -> func

val esc_mask0 : Big_int_Z.big_int

val spc_code : instr list

val ext_code : instr list

val load_c : instr list

val next_i : instr list

val p1_body : instr list

val p1blk : instr

val put_go : Big_int_Z.big_int list -> Big_int_Z.big_int -> instr list

val put : Big_int_Z.big_int list -> instr list

val ent_code : instr list

val plain_code : instr list

val p2_body : instr list

val p2blk : instr

val p2_part : int -> instr list

val esc_body : int -> instr list

val f_escape : int -> func

val j1_body : instr list

val j2_body : instr list

val j1blk : instr

val j2blk : instr

val j_rest : int -> instr list

val f_join : int -> func

val pi_body : instr list

val piblk : instr

val pi_sign : instr list

val f_parse_int : func

val cl_body : instr list

val f_charlen : func

val div_fast : int -> instr list

val div_slow : int -> instr list

val pw : int -> Big_int_Z.big_int -> Big_int_Z.big_int list

val cnt_code : int -> int -> instr list

val dig_body : int -> int -> int -> instr list -> instr list

val dig_code :
  int -> int -> int -> int -> int -> int -> instr list -> instr list

val show_p : int -> int -> int -> int -> int -> int -> instr list

val esc_test : int -> instr list

val esc_ent : int -> int -> instr list

val esc_put1 : int -> int -> instr list

val esc_lbody : int -> int -> int -> int -> instr list

val esc_p : int -> int -> int -> int -> instr list

val ap_locals : vt list

val ap_piece : int -> (int -> int) -> rpiece -> instr list

val ap_dyn : (int -> int) -> rpiece -> instr list

val ap_lits : rpiece list -> Big_int_Z.big_int

val ap_pre : int -> (int -> int) -> rpiece list -> instr list

val ap_post : int -> instr list

val ap_body : int -> (int -> int) -> rpiece list -> instr list

val ap_ok : gty list -> rpiece list -> bool

val f_append_p : rpiece list -> gty list -> func option

val prim_okA : prim -> bool

val prim_okA2 : prim -> ge list -> bool

val okA : ge -> bool

val f_cmp_ii : func

val tf_hconst : Big_int_Z.big_int

val li : int

val lcap : int

val lT : int

val lF : int

val lU : int

val lm : int

val lrow0 : int

val lkey : int

val lh : int

val ls : int

val lx : int

val lout : int

val lmem : int

val lj : int

val lc : int

val lt : int

val lr : int

val tf_locals : vt list

val tf_field : Big_int_Z.big_int -> instr list

val tf_check : instr list

val tf_setup : instr list

val slot_of0 : int -> instr list

val flag_of0 : int -> instr list

val tf_scan : Big_int_Z.big_int -> int -> int -> instr list

val uaddr : int -> instr list

val ukey : int -> Big_int_Z.big_int -> instr list

val tf_sift : instr

val tf_sort : instr list

val tf_emit : instr list

val tf_body : Big_int_Z.big_int -> int -> int -> instr list

val f_tabfold : Big_int_Z.big_int -> int -> int -> bool -> func

val lmin : int

val lmax : int

val lend : int

val lprev : int

val tfd_check : int -> instr list

val tfd_cond : instr list

val tfd_setup : instr list

val tfd_scan : Big_int_Z.big_int -> int -> int -> instr list

val tfd_emit : instr list

val tfd_body : Big_int_Z.big_int -> int -> int -> instr list

val f_tabfold_dense : Big_int_Z.big_int -> int -> int -> bool -> func

val tfp_ok : int -> int -> int -> bool

val tfp_body : Big_int_Z.big_int -> int -> int -> instr list

val tfp_pro : instr list

val tfp_locals : vt list

val f_tabfold_p : Big_int_Z.big_int -> int -> int -> bool -> func

val tabfold_st : prim -> gty list -> (gty * func) option

val lelem : gty -> bool

val cmp_col : gty -> bool

val cmp_row : gty list -> gty list -> bool

val eblk : int -> int -> int -> int -> gty -> instr

val lbody0 : int -> int -> int -> int -> gty -> instr list

val lblk : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr

val lcol : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr list

val ccolL : int -> int -> int -> int -> gty -> Big_int_Z.big_int -> instr list

val ccolsL :
  int -> int -> int -> int -> gty list -> Big_int_Z.big_int -> instr list

val cmpbL : int -> int -> int -> int -> gty list -> instr

val inline_tree : gty -> bool

val f_arr_list : gty -> func

val arr_list_ready : gty -> bool

val ptr_tree : gty -> bool

val arr_ptr_ready : gty -> bool

val f_sortrowsL : gty list -> func

val sortl_ready : gty list -> bool

val f_rowcmpL : gty list -> func

val f_roweqL : gty list -> func

val gcmpi : instr

val z0 : Big_int_Z.big_int -> Big_int_Z.big_int

val okz : Big_int_Z.big_int -> Big_int_Z.big_int

val gstart : Big_int_Z.big_int -> instr list

val gadd0 : instr list

val gemit : instr list

val gloop : Big_int_Z.big_int -> instr list

val gf_pre : instr list

val gf_code : Big_int_Z.big_int -> instr list

val gf_locals : vt list

val f_gfold_p : Big_int_Z.big_int -> func

val gout_ty : gty

val gfold_st : prim -> gty list -> (gty * func) option

val clq_max64 : Big_int_Z.big_int

val clq_min64 : Big_int_Z.big_int

val clq_rowa : int -> int -> instr list

val clq_incr : int -> instr list

val clq_fori : int -> int -> instr list -> instr list

val clq_mm : int -> instr list

val clq_scan : int -> int -> int -> instr list

val clq_epre : int -> instr list

val clq_runp : int -> int -> instr list

val clq_epass : int -> instr list

val clq_setup : int -> instr list

val clq_push : int -> instr list

val clq_bound : int -> Big_int_Z.big_int -> instr list

val clq_bfs : int -> instr list

val clq_emit : int -> instr list

val clq_group : int -> instr list

val clq_body : int -> int -> instr list

val clq_locals : vt list

val f_closure2 : bool -> func

val tq_addr : Big_int_Z.big_int -> int -> instr list

val tq_test : instr list

val tq_rows : Big_int_Z.big_int -> instr list

val tq_post : instr list

val tq_body : gty list -> instr list

val tq_head : instr list

val f_tabeq_rows : gty list -> func

val f_tabeq_counts : func

val tabeq_st : prim -> gty list -> (gty * func) option

val num_key : gty -> bool

val klt : gty -> int -> instr list

val keq : gty -> int -> instr list

val halve_pre : int -> int -> int -> int -> Big_int_Z.big_int -> instr list

val halve_post : int -> int -> int -> instr list

val halve_body :
  int -> int -> int -> int -> Big_int_Z.big_int -> instr list -> instr list

val few : Big_int_Z.big_int

val step_code : int -> Big_int_Z.big_int -> instr list -> instr list

val long_code : int -> Big_int_Z.big_int -> instr list -> instr list

val count_code : int -> Big_int_Z.big_int -> instr list -> instr list

val find_num : int -> Big_int_Z.big_int -> gty -> instr list

val tail_num : int -> Big_int_Z.big_int -> gty -> instr list

val str_test : int -> Big_int_Z.big_int -> instr list

val str_post : int -> instr list

val str_loop : int -> Big_int_Z.big_int -> instr list

val find_str : int -> Big_int_Z.big_int -> instr list

val tail_str : int -> Big_int_Z.big_int -> instr list

val lookup_body : int -> Big_int_Z.big_int -> gty -> instr list

val f_lookup : gty -> gty -> func

val lookup_st : prim -> gty list -> (gty * func) option

val f_tolist : func

val f_nil_vec : func

val f_nil_arr : func

val f_nil_l : bool -> func

val f_nil_r : func

val f_nil_rl : func

val f_nil_ll : bool -> func

val f_eq_nil2 : func

val f_eq_nil_l : func

val f_eq_nil_r : func

val listeq_st : prim -> gty list -> (gty * func) option

val ch_pre : instr list

val ch_body : instr list

val f_chars : func

val lw_pre : instr list

val lw_body : instr list

val f_lower : func

val sortw_ready : ty list -> gty list -> bool

val f_cmp_ss : func

val f_byte_at : func

val ins_list_setup : Big_int_Z.big_int -> instr list

val ins_vec_setup : instr list

val ins_load : instr list

val ins_back : Big_int_Z.big_int -> instr list

val ins_grow_stores : instr list

val ins_grow : Big_int_Z.big_int -> instr list

val ins_choose : Big_int_Z.big_int -> instr list

val ins_merge : gty list -> instr list

val ins_find_loop : Big_int_Z.big_int -> gty list -> instr list

val ins_find_pre : instr list

val ins_find_post : Big_int_Z.big_int -> instr list

val ins_find : Big_int_Z.big_int -> gty list -> instr list

val ins_tail_copy : Big_int_Z.big_int -> instr list

val ins_tail : gty list -> instr list

val ins_body : gty list -> instr list

val ins_types : vt list

val f_insrows : gty -> gty list -> func

val l2a : Big_int_Z.big_int -> instr list

val mg : bool -> gty list -> instr list

val ml_locals : vt list

val f_mergevl : bool -> gty list -> func

val f_mergelv : bool -> gty list -> func

val ml_ready : gty list -> gty list -> bool

val mgL : bool -> gty list -> instr list

val f_mergevvL : bool -> gty list -> func

val f_mergevlL : bool -> gty list -> func

val f_mergelvL : bool -> gty list -> func

val mll_ready : gty list -> gty list -> bool

val f_rowcmp_g : gty list -> func

val f_roweq_g : gty list -> func

val streq_pre : instr list

val streq_ends : instr list

val streq_first : instr list

val streq_short : instr list

val f_streq : func

val prefix_pre : instr list

val f_prefix : func

val f_len : func

val f_arr_id : func

val proved_funcs : func list

val flat_row : gty list -> gty list -> bool

val proved_inst : prim -> gty list -> (gty * func) option

val proved_lib : prim_lib

val st_inst : prim -> gty list -> (gty * func) option

val proved_inst_st : prim -> gty list -> (gty * func) option

val proved_lib_st : prim_lib

val mixed_lib : prim_lib

val hconst : Big_int_Z.big_int

val hash_words : int -> Big_int_Z.big_int -> instr list

val slot_addr : instr list

val claim : gty list -> instr list

val probe_body : gty list -> gty -> instr list

val probeblk : gty list -> gty -> instr

val insert : instr list

val hstart : gty list -> gty -> instr list

val hslot : instr list

val hbody : gty list -> gty -> instr list

val hblk : gty list -> gty -> instr

val gsetup : gty list -> gty -> instr list

val ksetup : gty list -> instr list

val ksortblk : gty list -> instr

val wbody : gty list -> gty -> instr list

val wblk : gty list -> gty -> instr

val ebody : gty list -> gty -> instr list

val eblk0 : gty list -> gty -> instr

val esetup : gty list -> gty -> instr list

val fsetup : gty list -> gty -> instr list

val fsort : gty list -> gty -> instr list

val gphase : gty list -> gty -> instr list

val g_alloc : gty list -> gty -> instr list

val group_body : gty list -> gty -> instr list

val f_groupv : gty list -> gty -> func

val rowa : int -> instr list

val gf_step : instr list

val gf_group : instr

val gf_emit : Big_int_Z.big_int -> instr list

val gf_groups : instr list

val f_groupfold : Big_int_Z.big_int -> func

val cl_max64 : Big_int_Z.big_int

val cl_min64 : Big_int_Z.big_int

val cl_rowa : int -> int -> instr list

val cl_incr : int -> instr list

val cl_fori : int -> int -> instr list -> instr list

val cl_chk_sorted : int -> int -> int -> instr list

val cl_minmax : int -> int -> int -> instr list

val cl_setup : int -> instr list

val cl_runs : int -> instr list

val cl_push : int -> instr list

val cl_bfs : int -> instr list

val cl_emit : int -> instr list

val cl_group : int -> instr list

val cl_body0 : int -> int -> instr list

val cl_locals : vt list

val f_closure : bool -> func

val reclaim_name : string

val calls_below : int -> instr -> bool

val calls_ok : wmodule -> bool

val rc_p : int

val rc_e : int

val rc_s : int

val rc_l : int

val rc_d : int

val rc_f : int

val rc_q : int

val rc_g : int

val rc_t : int

val rc_r : int

val rc_tgs : ty list list -> gty list

val copy_all : ty list list -> instr list

val copy_back : Big_int_Z.big_int -> ty list list -> instr list

val reclaim_body : Big_int_Z.big_int -> ty list list -> instr list

val reclaim_func : Big_int_Z.big_int -> ty list list -> func

val add_func : wmodule -> string -> func -> wmodule

val data_within : wmodule -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val no_export : string -> wmodule -> bool

val add_reclaim : wmodule -> ty list list -> wmodule option

val add_export : wmodule -> (string * export_desc) -> wmodule

type expr_oracle = int -> (int -> int) -> ctree -> ge option

type rule_oracle = cctx -> rule -> ge option

type wasm_oracle =
  (gty * int) list -> (gty * int) list -> ge -> cst0 -> ((gty * instr
  list) * cst0) option

val cert_cg_expr : expr_oracle -> int -> (int -> int) -> ctree -> ge option

val cert_cg_ce : expr_oracle -> int -> (int -> int) -> cexpr -> ge option

val cert_cg_plan :
  expr_oracle -> cctx -> int -> gplan -> (int -> ge option) -> ge option

val cert_cg_rule : expr_oracle -> cctx -> rule -> ge option

val cert_cg_merge :
  rule_oracle -> (rule -> cctx) -> ty list -> rule list -> ge -> ge option

val cert_cg_head : rule_oracle -> cctx -> rule list -> rel -> ge -> ge option

val cert_cg_heads :
  rule_oracle -> cctx -> rule list -> rel list -> gstate -> gstate option

val cert_sn_news :
  rule_oracle -> cctx -> cctx -> rule list -> rel list -> int list -> bool ->
  ge list option

val cert_cg_rec :
  rule_oracle -> int -> rule list -> rel list -> gstate -> gstate option

val cert_cg_stratum :
  rule_oracle -> int -> gstate -> rule list -> gstate option

val cert_cg_strata :
  rule_oracle -> int -> gstate -> rule list list -> gstate option

val cert_cgh_next_b :
  rule_oracle -> bool -> cctx -> rule list -> (rel * (int * int)) list ->
  gstate -> (ge * (ge * ge)) list -> (gstate * (ge * (ge * ge)) list) option

val cert_genh_b : rule_oracle -> bool -> int -> prog -> gcodec option

val cert_genh_checked_b : rule_oracle -> bool -> int -> prog -> gcodec option

val cert_genh_st_checked : rule_oracle -> int -> prog -> gcodec option

val cert_cexps :
  wasm_oracle -> (gty * int) list -> (gty * int) list -> ge list -> cst0 ->
  ((gty list * instr list) * cst0) option

val cert_chain :
  wasm_oracle -> (gty * int) list -> (gty * int) list -> ge -> cst0 -> ((int
  list * instr list) * cst0) option

val cert_cexp :
  prim_lib -> Big_int_Z.big_int -> wasm_oracle -> (gty * int) list ->
  (gty * int) list -> ge -> cst0 -> ((gty * instr list) * cst0) option

val cert_cdefs :
  prim_lib -> Big_int_Z.big_int -> wasm_oracle -> (gty * int) list -> ge list
  -> cst0 -> (((gty * int) list * instr list) * cst0) option

val cert_cstep :
  prim_lib -> Big_int_Z.big_int -> wasm_oracle -> gprog -> ty list list -> ty
  list list -> ty list list -> cst0 -> (func * cst0) option

val cert_cload :
  prim_lib -> Big_int_Z.big_int -> wasm_oracle -> gprog -> ty list list ->
  cst0 -> (func * cst0) option

val cert_cdump :
  prim_lib -> Big_int_Z.big_int -> wasm_oracle -> gprog -> ty list list ->
  cst0 -> (func * cst0) option

val cert_compile_carried :
  wasm_oracle -> prim_lib -> gprog -> gprog -> gprog -> ty list list -> ty
  list list -> ty list list -> wmodule option

val unop_dec : unop -> unop -> bool

val binop_dec : binop -> binop -> bool

val ctree_dec : ctree -> ctree -> bool

val expr_dec : expr -> expr -> bool

val pat_dec : pat -> pat -> bool

val literal_dec : literal -> literal -> bool

val when_dec : when0 -> when0 -> bool

val rule_dec : rule -> rule -> bool

val cctx_dec : cctx -> cctx -> bool

val gv_dec : gv -> gv -> bool

val rpiece_dec : rpiece -> rpiece -> bool

val prim_dec : prim -> prim -> bool

val ge_dec : ge -> ge -> bool

val gty_dec : gty -> gty -> bool

val vt_dec : vt -> vt -> bool

val wbinop_dec : binop0 -> binop0 -> bool

val relop_dec : relop -> relop -> bool

val packsize_dec : packsize -> packsize -> bool

val sx_dec : sx -> sx -> bool

val pack_dec : (packsize * sx) option -> (packsize * sx) option -> bool

val opt_pack_dec : packsize option -> packsize option -> bool

val bt_dec : blocktype -> blocktype -> bool

val instr_dec : instr -> instr -> bool

val func_dec : func -> func -> bool

val cst_dec : cst0 -> cst0 -> bool

val global_dec : global -> global -> bool

val data_dec : data -> data -> bool

val export_dec : export_desc -> export_desc -> bool

val wmodule_dec : wmodule -> wmodule -> bool

val gprog_dec : gprog -> gprog -> bool

val gcodec_dec : gcodec -> gcodec -> bool

type expr_query = { cq_slots : int; cq_positions : int list; cq_term : ctree }

type wasm_query = { cq_globals : (gty * int) list;
                    cq_locals : (gty * int) list; cq_expression : ge;
                    cq_before : cst0 }

type wasm_answer = (gty * instr list) * cst0

val expr_query_dec : expr_query -> expr_query -> bool

val rule_query_dec : (cctx * rule) -> (cctx * rule) -> bool

val wasm_query_dec : wasm_query -> wasm_query -> bool

val wasm_answer_dec : wasm_answer -> wasm_answer -> bool

type compiler_row =
| ExprRow of expr_query * ge option
| RuleRow of (cctx * rule) * ge option
| WasmRow of wasm_query * wasm_answer option

type compiler_table = { ct_expr : (expr_query * ge) list;
                        ct_rule : ((cctx * rule) * ge) list;
                        ct_wasm : (wasm_query * wasm_answer) list }

val empty_compiler_table : compiler_table

val certified_lookup :
  ('a1 -> 'a1 -> bool) -> 'a1 -> ('a1 * 'a2) list -> 'a2 option

val positions : int -> (int -> int) -> int list

val position : int list -> int -> int

val expression_lookup :
  compiler_table -> int -> (int -> int) -> ctree -> ge option

val rule_lookup : compiler_table -> cctx -> rule -> ge option

val wasm_lookup :
  compiler_table -> (gty * int) list -> (gty * int) list -> ge -> cst0 ->
  wasm_answer option

val check_compiler_row :
  prim_lib -> Big_int_Z.big_int -> compiler_table -> compiler_row ->
  compiler_table option

val check_compiler_rows :
  prim_lib -> Big_int_Z.big_int -> compiler_row list -> compiler_table ->
  compiler_table option

val relation_schemas : prog -> rel list -> ty list list option

val check_carried_compiler_roots :
  prim_lib -> int -> prog -> compiler_table -> gcodec -> wmodule -> bool

val check_carried_compiler :
  prim_lib -> int -> prog -> compiler_row list -> gcodec -> wmodule -> bool

type wasm_program = { wp_fuel : int; wp_prog : prog; wp_code : gcodec;
                      wp_ins : ty list list; wp_sts : ty list list;
                      wp_outs : ty list list; wp_module : wmodule }

val wasm_compile_b : bool -> int -> prog -> wasm_program option

val wasm_compile : int -> prog -> wasm_program option

val wasm_compile_st : int -> prog -> wasm_program option

val saves : int -> int list -> instr list

val keep_low : int -> int -> instr list

val keep_lows : int -> int list -> gty list -> instr list

val deep_keep : int -> int -> instr list

val deep_keeps : int -> int -> ty list list -> instr list

val no_ya : gty -> gty

val cstep_v :
  prim_lib -> Big_int_Z.big_int -> gprog -> ty list list -> ty list list ->
  ty list list -> cst0 -> (func * cst0) option

val compile_carried_v :
  prim_lib -> gprog -> gprog -> gprog -> ty list list -> ty list list -> ty
  list list -> ty list list -> wmodule option

val show_fast :
  int -> int -> int -> int -> int -> int -> int -> int -> instr list

val k01 : Big_int_Z.big_int

val nz_flags : int -> instr list

val esc_flags : int -> int -> instr list

val esc_entity : int -> int -> instr list

val esc_fast :
  int -> int -> int -> int -> int -> int -> int -> int -> instr list

val copy_str : int -> int -> int -> int -> instr list

val f_append_fast : rpiece list -> gty list -> func option

val as_var : expr -> string option

val as_show : expr -> string option

val show_guard : string -> expr -> string option

val smem : string -> string list -> bool

val lit_binds0 : literal -> string list

val key_pat :
  string list -> literal list -> (((((rel * string) * pat
  list) * expr) * string) * literal list) option

val key_body : int -> string list -> literal list -> literal list

val key_any : int -> string list -> literal list -> bool

val key_rule : rule -> rule

val key_hit : rule -> bool

val reads_any : rel list -> rule -> bool

val key_in : rel list -> rule -> rule

val key_prog : prog -> prog

val key_hits : prog -> bool

val key_prog_checked : prog -> prog

val r1b : int -> ge -> ge

val cpair : ge

val cpairs : int -> ge

val cnt_step : ge

val sum_step : ge

val cntF : Big_int_Z.big_int -> ge

val sumF : Big_int_Z.big_int -> ge

val crow :
  gv -> gv -> gv -> rpiece list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  ge

val tlen : int -> ge

val tget0 : int -> ge -> ge

val cf_isint : ge -> ge

val slast : int -> ge

val sstep : int -> ge

val strictx : int -> ge

val c2cond : ge

val c2cnt : Big_int_Z.big_int -> ge

val c2sumb : int -> ge

val c2sum : int -> Big_int_Z.big_int -> ge

val c2body :
  int -> gv -> gv -> gv -> rpiece list -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> ge

val c2loop :
  int -> gv -> gv -> gv -> rpiece list -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> ge

val cfast :
  ty list -> ty list -> int -> int -> gv -> gv -> gv -> rpiece list ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> ge

val cpar :
  ge -> ((((((((ty list * ty list) * int) * gv) * gv) * gv) * rpiece
  list) * Big_int_Z.big_int) * Big_int_Z.big_int) option

val ctab : ge -> int option

val crw : int -> ge -> ge option

val cdefs0 : int -> ge list -> ge list

val count_prog : int -> gprog -> gprog

val fuse_lines_count : int -> gprog -> gprog

val fuse_count : int -> gprog -> gprog

val fits_byte : Big_int_Z.big_int -> bool

val pack_bytes : Big_int_Z.big_int list -> string option

val iter_template : int -> 'a1 -> ('a1 -> 'a1) -> ('a1 -> 'a1) -> 'a1

val frame_get :
  (string -> 'a1) -> (Big_int_Z.big_int -> 'a1 -> 'a1 -> 'a1) ->
  Big_int_Z.big_int option -> Big_int_Z.big_int -> string list -> 'a1 -> 'a1

val frame_put :
  (string -> 'a1) -> (Big_int_Z.big_int -> 'a1 -> 'a1 -> 'a1) -> (string ->
  'a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int option -> Big_int_Z.big_int ->
  string list -> 'a1 -> 'a1 -> 'a1

val counter_index :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val recent_get :
  (string -> 'a1 -> 'a1 -> 'a1) -> (string -> 'a1) -> (string * string) list
  -> 'a1 -> 'a1

val split_get :
  (string -> 'a1) -> (Big_int_Z.big_int -> 'a1 -> 'a1 -> 'a1) ->
  (Big_int_Z.big_int -> 'a1 -> 'a1 -> 'a1) -> int -> Big_int_Z.big_int ->
  string list -> 'a1 -> 'a1

val frame_for : int -> (int -> 'a1 -> 'a1) -> 'a1 -> 'a1

val local_instr : instr -> bool

val local_code : instr list -> bool

type wire =
| WBytes of char list
| WCat of wire * wire

type packet = { packet_wire : wire; packet_length : int }

val bytes_packet : char list -> packet

val cat_packet : packet -> packet -> packet

val sized_packet : packet -> packet

val section_packet : Big_int_Z.big_int -> packet -> packet

val consume_bytes : char list -> char list -> char list option

val consume_wire : wire -> char list -> char list option

val match_packet : packet -> char list -> bool

val lift_packet : char list option -> packet option

val list_packet : ('a1 -> packet option) -> 'a1 list -> packet option

val instruction_packet : instr -> packet option

val code_packet : func -> packet option

val module_packet : wmodule -> packet option

val wasm_bytes_match : wmodule -> char list -> bool

val carried_artifact_translation_check :
  int -> prog -> compiler_row list -> gcodec -> wmodule -> char list -> bool

val carried_artifact_translation_string :
  int -> prog -> compiler_row list -> gcodec -> wmodule -> string -> bool

type cdtree =
| CdStr of string
| CdInt of Big_int_Z.big_int
| CdNode of Big_int_Z.big_int * cdtree list

type cd_reader = { cd_len : int; cd_get : (int -> char option);
                   cd_sub : (int -> int -> string option) }

val rd_digits : cd_reader -> int -> int -> int list * int

val rd_nat : cd_reader -> int -> int -> (Big_int_Z.big_int * int) option

val rd_int : cd_reader -> int -> int -> (Big_int_Z.big_int * int) option

val rd_count : cd_reader -> int -> int -> (int * int) option

val cd_expect : cd_reader -> int -> char -> bool

val dec_kids :
  (int -> (cdtree * int) option) -> int -> int -> cdtree list -> (cdtree
  list * int) option

val cd_dec : cd_reader -> int -> int -> (cdtree * int) option

val cd_decode : cd_reader -> cdtree option

val cd_str_at_ref : int -> string -> char option

val cd_str_sub_ref : int -> int -> string -> string

val cd_string_reader : string -> cd_reader

val cd_chunks : cdtree -> string list -> string list

val cd_bytes : cdtree -> string

val t_bool : bool -> cdtree

val o_bool : cdtree -> bool option

val o_str : cdtree -> string option

val o_int : cdtree -> Big_int_Z.big_int option

val t_nat : int -> cdtree

val o_nat : cdtree -> int option

val t_list : ('a1 -> cdtree) -> 'a1 list -> cdtree

val o_all :
  (cdtree -> 'a1 option) -> cdtree list -> 'a1 list -> 'a1 list option

val o_list : (cdtree -> 'a1 option) -> cdtree -> 'a1 list option

val t_pair : ('a1 -> cdtree) -> ('a2 -> cdtree) -> ('a1 * 'a2) -> cdtree

val o_pair :
  (cdtree -> 'a1 option) -> (cdtree -> 'a2 option) -> cdtree -> ('a1 * 'a2)
  option

val t_opt0 : ('a1 -> cdtree) -> 'a1 option -> cdtree

val o_opt : (cdtree -> 'a1 option) -> cdtree -> 'a1 option option

val enum_of : 'a1 list -> cdtree -> 'a1 option

val ty_to_cd : ty -> cdtree

val ty_of_cd : cdtree -> ty option

val value_to_cd : value -> cdtree

val value_of_cd : cdtree -> value option

val tys_to_cd : ty list -> cdtree

val tys_of_cd : cdtree -> ty list option

val schemas_to_cd : ty list list -> cdtree

val schemas_of_cd : cdtree -> ty list list option

val fact_to_cd : fact -> cdtree

val fact_of_cd : cdtree -> fact option

val db_to_cd : db -> cdtree

val db_of_cd : cdtree -> db option

val unops : unop list

val unop_code : unop -> Big_int_Z.big_int

val binops : binop list

val binop_code : binop -> Big_int_Z.big_int

val expr_to_cd : expr -> cdtree

val expr_of_cd : cdtree -> expr option

val pat_to_cd : pat -> cdtree

val pat_of_cd : cdtree -> pat option

val literal_to_cd : literal -> cdtree

val literal_of_cd : cdtree -> literal option

val when_to_cd : when0 -> cdtree

val when_of_cd : cdtree -> when0 option

val rule_to_cd : rule -> cdtree

val rule_of_cd : cdtree -> rule option

val rules_to_cd : rule list -> cdtree

val rules_of_cd : cdtree -> rule list option

val role_to_cd : role -> cdtree

val role_of_cd : cdtree -> role option

val reldecl_to_cd : reldecl -> cdtree

val reldecl_of_cd : cdtree -> reldecl option

val prog_to_cd : prog -> cdtree

val prog_of_cd : cdtree -> prog option

val pf_to_cd : pf -> cdtree

val pf_of_cd : cdtree -> pf option

val prop_to_cd : prop -> cdtree

val prop_of_cd : cdtree -> prop option

val props_to_cd : props -> cdtree

val props_of_cd : cdtree -> props option

val jstep_to_cd : jstep -> cdtree

val jstep_of_cd : cdtree -> jstep option

val jpath_to_cd : jpath -> cdtree

val jpath_of_cd : cdtree -> jpath option

val jshape_to_cd : jshape -> cdtree

val jshape_of_cd : cdtree -> jshape option

val named_tys_to_cd : (string * ty list) list -> cdtree

val named_tys_of_cd : cdtree -> (string * ty list) list option

val json_spec_to_cd : (string * (string * (jpath * jshape) list)) -> cdtree

val json_spec_of_cd :
  cdtree -> (string * (string * (jpath * jshape) list)) option

val schema_to_cd : schema -> cdtree

val schema_of_cd : cdtree -> schema option

val hdrs_to_cd : (string * string) list -> cdtree

val hdrs_of_cd : cdtree -> (string * string) list option

val event_to_cd : event -> cdtree

val event_of_cd : cdtree -> event option

val pk_digit : string -> Big_int_Z.big_int -> Big_int_Z.big_int

val pack : string -> Big_int_Z.big_int

val pk_dg : string -> Big_int_Z.big_int -> expr

val pk_hn : expr -> expr -> expr

val pk_e : string -> expr

type col = rel * int

val scol : col list -> rel -> int -> bool

val pat_syms : col list -> rel -> int -> pat list -> string list

val lit_syms : col list -> literal -> string list

val rule_syms : col list -> rule -> string list

val sym_pats_ok : col list -> string list -> rel -> int -> pat list -> bool

val is_svar : string list -> expr -> bool

val sym_atom : string list -> expr -> bool

val sym_eq : string list -> expr -> expr -> bool

val is_oeq : binop -> bool

val expr_ok : string list -> expr -> bool

val short_k : Big_int_Z.big_int -> bool

val guard_short : string -> expr -> bool

val body_short : string -> literal list -> bool

val short_var : string list -> literal list -> bool -> expr -> bool

val sym_lit_ok : col list -> string list -> literal -> bool

val sym_args_ok :
  col list -> string list -> rel -> literal list -> bool -> int -> expr list
  -> bool

val rule_ok : col list -> rule -> bool

val sym_ok : col list -> prog -> bool

val ren_from :
  (value -> value) -> col list -> rel -> int -> value list -> value list

val rnf : (value -> value) -> col list -> fact -> fact

val ren_pats :
  (value -> value) -> col list -> rel -> int -> pat list -> pat list

val ren_atom : (value -> value) -> expr -> expr

val ren_e : (value -> value) -> string list -> expr -> expr

val ren_lit :
  (value -> value) -> col list -> string list -> literal -> literal

val ren_arg :
  (value -> value) -> col list -> string list -> rel -> int -> expr -> expr

val ren_args :
  (value -> value) -> col list -> string list -> rel -> int -> expr list ->
  expr list

val ren_rule : (value -> value) -> col list -> rule -> rule

val retype_from : col list -> rel -> int -> ty list -> ty list

val retype : col list -> reldecl -> reldecl

val sym_prog : (value -> value) -> col list -> prog -> prog

val str_idx : rel -> int -> ty list -> col list

val str_cols : prog -> col list

val evars_all : expr -> string list

val pat_cols : col list -> rel -> int -> string -> pat list -> col list

val var_cols : col list -> literal list -> string -> col list

val e_bad : col list -> string list -> literal list -> expr -> col list

val pats_bad :
  col list -> string list -> literal list -> rel -> int -> pat list -> col
  list

val lit_bad : col list -> string list -> literal list -> literal -> col list

val args_bad :
  col list -> string list -> rel -> literal list -> bool -> int -> expr list
  -> col list

val rule_bad : col list -> rule -> col list

val prog_bad : col list -> prog -> col list

val col_eqb : col -> col -> bool

val refine : int -> col list -> prog -> col list

val sym_cols : prog -> col list

val orp : bool -> prog -> prog

val gens_by :
  bool -> (value -> value) -> int -> prog -> ((col list * prog) * gcodec)
  option

val gens :
  (value -> value) -> int -> prog -> ((col list * prog) * gcodec) option

val gens_input_order :
  (value -> value) -> int -> prog -> ((col list * prog) * gcodec) option

val gendso : bool -> int -> prog -> gcodec option

val gends_by :
  bool -> (value -> value) -> int -> prog -> ((col list * prog) * gcodec)
  option

val ins_prim : prim -> bool

val no_ins : ge -> bool

val okN : ge -> bool

val genwx_checked : int -> prog -> gcodec option

val wasm_compile_w : int -> prog -> wasm_program option

val fuse_ni : gcodec -> int

val fuse_gc : gcodec -> gcodec

val view_of : ge -> int option

val arr_of : ge -> ge option

val proj_of : ge -> ((int * int) * int) option

val iftup_of : ge -> ((ge * ge) * ge list) option

val glob_of0 : ge -> int option

val view_slot_b : int -> ge list -> int -> bool

val array_slot_b : int -> ge list -> int -> bool

val proj_slot_b : int -> ge list -> int -> bool

val tab_slot_b : int -> ge list -> int -> bool

val main_split : ge -> int -> (ge list * int list) option

val fshape_ok : gcodec -> bool

val genwxf_checked : int -> prog -> gcodec option

val wasm_compile_wf : int -> prog -> wasm_program option

type extreme = { ex_max : bool; ex_columns : leaf list; ex_types : ty list }

val contributor_tuple : string list -> expr -> bool

val extreme_kind : fkind -> (bool * bool) option

val extreme_columns : int -> int -> int -> leaf list

val extreme_of : reldecl list -> sagg -> extreme option

val extreme_stores : prog -> sagg list

val int : Big_int_Z.big_int -> ge

val one_less : ge -> ge

val one_more : ge -> ge

val size0 : ge -> ge

val item : ge -> ge -> ge

val eq : ge -> ge -> ge

val head_row : int -> ge -> ge

val extreme_heads : bool -> int -> int -> ge

val extreme_range : int -> int -> ge -> ge -> ge

val extreme_base_window : bool -> int -> int -> int -> ge

val affected_groups : ty list -> int -> int -> int -> int -> ge

val patch_groups :
  ty list -> int -> int -> int -> int -> int -> int -> ge list

val extreme_step_heads : extreme -> aglob -> int -> ge list

val grouped_sum_step : sagg -> aglob -> int -> ge list -> ge list

val grouped_sum : reldecl list -> sagg -> bool

val extreme_step :
  reldecl list -> sagg -> ty list -> ty list -> ty list -> ty -> gv option ->
  aglob -> int -> ge list option

val extreme_load :
  reldecl list -> sagg -> ty list -> ty list -> ty list -> ty -> gv option ->
  int -> ((rel * ty list) * int) list -> int -> ge list option

val gen_extreme : bool -> int -> prog -> gcodec option

val extreme_prog : prog -> prog

val extreme_sts : bool -> int -> prog -> ty list list option

val dmname : rel -> bool

type dgrp = { dg_m : rel; dg_ty : ty; dg_asks : rule list;
              dg_views : (rel * rel) list }

val dg_names : dgrp -> rel list

val latom : literal -> (rel * pat list) option

val adom : (rel * rel) list -> rel -> bool

val sub_rel : (rel * rel) list -> rel -> rel

val sub_lit : (rel * rel) list -> literal -> literal

val vkey : rule -> pat

val vrule : rel -> rel -> (rel * rel) list -> rule -> rule

val vrules : rule list list -> rel -> rule list

val vblock :
  rule list list -> rel -> (rel * rel) list -> (rel * rel) list -> rule list
  list

val block : rule list list -> dgrp -> rule list list

val rd_ok : rel list -> rel -> bool

val cov_pats : (string -> string) -> pat list -> pat list -> bool

val lit_cov :
  (rel * rel) list -> literal list -> (string -> string) -> literal -> bool

val covers0 : (rel * rel) list -> rule -> literal list -> pat -> bool

val asked : dgrp -> literal list -> pat list -> bool

val usable : rel list -> rule -> dgrp -> bool

val osub : dgrp -> rule -> rule

val drw : rel list -> dgrp list -> rule -> rule

val dropped : rel list -> rule list -> bool

val pushg : dgrp list -> dgrp list -> dgrp list

val dm_strata :
  rule list list -> rel list -> dgrp list -> dgrp list list -> rule list list
  -> rule list list

val dm_pl : dgrp list -> dgrp list list -> rule list list -> dgrp list

val dg_decls : reldecl list -> dgrp -> reldecl list

val dm_prog : prog -> rel list -> dgrp list list -> prog

val nodupb0 : rel list -> bool

val ask_ok : rel list -> rel list -> rel -> rule -> bool

val vrule_ok : rel list -> (rel * rel) list -> rule -> bool

val views_ok :
  rule list list -> rel list -> rel list -> rel list -> (rel * rel) list ->
  (rel * rel) list -> bool

val grp_ok :
  rule list list -> rel list -> rel list -> rel list -> dgrp list -> dgrp ->
  bool

val grps_ok :
  rule list list -> rel list -> rel list -> rel list -> dgrp list -> dgrp
  list -> bool

val orule_ok : rel list -> dgrp list -> rule -> bool

val stratum_ok : rel list -> dgrp list -> rule list -> bool

val dm_ss_ok :
  rule list list -> rel list -> dgrp list -> dgrp list list -> rel list ->
  rule list list -> bool

val dm_ok : prog -> rel list -> dgrp list list -> bool

val dm_facts_ok : prog -> db -> bool

type av =
| AU
| AV0 of int
| AC of gv
| AG of int
| AP of int * int * av

val known : av -> bool

val gc_eqb : gv -> gv -> bool

val av_eqb : av -> av -> bool

val absx : av list -> ge -> av

type fact0 = (av * av) * bool

val fact_is : av -> av -> fact0 -> bool

val outcome_of : fact0 list -> av -> av -> bool option

val test_of : av list -> ge -> (av * av) option

val bind : int -> av -> av * int

val binds0 : int -> av list -> av list * int

val simp : int -> av list -> fact0 list -> ge -> ge

val simp0 : ge -> ge

val simp_prog : gprog -> gprog

type vkind =
| KBot
| KAny
| KDec
| KRow
| KPair of vkind * vkind
| KList of vkind * bool
| KTab of bool
| KRaw

val ab_le : vkind -> vkind -> bool

val ab_join : vkind -> vkind -> vkind

val ab_elt : vkind -> vkind

val ab_part : vkind -> vkind

val ab_tail : vkind -> vkind

val ab_loop : vkind -> (vkind -> vkind) -> vkind

val ab_tup : vkind list -> vkind

val ab_proj : int -> vkind -> vkind

val ab_prim : prim -> vkind list -> vkind

val ab_enc_body : ge -> ge -> bool

val ab_keeps : ge -> bool

val ab_is_nil : ge -> bool

val ab_is_raw : vkind -> bool

val ab_is_srt : vkind -> bool

val ab_of : vkind list -> vkind list -> ge -> vkind

val lk_key_eqb : ge -> ge -> bool

val lk_scan : ge -> ge -> ((int * int) * ge) option

val lk_is_row : int -> int -> prim -> ge list -> bool

val lk_view : int -> int -> ge -> ge option

val ab_is_tab : vkind -> bool

val lk_expr : vkind list -> ge -> ge

val ab_defs : vkind list -> ge list -> vkind list

val lk_defs : vkind list -> ge list -> ge list

val lk_prog : vkind list -> gprog -> gprog

val ab_outs : vkind list -> ge -> vkind list option

val ab_prog_outs : vkind list -> gprog -> vkind list option

val ab_ins : int -> vkind list -> vkind list

val ab_nexts : int -> vkind list -> gprog -> vkind list option

val ab_fits : vkind list -> vkind list -> bool

val ab_closed : int -> vkind list -> gprog -> bool

val ab_weaken : (vkind * vkind) -> vkind

val ab_settle : int -> int -> vkind list -> gprog -> vkind list

val lk_flags : int -> int -> gprog -> gprog -> vkind list option

val lk_step : int -> int -> gprog -> gprog -> gprog

val sw : Big_int_Z.big_int -> Big_int_Z.big_int -> value -> value

val rc : (rel * int) list -> rel -> int -> bool

val ren_vs :
  (rel * int) list -> Big_int_Z.big_int -> Big_int_Z.big_int -> rel -> int ->
  value list -> value list

val reuse_ren :
  (rel * int) list -> Big_int_Z.big_int -> Big_int_Z.big_int -> fact -> fact

val pat_ids : (rel * int) list -> rel -> int -> pat list -> string list

val rule_ids : (rel * int) list -> rule -> string list

val pats_ok1 :
  (rel * int) list -> string list -> rel -> int -> pat list -> bool

val plain : string list -> string -> bool

val lit_idok : (rel * int) list -> rel list -> string list -> literal -> bool

val head_idok :
  (rel * int) list -> string list -> rel -> int -> expr list -> bool

val idok : (rel * int) list -> rel list -> rule -> bool

val cmatch : pat list -> value list -> bool

val noconst : (rel * int) list -> rel -> int -> pat list -> bool

val dead_lit :
  reldecl list -> (rel * int) list -> rel list -> rel list -> db -> literal
  -> bool

val reuse_dead :
  reldecl list -> (rel * int) list -> rel list -> rel list -> db -> rule ->
  bool

val vac : rel list -> literal -> bool

val thin : rel list -> rule -> rule

val reuse_prog_ok : prog -> (rel * int) list -> bool

val rule_reuse :
  reldecl list -> (rel * int) list -> rel list -> rel list -> db -> rule ->
  bool

val reuse_req_ok :
  prog -> (rel * int) list -> rel list -> rel list -> db -> bool

val reuse_outside : rel list -> db -> db

val reuse_outs :
  (rel * int) list -> Big_int_Z.big_int -> Big_int_Z.big_int -> db -> db

type rcase0 =
| RCNone
| RCPath of string * string
| RCSeg0 of string * string option
| RCOther of rcase0 list

val opt_str_eqb : string option -> string option -> bool

val find_request : db -> ((value * string) * string) option

val find_seg0 : value -> db -> string option

val input_route_tag : db -> ((string * string) * string option) option

val matches_case : rcase0 -> db -> bool

val full_cases : rcase0 list -> rcase0 list

val pick_case : rcase0 list -> db -> rcase0

val binds_var : string -> literal list -> bool

val req_method_const : literal list -> string option

val req_path_const : literal list -> string option

val req_rid_var : literal list -> string option

val seg0_const_for : string -> literal list -> string option

val seg0_neg_for : string -> literal list -> bool

val rcase_eqb : rcase0 -> rcase0 -> bool

val dedup_rcases : rcase0 list -> rcase0 list

val rule_rcase : rule -> rcase0 option

val infer_route_cases : prog -> rcase0 list

val has_pos_rel : rel -> literal list -> bool

val body_requires_case : rcase0 -> literal list -> bool

val body_dead_case : rcase0 -> literal list -> bool

val rule_dead : rel list -> rcase0 -> rule -> bool

val rel_defined_in : rel -> rule list list -> bool

val base_rels : reldecl list -> rel list

val req_seg_input_decls : reldecl list -> bool

val prune_strata :
  rel list -> rel list -> rcase0 -> rule list list -> rule list list * rel
  list

val prune_prog : rcase0 -> prog -> prog

val case_prog : rcase0 -> prog -> prog

val use_ord_for :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 -> bool

val case_prog_for :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 -> prog

val case_W :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 -> Big_int_Z.big_int

val routed_ok :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 list -> bool

val routed_W :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 list -> Big_int_Z.big_int

val list_sum_N : Big_int_Z.big_int list -> Big_int_Z.big_int

val val_wasm_bytes : value -> Big_int_Z.big_int

val row_wasm_bytes : ty list -> value list -> Big_int_Z.big_int

val db_wasm_bytes : reldecl list -> db -> Big_int_Z.big_int

val col_wasm_bytes :
  cplan -> ((rel * int) * int) list -> Big_int_Z.big_int -> rel -> int -> ty
  -> Big_int_Z.big_int

val cols_wasm_bytes :
  cplan -> ((rel * int) * int) list -> Big_int_Z.big_int -> rel -> int -> ty
  list -> Big_int_Z.big_int

val rel_row_wasm_bytes :
  cplan -> ((rel * int) * int) list -> Big_int_Z.big_int -> rel ->
  Big_int_Z.big_int

val cap_of : (rel * int) list -> rel -> Big_int_Z.big_int option

val state_rels_of : cplan -> rel list

val input_rels_of : cplan -> rel list

val derived_rels_of : cplan -> rel list

val wasm_state_bytes :
  cplan -> ((rel * int) * int) list -> (rel * int) list -> (int ->
  Big_int_Z.big_int) -> Big_int_Z.big_int

val wasm_input_bytes :
  cplan -> ((rel * int) * int) list -> (int -> Big_int_Z.big_int) ->
  Big_int_Z.big_int

val wasm_derived_bytes :
  cplan -> ((rel * int) * int) list -> (int -> Big_int_Z.big_int) ->
  Big_int_Z.big_int

val wasm_peak_bytes :
  Big_int_Z.big_int -> cplan -> ((rel * int) * int) list -> (rel * int) list
  -> (int -> Big_int_Z.big_int) -> Big_int_Z.big_int

val wasm_pages_needed : Big_int_Z.big_int -> Big_int_Z.big_int

val wasm_instr_budget :
  cplan -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> (int -> Big_int_Z.big_int) -> Big_int_Z.big_int

val case_wasm_peak :
  Big_int_Z.big_int -> prog -> (rel * int list) list -> ((rel * int) * int)
  list -> (rel * int) list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> rcase0 -> Big_int_Z.big_int

val case_wasm_instrs :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 -> Big_int_Z.big_int

val routed_wasm_peak_bytes :
  Big_int_Z.big_int -> prog -> (rel * int list) list -> ((rel * int) * int)
  list -> (rel * int) list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> rcase0 list -> Big_int_Z.big_int

val routed_wasm_instrs :
  prog -> (rel * int list) list -> ((rel * int) * int) list -> (rel * int)
  list -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> rcase0 list -> Big_int_Z.big_int
