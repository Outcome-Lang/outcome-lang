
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

val add : int -> int -> int

val mul : int -> int -> int

val sub : int -> int -> int

val leb : int -> int -> bool

val ltb : int -> int -> bool

val divmod : int -> int -> int -> int -> int * int

val modulo : int -> int -> int

val bool_dec : bool -> bool -> bool

val eqb : bool -> bool -> bool

module type TotalLeBool' =
 sig
  type t

  val leb : t -> t -> bool
 end

module Nat :
 sig
  val ltb : int -> int -> bool

  val compare : int -> int -> comparison

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int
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

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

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

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_nat : Big_int_Z.big_int -> int

  val of_nat : int -> Big_int_Z.big_int

  val iter : Big_int_Z.big_int -> ('a1 -> 'a1) -> 'a1 -> 'a1
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val repeat : 'a1 -> int -> 'a1 list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val firstn : int -> 'a1 list -> 'a1 list

val skipn : int -> 'a1 list -> 'a1 list

val nth_error : 'a1 list -> int -> 'a1 option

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

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val to_nat : Big_int_Z.big_int -> int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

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

val chars_cmp : char list -> char list -> comparison

val tag : value -> int

val bool_cmp : bool -> bool -> comparison

val value_cmp : value -> value -> comparison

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

val z_9 : Big_int_Z.big_int

val z_ten : Big_int_Z.big_int

val digit_char_z : Big_int_Z.big_int -> char

val dec_str : int -> Big_int_Z.big_int -> string -> string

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

val low_char : char -> string option

val lower : string -> string

val up_char : char -> string option

val upper : string -> string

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

val mem : rel -> rel list -> bool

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

val first_key : fact -> value

type ixt =
| IxLeaf
| IxNode of ixt * value * fact list * ixt

val ixt_find : value -> ixt -> fact list

val runs_find : value -> (value * fact list) list -> fact list

val ixt_mk :
  int -> int -> (value * fact list) list -> ixt * (value * fact list) list

val key_runs : db -> (value * fact list) list

val keys_sorted : (value * fact list) list -> bool

type index =
| IxTree of ixt * (value * fact list) list
| IxRuns of (value * fact list) list

val build_index : db -> index

val ix_find : value -> index -> fact list

val bound_val : env -> pat -> value option

val pat_vars : pat list -> string list

val ix_rels : string list -> literal list -> rel list

val eval_body_ix : rel list -> index -> db -> literal list -> env -> env list

val filter_rel_go : (rel -> bool) -> (fact -> bool) -> rel -> bool -> db -> db

val filter_rel : (rel -> bool) -> (fact -> bool) -> db -> db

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

module KeySort :
 sig
  val merge :
    (value list * value) list -> (value list * value) list -> (value
    list * value) list

  val merge_list_to_stack :
    (value list * value) list option list -> (value list * value) list ->
    (value list * value) list option list

  val merge_stack :
    (value list * value) list option list -> (value list * value) list

  val iter_merge :
    (value list * value) list option list -> (value list * value) list ->
    (value list * value) list

  val sort : (value list * value) list -> (value list * value) list

  val flatten_stack :
    (value list * value) list option list -> (value list * value) list
 end

val runs : (value list * value) list -> (value list * value list) list

val apply_agg_ps : rel -> (value list * value) list -> db

val apply_agg : db -> rule -> expr -> db

val apply_rule : db -> rule -> db

val fact_eq_dec : fact -> fact -> bool

val fact_eqb : fact -> fact -> bool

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

val plain_of : env list -> rule -> db

val pairs_of : env list -> rule -> expr -> (value list * value) list

val rule_of : env list -> rule -> db

val sols_c : rel list -> index -> db -> rule -> env list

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

val add_eq : (tm * tm) -> tm list list -> tm list list

val eq_pairs : lit list -> (tm * tm) list

val classes : lit list -> tm list list

val consts : tm list -> value list

val cls_clash : tm list -> bool

val same_cls : tm list list -> tm -> tm -> bool

val diseq_clash : tm list list -> lit list -> bool

type poly = (tm * Big_int_Z.big_int) list * Big_int_Z.big_int

val padd : poly -> poly -> poly

val pscale : Big_int_Z.big_int -> poly -> poly

val pvar : tm -> poly

val lin : tm -> poly

val ins :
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

val rep : tm list list -> tm -> tm

val is_tc : tm -> bool

val const_of : tm list list -> tm -> tm

val fold_un : tm list list -> unop -> tm -> tm

val fold_bin : tm list list -> binop -> tm -> tm -> tm

val canon0 : tm list list -> tm -> tm

val canon_lit : tm list list -> lit -> lit

val theory : aenv -> lit list -> bool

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
| GT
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

val rule_props_ok : reldecl list -> props -> rule -> bool

val pf_wf : reldecl list -> ctx -> pf -> bool

val prop_wf : reldecl list -> (rel * prop) -> bool

val props_ok : prog -> props -> bool

val pats_ok : env -> pat list -> value list -> bool

val pf_check : db -> env -> pf -> bool

val inv_check : props -> db -> db -> bool

val db_okb : reldecl list -> db -> bool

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

val name_ok : string -> bool

val split_chars : char -> char list -> char list list

val split_ref : char -> string -> string list

val str_split : char -> string -> string list

val str_cut : char -> string -> string * string

val hexv : char -> int option

val dec_chars : bool -> char list -> char list

val url_dec_ref : bool -> string -> string

val url_dec : bool -> string -> string

type event =
| EvHttp of Big_int_Z.big_int * string * string * string * string
| EvBoot of Big_int_Z.big_int
| EvClock of Big_int_Z.big_int
| EvWsOpen of Big_int_Z.big_int * Big_int_Z.big_int
| EvWsMsg of Big_int_Z.big_int * Big_int_Z.big_int * string
| EvWsClose of Big_int_Z.big_int * Big_int_Z.big_int
| EvExtern of Big_int_Z.big_int * string

val numbered : int -> 'a1 list -> (int * 'a1) list

val nonempty : string list -> string list

val form_pairs : string -> (string * string) list

val first_keys :
  string list -> (string * string) list -> (string * string) list

val max_words : int

val platform_names : string list

val message_facts :
  (string * ty list) list -> Big_int_Z.big_int -> Big_int_Z.big_int -> string
  -> db

type schema = { msgs : (string * ty list) list;
                exts : (string * ty list) list; contract : props }

val ext_facts : (string * ty list) list -> Big_int_Z.big_int -> string -> db

val expand_event : schema -> event -> db

val input_ok : reldecl list -> fact -> bool

val ev_rid : event -> Big_int_Z.big_int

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

val key_pair :
  reldecl list -> props -> (rel * int list) list -> rule list -> int list ->
  rule -> rule -> lit list option

val head_const : rule -> int -> value option

val const_clash : int list -> rule -> rule -> bool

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

val role_of : reldecl list -> rel -> role option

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

val src_split : rel -> literal list -> (pat list * literal list) option

val pvar_count : string -> pat list -> int

val ex_arg : tmap -> pat list -> pat -> tm option option

val neg_arg : tmap -> pat -> tm option option

val pos_pats : literal list -> pat list

val fire_rest :
  tmap -> pat list -> literal list -> query list -> (tm list * query list)
  option

val fire_src :
  rel -> int -> expr -> literal list -> (((string * int) list * (tm * tm)
  list) * literal list) option

val fire :
  rel -> int -> int -> rule -> query list -> (tm list * query list) option

val fires :
  rel -> int -> (rel * int) list -> rule list -> query list ->
  ((rule * int) * tm list) list * query list

val ans_aenv : ty list -> int -> aenv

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

val lit_tm : lit -> tm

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

val body_rels : literal list -> rel list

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
