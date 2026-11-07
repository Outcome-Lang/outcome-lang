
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

module Nat :
 sig
 end

module Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_N : Big_int_Z.big_int -> Big_int_Z.big_int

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

  val ldiff : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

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

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module N :
 sig
  val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val double : Big_int_Z.big_int -> Big_int_Z.big_int

  val succ_pos : Big_int_Z.big_int -> Big_int_Z.big_int

  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val ldiff : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
 end

module Coq_N :
 sig
  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val min : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val to_nat : Big_int_Z.big_int -> int

  val of_nat : int -> Big_int_Z.big_int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val firstn : int -> 'a1 list -> 'a1 list

val skipn : int -> 'a1 list -> 'a1 list

val nth_error : 'a1 list -> int -> 'a1 option

val rev : 'a1 list -> 'a1 list

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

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

  val of_nat : int -> Big_int_Z.big_int

  val of_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val quotrem :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val quot : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val rem : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val odd : Big_int_Z.big_int -> bool

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val to_N0 : char -> Big_int_Z.big_int

val of_N0 : Big_int_Z.big_int -> char option

val length0 : string -> int



type vt =
| I32
| I64

val vt_eqb : vt -> vt -> bool

type val0 =
| V32 of Big_int_Z.big_int
| V64 of Big_int_Z.big_int

val typeof : val0 -> vt

val width : vt -> Big_int_Z.big_int

val modulus : vt -> Big_int_Z.big_int

val wrap : vt -> Big_int_Z.big_int -> Big_int_Z.big_int

val signed : vt -> Big_int_Z.big_int -> Big_int_Z.big_int

val mkval : vt -> Big_int_Z.big_int -> val0

val default_val : vt -> val0

val as_t : vt -> val0 -> Big_int_Z.big_int option

type binop =
| BAdd
| BSub
| BMul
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

val eval_bin :
  vt -> binop -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
  option

val eval_rel : vt -> relop -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val bool_val : bool -> val0

val page_size : Big_int_Z.big_int

val max_pages : Big_int_Z.big_int

type mem = { mem_bytes : (Big_int_Z.big_int -> char);
             mem_pages : Big_int_Z.big_int }

val mem_size : mem -> Big_int_Z.big_int

val byte_of_Z : Big_int_Z.big_int -> char

val z_of_byte : char -> Big_int_Z.big_int

val le_bytes : int -> Big_int_Z.big_int -> char list

val le_Z : char list -> Big_int_Z.big_int

val read_bytes :
  (Big_int_Z.big_int -> char) -> Big_int_Z.big_int -> int -> char list

val write_bytes :
  (Big_int_Z.big_int -> char) -> Big_int_Z.big_int -> char list ->
  Big_int_Z.big_int -> char

val fill_bytes :
  (Big_int_Z.big_int -> char) -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  char -> Big_int_Z.big_int -> char

val copy_bytes :
  (Big_int_Z.big_int -> char) -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> char

val in_bounds : mem -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool

type packsize =
| P8
| P16
| P32

type sx =
| SX_S
| SX_U

type blocktype = vt option

val bt_arity : blocktype -> int

type instr =
| IConst of vt * Big_int_Z.big_int
| IBin of vt * binop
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
| IIf of blocktype * instr list * instr list
| IBr of int
| IBrIf of int
| IReturn
| ICall of int
| IUnreachable

val access_width : vt -> packsize option -> int option

val sign_extend : int -> Big_int_Z.big_int -> Big_int_Z.big_int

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

val mem_limit : wmodule -> Big_int_Z.big_int

type state = { s_locals : val0 list; s_globals : val0 list; s_mem : mem }

val with_locals : state -> val0 list -> state

val with_globals : state -> val0 list -> state

val with_mem : state -> mem -> state

type outcome =
| ONormal of state * val0 list
| OBranch of int * state * val0 list
| OReturn of state * val0 list
| OTrap
| OOutOfFuel

val set_val : val0 list -> int -> val0 -> val0 list option

val exec_load :
  state -> val0 list -> vt -> (packsize * sx) option -> Big_int_Z.big_int ->
  outcome

val exec_store :
  state -> val0 list -> vt -> packsize option -> Big_int_Z.big_int -> outcome

val grow_mem : mem -> Big_int_Z.big_int -> mem

val exec_basic : wmodule -> instr -> state -> val0 list -> outcome

val seq0 :
  (instr -> state -> val0 list -> outcome) -> instr list -> state -> val0
  list -> outcome

val block_out : int -> val0 list -> outcome -> outcome

val call_out : state -> int -> val0 list -> outcome -> outcome

val args_ok : vt list -> val0 list -> bool

val call_locals : func -> val0 list -> val0 list

val step :
  wmodule -> (instr list -> state -> val0 list -> outcome) -> instr -> state
  -> val0 list -> outcome

val exec : int -> wmodule -> instr list -> state -> val0 list -> outcome

val init_globals : wmodule -> val0 list

val empty_mem : Big_int_Z.big_int -> mem

val load_data : mem -> data list -> mem option

val instantiate : wmodule -> (val0 list * mem) option

val find_export : string -> (string * export_desc) list -> export_desc option

val invoke : int -> wmodule -> int -> val0 list -> val0 list -> mem -> outcome

val results : outcome -> ((val0 list * val0 list) * mem) option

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

val binop_index : binop -> Big_int_Z.big_int

val binop_op : vt -> binop -> Big_int_Z.big_int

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

val obind : 'a1 option -> ('a1 -> 'a2 option) -> 'a2 option

val all_some : char list option list -> char list option

val end_b : char

val mem_op :
  (Big_int_Z.big_int * Big_int_Z.big_int) option -> Big_int_Z.big_int -> char
  list option

val instr_b : instr -> char list option

val expr_b : instr list -> char list option

val section : Big_int_Z.big_int -> char list -> char list

val runs : vt list -> (int * vt) list

val local_decl : (int * vt) -> char list

val code_b : func -> char list option

val limits_b :
  Big_int_Z.big_int -> Big_int_Z.big_int option -> char list option

val const_b : vt -> Big_int_Z.big_int -> char list

val global_b : global -> char list

val export_b : (string * export_desc) -> char list

val data_b : data -> char list option

val header : char list

val encode : wmodule -> char list option
