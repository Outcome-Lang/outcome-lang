
val negb : bool -> bool

type nat =
| O
| S of nat

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> nat

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

val sub : nat -> nat -> nat

module Nat :
 sig
  val sub : nat -> nat -> nat

  val eqb : nat -> nat -> bool

  val leb : nat -> nat -> bool

  val ltb : nat -> nat -> bool

  val divmod : nat -> nat -> nat -> nat -> nat * nat

  val div : nat -> nat -> nat

  val modulo : nat -> nat -> nat
 end

module Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare_cont :
    comparison -> Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1

  val to_nat : Big_int_Z.big_int -> nat

  val of_succ_nat : nat -> Big_int_Z.big_int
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
  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_nat : Big_int_Z.big_int -> nat

  val of_nat : nat -> Big_int_Z.big_int
 end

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

  val max : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val to_nat : Big_int_Z.big_int -> nat

  val of_nat : nat -> Big_int_Z.big_int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val eq_dec : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val firstn : nat -> 'a1 list -> 'a1 list

val skipn : nat -> 'a1 list -> 'a1 list

val rev : 'a1 list -> 'a1 list

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

val zero : char

val one : char

val shift : bool -> char -> char

val ascii_of_pos : Big_int_Z.big_int -> char

val ascii_of_N : Big_int_Z.big_int -> char

val ascii_of_nat : nat -> char

val n_of_digits : bool list -> Big_int_Z.big_int

val n_of_ascii : char -> Big_int_Z.big_int

val nat_of_ascii : char -> nat



type grant = { grant_id : string; parent_id : string option;
               subject : string; tenant : string; grantor : string;
               actor : string; scopes : string list; resources : string list;
               audiences : string list; issued_at : Big_int_Z.big_int;
               expires_at : Big_int_Z.big_int;
               remaining_depth : Big_int_Z.big_int;
               budget_limit : Big_int_Z.big_int;
               uses_limit : Big_int_Z.big_int }

val grant_eq_dec : grant -> grant -> bool

val grant_eqb : grant -> grant -> bool

val memberb : string -> string list -> bool

val subsetb : string list -> string list -> bool

val grant_wfb : grant -> bool

val liveb : Big_int_Z.big_int -> grant -> bool

val activeb : Big_int_Z.big_int -> string list -> grant -> bool

val root_ok : grant -> bool

val parentb : grant -> grant -> bool

val check_edge : grant -> grant -> bool

val check_chain : Big_int_Z.big_int -> string list -> grant list -> bool

val child_ok : Big_int_Z.big_int -> string -> grant -> grant -> bool

val eligible :
  Big_int_Z.big_int -> string list -> string -> string -> string -> string ->
  grant list -> bool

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

val coord_command_eq_dec : coord_command -> coord_command -> bool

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

val coord_error : string -> coord_response

val coord_success : string -> string -> coord_response

val coord_authenticate : string -> coord_credential list -> string option

val coord_known : string -> coord_credential list -> bool

val coord_edge_allowed : string -> string -> (string * string) list -> bool

val coord_nodupb : string list -> bool

val coord_lookup_grant : string -> grant list -> grant option

val coord_load_chain : nat -> grant list -> string -> grant list option

val coord_chain : coord_state -> string -> grant list option

val coord_lookup_reservation :
  string -> coord_reservation list -> coord_reservation option

val coord_lookup_receipt :
  string -> string -> coord_receipt list -> coord_receipt option

val coord_is_charged : coord_reservation -> bool

val coord_charges : string -> coord_reservation -> bool

val coord_budget_used : string -> coord_reservation list -> Big_int_Z.big_int

val coord_uses_used : string -> coord_reservation list -> Big_int_Z.big_int

val coord_quota_okb : grant list -> coord_reservation list -> bool

val coord_reservation_wfb : grant list -> coord_reservation -> bool

val coord_validb : coord_state -> bool

val coord_init :
  Big_int_Z.big_int -> coord_credential list -> (string * string) list ->
  grant list -> coord_state option

val coord_with_grants : coord_state -> grant list -> coord_state

val coord_with_reservations :
  coord_state -> coord_reservation list -> coord_state

val coord_with_receipt : coord_state -> coord_receipt -> coord_state

val coord_set_phase : coord_phase -> coord_reservation -> coord_reservation

val coord_pending : coord_reservation -> bool

val coord_set_when :
  (coord_reservation -> bool) -> coord_phase -> coord_reservation list ->
  coord_reservation list

val coord_replace_phase :
  string -> coord_phase -> coord_reservation list -> coord_reservation list

val coord_release_dependents :
  string -> coord_reservation list -> coord_reservation list

val coord_fits :
  grant list -> Big_int_Z.big_int -> coord_reservation list -> bool

val coord_may_revoke : string -> grant -> bool

val coord_step :
  Big_int_Z.big_int -> string -> string -> coord_command -> coord_state ->
  coord_state * coord_response

val coord_apply :
  Big_int_Z.big_int -> string -> string -> string -> coord_command ->
  coord_state -> coord_state * coord_response

type coord_event = { event_now : Big_int_Z.big_int; event_entropy : string;
                     event_credential : string; event_request_id : string;
                     event_command : coord_command }

val coord_event_apply :
  coord_state -> coord_event -> coord_state * coord_response

val coord_replay : coord_state -> coord_event list -> coord_state

val coord_effects : coord_state -> coord_reservation list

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

val lookup : (string * 'a1) list -> string -> 'a1 option

val in_range : nat -> nat -> nat -> bool

val cont : char -> bool

val utf8_bytes : char list -> bool

val utf8_valid : string -> bool

val dbl_add : nat list -> nat -> nat list

val pos_digits : Big_int_Z.big_int -> nat list

val digit_char : nat -> char

val digits_str : nat list -> string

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

val dec_digits : nat -> Big_int_Z.big_int -> char list -> char list

val dec_bound : Big_int_Z.big_int

val show_pos : Big_int_Z.big_int -> string

val show_int : Big_int_Z.big_int -> string

val ceq : char -> char -> bool

val str_rewrite : (char -> string option) -> string -> string

val letter_bits : bool -> bool -> bool -> bool -> bool -> bool -> bool -> bool

val low_char : char -> string option

val lower : string -> string

val l : string -> char list

val digit_of_ref : char -> nat option

val digit_of : char -> nat option

val take_digits : char list -> nat list * char list

val big_val : nat list -> Big_int_Z.big_int

val canon_bs : nat list -> bool

val dec_nat : char list -> (Big_int_Z.big_int * char list) option

val dec_int : char list -> (Big_int_Z.big_int * char list) option

val dec_val : ty -> char list -> (value * char list) option

val dec_fields : ty list -> char list -> value list option

val take_name : char list -> char list * char list

val decode : (string * ty list) list -> string -> (string * value list) option

val int_chars : Big_int_Z.big_int -> char list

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

val lit : char list -> char list -> char list option

val opens : char -> bool

val pv : nat -> char list -> (json * char list) option

val pel : nat -> char list -> json list -> (json * char list) option

val pmem :
  nat -> char list -> (string * json) list -> (json * char list) option

val jparse : string -> json option

val jval : ty -> json -> value option

val named : string -> (string * json) list -> (string * json) list

val json_fields :
  (string * ty) list -> (string * json) list -> value list option

val hexd : nat -> char

val esc_char : char -> char list

val str_chars : string -> char list

val val_chars : value -> char list

val mem_chars : string list -> value list -> char list

val json_enc : (string * ty) list -> value list -> string

val split_chars : char -> char list -> char list list

val split_ref : char -> string -> string list

val str_split : char -> string -> string list

val str_cut : char -> string -> string * string

val hexv0 : char -> nat option

val dec_chars : bool -> char list -> char list

val url_dec_ref : bool -> string -> string

val url_dec : bool -> string -> string

val form_pairs : string -> (string * string) list

val delegation_token_type : string

val token_exchange_type : string

val key_allowed : string list -> string -> bool

val only_keys : string list -> (string * 'a1) list -> bool

val strict_fields :
  (string * ty) list -> (string * json) list -> value list option

val strict_json : (string * ty) list -> string -> value list option

val header_matches :
  string -> (string * string) list -> (string * string) list

val single_header : string -> (string * string) list -> string option

val reserve_fields : (string * ty) list

val reference_fields : (string * ty) list

val revoke_fields : (string * ty) list

val exchange_fields : (string * ty) list

val profile_char : char -> bool

val profile_word : string -> bool

val resource_prefix : string

val ascii_prefixb : char list -> char list -> bool

val profile_chars : char list -> bool

val profile_resource : string -> bool

val byte_count : string -> Big_int_Z.big_int

val profile_permissions : string -> string -> string -> bool

val decode_json_command :
  string -> string -> string -> (string * coord_command) option

val form_one : string -> (string * string) list -> string option

val form_number : string -> Big_int_Z.big_int option

val form_value : ty -> string -> value option

val form_values :
  (string * ty) list -> (string * string) list -> value list option

val oauth_fields : (string * ty) list

val requested_type_ok : (string * string) list -> bool

val percent_octets : char list -> bool

val form_encoding_ok : string -> bool

val decode_oauth : string -> (string * coord_command) option

val protocol_decode :
  string -> string -> (string * string) list -> string ->
  (string * (string * coord_command)) option

val reply_fields : (string * ty) list

val reply_values : coord_response -> value list

val protocol_reply : coord_response -> string

val protocol_error : string

val oauth_error_code : coord_response -> string

val oauth_error_reply : coord_response -> string

val response_code : coord_response -> Big_int_Z.big_int

val protocol_response : string -> coord_response -> Big_int_Z.big_int * string

val protocol_headers : Big_int_Z.big_int -> (string * string) list

val protocol_reject :
  string -> (string * string) list -> Big_int_Z.big_int * string

val protocol_apply :
  Big_int_Z.big_int -> string -> string -> string -> (string * string) list
  -> string -> coord_state -> coord_state * (Big_int_Z.big_int * string)

val credential_fields : (string * ty) list

val edge_fields : (string * ty) list

val root_fields : (string * ty) list

val decode_credential : json -> coord_credential option

val decode_edge : json -> (string * string) option

val decode_root : Big_int_Z.big_int -> json -> grant option

val decode_list : (json -> 'a1 option) -> json list -> 'a1 list option

val json_member : string -> (string * json) list -> json option

val decode_config :
  Big_int_Z.big_int -> string -> ((coord_credential list * (string * string)
  list) * grant list) option

val protocol_init : Big_int_Z.big_int -> string -> coord_state option

val journal_config_matches : string -> string -> bool

type journal_event = { je_sequence : Big_int_Z.big_int;
                       je_time : Big_int_Z.big_int; je_entropy : string;
                       je_method : string; je_path : string;
                       je_headers : (string * string) list; je_body : 
                       string; je_status : Big_int_Z.big_int;
                       je_response : string }

type journal_state = { js_sequence : Big_int_Z.big_int;
                       js_time : Big_int_Z.big_int; js_core : coord_state }

val journal_start : coord_state -> Big_int_Z.big_int -> journal_state

val journal_raise_time : journal_state -> Big_int_Z.big_int -> journal_state

val journal_prepare :
  journal_state -> Big_int_Z.big_int -> string -> string -> string ->
  (string * string) list -> string -> journal_event * journal_state

val journal_accept : journal_state -> journal_event -> journal_state option

val journal_replay :
  journal_state -> journal_event list -> journal_state option

val journal_records :
  coord_state -> string -> string -> (string * string) list -> string -> bool

val journal_handle :
  journal_state -> Big_int_Z.big_int -> string -> string -> string ->
  (string * string) list -> string -> (journal_event
  option * journal_state) * (Big_int_Z.big_int * string)
