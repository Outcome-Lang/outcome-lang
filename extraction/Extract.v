(** * Extraction of the verified core to OCaml.

    What runs is the code that was proved: the checkers ([wf_prog], the
    property, key, answer, liveness and flow checks, and their cached forms
    from [Cache.v]), one reaction ([tick]) and the ways of running it that are
    proved to compute the same thing (the incremental tick through its carried
    state, [IncrState.ist_tick]; parallel and partition-local ticks,
    [Parallel.v], [Partition.v], [PLocal.v]), the outcome monitors, the
    platform's input facts and wire format, and replication ([share_all],
    [conn_sync] and the rest of [Replica.v] and [Share.v]). The list at the
    end of this file is the whole interface.

    [itick], [iplan_of], [pst_init] and [pst_db] are extracted for the bench
    and test tools ([runtime/bench/incrcheck.ml], [incrprobe.ml], [fzprof.ml],
    [suite.ml]) only: called
    directly, they bypass the checks [ist_tick] makes before an incremental
    tick (a well-formed program, a sorted, well-typed state, well-typed
    inputs), which [IncrProof.itick_spec] assumes. The server goes through
    [ist_new], [ist_with] and [ist_tick].

    Integers map to exact arbitrary-precision integers (Zarith, via the
    standard library's [ExtrOcamlZBigInt]); there is no mapping onto machine
    ints, so arithmetic keeps its proved meaning and cannot overflow; strings
    map to native OCaml strings via the standard library's
    [ExtrOcamlNativeString]; [nat] maps to machine ints. [nat] is used for
    fuel, step budgets, lengths, list positions, and small digit values
    ([Protocol.digit_of], [Platform.hexv]: at most 15), none of which come
    near [max_int].

    Trusted realizations beyond the standard library's: [str_cmp] (proved a
    strict total order in [Order.v], as lexicographic comparison of character
    codes with prefixes first) runs as OCaml's native string comparison, which
    is the same order. [runtime/test/str_cmp_agrees.ml] checks the two agree.
    [ceq] (character equality via bytes) runs as [Char.equal];
    [runtime/test/ceq_agrees.ml] checks it against [N_of_ascii] on all pairs.
    [str_rewrite] (character-wise rewriting, defined over character lists) runs
    as a buffer loop; it is used by [escape] and by the [lower] and [upper]
    built-ins; [runtime/test/escape_agrees.ml] checks [escape] against the
    list-based [escape_ref] on random strings. [Props.refute_fuel], a
    constant in Rocq, runs as a mutable budget (see its realization below). *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt ExtrOcamlNativeString.
From Stdlib Require Import ZArith String.
From OC Require Import Types Order Expr Cost Bound DbSize TickLimit Rules Outcomes Props Surface Protocol Json Platform Replica Temporal Static Answers Cache Live Flow Parallel Share Partition PLocal Incr IncrState Carried Keep Plan IvmTick CostRule CostStratum CostNext CostIncr CostAnalysis CostCheck.

Extraction Language OCaml.

(* Same functions as the standard library's "(=)" realizations, specialized to
   strings; a physically equal pair (the common case: relation names are
   shared) is answered without calling into the runtime. *)
Extract Inlined Constant String.eqb => "(fun (a : string) b -> a == b || String.equal a b)".
Extract Inlined Constant String.string_dec => "String.equal".

(* Character equality: [ceq] compares bytes; it is plain char equality. *)
Extract Inlined Constant ceq => "Char.equal".

Extract Inlined Constant str_cmp =>
  "(fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)".

(* Character-wise string rewriting (used by [escape], [lower] and [upper])
   through a buffer: one pass, no intermediate lists.
   [runtime/test/escape_agrees.ml] checks it on [escape]. *)
Extract Constant str_rewrite =>
  "(fun f s -> let b = Buffer.create (String.length s + 16) in
     String.iter (fun c -> match f c with None -> Buffer.add_char b c | Some t -> Buffer.add_string b t) s;
     Buffer.contents b)".

(* Splitting on a character and percent-decoding, for the platform's input
   facts ([Platform.v]); [runtime/test/platform_agrees.ml] checks both against
   their list-based definitions. *)
Extract Constant str_split => "(fun c s -> String.split_on_char c s)".
Extract Constant url_dec =>
  "(fun plus s ->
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
     Buffer.contents b)".

(* String length and the conversion of a length to an integer, as OCaml's
   own operations instead of the definitions' unary recursion (which would
   take time quadratic in the length, and stack linear in it). Strings are
   byte strings and nat is extracted to int, so these are the same functions;
   [runtime/test/platform_agrees.ml] checks them on random strings. *)
Extract Inlined Constant String.length => "String.length".
Extract Inlined Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Constant digit_of => "(fun c -> if c >= '0' && c <= '9' then Some (Char.code c - 48) else None)".

(* UTF-8 ([Expr.utf8_valid], [Expr.char_count]) as OCaml's own string
   functions; [runtime/test/platform_agrees.ml] checks both against the
   list-based definitions on random byte strings. *)
Extract Constant utf8_valid => "String.is_valid_utf_8".
Extract Constant char_count =>
  "(fun s -> let n = ref 0 in String.iter (fun c -> let b = Char.code c in if b < 128 || b > 191 then incr n) s; !n)".

(* The checker's step budget, read when it runs so that [ol --check-budget N]
   can change it. Every soundness theorem holds for any budget (refute_sound
   is for all fuel), so this realization cannot make the checker unsound.
   It does mean the extracted checks are not one fixed function: the compiler
   lowers the budget while it searches for inferred lemmas, and the budget can
   differ between compiles. So a result remembered in the proof cache may
   have been computed at another budget than [refute_fuel]; [Cache.cache_ok]
   as stated (agreement with [ob_ok] at [refute_fuel]) is then not literally
   what the runtime's cache satisfies, though every cached [true] is still
   sound (see the header of [theories/Cache.v]). *)
Extract Inlined Constant refute_fuel => "(Ol_budget.fuel ())".

(* The costed expression evaluator ([Cost.eval_b], for tests): its budget's
   plumbing inlined, so that it runs as direct matches with no closure per
   step. *)
Extraction Inline spend rbind.
(* Whether incremental ticks maintain non-recursive strata instead of
   recomputing them ([IvmTick.stratum_ivm]). Both give the same map
   ([IvmTick.stratum_ivm_eq] holds for either value), so any boolean is
   sound; off unless OL_IVM=1. *)
Extract Constant ivm_enabled => "(Sys.getenv_opt ""OL_IVM"" = Some ""1"")".

(* Keep integer constants as top-level values, built once. *)
Extraction NoInline z_1 z_2 z_3 z_4 z_5 z_6 z_7 z_8 z_9 z_ten dec_bound z62 n64 fuel64 k_show1 k_show k16.

Extraction "runtime/core/oc_core.ml"
  wf_prog tick eval_b within db_fits dsize amax nmax zwords zwords_def ebound vsize rule_bound rule_poly prog_bounded rules_of rule_vars rule_exprs fvs key_check answers_check value_cmp show_int escape escape_ref typeof check_rule
  generative chars_cmp
  props_ok prop_wf rule_props_ok prove_prop check_body inv_check db_okb
  inputs_of platform_props_for split_ref url_dec_ref str_split url_dec no_input_props
  encode decode wire_ty platform_names digit_of_ref
  snapshot_texts sync_texts scoped apply_text add_name del_name import_rule wire_ok mkRule
  rel_prep conn_scope conn_sync rows_of sorted_b share_all
  next_ok next_wf
  key_rules_ok key_pair derived_keys_ok state_keys_ok platform_keys role_of answer_ok answers_ok answer_case
  gave_up
  ob_ok prop_ob pair_ob ans_ob props_ok_c next_ok_c key_rules_ok_c derived_keys_ok_c state_keys_ok_c answers_ok_c
  lcheck live_ok entails trc trcs_all src_map persist_goals start_kn gamma tm_bnd typed
  flow_check rule_flow flow_ok inputs_ok init_ok sink_ok lits_ok src_plab
  step after commit_count db_eqb keep_rule alt_ok unfold_rules
  tick_local rule_local body_var blocked live resolve part_of dirty part_restrict step_d proj_head
  tr_sprop tr_cols sxtr seval
  utf8_valid utf8_bytes char_count char_count_l
  json_get jparse json_enc
  pl_tick quiet_part quiet_glob globals_of tick_d canon prep crels
  itick iplan_of pst_init pst_db ist_new ist_with ist_tick ist_prog
  cst_new cst_set cst_tick cst_db cst_prog cst_fuel cst_rows cst_carried share_step snap_step msgs_for key_step answers_rows
  citick cplan_of plan_out compile_rule exec cbody
  fast_path an_ok sandbox_symbols sandbox_ok sandbox_W inputs_okb commit_okb state_okb input_keys
  an_scbs an_nb an_rb an_TB an_srules bevalN
  ist_tick_c fast_path_c citick_go_ivm_c after_c stratum_c stratum_mp plan_out_c rm_clear rm_add rm_index next_one_c.
