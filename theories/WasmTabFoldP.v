(** * WasmTabFoldP: [PGroupFoldT] on dense keys, the proved instance

    [WasmTabFoldDense.f_tabfold_dense] with its hash fallback replaced by a
    trap: the rows' order check and the least and greatest key
    ([tfd_check]), the density test ([tfd_cond]), and when it holds the
    zeroed slots, the backward scan and the emit from the greatest key
    down ([tfd_setup], [tfd_scan], [tfd_emit]), exactly the dense path of
    the bench instance. Where that instance hashes (a sparse span of keys,
    or 2^24 rows or more) this one traps: [GirWasm.call_spec] allows a trap
    and the host then runs the interpreter. An empty table gives the empty
    list (the bench instance takes its hash path there).

    Proved: [WasmTabFoldPCall.tabfold_inst] ([inst_ok]) and
    [tabfold_instF] ([inst_okF]); the value level is [WasmTabFoldPV].
    Here: the code, the locals as [TL], and the loads and stores the proof
    runs through. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm WasmTabFold WasmTabFoldDense.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

(** No hashing: a trap where the bench instance would hash, the empty list for no rows. *)
Definition tfp_body (z : Z) (kc v2 : nat) : list instr :=
  tfd_check kc ++ tfd_cond ++
  [IIf (Some I32) (tfd_setup ++ tfd_scan z kc v2 ++ tfd_emit)
     [ILocalGet 1; IEqz I32; IIf (Some I32) [IConst I32 0] [IUnreachable]]].

Definition tfp_pro : list instr :=
  [ILocalGet 0; ILoad I32 None 4; ILocalSet 1; ILocalGet 0; ILoad I32 None 0; ILocalSet 0].

Definition tfp_locals : list vt := tf_locals ++ [I64; I64; I32; I64].

(** For a carried table (its header the one parameter) or an array view (ptr, count). *)
Definition f_tabfold_p (z : Z) (kc v2 : nat) (byref : bool) : func :=
  if byref then mk_func [I32] [I32] (I32 :: tfp_locals) (tfp_pro ++ tfp_body z kc v2)
  else mk_func [I32; I32] [I32] tfp_locals (tfp_body z kc v2).

(** ** The locals

    0 the rows, 1 their count, then [WasmTabFold]'s 2 .. 19 (5, 6, 16 ..
    19 unused here), 20 the least key, 21 the greatest (i64), 22 the rows'
    end, 23 the previous row's first field (i64). *)
Definition TL (ptr n i cap T m row key h s x out mem j lmin lmax lend lprev : Z) : list val :=
  [V32 ptr; V32 n; V32 i; V32 cap; V32 T; V32 0; V32 0; V32 m; V32 row; V64 key; V32 h; V32 s; V64 x;
   V32 out; V32 mem; V32 j; V32 0; V32 0; V64 0; V32 0; V64 lmin; V64 lmax; V32 lend; V64 lprev].

Lemma call_locals_p : forall z kc v2 ws, call_locals (f_tabfold_p z kc v2 false) ws = ws ++ skipn 2 (TL 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0).
Proof. reflexivity. Qed.

(** ** Loads and stores *)

Lemma ld_unf : forall m a k, le_Z (read_bytes m a k) = ld m a k.
Proof. reflexivity. Qed.

Lemma wrap32_id : forall a, 0 <= a < 2 ^ 32 -> wrap I32 a = a.
Proof. intros a H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma wrap64_id : forall a, 0 <= a < 2 ^ 64 -> wrap I64 a = a.
Proof. intros a H. unfold wrap, modulus, width. apply Z.mod_small. exact H. Qed.

Lemma load64 : forall s a st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 8 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I64 None off = ONormal s (V64 (wrap I64 (ld (mem_bytes (s_mem s)) (Z.to_N a + off) 8)) :: st).
Proof.
  intros s a st off Ha Hb. unfold exec_load. cbn [access_width option_map]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 8 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  reflexivity.
Qed.

Lemma load32 : forall s a st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 4 <= mem_size (s_mem s))%N ->
  exec_load s (V32 a :: st) I32 None off = ONormal s (V32 (ld (mem_bytes (s_mem s)) (Z.to_N a + off) 4) :: st).
Proof.
  intros s a st off Ha Hb. unfold exec_load. cbn [access_width option_map]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 4 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  cbn [mkval]. rewrite ld_unf. f_equal. f_equal. f_equal. apply wrap32_id.
  pose proof (GirWasmProof.ld_range (mem_bytes (s_mem s)) (Z.to_N a + off) 4) as R.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32) in R. lia.
Qed.

Lemma store64 : forall s a v st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 8 <= mem_size (s_mem s))%N ->
  exec_store s (V64 v :: V32 a :: st) I64 None off =
    ONormal (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (Z.to_N a + off) (le_bytes 8 (wrap I64 v)))
                                (mem_pages (s_mem s)))) st.
Proof.
  intros s a v st off Ha Hb. unfold exec_store. cbn [access_width as_t]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 8 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  reflexivity.
Qed.

Lemma store32 : forall s a v st off, 0 <= a < 2 ^ 32 -> (Z.to_N a + off + 4 <= mem_size (s_mem s))%N ->
  exec_store s (V32 v :: V32 a :: st) I32 None off =
    ONormal (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (Z.to_N a + off) (le_bytes 4 (wrap I32 v)))
                                (mem_pages (s_mem s)))) st.
Proof.
  intros s a v st off Ha Hb. unfold exec_store. cbn [access_width as_t]. rewrite wrap32_id by exact Ha.
  unfold in_bounds. replace ((Z.to_N a + off + N.of_nat 4 <=? mem_size (s_mem s))%N) with true
    by (symmetry; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
  reflexivity.
Qed.

Lemma le_bytes_len : forall k v, length (le_bytes k v) = k.
Proof. induction k as [|k IH]; intros v; cbn [le_bytes length]; [reflexivity | rewrite IH; reflexivity]. Qed.

(** Reading back what was written, and around it. *)
Lemma ld_w64 : forall f a v, ld (write_bytes f a (le_bytes 8 (wrap I64 v))) a 8 = wrap I64 v.
Proof.
  intros f a v. rewrite GirWasmProof.ld_write. change (2 ^ (8 * Z.of_nat 8)) with (modulus I64). unfold wrap. apply Z.mod_mod. unfold modulus, width. lia.
Qed.

Lemma ld_w32 : forall f a v, ld (write_bytes f a (le_bytes 4 (wrap I32 v))) a 4 = wrap I32 v.
Proof.
  intros f a v. rewrite GirWasmProof.ld_write. change (2 ^ (8 * Z.of_nat 4)) with (modulus I32). unfold wrap. apply Z.mod_mod. unfold modulus, width. lia.
Qed.

Lemma ld_wsame : forall f a k v, 0 <= v < 2 ^ (8 * Z.of_nat k) -> ld (write_bytes f a (le_bytes k v)) a k = v.
Proof. intros f a k v H. rewrite GirWasmProof.ld_write. apply Z.mod_small. exact H. Qed.

Lemma ld_wout : forall f a n v b k, (b + N.of_nat k <= a \/ a + N.of_nat n <= b)%N ->
  ld (write_bytes f a (le_bytes n v)) b k = ld f b k.
Proof. intros f a n v b k H. apply GirWasmProof.ld_write_out. rewrite le_bytes_len. exact H. Qed.

Lemma write_out : forall f a bs x, (x < a \/ a + N.of_nat (length bs) <= x)%N -> write_bytes f a bs x = f x.
Proof.
  intros f a bs x H. unfold write_bytes.
  destruct (N.leb_spec a x); destruct (N.ltb_spec x (a + N.of_nat (length bs))); cbn [andb]; try reflexivity; lia.
Qed.

Lemma write_out_le : forall f a n v x, (x < a \/ a + N.of_nat n <= x)%N -> write_bytes f a (le_bytes n v) x = f x.
Proof. intros f a n v x H. apply write_out. rewrite le_bytes_len. exact H. Qed.

(** The integer arithmetic the code does. *)
Lemma sub64 : forall a b, wrap I64 (wrap I64 a - wrap I64 b) = wrap I64 (a - b).
Proof. intros a b. unfold wrap. rewrite (Zminus_mod a b). reflexivity. Qed.

Lemma add64 : forall a b, wrap I64 (wrap I64 a + wrap I64 b) = wrap I64 (a + b).
Proof. intros a b. unfold wrap. rewrite (Zplus_mod a b). reflexivity. Qed.

Lemma signed64 : forall a, in_range a = true -> signed I64 (wrap I64 a) = a.
Proof.
  intros a H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1, H2. unfold signed, wrap, modulus, width.
  rewrite Z.mod_mod by lia. destruct (Z.leb_spec 0 a).
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec a (2 ^ (64 - 1))); lia.
  - assert (E : a mod 2 ^ 64 = a + 2 ^ 64) by (symmetry; apply Z.mod_unique with (-1); lia).
    rewrite E. destruct (Z.ltb_spec (a + 2 ^ 64) (2 ^ (64 - 1))); lia.
Qed.

Lemma eqw64 : forall a b, in_range a = true -> in_range b = true -> (wrap I64 a =? wrap I64 b) = (a =? b).
Proof.
  intros a b Ha Hb. rewrite <- (signed64 a Ha) at 2. rewrite <- (signed64 b Hb) at 2.
  destruct (Z.eqb_spec (wrap I64 a) (wrap I64 b)) as [E|E]; [rewrite E; symmetry; apply Z.eqb_refl |].
  symmetry. apply Z.eqb_neq. intros E'. apply E. rewrite (signed64 a Ha), (signed64 b Hb) in E'.
  rewrite E'. reflexivity.
Qed.

Lemma in_range_b : forall a, in_range a = true -> - 2 ^ 62 <= a < 2 ^ 62.
Proof.
  intros a H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

(** The range test of the scan: [(x + 2^62) >> 63 = 0] (unsigned) is [in_range x], for a sum of two in-range values. *)
Lemma range_test : forall a b, in_range a = true -> in_range b = true ->
  (Z.shiftr (wrap I64 (wrap I64 (wrap I64 (a + b)) + wrap I64 (2 ^ 62))) (63 mod 64) =? 0) = in_range (a + b).
Proof.
  intros a b Ha Hb. apply in_range_b in Ha, Hb.
  assert (E0 : wrap I64 (wrap I64 (wrap I64 (a + b)) + wrap I64 (2 ^ 62)) = (a + b + 2 ^ 62) mod 2 ^ 64).
  { unfold wrap, modulus, width. rewrite Z.mod_mod by lia. rewrite (Z.mod_small (2 ^ 62)) by lia.
    rewrite Zplus_mod_idemp_l. reflexivity. }
  rewrite E0. change (63 mod 64) with 63. rewrite Z.shiftr_div_pow2 by lia.
  unfold in_range, int_min, int_max.
  destruct (Z.leb_spec (- 2 ^ 62) (a + b)); destruct (Z.leb_spec (a + b) (2 ^ 62 - 1)); cbn [andb].
  - rewrite Z.mod_small by lia. apply Z.eqb_eq. apply Z.div_small. lia.
  - rewrite Z.mod_small by lia. apply Z.eqb_neq. rewrite Z.div_small_iff by lia. lia.
  - assert (E : (a + b + 2 ^ 62) mod 2 ^ 64 = a + b + 2 ^ 62 + 2 ^ 64) by (symmetry; apply Z.mod_unique with (-1); lia).
    rewrite E. apply Z.eqb_neq. rewrite Z.div_small_iff by lia. lia.
  - lia.
Qed.

Lemma wrapw : forall t z, wrap t (wrap t z) = wrap t z.
Proof. intros t z. unfold wrap. apply Z.mod_mod. unfold modulus. destruct t; cbn; lia. Qed.

Lemma wsub_l : forall t a b, wrap t (wrap t a - b) = wrap t (a - b).
Proof. intros t a b. unfold wrap. apply Zminus_mod_idemp_l. Qed.
Lemma wsub_r : forall t a b, wrap t (a - wrap t b) = wrap t (a - b).
Proof. intros t a b. unfold wrap. apply Zminus_mod_idemp_r. Qed.
Lemma wadd_l : forall t a b, wrap t (wrap t a + b) = wrap t (a + b).
Proof. intros t a b. unfold wrap. apply Zplus_mod_idemp_l. Qed.
Lemma wadd_r : forall t a b, wrap t (a + wrap t b) = wrap t (a + b).
Proof. intros t a b. unfold wrap. apply Zplus_mod_idemp_r. Qed.
Lemma wmul_l : forall t a b, wrap t (wrap t a * b) = wrap t (a * b).
Proof. intros t a b. unfold wrap. apply Zmult_mod_idemp_l. Qed.

Lemma range_test' : forall x, - 2 ^ 63 <= x < 2 ^ 63 ->
  (wrap I64 (Z.shiftr (wrap I64 (x + 2 ^ 62)) (63 mod width I64)) =? 0) = in_range x.
Proof.
  intros x Hx. change (63 mod width I64) with 63.
  unfold in_range, int_min, int_max.
  assert (W : forall y, 0 <= y < 2 ^ 64 -> wrap I64 y = y) by (intros y Hy; apply Z.mod_small; exact Hy).
  destruct (Z.leb_spec (- 2 ^ 62) x); destruct (Z.leb_spec x (2 ^ 62 - 1)); cbn [andb].
  - rewrite (W (x + 2 ^ 62)) by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. reflexivity.
  - rewrite (W (x + 2 ^ 62)) by lia. rewrite Z.shiftr_div_pow2 by lia.
    assert (D : (x + 2 ^ 62) / 2 ^ 63 = 1) by (symmetry; apply Z.div_unique with (x + 2 ^ 62 - 2 ^ 63); lia).
    rewrite D. reflexivity.
  - assert (E : wrap I64 (x + 2 ^ 62) = x + 2 ^ 62 + 2 ^ 64) by (unfold wrap, modulus, width; symmetry; apply Z.mod_unique with (-1); lia).
    rewrite E. rewrite Z.shiftr_div_pow2 by lia.
    assert (D : (x + 2 ^ 62 + 2 ^ 64) / 2 ^ 63 = 1) by (symmetry; apply Z.div_unique with (x + 2 ^ 62 + 2 ^ 64 - 2 ^ 63); lia).
    rewrite D. reflexivity.
  - lia.
Qed.

Lemma wadd_m : forall t a b c, wrap t (a + wrap t b + c) = wrap t (a + b + c).
Proof. intros t a b c. unfold wrap. rewrite <- Zplus_mod_idemp_l, Zplus_mod_idemp_r, Zplus_mod_idemp_l. reflexivity. Qed.

Lemma shl32_4 : forall a, Z.shiftl a (4 mod width I32) = a * 16.
Proof. intros a. change (4 mod width I32) with 4. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma shl64_2 : forall a, Z.shiftl a (2 mod width I64) = a * 4.
Proof. intros a. change (2 mod width I64) with 2. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

(** ** Running straight-line code over [TL] *)

(** The bounds side conditions of loads and stores. *)
Ltac tf_side := cbn [s_mem with_locals with_mem]; unfold mem_size, page_size in *; cbn [mem_pages] in *; lia.

(** Comparisons the context decides. *)
Ltac tf_dec := repeat match goal with
  | |- context [Z.leb ?a ?b] => first [ rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia ]
  | |- context [Z.ltb ?a ?b] => first [ rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia ]
  | |- context [Z.eqb ?a ?b] => first [ rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia ]
  end.

Ltac tf_wrap := repeat match goal with
  | |- context [wrap I32 ?c] => rewrite (wrap32_id c) by lia
  | |- context [wrap I64 ?c] => rewrite (wrap64_id c) by lia
  end.

(** Reads of written memory. *)
Ltac tf_ld := repeat match goal with
  | |- context [ld (write_bytes ?f ?a (le_bytes 8 (wrap I64 ?v))) ?a 8] => rewrite (ld_w64 f a v)
  | |- context [ld (write_bytes ?f ?a (le_bytes 4 (wrap I32 ?v))) ?a 4] => rewrite (ld_w32 f a v)
  | |- context [ld (write_bytes ?f ?a (le_bytes ?k ?v)) ?a ?k] => rewrite (ld_wsame f a k v) by (cbn; lia)
  | |- context [ld (write_bytes ?f ?a (le_bytes ?n ?v)) ?b ?k] => rewrite (ld_wout f a n v b k) by lia
  end.

Ltac tf_red := repeat (progress (
  cbn [seq step exec_basic as_t eval_rel eval_bin WasmSub.bool_val typeof vt_eqb
       block_out bt_arity with_locals with_mem with_globals mkval s_locals s_mem s_globals
       Nat.eqb Nat.leb negb Datatypes.length firstn andb fst snd List.app TL nth_error set_val mem_bytes mem_pages
       li lcap lT lF lU lm lrow lkey lh ls lx lout lmem lj lc lt lk2 lr lmin lmax lend lprev];
  try unfold with_locals, with_mem, with_globals, WasmSub.bool_val;
  rewrite ?wrapw, ?sub64, ?add64, ?wsub_l, ?wsub_r, ?wadd_l, ?wadd_r, ?wadd_m, ?wmul_l, ?shl32_4, ?shl64_2, ?ld_unf;
  repeat match goal with
  | |- context [exec_load ?s (V32 ?a :: ?st) I64 None ?off] => rewrite (load64 s a st off) by tf_side
  | |- context [exec_load ?s (V32 ?a :: ?st) I32 None ?off] => rewrite (load32 s a st off) by tf_side
  | |- context [exec_store ?s (V64 ?v :: V32 ?a :: ?st) I64 None ?off] => rewrite (store64 s a v st off) by tf_side
  | |- context [exec_store ?s (V32 ?v :: V32 ?a :: ?st) I32 None ?off] => rewrite (store32 s a v st off) by tf_side
  end;
  tf_ld;
  repeat match goal with H : ld _ _ _ = _ |- _ => rewrite H end;

  repeat match goal with |- context [signed I64 (wrap I64 ?x)] => rewrite (signed64 x) by assumption end;
  repeat match goal with |- context [wrap I64 ?x =? wrap I64 ?y] => rewrite (eqw64 x y) by assumption end;
  repeat match goal with |- context [wrap I64 (Z.shiftr (wrap I64 (?x + 2 ^ 62)) (63 mod width I64)) =? 0] =>
    rewrite (range_test' x) by lia end;
  tf_wrap; tf_dec)).

(** Two states equal field by field. *)
Ltac tf_fin := unfold with_locals, with_mem, with_globals; cbn [s_locals s_globals s_mem]; unfold TL;
  repeat (first [reflexivity | lia | f_equal]).
