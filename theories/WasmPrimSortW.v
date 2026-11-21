(** * WasmPrimSortW: sorting rows typed below the head's schema

    The compiler types a collect column built from [nil] in some rule as
    [YL YBot] ([GirWasm.cexp] types [XNil] so), so a head's sort
    ([PSortRows ts]) can be asked at rows [YT a] below the head's declared
    row type [YT b], [b := map ty_gty ts] (Friendzi: [a] = [(str,
    list<bot>)], [b] = [(str, list<int>)]). A value laid out at a type is
    laid out at every join above it ([GirWasmSim.rflat_join],
    [GirWasmFootSim.fsY_join], [GirWasmRFootSim.fsR_join]), so the proved
    sort of rows with list columns at [b] ([WasmPrimSortL.f_sortrowsL b])
    sorts the rows at [a] too, and its result is a vector at [b]: the merges
    that follow see the head's own row type on both sides.

    [sortw_ready ts a]: [YT a] is below [YT b], [b]'s columns are
    [cmp_col] and its rows small enough ([sortl_ready b]), and [b] has a
    column that is not flat (so [proved_inst] never answers it).

    Proved: [inst_ok_widen1] and [inst_okF_widen1] (an instance proved on an
    argument type serves every type below it with the same flat words),
    [sortw_inst] and [sortw_instF]; [inst_okR]: [WasmLibStRAll.sortw_instR]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmFootCons GirWasmFootSim
  GirWasmLibFoot WasmBridge WasmPrims WasmRows WasmRowsList WasmPrimSortL.
Import ListNotations.

(** ** Widening one argument *)

Lemma sub_rflat : forall t t' m lim ws v, sub t t' = true -> rflat m lim t ws v -> rflat m lim t' ws v.
Proof. intros t t' m lim ws v S H. exact (rflat_join t t' t' m lim ws v (sub_join _ _ S) H). Qed.

Theorem inst_ok_widen1 : forall alloc L p t t' rt f, sub t t' = true -> flat t = flat t' ->
  inst_ok alloc L p [t'] rt f -> inst_ok alloc L p [t] rt f.
Proof.
  intros alloc L p t t' rt f S Fl [P [R H]].
  split; [cbn [flat_map] in *; rewrite Fl; exact P |]. split; [exact R |].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  apply H; [exact Hpre | exact Hk | exact Har |].
  assert (Lw : length ws = length (flat t')) by (rewrite <- Fl; exact (rflat_length _ _ _ _ _ A)).
  cbn [rflats]. rewrite firstn_all2, skipn_all2 by lia. split; [exact (sub_rflat _ _ _ _ _ _ S A) | reflexivity].
Qed.

Theorem inst_okF_widen1 : forall alloc L p t t' rt f, sub t t' = true -> flat t = flat t' ->
  inst_okF alloc L p [t'] rt f -> inst_okF alloc L p [t] rt f.
Proof.
  intros alloc L p t t' rt f S Fl H M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  apply (H M k s st hp ws [v] a b Hpre Hk Har Hb).
  assert (Lw : length ws = length (flat t')) by (rewrite <- Fl; exact (rflat_length _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A))).
  cbn [fsYs]. rewrite firstn_all2, skipn_all2 by lia. split; [exact (fsY_join _ _ _ _ _ _ _ _ _ (sub_join _ _ S) A) | reflexivity].
Qed.

(** ** The gate *)

Definition sortw_ready (ts : list ty) (a : list gty) : bool :=
  sub (YT a) (YT (map ty_gty ts)) && sortl_ready (map ty_gty ts) && negb (forallb flat_col (map ty_gty ts)).

Lemma sub_YL : forall x y, sub x y = true -> sub (YL x) (YL y) = true.
Proof.
  intros x y S. unfold sub. cbn [join]. rewrite (sub_join _ _ S). cbn [option_map].
  apply gty_eqb_refl.
Qed.

Lemma sortw_ready_spec : forall ts a, sortw_ready ts a = true ->
  sub (YL (YT a)) (YL (YT (map ty_gty ts))) = true /\ forallb cmp_col (map ty_gty ts) = true /\
  (0 < msize (YT (map ty_gty ts)))%N /\ (msize (YT (map ty_gty ts)) < 2 ^ 31)%N /\
  forallb flat_col (map ty_gty ts) = false.
Proof.
  intros ts a H. unfold sortw_ready in H. apply andb_true_iff in H as [H F].
  apply andb_true_iff in H as [S R]. apply sortl_ready_spec in R as [C [P B]].
  apply negb_true_iff in F. auto using sub_YL.
Qed.

(** ** The instance *)

Theorem sortw_inst : forall L ts n a, nth_error (pl_funcs L) 0 = Some f_strcmp -> sortw_ready ts a = true ->
  inst_ok GirWasm.alloc L (PSortRows n) [YL (YT a)] (YV (YT (map ty_gty ts))) (f_sortrowsL (map ty_gty ts)).
Proof.
  intros L ts n a Hl Hr. destruct (sortw_ready_spec ts a Hr) as [S [C [P [B _]]]].
  apply (inst_ok_widen1 _ _ _ _ (YL (YT (map ty_gty ts)))); [exact S | reflexivity |].
  apply sortrowsL_inst; assumption.
Qed.

Theorem sortw_instF : forall L ts n a, nth_error (pl_funcs L) 0 = Some f_strcmp -> sortw_ready ts a = true ->
  inst_okF GirWasm.alloc L (PSortRows n) [YL (YT a)] (YV (YT (map ty_gty ts))) (f_sortrowsL (map ty_gty ts)).
Proof.
  intros L ts n a Hl Hr. destruct (sortw_ready_spec ts a Hr) as [S [C [P [B _]]]].
  apply (inst_okF_widen1 _ _ _ _ (YL (YT (map ty_gty ts)))); [exact S | reflexivity |].
  apply sortrowsL_instF; assumption.
Qed.

Print Assumptions sortw_inst.
Print Assumptions sortw_instF.
