(** * WasmClosureRows: rows of two integers, in memory and as values

    [PClosure]'s arguments and result at [YA (YT [YI; YI])] are arrays of
    16-byte rows; here they are lists of pairs of integers ([pz] makes
    the [gv] row): [rows_at m p rows] reads them from memory, [arr_rows]
    and [rows_arr] go between that and [GirWasm.arr]. The order on rows
    ([row_cmp] on [pz] rows) is [plt], lexicographic on the two integers.
    [mins], [maxs]: the least and greatest second column from a start. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub GirWasm GirFacts GirProof ClosureCore ClosureSet.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Definition pz (r : Z * Z) : gv := GT [GI (fst r); GI (snd r)].
Definition rnth (rows : list (Z * Z)) (i : nat) : Z * Z := nth i rows (0, 0).
Definition rinr (r : Z * Z) : Prop := in_range (fst r) = true /\ in_range (snd r) = true.

Definition rows_at (m : N -> byte) (p : Z) (rows : list (Z * Z)) : Prop :=
  forall i, (i < length rows)%nat ->
    ld m (Z.to_N (p + Z.of_nat i * 16) + 0) 8 = wrap I64 (fst (rnth rows i)) /\
    ld m (Z.to_N (p + Z.of_nat i * 16) + 8) 8 = wrap I64 (snd (rnth rows i)).

Lemma pz_prow : forall r, pz r = prow (fst r) (snd r).
Proof. reflexivity. Qed.

Lemma msize_r2 : msize (YT [YI; YI]) = 16%N.
Proof. reflexivity. Qed.

(** ** From and to [arr] *)

Lemma elems_rows : forall m lim l q, elems (rmem m lim (YT [YI; YI])) 16 q l ->
  exists rows, l = map pz rows /\ Forall rinr rows /\
    (forall i, (i < length rows)%nat ->
       ld m (q + 16 * N.of_nat i + 0) 8 = wrap I64 (fst (rnth rows i)) /\
       ld m (q + 16 * N.of_nat i + 8) 8 = wrap I64 (snd (rnth rows i))).
Proof.
  intros m lim. induction l as [|x l IH]; intros q H.
  - exists []. split; [reflexivity | split; [constructor | intros i Hi; cbn in Hi; lia]].
  - destruct H as [Hx Hl]. destruct (IH (q + 16)%N Hl) as [rows [-> [F R]]].
    destruct x as [| | | | xs | | | | | |]; cbn [rmem] in Hx; try contradiction.
    destruct xs as [|a [|c [|d xs]]]; cbn [flds] in Hx; try contradiction;
      try (destruct Hx as [_ []]; fail); try (destruct Hx as [_ [_ []]]; fail).
    destruct Hx as [Ha [Hc _]].
    destruct a as [| | n1 | | | | | | | |]; cbn [rmem] in Ha; try contradiction.
    destruct c as [| | n2 | | | | | | | |]; cbn [rmem] in Hc; try contradiction.
    destruct Ha as [R1 [_ L1]]. destruct Hc as [R2 [_ L2]].
    change (up (galign YI) 0) with 0%N in L1. change (up (galign YI) (up (galign YI) 0 + msize YI)) with 8%N in L2.
    exists ((n1, n2) :: rows). split; [reflexivity |]. split; [constructor; [split; assumption | exact F] |].
    intros [|i] Hi.
    + unfold rnth. cbn [nth fst snd]. replace (q + 16 * N.of_nat 0 + 0)%N with (q + 0)%N by lia.
      replace (q + 16 * N.of_nat 0 + 8)%N with (q + 8)%N by lia. split; [exact L1 | exact L2].
    + cbn [length] in Hi. destruct (R i ltac:(lia)) as [A B]. unfold rnth in *. cbn [nth].
      replace (q + 16 * N.of_nat (S i))%N with (q + 16 + 16 * N.of_nat i)%N by lia. split; assumption.
Qed.

Lemma arr_rows : forall m lim p c l, 0 <= p -> arr (rmem m lim (YT [YI; YI])) (msize (YT [YI; YI])) lim (Z.to_N p) c l ->
  exists rows, l = map pz rows /\ rows_at m p rows /\ Forall rinr rows /\ c = Z.of_nat (length rows) /\
    c < 2 ^ 32 /\ (Z.to_N p + 16 * N.of_nat (length rows) <= lim)%N.
Proof.
  intros m lim p c l Hp [[Hc Hc32] [Hin He]]. rewrite msize_r2 in Hin, He. unfold inb in Hin.
  destruct (elems_rows m lim l (Z.to_N p) He) as [rows [-> [F R]]].
  rewrite length_map in *. exists rows. split; [reflexivity |]. split.
  - intros i Hi. destruct (R i Hi) as [A B].
    replace (Z.to_N (p + Z.of_nat i * 16)) with (Z.to_N p + 16 * N.of_nat i)%N by lia. split; assumption.
  - split; [exact F |]. split; [exact Hc |]. split; [exact Hc32 | lia].
Qed.

Lemma rows_elems : forall m lim rows q,
  (forall i, (i < length rows)%nat ->
     ld m (q + 16 * N.of_nat i + 0) 8 = wrap I64 (fst (rnth rows i)) /\
     ld m (q + 16 * N.of_nat i + 8) 8 = wrap I64 (snd (rnth rows i))) ->
  Forall rinr rows -> (q + 16 * N.of_nat (length rows) <= lim)%N ->
  elems (rmem m lim (YT [YI; YI])) 16 q (map pz rows).
Proof.
  intros m lim. induction rows as [|r rows IH]; intros q H F Hl; cbn [map elems]; [exact I |].
  inversion F as [|? ? [R1 R2] F']; subst. cbn [length] in Hl. split.
  - destruct (H 0%nat ltac:(cbn; lia)) as [A B].
    replace (q + 16 * N.of_nat 0 + 0)%N with q in A by lia. replace (q + 16 * N.of_nat 0 + 8)%N with (q + 8)%N in B by lia.
    cbn [rmem pz flds]. change (up (galign YI) (up (galign YI) 0 + msize YI)) with 8%N. change (up (galign YI) 0) with 0%N.
    rewrite N.add_0_r. unfold inb. unfold rnth in A, B. cbn [nth] in A, B.
    assert (Hq : (q + 16 <= lim)%N) by (rewrite Nat2N.inj_succ in Hl; lia).
    repeat split; try assumption; lia.
  - apply IH; [| exact F' | lia]. intros i Hi.
    destruct (H (S i) ltac:(cbn; lia)) as [A B]. unfold rnth in *. cbn [nth] in A, B.
    replace (q + 16 * N.of_nat (S i))%N with (q + 16 + 16 * N.of_nat i)%N in A, B by lia. split; assumption.
Qed.

Lemma rows_arr : forall m lim p rows, 0 <= p -> rows_at m p rows -> Forall rinr rows ->
  (Z.to_N p + 16 * N.of_nat (length rows) <= lim)%N -> Z.of_nat (length rows) < 2 ^ 32 ->
  arr (rmem m lim (YT [YI; YI])) (msize (YT [YI; YI])) lim (Z.to_N p) (Z.of_nat (length rows)) (map pz rows).
Proof.
  intros m lim p rows Hp R F Hl H32. rewrite msize_r2. split; [rewrite length_map; split; [reflexivity | exact H32] |].
  split; [unfold inb; rewrite length_map; lia |].
  apply rows_elems; [| exact F | exact Hl]. intros i Hi. destruct (R i Hi) as [A B].
  replace (Z.to_N (p + Z.of_nat i * 16)) with (Z.to_N p + 16 * N.of_nat i)%N in A, B by lia. split; assumption.
Qed.

(** Rows read the same in a memory equal on their bytes. *)
Lemma rows_at_frame : forall m m' p rows, rows_at m p rows -> 0 <= p ->
  (forall x, (Z.to_N p <= x < Z.to_N p + 16 * N.of_nat (length rows))%N -> m' x = m x) ->
  rows_at m' p rows.
Proof.
  intros m m' p rows R Hp E i Hi. destruct (R i Hi) as [A B].
  rewrite <- A, <- B. split; apply GirWasmProof.ld_ext; intros x Hx; apply E; lia.
Qed.

(** ** The order *)

Definition plt (x y : Z * Z) : Prop := fst x < fst y \/ (fst x = fst y /\ snd x < snd y).

Lemma plt_trans : forall x y z, plt x y -> plt y z -> plt x z.
Proof. unfold plt. intros x y z A B. lia. Qed.

Lemma plt_irrefl : forall x, ~ plt x x.
Proof. unfold plt. intros x A. lia. Qed.

Lemma row_cmp_pz : forall x y, row_cmp (pz x) (pz y) =
  match Z.compare (fst x) (fst y) with Eq => Z.compare (snd x) (snd y) | c => c end.
Proof. intros [a b] [c d]. cbn. destruct (a ?= c); [destruct (b ?= d) | |]; reflexivity. Qed.

Lemma nlt_pz : forall x y, nlt (pz x) (pz y) <-> plt x y.
Proof.
  intros x y. unfold nlt, plt. rewrite row_cmp_pz.
  destruct (Z.compare_spec (fst x) (fst y)); [destruct (Z.compare_spec (snd x) (snd y)) | |]; split; intros Hc;
    try discriminate; try reflexivity; lia.
Qed.

Lemma sorted_pz : forall rows, Sorted plt rows -> StronglySorted nlt (map pz rows).
Proof.
  intros rows H. apply Sorted_StronglySorted in H; [| exact plt_trans].
  induction H as [|x l _ IH F]; cbn [map]; constructor; [exact IH |].
  apply Forall_map. eapply Forall_impl; [| exact F]. intros y Hy. apply nlt_pz, Hy.
Qed.

Lemma gsorted_pz : forall rows, Sorted plt rows -> gsorted row_cmp (map pz rows) = true.
Proof.
  induction rows as [|x [|y rows] IH]; intros H; [reflexivity | reflexivity |].
  inversion H as [|? ? H1 H2]; subst. inversion H2 as [|? ? Hxy]; subst.
  cbn [map gsorted]. replace (row_cmp (pz x) (pz y)) with Lt by (symmetry; apply nlt_pz; exact Hxy).
  apply IH. exact H1.
Qed.

Lemma sorted_snoc : forall (R : Z * Z -> Z * Z -> Prop) l x d, Sorted R l -> (l <> [] -> R (last l d) x) ->
  Sorted R (l ++ [x]).
Proof.
  intros R. induction l as [|y l IH]; intros x d H Hl; cbn [app]; [constructor; constructor |].
  inversion H as [|? ? H1 H2]; subst. constructor.
  - apply (IH x d H1). intros Ne. specialize (Hl ltac:(discriminate)).
    destruct l as [|z l]; [contradiction | exact Hl].
  - destruct l as [|z l]; cbn [app]; constructor.
    + apply Hl. discriminate.
    + inversion H2; subst. assumption.
Qed.

Lemma ipairs_pz : forall rows, Forall ipair (map pz rows).
Proof. intros rows. apply Forall_map, Forall_forall. intros r _. exists (fst r), (snd r). reflexivity. Qed.

(** ** The least and greatest second column *)

Definition mins (lo : Z) (rows : list (Z * Z)) : Z := fold_left (fun a r => Z.min a (snd r)) rows lo.
Definition maxs (hi : Z) (rows : list (Z * Z)) : Z := fold_left (fun a r => Z.max a (snd r)) rows hi.

Lemma mins_snoc : forall lo l x, mins lo (l ++ [x]) = Z.min (mins lo l) (snd x).
Proof. intros. unfold mins. rewrite fold_left_app. reflexivity. Qed.
Lemma maxs_snoc : forall hi l x, maxs hi (l ++ [x]) = Z.max (maxs hi l) (snd x).
Proof. intros. unfold maxs. rewrite fold_left_app. reflexivity. Qed.

Lemma mins_le : forall l lo, mins lo l <= lo.
Proof.
  induction l as [|x l IH]; intros lo; cbn [mins fold_left]; [lia |].
  unfold mins in *. specialize (IH (Z.min lo (snd x))). lia.
Qed.
Lemma maxs_ge : forall l hi, hi <= maxs hi l.
Proof.
  induction l as [|x l IH]; intros hi; cbn [maxs fold_left]; [lia |].
  unfold maxs in *. specialize (IH (Z.max hi (snd x))). lia.
Qed.

Lemma mins_in : forall l lo r, In r l -> mins lo l <= snd r.
Proof.
  induction l as [|x l IH]; intros lo r H; [destruct H |]. unfold mins in *. cbn [fold_left].
  destruct H as [-> | H]; [pose proof (mins_le l (Z.min lo (snd r))) as M; unfold mins in M; lia | apply IH, H].
Qed.
Lemma maxs_in : forall l hi r, In r l -> snd r <= maxs hi l.
Proof.
  induction l as [|x l IH]; intros hi r H; [destruct H |]. unfold maxs in *. cbn [fold_left].
  destruct H as [-> | H]; [pose proof (maxs_ge l (Z.max hi (snd r))) as M; unfold maxs in M; lia | apply IH, H].
Qed.

(** Attained: the start or a row's. *)
Lemma mins_cases : forall l lo, mins lo l = lo \/ exists r, In r l /\ mins lo l = snd r.
Proof.
  induction l as [|x l IH]; intros lo; [left; reflexivity |]. unfold mins in *. cbn [fold_left].
  destruct (IH (Z.min lo (snd x))) as [E | [r [Hr E]]].
  - rewrite E. destruct (Z.min_spec lo (snd x)) as [[_ M] | [_ M]]; rewrite M; [left; reflexivity |].
    right. exists x. split; [left; reflexivity | reflexivity].
  - right. exists r. split; [right; exact Hr | exact E].
Qed.
Lemma maxs_cases : forall l hi, maxs hi l = hi \/ exists r, In r l /\ maxs hi l = snd r.
Proof.
  induction l as [|x l IH]; intros hi; [left; reflexivity |]. unfold maxs in *. cbn [fold_left].
  destruct (IH (Z.max hi (snd x))) as [E | [r [Hr E]]].
  - rewrite E. destruct (Z.max_spec hi (snd x)) as [[_ M] | [_ M]]; rewrite M; [| left; reflexivity].
    right. exists x. split; [left; reflexivity | reflexivity].
  - right. exists r. split; [right; exact Hr | exact E].
Qed.

Print Assumptions arr_rows.
Print Assumptions rows_arr.
Print Assumptions sorted_pz.
