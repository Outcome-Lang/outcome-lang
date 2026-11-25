(** * Kept ordered lists for pages: the code's values

    The rows a kept list stands for ([krep]), its length and its first [h]
    rows from a prefix of its base ([prefix_oview]), and what the mapped and
    sorted rows of [GirDeltaPage.smap] are. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen GirProof GirCarried GirDeltaSub GirDelta GirDeltaPage GirDeltaPageSem.
Import ListNotations.

(** ** Sorted rows *)

Lemma ss_app : forall {A} (R : A -> A -> Prop) a b, StronglySorted R a -> StronglySorted R b ->
  (forall x y, In x a -> In y b -> R x y) -> StronglySorted R (a ++ b).
Proof.
  intros A R a. induction a as [|x a IH]; intros b Sa Sb H; [exact Sb |]. inversion Sa as [| ? ? Sa' Fa]; subst.
  cbn. constructor; [apply IH; auto; intros u v Hu Hv; apply H; [right |]; assumption |].
  apply Forall_app. split; [exact Fa |]. apply Forall_forall. intros y Hy. apply H; [left; reflexivity | exact Hy].
Qed.

Lemma ss_sub_l : forall {A} (R : A -> A -> Prop) a b, StronglySorted R (a ++ b) -> StronglySorted R a.
Proof.
  intros A R a. induction a as [|x a IH]; intros b H; [constructor |]. inversion H as [| ? ? H' F]; subst.
  constructor; [exact (IH b H') |]. apply Forall_forall. intros y Hy. exact (forall_in _ _ _ F (in_or_app _ _ _ (or_introl Hy))).
Qed.

Lemma ss_sub_r : forall {A} (R : A -> A -> Prop) a b, StronglySorted R (a ++ b) -> StronglySorted R b.
Proof. intros A R a. induction a as [|x a IH]; intros b H; [exact H |]. inversion H; subst. apply IH. assumption. Qed.

Lemma ss_app_lt : forall {A} (R : A -> A -> Prop) a b, StronglySorted R (a ++ b) -> forall x y, In x a -> In y b -> R x y.
Proof.
  intros A R a. induction a as [|x a IH]; intros b H u v Hu Hv; [destruct Hu |]. inversion H as [| ? ? H' F]; subst.
  destruct Hu as [<- | Hu]; [exact (forall_in _ _ _ F (in_or_app _ _ _ (or_intror Hv))) | exact (IH b H' u v Hu Hv)].
Qed.

Lemma ss_filter : forall {A} (R : A -> A -> Prop) (f : A -> bool) l, StronglySorted R l -> StronglySorted R (filter f l).
Proof.
  intros A R f l. induction l as [|x l IH]; intros H; [constructor |]. inversion H as [| ? ? H' F]; subst. cbn.
  destruct (f x); [| exact (IH H')]. constructor; [exact (IH H') |]. apply Forall_forall. intros y Hy.
  apply filter_In in Hy as [Hy _]. exact (forall_in _ _ _ F Hy).
Qed.

Lemma ss_nodup : forall l, Forall good_row l -> StronglySorted nlt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros G S; [constructor |]. inversion G as [| ? ? Gx G']; inversion S as [| ? ? S' F]; subst.
  constructor; [| apply IH; assumption]. intros Hx. apply (nlt_irrefl x Gx). exact (forall_in _ _ _ F Hx).
Qed.

Lemma len_eq_nodup : forall (a b : list gv), NoDup a -> NoDup b -> (forall x, In x a <-> In x b) -> length a = length b.
Proof.
  intros a b Na Nb H. apply PeanoNat.Nat.le_antisymm; apply NoDup_incl_length; auto; intros x Hx; apply H; exact Hx.
Qed.

Lemma nodup_app_disj : forall (a b : list gv), NoDup a -> NoDup b -> (forall x, In x a -> ~ In x b) -> NoDup (a ++ b).
Proof.
  induction a as [|x a IH]; intros b Na Nb H; [exact Nb |]. inversion Na as [| ? ? Nx Na']; subst. cbn. constructor.
  - intros Hx. apply in_app_or in Hx as [Hx | Hx]; [exact (Nx Hx) | exact (H x (or_introl eq_refl) Hx)].
  - apply IH; auto. intros y Hy. apply H. right. exact Hy.
Qed.

(** The length of the table the overlays stand for. *)
Lemma oview_length : forall B P M, oinv B P M -> length (oview B P M) = length B - length M + length P.
Proof.
  intros B P M H. pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  destruct (oview_good B P M H) as [GF SF].
  pose proof (minus_good B M GB) as GX. pose proof (gminus_sorted row_cmp B M SB) as SX.
  assert (IX : forall x, In x (gminus row_cmp B M) <-> In x B /\ ~ In x M) by (intros x; exact (in_minus B M x GB GM SB SM)).
  assert (LX : length (gminus row_cmp B M) + length M = length B).
  { rewrite <- length_app. apply len_eq_nodup.
    - apply nodup_app_disj; [exact (ss_nodup _ GX SX) | exact (ss_nodup _ GM SM) |]. intros x Hx Hm. apply IX in Hx as [_ Hx]. exact (Hx Hm).
    - exact (ss_nodup _ GB SB).
    - intros x. rewrite in_app_iff, IX. split; [intros [[Hb _] | Hm]; [exact Hb | exact (MB x Hm)] |].
      intros Hb. destruct (in_good_dec M x GM (forall_in _ _ _ GB Hb)) as [Hm | Hm]; [right; exact Hm | left; auto]. }
  assert (LF : length (oview B P M) = length (gminus row_cmp B M) + length P).
  { rewrite <- length_app. apply len_eq_nodup.
    - exact (ss_nodup _ GF SF).
    - apply nodup_app_disj; [exact (ss_nodup _ GX SX) | exact (ss_nodup _ GP SP) |]. intros x Hx Hp. apply IX in Hx as [Hb _]. exact (PB x Hp Hb).
    - intros x. rewrite (oview_in B P M H x), in_app_iff, IX. reflexivity. }
  lia.
Qed.

(** ** The first rows from a prefix of the base *)

Definition below (x2 : gv) (p : gv) : bool := match row_cmp p x2 with Lt => true | _ => false end.

(** The rows a kept list's prefix stands for: with [y = min(|B|, h + |M|)],
    the first [h] rows of the merge of [B]'s first [y] rows less [M] with
    [P] are the table's. *)
Lemma prefix_oview : forall B P M h, oinv B P M ->
  forall k, k < h -> nth_error (gmerge row_cmp (gminus row_cmp (firstn (Nat.min (length B) (h + length M)) B) M) P) k =
                     nth_error (oview B P M) k.
Proof.
  intros B P M h H k Hk. pose proof H as [GB [GP [GM [SB [SP [SM [MB [PB _]]]]]]]].
  destruct (PeanoNat.Nat.le_gt_cases (length B) (h + length M)) as [Le | Gt].
  - rewrite PeanoNat.Nat.min_l by exact Le. rewrite firstn_all. reflexivity.
  - rewrite PeanoNat.Nat.min_r by lia. set (y := h + length M) in *.
    remember (firstn y B) as B1 eqn:EB1.
    assert (EB : B = B1 ++ skipn y B) by (rewrite EB1; symmetry; apply firstn_skipn).
    destruct (skipn y B) as [|x2 B2'] eqn:E2.
    { exfalso. assert (L2 : length (skipn y B) = 0) by (rewrite E2; reflexivity). rewrite length_skipn in L2. lia. }
    assert (GB12 : Forall good_row B1 /\ Forall good_row (x2 :: B2')) by (rewrite EB in GB; apply Forall_app in GB; exact GB).
    destruct GB12 as [GB1 GB2].
    assert (SB12 : StronglySorted nlt (B1 ++ x2 :: B2')) by (rewrite <- EB; exact SB).
    assert (SB1 : StronglySorted nlt B1) by exact (ss_sub_l _ _ _ SB12).
    assert (SB2 : StronglySorted nlt (x2 :: B2')) by exact (ss_sub_r _ _ _ SB12).
    assert (Lt12 : forall u v, In u B1 -> In v (x2 :: B2') -> nlt u v) by exact (ss_app_lt _ _ _ SB12).
    pose proof (forall_in _ _ _ GB2 (or_introl eq_refl)) as Gx2.
    (* rows of [B2] and of [P] not below [x2] are not below [x2] *)
    assert (Lex2 : forall v, In v (x2 :: B2') -> v = x2 \/ nlt x2 v).
    { intros v [<- | Hv]; [left; reflexivity | right]. inversion SB2 as [| ? ? _ F2]; subst. exact (forall_in _ _ _ F2 Hv). }
    set (X1 := gminus row_cmp B1 M). set (X2 := gminus row_cmp (x2 :: B2') M).
    set (Plo := filter (below x2) P). set (Phi := filter (fun p => negb (below x2 p)) P).
    assert (GX1 : Forall good_row X1) by exact (minus_good _ _ GB1).
    assert (GX2 : Forall good_row X2) by exact (minus_good _ _ GB2).
    assert (SX1 : StronglySorted nlt X1) by exact (gminus_sorted row_cmp _ _ SB1).
    assert (SX2 : StronglySorted nlt X2) by exact (gminus_sorted row_cmp _ _ SB2).
    assert (GPlo : Forall good_row Plo) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GP Hz)).
    assert (GPhi : Forall good_row Phi) by (apply Forall_forall; intros z Hz; apply filter_In in Hz as [Hz _]; exact (forall_in _ _ _ GP Hz)).
    assert (SPlo : StronglySorted nlt Plo) by exact (ss_filter _ _ _ SP).
    assert (SPhi : StronglySorted nlt Phi) by exact (ss_filter _ _ _ SP).
    assert (IX1 : forall z, In z X1 <-> In z B1 /\ ~ In z M) by (intros z; exact (in_minus B1 M z GB1 GM SB1 SM)).
    assert (IX2 : forall z, In z X2 <-> In z (x2 :: B2') /\ ~ In z M) by (intros z; exact (in_minus _ M z GB2 GM SB2 SM)).
    assert (Hlo : forall z, In z Plo -> nlt z x2) by (intros z Hz; apply filter_In in Hz as [_ Hz]; unfold below, nlt in *; destruct (row_cmp z x2); congruence).
    assert (Hhi : forall z, In z Phi -> z = x2 \/ nlt x2 z).
    { intros z Hz. apply filter_In in Hz as [Hp Hz]. unfold below in Hz.
      destruct (good_cmp_cases z x2 (forall_in _ _ _ GP Hp) Gx2) as [L | [L | L]]; [unfold nlt in L; rewrite L in Hz; discriminate | left | right]; assumption. }
    set (Z := gmerge row_cmp X1 Plo).
    assert (GZ : Forall good_row Z) by exact (good_merge _ _ GX1 GPlo).
    assert (SZ : StronglySorted nlt Z) by exact (sorted_merge _ _ GX1 GPlo SX1 SPlo).
    assert (IZ : forall z, In z Z <-> In z X1 \/ In z Plo) by (intros z; exact (in_merge _ _ z GX1 GPlo)).
    assert (Zlo : forall z, In z Z -> nlt z x2).
    { intros z Hz. apply IZ in Hz as [Hz | Hz]; [apply IX1 in Hz as [Hz _]; exact (Lt12 z x2 Hz (or_introl eq_refl)) | exact (Hlo z Hz)]. }
    assert (Zbelow : forall z w, In z Z -> w = x2 \/ nlt x2 w -> good_row w -> nlt z w).
    { intros z w Hz [-> | Hw] Gw; [exact (Zlo z Hz) |].
      exact (nlt_trans z x2 w (forall_in _ _ _ GZ Hz) Gx2 Gw (Zlo z Hz) Hw). }
    (* the table: [Z], then the rest *)
    assert (EF : oview B P M = Z ++ gmerge row_cmp X2 Phi).
    { destruct (oview_good B P M H) as [GF SF].
      assert (GR : Forall good_row (gmerge row_cmp X2 Phi)) by exact (good_merge _ _ GX2 GPhi).
      apply nlt_unique; [exact GF | apply Forall_app; auto | exact SF | |].
      - apply ss_app; [exact SZ | exact (sorted_merge _ _ GX2 GPhi SX2 SPhi) |]. intros z w Hz Hw.
        apply (Zbelow z w Hz); [| exact (forall_in _ _ _ GR Hw)].
        apply (in_merge _ _ w GX2 GPhi) in Hw as [Hw | Hw]; [apply IX2 in Hw as [Hw _]; exact (Lex2 w Hw) | exact (Hhi w Hw)].
      - intros z. rewrite (oview_in B P M H z), in_app_iff, IZ, (in_merge _ _ z GX2 GPhi), IX1, IX2.
        unfold Plo, Phi. rewrite !filter_In. rewrite EB, in_app_iff.
        split.
        + intros [[[Hb | Hb] Hm] | Hp]; [left; left; auto | right; left; auto |].
          destruct (below x2 z) eqn:Bz; [left; right; auto | right; right; split; [exact Hp | reflexivity]].
        + intros [[[Hb Hm] | [Hp _]] | [[Hb Hm] | [Hp _]]]; [left; split; [left |]; auto | right; exact Hp | left; split; [right |]; auto | right; exact Hp]. }
    assert (EW : gmerge row_cmp X1 P = Z ++ Phi).
    { assert (GW : Forall good_row (gmerge row_cmp X1 P)) by exact (good_merge _ _ GX1 GP).
      apply nlt_unique; [exact GW | apply Forall_app; auto | exact (sorted_merge _ _ GX1 GP SX1 SP) | |].
      - apply ss_app; [exact SZ | exact SPhi |]. intros z w Hz Hw. exact (Zbelow z w Hz (Hhi w Hw) (forall_in _ _ _ GPhi Hw)).
      - intros z. rewrite (in_merge _ _ z GX1 GP), in_app_iff, IZ. unfold Plo, Phi. rewrite !filter_In.
        split; [intros [Hz | Hp]; [left; left; exact Hz |]; destruct (below x2 z) eqn:Bz; [left; right; auto | right; split; [exact Hp | reflexivity]] |].
        intros [[Hz | [Hp _]] | [Hp _]]; [left; exact Hz | right; exact Hp | right; exact Hp]. }
    (* [Z] has at least [h] rows *)
    assert (LZ : h <= length Z).
    { assert (LX1 : length B1 <= length X1 + length M).
      { rewrite <- length_app. apply NoDup_incl_length; [exact (ss_nodup _ GB1 SB1) |].
        intros z Hz. apply in_or_app. destruct (in_good_dec M z GM (forall_in _ _ _ GB1 Hz)) as [Hm | Hm]; [right; exact Hm | left; apply IX1; auto]. }
      assert (LB1 : length B1 = y) by (rewrite EB1, length_firstn; lia).
      assert (LZ1 : length X1 <= length Z).
      { apply NoDup_incl_length; [exact (ss_nodup _ GX1 SX1) |]. intros z Hz. apply IZ. left. exact Hz. }
      lia. }
    rewrite EW.
    rewrite EF. rewrite !nth_error_app1 by lia. reflexivity.
Qed.
