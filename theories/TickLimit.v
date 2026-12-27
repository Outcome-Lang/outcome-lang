(** * TickLimit: what a sandboxed server checks of each tick.

    A sandboxed server limits the inputs of a tick and the size of its state
    ([within]: number of facts, width, largest value, longest relation name).
    It knows how many facts its state has and gets each tick's new state as
    the facts it gained and lost, so it checks the quota from those alone
    ([within_next], with the count kept by [step_length]). *)

From Stdlib Require Import ZArith NArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Bound DbSize.
Import ListNotations.

(** ** The checks *)

Definition within (d : db) (N A S L : nat) : bool :=
  Nat.leb (length d) N && Nat.leb (amax d) A && Nat.leb (dsize d) S && Nat.leb (nmax d) L.

Lemma within_spec : forall d N A S L, within d N A S L = true ->
  length d <= N /\ amax d <= A /\ dsize d <= S /\ nmax d <= L.
Proof.
  intros d N A S L H. unfold within in H. repeat rewrite andb_true_iff in H.
  destruct H as [[[H1 H2] H3] H4]. apply Nat.leb_le in H1, H2, H3, H4. auto.
Qed.

(** ** The state after a tick, from what it gained and lost

    A server knows how many facts its state has and gets each tick's new
    state as the facts it gained ([fresh new old]) and lost ([fresh old
    new]), so it checks the quota from those alone: [step_length] keeps the
    count, and [within_next] says the new state is within the limits when the
    old one was, the count is, and every fact gained is. *)

Lemma fresh_nodup : forall a b, NoDup a -> NoDup (fresh a b).
Proof.
  induction a as [|x a IHa]; intros b Ha; [constructor |].
  inversion Ha as [|x' a' Hx Ha']; subst.
  induction b as [|y b IHb]; [exact Ha |].
  rewrite fresh_cons_cons.
  destruct (fact_cmp x y).
  - apply IHa. exact Ha'.
  - constructor; [| apply IHa; exact Ha']. intros H. apply Hx. eapply fresh_incl. exact H.
  - exact IHb.
Qed.

Definition memb (b : db) (f : fact) : bool := if in_dec fact_eq_dec f b then true else false.

Lemma filter_split_length : forall (q : fact -> bool) l,
  length l = length (filter q l) + length (filter (fun x => negb (q x)) l).
Proof. intros q l. induction l as [|x l IH]; simpl; [reflexivity |]. destruct (q x); simpl; lia. Qed.

Lemma same_length : forall a b : db, NoDup a -> NoDup b -> (forall f, In f a <-> In f b) -> length a = length b.
Proof.
  intros a b Ha Hb H. apply Nat.le_antisymm; apply NoDup_incl_length; auto; intros f Hf; apply H; exact Hf.
Qed.

Lemma fresh_length : forall a b, StronglySorted flt a -> StronglySorted flt b ->
  length (fresh a b) = length (filter (fun x => negb (memb b x)) a).
Proof.
  intros a b Sa Sb. apply same_length.
  - apply fresh_nodup, sorted_nodup, Sa.
  - apply NoDup_filter, sorted_nodup, Sa.
  - intros f. rewrite filter_In. unfold memb. split.
    + intros Hf. split; [eapply fresh_incl; exact Hf |].
      destruct (in_dec fact_eq_dec f b) as [Hb|Hb]; [| reflexivity].
      exfalso. exact (fresh_sound a b f Sa Sb Hf Hb).
    + intros [Hf Hn]. destruct (in_dec fact_eq_dec f b) as [Hb|Hb]; [discriminate |].
      apply fresh_complete; assumption.
Qed.

Theorem step_length : forall old new, StronglySorted flt old -> StronglySorted flt new ->
  length new = length old + length (fresh new old) - length (fresh old new).
Proof.
  intros old new So Sn.
  rewrite (fresh_length new old Sn So), (fresh_length old new So Sn).
  assert (E : length (filter (memb new) old) = length (filter (memb old) new)).
  { apply same_length; [apply NoDup_filter, sorted_nodup, So | apply NoDup_filter, sorted_nodup, Sn |].
    intros f. rewrite !filter_In. unfold memb.
    destruct (in_dec fact_eq_dec f new), (in_dec fact_eq_dec f old); intuition congruence. }
  pose proof (filter_split_length (memb new) old). pose proof (filter_split_length (memb old) new). lia.
Qed.

(** The limits on single facts. *)
Definition db_fits (d : db) (A S L : nat) : bool := Nat.leb (amax d) A && Nat.leb (dsize d) S && Nat.leb (nmax d) L.

Theorem within_next : forall old new N A S L, StronglySorted flt old -> StronglySorted flt new ->
  within old N A S L = true -> db_fits (fresh new old) A S L = true -> length new <= N ->
  within new N A S L = true.
Proof.
  intros old new N A S L So Sn Hw Hf Hn.
  destruct (within_spec _ _ _ _ _ Hw) as [_ [A1 [S1 L1]]].
  unfold db_fits in Hf. repeat rewrite andb_true_iff in Hf. destruct Hf as [[A2 S2] L2].
  apply Nat.leb_le in A2, S2, L2.
  assert (Hin : forall f, In f new -> In f old \/ In f (fresh new old)).
  { intros f Hf. destruct (in_dec fact_eq_dec f old) as [Ho|Ho]; [left; exact Ho | right].
    apply fresh_complete; assumption. }
  unfold within. repeat rewrite andb_true_iff. repeat split; apply Nat.leb_le.
  - exact Hn.
  - apply amax_le. intros f Hf. destruct (Hin f Hf) as [H|H]; pose proof (amax_in _ _ H); lia.
  - apply dsize_le. intros f v Hf Hv. destruct (Hin f Hf) as [H|H]; pose proof (dsize_in _ _ v H Hv); lia.
  - apply nmax_le. intros f Hf. destruct (Hin f Hf) as [H|H]; pose proof (nmax_in _ _ H); lia.
Qed.

(** ** Bounds, exactly

    Bounds are computed over binary naturals (extracted to Zarith integers):
    with machine integers, a polynomial in a large quota could overflow. *)

Local Open Scope N_scope.

(** [Bound.wds], over binary naturals: an integer's words, measured by
    [Expr.zwords] and not by [N.log2], which takes one long division per bit
    (a program's constants, and so its bounds, can be of any length). *)
Definition wdsN (x : N) : N := N.of_nat (zwords (Z.of_N x)).

Lemma wdsN_eq : forall k, wdsN (N.of_nat k) = N.of_nat (wds k).
Proof.
  intros k. unfold wdsN, wds. rewrite zwords_eq. unfold zwords_def.
  rewrite nat_N_Z, Z.abs_eq, zlog2_of_nat by lia. do 4 f_equal. lia.
Qed.

Definition show_costN (x : N) : N :=
  if N.leb x 1 then N.of_nat k_show1 else N.of_nat k_show * x * x.

Lemma show_costN_eq : forall k, show_costN (N.of_nat k) = N.of_nat (show_cost k).
Proof.
  intros k. unfold show_costN, show_cost.
  destruct (Nat.leb_spec k 1) as [H | H].
  - replace (N.leb (N.of_nat k) 1) with true by (symmetry; apply N.leb_le; lia). reflexivity.
  - replace (N.leb (N.of_nat k) 1) with false by (symmetry; apply N.leb_gt; lia). lia.
Qed.

Fixpoint bevalN (sg : nat -> N) (p : bexp) : N :=
  match p with
  | BC k => N.of_nat k
  | BV i => sg i
  | BAdd p q => bevalN sg p + bevalN sg q
  | BMul p q => bevalN sg p * bevalN sg q
  | BMax p q => N.max (bevalN sg p) (bevalN sg q)
  | BW p => wdsN (bevalN sg p)
  | BDiv16 p => N.div (bevalN sg p) 16
  | BShowC p => show_costN (bevalN sg p)
  end.

Lemma bevalN_eq : forall p sgN sg, (forall i, sgN i = N.of_nat (sg i)) ->
  bevalN sgN p = N.of_nat (beval sg p).
Proof.
  induction p; intros sgN sg H; cbn [bevalN beval]; auto.
  - rewrite (IHp1 sgN sg H), (IHp2 sgN sg H), Nat2N.inj_add. reflexivity.
  - rewrite (IHp1 sgN sg H), (IHp2 sgN sg H), Nat2N.inj_mul. reflexivity.
  - rewrite (IHp1 sgN sg H), (IHp2 sgN sg H), Nat2N.inj_max. reflexivity.
  - rewrite (IHp sgN sg H). apply wdsN_eq.
  - rewrite (IHp sgN sg H). change 16 with (N.of_nat 16). rewrite <- Nat2N.inj_div. reflexivity.
  - rewrite (IHp sgN sg H). apply show_costN_eq.
Qed.

