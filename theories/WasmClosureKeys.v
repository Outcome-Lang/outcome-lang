(** * WasmClosureKeys: the keys one at a time (value level)

    The key loop of [clq_body] takes the keys of [tab] and [del] in
    increasing order ([kmin]); [done ti di k]: key [k] is below every row
    not yet consumed. [KINV]: the rows emitted so far are the strictly
    sorted rows of [tab] and the reached rows of the keys done, each
    reached by at most [mlv] edges. [key_step] keeps it over one key;
    [kinv_end] gives [ClosureSet.cl_go_is_depth]'s obligation at the end. *)

From Stdlib Require Import ZArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Gir ClosureSet WasmClosureRows WasmClosureGroup WasmClosure2.
Import ListNotations.

Local Open Scope Z_scope.

Lemma sorted_fst : forall l, Sorted plt l -> forall i j, (i <= j < length l)%nat -> fst (rnth l i) <= fst (rnth l j).
Proof.
  intros l S. apply Sorted_StronglySorted in S; [| exact plt_trans].
  induction S as [|x l S IH F]; intros i j H; cbn [length] in H; [lia |].
  unfold rnth in *. destruct i as [|i]; destruct j as [|j]; cbn [nth]; try lia.
  - rewrite Forall_forall in F. assert (Hj : (j < length l)%nat) by lia.
    pose proof (F (nth j l (0, 0)) (@nth_In _ j l (0, 0) Hj)) as Pj. unfold plt in Pj. lia.
  - apply IH. lia.
Qed.

Lemma ss_app : forall (l1 l2 : list (Z * Z)), StronglySorted plt l1 -> StronglySorted plt l2 ->
  (forall x y, In x l1 -> In y l2 -> plt x y) -> StronglySorted plt (l1 ++ l2).
Proof.
  induction l1 as [|x l1 IH]; intros l2 S1 S2 H; [exact S2 |]. inversion S1 as [|? ? S1' F]; subst.
  cbn [app]. constructor; [apply IH; auto; intros a b Ha Hb; apply H; [right |]; assumption |].
  apply Forall_app. split; [exact F |]. apply Forall_forall. intros y Hy. apply H; [left; reflexivity | exact Hy].
Qed.

Lemma creach_del : forall E tab del k z, creach E tab del k z -> exists y, In (prow k y) del.
Proof. intros E tab del k z H. induction H as [y z Hd _ _ | y z _ IH _ _]; [exists y; exact Hd | exact IH]. Qed.

Lemma in_pz' : forall rows y z, In (prow y z) (map pz rows) <-> In (y, z) rows.
Proof.
  intros rows y z. rewrite in_map_iff. split.
  - intros [[a b] [E H]]. unfold pz, prow in E. cbn in E. injection E as -> ->. exact H.
  - intros H. exists (y, z). split; [reflexivity | exact H].
Qed.

Lemma in_rows : forall (l : list (Z * Z)) a b, In (a, b) l <-> exists i, (i < length l)%nat /\ rnth l i = (a, b).
Proof.
  intros l a b. split.
  - intros H. apply In_nth with (d := (0, 0)) in H as [i [Hi E]]. exists i. auto.
  - intros [i [Hi E]]. rewrite <- E. apply nth_In. exact Hi.
Qed.

Section Keys.
  Variables (tz dz ez : list (Z * Z)).
  Hypothesis St : Sorted plt tz.
  Hypothesis Sd : Sorted plt dz.

  Let cr (k z : Z) : Prop := creach (map pz ez) (map pz tz) (map pz dz) k z.
  Let cd (k : Z) (d : nat) (z : Z) : Prop := cdepth (map pz ez) (map pz tz) (map pz dz) k d z.

  Definition done (ti di : nat) (k : Z) : Prop :=
    (forall i, (ti <= i < length tz)%nat -> k < fst (rnth tz i)) /\ (forall i, (di <= i < length dz)%nat -> k < fst (rnth dz i)).

  Definition KINV (ti di : nat) (out : list (Z * Z)) (mlv : nat) : Prop :=
    (ti <= length tz)%nat /\ (di <= length dz)%nat /\
    (forall i, (i < ti)%nat -> done ti di (fst (rnth tz i))) /\ (forall i, (i < di)%nat -> done ti di (fst (rnth dz i))) /\
    StronglySorted plt out /\ (forall a b, In (a, b) out <-> done ti di a /\ (In (a, b) tz \/ cr a b)) /\
    (forall a b, done ti di a -> cr a b -> exists d, (d <= mlv)%nat /\ cd a d b).

  Lemma kinv_init : KINV 0 0 [] 0.
  Proof.
    split; [lia |]. split; [lia |]. split; [intros; lia |]. split; [intros; lia |]. split; [constructor |].
    assert (N : forall a b, done 0 0 a -> ~ (In (a, b) tz \/ cr a b)).
    { intros a b [Dt Dd] [H | H].
      - apply in_rows in H as [i [Hi E]]. specialize (Dt i ltac:(lia)). rewrite E in Dt. cbn in Dt. lia.
      - apply creach_del in H as [y Hy]. apply in_pz' in Hy. apply in_rows in Hy as [i [Hi E]].
        specialize (Dd i ltac:(lia)). rewrite E in Dd. cbn in Dd. lia. }
    split; [intros a b; split; [intros [] | intros [D H]; exfalso; exact (N a b D H)] |].
    intros a b D C. exfalso. exact (N a b D (or_intror C)).
  Qed.

  Variables (ti di : nat) (out : list (Z * Z)) (mlv : nat).
  Hypothesis KI : KINV ti di out mlv.
  Hypothesis More : (ti < length tz \/ di < length dz)%nat.
  Hypothesis Bd : forall i, (i < length dz)%nat -> fst (rnth dz i) < clq_max64.
  Let k := kmin tz dz ti di.

  Lemma k_head : ((ti < length tz)%nat -> k <= fst (rnth tz ti)) /\ ((di < length dz)%nat -> k <= fst (rnth dz di)) /\
    (((ti < length tz)%nat /\ k = fst (rnth tz ti)) \/ ((di < length dz)%nat /\ k = fst (rnth dz di))).
  Proof.
    unfold k, kmin. cbn zeta.
    destruct (Nat.ltb_spec ti (length tz)) as [Ht0|Ht0]; destruct (Nat.ltb_spec di (length dz)) as [Hd0|Hd0]; cbn [andb].
    - destruct (Z.ltb_spec (fst (rnth dz di)) (fst (rnth tz ti))).
      + split; [intros; lia |]. split; [intros; lia |]. right; auto.
      + split; [intros; lia |]. split; [intros; lia |]. left; auto.
    - split; [intros; lia |]. split; [intros; lia |]. left; auto.
    - destruct (Z.ltb_spec (fst (rnth dz di)) clq_max64).
      + split; [intros; lia |]. split; [intros; lia |]. right; auto.
      + exfalso. pose proof (Bd di Hd0). lia.
    - lia.
  Qed.

  (** Every row not yet consumed has a key at least [k]. *)
  Lemma ge_k : (forall i, (ti <= i < length tz)%nat -> k <= fst (rnth tz i)) /\
               (forall i, (di <= i < length dz)%nat -> k <= fst (rnth dz i)).
  Proof.
    destruct k_head as [A [B _]]. split; intros i Hi.
    - pose proof (sorted_fst tz St ti i ltac:(lia)). specialize (A ltac:(lia)). lia.
    - pose proof (sorted_fst dz Sd di i ltac:(lia)). specialize (B ltac:(lia)). lia.
  Qed.

  Lemma done_lt : forall a, done ti di a -> a < k.
  Proof. intros a [Dt Dd]. destruct k_head as [_ [_ [[H E] | [H E]]]]; rewrite E; [apply Dt | apply Dd]; lia. Qed.

  Lemma lt_done : forall a, a < k -> done ti di a.
  Proof. intros a H. destruct ge_k as [A B]. split; intros i Hi; [specialize (A i Hi) | specialize (B i Hi)]; lia. Qed.

  Variables (ct cdl : nat).
  Hypothesis Ht : (ti + ct <= length tz)%nat /\ (forall i, (ti <= i < ti + ct)%nat -> fst (rnth tz i) = k) /\
    ((ti + ct)%nat = length tz \/ fst (rnth tz (ti + ct)) <> k).
  Hypothesis Hd : (di + cdl <= length dz)%nat /\ (forall i, (di <= i < di + cdl)%nat -> fst (rnth dz i) = k) /\
    ((di + cdl)%nat = length dz \/ fst (rnth dz (di + cdl)) <> k).

  Lemma after_t : forall i, (ti + ct <= i < length tz)%nat -> k < fst (rnth tz i).
  Proof.
    intros i Hi. destruct Ht as [H1 [H2 H3]]. destruct ge_k as [A _].
    pose proof (A (ti + ct)%nat ltac:(lia)) as A1.
    destruct H3 as [E | N]; [lia |]. pose proof (sorted_fst tz St (ti + ct) i ltac:(lia)). lia.
  Qed.

  Lemma after_d : forall i, (di + cdl <= i < length dz)%nat -> k < fst (rnth dz i).
  Proof.
    intros i Hi. destruct Hd as [H1 [H2 H3]]. destruct ge_k as [_ A].
    pose proof (A (di + cdl)%nat ltac:(lia)) as A1.
    destruct H3 as [E | N]; [lia |]. pose proof (sorted_fst dz Sd (di + cdl) i ltac:(lia)). lia.
  Qed.

  Lemma before_t : forall i, (i < ti)%nat -> fst (rnth tz i) < k.
  Proof. intros i Hi. destruct KI as [_ [_ [Pt _]]]. apply done_lt, Pt, Hi. Qed.

  Lemma before_d : forall i, (i < di)%nat -> fst (rnth dz i) < k.
  Proof. intros i Hi. destruct KI as [_ [_ [_ [Pd _]]]]. apply done_lt, Pd, Hi. Qed.

  Lemma key_T : forall z, In (prow k z) (map pz tz) <-> In z (nodes tz ti ct).
  Proof.
    intros z. rewrite in_pz', in_rows. split.
    - intros [i [Hi E]]. destruct (Nat.lt_ge_cases i ti) as [L|L].
      + pose proof (before_t i L). rewrite E in H. cbn in H. lia.
      + destruct (Nat.lt_ge_cases i (ti + ct)) as [L2|L2].
        * replace z with (snd (rnth tz i)) by (rewrite E; reflexivity). apply in_nodes; lia.
        * pose proof (after_t i ltac:(lia)). rewrite E in H. cbn in H. lia.
    - intros H. apply nodes_in in H as [j [Hj [Hl E]]]. exists j. split; [exact Hl |].
      destruct Ht as [_ [H2 _]]. rewrite <- E. specialize (H2 j Hj).
      destruct (rnth tz j) as [a b]. cbn in *. subst. reflexivity.
  Qed.

  Lemma key_D : forall y, In (prow k y) (map pz dz) <-> In y (nodes dz di cdl).
  Proof.
    intros y. rewrite in_pz', in_rows. split.
    - intros [i [Hi E]]. destruct (Nat.lt_ge_cases i di) as [L|L].
      + pose proof (before_d i L). rewrite E in H. cbn in H. lia.
      + destruct (Nat.lt_ge_cases i (di + cdl)) as [L2|L2].
        * replace y with (snd (rnth dz i)) by (rewrite E; reflexivity). apply in_nodes; lia.
        * pose proof (after_d i ltac:(lia)). rewrite E in H. cbn in H. lia.
    - intros H. apply nodes_in in H as [j [Hj [Hl E]]]. exists j. split; [exact Hl |].
      destruct Hd as [_ [H2 _]]. rewrite <- E. specialize (H2 j Hj).
      destruct (rnth dz j) as [a b]. cbn in *. subst. reflexivity.
  Qed.

  Lemma progress : (0 < ct + cdl)%nat.
  Proof.
    destruct k_head as [_ [_ [[H E] | [H E]]]].
    - destruct Ht as [_ [_ [X | X]]]; destruct ct; try lia. rewrite Nat.add_0_r in X. exfalso. apply X. symmetry. exact E.
    - destruct Hd as [_ [_ [X | X]]]; destruct cdl; try lia. rewrite Nat.add_0_r in X. exfalso. apply X. symmetry. exact E.
  Qed.

  (** A key above [k] that is done after this one has no rows. *)
  Lemma no_rows : forall a, k < a -> done (ti + ct) (di + cdl) a ->
    (forall b, ~ In (a, b) tz) /\ (forall y, ~ In (a, y) dz).
  Proof.
    intros a Ha [Dt Dd]. split.
    - intros b H. apply in_rows in H as [i [Hi E]].
      destruct (Nat.lt_ge_cases i (ti + ct)) as [L|L].
      + destruct (Nat.lt_ge_cases i ti) as [L1|L1]; [pose proof (before_t i L1) | destruct Ht as [_ [H2 _]]; pose proof (H2 i ltac:(lia))];
          rewrite E in *; cbn in *; lia.
      + specialize (Dt i ltac:(lia)). rewrite E in Dt. cbn in Dt. lia.
    - intros y H. apply in_rows in H as [i [Hi E]].
      destruct (Nat.lt_ge_cases i (di + cdl)) as [L|L].
      + destruct (Nat.lt_ge_cases i di) as [L1|L1]; [pose proof (before_d i L1) | destruct Hd as [_ [H2 _]]; pose proof (H2 i ltac:(lia))];
          rewrite E in *; cbn in *; lia.
      + specialize (Dd i ltac:(lia)). rewrite E in Dd. cbn in Dd. lia.
  Qed.

  Variables (W : list Z) (lv : nat) (bl : list (Z * Z)).
  Hypothesis HW : forall z, In z W <-> cr k z.
  Hypothesis DW : forall z, In z W -> exists d, (d <= lv)%nat /\ cd k d z.
  Hypothesis Sb : StronglySorted plt bl.
  Hypothesis Ib : forall a b, In (a, b) bl <-> a = k /\ In b (nodes tz ti ct ++ W).

  Lemma key_step : KINV (ti + ct) (di + cdl) (out ++ bl) (Nat.max mlv lv).
  Proof.
    destruct KI as [Hti [Hdi [Pt [Pd [So [Io Do]]]]]].
    destruct Ht as [Ht1 [Ht2 Ht3]]. destruct Hd as [Hd1 [Hd2 Hd3]].
    assert (DN : forall a, done ti di a -> done (ti + ct) (di + cdl) a).
    { intros a [A B]. split; intros i Hi; [apply A | apply B]; lia. }
    assert (Dk : done (ti + ct) (di + cdl) k) by (split; [apply after_t | apply after_d]).
    split; [lia |]. split; [lia |]. split.
    { intros i Hi. destruct (Nat.lt_ge_cases i ti) as [L|L]; [apply DN, Pt, L |]. rewrite Ht2 by lia. exact Dk. }
    split.
    { intros i Hi. destruct (Nat.lt_ge_cases i di) as [L|L]; [apply DN, Pd, L |]. rewrite Hd2 by lia. exact Dk. }
    split.
    { apply ss_app; [exact So | exact Sb |]. intros [a b] [a' b'] Hx Hy.
      apply Io in Hx as [Dx _]. apply Ib in Hy as [-> _]. apply done_lt in Dx. unfold plt. cbn. lia. }
    split.
    - intros a b. rewrite in_app_iff. split.
      + intros [H | H].
        * apply Io in H as [D X]. split; [apply DN, D | exact X].
        * apply Ib in H as [-> X]. split; [exact Dk |]. apply in_app_or in X as [X | X].
          -- left. apply in_pz', key_T, X.
          -- right. apply HW, X.
      + intros [D X]. destruct (Z.lt_trichotomy a k) as [L | [-> | L]].
        * left. apply Io. split; [apply lt_done, L | exact X].
        * right. apply Ib. split; [reflexivity |]. apply in_or_app. destruct X as [X | X].
          -- left. apply key_T, in_pz', X.
          -- right. apply HW, X.
        * exfalso. destruct (no_rows a L D) as [Nt Nd]. destruct X as [X | X]; [exact (Nt b X) |].
          apply creach_del in X as [y Hy]. apply in_pz' in Hy. exact (Nd y Hy).
    - intros a b D C. destruct (Z.lt_trichotomy a k) as [L | [-> | L]].
      + destruct (Do a b (lt_done a L) C) as [d [Hd' Cd]]. exists d. split; [lia | exact Cd].
      + destruct (DW b (proj2 (HW b) C)) as [d [Hd' Cd]]. exists d. split; [lia | exact Cd].
      + exfalso. destruct (no_rows a L D) as [_ Nd]. apply creach_del in C as [y Hy]. apply in_pz' in Hy. exact (Nd y Hy).
  Qed.
End Keys.

Lemma kinv_end : forall tz dz ez out mlv, KINV tz dz ez (length tz) (length dz) out mlv ->
  StronglySorted plt out /\
  (forall a b, In (a, b) out <-> In (a, b) tz \/ creach (map pz ez) (map pz tz) (map pz dz) a b) /\
  (forall a b, creach (map pz ez) (map pz tz) (map pz dz) a b -> exists d, (d <= mlv)%nat /\
     cdepth (map pz ez) (map pz tz) (map pz dz) a d b).
Proof.
  intros tz dz ez out mlv [_ [_ [_ [_ [So [Io Do]]]]]].
  assert (D : forall a, done tz dz (length tz) (length dz) a) by (intros a; split; intros i Hi; lia).
  split; [exact So |]. split; [intros a b; rewrite Io; split; [intros [_ X]; exact X | intros X; split; [apply D | exact X]] |].
  intros a b C. apply Do; [apply D | exact C].
Qed.

Print Assumptions key_step.
