(** * CostEval: the evaluator's primitives, paid for step by step.

    The building blocks of an evaluator whose cost is part of its definition,
    in the style of [Expr.eval_b]: comparing values and facts, inserting a
    fact into a strictly sorted database, and adding a list of facts. Each
    one computes exactly what its reference does ([vcmp_b_le], [dins_b_le],
    [ins_all_b_le]) at a cost bounded by the sizes involved. *)

From Stdlib Require Import ZArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Cost Bound.
Import ListNotations.

(** ** Comparing values *)

Fixpoint vcmp_b (x y : value) (b : nat) {struct x} : res comparison :=
  spend 1 b (fun b =>
  match x, y with
  | VUnit, VUnit => ROk Eq b
  | VBool p, VBool q => ROk (bool_cmp p q) b
  | VInt p, VInt q => spend (zwords p) b (fun b => ROk (Z.compare p q) b)
  | VStr s, VStr t => spend (String.length s) b (fun b => ROk (str_cmp s t) b)
  | VPair a1 a2, VPair c1 c2 =>
      rbind (vcmp_b a1 c1 b) (fun c b => match c with Eq => vcmp_b a2 c2 b | _ => ROk c b end)
  | VInl a, VInl c => vcmp_b a c b
  | VInr a, VInr c => vcmp_b a c b
  | VNil, VNil => ROk Eq b
  | VCons a1 a2, VCons c1 c2 =>
      rbind (vcmp_b a1 c1 b) (fun c b => match c with Eq => vcmp_b a2 c2 b | _ => ROk c b end)
  | _, _ => ROk (Nat.compare (tag x) (tag y)) b
  end).

Lemma vcmp_b_le : forall x y, costs_le (vcmp_b x y) (Some (value_cmp x y)) (vsize x).
Proof.
  induction x as [| p | p | s | a1 IH1 a2 IH2 | a IH | a IH | | a1 IH1 a2 IH2];
    intros y; destruct y as [| q | q | t | c1 c2 | c | c | | c1 c2];
    cbn [vcmp_b value_cmp];
    try (eapply le_weaken; [bstep; bstep | cbn [vsize]; lia]; fail).
  - eapply le_weaken; [bstep; bstep; bstep | cbn [vsize]; lia].
  - eapply le_weaken; [bstep; bstep; bstep | cbn [vsize]; lia].
  - pose proof (IH1 c1) as H1. destruct (value_cmp a1 c1) eqn:E1; rewrite ?E1 in H1.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | exact (IH2 c2)] | cbn [vsize]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize]; lia].
  - eapply le_weaken; [bstep; exact (IH c) | cbn [vsize]; lia].
  - eapply le_weaken; [bstep; exact (IH c) | cbn [vsize]; lia].
  - pose proof (IH1 c1) as H1. destruct (value_cmp a1 c1) eqn:E1; rewrite ?E1 in H1.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | exact (IH2 c2)] | cbn [vsize]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize]; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | cbn [vsize]; lia].
Qed.

(** ** Comparing facts *)

Fixpoint vals_cmp_b (a c : list value) (b : nat) : res comparison :=
  spend 1 b (fun b =>
  match a, c with
  | [], [] => ROk Eq b
  | [], _ :: _ => ROk Lt b
  | _ :: _, [] => ROk Gt b
  | x :: a', y :: c' => rbind (vcmp_b x y b) (fun r b => match r with Eq => vals_cmp_b a' c' b | _ => ROk r b end)
  end).

Definition lsize (l : list value) : nat := 1 + list_sum (map (fun v => 1 + vsize v) l).

Lemma vals_cmp_b_le : forall a c, costs_le (vals_cmp_b a c) (Some (vals_cmp a c)) (lsize a).
Proof.
  unfold lsize. induction a as [|x a IH]; intros c; destruct c as [|y c]; cbn [vals_cmp_b vals_cmp];
    try (eapply le_weaken; [bstep; bstep | simpl; lia]; fail).
  pose proof (vcmp_b_le x y) as H1. destruct (value_cmp x y) eqn:E1.
  - eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | exact (IH c)] | simpl; lia].
  - eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | simpl; lia].
  - eapply le_weaken; [bstep; eapply rbind_some_le; [exact H1 | bstep] | simpl; lia].
Qed.

Definition fcmp_b (f g : fact) (b : nat) : res comparison :=
  spend (String.length (fst f)) b (fun b =>
    match str_cmp (fst f) (fst g) with Eq => vals_cmp_b (snd f) (snd g) b | c => ROk c b end).

Definition fsize (f : fact) : nat := String.length (fst f) + lsize (snd f).

Lemma fcmp_b_le : forall f g, costs_le (fcmp_b f g) (Some (fact_cmp f g)) (fsize f).
Proof.
  intros f g. unfold fcmp_b, fact_cmp, fsize.
  destruct (str_cmp (fst f) (fst g)).
  - eapply le_weaken; [bstep; exact (vals_cmp_b_le (snd f) (snd g)) | lia].
  - eapply le_weaken; [bstep; bstep | unfold lsize; lia].
  - eapply le_weaken; [bstep; bstep | unfold lsize; lia].
Qed.

(** ** Strictly sorted databases *)

(** Two strictly sorted databases with the same facts are equal. *)
Lemma sorted_uniq : forall l1 l2, StronglySorted flt l1 -> StronglySorted flt l2 ->
  (forall f, In f l1 <-> In f l2) -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 S1 S2 H.
  - destruct l2 as [|y l2]; [reflexivity |]. exfalso. apply (proj2 (H y)). left. reflexivity.
  - destruct l2 as [|y l2]; [exfalso; apply (proj1 (H x)); left; reflexivity |].
    inversion S1 as [|? ? S1' F1]; subst. inversion S2 as [|? ? S2' F2]; subst.
    rewrite Forall_forall in F1, F2.
    assert (Exy : x = y).
    { destruct (proj1 (H x) (or_introl eq_refl)) as [-> | Hx]; [reflexivity |].
      destruct (proj2 (H y) (or_introl eq_refl)) as [-> | Hy]; [reflexivity |].
      pose proof (F2 x Hx). pose proof (F1 y Hy). exfalso. eapply flt_irrefl. eapply flt_trans; eauto. }
    subst. f_equal. apply IH; auto. intros f. split; intros Hf.
    + destruct (proj1 (H f) (or_intror Hf)) as [<- | Hf']; [| exact Hf'].
      exfalso. eapply flt_irrefl. apply (F1 _ Hf).
    + destruct (proj2 (H f) (or_intror Hf)) as [<- | Hf']; [| exact Hf'].
      exfalso. eapply flt_irrefl. apply (F2 _ Hf).
Qed.

Fixpoint dins (f : fact) (d : db) : db :=
  match d with
  | [] => [f]
  | g :: d' => match fact_cmp f g with Lt => f :: d | Eq => d | Gt => g :: dins f d' end
  end.

Fixpoint dins_b (f : fact) (d : db) (b : nat) : res db :=
  match d with
  | [] => spend 1 b (fun b => ROk [f] b)
  | g :: d' =>
      spend 1 b (fun b =>
      rbind (fcmp_b f g b) (fun c b =>
        match c with
        | Lt => ROk (f :: d) b
        | Eq => ROk d b
        | Gt => rbind (dins_b f d' b) (fun r b => ROk (g :: r) b)
        end))
  end.

Lemma dins_b_le : forall f d, costs_le (dins_b f d) (Some (dins f d)) (1 + length d * (1 + fsize f)).
Proof.
  intros f. induction d as [|g d IH]; cbn [dins_b dins].
  - eapply le_weaken; [bstep; bstep | simpl; lia].
  - pose proof (fcmp_b_le f g) as Hc. destruct (fact_cmp f g) eqn:E.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc | bstep] | simpl; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc | bstep] | simpl; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc |]; eapply rbind_some_le; [exact IH | bstep] |].
      simpl. lia.
Qed.

Lemma dins_in : forall f d x, In x (dins f d) <-> x = f \/ In x d.
Proof.
  intros f. induction d as [|g d IH]; intros x; simpl; [firstorder congruence |].
  destruct (fact_cmp f g) eqn:E; simpl.
  - apply fact_cmp_eq in E. subst. firstorder congruence.
  - firstorder congruence.
  - rewrite IH. firstorder congruence.
Qed.

Lemma dins_sorted : forall f d, StronglySorted flt d -> StronglySorted flt (dins f d).
Proof.
  intros f. induction d as [|g d IH]; intros Hs; simpl; [repeat constructor |].
  inversion Hs as [|? ? Hs' F]; subst. rewrite Forall_forall in F.
  destruct (fact_cmp f g) eqn:E.
  - exact Hs.
  - constructor; [exact Hs |]. apply Forall_forall. intros x [<- | Hx]; [exact E |].
    eapply flt_trans; [exact E | apply F; exact Hx].
  - constructor; [apply IH; exact Hs' |]. apply Forall_forall. intros x Hx.
    apply dins_in in Hx as [-> | Hx]; [| apply F; exact Hx].
    unfold flt. rewrite fact_cmp_antisym, E. reflexivity.
Qed.

Lemma dins_length : forall f d, length (dins f d) <= S (length d).
Proof.
  intros f. induction d as [|g d IH]; simpl; [lia |]. destruct (fact_cmp f g); simpl; lia.
Qed.

Definition ins_all (X : db) (d : db) : db := fold_left (fun d f => dins f d) X d.

Fixpoint ins_all_b (X : db) (d : db) (b : nat) : res db :=
  match X with
  | [] => ROk d b
  | f :: X' => rbind (dins_b f d b) (fun d' b => ins_all_b X' d' b)
  end.

Lemma ins_all_cons : forall f X d, ins_all (f :: X) d = ins_all X (dins f d).
Proof. reflexivity. Qed.

Lemma ins_all_in : forall X d x, In x (ins_all X d) <-> In x X \/ In x d.
Proof.
  induction X as [|f X IH]; intros d x; simpl; [tauto |].
  rewrite IH, dins_in. firstorder congruence.
Qed.

Lemma ins_all_sorted : forall X d, StronglySorted flt d -> StronglySorted flt (ins_all X d).
Proof. induction X as [|f X IH]; intros d Hs; simpl; [exact Hs | apply IH, dins_sorted, Hs]. Qed.

Lemma ins_all_length : forall X d, length (ins_all X d) <= length X + length d.
Proof.
  induction X as [|f X IH]; intros d; simpl; [lia |].
  pose proof (IH (dins f d)). pose proof (dins_length f d). lia.
Qed.

(** Adding [X] costs, per fact, a walk over a database of at most [n] facts. *)
Lemma ins_all_b_le : forall X d n k, length X + length d <= n -> (forall f, In f X -> fsize f <= k) ->
  costs_le (ins_all_b X d) (Some (ins_all X d)) (length X * (1 + n * (1 + k))).
Proof.
  induction X as [|f X IH]; intros d n k Hn Hk; cbn [ins_all_b]; simpl in *.
  - eapply le_weaken; [bstep | lia].
  - pose proof (dins_b_le f d) as H1.
    pose proof (dins_length f d).
    pose proof (Hk f (or_introl eq_refl)).
    specialize (IH (dins f d) n k ltac:(lia) (fun g Hg => Hk g (or_intror Hg))).
    eapply le_weaken; [eapply rbind_some_le; [exact H1 | exact IH] |].
    assert (length d * (1 + fsize f) <= n * (1 + k)) by (apply Nat.mul_le_mono; lia).
    nia.
Qed.

(** What [apply_all] does to a strictly sorted database, as an insertion:
    the same database, and it changed exactly when it grew. *)
Lemma ins_all_apply_all : forall X src rs d, StronglySorted flt d ->
  (forall f, In f X <-> In f (flat_map (apply_rule src) rs)) ->
  apply_all src rs d = (ins_all X d, negb (Nat.eqb (length (ins_all X d)) (length d))).
Proof.
  intros X src rs d Hs HX.
  destruct (apply_all_spec src rs d) as [Hall [Hno [Hsort [Hle Hlt]]]].
  assert (E : fst (apply_all src rs d) = ins_all X d).
  { apply sorted_uniq; [apply Hsort, Hs | apply ins_all_sorted, Hs |].
    intros f. rewrite Hall, ins_all_in, HX. tauto. }
  destruct (apply_all src rs d) as [d' ch] eqn:Ea. simpl in *. subst d'. f_equal.
  destruct ch.
  - specialize (Hlt eq_refl). symmetry. apply negb_true_iff. apply Nat.eqb_neq. lia.
  - specialize (Hno eq_refl).
    assert (Ed : ins_all X d = d).
    { apply sorted_uniq; [apply ins_all_sorted, Hs | exact Hs |].
      intros f. rewrite ins_all_in, HX. split; [intros [Hf | Hf]; auto | auto]. }
    rewrite Ed, Nat.eqb_refl. reflexivity.
Qed.
