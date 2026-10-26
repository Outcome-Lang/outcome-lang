(** * Cost: evaluation within a budget computes exactly what [eval] does.

    [Expr.eval_b E e b] pays for each step of an evaluation from the budget [b]
    before taking it, and gives up ([ROver]) when a step costs more than is
    left. The runtime evaluates every expression this way, so that a tick's
    work and allocation can be bounded.

    Main result, [eval_b_cost]: every evaluation has one fixed cost [c]. With
    a budget [b >= c], [eval_b] gives [eval]'s answer (stuck exactly when
    [eval] gives [None]) and leaves [b - c]; with a smaller budget it gives up.
    So a budget can only stop an evaluation, never change its answer
    ([eval_b_ok], [eval_b_stuck]), and enough budget always lets it finish
    ([eval_b_enough]). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Expr.
Import ListNotations.

(** ** Computations with a fixed cost

    [costs f o c]: the budgeted computation [f] has answer [o] and cost [c]. *)

Definition run {A} (o : option A) (c b : nat) : res A :=
  if Nat.leb c b then match o with Some a => ROk a (b - c) | None => RStuck (b - c) end else ROver.

Definition costs {A} (f : nat -> res A) (o : option A) (c : nat) : Prop :=
  forall b, f b = run o c b.

Lemma ok_costs : forall A (a : A), costs (fun b => ROk a b) (Some a) 0.
Proof. intros A a b. unfold run. simpl. f_equal. lia. Qed.

Lemma stuck_costs : forall A, costs (fun b => @RStuck A b) None 0.
Proof. intros A b. unfold run. simpl. f_equal. lia. Qed.

Lemma spend_costs : forall A c' (k : nat -> res A) o c,
  costs k o c -> costs (fun b => spend c' b k) o (c' + c).
Proof.
  intros A c' k o c Hk b. unfold spend, run.
  destruct (Nat.leb c' b) eqn:H1.
  - apply Nat.leb_le in H1. rewrite Hk. unfold run.
    destruct (Nat.leb c (b - c')) eqn:H2.
    + apply Nat.leb_le in H2.
      replace (Nat.leb (c' + c) b) with true by (symmetry; apply Nat.leb_le; lia).
      destruct o; f_equal; lia.
    + apply Nat.leb_gt in H2.
      replace (Nat.leb (c' + c) b) with false by (symmetry; apply Nat.leb_gt; lia).
      reflexivity.
  - apply Nat.leb_gt in H1.
    replace (Nat.leb (c' + c) b) with false by (symmetry; apply Nat.leb_gt; lia).
    reflexivity.
Qed.

(** After an answer [a] of cost [c1], [rbind] behaves as [spend c1]. *)
Lemma rbind_some_costs : forall A B (f : nat -> res A) (k : A -> nat -> res B) a c1 r c2,
  costs f (Some a) c1 -> costs (k a) r c2 -> costs (fun b => rbind (f b) k) r (c1 + c2).
Proof.
  intros A B f k a c1 r c2 Hf Hk.
  assert (E : forall b, rbind (f b) k = spend c1 b (k a)).
  { intro b. rewrite Hf. unfold run, spend. destruct (Nat.leb c1 b); reflexivity. }
  intro b. rewrite E. apply spend_costs. exact Hk.
Qed.

Lemma rbind_none_costs : forall A B (f : nat -> res A) (k : A -> nat -> res B) c1,
  costs f None c1 -> costs (fun b => rbind (f b) k) None c1.
Proof.
  intros A B f k c1 Hf b. rewrite Hf. unfold run. destruct (Nat.leb c1 b); reflexivity.
Qed.

(** Rewriting the computation pointwise. *)
Lemma costs_ext : forall A (f g : nat -> res A) o c,
  (forall b, g b = f b) -> costs f o c -> costs g o c.
Proof. intros A f g o c Hgf Hf b. rewrite Hgf. apply Hf. Qed.

(** The tactic for the steps of [eval_b] and friends: pay, then chain. *)
Ltac step :=
  first [ eapply spend_costs
        | apply ok_costs
        | apply stuck_costs ].

(** ** Equality *)

Lemma value_eqb_refl : forall v, value_eqb v v = true.
Proof. intro v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Lemma value_eqb_iff : forall x y, value_eqb x y = true <-> x = y.
Proof.
  intros x y. split; [apply value_eqb_eq | intros ->; apply value_eqb_refl].
Qed.

Lemma value_eqb_false : forall x y, x <> y -> value_eqb x y = false.
Proof.
  intros x y H. destruct (value_eqb x y) eqn:E; auto.
  apply value_eqb_eq in E. contradiction.
Qed.

Lemma value_eqb_two : forall (C : value -> value -> value) a1 a2 c1 c2,
  (forall x y z w, C x y = C z w -> x = z /\ y = w) ->
  value_eqb (C a1 a2) (C c1 c2) = value_eqb a1 c1 && value_eqb a2 c2.
Proof.
  intros C a1 a2 c1 c2 Hinj.
  apply Bool.eq_true_iff_eq. rewrite andb_true_iff, !value_eqb_iff.
  split.
  - intro H. apply Hinj in H. destruct H. auto.
  - intros [-> ->]. reflexivity.
Qed.

Lemma value_eqb_one : forall (C : value -> value) a c,
  (forall x z, C x = C z -> x = z) ->
  value_eqb (C a) (C c) = value_eqb a c.
Proof.
  intros C a c Hinj.
  apply Bool.eq_true_iff_eq. rewrite !value_eqb_iff.
  split; [apply Hinj | intros ->; reflexivity].
Qed.

Lemma veq_b_costs : forall x y, exists c, costs (veq_b x y) (Some (value_eqb x y)) c.
Proof.
  induction x as [| p | p | s | a1 IH1 a2 IH2 | a IH | a IH | | a1 IH1 a2 IH2];
    intros y; destruct y as [| q | q | t | c1 c2 | c | c | | c1 c2];
    cbn [veq_b];
    (* different constructors: not equal *)
    try (eexists; step; rewrite value_eqb_false by discriminate; step; fail).
  - rewrite value_eqb_refl. eexists. step. step.
  - replace (value_eqb (VBool p) (VBool q)) with (Bool.eqb p q).
    + eexists. step. step.
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Bool.eqb_true_iff.
      split; congruence.
  - replace (value_eqb (VInt p) (VInt q)) with (Z.eqb p q).
    + eexists. step. step. step.
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Z.eqb_eq.
      split; congruence.
  - replace (value_eqb (VStr s) (VStr t)) with (String.eqb s t).
    + eexists. step. step. step.
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, String.eqb_eq.
      split; congruence.
  - rewrite (value_eqb_two VPair) by (intros ? ? ? ? H; inversion H; auto).
    destruct (IH1 c1) as [k1 H1].
    destruct (value_eqb a1 c1) eqn:E1; try rewrite E1 in H1.
    + destruct (IH2 c2) as [k2 H2].
      eexists. step. eapply rbind_some_costs; [exact H1 |]. exact H2.
    + eexists. step. eapply rbind_some_costs; [exact H1 |]. step.
  - rewrite (value_eqb_one VInl) by (intros ? ? H; inversion H; auto).
    destruct (IH c) as [k H]. eexists. step. exact H.
  - rewrite (value_eqb_one VInr) by (intros ? ? H; inversion H; auto).
    destruct (IH c) as [k H]. eexists. step. exact H.
  - rewrite value_eqb_refl. eexists. step. step.
  - rewrite (value_eqb_two VCons) by (intros ? ? ? ? H; inversion H; auto).
    destruct (IH1 c1) as [k1 H1].
    destruct (value_eqb a1 c1) eqn:E1; try rewrite E1 in H1.
    + destruct (IH2 c2) as [k2 H2].
      eexists. step. eapply rbind_some_costs; [exact H1 |]. exact H2.
    + eexists. step. eapply rbind_some_costs; [exact H1 |]. step.
Qed.

(** ** Operators *)

Lemma strs_of_b_costs : forall v, exists c, costs (strs_of_b v) (strs_of v) c.
Proof.
  induction v as [| | | | | | | | h IHh t IHt]; cbn [strs_of_b strs_of];
    try (eexists; step; step; fail).
  destruct h; cbn [strs_of_b strs_of]; try (eexists; step; step; fail).
  destruct IHt as [k Ht].
  destruct (strs_of t) as [l|] eqn:Et; try rewrite Et in Ht.
  - eexists. step. step. eapply rbind_some_costs; [exact Ht |]. step.
  - eexists. step. step. apply rbind_none_costs. exact Ht.
Qed.

Lemma unop_b_costs : forall o v, exists c, costs (unop_b o v) (eval_unop o v) c.
Proof.
  intros o v. destruct o.
  6: { (* join *)
    destruct (strs_of_b_costs v) as [k Hk]. unfold unop_b, eval_unop.
    cbv beta iota. destruct (strs_of v) as [l|] eqn:E; try rewrite E in Hk.
    - eexists. eapply rbind_some_costs; [exact Hk |]. step.
    - eexists. apply rbind_none_costs. exact Hk. }
  all: destruct v; unfold unop_b, eval_unop; cbv beta iota; eexists; repeat step.
Qed.

Lemma binop_b_costs : forall o x y, exists c, costs (binop_b o x y) (eval_binop o x y) c.
Proof.
  intros o x y. destruct o.
  8: { (* equality *)
    destruct (veq_b_costs x y) as [k Hk]. unfold binop_b, eval_binop. cbv beta iota.
    eexists. eapply rbind_some_costs; [exact Hk |]. step. }
  all: destruct x, y; unfold binop_b, eval_binop; cbv beta iota; eexists; repeat step.
Qed.

(** ** Folds *)

Fixpoint fold_o (evo : value -> value -> option value) (vi v : value) : option value :=
  match v with
  | VNil => Some vi
  | VCons h t => match fold_o evo vi t with Some va => evo h va | None => None end
  | _ => None
  end.

Lemma fold_b_costs : forall ev evo vi,
  (forall h va, exists c, costs (ev h va) (evo h va) c) ->
  forall vl, exists c, costs (fold_b ev vi vl) (fold_o evo vi vl) c.
Proof.
  intros ev evo vi Hev.
  induction vl as [| | | | | | | | h _ t IHt]; cbn [fold_b fold_o];
    try (eexists; step; step; fail).
  destruct IHt as [k Ht].
  destruct (fold_o evo vi t) as [va|] eqn:Et; try rewrite Et in Ht.
  - destruct (Hev h va) as [k2 H2].
    eexists. step. eapply rbind_some_costs; [exact Ht |]. exact H2.
  - eexists. step. apply rbind_none_costs. exact Ht.
Qed.

Lemma eval_fold_eq : forall E l i x acc body,
  eval E (EFold l i x acc body) =
  match eval E l, eval E i with
  | Some vl, Some vi => fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi vl
  | _, _ => None
  end.
Proof.
  intros. simpl. destruct (eval E l) as [vl|]; destruct (eval E i) as [vi|]; try reflexivity.
  induction vl; simpl; try reflexivity. rewrite IHvl2. reflexivity.
Qed.

(** ** Expressions *)

Theorem eval_b_costs : forall e E, exists c, costs (eval_b E e) (eval E e) c.
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros E.
  - (* EVar *)
    cbn [eval_b eval]. destruct (lookup E x); eexists; step; step.
  - (* EConst *)
    cbn [eval_b eval]. eexists; step; step.
  - (* EUn *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + destruct (unop_b_costs o va) as [ko Ho].
      eexists. step. eapply rbind_some_costs; [exact Ha |]. exact Ho.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EBin *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha]. destruct (IHd E) as [kd Hd].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + destruct (eval E d) as [vd|] eqn:Ed; try rewrite Ed in Hd.
      * destruct (binop_b_costs o va vd) as [ko Ho].
        eexists. step. eapply rbind_some_costs; [exact Ha |].
        eapply rbind_some_costs; [exact Hd |]. exact Ho.
      * eexists. step. eapply rbind_some_costs; [exact Ha |].
        apply rbind_none_costs. exact Hd.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EPair *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha]. destruct (IHd E) as [kd Hd].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + destruct (eval E d) as [vd|] eqn:Ed; try rewrite Ed in Hd.
      * eexists. step. eapply rbind_some_costs; [exact Ha |].
        eapply rbind_some_costs; [exact Hd |]. step.
      * eexists. step. eapply rbind_some_costs; [exact Ha |].
        apply rbind_none_costs. exact Hd.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EFst *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + eexists. step. eapply rbind_some_costs; [exact Ha |].
      destruct va; step.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* ESnd *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + eexists. step. eapply rbind_some_costs; [exact Ha |].
      destruct va; step.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EInl *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + eexists. step. eapply rbind_some_costs; [exact Ha |]. step.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EInr *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + eexists. step. eapply rbind_some_costs; [exact Ha |]. step.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* ECase *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + destruct va as [| | | | | w | w | |];
        try (eexists; step; eapply rbind_some_costs; [exact Ha |]; step; fail).
      * destruct (IHl ((x, w) :: E)) as [kl Hl].
        eexists. step. eapply rbind_some_costs; [exact Ha |]. exact Hl.
      * destruct (IHr ((y, w) :: E)) as [kr Hr].
        eexists. step. eapply rbind_some_costs; [exact Ha |]. exact Hr.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* EIf *)
    cbn [eval_b eval]. destruct (IHc E) as [kc Hc].
    destruct (eval E c) as [vc|] eqn:Ec; try rewrite Ec in Hc.
    + destruct vc as [| [|] | | | | | | |];
        try (eexists; step; eapply rbind_some_costs; [exact Hc |]; step; fail).
      * destruct (IHa E) as [ka Ha].
        eexists. step. eapply rbind_some_costs; [exact Hc |]. exact Ha.
      * destruct (IHd E) as [kd Hd].
        eexists. step. eapply rbind_some_costs; [exact Hc |]. exact Hd.
    + eexists. step. apply rbind_none_costs. exact Hc.
  - (* ELet *)
    cbn [eval_b eval]. destruct (IHa E) as [ka Ha].
    destruct (eval E a) as [va|] eqn:Ea; try rewrite Ea in Ha.
    + destruct (IHd ((x, va) :: E)) as [kd Hd].
      eexists. step. eapply rbind_some_costs; [exact Ha |]. exact Hd.
    + eexists. step. apply rbind_none_costs. exact Ha.
  - (* ENil *)
    cbn [eval_b eval]. eexists; step; step.
  - (* ECons *)
    cbn [eval_b eval]. destruct (IHh E) as [kh Hh]. destruct (IHtl E) as [kt Ht].
    destruct (eval E h) as [vh|] eqn:Eh; try rewrite Eh in Hh.
    + destruct (eval E tl) as [vt|] eqn:Et; try rewrite Et in Ht.
      * eexists. step. eapply rbind_some_costs; [exact Hh |].
        eapply rbind_some_costs; [exact Ht |]. step.
      * eexists. step. eapply rbind_some_costs; [exact Hh |].
        apply rbind_none_costs. exact Ht.
    + eexists. step. apply rbind_none_costs. exact Hh.
  - (* EFold *)
    rewrite eval_fold_eq. cbn [eval_b].
    destruct (IHl E) as [kl Hl]. destruct (IHi E) as [ki Hi].
    destruct (eval E l) as [vl|] eqn:El; try rewrite El in Hl.
    + destruct (eval E i) as [vi|] eqn:Ei; try rewrite Ei in Hi.
      * destruct (fold_b_costs (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
                   (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi
                   (fun h va => IHbody ((x, h) :: (acc, va) :: E)) vl) as [kf Hf].
        eexists. step. eapply rbind_some_costs; [exact Hl |].
        eapply rbind_some_costs; [exact Hi |]. exact Hf.
      * eexists. step. eapply rbind_some_costs; [exact Hl |].
        apply rbind_none_costs. exact Hi.
    + eexists. step. apply rbind_none_costs. exact Hl.
Qed.

(** ** Consequences *)

Theorem eval_b_cost : forall E e, exists c, forall b,
  eval_b E e b =
  if Nat.leb c b then match eval E e with Some v => ROk v (b - c) | None => RStuck (b - c) end
  else ROver.
Proof. intros E e. destruct (eval_b_costs e E) as [c H]. exists c. exact H. Qed.

Corollary eval_b_ok : forall E e b v b', eval_b E e b = ROk v b' -> eval E e = Some v /\ b' <= b.
Proof.
  intros E e b v b' H. destruct (eval_b_cost E e) as [c Hc]. rewrite Hc in H.
  destruct (Nat.leb c b) eqn:Hle; [| discriminate].
  destruct (eval E e); inversion H; subst. split; [reflexivity | lia].
Qed.

Corollary eval_b_stuck : forall E e b b', eval_b E e b = RStuck b' -> eval E e = None.
Proof.
  intros E e b b' H. destruct (eval_b_cost E e) as [c Hc]. rewrite Hc in H.
  destruct (Nat.leb c b); [| discriminate].
  destruct (eval E e); [discriminate | reflexivity].
Qed.

Corollary eval_b_enough : forall E e v, eval E e = Some v ->
  exists c, forall b, c <= b -> eval_b E e b = ROk v (b - c).
Proof.
  intros E e v Hv. destruct (eval_b_cost E e) as [c Hc]. exists c. intros b Hb.
  rewrite Hc, Hv. replace (Nat.leb c b) with true by (symmetry; apply Nat.leb_le; exact Hb).
  reflexivity.
Qed.

(** The runtime's [eval]: [eval_b] with the budget left in the tick, raising
    an exception when it gives up. Whenever it returns, it returns [eval]'s
    answer: this is what [Extract.v]'s realization of [eval] relies on. *)
Corollary eval_b_realizes : forall E e b,
  match eval_b E e b with
  | ROk v _ => eval E e = Some v
  | RStuck _ => eval E e = None
  | ROver => True
  end.
Proof.
  intros E e b. destruct (eval_b E e b) eqn:H; auto.
  - apply (eval_b_ok _ _ _ _ _ H).
  - apply (eval_b_stuck _ _ _ _ H).
Qed.

(** The unbudgeted copy is [eval]. *)
Lemma eval_u_eq : forall e E, eval_u E e = eval E e.
Proof.
  induction e; intros E; simpl;
    repeat match goal with
           | H : forall E, eval_u E ?a = eval E ?a |- context [eval_u ?E' ?a] => rewrite (H E')
           end;
    try reflexivity.
  all: match goal with |- context [match eval ?E ?a with _ => _ end] => destruct (eval E a) as [v|] end;
    try reflexivity.
  all: try (destruct v; try reflexivity; auto; destruct b; auto; fail).
Qed.
