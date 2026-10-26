(** * CostTick: a whole tick, paid for step by step.

    [tick_b] computes exactly [Rules.tick] ([tick_b_le]): each round of a
    stratum derives every rule's facts ([CostRule.gcover_b]) and adds them by
    insertion ([CostEval.ins_all_b]), which is what [apply_all] does
    ([ins_all_apply_all]); a stratum runs rounds until nothing changes, as
    [saturate_ref] does. Its cost has a bound computed from the program and
    the number, width and size of the inputs and state ([tick_cost]),
    because every database a stratum goes through stays inside the countable
    universe of [Counts.v], whose values [TickBound.v] bounds. *)

From Stdlib Require Import ZArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Counts Cost Bound TickBound
  CostEval CostBody CostRule.
Import ListNotations.
Set Default Timeout 120.

(** ** One rule, all rules *)

Definition gcover_b (B : db) (r : rule) (b : nat) : res db :=
  match ragg r with None => gplain_b B r b | Some e => gagg_b B r e b end.

Definition rule_cost (r : rule) : option bexp :=
  match ragg r with None => plain_cost r | Some e => agg_cost r e end.

Lemma gcover_b_le : forall r c B sg, rule_cost r = Some c -> dsize B <= sg 0 -> length B <= sg 1 ->
  costs_le (gcover_b B r) (Some (gcover B r)) (beval sg c).
Proof.
  intros r c B sg Hc Hd Hl. unfold rule_cost, gcover_b, gcover in *.
  destruct (ragg r) as [e|]; [apply gagg_b_le | apply gplain_b_le]; assumption.
Qed.

Lemma gcover_iff : forall B r f, In f (gcover B r) <-> In f (apply_rule B r).
Proof.
  intros B r f. split; [| apply gcover_incl].
  unfold gcover, apply_rule. destruct (ragg r) as [e|].
  - rewrite gagg_eq. intros Hf. apply in_flat_map in Hf as [k [Hk [<- | []]]].
    apply in_apply_agg. exists k. split.
    + apply in_map_iff in Hk as [kv [<- Hkv]]. apply in_map. apply gpairs_iff. exact Hkv.
    + rewrite group_gpairs. reflexivity.
  - intros Hf. unfold gplain in Hf. apply in_flat_map in Hf as [E [HE Hf]].
    unfold apply_plain. apply in_flat_map. exists E. split; [apply sols_iff; exact HE | exact Hf].
Qed.

Definition rules_b (rs : list rule) (d : db) (b : nat) : res db := fm_b (fun r b => gcover_b d r b) rs b.

Fixpoint rules_cost (rs : list rule) : option (list bexp) :=
  match rs with
  | [] => Some []
  | r :: rs' => match rule_cost r, rules_cost rs' with Some c, Some cs => Some (c :: cs) | _, _ => None end
  end.

(** All a stratum's rules: their costs, and the facts they derive. *)
Definition rsum (sg : nat -> nat) (cs : list bexp) : nat := list_sum (map (beval sg) cs).

Lemma rules_b_le : forall rs cs d sg, rules_cost rs = Some cs -> dsize d <= sg 0 -> length d <= sg 1 ->
  costs_le (rules_b rs d) (Some (flat_map (gcover d) rs)) (rsum sg cs + ncount rs (sg 1)).
Proof.
  induction rs as [|r rs IH]; intros cs d sg Hc Hd Hl; simpl in Hc.
  - inversion Hc; subst. unfold rules_b. cbn [fm_b]. eapply le_weaken; [bstep | lia].
  - destruct (rule_cost r) as [c|] eqn:Hr; [| discriminate].
    destruct (rules_cost rs) as [cs'|] eqn:Hrs; [| discriminate]. inversion Hc; subst cs.
    pose proof (gcover_b_le r c d sg Hr Hd Hl) as H1.
    specialize (IH cs' d sg eq_refl Hd Hl).
    unfold rules_b in *. cbn [fm_b flat_map].
    eapply le_weaken; [eapply rbind_some_le; [exact H1 |]; eapply rbind_some_le; [exact IH |]; bstep; bstep |].
    unfold rsum, ncount. simpl.
    pose proof (gcover_length d r). pose proof (Nat.pow_le_mono_l _ _ (npos (body r)) Hl). lia.
Qed.

Lemma rules_iff : forall rs d f, In f (flat_map (gcover d) rs) <-> In f (flat_map (apply_rule d) rs).
Proof.
  intros. rewrite !in_flat_map. split; intros [r [Hr Hf]]; exists r; split; auto; apply gcover_iff; auto.
Qed.

(** ** A round *)

Definition round_b (rs : list rule) (d : db) (b : nat) : res (db * bool) :=
  rbind (rules_b rs d b) (fun X b =>
  rbind (ins_all_b X d b) (fun d' b =>
    spend (length d' + length d) b (fun b => ROk (d', negb (Nat.eqb (length d') (length d))) b))).

(** The largest fact, for comparisons: a relation name of at most [L] bytes
    and at most [A] values of at most [S] each. *)
Definition fbound (L A sz : nat) : nat := L + (1 + A * (1 + sz)).

Lemma fsize_le : forall f L A sz, String.length (fst f) <= L -> length (snd f) <= A ->
  (forall v, In v (snd f) -> vsize v <= sz) -> fsize f <= fbound L A sz.
Proof.
  intros [fr fvs] L A sz HL HA HS. unfold fsize, fbound. cbn [fst snd] in *.
  pose proof (lsize_bound fvs sz HS).
  assert (length fvs * sz <= A * sz) by (apply Nat.mul_le_mono_r; exact HA). lia.
Qed.

Definition round_cost (rs : list rule) (cs : list bexp) (L A sz N : nat) : nat :=
  rsum (sg2 sz N) cs + ncount rs N +
  ncount rs N * (1 + (ncount rs N + N) * (1 + fbound L A sz)) + (ncount rs N + N + N).

(** The longest relation name among a list of facts. *)
Definition nmax (d : db) : nat := fold_right (fun f m => Nat.max (String.length (fst f)) m) 0 d.

Lemma nmax_in : forall d f, In f d -> String.length (fst f) <= nmax d.
Proof.
  induction d as [|g d IH]; simpl; intros f H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH f H). lia.
Qed.

Lemma nmax_le : forall d k, (forall f, In f d -> String.length (fst f) <= k) -> nmax d <= k.
Proof.
  induction d as [|g d IH]; simpl; intros k H; [lia |].
  pose proof (H g (or_introl eq_refl)). pose proof (IH k (fun f Hf => H f (or_intror Hf))). lia.
Qed.

(** The longest head relation name of a list of rules. *)
Definition hname (rs : list rule) : nat := fold_right (fun r m => Nat.max (String.length (head r)) m) 0 rs.

Lemma hname_in : forall rs r, In r rs -> String.length (head r) <= hname rs.
Proof.
  induction rs as [|a rs IH]; simpl; intros r H; [contradiction |].
  destruct H as [<- | H]; [lia |]. specialize (IH r H). lia.
Qed.

Lemma gcover_head : forall B r f, In f (gcover B r) -> fst f = head r.
Proof. intros B r f Hf. apply gcover_iff in Hf. eapply apply_rule_head; eauto. Qed.

Lemma round_b_le : forall rs cs d Sz N L A,
  rules_cost rs = Some cs -> StronglySorted flt d ->
  dsize d <= Sz -> length d <= N -> nmax d <= L -> amax d <= A ->
  hname rs <= L -> hmax rs <= A ->
  (forall f v, In f (flat_map (gcover d) rs) -> In v (snd f) -> vsize v <= Sz) ->
  costs_le (round_b rs d) (Some (apply_all d rs d)) (round_cost rs cs L A Sz N).
Proof.
  intros rs cs d Sz N L A Hc Hs Hd Hl HL HA HhL HhA HX.
  set (sg := sg2 Sz N).
  assert (E0 : sg 0 = Sz) by reflexivity. assert (E1 : sg 1 = N) by reflexivity.
  rewrite <- E0 in Hd, HX. rewrite <- E1 in Hl.
  set (X := flat_map (gcover d) rs).
  rewrite (ins_all_apply_all X d rs d Hs (rules_iff rs d)).
  pose proof (rules_b_le rs cs d sg Hc Hd Hl) as Hr.
  assert (LX : length X <= ncount rs (sg 1)).
  { unfold X, ncount. rewrite length_flat_map. apply list_sum_map_le. intros r _.
    eapply Nat.le_trans; [apply gcover_length | apply Nat.pow_le_mono_l; exact Hl]. }
  assert (FX : forall f, In f X -> fsize f <= fbound L A (sg 0)).
  { intros [fr fvs] Hf. apply fsize_le; cbn [fst snd].
    - unfold X in Hf. apply in_flat_map in Hf as [r [Hr' Hf]].
      pose proof (gcover_head _ _ _ Hf) as Eh. cbn [fst] in Eh. rewrite Eh.
      pose proof (hname_in rs r Hr'). lia.
    - unfold X in Hf. apply in_flat_map in Hf as [r [Hr' Hf]].
      pose proof (hmax_in rs r Hr') as Hh. unfold harity in Hh.
      unfold gcover in Hf. destruct (ragg r) as [e|].
      + unfold gagg in Hf. apply in_map_iff in Hf as [k [Ek Hk]]. injection Ek as _ Efv. rewrite <- Efv.
        unfold gkeys in Hk. apply in_flat_map in Hk as [E [_ Hk]].
        destruct (eval_exprs E (head_args r)) as [k'|] eqn:He, (eval E e); try contradiction.
        destruct Hk as [<- | []]. apply eval_exprs_length in He. rewrite length_app. simpl. lia.
      + unfold gplain in Hf. apply in_flat_map in Hf as [E [_ Hf]].
        destruct (eval_exprs E (head_args r)) as [vs|] eqn:He; [| contradiction].
        destruct Hf as [Hf | []]. injection Hf as _ Efv. rewrite <- Efv. apply eval_exprs_length in He. lia.
    - intros v Hv. apply (HX (fr, fvs) v Hf Hv). }
  pose proof (ins_all_b_le X d (length X + length d) (fbound L A (sg 0)) ltac:(lia) FX) as Hi.
  unfold round_b.
  eapply le_weaken; [eapply rbind_some_le; [exact Hr |]; eapply rbind_some_le; [exact Hi |]; bstep; bstep |].
  pose proof (ins_all_length X d).
  assert (length X * (1 + (length X + length d) * (1 + fbound L A (sg 0))) <=
          ncount rs (sg 1) * (1 + (ncount rs (sg 1) + sg 1) * (1 + fbound L A (sg 0)))).
  { apply Nat.mul_le_mono; [exact LX |]. apply Nat.add_le_mono_l. apply Nat.mul_le_mono_r. lia. }
  unfold round_cost. fold sg. rewrite E0, E1 in *. lia.
Qed.
