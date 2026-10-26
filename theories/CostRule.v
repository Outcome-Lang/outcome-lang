(** * CostRule: what one rule derives, paid for step by step.

    [gcover_b B r] computes exactly [Counts.gcover B r] ([gcover_b_le]): the
    facts a rule derives from [B] (as a list with the same facts as
    [apply_rule B r], [gcover_iff]), from the body's solutions
    ([CostBody.eval_body_b]), the head expressions ([eval_b]), and for an
    aggregate the groups, each put in canonical order by insertion. *)

From Stdlib Require Import ZArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Termination Counts Cost Bound TickBound CostEval CostBody.
Import ListNotations.
Set Default Timeout 60.

(** ** Head expressions *)

Fixpoint eval_exprs_b (E : env) (es : list expr) (b : nat) : res (option (list value)) :=
  match es with
  | [] => ROk (Some []) b
  | e :: es' =>
      rbind (eopt_b E e b) (fun o b =>
      rbind (eval_exprs_b E es' b) (fun os b =>
        ROk (match o, os with Some v, Some vs => Some (v :: vs) | _, _ => None end) b))
  end.

Fixpoint exprs_cost (n : nat) (G : list (string * shape)) (es : list expr) : option bexp :=
  match es with
  | [] => Some (BC 0)
  | e :: es' =>
      match ebound n G e, exprs_cost n G es' with
      | Some (_, c), Some t => Some (BAdd c t)
      | _, _ => None
      end
  end.

Lemma eval_exprs_b_le : forall es n G c E sg, exprs_cost n G es = Some c -> gfresh n G -> envb G E sg ->
  costs_le (eval_exprs_b E es) (Some (eval_exprs E es)) (beval sg c).
Proof.
  induction es as [|e es IH]; simpl; intros n G c E sg Hc HG HE.
  - inversion Hc; subst. eapply le_weaken; [bstep | lia].
  - destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
    destruct (exprs_cost n G es) as [t|] eqn:Ht; [| discriminate]. inversion Hc; subst.
    destruct (ebound_sound e n G s ce He HG E sg HE) as [Ce _].
    pose proof (eopt_b_le E e _ Ce) as Co.
    specialize (IH n G t E sg Ht HG HE).
    eapply le_weaken; [eapply rbind_some_le; [exact Co |]; eapply rbind_some_le; [exact IH | bstep] |].
    cbn [beval]. lia.
Qed.

(** ** Plain rules *)

Definition gplain_b (B : db) (r : rule) (b : nat) : res db :=
  rbind (eval_body_b B (body r) [] b) (fun envs b =>
    fm_b (fun E b => rbind (eval_exprs_b E (head_args r) b) (fun o b =>
            ROk (match o with Some vs => [(head r, vs)] | None => [] end) b)) envs b).

(** A rule's cost, from the sizes of the database: symbols 0 (largest value)
    and 1 (number of facts). *)
Definition plain_cost (r : rule) : option bexp :=
  match lits_cost 2 [] (body r), lits_shapes 2 [] (body r) with
  | Some cb, Some G =>
      match exprs_cost 2 G (head_args r) with
      | Some ch => Some (BAdd cb (BMul (bpow (BV 1) (npos (body r))) (BAdd ch (BC 2))))
      | None => None
      end
  | _, _ => None
  end.

Lemma gplain_b_le : forall r c B sg, plain_cost r = Some c -> dsize B <= sg 0 -> length B <= sg 1 ->
  costs_le (gplain_b B r) (Some (gplain B r)) (beval sg c).
Proof.
  intros r c B sg Hc Hd Hl. unfold plain_cost in Hc.
  destruct (lits_cost 2 [] (body r)) as [cb|] eqn:Hcb; [| discriminate].
  destruct (lits_shapes 2 [] (body r)) as [G|] eqn:HG; [| discriminate].
  destruct (exprs_cost 2 G (head_args r)) as [ch|] eqn:Hch; [| discriminate]. inversion Hc; subst c.
  assert (FG : gfresh 2 G) by (eapply lits_shapes_fresh; [exact HG | lia | intros x p []]).
  pose proof (eval_body_b_le (body r) 2 [] cb B [] sg Hcb ltac:(lia) ltac:(intros x p [])
                ltac:(intros x p Hx; discriminate) ltac:(simpl; lia) Hd Hl) as Hb.
  unfold gplain_b, gplain.
  eapply le_weaken; [eapply rbind_some_le; [exact Hb |]; apply (fm_b_le _ _ _ _ _ (beval sg ch + 1) 1) |].
  - intros E HE. cbv beta.
    assert (EB : envb G E sg).
    { eapply lits_shapes_sound; [exact HG | lia | intros x p [] | intros x p Hx; discriminate | exact Hd | exact HE]. }
    pose proof (eval_exprs_b_le _ _ _ _ _ _ Hch FG EB) as Hh.
    eapply le_weaken; [eapply rbind_some_le; [exact Hh | bstep] | lia].
  - intros E _. destruct (eval_exprs E (head_args r)); simpl; lia.
  - cbn [beval]. rewrite bpow_eval. cbn [beval].
    pose proof (eval_body_length (body r) B []) as L.
    pose proof (Nat.pow_le_mono_l _ _ (npos (body r)) Hl).
    assert (length (eval_body B (body r) []) * (beval sg ch + 1 + 1) <= sg 1 ^ npos (body r) * (beval sg ch + 1 + 1))
      by (apply Nat.mul_le_mono_r; lia).
    lia.
Qed.

(** ** Canonical lists of values, by insertion *)

Fixpoint vins (v : value) (l : list value) : list value :=
  match l with
  | [] => [v]
  | w :: l' => match value_cmp v w with Lt => v :: l | Eq => l | Gt => w :: vins v l' end
  end.

Fixpoint vins_b (v : value) (l : list value) (b : nat) : res (list value) :=
  match l with
  | [] => spend 1 b (fun b => ROk [v] b)
  | w :: l' =>
      spend 1 b (fun b =>
      rbind (vcmp_b v w b) (fun c b =>
        match c with
        | Lt => ROk (v :: l) b
        | Eq => ROk l b
        | Gt => rbind (vins_b v l' b) (fun r b => ROk (w :: r) b)
        end))
  end.

Lemma vins_b_le : forall v l, costs_le (vins_b v l) (Some (vins v l)) (1 + length l * (1 + vsize v)).
Proof.
  intros v. induction l as [|w l IH]; cbn [vins_b vins].
  - eapply le_weaken; [bstep; bstep | simpl; lia].
  - pose proof (vcmp_b_le v w) as Hc. destruct (value_cmp v w) eqn:E.
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc | bstep] | simpl; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc | bstep] | simpl; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hc |]; eapply rbind_some_le; [exact IH | bstep] |].
      simpl. lia.
Qed.

Lemma vins_in : forall v l x, In x (vins v l) <-> x = v \/ In x l.
Proof.
  intros v. induction l as [|w l IH]; intros x; simpl; [firstorder congruence |].
  destruct (value_cmp v w) eqn:E; simpl.
  - apply value_cmp_eq in E. subst. firstorder congruence.
  - firstorder congruence.
  - rewrite IH. firstorder congruence.
Qed.

Lemma vins_sorted : forall v l, StronglySorted vlt l -> StronglySorted vlt (vins v l).
Proof.
  intros v. induction l as [|w l IH]; intros Hs; simpl; [repeat constructor |].
  inversion Hs as [|? ? Hs' F]; subst. rewrite Forall_forall in F.
  destruct (value_cmp v w) eqn:E.
  - exact Hs.
  - constructor; [exact Hs |]. apply Forall_forall. intros x [<- | Hx]; [exact E |].
    eapply value_cmp_trans; [exact E | apply F; exact Hx].
  - constructor; [apply IH; exact Hs' |]. apply Forall_forall. intros x Hx.
    apply vins_in in Hx as [-> | Hx]; [| apply F; exact Hx].
    unfold vlt. rewrite value_cmp_antisym, E. reflexivity.
Qed.

Lemma vins_length : forall v l, length (vins v l) <= S (length l).
Proof. intros v. induction l as [|w l IH]; simpl; [lia |]. destruct (value_cmp v w); simpl; lia. Qed.

Definition vcanon (l : list value) : list value := fold_left (fun acc v => vins v acc) l [].

Fixpoint vins_all_b (l acc : list value) (b : nat) : res (list value) :=
  match l with
  | [] => ROk acc b
  | v :: l' => rbind (vins_b v acc b) (fun acc' b => vins_all_b l' acc' b)
  end.

Lemma vins_all_props : forall l acc, StronglySorted vlt acc ->
  StronglySorted vlt (fold_left (fun acc v => vins v acc) l acc) /\
  (forall x, In x (fold_left (fun acc v => vins v acc) l acc) <-> In x l \/ In x acc) /\
  length (fold_left (fun acc v => vins v acc) l acc) <= length l + length acc.
Proof.
  induction l as [|v l IH]; intros acc Hs; simpl; [split; [exact Hs | split; [tauto | lia]] |].
  destruct (IH (vins v acc) (vins_sorted v acc Hs)) as [S1 [I1 L1]].
  pose proof (vins_length v acc). split; [exact S1 |]. split; [| lia].
  intros x. rewrite I1, vins_in. simpl. split.
  - intros [Q | [E | Q]]; [left; right; exact Q | left; left; symmetry; exact E | right; exact Q].
  - intros [[E | Q] | Q]; [right; left; symmetry; exact E | left; exact Q | right; right; exact Q].
Qed.

Lemma vcanon_eq : forall l, vcanon l = canon l.
Proof.
  intro l. unfold vcanon. destruct (vins_all_props l [] (SSorted_nil _)) as [S1 [I1 _]].
  apply sorted_unique; [exact S1 | apply canon_sorted |].
  intros x. rewrite I1, canon_in. simpl. tauto.
Qed.

Lemma vins_all_b_le : forall l acc n k, StronglySorted vlt acc -> length l + length acc <= n ->
  (forall v, In v l -> vsize v <= k) ->
  costs_le (vins_all_b l acc) (Some (fold_left (fun acc v => vins v acc) l acc)) (length l * (1 + n * (1 + k))).
Proof.
  induction l as [|v l IH]; intros acc n k Hs Hn Hk; cbn [vins_all_b fold_left]; simpl in Hn.
  - eapply le_weaken; [bstep | lia].
  - pose proof (vins_b_le v acc) as H1. pose proof (vins_length v acc).
    pose proof (Hk v (or_introl eq_refl)).
    specialize (IH (vins v acc) n k (vins_sorted v acc Hs) ltac:(lia) (fun w Hw => Hk w (or_intror Hw))).
    eapply le_weaken; [eapply rbind_some_le; [exact H1 | exact IH] |].
    assert (length acc * (1 + vsize v) <= n * (1 + k)) by (apply Nat.mul_le_mono; lia).
    simpl. nia.
Qed.

(** ** Aggregates *)

Fixpoint vals_eqb_b (a c : list value) (b : nat) : res bool :=
  spend 1 b (fun b =>
  match a, c with
  | [], [] => ROk true b
  | x :: a', y :: c' => rbind (veq_b x y b) (fun t b => if t then vals_eqb_b a' c' b else ROk false b)
  | _, _ => ROk false b
  end).

Lemma vals_eqb_cons : forall x a y c, vals_eqb (x :: a) (y :: c) = value_eqb x y && vals_eqb a c.
Proof.
  intros. apply Bool.eq_true_iff_eq. rewrite andb_true_iff, !vals_eqb_iff, value_eqb_iff.
  split; [intros H; inversion H; auto | intros [-> ->]; reflexivity].
Qed.

Lemma vals_eqb_b_le : forall a c, costs_le (vals_eqb_b a c) (Some (vals_eqb a c)) (lsize a).
Proof.
  unfold lsize. induction a as [|x a IH]; intros c; destruct c as [|y c]; cbn [vals_eqb_b].
  - replace (vals_eqb [] []) with true by reflexivity. eapply le_weaken; [bstep; bstep | simpl; lia].
  - replace (vals_eqb [] (y :: c)) with false by reflexivity. eapply le_weaken; [bstep; bstep | simpl; lia].
  - replace (vals_eqb (x :: a) []) with false by reflexivity. eapply le_weaken; [bstep; bstep | simpl; lia].
  - rewrite vals_eqb_cons. pose proof (veq_b_le x y) as Hq. destruct (value_eqb x y).
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hq | exact (IH c)] | simpl; lia].
    + eapply le_weaken; [bstep; eapply rbind_some_le; [exact Hq | bstep] | simpl; lia].
Qed.

(** The (key, value) pairs of an aggregate, from the body's solutions. *)
Definition gpairs (B : db) (r : rule) (e : expr) : list (list value * value) :=
  flat_map (fun E => match eval_exprs E (head_args r), eval E e with Some k, Some v => [(k, v)] | _, _ => [] end)
           (eval_body B (body r) []).

Lemma gpairs_iff : forall B r e kv, In kv (gpairs B r e) <-> In kv (agg_pairs B r e).
Proof.
  intros B r e kv. unfold gpairs, agg_pairs. rewrite !in_flat_map. split.
  - intros [E [HE H]]. exists E. split; [apply sols_iff; exact HE | exact H].
  - intros [E [HE H]]. exists E. split; [apply sols_iff; exact HE | exact H].
Qed.

Lemma gkeys_pairs : forall B r e, gkeys B r e = map fst (gpairs B r e).
Proof.
  intros B r e. unfold gkeys, gpairs. induction (eval_body B (body r) []) as [|E l IH]; [reflexivity |].
  simpl. rewrite map_app. destruct (eval_exprs E (head_args r)), (eval E e); simpl; f_equal; exact IH.
Qed.

Definition vfilter (ps : list (list value * value)) (k : list value) : list value :=
  flat_map (fun kv => if vals_eqb (fst kv) k then [snd kv] else []) ps.

Lemma group_gpairs : forall B r e k, group (agg_pairs B r e) k = vcanon (vfilter (gpairs B r e) k).
Proof.
  intros. rewrite vcanon_eq. unfold group, vfilter. apply canon_ext. intros v. rewrite !in_flat_map. split.
  - intros [kv [Hkv Hv]]. exists kv. split; [apply gpairs_iff; exact Hkv | exact Hv].
  - intros [kv [Hkv Hv]]. exists kv. split; [apply gpairs_iff; exact Hkv | exact Hv].
Qed.

Definition gpairs_b (envs : list env) (r : rule) (e : expr) (b : nat) : res (list (list value * value)) :=
  fm_b (fun E b =>
          rbind (eval_exprs_b E (head_args r) b) (fun ok b =>
          rbind (eopt_b E e b) (fun ov b =>
            ROk (match ok, ov with Some k, Some v => [(k, v)] | _, _ => [] end) b))) envs b.

Definition vfilter_b (ps : list (list value * value)) (k : list value) (b : nat) : res (list value) :=
  fm_b (fun kv b => rbind (vals_eqb_b (fst kv) k b) (fun t b => ROk (if t then [snd kv] else []) b)) ps b.

Definition gagg_b (B : db) (r : rule) (e : expr) (b : nat) : res db :=
  rbind (eval_body_b B (body r) [] b) (fun envs b =>
  rbind (gpairs_b envs r e b) (fun ps b =>
    fm_b (fun k b =>
            rbind (vfilter_b ps k b) (fun vs b =>
            rbind (vins_all_b vs [] b) (fun g b =>
            spend (length k + length g) b (fun b =>
              ROk [(head r, k ++ [list_to_value g])] b)))) (map fst ps) b)).

(** An aggregate rule's cost; [KS] bounds a key's size, [VS] a value's. *)
Definition agg_cost (r : rule) (e : expr) : option bexp :=
  match lits_cost 2 [] (body r), lits_shapes 2 [] (body r) with
  | Some cb, Some G =>
      match exprs_cost 2 G (head_args r), shapes_of 2 G (head_args r), ebound 2 G e with
      | Some ch, Some ss, Some (se, ce) =>
          let P := bpow (BV 1) (npos (body r)) in
          let KS := BAdd (BC (1 + length (head_args r))) (BMul (BC (length (head_args r))) (maxl (map flat ss))) in
          let VS := flat se in
          Some (BAdd cb (BAdd (BMul P (BAdd ch (BAdd ce (BC 2))))
                 (BMul P (BAdd (BMul P (BAdd KS (BC 1)))
                         (BAdd (BMul P (BAdd (BC 1) (BMul P (BAdd (BC 1) VS))))
                               (BAdd (BC (length (head_args r))) (BAdd P (BC 2))))))))
      | _, _, _ => None
      end
  | _, _ => None
  end.

Lemma flat_map_single : forall A B (f : A -> B) l, flat_map (fun a => [f a]) l = map f l.
Proof. induction l as [|a l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma lsize_bound : forall l k, (forall v, In v l -> vsize v <= k) -> lsize l <= 1 + length l + length l * k.
Proof.
  unfold lsize. induction l as [|v l IH]; intros k H; simpl; [lia |].
  pose proof (H v (or_introl eq_refl)). pose proof (IH k (fun w Hw => H w (or_intror Hw))). simpl in *. lia.
Qed.

Lemma gpairs_length : forall B r e, length (gpairs B r e) <= length (eval_body B (body r) []).
Proof.
  intros. unfold gpairs. rewrite <- (Nat.mul_1_r (length (eval_body B (body r) []))).
  apply flat_map_length_le. intros E _. destruct (eval_exprs E (head_args r)), (eval E e); simpl; lia.
Qed.

Lemma vfilter_length : forall ps k, length (vfilter ps k) <= length ps.
Proof.
  intros. unfold vfilter. rewrite <- (Nat.mul_1_r (length ps)). apply flat_map_length_le.
  intros kv _. destruct (vals_eqb (fst kv) k); simpl; lia.
Qed.

Lemma gagg_eq : forall B r e,
  gagg B r e = flat_map (fun k => [(head r, k ++ [list_to_value (vcanon (vfilter (gpairs B r e) k))])])
                        (map fst (gpairs B r e)).
Proof.
  intros. unfold gagg. rewrite flat_map_single, gkeys_pairs. apply map_ext. intros k.
  rewrite group_gpairs. reflexivity.
Qed.

Theorem gagg_b_le : forall r e c B sg, agg_cost r e = Some c -> dsize B <= sg 0 -> length B <= sg 1 ->
  costs_le (gagg_b B r e) (Some (gagg B r e)) (beval sg c).
Proof.
  intros r e c B sg Hc Hd Hl. unfold agg_cost in Hc.
  destruct (lits_cost 2 [] (body r)) as [cb|] eqn:Hcb; [| discriminate].
  destruct (lits_shapes 2 [] (body r)) as [G|] eqn:HG; [| discriminate].
  destruct (exprs_cost 2 G (head_args r)) as [ch|] eqn:Hch; [| discriminate].
  destruct (shapes_of 2 G (head_args r)) as [ss|] eqn:Hss; [| discriminate].
  destruct (ebound 2 G e) as [[se ce]|] eqn:He; [| discriminate]. inversion Hc; subst c. clear Hc.
  assert (FG : gfresh 2 G) by (eapply lits_shapes_fresh; [exact HG | lia | intros x p []]).
  assert (EB : forall E, In E (eval_body B (body r) []) -> envb G E sg).
  { intros E HE. eapply lits_shapes_sound; [exact HG | lia | intros x p [] | intros x p Hx; discriminate | exact Hd | exact HE]. }
  pose proof (eval_body_b_le (body r) 2 [] cb B [] sg Hcb ltac:(lia) ltac:(intros x p [])
                ltac:(intros x p Hx; discriminate) ltac:(simpl; lia) Hd Hl) as Hb.
  set (P := sg 1 ^ npos (body r)).
  assert (LE : length (eval_body B (body r) []) <= P).
  { eapply Nat.le_trans; [apply eval_body_length | apply Nat.pow_le_mono_l; exact Hl]. }
  set (Mh := beval sg (maxl (map flat ss))). set (VS := beval sg (flat se)).
  set (KS := 1 + length (head_args r) + length (head_args r) * Mh).
  set (ps := gpairs B r e).
  assert (LP : length ps <= P) by (unfold ps; pose proof (gpairs_length B r e); lia).
  (* the pairs *)
  assert (Hp : costs_le (gpairs_b (eval_body B (body r) []) r e) (Some ps)
                 (length (eval_body B (body r) []) * (beval sg ch + beval sg ce + 1))).
  { unfold gpairs_b, ps, gpairs. apply fm_b_le.
    - intros E HE. cbv beta.
      pose proof (eval_exprs_b_le _ _ _ _ _ _ Hch FG (EB E HE)) as Hh.
      destruct (ebound_sound e 2 G se ce He FG E sg (EB E HE)) as [Ce _].
      pose proof (eopt_b_le E e _ Ce) as Co.
      eapply le_weaken; [eapply rbind_some_le; [exact Hh |]; eapply rbind_some_le; [exact Co | bstep] | lia].
    - intros E _. destruct (eval_exprs E (head_args r)), (eval E e); simpl; lia. }
  (* what is known of each pair *)
  assert (PK : forall kv, In kv ps -> lsize (fst kv) <= KS /\ vsize (snd kv) <= VS).
  { intros [k v] Hkv. unfold ps, gpairs in Hkv. apply in_flat_map in Hkv as [E [HE Hkv]].
    destruct (eval_exprs E (head_args r)) as [k'|] eqn:Hk, (eval E e) as [v'|] eqn:Hv; try contradiction.
    destruct Hkv as [Hkv | []]. inversion Hkv; subst k' v'. simpl. split.
    - pose proof (shapes_of_sound _ _ _ _ _ _ _ Hss FG (EB E HE) Hk) as Sk.
      pose proof (lsize_bound k Mh Sk) as L1. rewrite (eval_exprs_length _ _ _ Hk) in L1. unfold KS. lia.
    - destruct (ebound_sound e 2 G se ce He FG E sg (EB E HE)) as [_ Sv].
      apply fits_flat. apply Sv. exact Hv. }
  (* each group *)
  set (step := fun k b =>
            rbind (vfilter_b ps k b) (fun vs b =>
            rbind (vins_all_b vs [] b) (fun g b =>
            spend (length k + length g) b (fun b => ROk [(head r, k ++ [list_to_value g])] b)))).
  set (K := P * (KS + 1) + P * (1 + P * (1 + VS)) + length (head_args r) + P).
  assert (Hk : forall k, In k (map fst ps) ->
             costs_le (step k) (Some [(head r, k ++ [list_to_value (vcanon (vfilter ps k))])]) K).
  { intros k Hkin. unfold step.
    assert (Hf : costs_le (vfilter_b ps k) (Some (vfilter ps k)) (length ps * (KS + 1))).
    { unfold vfilter_b, vfilter. apply fm_b_le.
      - intros kv Hkv. cbv beta. destruct (PK kv Hkv) as [Lk _].
        pose proof (vals_eqb_b_le (fst kv) k) as Hq.
        eapply le_weaken; [eapply rbind_some_le; [exact Hq | bstep] | lia].
      - intros kv _. destruct (vals_eqb (fst kv) k); simpl; lia. }
    assert (Lf : length (vfilter ps k) <= P) by (pose proof (vfilter_length ps k); lia).
    assert (Vf : forall v, In v (vfilter ps k) -> vsize v <= VS).
    { intros v Hv. unfold vfilter in Hv. apply in_flat_map in Hv as [kv [Hkv Hv]].
      destruct (vals_eqb (fst kv) k); [| contradiction]. destruct Hv as [<- | []]. apply (PK kv Hkv). }
    pose proof (vins_all_b_le (vfilter ps k) [] P VS (SSorted_nil _) ltac:(simpl; lia) Vf) as Hv.
    fold (vcanon (vfilter ps k)) in Hv.
    destruct (vins_all_props (vfilter ps k) [] (SSorted_nil _)) as [_ [_ Lg]]. fold (vcanon (vfilter ps k)) in Lg.
    simpl in Lg.
    assert (Lk : length k = length (head_args r)).
    { apply in_map_iff in Hkin as [[k' v] [Ek Hkv]]. simpl in Ek. subst k'.
      unfold ps, gpairs in Hkv. apply in_flat_map in Hkv as [E [_ Hkv]].
      destruct (eval_exprs E (head_args r)) as [k'|] eqn:Hk', (eval E e); try contradiction.
      destruct Hkv as [Hkv | []]. inversion Hkv; subst. apply (eval_exprs_length _ _ _ Hk'). }
    eapply le_weaken; [eapply rbind_some_le; [exact Hf |]; eapply rbind_some_le; [exact Hv |]; bstep; bstep |].
    assert (length ps * (KS + 1) <= P * (KS + 1)) by (apply Nat.mul_le_mono_r; exact LP).
    assert (length (vfilter ps k) * (1 + P * (1 + VS)) <= P * (1 + P * (1 + VS))) by (apply Nat.mul_le_mono_r; exact Lf).
    unfold K. lia. }
  (* all of it *)
  rewrite gagg_eq. fold ps. unfold gagg_b.
  eapply le_weaken; [eapply rbind_some_le; [exact Hb |]; eapply rbind_some_le; [exact Hp |];
                     apply (fm_b_le _ _ _ (fun k => [(head r, k ++ [list_to_value (vcanon (vfilter ps k))])]) _ K 1);
                     [exact Hk | intros; simpl; lia] |].
  rewrite length_map. cbn [beval]. rewrite !bpow_eval. cbn [beval]. fold P.
  assert (length (eval_body B (body r) []) * (beval sg ch + beval sg ce + 1) <= P * (beval sg ch + (beval sg ce + 2)))
    by (apply Nat.mul_le_mono; lia).
  assert (length ps * (K + 1) <= P * (K + 1)) by (apply Nat.mul_le_mono_r; exact LP).
  unfold K, KS, VS, Mh in *. lia.
Qed.
