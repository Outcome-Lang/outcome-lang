(** * Declarative semantics, and the evaluator's correctness against it.

    A rule means: for every assignment [s] of its variables under which every
    body literal is true, the head fact holds. A stratum means: the least set of
    facts that contains its base and is closed under its rules. A program means:
    the stratum models, taken in order. None of this mentions evaluation order,
    environments as stacks, or fuel.

    Main results:
    - [apply_rule_iff]: one round of the evaluator computes exactly the
      consequences of a rule.
    - [saturate_least_model]: the evaluator's fixpoint is the least model.
    - [least_model_supported]: every derived fact has a reason.
    - [tick_correct], [tick_spec_functional]: [tick] computes the declarative
      semantics, and that semantics determines the outputs and next state.

    Each stratum's model is closed under that stratum's rules only. That the
    final facts of a tick are closed under every rule of the program, an
    earlier stratum's included, is a separate theorem,
    [Static.strata_closed]: it needs the half of [strat_ok] that says no rule
    reads (positively or negatively) a relation defined in a later stratum,
    so a later stratum cannot add facts that would make an earlier rule
    fire. *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety.
Import ListNotations.

(** ** Truth of literals and rules *)

Definition fset := fact -> Prop.
Definition in_db (d : db) : fset := fun f => In f d.

Definition pmatch (s : env) (p : pat) (v : value) : Prop :=
  match p with
  | PVar x => lookup s x = Some v
  | PWild => True
  | PConst c => c = v
  end.

Definition holds (P : fset) (s : env) (l : literal) : Prop :=
  match l with
  | LPos r ps => exists vs, P (r, vs) /\ Forall2 (pmatch s) ps vs
  | LNeg r ps => ~ exists vs, P (r, vs) /\ Forall2 (pmatch s) ps vs
  | LBind x e => exists v, eval s e = Some v /\ lookup s x = Some v
  | LGuard e => eval s e = Some (VBool true)
  | LIn x e => exists l v, eval s e = Some l /\ In v (elems l) /\ lookup s x = Some v
  end.

Definition plain_consequence (P : fset) (r : rule) (f : fact) : Prop :=
  exists s vs, Forall (holds P s) (body r) /\
               eval_exprs s (head_args r) = Some vs /\ f = (head r, vs).

(** [v] belongs to the group with key [k]: some solution has key [k] and
    aggregated value [v]. *)
Definition agg_group (P : fset) (r : rule) (e : expr) (k : list value) (v : value) : Prop :=
  exists s, Forall (holds P s) (body r) /\
            eval_exprs s (head_args r) = Some k /\ eval s e = Some v.

(** One fact per non-empty group: the key, then the group's values as the
    unique strictly sorted list. *)
Definition agg_consequence (P : fset) (r : rule) (e : expr) (f : fact) : Prop :=
  exists k l, (exists v, agg_group P r e k v) /\ StronglySorted vlt l /\
              (forall v, In v l <-> agg_group P r e k v) /\
              f = (head r, k ++ [list_to_value l]).

Definition consequence (P : fset) (r : rule) (f : fact) : Prop :=
  match ragg r with
  | None => plain_consequence P r f
  | Some e => agg_consequence P r e f
  end.

(** ** Environments *)

Definition agree (G : ctx) (E1 E2 : env) : Prop :=
  forall x t, lookup G x = Some t -> lookup E1 x = lookup E2 x.

Definition dom_eq (G : ctx) (E : env) : Prop :=
  forall x, lookup G x = None <-> lookup E x = None.

Definition ext (E E' : env) : Prop :=
  forall x v, lookup E x = Some v -> lookup E' x = Some v.

Definition ctx_ext (G G' : ctx) : Prop :=
  forall x t, lookup G x = Some t -> lookup G' x = Some t.

Lemma agree_cons : forall G E1 E2 x t v,
  agree G E1 E2 -> agree ((x, t) :: G) ((x, v) :: E1) ((x, v) :: E2).
Proof.
  unfold agree; simpl. intros G E1 E2 x t v HA y ty Hy.
  destruct (String.eqb y x); eauto.
Qed.

Lemma dom_eq_cons : forall G E x t v,
  dom_eq G E -> dom_eq ((x, t) :: G) ((x, v) :: E).
Proof.
  unfold dom_eq; simpl. intros G E x t v HD y.
  destruct (String.eqb y x); [split; discriminate | auto].
Qed.

Lemma value_eqb_refl : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

(** Rewrites [eval E1 a] to [eval E2 a] using an induction hypothesis. *)
Ltac agree_ih :=
  repeat match goal with
  | IH : forall G E1 E2 t, typeof G ?a = Some t -> agree G E1 E2 -> eval E1 ?a = eval E2 ?a,
    H : typeof ?G ?a = Some ?t, HA : agree ?G ?E1 ?E2 |- context [eval ?E1 ?a] =>
      rewrite (IH G E1 E2 t H HA)
  end.

(** Evaluation only depends on the variables in scope. *)
Lemma eval_agree : forall e G E1 E2 t,
  typeof G e = Some t -> agree G E1 E2 -> eval E1 e = eval E2 e.
Proof.
  induction e; intros G E1 E2 T HT HA; simpl in *; inv_opt; agree_ih; try reflexivity.
  - eapply HA; eauto.
  - destruct (eval E2 e1) as [[]|]; try reflexivity;
      [eapply IHe2 | eapply IHe3]; eauto using agree_cons.
  - destruct (eval E2 e1); [eapply IHe2; eauto using agree_cons | reflexivity].
  - destruct (eval E2 e1) as [vl|]; [|reflexivity].
    destruct (eval E2 e2) as [vi|]; [|reflexivity].
    induction vl; try reflexivity.
    simpl. rewrite IHvl2.
    match goal with |- match ?g with _ => _ end = _ => destruct g end; [|reflexivity].
    eapply IHe3; [eassumption | repeat apply agree_cons; exact HA].
Qed.

Lemma eval_exprs_agree : forall es ts G E1 E2,
  check_exprs G es ts = true -> agree G E1 E2 -> eval_exprs E1 es = eval_exprs E2 es.
Proof.
  induction es as [|e es IH]; intros ts G E1 E2 Hc HA; destruct ts as [|t ts];
    simpl in *; try discriminate; auto.
  destruct (typeof G e) as [t'|] eqn:Ht; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  rewrite (eval_agree e G E1 E2 t' Ht HA), (IH ts G E1 E2 Hc HA). reflexivity.
Qed.

(** ** Patterns *)

Lemma match_pats_sound : forall ps vs E E1,
  match_pats E ps vs = Some E1 -> ext E E1 /\ Forall2 (pmatch E1) ps vs.
Proof.
  induction ps as [|p ps IH]; intros vs E E1 Hm; destruct vs as [|v vs];
    simpl in Hm; try discriminate.
  - inversion Hm; subst. split; [intros x v H; exact H | constructor].
  - destruct p as [x| |c].
    + destruct (lookup E x) as [v'|] eqn:Hx.
      * destruct (value_eqb v' v) eqn:Hv; try discriminate.
        apply value_eqb_eq in Hv; subst v'.
        destruct (IH _ _ _ Hm) as [He Hf]. split; auto.
        constructor; auto. simpl. auto.
      * destruct (IH _ _ _ Hm) as [He Hf]. split.
        -- intros y w Hy. apply He. simpl.
           destruct (String.eqb y x) eqn:Hyx; auto.
           apply String.eqb_eq in Hyx; subst y. congruence.
        -- constructor; auto. simpl. apply He. simpl. rewrite String.eqb_refl. auto.
    + destruct (IH _ _ _ Hm) as [He Hf]. split; auto. constructor; simpl; auto.
    + destruct (value_eqb c v) eqn:Hv; try discriminate.
      apply value_eqb_eq in Hv; subst c.
      destruct (IH _ _ _ Hm) as [He Hf]. split; auto. constructor; simpl; auto.
Qed.

Lemma pmatch_match_pats : forall E ps vs,
  Forall2 (pmatch E) ps vs -> match_pats E ps vs = Some E.
Proof.
  intros E ps vs H. induction H as [|p v ps vs Hp _ IH]; simpl; auto.
  destruct p as [x| |c]; simpl in Hp.
  - rewrite Hp, value_eqb_refl. auto.
  - auto.
  - subst. rewrite value_eqb_refl. auto.
Qed.

Lemma pmatch_transfer : forall E1 E2 ps vs,
  (forall x, In (PVar x) ps -> lookup E1 x = lookup E2 x) ->
  Forall2 (pmatch E1) ps vs -> Forall2 (pmatch E2) ps vs.
Proof.
  intros E1 E2 ps vs Hx H. induction H as [|p v ps vs Hp _ IH]; constructor.
  - destruct p as [x| |c]; simpl in *; auto.
    rewrite <- Hx; auto.
  - apply IH. intros x Hin. apply Hx. simpl. auto.
Qed.

Lemma check_pats_ext : forall ps ts G G1,
  check_pats G ps ts = Some G1 ->
  ctx_ext G G1 /\ (forall x, In (PVar x) ps -> lookup G1 x <> None).
Proof.
  induction ps as [|p ps IH]; intros ts G G1 Hc; destruct ts as [|t ts];
    simpl in Hc; try discriminate.
  - inversion Hc; subst. split; [intros x t H; exact H | intros x []].
  - destruct p as [x| |c].
    + destruct (lookup G x) as [t'|] eqn:Hx.
      * destruct (ty_eqb t' t); try discriminate.
        destruct (IH _ _ _ Hc) as [He Hv]. split; auto.
        intros y [Hy | Hy]; auto. inversion Hy; subst y.
        rewrite (He _ _ Hx). discriminate.
      * destruct (IH _ _ _ Hc) as [He Hv]. split.
        -- intros y ty Hy. apply He. simpl.
           destruct (String.eqb y x) eqn:Hyx; auto.
           apply String.eqb_eq in Hyx; subst y. congruence.
        -- intros y [Hy | Hy]; auto. inversion Hy; subst y.
           rewrite (He x t); [discriminate | simpl; rewrite String.eqb_refl; auto].
    + destruct (IH _ _ _ Hc) as [He Hv]. split; auto.
      intros y [Hy | Hy]; [discriminate | auto].
    + destruct (check_value c t); try discriminate.
      destruct (IH _ _ _ Hc) as [He Hv]. split; auto.
      intros y [Hy | Hy]; [discriminate | auto].
Qed.

Lemma check_neg_bound : forall ps ts G,
  check_neg_pats G ps ts = true -> forall x, In (PVar x) ps -> lookup G x <> None.
Proof.
  induction ps as [|p ps IH]; intros ts G Hc x Hin; destruct ts as [|t ts];
    simpl in *; try discriminate; try contradiction.
  destruct Hin as [Hp | Hin].
  - subst p. destruct (lookup G x); discriminate.
  - destruct p as [y| |c].
    + destruct (lookup G y); try discriminate.
      apply andb_true_iff in Hc as [_ Hc]. eauto.
    + eauto.
    + apply andb_true_iff in Hc as [_ Hc]. eauto.
Qed.

Lemma match_pats_dom : forall ps vs ts G G1 E E1,
  check_pats G ps ts = Some G1 -> dom_eq G E ->
  match_pats E ps vs = Some E1 -> dom_eq G1 E1.
Proof.
  induction ps as [|p ps IH]; intros vs ts G G1 E E1 Hc HD Hm;
    destruct ts as [|t ts]; destruct vs as [|v vs];
    simpl in *; try discriminate.
  - inversion Hc; inversion Hm; subst. auto.
  - destruct p as [x| |c].
    + destruct (lookup G x) as [t'|] eqn:Hx.
      * destruct (ty_eqb t' t); try discriminate.
        destruct (lookup E x) as [v'|] eqn:HEx.
        -- destruct (value_eqb v' v); try discriminate. eauto.
        -- apply HD in HEx. congruence.
      * assert (HEx : lookup E x = None) by (apply HD; auto).
        rewrite HEx in Hm. eauto using dom_eq_cons.
    + eauto.
    + destruct (check_value c t); try discriminate.
      destruct (value_eqb c v); try discriminate. eauto.
Qed.

Lemma match_pats_complete : forall ps vs ts G G1 E s,
  check_pats G ps ts = Some G1 -> dom_eq G E -> agree G E s ->
  Forall2 (pmatch s) ps vs ->
  exists E1, match_pats E ps vs = Some E1 /\ dom_eq G1 E1 /\ agree G1 E1 s.
Proof.
  induction ps as [|p ps IH]; intros vs ts G G1 E s Hc HD HA Hf;
    inversion Hf as [|p' v ps' vs' Hp Hf']; subst;
    destruct ts as [|t ts]; simpl in *; try discriminate.
  - inversion Hc; subst. eauto.
  - destruct p as [x| |c]; simpl in Hp.
    + destruct (lookup G x) as [t'|] eqn:Hx.
      * destruct (ty_eqb t' t); try discriminate.
        rewrite (HA x t' Hx), Hp, value_eqb_refl. eauto.
      * assert (HEx : lookup E x = None) by (apply HD; auto).
        rewrite HEx.
        apply (IH vs' ts ((x, t) :: G) G1 ((x, v) :: E) s); auto using dom_eq_cons.
        intros y ty Hy. simpl in *. destruct (String.eqb y x) eqn:Hyx.
        -- apply String.eqb_eq in Hyx; subst y. auto.
        -- eauto.
    + eauto.
    + subst c. destruct (check_value v t); try discriminate.
      rewrite value_eqb_refl. eauto.
Qed.

(** ** Bodies *)

Lemma eval_body_sound : forall ls D G G' E d E',
  check_body D G ls = Some G' -> dom_eq G E ->
  In E' (eval_body d ls E) ->
  agree G E E' /\ ctx_ext G G' /\ Forall (holds (in_db d) E') ls.
Proof.
  induction ls as [|l ls IH]; intros D G G' E d E' Hc HD Hin; simpl in *.
  - inversion Hc; subst. destruct Hin as [<- | []].
    split; [intros x t _; auto | split; [intros x t H; exact H | constructor]].
  - destruct l as [r ps | r ps | x e | e | x e].
    + (* positive atom *)
      destruct (cols D r) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_pats G ps ts) as [G1|] eqn:Hps; try discriminate.
      apply in_flat_map in Hin as [[fr fvs] [Hf Hin]]. simpl in Hin.
      destruct (String.eqb fr r) eqn:Hr; [|contradiction].
      apply String.eqb_eq in Hr. subst fr.
      destruct (match_pats E ps fvs) as [E1|] eqn:Hm; [|contradiction].
      destruct (match_pats_sound _ _ _ _ Hm) as [Hext Hpm].
      destruct (check_pats_ext _ _ _ _ Hps) as [Hcx Hvars].
      pose proof (match_pats_dom _ _ _ _ _ _ _ Hps HD Hm) as HD1.
      destruct (IH _ _ _ _ _ _ Hc HD1 Hin) as [HA1 [Hcx1 Hall]].
      repeat split.
      * intros x t Hx. rewrite <- (HA1 x t (Hcx _ _ Hx)).
        destruct (lookup E x) eqn:HEx.
        -- symmetry. apply Hext. auto.
        -- apply HD in HEx. congruence.
      * intros x t Hx. auto.
      * constructor; auto. simpl. exists fvs. split; auto.
        eapply pmatch_transfer; [|exact Hpm].
        intros x Hx. destruct (lookup G1 x) eqn:HG1; [|exfalso; eapply Hvars; eauto].
        eauto.
    + (* negated atom *)
      destruct (cols D r) as [ts|]; try discriminate.
      destruct (check_neg_pats G ps ts) eqn:Hneg; try discriminate.
      destruct (existsb (matches E r ps) d) eqn:Hex; [contradiction|].
      destruct (IH _ _ _ _ _ _ Hc HD Hin) as [HA [Hcx Hall]].
      repeat split; auto. constructor; auto.
      simpl. intros [vs [Hvs Hpm]].
      assert (Hpm' : Forall2 (pmatch E) ps vs).
      { eapply pmatch_transfer; [|exact Hpm].
        intros x Hx. destruct (lookup G x) eqn:Hg;
          [| exfalso; eapply check_neg_bound; eauto].
        symmetry. eauto. }
      apply pmatch_match_pats in Hpm'.
      assert (Ht : existsb (matches E r ps) d = true).
      { apply existsb_exists. exists (r, vs). split; auto.
        unfold matches. simpl. rewrite String.eqb_refl, Hpm'. auto. }
      congruence.
    + (* binding *)
      destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct (eval E e) as [v|] eqn:Hv; [|contradiction].
      assert (HEx : lookup E x = None) by (apply HD; auto).
      destruct (IH _ _ _ _ _ _ Hc (dom_eq_cons G E x t v HD) Hin) as [HA1 [Hcx1 Hall]].
      assert (HA : agree G E E').
      { intros y ty Hy. rewrite <- (HA1 y ty).
        - simpl. destruct (String.eqb y x) eqn:Hyx; auto.
          apply String.eqb_eq in Hyx; subst y. congruence.
        - simpl. destruct (String.eqb y x) eqn:Hyx; auto.
          apply String.eqb_eq in Hyx; subst y. congruence. }
      repeat split; auto.
      * intros y ty Hy. apply Hcx1. simpl.
        destruct (String.eqb y x) eqn:Hyx; auto.
        apply String.eqb_eq in Hyx; subst y. congruence.
      * constructor; auto. simpl. exists v. split.
        -- rewrite <- (eval_agree e G E E' t Ht HA). auto.
        -- rewrite <- (HA1 x t); simpl; rewrite String.eqb_refl; auto.
    + (* guard *)
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct t; try discriminate.
      destruct (eval E e) as [[]|] eqn:Hv; try contradiction; try destruct b;
        try contradiction.
      destruct (IH _ _ _ _ _ _ Hc HD Hin) as [HA [Hcx Hall]].
      repeat split; auto. constructor; auto. simpl.
      rewrite <- (eval_agree e G E E' TBool Ht HA). auto.
    + (* an element of a list *)
      destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e) as [t0|] eqn:Ht; try discriminate.
      destruct t0 as [| | | | ? ? | ? ? | t]; try discriminate.
      destruct (eval E e) as [lv|] eqn:Hv; [|contradiction].
      apply in_flat_map in Hin as [v [Hvin Hin]].
      assert (HEx : lookup E x = None) by (apply HD; auto).
      destruct (IH _ _ _ _ _ _ Hc (dom_eq_cons G E x t v HD) Hin) as [HA1 [Hcx1 Hall]].
      assert (HA : agree G E E').
      { intros y ty Hy. rewrite <- (HA1 y ty).
        - simpl. destruct (String.eqb y x) eqn:Hyx; auto.
          apply String.eqb_eq in Hyx; subst y. congruence.
        - simpl. destruct (String.eqb y x) eqn:Hyx; auto.
          apply String.eqb_eq in Hyx; subst y. congruence. }
      repeat split; auto.
      * intros y ty Hy. apply Hcx1. simpl.
        destruct (String.eqb y x) eqn:Hyx; auto.
        apply String.eqb_eq in Hyx; subst y. congruence.
      * constructor; auto. simpl. exists lv, v. split; [| split; [exact Hvin |]].
        -- rewrite <- (eval_agree e G E E' (TList t) Ht HA). auto.
        -- rewrite <- (HA1 x t); simpl; rewrite String.eqb_refl; auto.
Qed.

Lemma eval_body_complete : forall ls D G G' E d s,
  check_body D G ls = Some G' -> dom_eq G E -> agree G E s ->
  Forall (holds (in_db d) s) ls ->
  exists E', In E' (eval_body d ls E) /\ agree G' E' s.
Proof.
  induction ls as [|l ls IH]; intros D G G' E d s Hc HD HA Hall; simpl in *.
  - inversion Hc; subst. exists E. simpl. auto.
  - inversion Hall as [|l' ls' Hl Hall']; subst.
    destruct l as [r ps | r ps | x e | e | x e]; simpl in Hl.
    + destruct (cols D r) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_pats G ps ts) as [G1|] eqn:Hps; try discriminate.
      destruct Hl as [vs [Hvs Hpm]].
      destruct (match_pats_complete _ _ _ _ _ _ _ Hps HD HA Hpm) as [E1 [Hm [HD1 HA1]]].
      destruct (IH _ _ _ _ _ _ Hc HD1 HA1 Hall') as [E' [Hin HA']].
      exists E'. split; auto.
      apply in_flat_map. exists (r, vs). split; auto.
      simpl. rewrite String.eqb_refl, Hm. auto.
    + destruct (cols D r) as [ts|]; try discriminate.
      destruct (check_neg_pats G ps ts) eqn:Hneg; try discriminate.
      destruct (existsb (matches E r ps) d) eqn:Hex.
      * exfalso. apply existsb_exists in Hex as [[fr fvs] [Hf Hm]].
        unfold matches in Hm. simpl in Hm.
        apply andb_true_iff in Hm as [Hr Hm]. apply String.eqb_eq in Hr. subst fr.
        destruct (match_pats E ps fvs) as [E2|] eqn:Hm2; try discriminate.
        destruct (match_pats_sound _ _ _ _ Hm2) as [Hext Hpm].
        apply Hl. exists fvs. split; auto.
        eapply pmatch_transfer; [|exact Hpm].
        intros x Hx. destruct (lookup G x) as [t|] eqn:Hg;
          [| exfalso; eapply check_neg_bound; eauto].
        rewrite <- (HA x t Hg).
        destruct (lookup E x) eqn:HEx.
        -- apply Hext. auto.
        -- apply HD in HEx. congruence.
      * eauto.
    + destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct Hl as [v [Hv Hx]].
      rewrite (eval_agree e G E s t Ht HA), Hv.
      apply (IH D ((x, t) :: G) G' ((x, v) :: E) d s); auto using dom_eq_cons.
      intros y ty Hy. simpl in *. destruct (String.eqb y x) eqn:Hyx.
      * apply String.eqb_eq in Hyx; subst y. auto.
      * eauto.
    + destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct t; try discriminate.
      rewrite (eval_agree e G E s TBool Ht HA), Hl. eauto.
    + destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e) as [t0|] eqn:Ht; try discriminate.
      destruct t0 as [| | | | ? ? | ? ? | t]; try discriminate.
      destruct Hl as [lv [v [Hv [Hvin Hx]]]].
      rewrite (eval_agree e G E s (TList t) Ht HA), Hv.
      assert (HA2 : agree ((x, t) :: G) ((x, v) :: E) s).
      { intros y ty Hy. simpl in *. destruct (String.eqb y x) eqn:Hyx.
        * apply String.eqb_eq in Hyx; subst y. auto.
        * eauto. }
      destruct (IH D ((x, t) :: G) G' ((x, v) :: E) d s Hc (dom_eq_cons G E x t v HD) HA2 Hall') as [E' [Hin HA']].
      exists E'. split; [apply in_flat_map; exists v; split; [exact Hvin | exact Hin] | exact HA'].
Qed.

(** ** One rule *)

Lemma dom_eq_nil : dom_eq [] [].
Proof. intros x. simpl. tauto. Qed.

Lemma agree_nil : forall E1 E2, agree [] E1 E2.
Proof. intros E1 E2 x t H. discriminate. Qed.

Lemma apply_plain_iff : forall D r d f,
  check_rule D r = true -> ragg r = None ->
  In f (apply_plain d r) <-> plain_consequence (in_db d) r f.
Proof.
  unfold check_rule, check_head, apply_plain, plain_consequence. intros D r d f Hc Hagg.
  rewrite Hagg in Hc.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  split.
  - intros Hf. apply in_flat_map in Hf as [E [Hin Hf]]. apply sols_iff in Hin.
    destruct (eval_exprs E (head_args r)) as [vs|] eqn:Hvs; [|contradiction].
    destruct Hf as [<- | []].
    destruct (eval_body_sound _ _ _ _ _ _ _ Hb dom_eq_nil Hin) as [_ [_ Hall]].
    eauto.
  - intros [s [vs [Hall [Hvs ->]]]].
    destruct (eval_body_complete _ _ _ _ _ _ _ Hb dom_eq_nil (agree_nil [] s) Hall)
      as [E [Hin HA]].
    apply in_flat_map. exists E. split; [apply sols_iff; auto |].
    rewrite (eval_exprs_agree _ _ _ _ _ Hc HA), Hvs. simpl. auto.
Qed.

Lemma check_agg_cols_exprs : forall es G t ts,
  check_agg_cols G es t ts = true -> exists ts', check_exprs G es ts' = true.
Proof.
  induction es as [|e es IH]; intros G t ts Hc.
  - exists []. reflexivity.
  - destruct ts as [|t' ts]; simpl in Hc; try discriminate.
    destruct (typeof G e) as [te|] eqn:Ht; try discriminate.
    apply andb_true_iff in Hc as [_ Hc]. destruct (IH _ _ _ Hc) as [ts' H].
    exists (te :: ts'). simpl. rewrite Ht, ty_eqb_refl. auto.
Qed.

Lemma agg_group_iff : forall D r d e k v,
  check_rule D r = true -> ragg r = Some e ->
  agg_group (in_db d) r e k v <-> In (k, v) (agg_pairs d r e).
Proof.
  unfold check_rule, check_head. intros D r d e k v Hc Hagg. rewrite Hagg in Hc.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  apply andb_true_iff in Hc as [_ Hc].
  destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
  destruct (check_agg_cols_exprs _ _ _ _ Hc) as [ts' Hks].
  rewrite in_agg_pairs. split.
  - intros [s [Hall [Hk Hv]]].
    destruct (eval_body_complete _ _ _ _ _ _ _ Hb dom_eq_nil (agree_nil [] s) Hall)
      as [E [Hin HA]].
    exists E. split; auto.
    rewrite (eval_exprs_agree _ _ _ _ _ Hks HA), (eval_agree _ _ _ _ _ Ht HA). auto.
  - intros [E [Hin [Hk Hv]]].
    destruct (eval_body_sound _ _ _ _ _ _ _ Hb dom_eq_nil Hin) as [_ [_ Hall]].
    exists E. auto.
Qed.

Lemma apply_agg_iff : forall D r d e f,
  check_rule D r = true -> ragg r = Some e ->
  In f (apply_agg d r e) <-> agg_consequence (in_db d) r e f.
Proof.
  intros D r d e f Hc Hagg. rewrite in_apply_agg. unfold agg_consequence. split.
  - intros [k [Hk ->]]. apply in_map_iff in Hk as [[k' v] [Hk' Hkv]]. simpl in Hk'. subst k'.
    exists k, (group (agg_pairs d r e) k). repeat split.
    + exists v. apply (agg_group_iff D); auto.
    + apply canon_sorted.
    + intros Hw. apply in_group in Hw. apply (agg_group_iff D); auto.
    + intros Hw. apply in_group. apply (agg_group_iff D); auto.
  - intros [k [l [[v Hv] [Hs [Hmem ->]]]]]. exists k. split.
    + apply in_map_iff. exists (k, v). split; auto. apply (agg_group_iff D); auto.
    + assert (Hl : l = group (agg_pairs d r e) k).
      { apply sorted_unique; [exact Hs | apply canon_sorted |].
        intros w. rewrite Hmem, in_group. apply (agg_group_iff D); auto. }
      rewrite Hl. reflexivity.
Qed.

Theorem apply_rule_iff : forall D r d f,
  check_rule D r = true ->
  In f (apply_rule d r) <-> consequence (in_db d) r f.
Proof.
  unfold apply_rule, consequence. intros D r d f Hc.
  destruct (ragg r) as [e|] eqn:Hagg;
    [apply (apply_agg_iff D) | apply (apply_plain_iff D)]; auto.
Qed.

Lemma consequence_head : forall P r f, consequence P r f -> fst f = head r.
Proof.
  unfold consequence. intros P r f H. destruct (ragg r).
  - destruct H as [k [l [_ [_ [_ ->]]]]]. reflexivity.
  - destruct H as [s [vs [_ [_ ->]]]]. reflexivity.
Qed.

Lemma body_transfer : forall P Q ls s,
  (forall x ps vs, In (LPos x ps) ls -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) ls -> Q (x, vs) -> P (x, vs)) ->
  Forall (holds P s) ls -> Forall (holds Q s) ls.
Proof.
  intros P Q ls s Hpos Hneg Hall.
  rewrite Forall_forall in *. intros l Hl. specialize (Hall l Hl).
  destruct l; simpl in *; auto.
  - destruct Hall as [ws [Hw Hm]]. exists ws. eauto.
  - intros [ws [Hw Hm]]. apply Hall. exists ws. eauto.
Qed.

(** Consequences only depend on the relations a rule reads: positively read
    relations may grow, negatively read ones may shrink, and an aggregating
    rule needs every relation it reads to stay the same. *)
Lemma consequence_transfer : forall P Q r f,
  (forall x ps vs, In (LPos x ps) (body r) -> P (x, vs) -> Q (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> Q (x, vs) -> P (x, vs)) ->
  (ragg r <> None -> forall x ps vs,
     In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> (P (x, vs) <-> Q (x, vs))) ->
  consequence P r f -> consequence Q r f.
Proof.
  unfold consequence. intros P Q r f Hpos Hneg Hagg H.
  destruct (ragg r) as [e|].
  - assert (Hne : Some e <> None) by discriminate.
    assert (Hiff : forall s, Forall (holds P s) (body r) <-> Forall (holds Q s) (body r)).
    { intros s. split; apply body_transfer; intros x ps vs Hl Hx;
        apply (Hagg Hne x ps vs); auto. }
    assert (Hg : forall k v, agg_group P r e k v <-> agg_group Q r e k v).
    { intros k v. unfold agg_group. split; intros [s [Hb Hrest]]; exists s;
        split; auto; apply Hiff; auto. }
    destruct H as [k [l [[v Hv] [Hs [Hmem Hf]]]]].
    exists k, l. repeat split; auto.
    + exists v. apply Hg. auto.
    + intros Hw. apply Hg, Hmem, Hw.
    + intros Hw. apply Hmem, Hg, Hw.
  - destruct H as [s [vs [Hall [Hvs Hf]]]].
    exists s, vs. split; auto. eapply body_transfer; eauto.
Qed.

(** ** Least models of a stratum *)

Definition sub (P Q : fset) : Prop := forall f, P f -> Q f.
Definition same (P Q : fset) : Prop := forall f, P f <-> Q f.

Definition closed (rs : list rule) (P : fset) : Prop :=
  forall r f, In r rs -> consequence P r f -> P f.

(** Everything beyond the base is a fact of a relation the stratum defines. *)
Definition framed (rs : list rule) (B P : fset) : Prop :=
  forall f, P f -> B f \/ In (fst f) (heads rs).

Definition least_model (rs : list rule) (B M : fset) : Prop :=
  sub B M /\ closed rs M /\ framed rs B M /\
  (forall M', sub B M' -> closed rs M' -> framed rs B M' -> sub M M').

Definition rules_ok (D : list reldecl) (rs : list rule) : Prop :=
  forall r, In r rs -> check_rule D r = true.

(** A stratum never negates a relation it defines itself, and its aggregating
    rules read none of its own relations. *)
Definition neg_frozen (rs : list rule) : Prop :=
  forall r x ps, In r rs ->
    (In (LNeg x ps) (body r) \/ (ragg r <> None /\ In (LPos x ps) (body r))) ->
    ~ In x (heads rs).

Lemma frozen_neg : forall rs r x ps,
  neg_frozen rs -> In r rs -> In (LNeg x ps) (body r) -> ~ In x (heads rs).
Proof. intros rs r x ps Hfz Hr Hl. apply (Hfz r x ps Hr). auto. Qed.

Lemma frozen_agg : forall rs r x ps,
  neg_frozen rs -> In r rs -> ragg r <> None ->
  In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> ~ In x (heads rs).
Proof. intros rs r x ps Hfz Hr Ha [Hl | Hl]; apply (Hfz r x ps Hr); auto. Qed.

Lemma least_model_unique : forall rs B M1 M2,
  least_model rs B M1 -> least_model rs B M2 -> same M1 M2.
Proof.
  intros rs B M1 M2 [HB1 [HC1 [HF1 Hmin1]]] [HB2 [HC2 [HF2 Hmin2]]] f.
  split; [apply Hmin1 | apply Hmin2]; auto.
Qed.

Lemma least_model_base : forall rs B B' M,
  same B B' -> least_model rs B M -> least_model rs B' M.
Proof.
  intros rs B B' M HS [HB [HC [HF Hmin]]].
  repeat split; auto.
  - intros f Hf. apply HB, HS, Hf.
  - intros f Hf. destruct (HF f Hf) as [H | H]; [left; apply HS |]; auto.
  - intros M' HB' HC' HF'. apply Hmin; auto.
    + intros f Hf. apply HB', HS, Hf.
    + intros f Hf. destruct (HF' f Hf) as [H | H]; [left; apply HS |]; auto.
Qed.

(** Every fact of a least model is in the base or derived by a rule. *)
Theorem least_model_supported : forall rs B M,
  neg_frozen rs -> least_model rs B M ->
  forall f, M f -> B f \/ exists r, In r rs /\ consequence M r f.
Proof.
  intros rs B M Hfz [HB [HC [HF Hmin]]].
  set (M' := fun f => B f \/ exists r, In r rs /\ consequence M r f).
  apply (Hmin M').
  - intros f Hf. left. auto.
  - intros r f Hr Hcons. right. exists r. split; auto.
    assert (HM'M : forall g, M' g -> M g).
    { intros g [H | [r' [Hr' H]]]; [apply HB | eapply HC]; eauto. }
    eapply consequence_transfer; [| | | exact Hcons].
    + intros x ps vs _ H. apply HM'M. auto.
    + intros x ps vs Hneg Hm. destruct (HF _ Hm) as [H | H].
      * left. auto.
      * exfalso. eapply frozen_neg; eauto.
    + intros Ha x ps vs Hl. split; [apply HM'M |].
      intros Hm. destruct (HF _ Hm) as [H | H].
      * left. auto.
      * exfalso. eapply frozen_agg; eauto.
  - intros f [H | [r [Hr H]]]; [left | right]; auto.
    apply consequence_head in H. rewrite H. apply in_map. auto.
Qed.

(** ** Database lemmas *)

(** ** The evaluator's fixpoint is the least model *)

(** In a stratum that reads none of its own relations, nothing it defines
    feeds back into its rules. *)
Lemma no_own_reads : forall rs r x ps,
  reads_own rs = false -> In r rs ->
  In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> ~ In x (heads rs).
Proof.
  intros rs r x ps Hro Hr Hl Hx.
  assert (Hmem : mem x (heads rs) = true).
  { unfold mem. apply existsb_exists. exists x. rewrite String.eqb_refl. auto. }
  assert (H : reads_own rs = true).
  { unfold reads_own. apply existsb_exists. exists r. split; auto.
    apply existsb_exists. destruct Hl as [Hl | Hl]; eexists; split; eauto; simpl; auto. }
  congruence.
Qed.

Lemma saturate_ref_least : forall D rs B fuel d M,
  rules_ok D rs -> neg_frozen rs ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  saturate_ref fuel rs d = Some M ->
  sub (in_db d) (in_db M) /\ closed rs (in_db M) /\ framed rs (in_db B) (in_db M) /\
  (forall M', sub (in_db B) M' -> closed rs M' -> framed rs (in_db B) M' ->
              sub (in_db d) M' -> sub (in_db M) M').
Proof.
  induction fuel as [|n IH]; intros d M Hok Hfz HBd HFd Hs; simpl in Hs; try discriminate.
  destruct (apply_all_spec d rs d) as [Hall [Hunch _]].
  destruct (apply_all d rs d) as [d' ch] eqn:Eaa. simpl in Hall, Hunch.
  assert (Hdd' : sub (in_db d) (in_db d')) by (intros f Hf; apply Hall; auto).
  assert (Hnew : forall f, In f d' -> In f d \/ exists r, In r rs /\ In f (apply_rule d r)).
  { intros f Hf. apply Hall in Hf as [Hf | Hf]; auto.
    right. apply in_flat_map in Hf. auto. }
  assert (HFd' : framed rs (in_db B) (in_db d')).
  { intros f Hf. destruct (Hnew f Hf) as [H | [r [Hr H]]]; auto.
    right. rewrite (apply_rule_head _ _ _ H). apply in_map. auto. }
  (* One round never leaves any model above [d]. *)
  assert (Hstep : forall M', sub (in_db B) M' -> closed rs M' -> framed rs (in_db B) M' ->
                             sub (in_db d) M' -> sub (in_db d') M').
  { intros M' HB' HC' HF' Hd' f Hf. destruct (Hnew f Hf) as [H | [r [Hr H]]]; auto.
    apply (apply_rule_iff D r d f (Hok r Hr)) in H.
    apply (HC' r f Hr).
    eapply consequence_transfer; [| | | exact H].
    + intros x ps vs _ Hx. auto.
    + intros x ps vs Hneg Hx. destruct (HF' _ Hx) as [Hb | Hh].
      * apply HBd. auto.
      * exfalso. eapply frozen_neg; eauto.
    + intros Ha x ps vs Hl. split; auto.
      intros Hx. destruct (HF' _ Hx) as [Hb | Hh].
      * apply HBd. auto.
      * exfalso. eapply frozen_agg; eauto. }
  destruct (reads_own rs) eqn:Hro; simpl in Hs.
  2: { (* non-recursive stratum: one round is the fixpoint *)
    inversion Hs; subst M.
    split; [exact Hdd' |]. split; [| split; [exact HFd' | intros M' HB' HC' HF' Hd'; apply Hstep; auto]].
    intros r f Hr Hcons.
    assert (Hsame : forall x ps vs, In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) ->
                                    (in_db d' (x, vs) <-> in_db d (x, vs))).
    { intros x ps vs Hl. split; [| apply Hdd'].
      intros Hx. destruct (Hnew _ Hx) as [H | [r' [Hr' H]]]; auto.
      exfalso. apply (no_own_reads rs r x ps Hro Hr Hl).
      apply apply_rule_head in H. simpl in H. rewrite H. apply in_map. auto. }
    assert (Hc : consequence (in_db d) r f).
    { eapply consequence_transfer; [| | | exact Hcons].
      - intros x ps vs Hl Hx. apply (Hsame x ps vs); auto.
      - intros x ps vs Hl Hx. apply (Hsame x ps vs); auto.
      - intros _ x ps vs Hl. apply Hsame with (ps := ps); auto. }
    apply (apply_rule_iff D r d f (Hok r Hr)) in Hc.
    apply Hall. right. apply in_flat_map. eauto. }
  destruct ch.
  2: { inversion Hs; subst M.
    repeat split; auto.
    + intros f H; exact H.
    + intros r f Hr Hcons. apply (apply_rule_iff D r d f (Hok r Hr)) in Hcons.
      apply Hunch; auto. apply in_flat_map. eauto. }
  - destruct (IH d' M Hok Hfz (fun f H => Hdd' f (HBd f H)) HFd' Hs)
      as [Hsub [HC [HF Hmin]]].
    split; [intros f Hf; apply Hsub, Hdd', Hf |].
    split; [exact HC |]. split; [exact HF |].
    intros M' HB' HC' HF' Hd'. apply Hmin; auto.
Qed.

Lemma saturate_least : forall D rs B fuel d M,
  rules_ok D rs -> neg_frozen rs ->
  sub (in_db B) (in_db d) -> framed rs (in_db B) (in_db d) ->
  saturate fuel rs d = Some M ->
  sub (in_db d) (in_db M) /\ closed rs (in_db M) /\ framed rs (in_db B) (in_db M) /\
  (forall M', sub (in_db B) M' -> closed rs M' -> framed rs (in_db B) M' ->
              sub (in_db d) M' -> sub (in_db M) M').
Proof. intros. rewrite saturate_eq in *. eapply saturate_ref_least; eauto. Qed.

Theorem saturate_least_model : forall D rs fuel B M,
  rules_ok D rs -> neg_frozen rs -> saturate fuel rs B = Some M ->
  least_model rs (in_db B) (in_db M).
Proof.
  intros D rs fuel B M Hok Hfz Hs.
  assert (Hrefl : sub (in_db B) (in_db B)) by (intros f H; exact H).
  destruct (saturate_least D rs B fuel B M Hok Hfz Hrefl) as [HB [HC [HF Hmin]]];
    [intros f H; auto | exact Hs |].
  split; [exact HB |]. split; [exact HC |]. split; [exact HF |].
  intros M' HB' HC' HF'. apply Hmin; auto.
Qed.

(** ** Programs: strata in order *)

Inductive strata_model : list (list rule) -> fset -> fset -> Prop :=
| sm_nil : forall B M, same B M -> strata_model [] B M
| sm_cons : forall s ss B M1 M,
    least_model s B M1 -> strata_model ss M1 M -> strata_model (s :: ss) B M.

Lemma strata_model_base : forall ss B B' M,
  same B B' -> strata_model ss B M -> strata_model ss B' M.
Proof.
  intros ss B B' M HS H. inversion H; subst.
  - constructor. intros f. rewrite <- (HS f). auto.
  - econstructor; eauto using least_model_base.
Qed.

Theorem strata_model_unique : forall ss B M1 M2,
  strata_model ss B M1 -> strata_model ss B M2 -> same M1 M2.
Proof.
  intros ss B M1 M2 H1. revert M2.
  induction H1 as [B M HS | s ss B N1 M Hl Hm IH]; intros M2 H2; inversion H2; subst.
  - intros f. rewrite <- (HS f). auto.
  - apply IH. eapply strata_model_base; [| eassumption].
    intros f. symmetry. eapply least_model_unique; eassumption.
Qed.

Definition strata_ok (D : list reldecl) (ss : list (list rule)) : Prop :=
  Forall (fun s => rules_ok D s /\ neg_frozen s) ss.

Theorem run_strata_model : forall D fuel ss B M,
  strata_ok D ss -> run_strata fuel ss B = Some M ->
  strata_model ss (in_db B) (in_db M).
Proof.
  intros D fuel ss. induction ss as [|s ss IH]; intros B M Hok Hr; simpl in Hr.
  - inversion Hr; subst. constructor. intros f. tauto.
  - inversion Hok as [|s' ss' [Hrs Hfz] Hok']; subst.
    destruct (saturate fuel s B) as [M1|] eqn:Hs; try discriminate.
    econstructor; eauto using saturate_least_model.
Qed.

(* [mem_In] is [Safety.mem_In]. *)

Lemma wf_strata_ok : forall p, wf_prog p = true -> strata_ok (decls p) (strata p).
Proof.
  unfold wf_prog. intros p Hwf.
  repeat rewrite andb_true_iff in Hwf. destruct Hwf as [[[[Hnow _] _] _] Hstrat].
  rewrite forallb_forall in Hnow.
  induction (strata p) as [|s ss IH]; constructor; simpl in Hstrat, Hnow;
    apply andb_true_iff in Hstrat as [Hs Hss].
  - split.
    + intros r Hr. apply Hnow. apply in_or_app. auto.
    + intros r x ps Hr Hl Hx. rewrite forallb_forall in Hs.
      specialize (Hs r Hr). unfold strat_ok_rule in Hs. rewrite forallb_forall in Hs.
      apply mem_In in Hx.
      destruct Hl as [Hl | [Ha Hl]]; specialize (Hs _ Hl); simpl in Hs;
        apply andb_true_iff in Hs as [_ Hs].
      * apply negb_true_iff in Hs. congruence.
      * unfold generative in Hs. destruct (ragg r); [| congruence].
        rewrite orb_true_r in Hs. simpl in Hs. apply negb_true_iff in Hs. congruence.
  - apply IH; auto. intros r Hr. apply Hnow. apply in_or_app. auto.
Qed.

(** ** Ticks *)

(** The declarative meaning of one tick: [M] is the model of the strata over
    the inputs and current state; outputs are its output facts; the next state
    is what the [@next] rules derive from [M]. *)
Definition tick_spec (p : prog) (st inp st' out : db) : Prop :=
  exists M, strata_model (strata p) (fun f => In f inp \/ In f st) M /\
    (forall f, In f out <-> M f /\ has_role (decls p) Output f = true) /\
    (forall f, In f st' <-> exists r, In r (next_rules p) /\ consequence M r f).

Theorem tick_correct : forall fuel p st inp st' out,
  wf_prog p = true -> tick fuel p st inp = Some (st', out) ->
  tick_spec p st inp st' out.
Proof.
  intros fuel p st inp st' out Hwf Ht. rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr;
    try discriminate.
  inversion Ht; subst st' out; clear Ht. rewrite outputs_eq.
  assert (Hnext : rules_ok (decls p) (next_rules p)).
  { unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
    destruct Hwf as [[[[_ _] Hn] _] _]. rewrite forallb_forall in Hn. auto. }
  exists (in_db d). split; [| split; intros f; split].
  - eapply strata_model_base; [| eapply run_strata_model; eauto using wf_strata_ok].
    intros f. unfold in_db. split.
    + intros Hf. apply in_add_facts in Hf. exact Hf.
    + intros [Hf | Hf]; [apply add_facts_in | apply add_facts_keep]; auto.
  - intros Hf. apply filter_In in Hf. exact Hf.
  - intros [Hf Hro]. apply filter_In. auto.
  - intros Hf. apply (proj1 (apply_all_spec d (next_rules p) [])) in Hf as [[] | Hf].
    apply in_flat_map in Hf as [r [Hrn Hf]].
    exists r. split; auto. apply (apply_rule_iff (decls p)); auto.
  - intros [r [Hrn Hf]]. apply (proj1 (apply_all_spec d (next_rules p) [])). right.
    apply in_flat_map. exists r. split; auto. apply (apply_rule_iff (decls p)); auto.
Qed.

(** The declarative semantics leaves no freedom: any two results agree as sets. *)
Theorem tick_spec_functional : forall p st inp st1 out1 st2 out2,
  tick_spec p st inp st1 out1 -> tick_spec p st inp st2 out2 ->
  same (in_db st1) (in_db st2) /\ same (in_db out1) (in_db out2).
Proof.
  intros p st inp st1 out1 st2 out2 [M1 [Hm1 [Ho1 Hs1]]] [M2 [Hm2 [Ho2 Hs2]]].
  pose proof (strata_model_unique _ _ _ _ Hm1 Hm2) as HM.
  assert (Hc : forall r f, consequence M1 r f <-> consequence M2 r f).
  { intros r f. split; apply consequence_transfer; intros; try apply HM; auto;
      symmetry; apply HM. }
  split; intros f; unfold in_db.
  - rewrite Hs1, Hs2. split; intros [r [Hr H]]; exists r; split; auto; apply Hc; auto.
  - rewrite Ho1, Ho2, (HM f). tauto.
Qed.
