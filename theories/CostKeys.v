(** * CostKeys: structural functional dependencies for cost analysis

    A key fixes some head variables. A lookup whose key is fixed determines
    all its pattern variables; repeated passes propagate this information.
    Once every head expression is determined, the proposed key is sound.
    Guards may discard solutions but cannot introduce ambiguity. Bindings
    propagate dependencies only when their inputs and outputs are preserved;
    list generators are conservatively excluded from these certificates. *)
From Stdlib Require Import String List Bool Arith Lia.
From OC Require Import Props Types Order Expr Rules Safety Ivm Incr Plan Bound CostRmap CostPlan CostIx CostRule.
Import ListNotations.
Set Default Timeout 120.

Definition dep_pat (known : list string) (p : pat) : bool :=
  match p with PVar x => mem x known | PConst _ => true | PWild => false end.
Definition dep_lookup (kz : rel -> list (list nat)) (known : list string) (r : rel) (ps : list pat) : bool :=
  existsb (fun K => forallb (fun j => match nth_error ps j with Some p => dep_pat known p | None => false end) K) (kz r).
Fixpoint dep_pass (kz : rel -> list (list nat)) (known : list string) (ls : list literal) : list string :=
  match ls with
  | [] => known
  | LPos r ps :: rest => dep_pass kz (if dep_lookup kz known r ps then pat_vars ps ++ known else known) rest
  | LBind x e :: rest => dep_pass kz (if escoped known e then x :: known else known) rest
  | _ :: rest => dep_pass kz known rest
  end.
Fixpoint dep_close (fuel : nat) (kz : rel -> list (list nat)) (known : list string) (ls : list literal) : list string :=
  match fuel with 0 => known | S n => dep_close n kz (dep_pass kz known ls) ls end.
Definition dep_seed (es : list expr) (K : list nat) : list string :=
  flat_map (fun j => match nth_error es j with Some (EVar x) => [x] | _ => [] end) K.
Fixpoint dep_plain (ls : list literal) : bool :=
  match ls with
  | [] => true
  | LPos _ ps :: rest => forallb (nob rest) (pat_vars ps) && dep_plain rest
  | LBind x e :: rest => nob rest x && forallb (nob ls) (tx_fv [] e) && dep_plain rest
  | LNeg _ _ :: rest | LGuard _ :: rest => dep_plain rest
  | LIn _ _ :: _ => false
  end.
Fixpoint dep_one (kz : rel -> list (list nat)) (known : list string) (ls : list literal) : bool :=
  match ls with
  | [] => true
  | LPos r ps :: rest => dep_lookup kz known r ps && dep_one kz (pat_vars ps ++ known) rest
  | LNeg _ _ :: rest | LGuard _ :: rest => dep_one kz known rest
  | LBind x _ :: rest => dep_one kz (x :: known) rest
  | LIn _ _ :: _ => false
  end.
Definition dep_rule (kz : rel -> list (list nat)) (r : rule) (K : list nat) : bool :=
  match ragg r, copy_of r with
  | None, None => dep_one kz [] (body r) || (dep_plain (body r) &&
      forallb (escoped (dep_close (length (body r)) kz (dep_seed (head_args r) K) (body r))) (head_args r))
  | _, _ => false
  end.

Definition dep_head (kz : rel -> list (list nat)) (rs : list rule) (h : rel) (K : list nat) : bool :=
  match filter (fun r => String.eqb (head r) h) rs with
  | [r] => dep_rule kz r K
  | _ => false
  end.

Lemma dep_head_spec : forall kz rs h K, dep_head kz rs h K = true ->
  exists r, (forall r', In r' rs -> head r' = h -> r' = r) /\ dep_rule kz r K = true.
Proof.
  intros kz rs h K H. unfold dep_head in H.
  destruct (filter (fun r => String.eqb (head r) h) rs) as [|r [|r2 rest]] eqn:Ef; try discriminate.
  exists r. split; [| exact H]. intros r' Hr Eh.
  assert (Hin : In r' (filter (fun r => String.eqb (head r) h) rs)) by
    (apply filter_In; split; [exact Hr | apply String.eqb_eq, Eh]).
  rewrite Ef in Hin. destruct Hin as [<- | []]. reflexivity.
Qed.

Definition dep_bound (known : list string) (E : env) : Prop :=
  forall x, In x known -> exists v, lookup E x = Some v.

Lemma dep_bound_cons : forall known E x v, dep_bound known E -> dep_bound (x :: known) ((x,v) :: E).
Proof.
  intros known E x v H y Hy. cbn [lookup]. destruct (String.eqb y x) eqn:Ey; [eauto |].
  destruct Hy as [<- | Hy]; [rewrite String.eqb_refl in Ey; discriminate | apply H, Hy].
Qed.

Lemma dep_bound_match : forall known E ps vs E', dep_bound known E -> match_pats E ps vs = Some E' ->
  dep_bound (pat_vars ps ++ known) E'.
Proof.
  intros known E ps vs E' H Em y Hy. apply in_app_or in Hy as [Hy | Hy].
  - assert (Hin : In (PVar y) ps).
    { clear -Hy. induction ps as [|p ps IH]; cbn [pat_vars] in Hy; [contradiction |].
      destruct p; cbn in Hy; try (right; apply IH, Hy). destruct Hy as [<- | Hy]; [left; reflexivity | right; apply IH, Hy]. }
    apply In_nth_error in Hin as [j Hj]. destruct (match_pats_at _ _ _ _ Em j y Hj) as [v [_ Hv]]. eauto.
  - destruct (H y Hy) as [v Hv]. exists v. exact (match_pats_keep _ _ _ _ Em y v Hv).
Qed.

Lemma dep_one_unique : forall ls kz known m rels srels E E1 E2,
  dep_one kz known ls = true -> dep_bound known E -> rm_wfs m -> kfun kz m ->
  (forall r ps, In (LPos r ps) ls -> In r srels) ->
  In E1 (eval_body_ix rels srels (mk_index m []) [] ls E) ->
  In E2 (eval_body_ix rels srels (mk_index m []) [] ls E) -> E1 = E2.
Proof.
  induction ls as [|l ls IH]; intros kz known m rels srels E E1 E2 H Hbound W Hk Hr H1 H2.
  - cbn [eval_body_ix] in H1, H2. destruct H1 as [<- | []]. destruct H2 as [<- | []]. reflexivity.
  - assert (Hrt : forall r ps, In (LPos r ps) ls -> In r srels) by (intros r ps Hin; apply (Hr r ps); right; exact Hin).
    destruct l as [r ps | r ps | x e | e | x e]; cbn [dep_one] in H; cbn [eval_body_ix] in H1, H2; try discriminate.
    + apply andb_true_iff in H as [Hl H].
      apply in_flat_map in H1 as [f [Hf H1]]. apply in_flat_map in H2 as [g [Hg H2]].
      destruct (String.eqb (fst f) r); [| contradiction]. destruct (String.eqb (fst g) r); [| contradiction].
      destruct (match_pats E ps (snd f)) as [F|] eqn:Ef; [| contradiction].
      destruct (match_pats E ps (snd g)) as [G|] eqn:Eg; [| contradiction].
      assert (Ff : In f (rm_get m (VStr r))) by (eapply cands_sub; [exact W | apply mem_iff; apply (Hr r ps); left; reflexivity | exact Hf]).
      assert (Fg : In g (rm_get m (VStr r))) by (eapply cands_sub; [exact W | apply mem_iff; apply (Hr r ps); left; reflexivity | exact Hg]).
      assert (Efg : f = g).
      { unfold dep_lookup in Hl. apply existsb_exists in Hl as [K [HK HKp]]. apply (Hk r K f g HK Ff Fg).
        unfold kproj. apply map_ext_in. intros j Hj. rewrite forallb_forall in HKp. specialize (HKp j Hj).
        destruct (nth_error ps j) as [p|] eqn:Ep; [| discriminate].
        assert (Bp : exists v, pbound E p = Some v).
        { destruct p as [y | | v]; cbn [dep_pat pbound] in *; [| discriminate | eauto].
          apply Hbound, mem_In, HKp. }
        destruct Bp as [v Hv]. exact (eq_trans (match_at ps E (snd f) F j p v Ef Ep Hv)
          (eq_sym (match_at ps E (snd g) G j p v Eg Ep Hv))). }
      subst g. rewrite Ef in Eg. injection Eg as <-. eapply IH; eauto using dep_bound_match.
    + destruct (existsb _ _); [contradiction | eapply IH; eauto].
    + destruct (eval E e) as [v|]; [eapply IH; eauto using dep_bound_cons | contradiction].
    + destruct (eval E e) as [[|b| | | | | | |]|]; try contradiction. destruct b; [eapply IH; eauto | contradiction].
Qed.

(** A final solution agrees with every positive literal it matched. *)
Definition dep_matches (E : env) (ps : list pat) (vs : list value) : Prop :=
  forall j p, nth_error ps j = Some p ->
    match p with
    | PVar x => exists v, nth_error vs j = Some v /\ lookup E x = Some v
    | PConst v => nth_error vs j = Some v
    | PWild => True
    end.

Lemma match_pats_const : forall ps vs E E' j v,
  match_pats E ps vs = Some E' -> nth_error ps j = Some (PConst v) -> nth_error vs j = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' j v H Hj; [destruct j; discriminate |].
  destruct vs as [|w vs]; cbn [match_pats] in H; [discriminate |].
  destruct j as [|j]; cbn [nth_error] in Hj |- *.
  - injection Hj as ->. destruct (value_eqb v w) eqn:Ev; [apply value_eqb_eq in Ev; congruence | discriminate].
  - destruct p as [x | | c].
    + destruct (lookup E x); [destruct (value_eqb v0 w); [| discriminate] |]; eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (value_eqb c w); [| discriminate]. eapply IH; eauto.
Qed.

Lemma dep_plain_tail : forall l ls, dep_plain (l :: ls) = true -> dep_plain ls = true.
Proof.
  intros l ls H. destruct l; cbn [dep_plain] in H; repeat rewrite andb_true_iff in H; tauto || discriminate.
Qed.

Lemma dep_solution : forall rels srels ix d ls E E' r ps,
  dep_plain ls = true -> In E' (eval_body_ix rels srels ix d ls E) -> In (LPos r ps) ls ->
  exists Ef f, In f (Rules.cands rels srels ix d Ef r ps) /\ dep_matches E' ps (snd f).
Proof.
  induction ls as [|l ls IH]; intros E E' r ps Hp Hin Hl; [contradiction |].
  pose proof (dep_plain_tail l ls Hp) as Ht.
  destruct l as [x qs | x qs | x e | e | x e]; cbn [eval_body_ix] in Hin.
  - apply in_flat_map in Hin as [f [Hf Hin]]. destruct (String.eqb (fst f) x); [| contradiction].
    destruct (match_pats E qs (snd f)) as [E1|] eqn:Em; [| contradiction].
    destruct Hl as [El | Hl]; [| exact (IH E1 E' r ps Ht Hin Hl)].
    injection El as -> ->. exists E, f. split; [exact Hf |].
    intros j p Hj. destruct p as [y | | v]; [| exact I | eapply match_pats_const; eauto].
    destruct (match_pats_at _ _ _ _ Em j y Hj) as [v [Hv HE]]. exists v. split; [exact Hv |].
    eapply ebix_keep; [exact Hin | | exact HE].
    cbn [dep_plain] in Hp. apply andb_true_iff in Hp as [Hvars _].
    apply nob_spec. rewrite forallb_forall in Hvars. apply Hvars.
    clear -Hj. revert j Hj. induction ps as [|p ps IH]; intros j Hj; destruct j; cbn [nth_error] in Hj; try discriminate.
    + injection Hj as ->. cbn [pat_vars]. left; reflexivity.
    + destruct p; cbn [pat_vars]; [right | |]; eapply IH; exact Hj.
  - destruct Hl as [El | Hl]; [discriminate |]. destruct (existsb _ _); [contradiction | eapply IH; eauto].
  - destruct Hl as [El | Hl]; [discriminate |]. destruct (eval E e); [eapply IH; eauto | contradiction].
  - destruct Hl as [El | Hl]; [discriminate |]. destruct (eval E e) as [[|b| | | | | | |]|]; try contradiction.
    destruct b; [eapply IH; eauto | contradiction].
  - cbn [dep_plain] in Hp. discriminate.
Qed.

Definition dep_equations (ls : list literal) (E : env) : Prop :=
  forall x e, In (LBind x e) ls -> exists v, eval E e = Some v /\ lookup E x = Some v.

Lemma dep_equations_solution : forall rels srels ix d ls E E',
  dep_plain ls = true -> In E' (eval_body_ix rels srels ix d ls E) -> dep_equations ls E'.
Proof.
  induction ls as [|l ls IH]; intros E E' Hp Hin x e Hl; [contradiction |].
  pose proof (dep_plain_tail l ls Hp) as Ht.
  destruct l as [r ps | r ps | y a | a | y a]; cbn [eval_body_ix] in Hin.
  - destruct Hl as [El | Hl]; [discriminate |]. apply in_flat_map in Hin as [f [_ Hin]].
    destruct (String.eqb (fst f) r); [| contradiction]. destruct (match_pats E ps (snd f)); [eapply IH; eauto | contradiction].
  - destruct Hl as [El | Hl]; [discriminate |]. destruct (existsb _ _); [contradiction | eapply IH; eauto].
  - destruct (eval E a) as [v|] eqn:Ea; [| contradiction]. destruct Hl as [El | Hl]; [| eapply IH; eauto].
    injection El as -> ->. cbn [dep_plain] in Hp. apply andb_true_iff in Hp as [Hp _]. apply andb_true_iff in Hp as [Hx Hfv].
    exists v. split.
    + eapply eval_fv_mono with (B := []) (E := E); [exact Ea | intros ? [] |].
      intros z w Hz Hw. rewrite forallb_forall in Hfv. specialize (Hfv z Hz).
      eapply ebix_keep with (ls := LBind x e :: ls) (E := E); [cbn [eval_body_ix]; rewrite Ea; exact Hin | apply nob_spec, Hfv | exact Hw].
    + eapply ebix_keep; [exact Hin | apply nob_spec, Hx |]. cbn [lookup]. rewrite String.eqb_refl. reflexivity.
  - destruct Hl as [El | Hl]; [discriminate |]. destruct (eval E a) as [[|b| | | | | | |]|]; try contradiction.
    destruct b; [eapply IH; eauto | contradiction].
  - cbn [dep_plain] in Hp. discriminate.
Qed.

Definition dep_sources (ls : list literal) (m : rmap) (E : env) : Prop :=
  forall r ps, In (LPos r ps) ls -> exists f, In f (rm_get m (VStr r)) /\ dep_matches E ps (snd f).

Lemma dep_sources_solution : forall r m E,
  rm_wfs m -> dep_plain (body r) = true ->
  In E (eval_body_ix (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) []) ->
  dep_sources (body r) m E.
Proof.
  intros r m E W Hp HE x ps Hl.
  destruct (dep_solution _ _ _ _ _ _ _ _ _ Hp HE Hl) as [Ef [f [Hf Hm]]].
  exists f. split; [| exact Hm]. eapply cands_sub; [exact W | apply mem_iff; eapply body_rels_pos; exact Hl | exact Hf].
Qed.

Lemma dep_lookup_agree : forall kz known r ps m E1 E2,
  dep_lookup kz known r ps = true -> kfun kz m -> agree known E1 E2 ->
  (exists f, In f (rm_get m (VStr r)) /\ dep_matches E1 ps (snd f)) ->
  (exists f, In f (rm_get m (VStr r)) /\ dep_matches E2 ps (snd f)) ->
  agree (pat_vars ps ++ known) E1 E2.
Proof.
  intros kz known r ps m E1 E2 Hk Hfun Ha [f [Hf Hmf]] [g [Hg Hmg]].
  unfold dep_lookup in Hk. apply existsb_exists in Hk as [K [HK Hkp]].
  assert (Eq : f = g).
  { apply (Hfun r K f g HK Hf Hg). unfold kproj. apply map_ext_in. intros j Hj.
    rewrite forallb_forall in Hkp. specialize (Hkp j Hj).
    destruct (nth_error ps j) as [p|] eqn:Ep; [| discriminate].
    specialize (Hmf j p Ep). specialize (Hmg j p Ep).
    destruct p as [x | | v]; cbn [dep_pat] in Hkp; [| discriminate | congruence].
    destruct Hmf as [v [Hv Hev]]. destruct Hmg as [w [Hw Hew]].
    specialize (Ha x (proj1 (mem_In _ _) Hkp)). congruence. }
  subst g. intros y Hy. apply in_app_or in Hy as [Hy | Hy]; [| exact (Ha y Hy)].
  assert (Hin : In (PVar y) ps).
  { clear -Hy. induction ps as [|p ps IH]; cbn [pat_vars] in Hy; [contradiction |].
    destruct p; cbn in Hy; try (right; apply IH, Hy). destruct Hy as [<- | Hy]; [left; reflexivity | right; apply IH, Hy]. }
  apply In_nth_error in Hin as [j Hj]. destruct (Hmf j (PVar y) Hj) as [v [Hv H1]].
  destruct (Hmg j (PVar y) Hj) as [w [Hw H2]]. congruence.
Qed.

Lemma dep_pass_agree : forall ls all kz known m E1 E2,
  (forall l, In l ls -> In l all) -> kfun kz m -> dep_sources all m E1 -> dep_sources all m E2 ->
  dep_equations all E1 -> dep_equations all E2 ->
  agree known E1 E2 -> agree (dep_pass kz known ls) E1 E2.
Proof.
  induction ls as [|l ls IH]; intros all kz known m E1 E2 Hsub Hk H1 H2 B1 B2 Ha; [exact Ha |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [dep_pass]; apply (IH all kz _ m); try assumption; try (intros l Hl; apply Hsub; right; exact Hl).
  - destruct (dep_lookup kz known r ps) eqn:Hdep; [| exact Ha].
    eapply dep_lookup_agree; eauto; [apply H1 | apply H2]; apply Hsub; left; reflexivity.
  - destruct (escoped known e) eqn:He; [| exact Ha].
    destruct (B1 x e (Hsub _ (or_introl eq_refl))) as [v [Hv Hx]].
    destruct (B2 x e (Hsub _ (or_introl eq_refl))) as [w [Hw Hy]].
    pose proof (Ivm.eval_agree e known E1 E2 He Ha) as Eq.
    intros z [<- | Hz]; [congruence | apply Ha, Hz].
Qed.

Lemma dep_close_agree : forall fuel kz known ls m E1 E2,
  kfun kz m -> dep_sources ls m E1 -> dep_sources ls m E2 ->
  dep_equations ls E1 -> dep_equations ls E2 ->
  agree known E1 E2 -> agree (dep_close fuel kz known ls) E1 E2.
Proof.
  induction fuel as [|n IH]; intros kz known ls m E1 E2 Hk H1 H2 B1 B2 Ha; [exact Ha |].
  cbn [dep_close]. eapply IH; eauto. eapply dep_pass_agree; eauto.
Qed.

Lemma dep_seed_agree : forall es K E1 E2 vs1 vs2,
  eval_exprs E1 es = Some vs1 -> eval_exprs E2 es = Some vs2 ->
  kproj K vs1 = kproj K vs2 -> agree (dep_seed es K) E1 E2.
Proof.
  intros es K E1 E2 vs1 vs2 H1 H2 Hp x Hx. unfold dep_seed in Hx.
  apply in_flat_map in Hx as [j [Hj Hx]]. destruct (nth_error es j) as [e|] eqn:He; [| contradiction].
  destruct e; try contradiction. destruct Hx as [<- | []].
  assert (Hlen : j < length vs1) by (rewrite (eval_exprs_len _ _ _ H1); apply nth_error_Some; rewrite He; discriminate).
  destruct (nth_error vs1 j) as [v|] eqn:Hv; [| apply nth_error_None in Hv; lia].
  assert (Hv2 : nth_error vs2 j = Some v).
  { unfold kproj in Hp. apply In_nth_error in Hj as [i Hi].
    pose proof (f_equal (fun l => nth_error l i) Hp) as Eq. cbn beta in Eq. rewrite !nth_error_map, Hi in Eq. cbn in Eq. congruence. }
  exact (eq_trans (eval_exprs_nth _ _ _ _ _ _ H1 He Hv) (eq_sym (eval_exprs_nth _ _ _ _ _ _ H2 He Hv2))).
Qed.

Theorem dep_rule_sound : forall kz r K m f g,
  dep_rule kz r K = true -> rm_wfs m -> kfun kz m ->
  In f (plan_out m (compile_rule r)) -> In g (plan_out m (compile_rule r)) ->
  kproj K (snd f) = kproj K (snd g) -> f = g.
Proof.
  intros kz r K m f g H W Hk Hf Hg Hp. unfold dep_rule in H.
  destruct (ragg r) eqn:Ha; [discriminate |]. destruct (copy_of r) eqn:Hcp; [discriminate |].
  rewrite plan_out_eq in Hf, Hg. unfold flat_out in Hf, Hg. rewrite Hcp in Hf, Hg.
  unfold rule_of in Hf, Hg. rewrite Ha in Hf, Hg.
  apply in_flat_map in Hf as [E1 [HE1 Hf]]. apply in_flat_map in Hg as [E2 [HE2 Hg]].
  destruct (eval_exprs E1 (head_args r)) as [vs1|] eqn:Hv1; [| contradiction].
  destruct (eval_exprs E2 (head_args r)) as [vs2|] eqn:Hv2; [| contradiction].
  destruct Hf as [<- | []]. destruct Hg as [<- | []]. cbn [snd] in Hp.
  apply orb_true_iff in H as [Hone | H].
  { assert (E1 = E2).
    { eapply dep_one_unique; [exact Hone | | exact W | exact Hk | | exact HE1 | exact HE2].
      - intros x [].
      - intros r' ps Hr. eapply body_rels_pos; exact Hr. }
    subst E2. congruence. }
  apply andb_true_iff in H as [Hplain Hscope].
  assert (He : eval_exprs E1 (head_args r) = eval_exprs E2 (head_args r)).
  { eapply Ivm.eval_exprs_agree; [exact Hscope |]. eapply dep_close_agree; [exact Hk | | | | |].
    - exact (dep_sources_solution _ _ _ W Hplain HE1).
    - exact (dep_sources_solution _ _ _ W Hplain HE2).
    - eapply dep_equations_solution; eauto.
    - eapply dep_equations_solution; eauto.
    - eapply dep_seed_agree; eauto. }
  congruence.
Qed.
