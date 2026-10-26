(** * CostNext: what the next step of an incremental tick costs

    The next state is computed per state relation ([Incr.rel_delta],
    [next_one], [IvmTick.next_step_q]): the facts its other next rules
    derive ([flat_out], interpreted), those that are new ([in_rmap]), and
    those its keep rules stop keeping ([keep_holds], on the candidates or on
    all of its facts). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr IncrProof Plan IvmTick
  CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostRule CostStratum CostIx.
Import ListNotations.
Set Default Timeout 120.

(** ** A rule's output, interpreted *)

Definition eval_exprs_c (E : env) (es : list expr) : nat := 1 + list_sum (map (fun e => 1 + icost E e) es).

Definition rule_of_c (sl : list env) (r : rule) : nat :=
  match ragg r with
  | None => 1 + list_sum (map (fun E => 2 + eval_exprs_c E (head_args r)) sl)
  | Some e => 1 + list_sum (map (fun E => 3 + eval_exprs_c E (head_args r) + icost E e) sl) + apply_agg_c (pairs_of sl r e)
  end.

Definition flat_out_c (m : rmap) (r : rule) : nat :=
  match copy_of r with
  | Some (x, _) => rm_get_c m (VStr x) + 1 + list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x)))
  | None =>
      ebix_c (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) [] +
      rule_of_c (eval_body_ix (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) []) r
  end.

Definition rule_KI (r : rule) : nat :=
  lvars (body r) + list_sum (map bdepth (head_args r)) + match ragg r with Some e => bdepth e | None => 0 end.

Definition rule_NL (r : rule) : nat :=
  Nat.max (lmaxn (body r)) (Nat.max (fold_right Nat.max 0 (map emaxn (head_args r)))
                                    (match ragg r with Some e => emaxn e | None => 0 end)).

Section IRule.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.

  Definition isols (r : rule) : bexp :=
    match ibound ct sz A L (rule_KI r) MCc n (rule_NL r) (length (body r)) [] (body r) with
    | Some (_, sb) => sb
    | None => BC 0
    end.

  (** A next rule's output cost, interpreted. *)
  Definition ircost (lg : bexp) (r : rule) : option bexp :=
    let K := rule_KI r in
    let NL := rule_NL r in
    let Q := QI K NL in
    match copy_of r with
    | Some (x, _) => Some (BAdd (BC (MCc + 3)) (BMul (ct x) (BC (A + 2))))
    | None =>
        match ibound ct sz A L K MCc n NL (length (body r)) [] (body r), lgamma sz n [] (body r) with
        | Some (cb, sb), Some Gf =>
            match ebounds n Gf (head_args r) with
            | Some hs =>
                let argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC Q) (snd p))) hs) in
                match ragg r with
                | None => Some (BAdd cb (BAdd (BC 1) (BMul sb (BAdd (BC 3) argc))))
                | Some e =>
                    match ebound n Gf e with
                    | Some (se, ce) =>
                        let kz := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) in
                        Some (BAdd cb (BAdd (BC 1) (BAdd (BMul sb (BAdd (BC 4) (BAdd argc (BMul (BC Q) ce))))
                               (BMul (BC 20) (BMul (BAdd kz (BAdd (flat se) (BC 2))) (BMul lg (BAdd sb (BC 1))))))))
                    | None => None
                    end
                end
            | None => None
            end
        | _, _ => None
        end
    end.
End IRule.

Lemma body_rels_length : forall ls, length (body_rels ls) <= length ls.
Proof. induction ls as [|[] ls IH]; cbn [body_rels length]; lia. Qed.

Lemma ix_rels_length : forall ls bound, length (ix_rels bound ls) <= length ls.
Proof.
  induction ls as [|l ls IH]; intros bound; [cbn; lia |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [ix_rels length].
  - rewrite length_app. pose proof (IH (pat_vars ps ++ bound)). destruct (first_bound bound ps); cbn [length]; lia.
  - rewrite length_app. pose proof (IH bound). destruct (first_bound bound ps); cbn [length]; lia.
  - pose proof (IH (x :: bound)). lia.
  - pose proof (IH bound). lia.
  - pose proof (IH (x :: bound)). lia.
Qed.

Lemma fold_max_in : forall l x, In x l -> x <= fold_right Nat.max 0 l.
Proof. induction l as [|y l IH]; intros x H; [contradiction |]. cbn [fold_right]. destruct H as [<- | H]; [lia | specialize (IH x H); lia]. Qed.

(** Head expressions, interpreted. *)
Lemma ebounds_isound : forall es n G hs E sg Q N, ebounds n G es = Some hs -> gfresh n G -> envb G E sg ->
  (forall e, In e es -> emaxn e <= N /\ 2 + (length E + bdepth e) * (2 + N) <= Q) ->
  list_sum (map (fun e => 1 + icost E e) es) <= beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC Q) (snd p))) hs)) /\
  forall vs, eval_exprs E es = Some vs ->
    vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))).
Proof.
  induction es as [|e es IH]; intros n G hs E sg Q N Hb HG HE HQ; cbn [ebounds] in Hb.
  - injection Hb as <-. cbn. split; [lia |]. intros vs Hv. injection Hv as <-. unfold vlsize. cbn. lia.
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    cbn [map list_sum]. rewrite lsum_cons.
    destruct (IH n G hs' E sg Q N Hs HG HE (fun e0 H0 => HQ e0 (or_intror H0))) as [C1 C2].
    destruct (ecost_ebound e n G s c E sg He HG HE) as [Ce Se].
    destruct (HQ e (or_introl eq_refl)) as [HN HQe].
    pose proof (icost_le e E N Q HN HQe) as Ci.
    assert (Q * ecost E e <= Q * beval sg c) by (apply Nat.mul_le_mono_l; exact Ce).
    cbn [sumb beval snd fst]. split; [lia |].
    intros vs Hv. cbn [eval_exprs] in Hv.
    destruct (eval E e) as [v|] eqn:Ev; [| discriminate].
    destruct (eval_exprs E es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    pose proof (C2 vs' eq_refl) as V2. pose proof (fits_flat s v sg (Se v eq_refl)) as Fv.
    unfold vlsize in *. cbn [map] in *. rewrite lsum_cons. cbn [beval] in *. lia.
Qed.

Lemma ebounds_vals : forall es n G hs E sg vs, ebounds n G es = Some hs -> gfresh n G -> envb G E sg ->
  eval_exprs E es = Some vs -> forall v, In v vs -> vsize v <= beval sg (maxb (map (fun p => flat (fst p)) hs)).
Proof.
  induction es as [|e es IH]; intros n G hs E sg vs Hb HG HE Hv w Hw; cbn [ebounds eval_exprs] in Hb, Hv.
  - injection Hv as <-. contradiction.
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    destruct (eval E e) as [v|] eqn:Ev; [| discriminate].
    destruct (eval_exprs E es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    destruct (ecost_ebound e n G s c E sg He HG HE) as [_ Se]. cbn [map maxb beval fst].
    destruct Hw as [-> | Hw]; [pose proof (fits_flat s w sg (Se w Ev)); lia | specialize (IH n G hs' E sg vs' Hs HG HE Evs w Hw); lia].
Qed.

Section IRuleProof.
  Variable ct sz : rel -> bexp.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Theorem flat_out_le : forall r KS m lg c,
    ircost ct sz A L MCc n lg r = Some c ->
    mbd ct sz A L MCc sg KS m -> (forall k, In k KS -> vsize k <= L) ->
    (forall x, In x (body_rels (body r)) -> In (VStr x) KS) ->
    (forall x, bfresh n (sz x) = true) ->
    logk (beval sg (isols ct sz A L MCc n r)) <= beval sg lg ->
    flat_out_c m r <= beval sg c.
  Proof.
    intros r KS m lg c Hb Hm HKL HKS Hz Hlg.
    pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
    unfold ircost in Hb. unfold flat_out_c.
    destruct (copy_of r) as [[x k]|] eqn:Hcp.
    - injection Hb as <-. destruct (copy_of_spec r x k Hcp) as [Ha [Hh [Hk' [ps Hbd]]]].
      assert (Kx : In (VStr x) KS) by (apply HKS; rewrite Hbd; left; reflexivity).
      destruct (Hrel x) as [Hn Hf].
      pose proof (rm_get_c_le KS L m (VStr x) Hk (HKL _ Kx)) as Hg.
      assert (S1 : list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x))) <= length (rm_get m (VStr x)) * (A + 2)).
      { apply list_sum_mul_le. intros f Hin. destruct (Hf f Hin) as [_ [HA _]]. lia. }
      assert (length (rm_get m (VStr x)) * (A + 2) <= beval sg (ct x) * (A + 2)) by (apply Nat.mul_le_mono_r; exact Hn).
      cbn [beval]. lia.
    - set (K := rule_KI r) in *. set (NL := rule_NL r) in *. set (Q := QI K NL) in *.
      destruct (ibound ct sz A L K MCc n NL (length (body r)) [] (body r)) as [[cb sb]|] eqn:Hl1; [| discriminate].
      destruct (lgamma sz n [] (body r)) as [Gf|] eqn:Hg1; [| discriminate].
      destruct (ebounds n Gf (head_args r)) as [hs|] eqn:Hh; [| discriminate].
      assert (Hrs : isols ct sz A L MCc n r = sb) by (unfold isols; fold K NL; rewrite Hl1; reflexivity).
      rewrite Hrs in Hlg.
      set (rels := ix_rels [] (body r)). set (srels := body_rels (body r)).
      assert (HKS2 : forall x, In x (body_rels (body r)) -> In (VStr x) KS /\ mem x srels = true)
        by (intros x Hx; split; [apply HKS, Hx | apply mem_iff, Hx]).
      assert (Lr : length rels <= length (body r)) by apply ix_rels_length.
      assert (Ls : length srels <= length (body r)) by apply body_rels_length.
      assert (G0 : gfresh n []) by (intros y q []).
      assert (E0 : envb [] [] sg) by (intros y q Hy; discriminate).
      assert (HK0 : length (@nil (string * value)) + lvars (body r) <= K) by (unfold K, rule_KI; cbn; lia).
      assert (HN0 : lmaxn (body r) <= NL) by (unfold NL, rule_NL; lia).
      destruct (ebix_c_le ct sz A L K MCc n NL (length (body r)) sg (body r) KS rels srels m [] [] cb sb
                  Hl1 G0 E0 Hm HKL HKS2 Hz Lr Ls HK0 HN0) as [Rc Rl].
      set (sl := eval_body_ix rels srels (mk_index m []) [] (body r) []) in *.
      assert (Env : forall E, In E sl -> envb Gf E sg /\ gfresh n Gf /\ length E <= lvars (body r)).
      { intros E Hin. pose proof (ebix_env ct sz A L MCc n sg (body r) KS rels srels m [] [] Gf E Hg1 G0 E0 Hm
                                    (fun x Hx => proj2 (HKS2 x Hx)) Hz Hin) as H. cbn [length] in H. exact H. }
      assert (Hd : forall E, In E sl ->
        list_sum (map (fun e => 1 + icost E e) (head_args r)) <= beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC Q) (snd p))) hs)) /\
        forall vs, eval_exprs E (head_args r) = Some vs ->
          vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)))).
      { intros E Hin. destruct (Env E Hin) as [HE [HGf LE]].
        apply (ebounds_isound (head_args r) n Gf hs E sg Q NL Hh HGf HE).
        intros e He. split.
        - unfold NL, rule_NL. pose proof (fold_max_in (map emaxn (head_args r)) (emaxn e) (in_map _ _ _ He)). lia.
        - unfold Q, QI, K, rule_KI.
          assert (bdepth e <= list_sum (map bdepth (head_args r))).
          { clear -He. induction (head_args r) as [|a l IH]; [contradiction |]. cbn [map]. rewrite lsum_cons.
            destruct He as [<- | He]; [lia | specialize (IH He); lia]. }
          assert ((length E + bdepth e) * (2 + NL) <= (lvars (body r) + list_sum (map bdepth (head_args r)) +
                    match ragg r with Some e0 => bdepth e0 | None => 0 end) * (2 + NL)) by (apply Nat.mul_le_mono_r; lia).
          fold NL. lia. }
      set (argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC Q) (snd p))) hs)) in *.
      set (kz := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))) in *.
      unfold rule_of_c.
      destruct (ragg r) as [e|] eqn:Ha.
      + destruct (ebound n Gf e) as [[se ce]|] eqn:He; [| discriminate]. injection Hb as <-.
        assert (He2 : forall E, In E sl -> icost E e <= Q * beval sg ce /\
                  forall v, eval E e = Some v -> vsize v <= beval sg (flat se)).
        { intros E Hin. destruct (Env E Hin) as [HE [HGf LE]].
          destruct (ecost_ebound e n Gf se ce E sg He HGf HE) as [Ce Se].
          assert (Hi : icost E e <= Q * ecost E e).
          { apply icost_le with (N := NL); [unfold NL, rule_NL; rewrite Ha; lia |].
            unfold Q, QI, K, rule_KI. rewrite Ha.
            assert ((length E + bdepth e) * (2 + NL) <= (lvars (body r) + list_sum (map bdepth (head_args r)) + bdepth e) * (2 + NL))
              by (apply Nat.mul_le_mono_r; lia). fold NL. lia. }
          split; [assert (Q * ecost E e <= Q * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce); lia |].
          intros v Hv. apply fits_flat, Se, Hv. }
        set (pairs := pairs_of sl r e).
        assert (Lpairs : length pairs <= length sl).
        { unfold pairs, pairs_of. rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := 1) | lia].
          intros E _. destruct (eval_exprs E (head_args r)), (eval E e); cbn; lia. }
        assert (Bp : kvbd (beval sg kz) (beval sg (flat se)) pairs).
        { intros [k0 v0] Hin. unfold pairs, pairs_of in Hin. apply in_flat_map in Hin as [E [HE Hin]].
          destruct (eval_exprs E (head_args r)) as [k1|] eqn:E1; [| contradiction].
          destruct (eval E e) as [v1|] eqn:E2; [| contradiction].
          destruct Hin as [Eq | []]. injection Eq as <- <-. cbn [fst snd].
          split; [apply (proj2 (Hd E HE) k1 E1) | apply (proj2 (He2 E HE) v1 E2)]. }
        assert (Lg : logk (length pairs) <= beval sg lg).
        { eapply Nat.le_trans; [apply logk_mono; eapply Nat.le_trans; [exact Lpairs | exact Rl] | exact Hlg]. }
        pose proof (apply_agg_c_le _ _ pairs Bp) as Ag.
        assert (Ag' : apply_agg_c pairs <= 20 * (beval sg kz + beval sg (flat se) + 2) * beval sg lg * (beval sg sb + 1)).
        { eapply Nat.le_trans; [exact Ag |]. apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; exact Lg | lia]. }
        assert (Hsum : list_sum (map (fun E => 3 + eval_exprs_c E (head_args r) + icost E e) sl) <=
                       length sl * (4 + beval sg argc + Q * beval sg ce)).
        { apply list_sum_mul_le. intros E Hin. unfold eval_exprs_c.
          pose proof (proj1 (Hd E Hin)). pose proof (proj1 (He2 E Hin)). lia. }
        assert (length sl * (4 + beval sg argc + Q * beval sg ce) <= beval sg sb * (4 + beval sg argc + Q * beval sg ce))
          by (apply Nat.mul_le_mono_r; exact Rl).
        fold pairs. cbn [beval]. lia.
      + injection Hb as <-.
        assert (Hsum : list_sum (map (fun E => 2 + eval_exprs_c E (head_args r)) sl) <= length sl * (3 + beval sg argc)).
        { apply list_sum_mul_le. intros E Hin. unfold eval_exprs_c. pose proof (proj1 (Hd E Hin)). lia. }
        assert (length sl * (3 + beval sg argc) <= beval sg sb * (3 + beval sg argc)) by (apply Nat.mul_le_mono_r; exact Rl).
        cbn [beval]. lia.
  Qed.
End IRuleProof.
