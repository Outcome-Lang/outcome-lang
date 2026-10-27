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
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.

  Definition isols (r : rule) : bexp :=
    match ibound ct sz kz cols A L (rule_KI r) MCc n (rule_NL r) (length (body r)) [] (body r) with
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
        match ibound ct sz kz cols A L K MCc n NL (length (body r)) [] (body r), lgamma cols n [] (body r) with
        | Some (cb, sb), Some Gf =>
            match ebounds n Gf (head_args r) with
            | Some hs =>
                let argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC Q) (snd p))) hs) in
                match ragg r with
                | None => Some (BAdd cb (BAdd (BC 1) (BMul sb (BAdd (BC 3) argc))))
                | Some e =>
                    match ebound n Gf e with
                    | Some (se, ce) =>
                        let kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) in
                        Some (BAdd cb (BAdd (BC 1) (BAdd (BMul sb (BAdd (BC 4) (BAdd argc (BMul (BC Q) ce))))
                               (BMul (BC 20) (BMul (BAdd kzb (BAdd (flat se) (BC 2))) (BMul lg (BAdd sb (BC 1))))))))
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
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Theorem flat_out_le : forall r KS m lg c,
    ircost ct sz kz cols A L MCc n lg r = Some c ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> (forall k, In k KS -> vsize k <= L) ->
    (forall x, In x (body_rels (body r)) -> In (VStr x) KS) ->
    (forall x, bfresh n (sz x) = true) -> (forall x k, sfresh n (cols x k) = true) ->
    logk (beval sg (isols ct sz kz cols A L MCc n r)) <= beval sg lg ->
    flat_out_c m r <= beval sg c.
  Proof.
    intros r KS m lg c Hb Hm Hnd Hkf Hcf HKL HKS Hz Hcsf Hlg.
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
      destruct (ibound ct sz kz cols A L K MCc n NL (length (body r)) [] (body r)) as [[cb sb]|] eqn:Hl1; [| discriminate].
      destruct (lgamma cols n [] (body r)) as [Gf|] eqn:Hg1; [| discriminate].
      destruct (ebounds n Gf (head_args r)) as [hs|] eqn:Hh; [| discriminate].
      assert (Hrs : isols ct sz kz cols A L MCc n r = sb) by (unfold isols; fold K NL; rewrite Hl1; reflexivity).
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
      destruct (ebix_c_le ct sz kz cols A L K MCc n NL (length (body r)) sg (body r) KS rels srels m [] [] cb sb
                  Hl1 G0 E0 Hm Hnd Hkf Hcf HKL HKS2 Hz Hcsf Lr Ls HK0 HN0 (fun x Hx => proj2 (mem_iff x _) Hx)) as [Rc Rl].
      set (sl := eval_body_ix rels srels (mk_index m []) [] (body r) []) in *.
      assert (Env : forall E, In E sl -> envb Gf E sg /\ gfresh n Gf /\ length E <= lvars (body r)).
      { intros E Hin. pose proof (ebix_env ct sz cols A L MCc n sg (body r) KS rels srels m [] [] Gf E Hg1 G0 E0 Hm
                                    (fun x Hx => proj2 (HKS2 x Hx)) Hcf Hcsf Hin) as H. cbn [length] in H. exact H. }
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
      set (kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))) in *.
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
        assert (Bp : kvbd (beval sg kzb) (beval sg (flat se)) pairs).
        { intros [k0 v0] Hin. unfold pairs, pairs_of in Hin. apply in_flat_map in Hin as [E [HE Hin]].
          destruct (eval_exprs E (head_args r)) as [k1|] eqn:E1; [| contradiction].
          destruct (eval E e) as [v1|] eqn:E2; [| contradiction].
          destruct Hin as [Eq | []]. injection Eq as <- <-. cbn [fst snd].
          split; [apply (proj2 (Hd E HE) k1 E1) | apply (proj2 (He2 E HE) v1 E2)]. }
        assert (Lg : logk (length pairs) <= beval sg lg).
        { eapply Nat.le_trans; [apply logk_mono; eapply Nat.le_trans; [exact Lpairs | exact Rl] | exact Hlg]. }
        pose proof (apply_agg_c_le _ _ pairs Bp) as Ag.
        assert (Ag' : apply_agg_c pairs <= 20 * (beval sg kzb + beval sg (flat se) + 2) * beval sg lg * (beval sg sb + 1)).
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

(** ** Sorted lists are left alone *)

Lemma sorted_sorted_b : forall l, StronglySorted flt l -> sorted_b l = true.
Proof.
  induction l as [|x l IH]; intros S; [reflexivity |].
  inversion S as [|x' l' S' F]; subst. destruct l as [|y l]; [reflexivity |].
  rewrite Forall_forall in F. change (sorted_b (x :: y :: l)) with (match fact_cmp x y with Lt => sorted_b (y :: l) | _ => false end).
  rewrite (F y (or_introl eq_refl)). apply IH, S'.
Qed.

Lemma norm_c_sorted : forall l, StronglySorted flt l -> norm_c l = sorted_c l /\ norm l = l.
Proof. intros l S. unfold norm_c, norm. rewrite (sorted_sorted_b l S). split; [lia | reflexivity]. Qed.

(** ** The next step's costs *)

Definition keep_holds_c (m : rmap) (f : fact) (k : list string * list literal) : nat :=
  mp_c [] (map PVar (fst k)) (snd f) +
  match match_pats [] (map PVar (fst k)) (snd f) with
  | Some E => 1 + ebix_c (ix_rels (fst k) (snd k)) (body_rels (snd k)) (mk_index m []) [] (snd k) E
  | None => 0
  end.

Definition lost_c (m : rmap) (keeps : list (list string * list literal)) (f : fact) : nat :=
  1 + list_sum (map (fun k => 1 + keep_holds_c m f k) keeps).

Definition in_rmap_c (m : rmap) (f : fact) : nat :=
  3 + rm_first_c m (first_key f) + list_sum (map (fun g => 1 + fcmp_c f g) (rm_first m (first_key f))).

Definition outs_c (m : rmap) (rs : list rule) : nat :=
  1 + list_sum (map (fun r => flat_out_c m r + length (flat_out m r)) rs).

Definition lost (m : rmap) (np : nplan) (f : fact) : bool := negb (existsb (keep_holds m f) (np_keeps np)).

Definition rel_delta_c (m : rmap) (np : nplan) : nat :=
  let outs := flat_map (flat_out m) (np_gens np) in
  let gen := norm outs in
  outs_c m (np_gens np) + norm_c outs + 1 + list_sum (map (fun f => 2 + in_rmap_c m f) gen) +
  match np_mode np with
  | KAll => 1
  | KAnti cs =>
      let outs' := flat_map (flat_out m) cs in
      outs_c m cs + norm_c outs' + 1 + list_sum (map (lost_c m (np_keeps np)) (norm outs')) +
      fresh_c (filter (lost m np) (norm outs')) gen
  | KScan =>
      rfacts_c m (np_rel np) + norm_c (rfacts m (np_rel np)) + 1 +
      list_sum (map (lost_c m (np_keeps np)) (norm (rfacts m (np_rel np)))) +
      fresh_c (filter (lost m np) (norm (rfacts m (np_rel np)))) gen
  end.

Lemma rel_delta_eq : forall m np, rel_delta m np =
  (filter (fun f => negb (in_rmap m f)) (norm (flat_map (flat_out m) (np_gens np))),
   match np_mode np with
   | KAll => []
   | KAnti cs => fresh (filter (lost m np) (norm (flat_map (flat_out m) cs))) (norm (flat_map (flat_out m) (np_gens np)))
   | KScan => fresh (filter (lost m np) (norm (rfacts m (np_rel np)))) (norm (flat_map (flat_out m) (np_gens np)))
   end).
Proof. reflexivity. Qed.

Definition next_one_c (m : rmap) (st : rmap * db * db * list rel) (np : nplan) : nat :=
  let '(acc, _, _, _) := st in
  let (a, r) := rel_delta m np in
  rel_delta_c m np + 2 +
  if nonempty a || nonempty r then
    rm_set_c acc (np_rel np) + rfacts_c m (np_rel np) + norm_c (rfacts m (np_rel np)) +
    fresh_c (norm (rfacts m (np_rel np))) r + merge_c a (fresh (norm (rfacts m (np_rel np))) r) + length a + length r + 2
  else 0.

Definition skip_c (P : rmap) (chp : list rel) (mf : rmap) (np : nplan) : nat :=
  1 + match np_mode np with
      | KScan => mem_c (np_rel np) chp + 1 +
                 list_sum (map (fun y => 2 + rm_get_c mf (VStr y) + rm_get_c P (VStr y) +
                                         facts_eqb_c (rm_get mf (VStr y)) (rm_get P (VStr y))) (np_reads np))
      | _ => 0
      end.

Definition nskip_c (Po : option rmap) (ps : pstate) (mf : rmap) (np : nplan) : nat :=
  match Po, ps_dirty ps with Some P, Some chp => skip_c P chp mf np | _, _ => 1 end.

Definition next_step_q_c (qc : nplan -> nat) (q : nplan -> bool) (m : rmap) (nps : list nplan) (acc : rmap) : nat :=
  fold_c (fun st np => qc np + if q np then 0 else next_one_c m st np)
         (fun st np => if q np then st else next_one m st np) nps (acc, [], [], []).

(** ** Bounds *)

Lemma rm_first_length : forall m r v, rm_wf m -> length (rm_first m (VPair (VStr r) v)) <= length (rm_get m (VStr r)).
Proof.
  intros m r v W. unfold rm_first, rm_get. destruct (VMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst]; try lia.
  - rewrite (W _ _ _ E). apply kix_find_length.
  - apply filter_length_le.
Qed.

Section NextBound.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.

  (** A keep rule [k], on a fact of values of size at most [z]. *)
  Definition kbound (z : bexp) (k : list string * list literal) : option bexp :=
    let NL := Nat.max (pmaxn (map PVar (fst k))) (lmaxn (snd k)) in
    match ibound ct sz kz cols A L (length (fst k) + lvars (snd k)) MCc n NL (length (snd k))
                 (map (fun y => (y, SL z)) (fst k)) (snd k) with
    | Some (cb, _) => Some (BAdd (BC (1 + (A + 1) * (2 + A * (2 + NL)))) (BAdd (BMul (BC (A + 1)) z) cb))
    | None => None
    end.

  Fixpoint kbounds (z : bexp) (ks : list (list string * list literal)) : option bexp :=
    match ks with
    | [] => Some (BC 1)
    | k :: ks' => match kbound z k, kbounds z ks' with Some c, Some cs => Some (BAdd (BAdd (BC 1) c) cs) | _, _ => None end
    end.

  (** Each rule's interpreted cost, number of facts and largest value. *)
  Fixpoint gbounds (rs : list rule) : option (list (bexp * bexp * bexp)) :=
    match rs with
    | [] => Some []
    | r :: rs' =>
        match ircost ct sz kz cols A L MCc n lg r, rbound ct sz kz cols dm A L MCc n lg r, gbounds rs' with
        | Some c, Some (_, k, z), Some bs => Some ((c, k, z) :: bs)
        | _, _, _ => None
        end
    end.

  Definition gcost (bs : list (bexp * bexp * bexp)) : bexp := sumb (map (fun t => let '(c, k, _) := t in BAdd c k) bs).
  Definition gcnt (bs : list (bexp * bexp * bexp)) : bexp := sumb (map (fun t => let '(_, k, _) := t in k) bs).
  Definition gsz (bs : list (bexp * bexp * bexp)) : bexp := maxb (map (fun t => let '(_, _, z) := t in z) bs).

  (** A fact of [x], or one the rules make. *)
  Definition FXb (x : rel) (z : bexp) : bexp := BAdd (BC (2 + L)) (BMul (BC A) (BAdd (BC 1) (BMax (sz x) z))).

  Definition normb (k f : bexp) : bexp := BMul (BC 6) (BMul (BAdd f (BC 1)) (BMul lg (BAdd k (BC 1)))).

  (** Whether a fact is in [x]: a lookup by its first key (a stored key, a
      first column), then the facts with that key (two at most when the
      first column is a key). *)
  Definition in_rmapb (x : rel) (F : bexp) : bexp :=
    BAdd (BC (4 + MCc)) (BAdd (BMul (BC 3) (BMul (BAdd (ct x) (BC 1)) (BAdd (flat (cols x 0)) (BC (7 + L)))))
      (BMul (if existsb (fun K => match K with [0] => true | _ => false end) (kz x) then BC 2 else ct x) (BAdd (BC 1) F))).

  (** The cost of [x]'s delta, and how many facts it adds and removes. *)
  Definition dbound (np : nplan) : option (bexp * bexp * bexp * bexp) :=
    let x := np_rel np in
    match gbounds (np_gens np) with
    | Some gs =>
        let NG := gcnt gs in
        let F := FXb x (gsz gs) in
        let gen := BAdd (BAdd (BC 1) (gcost gs)) (BAdd (normb NG F) (BAdd (BC 1) (BMul NG (BAdd (BC 2) (in_rmapb x F))))) in
        match np_mode np with
        | KAll => Some (BAdd gen (BC 1), NG, BC 0, F)
        | KAnti cs =>
            match gbounds cs with
            | Some gc =>
                let NC := gcnt gc in
                let F' := FXb x (BMax (gsz gs) (gsz gc)) in
                match kbounds (BMax (sz x) (gsz gc)) (np_keeps np) with
                | Some kc =>
                    Some (BAdd gen (BAdd (BAdd (BC 1) (gcost gc)) (BAdd (normb NC F') (BAdd (BC 1) (BAdd (BMul NC kc)
                           (BMul (BAdd NC (BAdd NG (BC 1))) (BAdd F' (BC 1))))))), NG, NC, F')
                | None => None
                end
            | None => None
            end
        | KScan =>
            match kbounds (sz x) (np_keeps np) with
            | Some kc =>
                Some (BAdd gen (BAdd (BC (MCc + 1)) (BAdd (BMul (BAdd (ct x) (BC 1)) (BAdd F (BC 1))) (BAdd (BC 1)
                       (BAdd (BMul (ct x) kc) (BMul (BAdd (ct x) (BAdd NG (BC 1))) (BAdd F (BC 1))))))), NG, ct x, F)
            | None => None
            end
        end
    | None => None
    end.

  (** One relation's step, given its delta's bounds. *)
  Definition nbound (np : nplan) : option bexp :=
    match dbound np with
    | Some (c, na, nr, F) =>
        let x := np_rel np in
        Some (BAdd c (BAdd (BC (2 * MCc + 6)) (BAdd (BMul (BAdd (ct x) (BC 1)) (BAdd F (BC 1)))
              (BAdd (BMul (BAdd (ct x) (BAdd nr (BC 1))) (BAdd F (BC 1))) (BAdd (BMul (BAdd na (BAdd (ct x) (BC 1))) (BAdd F (BC 1)))
              (BAdd na nr))))))
    | None => None
    end.
End NextBound.

Lemma pat_vars_pvar : forall xs, pat_vars (map PVar xs) = xs.
Proof. induction xs as [|x xs IH]; cbn; [reflexivity | f_equal; exact IH]. Qed.

Lemma beval_maxb_in : forall sg l b, In b l -> beval sg b <= beval sg (maxb l).
Proof. apply maxb_in. Qed.

Section NextProof.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.

  Lemma keep_holds_le : forall m z k c f, kbound ct sz kz cols A L MCc n z k = Some c ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> length (snd f) <= A -> (forall v, In v (snd f) -> vsize v <= beval sg z) ->
    bfresh n z = true ->
    (forall y, In y (body_rels (snd k)) -> In (VStr y) KS) ->
    keep_holds_c m f k <= beval sg c.
  Proof.
    intros m z [xs b] c f Hb Hm Hnd Hkf Hcf HA HZ Hzf HKS. pose proof Hm as [Hk [W [HMC Hrel]]].
    unfold kbound in Hb. cbn [fst snd] in *.
    set (NL := Nat.max (pmaxn (map PVar xs)) (lmaxn b)) in *.
    destruct (ibound ct sz kz cols A L (length xs + lvars b) MCc n NL (length b) (map (fun y => (y, SL z)) xs) b) as [[cb sb]|] eqn:Hi;
      [| discriminate].
    injection Hb as <-.
    unfold keep_holds_c. cbn [fst snd].
    pose proof (mp_c_le (map PVar xs) (snd f) [] NL _ ltac:(unfold NL; lia) HZ) as Mc. cbn [length] in Mc.
    assert (Mc' : mp_c [] (map PVar xs) (snd f) <= (A + 1) * (2 + A * (2 + NL)) + (A + 1) * beval sg z).
    { eapply Nat.le_trans; [exact Mc |].
      assert ((0 + length (snd f)) * (2 + NL) <= A * (2 + NL)) by (apply Nat.mul_le_mono_r; lia).
      assert ((length (snd f) + 1) * (2 + (0 + length (snd f)) * (2 + NL) + beval sg z) <=
              (A + 1) * (2 + A * (2 + NL) + beval sg z)) by (apply Nat.mul_le_mono; lia).
      nia. }
    destruct (match_pats [] (map PVar xs) (snd f)) as [E|] eqn:Hmp; [| cbn [beval]; lia].
    assert (HE : envb (map (fun y => (y, SL z)) xs) E sg).
    { intros y q Hy. rewrite lookup_const in Hy. destruct (existsb (String.eqb y) xs) eqn:Ey; [| discriminate].
      injection Hy as <-. rewrite <- (pat_vars_pvar xs) in Ey.
      destruct (match_pats_vars _ _ _ _ Hmp y Ey) as [v [Hl Hin]]. exists v. split; [exact Hl | cbn [fits]; apply HZ, Hin]. }
    assert (HG : gfresh n (map (fun y => (y, SL z)) xs)).
    { intros y q Hin. apply in_map_iff in Hin as [w [Ew _]]. injection Ew as _ <-. exact Hzf. }
    assert (LE : length E <= length xs).
    { pose proof (match_pats_length (map PVar xs) (snd f) [] E Hmp). rewrite pat_vars_pvar in H. cbn in H. lia. }
    destruct (ebix_c_le ct sz kz cols A L (length xs + lvars b) MCc n NL (length b) sg b KS (ix_rels xs b) (body_rels b) m E _ cb sb
                Hi HG HE Hm Hnd Hkf Hcf HKL (fun y Hy => conj (HKS y Hy) (proj2 (mem_iff y (body_rels b)) Hy)) Hz Hcsf
                (ix_rels_length b xs) (body_rels_length b) ltac:(lia) ltac:(unfold NL; lia)
                (fun x Hx => proj2 (mem_iff x _) ltac:(rewrite map_map, map_id in Hx; exact Hx))) as [C1 _].
    cbn [beval]. lia.
  Qed.

  Lemma lost_c_le : forall m z ks kc f, kbounds ct sz kz cols A L MCc n z ks = Some kc ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> length (snd f) <= A -> (forall v, In v (snd f) -> vsize v <= beval sg z) ->
    bfresh n z = true ->
    (forall k y, In k ks -> In y (body_rels (snd k)) -> In (VStr y) KS) ->
    lost_c m ks f <= beval sg kc.
  Proof.
    intros m z ks. induction ks as [|k ks IH]; intros kc f Hb Hm Hnd Hkf Hcf HA HZ Hzf HKS; cbn [kbounds] in Hb.
    - injection Hb as <-. cbn. lia.
    - destruct (kbound ct sz kz cols A L MCc n z k) as [c|] eqn:Hk; [| discriminate].
      destruct (kbounds ct sz kz cols A L MCc n z ks) as [cs|] eqn:Hks; [| discriminate]. injection Hb as <-.
      pose proof (keep_holds_le m z k c f Hk Hm Hnd Hkf Hcf HA HZ Hzf (fun y Hy => HKS k y (or_introl eq_refl) Hy)).
      pose proof (IH cs f eq_refl Hm Hnd Hkf Hcf HA HZ Hzf (fun k0 y H0 => HKS k0 y (or_intror H0))).
      unfold lost_c in *. cbn [map]. rewrite lsum_cons. cbn [beval]. lia.
  Qed.

  (** Rules' outputs: interpreted cost, number and size of facts. *)
  Lemma gbounds_le : forall rs m gs, gbounds ct sz kz cols dm A L MCc n lg rs = Some gs ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> dfits dm sg m ->
    (forall r, In r rs -> (forall y, In y (body_rels (body r)) -> In (VStr y) KS) /\
       logk (beval sg (isols ct sz kz cols A L MCc n r)) <= beval sg lg /\ logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg lg) ->
    outs_c m rs <= 1 + beval sg (gcost gs) /\
    length (flat_map (flat_out m) rs) <= beval sg (gcnt gs) /\
    forall f, In f (flat_map (flat_out m) rs) ->
      (exists r, In r rs /\ fst f = head r /\ length (snd f) <= length (head_args r) + 1) /\
      forall v, In v (snd f) -> vsize v <= beval sg (gsz gs).
  Proof.
    induction rs as [|r rs IH]; intros m gs Hb Hm Hnd Hkf Hcf Hdf Hr; cbn [gbounds] in Hb.
    - injection Hb as <-. unfold outs_c. cbn. split; [lia | split; [lia | intros f []]].
    - destruct (ircost ct sz kz cols A L MCc n lg r) as [c|] eqn:Hc; [| discriminate].
      destruct (rbound ct sz kz cols dm A L MCc n lg r) as [[[c' k] z]|] eqn:Hrb; [| discriminate].
      destruct (gbounds ct sz kz cols dm A L MCc n lg rs) as [bs|] eqn:Hbs; [| discriminate]. injection Hb as <-.
      destruct (Hr r (or_introl eq_refl)) as [HKS [Hl1 Hl2]].
      pose proof (flat_out_le ct sz kz cols A L MCc n sg r KS m lg c Hc Hm Hnd Hkf Hcf HKL HKS Hz Hcsf Hl1) as Cf.
      destruct (plan_out_le ct sz kz cols dm A L MCc n sg r KS m lg c' k z Hrb Hm Hnd Hkf Hcf Hdf HKL HKS Hz Hcsf Hl2) as [_ [Cn Co]].
      rewrite plan_out_eq in Cn, Co.
      destruct (IH m bs eq_refl Hm Hnd Hkf Hcf Hdf (fun r0 H0 => Hr r0 (or_intror H0))) as [I1 [I2 I3]].
      unfold outs_c in *. cbn [map flat_map]. rewrite lsum_cons. unfold gcost, gcnt, gsz in *. cbn [map sumb maxb beval].
      split; [lia |]. split; [rewrite length_app; lia |].
      intros f Hf. apply in_app_or in Hf as [Hf | Hf].
      + destruct (Co f Hf) as [Ef [Lf [Vf _]]]. split; [exists r; split; [left; reflexivity | auto] |].
        intros v Hv. specialize (Vf v Hv). lia.
      + destruct (I3 f Hf) as [[r0 [Hr0 Er0]] Vf]. split; [exists r0; split; [right; exact Hr0 | exact Er0] |].
        intros v Hv. specialize (Vf v Hv). lia.
  Qed.
End NextProof.

Section DeltaProof.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.

  Lemma FXb_ge : forall x z f, length (snd f) <= A -> String.length (fst f) <= L ->
    (forall v, In v (snd f) -> vsize v <= beval sg (sz x) \/ vsize v <= beval sg z) ->
    fsize f <= beval sg (FXb sz A L x z).
  Proof.
    intros x z f HA HL HV. unfold FXb. cbn [beval].
    eapply Nat.le_trans; [apply fsize_le with (A := A) (L := L) (z := Nat.max (beval sg (sz x)) (beval sg z)); auto |].
    - intros v Hv. destruct (HV v Hv); lia.
    - unfold FS. lia.
  Qed.

  Lemma FXb_mono : forall x z z', beval sg z <= beval sg z' -> beval sg (FXb sz A L x z) <= beval sg (FXb sz A L x z').
  Proof. intros. unfold FXb. cbn [beval]. nia. Qed.

  Lemma in_rmap_le : forall m f F, mbd ct sz A L MCc sg KS m -> In (VStr (fst f)) KS ->
    (forall g, In g (rm_get m (VStr (fst f))) -> fsize g <= beval sg F) ->
    cfits cols sg m -> kfun kz m -> NoDup (rm_get m (VStr (fst f))) ->
    in_rmap_c m f <= beval sg (in_rmapb ct kz cols L MCc (fst f) F).
  Proof.
    intros m [x vs] F Hm Kx HF Hcf Hkf Hnd. pose proof Hm as [Hk [W [HMC Hrel]]]. cbn [fst snd] in *.
    unfold in_rmap_c, in_rmapb, first_key. cbn [fst snd beval].
    destruct (Hrel x) as [Hn Hf].
    assert (HV : forall g, In g (rm_get m (VStr x)) -> vsize (first_key g) <= 3 + L + beval sg (flat (cols x 0))).
    { intros [gr gvs] Hg. destruct (Hf _ Hg) as [Eg [HA [HL HZ]]]. cbn [fst snd] in *. subst gr.
      apply first_key_size0; [exact HL |]. intros v0 Hv0. apply fits_flat, (Hcf x _ Hg 0 v0 Hv0). }
    set (v := match vs with v :: _ => v | [] => VUnit end).
    pose proof (rm_first_c_le' KS L m x v (beval sg (ct x)) _ Hk W (HKL _ Kx) Hn HV) as R1.
    set (CX := if existsb (fun K => match K with [0] => true | _ => false end) (kz x) then BC 2 else ct x).
    assert (Lr : length (rm_first m (VPair (VStr x) v)) <= beval sg CX).
    { unfold CX. destruct (existsb _ (kz x)) eqn:E0.
      - apply existsb_exists in E0 as [K [HK EK]]. destruct K as [|[|j] [|k K]]; try discriminate.
        exact (rm_first_le2 kz m x v W Hnd Hkf HK (fun g Hg => proj1 (Hf g Hg))).
      - eapply Nat.le_trans; [apply rm_first_length, W | exact Hn]. }
    assert (S1 : list_sum (map (fun g => 1 + fcmp_c (x, vs) g) (rm_first m (VPair (VStr x) v))) <=
                 length (rm_first m (VPair (VStr x) v)) * (1 + beval sg F)).
    { apply list_sum_mul_le. intros g Hg. apply (rm_first_spec m x v g W) in Hg as [Hg _].
      pose proof (fcmp_c_le2 (x, vs) g _ (HF g Hg)). lia. }
    assert (length (rm_first m (VPair (VStr x) v)) * (1 + beval sg F) <= beval sg CX * (1 + beval sg F))
      by (apply Nat.mul_le_mono_r; exact Lr).
    assert (3 * (beval sg (ct x) + 1) * (3 + L + beval sg (flat (cols x 0)) + 4) = 3 * ((beval sg (ct x) + 1) * (beval sg (flat (cols x 0)) + (7 + L))))
      by ring.
    fold CX. unfold MC in *. lia.
  Qed.

  Lemma entry_fbd : forall m x, mbd ct sz A L MCc sg KS m -> forall z, fbd (beval sg (FXb sz A L x z)) (rm_get m (VStr x)).
  Proof.
    intros m x [_ [_ [_ Hrel]]] z [gr gvs] Hg. destruct (Hrel x) as [_ Hf]. destruct (Hf _ Hg) as [Eg [HA [HL HZ]]].
    cbn [fst snd] in *. subst gr. apply FXb_ge; cbn [fst snd]; auto.
  Qed.
End DeltaProof.

Section DeltaThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.

  Definition rules_ok (x : rel) (rs : list rule) : Prop :=
    forall r, In r rs -> (forall y, In y (body_rels (body r)) -> In (VStr y) KS) /\
      logk (beval sg (isols ct sz kz cols A L MCc n r)) <= beval sg lg /\ logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg lg /\
      head r = x /\ length (head_args r) + 1 <= A.

  Lemma outs_fbd : forall m rs gs x z, gbounds ct sz kz cols dm A L MCc n lg rs = Some gs -> mbd ct sz A L MCc sg KS m ->
    (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m -> dfits dm sg m ->
    rules_ok x rs -> In (VStr x) KS -> beval sg (gsz gs) <= beval sg z ->
    fbd (beval sg (FXb sz A L x z)) (flat_map (flat_out m) rs) /\
    (forall f, In f (flat_map (flat_out m) rs) -> fst f = x /\ length (snd f) <= A /\ forall v, In v (snd f) -> vsize v <= beval sg (gsz gs)).
  Proof.
    intros m rs gs x z Hg Hm Hnd Hkf Hcf Hdf Hr Kx Hle.
    destruct (gbounds_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf rs m gs Hg Hm Hnd Hkf Hcf Hdf
                (fun r Hin => let '(conj a (conj b (conj c _))) := Hr r Hin in conj a (conj b c))) as [_ [_ Ho]].
    assert (H : forall f, In f (flat_map (flat_out m) rs) -> fst f = x /\ length (snd f) <= A /\ forall v, In v (snd f) -> vsize v <= beval sg (gsz gs)).
    { intros [fr fvs] Hf. destruct (Ho _ Hf) as [[r [Hin [Ef Lf]]] Vf]. destruct (Hr r Hin) as [_ [_ [_ [Eh Ah]]]].
      cbn [fst snd] in *. split; [congruence |]. split; [lia | exact Vf]. }
    split; [| exact H]. intros [fr fvs] Hf. destruct (H _ Hf) as [Ef [Af Vf]]. cbn [fst snd] in *. subst fr.
    apply FXb_ge; cbn [fst snd]; [exact Af | pose proof (HKL _ Kx); cbn [vsize] in *; lia |].
    intros v Hv. right. specialize (Vf v Hv). lia.
  Qed.

  Theorem rel_delta_le : forall m np c na nr F,
    dbound ct sz kz cols dm A L MCc n lg np = Some (c, na, nr, F) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> In (VStr (np_rel np)) KS ->
    rules_ok (np_rel np) (np_gens np) ->
    (forall gs, gbounds ct sz kz cols dm A L MCc n lg (np_gens np) = Some gs -> logk (beval sg (gcnt gs)) <= beval sg lg) ->
    (forall cs, np_mode np = KAnti cs -> rules_ok (np_rel np) cs /\
       forall gc, gbounds ct sz kz cols dm A L MCc n lg cs = Some gc -> logk (beval sg (gcnt gc)) <= beval sg lg /\ bfresh n (gsz gc) = true) ->
    (forall k y, In k (np_keeps np) -> In y (body_rels (snd k)) -> In (VStr y) KS) ->
    rel_delta_c m np <= beval sg c /\
    length (fst (rel_delta m np)) <= beval sg na /\ length (snd (rel_delta m np)) <= beval sg nr /\
    fbd (beval sg F) (fst (rel_delta m np)) /\ fbd (beval sg F) (snd (rel_delta m np)) /\
    fbd (beval sg F) (rm_get m (VStr (np_rel np))).
  Proof.
    intros m np c na nr F Hb Hm Hso Hkf Hcf Hdf Kx Hgen Hlgg Hcand Hkeep.
    pose proof Hm as [Hk [W [HMC Hrel]]].
    set (x := np_rel np) in *.
    unfold dbound in Hb. fold x in Hb.
    destruct (gbounds ct sz kz cols dm A L MCc n lg (np_gens np)) as [gs|] eqn:Hgs; [| discriminate].
    specialize (Hlgg gs eq_refl).
    assert (Hnd : forall x, NoDup (rm_get m (VStr x))) by (intros x0; apply sorted_nodup, Hso).
    destruct (gbounds_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf (np_gens np) m gs Hgs Hm Hnd Hkf Hcf Hdf
                (fun r Hin => let '(conj a (conj b (conj c _))) := Hgen r Hin in conj a (conj b c))) as [Co [Lo _]].
    set (outs := flat_map (flat_out m) (np_gens np)) in *.
    set (gen := norm outs).
    set (NG := gcnt gs) in *.
    assert (Lgen : length gen <= beval sg NG) by (eapply Nat.le_trans; [apply norm_length | exact Lo]).
    assert (Sgen : forall f, In f gen -> In f outs) by (intros f Hf; apply norm_spec, Hf).
    assert (Hlog : logk (length outs) <= beval sg lg) by (eapply Nat.le_trans; [apply logk_mono, Lo | exact Hlgg]).
    assert (Ngen : forall z, beval sg (gsz gs) <= beval sg z ->
              norm_c outs <= beval sg (normb lg NG (FXb sz A L x z))).
    { intros z Hle. destruct (outs_fbd m (np_gens np) gs x z Hgs Hm Hnd Hkf Hcf Hdf Hgen Kx Hle) as [Fo _].
      pose proof (norm_c_le _ outs Fo) as Nc. unfold normb. cbn [beval].
      assert (6 * (beval sg (FXb sz A L x z) + 1) * logk (length outs) * (length outs + 1) <=
              6 * (beval sg (FXb sz A L x z) + 1) * beval sg lg * (beval sg NG + 1))
        by (apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; exact Hlog | lia]).
      nia. }
    assert (Igen : forall z, beval sg (gsz gs) <= beval sg z ->
              list_sum (map (fun f => 2 + in_rmap_c m f) gen) <= beval sg NG * (2 + beval sg (in_rmapb ct kz cols L MCc x (FXb sz A L x z)))).
    { intros z Hle. destruct (outs_fbd m (np_gens np) gs x z Hgs Hm Hnd Hkf Hcf Hdf Hgen Kx Hle) as [_ Ho].
      eapply Nat.le_trans; [apply list_sum_mul_le with (k := 2 + beval sg (in_rmapb ct kz cols L MCc x (FXb sz A L x z))) |].
      - intros [fr fvs] Hf. destruct (Ho _ (Sgen _ Hf)) as [Ef _]. cbn [fst] in Ef. subst fr.
        pose proof (in_rmap_le ct sz kz cols A L MCc sg KS HKL m (x, fvs) (FXb sz A L x z) Hm Kx
                      (entry_fbd ct sz A L MCc sg KS m x Hm z) Hcf Hkf (Hnd x)) as Hi.
        cbn [fst] in Hi. lia.
      - apply Nat.mul_le_mono_r. exact Lgen. }
    assert (Agen : forall z, beval sg (gsz gs) <= beval sg z ->
      fbd (beval sg (FXb sz A L x z)) (filter (fun f => negb (in_rmap m f)) gen)).
    { intros z Hle f Hf. apply filter_In in Hf as [Hf _].
      exact (proj1 (outs_fbd m (np_gens np) gs x z Hgs Hm Hnd Hkf Hcf Hdf Hgen Kx Hle) f (Sgen f Hf)). }
    assert (La : length (filter (fun f => negb (in_rmap m f)) gen) <= beval sg NG)
      by (eapply Nat.le_trans; [apply filter_length_le | exact Lgen]).
    rewrite rel_delta_eq. unfold rel_delta_c. fold outs gen x. cbn [fst snd].
    destruct (np_mode np) as [| cs |] eqn:Hmode.
    - (* KAll *)
      injection Hb as <- <- <- <-.
      pose proof (Ngen (gsz gs) (le_n _)). pose proof (Igen (gsz gs) (le_n _)).
      cbn [beval]. split; [lia |]. split; [exact La |]. split; [cbn; lia |].
      split; [apply Agen; lia |]. split; [intros f [] | exact (entry_fbd ct sz A L MCc sg KS m x Hm _)].
    - (* KAnti *)
      destruct (Hcand cs eq_refl) as [Hcr Hcl].
      destruct (gbounds ct sz kz cols dm A L MCc n lg cs) as [gc|] eqn:Hgc; [| discriminate].
      destruct (Hcl gc eq_refl) as [Hlgc Hfgc].
      set (NC := gcnt gc) in *.
      set (z' := BMax (gsz gs) (gsz gc)).
      set (F' := FXb sz A L x z') in *.
      destruct (kbounds ct sz kz cols A L MCc n (BMax (sz x) (gsz gc)) (np_keeps np)) as [kc|] eqn:Hkc; [| discriminate].
      injection Hb as <- <- <- <-.
      destruct (gbounds_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf cs m gc Hgc Hm Hnd Hkf Hcf Hdf
                  (fun r Hin => let '(conj a (conj b (conj c _))) := Hcr r Hin in conj a (conj b c))) as [Co' [Lo' _]].
      set (outs' := flat_map (flat_out m) cs) in *. fold NC in Lo'.
      destruct (outs_fbd m cs gc x z' Hgc Hm Hnd Hkf Hcf Hdf Hcr Kx ltac:(unfold z'; cbn [beval]; lia)) as [Fo' Ho'].
      assert (Hlog' : logk (length outs') <= beval sg lg) by (eapply Nat.le_trans; [apply logk_mono, Lo' | exact Hlgc]).
      pose proof (norm_c_le _ outs' Fo') as Nc'.
      assert (N' : norm_c outs' <= beval sg (normb lg NC F')).
      { unfold normb. cbn [beval].
        assert (X : logk (length outs') * (length outs' + 1) <= beval sg lg * (beval sg NC + 1)) by (apply Nat.mul_le_mono; lia).
        replace (6 * ((beval sg F' + 1) * (beval sg lg * (beval sg NC + 1)))) with (6 * (beval sg F' + 1) * (beval sg lg * (beval sg NC + 1))) by ring.
        eapply Nat.le_trans; [exact Nc' |]. rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l. exact X. }
      assert (Ln' : length (norm outs') <= beval sg NC) by (eapply Nat.le_trans; [apply norm_length | exact Lo']).
      assert (Lc : list_sum (map (lost_c m (np_keeps np)) (norm outs')) <= beval sg NC * beval sg kc).
      { eapply Nat.le_trans; [apply list_sum_mul_le with (k := beval sg kc) | apply Nat.mul_le_mono_r; exact Ln'].
        intros f Hf. apply (proj1 (norm_spec outs')) in Hf. destruct (Ho' f Hf) as [_ [Af Vf]].
        apply (lost_c_le ct sz kz cols A L MCc n sg KS HKL Hz Hcsf m (BMax (sz x) (gsz gc)) (np_keeps np) kc f Hkc Hm Hnd Hkf Hcf Af
                 ltac:(intros v Hv; specialize (Vf v Hv); cbn [beval]; lia)
                 ltac:(cbn [bfresh]; rewrite Hz, Hfgc; reflexivity) Hkeep). }
      assert (Fgen' : fbd (beval sg F') gen) by (intros f Hf; apply (proj1 (outs_fbd m (np_gens np) gs x z' Hgs Hm Hnd Hkf Hcf Hdf Hgen Kx ltac:(unfold z'; cbn [beval]; lia)) f (Sgen f Hf))).
      assert (Ff : fbd (beval sg F') (filter (lost m np) (norm outs'))) by (intros f Hf; apply filter_In in Hf as [Hf _]; apply Fo', norm_spec, Hf).
      pose proof (fresh_c_le _ _ _ Ff Fgen') as Fr.
      assert (Lf : length (filter (lost m np) (norm outs')) <= beval sg NC) by (eapply Nat.le_trans; [apply filter_length_le | exact Ln']).
      assert ((length (filter (lost m np) (norm outs')) + length gen + 1) * (beval sg F' + 1) <=
              (beval sg NC + (beval sg NG + 1)) * (beval sg F' + 1)) by (apply Nat.mul_le_mono_r; lia).
      pose proof (Ngen (gsz gs) (le_n _)). pose proof (Igen (gsz gs) (le_n _)).
      cbn [beval]. fold F'. split; [| split; [exact La | split]].
      + unfold F', z' in *. lia.
      + eapply Nat.le_trans; [apply fresh_length_le | exact Lf].
      + split; [apply Agen; unfold z'; cbn [beval]; lia |]. split; [| exact (entry_fbd ct sz A L MCc sg KS m x Hm _)].
        intros f Hf. apply fresh_incl in Hf. apply Ff, Hf.
    - (* KScan *)
      destruct (kbounds ct sz kz cols A L MCc n (sz x) (np_keeps np)) as [kc|] eqn:Hkc; [| discriminate].
      injection Hb as <- <- <- <-.
      set (Fx := FXb sz A L x (gsz gs)).
      destruct (Hrel x) as [Hn Hf].
      pose proof (entry_fbd ct sz A L MCc sg KS m x Hm (gsz gs)) as Fe. fold Fx in Fe.
      destruct (norm_c_sorted (rfacts m x) (Hso x)) as [Ne Ee]. rewrite Ee, Ne. unfold rfacts.
      pose proof (sorted_c_le _ _ Fe) as Sc.
      assert ((length (rm_get m (VStr x)) + 1) * (beval sg Fx + 1) <= (beval sg (ct x) + 1) * (beval sg Fx + 1))
        by (apply Nat.mul_le_mono_r; lia).
      pose proof (rm_get_c_le KS L m (VStr x) Hk (HKL _ Kx)) as Rg. unfold rfacts_c.
      assert (Lc : list_sum (map (lost_c m (np_keeps np)) (rm_get m (VStr x))) <= beval sg (ct x) * beval sg kc).
      { eapply Nat.le_trans; [apply list_sum_mul_le with (k := beval sg kc) | apply Nat.mul_le_mono_r; exact Hn].
        intros f Hfi. destruct (Hf f Hfi) as [_ [Af [_ Vf]]].
        apply (lost_c_le ct sz kz cols A L MCc n sg KS HKL Hz Hcsf m (sz x) (np_keeps np) kc f Hkc Hm Hnd Hkf Hcf Af Vf (Hz x) Hkeep). }
      assert (Fgen : fbd (beval sg Fx) gen) by (intros f Hf'; apply (proj1 (outs_fbd m (np_gens np) gs x (gsz gs) Hgs Hm Hnd Hkf Hcf Hdf Hgen Kx (le_n _)) f (Sgen f Hf'))).
      assert (Ff : fbd (beval sg Fx) (filter (lost m np) (rm_get m (VStr x)))) by (intros f Hf'; apply filter_In in Hf' as [Hf' _]; apply Fe, Hf').
      pose proof (fresh_c_le _ _ _ Ff Fgen) as Fr.
      assert (Lf : length (filter (lost m np) (rm_get m (VStr x))) <= beval sg (ct x)) by (eapply Nat.le_trans; [apply filter_length_le | exact Hn]).
      assert ((length (filter (lost m np) (rm_get m (VStr x))) + length gen + 1) * (beval sg Fx + 1) <=
              (beval sg (ct x) + (beval sg NG + 1)) * (beval sg Fx + 1)) by (apply Nat.mul_le_mono_r; lia).
      pose proof (Ngen (gsz gs) (le_n _)). pose proof (Igen (gsz gs) (le_n _)).
      unfold MC in *. cbn [beval]. fold Fx. split; [| split; [exact La | split]].
      + unfold Fx in *. lia.
      + eapply Nat.le_trans; [apply fresh_length_le | exact Lf].
      + split; [apply Agen; lia |]. split; [| exact Fe].
        intros f Hf'. apply fresh_incl in Hf'. apply Ff, Hf'.
  Qed.
End DeltaThm.

Section StepThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.

  (** What [rel_delta_le] needs of a relation's plan. *)
  Definition np_ok (np : nplan) : Prop :=
    In (VStr (np_rel np)) KS /\
    rules_ok ct sz kz cols A L MCc n lg sg KS (np_rel np) (np_gens np) /\
    (forall gs, gbounds ct sz kz cols dm A L MCc n lg (np_gens np) = Some gs -> logk (beval sg (gcnt gs)) <= beval sg lg) /\
    (forall cs, np_mode np = KAnti cs -> rules_ok ct sz kz cols A L MCc n lg sg KS (np_rel np) cs /\
       forall gc, gbounds ct sz kz cols dm A L MCc n lg cs = Some gc -> logk (beval sg (gcnt gc)) <= beval sg lg /\ bfresh n (gsz gc) = true) /\
    (forall k y, In k (np_keeps np) -> In y (body_rels (snd k)) -> In (VStr y) KS).

  Theorem next_one_le : forall m np c na nr F acc ad rm ch,
    dbound ct sz kz cols dm A L MCc n lg np = Some (c, na, nr, F) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> np_ok np -> keys_in KS acc ->
    next_one_c m (acc, ad, rm, ch) np <=
      beval sg c + (2 * MCc + 6) + (beval sg (ct (np_rel np)) + 1) * (beval sg F + 1) +
      (beval sg (ct (np_rel np)) + beval sg nr + 1) * (beval sg F + 1) +
      (beval sg na + (beval sg (ct (np_rel np)) + 1)) * (beval sg F + 1) + (beval sg na + beval sg nr) /\
    forall acc' ad' rm' ch', next_one m (acc, ad, rm, ch) np = (acc', ad', rm', ch') ->
    keys_in KS acc' /\ length ad' <= beval sg na + length ad /\ length rm' <= beval sg nr + length rm /\
    (forall f, In f ad' -> In f ad \/ (In f (fst (rel_delta m np)) /\ fsize f <= beval sg F)) /\
    (forall f, In f rm' -> In f rm \/ (In f (snd (rel_delta m np)) /\ fsize f <= beval sg F)) /\
    length ch' <= 1 + length ch.
  Proof.
    intros m np c na nr F acc ad rm ch Hb Hm Hso Hkf Hcf Hdf [Kx [Hg [Hlg [Hc Hk]]]] Hka.
    destruct (rel_delta_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf m np c na nr F Hb Hm Hso Hkf Hcf Hdf Kx Hg Hlg Hc Hk)
      as [Cd [La [Lr [Fa [Fr Fe]]]]].
    pose proof Hm as [Hk0 [W [HMC Hrel]]].
    set (x := np_rel np) in *.
    unfold next_one_c, next_one. fold x. destruct (rel_delta m np) as [a r] eqn:Erd. cbn [fst snd] in *.
    destruct (Hrel x) as [Hn _].
    destruct (nonempty a || nonempty r); (split; [| intros acc' ad' rm' ch' Eq; injection Eq as <- <- <- <-]).
    - destruct (norm_c_sorted (rfacts m x) (Hso x)) as [Ne Ee]. rewrite Ee, Ne. unfold rfacts, rfacts_c.
      pose proof (rm_set_c_le KS L HKL acc x Hka Kx) as Cs.
      pose proof (rm_get_c_le KS L m (VStr x) Hk0 (HKL _ Kx)) as Cg.
      pose proof (sorted_c_le _ _ Fe) as Sc.
      pose proof (fresh_c_le _ _ _ Fe Fr) as Cf.
      pose proof (fresh_length_le (rm_get m (VStr x)) r) as Lf.
      assert (Ff : fbd (beval sg F) (fresh (rm_get m (VStr x)) r)) by (apply fresh_fbd, Fe).
      pose proof (merge_c_le _ _ _ Fa Ff) as Cm.
      assert ((length (rm_get m (VStr x)) + 1) * (beval sg F + 1) <= (beval sg (ct x) + 1) * (beval sg F + 1))
        by (apply Nat.mul_le_mono_r; lia).
      assert ((length (rm_get m (VStr x)) + length r + 1) * (beval sg F + 1) <= (beval sg (ct x) + beval sg nr + 1) * (beval sg F + 1))
        by (apply Nat.mul_le_mono_r; lia).
      assert ((length a + length (fresh (rm_get m (VStr x)) r) + 1) * (beval sg F + 1) <=
              (beval sg na + (beval sg (ct x) + 1)) * (beval sg F + 1)) by (apply Nat.mul_le_mono_r; lia).
      unfold MC in *. lia.
    - split; [apply keys_in_set; auto |]. rewrite !length_app.
      split; [lia |]. split; [lia |].
      split; [intros f Hf; apply in_app_or in Hf as [Hf | Hf]; [right; split; [exact Hf | apply Fa, Hf] | left; exact Hf] |].
      split; [intros f Hf; apply in_app_or in Hf as [Hf | Hf]; [right; split; [exact Hf | apply Fr, Hf] | left; exact Hf] |].
      cbn [length]. lia.
    - lia.
    - split; [exact Hka |]. split; [lia |]. split; [lia |].
      split; [intros f Hf; left; exact Hf |]. split; [intros f Hf; left; exact Hf | lia].
  Qed.
End StepThm.

Section StepsThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc n : nat.
  Variable lg : bexp.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis Hz : forall x, bfresh n (sz x) = true.
  Hypothesis Hcsf : forall x k, sfresh n (cols x k) = true.
  Variable nb : nplan -> bexp * bexp * bexp * bexp.

  Definition nb_c (np : nplan) : nat :=
    let '(c, na, nr, F) := nb np in
    beval sg c + (2 * MCc + 6) + (beval sg (ct (np_rel np)) + 1) * (beval sg F + 1) +
    (beval sg (ct (np_rel np)) + beval sg nr + 1) * (beval sg F + 1) +
    (beval sg na + (beval sg (ct (np_rel np)) + 1)) * (beval sg F + 1) + (beval sg na + beval sg nr).
  Definition nb_a (np : nplan) : nat := let '(_, na, _, _) := nb np in beval sg na.
  Definition nb_r (np : nplan) : nat := let '(_, _, nr, _) := nb np in beval sg nr.
  Definition nb_f (np : nplan) : nat := let '(_, _, _, F) := nb np in beval sg F.

  Theorem next_steps_le : forall (q : nplan -> bool) (qc : nplan -> nat) (m : rmap) (nps : list nplan) (acc : rmap) (ad rm : db) (ch : list rel) (FM : nat),
    (forall np, In np nps -> dbound ct sz kz cols dm A L MCc n lg np = Some (nb np) /\ np_ok ct sz kz cols dm A L MCc n lg sg KS np /\ nb_f np <= FM) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> keys_in KS acc ->
    fold_c (fun st np => qc np + if q np then 0 else next_one_c m st np)
           (fun st np => if q np then st else next_one m st np) nps (acc, ad, rm, ch) <=
      1 + list_sum (map (fun np => qc np + nb_c np) nps) /\
    forall acc' ad' rm' ch', fold_left (fun st np => if q np then st else next_one m st np) nps (acc, ad, rm, ch) = (acc', ad', rm', ch') ->
    keys_in KS acc' /\ length ad' <= list_sum (map nb_a nps) + length ad /\ length rm' <= list_sum (map nb_r nps) + length rm /\
    (forall f, In f ad' -> In f ad \/ fsize f <= FM) /\ (forall f, In f rm' -> In f rm \/ fsize f <= FM) /\
    length ch' <= length nps + length ch.
  Proof.
    intros q qc m nps. induction nps as [|np nps IH]; intros acc ad rm ch FM Hn Hm Hso Hkf Hcf Hdf Hk.
    - cbn. split; [lia |]. intros acc' ad' rm' ch' Eq. injection Eq as <- <- <- <-.
      split; [exact Hk |]. split; [lia |]. split; [lia |]. split; [auto |]. split; [auto | lia].
    - destruct (Hn np (or_introl eq_refl)) as [Hd [Hok HF]].
      cbn [fold_c fold_left map]. rewrite !lsum_cons.
      destruct (nb np) as [[[c na] nr] F] eqn:Enb.
      destruct (next_one_le ct sz kz cols dm A L MCc n lg sg KS HKL Hz Hcsf m np c na nr F acc ad rm ch Hd Hm Hso Hkf Hcf Hdf Hok Hk) as [C1 C2].
      destruct (q np).
      + destruct (IH acc ad rm ch FM (fun np0 H0 => Hn np0 (or_intror H0)) Hm Hso Hkf Hcf Hdf Hk) as [I1 I2].
        split; [unfold nb_c at 1; rewrite Enb; cbv beta iota; lia |].
        intros acc' ad' rm' ch' Ef. cbv iota in Ef.
        destruct (I2 acc' ad' rm' ch' Ef) as [K1 [K2 [K3 [K4 [K5 K6]]]]]. unfold nb_a at 1, nb_r at 1. rewrite Enb.
        split; [exact K1 |]. split; [lia |]. split; [lia |]. split; [exact K4 |]. split; [exact K5 | cbn [length]; lia].
      + destruct (next_one m (acc, ad, rm, ch) np) as [[[acc1 ad1] rm1] ch1] eqn:Eno.
        destruct (C2 acc1 ad1 rm1 ch1 Eno) as [N1 [N2 [N3 [N4 [N5 N6]]]]].
        destruct (IH acc1 ad1 rm1 ch1 FM (fun np0 H0 => Hn np0 (or_intror H0)) Hm Hso Hkf Hcf Hdf N1) as [I1 I2].
        unfold nb_f in HF. rewrite Enb in HF.
        split; [unfold nb_c at 1; rewrite Enb; cbv beta iota; eapply Nat.le_trans; [apply Nat.add_le_mono; [apply Nat.add_le_mono_l; exact C1 | exact I1] |]; lia |].
        intros acc' ad' rm' ch' Ef. cbv iota in Ef.
        destruct (I2 acc' ad' rm' ch' Ef) as [K1 [K2 [K3 [K4 [K5 K6]]]]]. unfold nb_a at 1, nb_r at 1. rewrite Enb.
        split; [exact K1 |]. split; [lia |]. split; [lia |].
        split; [intros f Hf; destruct (K4 f Hf) as [H | H]; [destruct (N4 f H) as [H' | [_ H']]; [left; exact H' | right; lia] | right; exact H] |].
        split; [intros f Hf; destruct (K5 f Hf) as [H | H]; [destruct (N5 f H) as [H' | [_ H']]; [left; exact H' | right; lia] | right; exact H] |].
        cbn [length]. lia.
  Qed.
End StepsThm.
