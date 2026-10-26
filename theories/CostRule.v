(** * CostRule: what a compiled rule's output costs, and how big it is

    [plan_out_c m pr] is the cost of [Plan.plan_out m pr]: a copy rule
    filters its relation's facts; another rule looks its atoms' relations
    up once ([resolve_plan]), runs its body ([rexec]) and evaluates its head
    on each solution ([heads_out]), grouping them when it aggregates.

    [rbound] bounds a rule from the bounds on the map's relations: the cost
    of its output, the number of facts and the size of their values
    ([plan_out_le]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr Plan CostBase CostMap CostRmap CostExpr CostPlan CostAgg.
Import ListNotations.
Set Default Timeout 120.

(** ** Costs *)

Definition ceval_list_c (sv : list value) (es : list cexpr) : nat :=
  1 + list_sum (map (fun e => 1 + ccost sv e) es).

Definition heads_out_c (pr : prule) (sl : list (list value)) : nat :=
  match pr_agg pr with
  | None => 1 + list_sum (map (fun sv => 2 + ceval_list_c sv (pr_args pr)) sl)
  | Some ce =>
      1 + list_sum (map (fun sv => 3 + ceval_list_c sv (pr_args pr) + ccost sv ce) sl) +
      apply_agg_c (flat_map (fun sv => match ceval_list sv (pr_args pr), ceval sv ce with
                                       | Some k, Some v => [(k, v)]
                                       | _, _ => []
                                       end) sl)
  end.

Definition resolve_c (m : rmap) (p : pplan) : nat :=
  1 + list_sum (map (fun st => 1 + match st with PScan r _ _ | PNot r _ _ => find_c (VStr r) m | _ => 0 end) p).

Definition plan_out_c (m : rmap) (pr : prule) : nat :=
  match pr_copy pr with
  | Some (x, _) => rm_get_c m (VStr x) + 1 + list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x)))
  | None =>
      let rp := resolve_plan m (pr_plan pr) in
      resolve_c m (pr_plan pr) + 1 + length rp +
      if rp_empty rp then 0 else rexec_c rp [] + heads_out_c pr (rexec rp [])
  end.

(** ** Bounds *)

Fixpoint maxb (l : list bexp) : bexp := match l with [] => BC 0 | b :: l' => BMax b (maxb l') end.
Fixpoint sumb (l : list bexp) : bexp := match l with [] => BC 0 | b :: l' => BAdd b (sumb l') end.

Fixpoint ebounds (n : nat) (G : list (string * shape)) (es : list expr) : option (list (shape * bexp)) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match ebound n G e, ebounds n G es' with
      | Some p, Some ps => Some (p :: ps)
      | _, _ => None
      end
  end.

(** The slots a rule's compiled body reads and its head's expressions bind. *)
Definition rule_K (r : rule) : nat :=
  2 + lvars (body r) + list_sum (map bdepth (head_args r)) + match ragg r with Some e => bdepth e | None => 0 end.

Section Rule.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.

  (** A rule's cost, number of facts and largest value; [lg] bounds
      [logk] of its number of solutions (for an aggregate's sort). *)
  Definition rbound (lg : bexp) (r : rule) : option (bexp * bexp * bexp) :=
    let K := rule_K r in
    match copy_of r with
    | Some (x, _) =>
        Some (BAdd (BC (MCc + 3)) (BMul (ct x) (BC (A + 2))), ct x, sz x)
    | None =>
        match lbound ct sz kz cols A L K MCc n [] (body r), lgamma cols n [] (body r) with
        | Some (cb, sb), Some Gf =>
            match ebounds n Gf (head_args r) with
            | Some hs =>
                let argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs) in
                let argz := maxb (map (fun p => flat (fst p)) hs) in
                let res := BC (2 + 2 * length (body r) * (MCc + 2)) in
                match ragg r with
                | None =>
                    Some (BAdd res (BAdd cb (BAdd (BC 1) (BMul sb (BAdd (BC 3) argc)))), sb, argz)
                | Some e =>
                    match ebound n Gf e with
                    | Some (se, ce) =>
                        let kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)) in
                        let vz := flat se in
                        Some (BAdd res (BAdd cb (BAdd (BC 1) (BAdd (BMul sb (BAdd (BC 4) (BAdd argc (BMul (BC K) ce))))
                                (BMul (BC 20) (BMul (BAdd kzb (BAdd vz (BC 2))) (BMul lg (BAdd sb (BC 1)))))))),
                              sb, BMax argz (BAdd (BC 1) (BMul sb (BAdd (BC 1) vz))))
                    | None => None
                    end
                end
            | None => None
            end
        | _, _ => None
        end
    end.
End Rule.

(** ** Helpers *)

Lemma evars_length : forall es xs, evars es = Some xs -> length xs = length es.
Proof.
  induction es as [|e es IH]; intros xs H; cbn [evars] in H; [injection H as <-; reflexivity |].
  destruct e; try discriminate. destruct (evars es) as [ys|] eqn:E; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma copy_of_spec : forall r x k, copy_of r = Some (x, k) ->
  ragg r = None /\ head r = x /\ k = length (head_args r) /\ exists ps, body r = [LPos x ps].
Proof.
  intros r x k H. unfold copy_of in H.
  destruct (ragg r); [discriminate |]. destruct (body r) as [|[y ps| | | |] [|]] eqn:Eb; try discriminate.
  destruct (pvars ps) as [xs|]; [| discriminate]. destruct (evars (head_args r)) as [ys|] eqn:Ee; [| discriminate].
  destruct (String.eqb (head r) y && distinct xs && (if list_eq_dec string_dec xs ys then true else false)) eqn:C;
    [| discriminate].
  injection H as <- <-. apply andb_true_iff in C as [C C3]. apply andb_true_iff in C as [C1 _].
  apply String.eqb_eq in C1. destruct (list_eq_dec string_dec xs ys) as [<- |]; [| discriminate].
  split; [reflexivity |]. split; [exact C1 |]. split; [apply evars_length, Ee |]. exists ps. reflexivity.
Qed.

Lemma cbody_plan_length : forall ls rels cx, length (fst (cbody rels cx ls)) = length ls.
Proof.
  induction ls as [|l ls IH]; intros rels cx; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody].
  - destruct (ccols cx ps) as [os cx1]. specialize (IH rels cx1). destruct (cbody rels cx1 ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
Qed.

Lemma cbody_length : forall ls rels cx, length (snd (cbody rels cx ls)) <= length cx + lvars ls.
Proof.
  induction ls as [|l ls IH]; intros rels cx; [cbn; lia |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody lvars].
  - pose proof (ccols_length ps cx). destruct (ccols cx ps) as [os cx1]. cbn [snd] in *.
    specialize (IH rels cx1). destruct (cbody rels cx1 ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
  - specialize (IH rels cx). destruct (cbody rels cx ls). cbn in *. lia.
  - specialize (IH rels (x :: cx)). destruct (cbody rels (x :: cx) ls). cbn in *. lia.
Qed.

Lemma apply_agg_length : forall h ps, length (apply_agg_ps h ps) <= length ps.
Proof.
  intros h ps. unfold apply_agg_ps. destruct ps as [|[k0 v0] ps']; [cbn; lia |].
  destruct (forallb _ _); [cbn; lia |]. rewrite length_map.
  destruct (runs_parts (ksort ((k0, v0) :: ps'))) as [_ [_ RL]]. rewrite (Permutation_length (ksort_perm _)) in RL. exact RL.
Qed.

Lemma beval_sumb : forall sg l, beval sg (sumb l) = list_sum (map (beval sg) l).
Proof. intros sg l. induction l as [|b l IH]; cbn [sumb beval map]; [reflexivity |]. rewrite lsum_cons, IH. reflexivity. Qed.

Lemma maxb_in : forall sg l b, In b l -> beval sg b <= beval sg (maxb l).
Proof. intros sg l. induction l as [|c l IH]; intros b H; [contradiction |]. cbn [maxb beval]. destruct H as [<- | H]; [lia |]. specialize (IH b H). lia. Qed.

(** Head expressions: their cost compiled, their values' sizes. *)
Lemma ebounds_sound : forall es n G hs cx sv sg K, ebounds n G es = Some hs -> gfresh n G ->
  envb G (combine cx sv) sg -> length sv = length cx -> 1 + length cx + list_sum (map bdepth es) <= K ->
  list_sum (map (fun e => 1 + ccost sv e) (map (cexp cx) es)) <= beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) /\
  forall vs, eval_exprs (combine cx sv) es = Some vs ->
    (forall v, In v vs -> vsize v <= beval sg (maxb (map (fun p => flat (fst p)) hs))) /\
    vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))).
Proof.
  induction es as [|e es IH]; intros n G hs cx sv sg K Hb HG HE Hl HK; cbn [ebounds] in Hb.
  - injection Hb as <-. cbn. split; [lia |]. intros vs Hv. injection Hv as <-. unfold vlsize. cbn. split; [tauto | lia].
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    cbn [map list_sum] in HK |- *. rewrite lsum_cons in HK |- *.
    destruct (IH n G hs' cx sv sg K Hs HG HE Hl ltac:(lia)) as [C1 C2].
    destruct (ecost_ebound e n G s c (combine cx sv) sg He HG HE) as [Ce Se].
    pose proof (ccost_cexp e cx sv K Hl ltac:(lia)) as Cc.
    assert (K * ecost (combine cx sv) e <= K * beval sg c) by (apply Nat.mul_le_mono_l; exact Ce).
    cbn [sumb beval snd fst]. split; [lia |].
    intros vs Hv. cbn [eval_exprs] in Hv.
    destruct (eval (combine cx sv) e) as [v|] eqn:Ev; [| discriminate].
    destruct (eval_exprs (combine cx sv) es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    destruct (C2 vs' eq_refl) as [V1 V2]. pose proof (fits_flat s v sg (Se v eq_refl)) as Fv.
    split.
    + intros w [<- | Hw]; cbn [maxb map beval]; [lia | specialize (V1 w Hw); cbn [maxb map beval] in V1; lia].
    + unfold vlsize in *. cbn [map] in *. rewrite lsum_cons. cbn [beval] in *. lia.
Qed.

Lemma ebounds_fits : forall es n G hs E sg, ebounds n G es = Some hs -> gfresh n G -> envb G E sg ->
  forall vs, eval_exprs E es = Some vs -> forall k v, nth_error vs k = Some v ->
  exists s c, nth_error hs k = Some (s, c) /\ fits sg v s.
Proof.
  induction es as [|e es IH]; intros n G hs E sg Hb HG HE vs Hv k v Hk; cbn [ebounds] in Hb.
  - injection Hb as <-. cbn in Hv. injection Hv as <-. destruct k; discriminate.
  - destruct (ebound n G e) as [[s c]|] eqn:He; [| discriminate].
    destruct (ebounds n G es) as [hs'|] eqn:Hs; [| discriminate]. injection Hb as <-.
    cbn [eval_exprs] in Hv. destruct (eval E e) as [w|] eqn:Ew; [| discriminate].
    destruct (eval_exprs E es) as [vs'|] eqn:Evs; [| discriminate]. injection Hv as <-.
    destruct k as [|k]; cbn [nth_error] in *.
    + injection Hk as <-. exists s, c. split; [reflexivity |]. apply (proj2 (ecost_ebound e n G s c E sg He HG HE)), Ew.
    + exact (IH n G hs' E sg Hs HG HE vs' Evs k v Hk).
Qed.

Section RuleProof.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Definition rcol (r : rule) (k : nat) : shape :=
    match copy_of r with
    | Some (x, _) => cols x k
    | None =>
        match lgamma cols n [] (body r) with
        | Some Gf => match ebounds n Gf (head_args r) with
                     | Some hs => match nth_error hs k with Some (s, _) => s | None => SL (BC 0) end
                     | None => SL (BC 0)
                     end
        | None => SL (BC 0)
        end
    end.

  Definition rsols (r : rule) : bexp :=
    match lbound ct sz kz cols A L (rule_K r) MCc n [] (body r) with Some (_, sb) => sb | None => BC 0 end.

End RuleProof.

Lemma eval_exprs_len : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E. induction es as [|a es IH]; intros vs H; cbn [eval_exprs] in H; [injection H as <-; reflexivity |].
  destruct (eval E a); [| discriminate]. destruct (eval_exprs E es) as [vs'|] eqn:E'; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma cbody_rels : forall ls rels cx st, In st (fst (cbody rels cx ls)) ->
  match st with PScan r _ _ | PNot r _ _ => In r (body_rels ls) | _ => True end.
Proof.
  induction ls as [|l ls IH]; intros rels cx st Hin; [contradiction |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [cbody body_rels] in *.
  - destruct (ccols cx ps) as [os cx1]. destruct (cbody rels cx1 ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [left; reflexivity |]. pose proof (IH rels cx1 st) as H. rewrite Hp in H.
    specialize (H Hin). destruct st; auto; right; exact H.
  - destruct (cbody rels cx ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [left; reflexivity |]. pose proof (IH rels cx st) as H. rewrite Hp in H.
    specialize (H Hin). destruct st; auto; right; exact H.
  - destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels (x :: cx) st) as H. rewrite Hp in H. exact (H Hin).
  - destruct (cbody rels cx ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels cx st) as H. rewrite Hp in H. exact (H Hin).
  - destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hp. cbn [fst] in Hin.
    destruct Hin as [<- | Hin]; [exact I |]. pose proof (IH rels (x :: cx) st) as H. rewrite Hp in H. exact (H Hin).
Qed.

Section RuleThm.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L MCc n : nat.
  Variable sg : nat -> nat.

  Theorem plan_out_le : forall r KS m lg c cnt z,
    rbound ct sz kz cols A L MCc n lg r = Some (c, cnt, z) ->
    mbd ct sz A L MCc sg KS m -> (forall x, NoDup (rm_get m (VStr x))) -> kfun kz m -> cfits cols sg m ->
    (forall k, In k KS -> vsize k <= L) ->
    (forall x, In x (body_rels (body r)) -> In (VStr x) KS) ->
    (forall x, bfresh n (sz x) = true) -> (forall x k, sfresh n (cols x k) = true) ->
    logk (beval sg (rsols ct sz kz cols A L MCc n r)) <= beval sg lg ->
    plan_out_c m (compile_rule r) <= beval sg c /\
    length (plan_out m (compile_rule r)) <= beval sg cnt /\
    forall f, In f (plan_out m (compile_rule r)) ->
      fst f = head r /\ length (snd f) <= length (head_args r) + 1 /\ (forall v, In v (snd f) -> vsize v <= beval sg z) /\
      forall k v, nth_error (snd f) k = Some v -> k < length (head_args r) -> fits sg v (rcol cols n r k).
  Proof.
    intros r KS m lg c cnt z Hb Hm Hnd Hkf Hcf HKL HKS Hz Hcsf Hlg.
    pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
    unfold rbound in Hb. unfold compile_rule.
    destruct (cbody (ix_rels [] (body r)) [] (body r)) as [p cx] eqn:Hcb.
    unfold plan_out, plan_out_c. cbn [pr_copy pr_plan pr_args pr_agg pr_head].
    destruct (copy_of r) as [[x k]|] eqn:Hcp.
    - (* a copy rule *)
      injection Hb as <- <- <-. destruct (copy_of_spec r x k Hcp) as [Ha [Hh [Hk' [ps Hbd]]]].
      assert (Kx : In (VStr x) KS) by (apply HKS; rewrite Hbd; left; reflexivity).
      destruct (Hrel x) as [Hn Hf].
      pose proof (rm_get_c_le KS L m (VStr x) Hk (HKL _ Kx)) as Hg.
      assert (S1 : list_sum (map (fun f => 2 + length (snd f)) (rm_get m (VStr x))) <= length (rm_get m (VStr x)) * (A + 2)).
      { apply list_sum_mul_le. intros f Hin. destruct (Hf f Hin) as [_ [HA _]]. lia. }
      assert (length (rm_get m (VStr x)) * (A + 2) <= beval sg (ct x) * (A + 2)) by (apply Nat.mul_le_mono_r; exact Hn).
      cbn [beval]. split; [lia |]. split.
      + eapply Nat.le_trans; [apply filter_length_le | exact Hn].
      + intros f Hin. apply filter_In in Hin as [Hin Hl]. apply Nat.eqb_eq in Hl.
        destruct (Hf f Hin) as [Ef [_ [_ HZ]]]. split; [rewrite Ef; symmetry; exact Hh |].
        split; [lia |]. split; [exact HZ |].
        intros k0 v Hk0 _. unfold rcol. rewrite Hcp. apply (Hcf x f Hin k0 v Hk0).
    - set (K := rule_K r) in *.
      destruct (lbound ct sz kz cols A L K MCc n [] (body r)) as [[cb sb]|] eqn:Hl1; [| discriminate].
      destruct (lgamma cols n [] (body r)) as [Gf|] eqn:Hg1; [| discriminate].
      destruct (ebounds n Gf (head_args r)) as [hs|] eqn:Hh; [| discriminate].
      assert (Hrs : rsols ct sz kz cols A L MCc n r = sb) by (unfold rsols; fold K; rewrite Hl1; reflexivity).
      rewrite Hrs in Hlg.
      assert (G0 : gfresh n []) by (intros y q []).
      assert (E0 : envb [] (combine [] []) sg) by (intros y q Hy; discriminate).
      assert (HK0 : 1 + length (@nil string) + lvars (body r) <= K) by (unfold K, rule_K; cbn; lia).
      destruct (rexec_c_le ct sz kz cols A L K MCc n sg (body r) KS (ix_rels [] (body r)) [] [] m [] cb sb Hl1 G0 E0 eq_refl Hm Hnd Hkf Hcf HKS Hz Hcsf HK0)
        as [Rc Rl].
      rewrite Hcb in Rc, Rl. cbn [fst] in Rc, Rl.
      assert (Env : forall sv, In sv (rexec (resolve_plan m p) []) ->
                envb Gf (combine cx sv) sg /\ length sv = length cx /\ gfresh n Gf).
      { intros sv Hin. pose proof (rexec_env ct sz cols A L MCc n sg (body r) KS (ix_rels [] (body r)) [] [] m [] Gf sv Hg1 G0 E0 eq_refl Hm Hcf Hcsf) as H.
        rewrite Hcb in H. apply H, Hin. }
      assert (Lcx : length cx <= lvars (body r)).
      { pose proof (cbody_length (body r) (ix_rels [] (body r)) []) as H. rewrite Hcb in H. cbn in H. lia. }
      assert (Kh : 1 + length cx + list_sum (map bdepth (head_args r)) <= K) by (unfold K, rule_K; lia).
      (* the lookups *)
      assert (Lp : length p = length (body r)).
      { pose proof (cbody_plan_length (body r) (ix_rels [] (body r)) []) as H. rewrite Hcb in H. exact H. }
      assert (Rv : resolve_c m p <= 1 + length p * (1 + MCc)).
      { unfold resolve_c. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros st Hin.
        pose proof (cbody_rels (body r) (ix_rels [] (body r)) [] st) as Hr. rewrite Hcb in Hr. specialize (Hr Hin).
        destruct st as [r0 k0 os | r0 k0 os | e | e | e]; try lia;
          pose proof (find_mc KS L m (VStr r0) Hk (HKL _ (HKS r0 Hr))); lia. }
      assert (Lrp : length (resolve_plan m p) = length p) by (unfold resolve_plan; apply length_map).
      set (sl := rexec (resolve_plan m p) []) in *.
      (* each solution's head *)
      assert (Hd : forall sv, In sv sl ->
        list_sum (map (fun e => 1 + ccost sv e) (map (cexp cx) (head_args r))) <=
          beval sg (sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) /\
        forall vs, ceval_list sv (map (cexp cx) (head_args r)) = Some vs ->
          length vs = length (head_args r) /\
          (forall v, In v vs -> vsize v <= beval sg (maxb (map (fun p => flat (fst p)) hs))) /\
          vlsize vs <= beval sg (BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs)))).
      { intros sv Hin. destruct (Env sv Hin) as [HE [Hl HGf]].
        destruct (ebounds_sound (head_args r) n Gf hs cx sv sg K Hh HGf HE Hl Kh) as [C1 C2].
        split; [exact C1 |]. intros vs Hv. rewrite ceval_list_correct in Hv by exact Hl.
        split; [eapply eval_exprs_len; eauto | apply C2, Hv]. }
      (* each head argument's value fits its column's shape *)
      assert (Hcol : forall sv, In sv sl -> forall vs, ceval_list sv (map (cexp cx) (head_args r)) = Some vs ->
                forall k v, nth_error vs k = Some v -> fits sg v (rcol cols n r k)).
      { intros sv Hin vs Hv k v Hkk. destruct (Env sv Hin) as [HE [Hl HGf]]. rewrite ceval_list_correct in Hv by exact Hl.
        destruct (ebounds_fits _ _ _ _ _ _ Hh HGf HE vs Hv k v Hkk) as [s0 [c0 [Hs0 Fs0]]].
        unfold rcol. rewrite Hcp, Hg1, Hh, Hs0. exact Fs0. }
      set (argc := sumb (map (fun p => BAdd (BC 1) (BMul (BC K) (snd p))) hs)) in *.
      set (argz := maxb (map (fun p => flat (fst p)) hs)) in *.
      set (kzb := BAdd (BC 1) (sumb (map (fun p => BAdd (BC 1) (flat (fst p))) hs))) in *.
      destruct (ragg r) as [e|] eqn:Ha.
      + destruct (ebound n Gf e) as [[se ce]|] eqn:He; [| discriminate]. injection Hb as <- <- <-.
        cbn [option_map].
        assert (Ke : 1 + length cx + bdepth e <= K) by (unfold K, rule_K; rewrite Ha; lia).
        assert (He2 : forall sv, In sv sl -> ccost sv (cexp cx e) <= K * beval sg ce /\
                  forall v, ceval sv (cexp cx e) = Some v -> vsize v <= beval sg (flat se)).
        { intros sv Hin. destruct (Env sv Hin) as [HE [Hl HGf]].
          destruct (ecost_ebound e n Gf se ce (combine cx sv) sg He HGf HE) as [Ce Se].
          pose proof (ccost_cexp e cx sv K Hl Ke) as Cc.
          split; [assert (K * ecost (combine cx sv) e <= K * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce); lia |].
          intros v Hv. rewrite cexp_correct in Hv by exact Hl. apply fits_flat, Se, Hv. }
        set (pairs := flat_map (fun sv => match ceval_list sv (map (cexp cx) (head_args r)), ceval sv (cexp cx e) with
                                          | Some k, Some v => [(k, v)] | _, _ => [] end) sl).
        assert (Lpairs : length pairs <= length sl).
        { unfold pairs. rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := 1) | lia].
          intros sv _. destruct (ceval_list sv (map (cexp cx) (head_args r))), (ceval sv (cexp cx e)); cbn; lia. }
        assert (Bp : kvbd (beval sg kzb) (beval sg (flat se)) pairs).
        { intros [k0 v0] Hin. unfold pairs in Hin. apply in_flat_map in Hin as [sv [Hsv Hin]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [k1|] eqn:E1; [| contradiction].
          destruct (ceval sv (cexp cx e)) as [v1|] eqn:E2; [| contradiction].
          destruct Hin as [Eq | []]. injection Eq as <- <-. cbn [fst snd].
          split; [apply (proj2 (Hd sv Hsv) k1 E1) | apply (proj2 (He2 sv Hsv) v1 E2)]. }
        assert (Lg : logk (length pairs) <= beval sg lg).
        { eapply Nat.le_trans; [apply logk_mono; eapply Nat.le_trans; [exact Lpairs | exact Rl] | exact Hlg]. }
        pose proof (apply_agg_c_le _ _ pairs Bp) as Ag.
        assert (Ag' : apply_agg_c pairs <= 20 * (beval sg kzb + beval sg (flat se) + 2) * beval sg lg * (beval sg sb + 1)).
        { eapply Nat.le_trans; [exact Ag |].
          apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; exact Lg | lia]. }
        assert (Hsum : list_sum (map (fun sv => 3 + ceval_list_c sv (map (cexp cx) (head_args r)) + ccost sv (cexp cx e)) sl) <=
                       length sl * (4 + beval sg argc + K * beval sg ce)).
        { apply list_sum_mul_le. intros sv Hin. unfold ceval_list_c.
          pose proof (proj1 (Hd sv Hin)). pose proof (proj1 (He2 sv Hin)). lia. }
        assert (length sl * (4 + beval sg argc + K * beval sg ce) <= beval sg sb * (4 + beval sg argc + K * beval sg ce))
          by (apply Nat.mul_le_mono_r; exact Rl).
        split; [| split].
        * unfold heads_out_c. cbn [pr_agg pr_args]. fold pairs.
          cbn [beval]. destruct (rp_empty (resolve_plan m p)); lia.
        * destruct (rp_empty (resolve_plan m p)); [cbn; lia |]. unfold heads_out. cbn [pr_agg pr_args pr_head].
          fold pairs. pose proof (apply_agg_length (head r) pairs). lia.
        * intros f Hin. destruct (rp_empty (resolve_plan m p)); [contradiction |].
          unfold heads_out in Hin. cbn [pr_agg pr_args pr_head] in Hin. fold pairs in Hin.
          destruct (apply_agg_out (head r) pairs f Hin) as [Ef [k0 [l0 [Es [[v0 Hk0] [Hl0 Ll0]]]]]].
          split; [exact Ef |]. rewrite Es. rewrite length_app. cbn [length].
          unfold pairs in Hk0. apply in_flat_map in Hk0 as [sv [Hsv Hk0]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [k1|] eqn:E1; [| contradiction].
          destruct (ceval sv (cexp cx e)) as [v1|] eqn:E2; [| contradiction].
          destruct Hk0 as [Eq | []]. injection Eq as <- <-.
          destruct (proj2 (Hd sv Hsv) k1 E1) as [Lk [Vk _]].
          split; [lia |].
          split; [| intros k v Hkk Hlt; rewrite nth_error_app1 in Hkk by lia; exact (Hcol sv Hsv k1 E1 k v Hkk)].
          intros v Hv. apply in_app_or in Hv as [Hv | [<- | []]].
          -- cbn [beval]. specialize (Vk v Hv). lia.
          -- assert (Vl : vbd (beval sg (flat se)) l0).
             { intros w Hw. apply Hl0 in Hw. apply in_map_iff in Hw as [[kk vv] [<- Hw]]. apply (Bp _ Hw). }
             pose proof (list_to_value_size _ l0 Vl).
             assert (length l0 * (beval sg (flat se) + 1) <= beval sg sb * (1 + beval sg (flat se)))
               by (rewrite Nat.add_comm; apply Nat.mul_le_mono_r; lia).
             cbn [beval]. lia.
      + injection Hb as <- <- <-. cbn [option_map].
        assert (Hsum : list_sum (map (fun sv => 2 + ceval_list_c sv (map (cexp cx) (head_args r))) sl) <=
                       length sl * (3 + beval sg argc)).
        { apply list_sum_mul_le. intros sv Hin. unfold ceval_list_c. pose proof (proj1 (Hd sv Hin)). lia. }
        assert (length sl * (3 + beval sg argc) <= beval sg sb * (3 + beval sg argc)) by (apply Nat.mul_le_mono_r; exact Rl).
        split; [| split].
        * unfold heads_out_c. cbn [pr_agg pr_args]. cbn [beval]. destruct (rp_empty (resolve_plan m p)); lia.
        * destruct (rp_empty (resolve_plan m p)); [cbn; lia |]. unfold heads_out. cbn [pr_agg pr_args pr_head].
          rewrite length_flat_map. eapply Nat.le_trans; [apply list_sum_mul_le with (k := 1) | lia].
          intros sv _. destruct (ceval_list sv (map (cexp cx) (head_args r))); cbn; lia.
        * intros f Hin. destruct (rp_empty (resolve_plan m p)); [contradiction |].
          unfold heads_out in Hin. cbn [pr_agg pr_args pr_head] in Hin.
          apply in_flat_map in Hin as [sv [Hsv Hin]].
          destruct (ceval_list sv (map (cexp cx) (head_args r))) as [vs|] eqn:E1; [| contradiction].
          destruct Hin as [<- | []]. cbn [fst snd].
          destruct (proj2 (Hd sv Hsv) vs E1) as [Lv [Vv _]]. split; [reflexivity |]. split; [lia |].
          split; [exact Vv | intros k v Hkk _; exact (Hcol sv Hsv vs E1 k v Hkk)].
  Qed.
End RuleThm.
