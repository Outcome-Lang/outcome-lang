(** * CostStrata: what running the strata of a tick costs

    An incremental tick runs only the strata that read a relation that may
    have changed ([Plan.run_strata_cp], [IvmTick.run_strata_ivm], which with
    IVM off is the same computation): for each, a check of its reads against
    the set of changed relations; for a dirty one, clearing its relations,
    the stratum, and comparing its relations' facts before and after to grow
    the set. With every relation within its bounds before, it stays within
    them after each stratum, so the cost is a sum over the strata
    ([run_strata_cp_le], [run_strata_ivm_le]). *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr IncrProof Plan IvmTick
  CostBase CostMap CostRmap CostExpr CostPlan CostAgg CostRule CostStratum.
Import ListNotations.
Set Default Timeout 120.

(** With IVM off, a maintained stratum is recomputed. *)
Lemma stratum_ivm_off : forall fuel sp prs P D m,
  stratum_ivm fuel sp prs P D m = stratum_mp fuel sp prs (rm_clear (sp_heads sp) m).
Proof. intros. unfold stratum_ivm. reflexivity. Qed.

(** ** Costs *)

Definition dirty_c (D : rset) (rs : list rel) : nat := 1 + list_sum (map (fun x => 1 + smem_c (VStr x) D) rs).

Definition dirty_in_c (dirty : option rset) (rs : list rel) : nat :=
  match dirty with None => 1 | Some D => dirty_c D rs end.

Definition ch_c (m m1 : rmap) (hs : list rel) : nat :=
  1 + list_sum (map (fun r => 2 + rfacts_c m r + rfacts_c m1 r + facts_eqb_c (rfacts m r) (rfacts m1 r)) hs).

Definition rs_add_all_c (l : list rel) (D : rset) : nat :=
  fold_c (fun s x => 1 + sadd_c (VStr x) s) (fun s x => ValueSet.add (VStr x) s) l D.

Definition chs (m m1 : rmap) (sp : splan) : list rel :=
  filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp).

Fixpoint run_strata_cp_c (fuel : nat) (sps : list (splan * list prule)) (dirty : option rset) (m : rmap) : nat :=
  match sps with
  | [] => 1
  | (sp, prs) :: sps' =>
      dirty_in_c dirty (sp_reads sp) + 1 +
      if dirty_in dirty (sp_reads sp) then
        rm_clear_c (sp_heads sp) m + stratum_c sp prs (rm_clear (sp_heads sp) m) +
        match stratum_mp fuel sp prs (rm_clear (sp_heads sp) m) with
        | Some m1 =>
            ch_c m m1 (sp_heads sp) +
            match dirty with Some D => rs_add_all_c (chs m m1 sp) D | None => 0 end +
            run_strata_cp_c fuel sps' (option_map (rs_add_all (chs m m1 sp)) dirty) m1
        | None => 0
        end
      else run_strata_cp_c fuel sps' dirty m
  end.

Fixpoint run_strata_ivm_c (fuel : nat) (sps : list (splan * list prule)) (D : rset) (P m : rmap) : nat :=
  match sps with
  | [] => 1
  | (sp, prs) :: sps' =>
      dirty_c D (sp_reads sp) + 1 +
      if dirty_in (Some D) (sp_reads sp) then
        rm_clear_c (sp_heads sp) m + stratum_c sp prs (rm_clear (sp_heads sp) m) +
        match stratum_ivm fuel sp prs P D m with
        | Some m1 => ch_c m m1 (sp_heads sp) + rs_add_all_c (chs m m1 sp) D + run_strata_ivm_c fuel sps' (rs_add_all (chs m m1 sp) D) P m1
        | None => 0
        end
      else run_strata_ivm_c fuel sps' D P m
  end.

(** ** Bounds *)

Section Strata.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variable dm : rel -> nat -> bexp.
  Variables A L MCc : nat.
  Variable sg : nat -> nat.
  Variable KS : list value.
  Hypothesis HKL : forall k, In k KS -> vsize k <= L.
  Hypothesis HMC : MC KS L <= MCc.

  Definition SM : nat := (length KS + 2) * (L + BAL + 1).

  Lemma dirty_c_le : forall D (rs : list rel), skeys_in KS D -> (forall x, In x rs -> In (VStr x) KS) ->
    dirty_c D rs <= 1 + length rs * (1 + SM).
  Proof.
    intros D rs HD Hr. unfold dirty_c. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros x Hx.
    pose proof (smem_c_le KS (VStr x) D HD). pose proof (HKL _ (Hr x Hx)). unfold SM. nia.
  Qed.

  Lemma rs_add_all_c_le : forall (l : list rel) D, skeys_in KS D -> (forall x, In x l -> In (VStr x) KS) ->
    rs_add_all_c l D <= 1 + length l * (1 + SM) /\ skeys_in KS (rs_add_all l D).
  Proof.
    intros l D HD Hl. split.
    - unfold rs_add_all_c. apply (fold_c_const (skeys_in KS)); [| exact HD].
      intros s x Hs Hx. split; [apply skeys_in_add; [exact Hs | apply Hl, Hx] |].
      pose proof (sadd_c_le KS (VStr x) s Hs). pose proof (HKL _ (Hl x Hx)). unfold SM. nia.
    - unfold rs_add_all. apply (fold_left_inv (skeys_in KS)); [| exact HD].
      intros s x Hs Hx. apply skeys_in_add; [exact Hs | apply Hl, Hx].
  Qed.

  (** Facts of relation [r] are at most [FR r]. *)
  Definition FR (r : rel) : nat := FS A L (beval sg (sz r)).

  Lemma mbd_fbd : forall m r, mbd ct sz A L MCc sg KS m -> fbd (FR r) (rm_get m (VStr r)).
  Proof.
    intros m r [_ [_ [_ Hrel]]] [fr fvs] Hf. destruct (Hrel r) as [_ Hb]. destruct (Hb _ Hf) as [Ef [HA [HLn HZ]]].
    cbn [fst snd] in *. subst fr. apply fsize_le; cbn [fst snd]; assumption.
  Qed.

  Lemma ch_c_le : forall m m1 (hs : list rel), mbd ct sz A L MCc sg KS m -> keys_in KS m1 -> (forall r, In r hs -> In (VStr r) KS) ->
    ch_c m m1 hs <= 1 + list_sum (map (fun r => 4 + 2 * MCc + (beval sg (ct r) + 1) * (FR r + 1)) hs).
  Proof.
    intros m m1 hs Hm Hk1 Hh. pose proof Hm as [Hk [W [_ Hrel]]]. unfold ch_c. apply Nat.add_le_mono_l. apply list_sum_le.
    intros r Hr. unfold rfacts_c. pose proof (rm_get_c_le KS L m (VStr r) Hk (HKL _ (Hh r Hr))).
    pose proof (rm_get_c_le KS L m1 (VStr r) Hk1 (HKL _ (Hh r Hr))).
    pose proof (facts_eqb_c_le (FR r) (rfacts m r) (rfacts m1 r) (mbd_fbd m r Hm)) as He.
    destruct (Hrel r) as [Hn _]. unfold rfacts in *.
    assert ((length (rm_get m (VStr r)) + 1) * (FR r + 1) <= (beval sg (ct r) + 1) * (FR r + 1)) by (apply Nat.mul_le_mono_r; lia).
    lia.
  Qed.

  Lemma rm_clear_c_le' : forall (rs : list rel) m, keys_in KS m -> (forall r, In r rs -> In (VStr r) KS) -> rm_clear_c rs m <= 1 + length rs * (MCc + 1).
  Proof.
    intros rs m Hk Hr. pose proof (rm_clear_c_le KS L HKL rs m Hk Hr).
    assert (length rs * (MC KS L + 1) <= length rs * (MCc + 1)) by (apply Nat.mul_le_mono_l; lia). lia.
  Qed.

  Lemma mbd_clear : forall rs m, mbd ct sz A L MCc sg KS m -> (forall r, In r rs -> In (VStr r) KS) ->
    mbd ct sz A L MCc sg KS (rm_clear rs m).
  Proof.
    intros rs m [Hk [W [HM Hrel]]] Hr. split; [apply keys_in_clear; auto |]. split; [apply rm_wf_clear, W |].
    split; [exact HM |]. intros x. rewrite rm_get_clear. destruct (mem x rs); [cbn; split; [lia | intros f []] | apply Hrel].
  Qed.

  (** A stratum's own bound: from any map within the bounds whose stratum
      relations are empty, it costs at most [sc sp] and leaves a map within
      the bounds. *)
  Definition stratum_ok (fuel : nat) (sp : splan) (prs : list prule) (sc : nat) : Prop :=
    forall m, mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> (forall h, In h (sp_heads sp) -> rm_get m (VStr h) = []) ->
    stratum_c sp prs m <= sc /\
    exists m', stratum_mp fuel sp prs m = Some m' /\ mbd ct sz A L MCc sg KS m' /\ msorted m' /\ kfun kz m' /\ cfits cols sg m' /\ dfits dm sg m'.

  Definition step_c (sp : splan) (sc : nat) : nat :=
    1 + length (sp_reads sp) * (1 + SM) + 1 + (1 + length (sp_heads sp) * (MCc + 1)) + sc +
    (1 + list_sum (map (fun r => 4 + 2 * MCc + (beval sg (ct r) + 1) * (FR r + 1)) (sp_heads sp))) +
    (1 + length (sp_heads sp) * (1 + SM)).

  Lemma chs_in : forall m m1 sp r, In r (chs m m1 sp) -> In r (sp_heads sp).
  Proof. intros m m1 sp r H. unfold chs in H. apply filter_In in H. apply H. Qed.

  Theorem run_strata_cp_le : forall fuel sps (scs : list nat) dirty m,
    length scs = length sps ->
    (forall i sp prs sc, nth_error sps i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> (match dirty with Some D => skeys_in KS D | None => True end) ->
    run_strata_cp_c fuel sps dirty m <= 1 + list_sum (map (fun p => step_c (fst (fst p)) (snd p)) (combine sps scs)) /\
    exists m', run_strata_cp fuel sps dirty m = Some m' /\ mbd ct sz A L MCc sg KS m' /\ msorted m' /\ kfun kz m' /\ cfits cols sg m' /\ dfits dm sg m'.
  Proof.
    induction sps as [|[sp prs] sps IH]; intros scs dirty m Hl Hs Hm Hso Hkf Hcf Hdf HD.
    - cbn. split; [lia | exists m; split; [reflexivity | tauto]].
    - destruct scs as [|sc scs]; [discriminate |]. injection Hl as Hl.
      destruct (Hs 0 sp prs sc eq_refl eq_refl) as [Hok [Hrd Hhd]].
      assert (Hs' : forall i sp0 prs0 sc0, nth_error sps i = Some (sp0, prs0) -> nth_error scs i = Some sc0 ->
                 stratum_ok fuel sp0 prs0 sc0 /\ (forall x, In x (sp_reads sp0) -> In (VStr x) KS) /\
                 (forall x, In x (sp_heads sp0) -> In (VStr x) KS)) by (intros i; apply (Hs (S i))).
      cbn [run_strata_cp_c run_strata_cp combine map fst snd]. rewrite lsum_cons.
      assert (Dc : dirty_in_c dirty (sp_reads sp) <= 1 + length (sp_reads sp) * (1 + SM)).
      { destruct dirty as [D|]; cbn [dirty_in_c]; [apply dirty_c_le; assumption | lia]. }
      pose proof Hm as [Hk _].
      destruct (dirty_in dirty (sp_reads sp)).
      + remember (rm_clear (sp_heads sp) m) as m0 eqn:Em0.
        assert (Hm0 : mbd ct sz A L MCc sg KS m0) by (rewrite Em0; apply mbd_clear; assumption).
        assert (Hs0 : msorted m0) by (rewrite Em0; apply msorted_clear, Hso).
        assert (He0 : forall h, In h (sp_heads sp) -> rm_get m0 (VStr h) = []).
        { intros h Hh. rewrite Em0. rewrite rm_get_clear. replace (mem h (sp_heads sp)) with true; [reflexivity |].
          symmetry. apply mem_iff. exact Hh. }
        assert (Hkf0 : kfun kz m0) by (rewrite Em0; apply kfun_clear, Hkf).
        assert (Hcf0 : cfits cols sg m0) by (rewrite Em0; apply cfits_clear, Hcf).
        assert (Hdf0 : dfits dm sg m0) by (rewrite Em0; apply dfits_clear, Hdf).
        destruct (Hok m0 Hm0 Hs0 Hkf0 Hcf0 Hdf0 He0) as [Sc [m1 [Hst [Hm1 [Hso1 [Hkf1 [Hcf1 Hdf1]]]]]]].
        rewrite Hst. cbv iota. pose proof Hm1 as [Hk1 _].
        pose proof (rm_clear_c_le' (sp_heads sp) m Hk Hhd) as Cc.
        pose proof (ch_c_le m m1 (sp_heads sp) Hm Hk1 Hhd) as Ch.
        assert (Hchs : forall x, In x (chs m m1 sp) -> In (VStr x) KS) by (intros x Hx; apply Hhd, (chs_in m m1 sp x Hx)).
        assert (Lch : length (chs m m1 sp) <= length (sp_heads sp)) by (unfold chs; apply filter_length_le).
        destruct dirty as [D|].
        * destruct (rs_add_all_c_le (chs m m1 sp) D HD Hchs) as [R1 R2].
          assert (length (chs m m1 sp) * (1 + SM) <= length (sp_heads sp) * (1 + SM)) by (apply Nat.mul_le_mono_r; exact Lch).
          destruct (IH scs (Some (rs_add_all (chs m m1 sp) D)) m1 Hl Hs' Hm1 Hso1 Hkf1 Hcf1 Hdf1 R2) as [Ic Ir].
          cbn [option_map]; cbv iota. split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
        * destruct (IH scs None m1 Hl Hs' Hm1 Hso1 Hkf1 Hcf1 Hdf1 I) as [Ic Ir].
          cbn [option_map]; cbv iota. split; [cbn [fst snd]; unfold step_c at 1; eapply Nat.le_trans; [apply Nat.add_le_mono; [apply Nat.add_le_mono; [exact Dc | apply le_n] |]; apply Nat.add_le_mono; [apply Nat.add_le_mono; [exact Cc | exact Sc] |]; apply Nat.add_le_mono; [apply Nat.add_le_mono; [exact Ch | apply le_n] | exact Ic] |]; lia | exact Ir].
      + destruct (IH scs dirty m Hl Hs' Hm Hso Hkf Hcf Hdf HD) as [Ic Ir].
        split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
  Qed.

  Theorem run_strata_ivm_le : forall fuel sps (scs : list nat) (D : rset) P m,
    length scs = length sps ->
    (forall i sp prs sc, nth_error sps i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> skeys_in KS D ->
    run_strata_ivm_c fuel sps D P m <= 1 + list_sum (map (fun p => step_c (fst (fst p)) (snd p)) (combine sps scs)) /\
    exists m', run_strata_ivm fuel sps D P m = Some m' /\ mbd ct sz A L MCc sg KS m' /\ msorted m' /\ kfun kz m' /\ cfits cols sg m' /\ dfits dm sg m'.
  Proof.
    induction sps as [|[sp prs] sps IH]; intros scs D P m Hl Hs Hm Hso Hkf Hcf Hdf HD.
    - cbn. split; [lia | exists m; split; [reflexivity | tauto]].
    - destruct scs as [|sc scs]; [discriminate |]. injection Hl as Hl.
      destruct (Hs 0 sp prs sc eq_refl eq_refl) as [Hok [Hrd Hhd]].
      assert (Hs' : forall i sp0 prs0 sc0, nth_error sps i = Some (sp0, prs0) -> nth_error scs i = Some sc0 ->
                 stratum_ok fuel sp0 prs0 sc0 /\ (forall x, In x (sp_reads sp0) -> In (VStr x) KS) /\
                 (forall x, In x (sp_heads sp0) -> In (VStr x) KS)) by (intros i; apply (Hs (S i))).
      cbn [run_strata_ivm_c run_strata_ivm combine map fst snd]. rewrite lsum_cons.
      pose proof (dirty_c_le D (sp_reads sp) HD Hrd) as Dc.
      pose proof Hm as [Hk _].
      destruct (dirty_in (Some D) (sp_reads sp)).
      + rewrite stratum_ivm_off.
        remember (rm_clear (sp_heads sp) m) as m0 eqn:Em0.
        assert (Hm0 : mbd ct sz A L MCc sg KS m0) by (rewrite Em0; apply mbd_clear; assumption).
        assert (Hs0 : msorted m0) by (rewrite Em0; apply msorted_clear, Hso).
        assert (He0 : forall h, In h (sp_heads sp) -> rm_get m0 (VStr h) = []).
        { intros h Hh. rewrite Em0. rewrite rm_get_clear. replace (mem h (sp_heads sp)) with true; [reflexivity |].
          symmetry. apply mem_iff. exact Hh. }
        assert (Hkf0 : kfun kz m0) by (rewrite Em0; apply kfun_clear, Hkf).
        assert (Hcf0 : cfits cols sg m0) by (rewrite Em0; apply cfits_clear, Hcf).
        assert (Hdf0 : dfits dm sg m0) by (rewrite Em0; apply dfits_clear, Hdf).
        destruct (Hok m0 Hm0 Hs0 Hkf0 Hcf0 Hdf0 He0) as [Sc [m1 [Hst [Hm1 [Hso1 [Hkf1 [Hcf1 Hdf1]]]]]]].
        rewrite Hst. cbv iota. pose proof Hm1 as [Hk1 _].
        pose proof (rm_clear_c_le' (sp_heads sp) m Hk Hhd) as Cc.
        pose proof (ch_c_le m m1 (sp_heads sp) Hm Hk1 Hhd) as Ch.
        assert (Hchs : forall x, In x (chs m m1 sp) -> In (VStr x) KS) by (intros x Hx; apply Hhd, (chs_in m m1 sp x Hx)).
        assert (Lch : length (chs m m1 sp) <= length (sp_heads sp)) by (unfold chs; apply filter_length_le).
        destruct (rs_add_all_c_le (chs m m1 sp) D HD Hchs) as [Ra HD'].
        assert (length (chs m m1 sp) * (1 + SM) <= length (sp_heads sp) * (1 + SM)) by (apply Nat.mul_le_mono_r; exact Lch).
        destruct (IH scs _ P m1 Hl Hs' Hm1 Hso1 Hkf1 Hcf1 Hdf1 HD') as [Ic Ir].
        split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
      + destruct (IH scs D P m Hl Hs' Hm Hso Hkf Hcf Hdf HD) as [Ic Ir].
        split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
  Qed.
End Strata.
