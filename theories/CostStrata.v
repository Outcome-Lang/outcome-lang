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
Lemma stratum_ivm_off : forall fuel sp prs P D m dlf,
  stratum_ivm fuel sp prs P D m dlf = stratum_mp fuel sp prs (rm_clear (sp_heads sp) m).
Proof. intros. unfold stratum_ivm. reflexivity. Qed.

(** ** Costs *)

Definition dirty_c (D : rset) (rs : list rel) : nat := 1 + list_sum (map (fun x => 1 + smem_c (VStr x) D) rs).

Definition dirty_in_c (dirty : option rset) (rs : list rel) : nat :=
  match dirty with None => 1 | Some D => dirty_c D rs end.

Definition ch_c (m m1 : rmap) (hs : list rel) : nat :=
  1 + list_sum (map (fun r => 2 + rfacts_c m r + rfacts_c m1 r + facts_eqb_c (rfacts m r) (rfacts m1 r)) hs).

Definition rs_add_all_c (l : list rel) (D : rset) : nat :=
  fold_c (fun s x => 1 + sadd_c (VStr x) s) (fun s x => RSet.add (VStr x) s) l D.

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
        match stratum_ivm fuel sp prs P D m (fun _ => []) with
        | Some m1 => ch_c m m1 (sp_heads sp) + rs_add_all_c (chs m m1 sp) D + run_strata_ivm_c fuel sps' (rs_add_all (chs m m1 sp) D) P m1
        | None => 0
        end
      else run_strata_ivm_c fuel sps' D P m
  end.

(** With the readers table ([IvmTick.run_strata_ivm_r], what an incremental
    tick runs): the dirty strata are a set of positions ([NatSet], red-black
    trees of machine integers), grown from the table's readers of each
    changed relation. A lookup or an insertion walks one path, comparing two
    integers at each node ([NatOT.compare]: at most two [Nat.ltb]s), and an
    insertion rebalances ([BAL]). *)

Fixpoint nfind_c (x : nat) (t : NatSet.Raw.tree) : nat :=
  match t with
  | NatSet.Raw.Leaf => 1
  | NatSet.Raw.Node _ l y r => 2 + match NatOT.compare x y with Lt => nfind_c x l | Eq => 0 | Gt => nfind_c x r end
  end.

Fixpoint nins_c (x : nat) (t : NatSet.Raw.tree) : nat :=
  match t with
  | NatSet.Raw.Leaf => 1
  | NatSet.Raw.Node _ l y r => 2 + BAL + match NatOT.compare x y with Lt => nins_c x l | Eq => 0 | Gt => nins_c x r end
  end.

Definition nmem_c (x : nat) (s : NatSet.t) : nat := nfind_c x (NatSet.this s).
Definition nadd_c (x : nat) (s : NatSet.t) : nat := nins_c x (NatSet.this s) + BAL.

Definition ds_add1_c (rd : rdmap) (x : rel) (ds : NatSet.t) : nat :=
  2 + find_c (VStr x) rd + fold_c (fun ds j => 1 + nadd_c j ds) (fun ds j => NatSet.add j ds) (rd_get rd x) ds.

Definition ds_add_c (rd : rdmap) (l : list rel) (ds : NatSet.t) : nat :=
  fold_c (fun ds x => 1 + ds_add1_c rd x ds) (fun ds x => ds_add1 rd x ds) l ds.

(** [RSet.fold] walks the set's tree once, then the step for each element. *)
Definition ds_of_c (rd : rdmap) (D : rset) : nat :=
  1 + 2 * RSet.cardinal D +
  fold_c (fun ds v => 1 + match v with VStr x => ds_add1_c rd x ds | _ => 0 end)
         (fun ds v => match v with VStr x => ds_add1 rd x ds | _ => ds end) (RSet.elements D) NatSet.empty.

Fixpoint run_strata_ivm_r_c (fuel : nat) (rd : rdmap) (i : nat) (sps : list (splan * list prule))
    (DS : NatSet.t) (D : rset) (P m : rmap) : nat :=
  match sps with
  | [] => 1
  | (sp, prs) :: sps' =>
      nmem_c i DS + 1 +
      if NatSet.mem i DS then
        rm_clear_c (sp_heads sp) m + stratum_c sp prs (rm_clear (sp_heads sp) m) +
        match stratum_ivm fuel sp prs P D m (fun _ => []) with
        | Some m1 =>
            ch_c m m1 (sp_heads sp) + ds_add_c rd (chs m m1 sp) DS + rs_add_all_c (chs m m1 sp) D +
            run_strata_ivm_r_c fuel rd (S i) sps' (ds_add rd (chs m m1 sp) DS) (rs_add_all (chs m m1 sp) D) P m1
        | None => 0
        end
      else run_strata_ivm_r_c fuel rd (S i) sps' DS D P m
  end.

(** The strata's reads, all together: the most readers a relation has. *)
Definition rdn (sps : list (splan * list prule)) : nat := list_sum (map (fun p => length (sp_reads (fst p))) sps).

Lemma nfind_c_le : forall x t, nfind_c x t <= 2 * (NatSet.Raw.cardinal t + 1).
Proof.
  intros x. induction t as [| c l IHl y r IHr]; cbn [nfind_c NatSet.Raw.cardinal]; [lia |].
  destruct (NatOT.compare x y); lia.
Qed.

Lemma nins_c_le : forall x t, nins_c x t <= (NatSet.Raw.cardinal t + 1) * (BAL + 2).
Proof.
  intros x. induction t as [| c l IHl y r IHr]; cbn [nins_c NatSet.Raw.cardinal]; [lia |].
  destruct (NatOT.compare x y); nia.
Qed.

(** A set of positions below [N] has at most [N] elements. *)
Lemma ncard_lt : forall N s, (forall k, NatSet.In k s -> k < N) -> NatSet.cardinal s <= N.
Proof.
  intros N s H. rewrite NatSet.cardinal_spec. rewrite <- (length_seq N 0).
  apply NoDup_incl_length.
  - pose proof (NatSet.elements_spec2w s) as Nd. induction (NatSet.elements s) as [|k l IH]; [constructor |].
    inversion Nd as [|x l' Hx Nd']; subst. constructor; [| apply IH, Nd'].
    intros Hin. apply Hx. apply SetoidList.InA_alt. exists k. split; [reflexivity | exact Hin].
  - intros k Hk. apply in_seq. split; [lia |]. cbn. apply H. apply NatSet.elements_spec1.
    apply SetoidList.InA_alt. exists k. split; [reflexivity | exact Hk].
Qed.

Lemma nmem_c_le : forall N x s, (forall k, NatSet.In k s -> k < N) -> nmem_c x s <= 2 * (N + 1).
Proof.
  intros N x s H. unfold nmem_c. pose proof (nfind_c_le x (NatSet.this s)). pose proof (ncard_lt N s H).
  unfold NatSet.cardinal in *. lia.
Qed.

Lemma nadd_c_le : forall N x s, (forall k, NatSet.In k s -> k < N) -> nadd_c x s <= (N + 1) * (BAL + 2) + BAL.
Proof.
  intros N x s H. unfold nadd_c. pose proof (nins_c_le x (NatSet.this s)). pose proof (ncard_lt N s H).
  unfold NatSet.cardinal in *. nia.
Qed.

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
  Definition FR (r : rel) : nat := FS L (beval sg (sz r)).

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
    intros rs m [Hk [W [HM Hrel]]] Hr. split; [apply keys_in_clear; auto |]. split; [apply rm_wfs_clear, W |].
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

  Theorem run_strata_ivm_le : forall fuel sps (scs : list nat) (D : rset) P m c,
    length scs = length sps ->
    (forall i sp prs sc, nth_error sps i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> skeys_in KS D ->
    run_strata_ivm_c fuel sps D P m <= 1 + list_sum (map (fun p => step_c (fst (fst p)) (snd p)) (combine sps scs)) /\
    exists m', run_strata_ivm fuel sps D P m c = Some m' /\ mbd ct sz A L MCc sg KS m' /\ msorted m' /\ kfun kz m' /\ cfits cols sg m' /\ dfits dm sg m'.
  Proof.
    induction sps as [|[sp prs] sps IH]; intros scs D P m c Hl Hs Hm Hso Hkf Hcf Hdf HD.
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
      + rewrite !stratum_ivm_off.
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
        destruct (IH scs _ P m1 (cache_next P m1 (chs m m1 sp) c) Hl Hs' Hm1 Hso1 Hkf1 Hcf1 Hdf1 HD') as [Ic Ir].
        split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
      + destruct (IH scs D P m c Hl Hs' Hm Hso Hkf Hcf Hdf HD) as [Ic Ir].
        split; [cbn [fst snd]; unfold step_c at 1; lia | exact Ir].
  Qed.
  (** The readers table's part: looking up a changed relation's readers
      ([FINDC]), and adding each reader's position to the set ([NADD]); a
      relation has at most [RN] readers, at positions below [NS]. *)
  Definition FINDC : nat := (length KS + 1) * (L + 1).
  Definition NADD (NS : nat) : nat := (NS + 1) * (BAL + 2) + BAL.
  Definition DA1 (NS RN : nat) : nat := 2 + FINDC + (1 + RN * (1 + NADD NS)).

  (** A stratum's bound with the readers table: [step_c], the membership of
      its position, and the readers of each relation it changed. *)
  Definition step_rc (NS RN : nat) (sp : splan) (sc : nat) : nat :=
    step_c sp sc + 2 * (NS + 1) + 1 + length (sp_heads sp) * (1 + DA1 NS RN).

  (** The first set of dirty positions, from the changed relations. *)
  Definition dsof_b (NS RN : nat) : nat := 2 + 2 * length KS + length KS * (1 + DA1 NS RN).

  Definition rd_ok (NS RN : nat) (rd : rdmap) : Prop :=
    keys_in KS rd /\ (forall y j, In j (rd_get rd y) -> j < NS) /\ (forall y, length (rd_get rd y) <= RN).

  Lemma ds_add1_c_le : forall NS RN rd x ds, rd_ok NS RN rd -> In (VStr x) KS ->
    (forall k, NatSet.In k ds -> k < NS) ->
    ds_add1_c rd x ds <= DA1 NS RN /\ (forall k, NatSet.In k (ds_add1 rd x ds) -> k < NS).
  Proof.
    intros NS RN rd x ds [Hk [Hrd Hrn]] Hx Hds. split.
    - unfold ds_add1_c, DA1, FINDC.
      pose proof (find_c_le _ KS (VStr x) rd Hk) as F. pose proof (HKL _ Hx) as V.
      assert (Fo : fold_c (fun ds j => 1 + nadd_c j ds) (fun ds j => NatSet.add j ds) (rd_get rd x) ds <=
                   1 + length (rd_get rd x) * (1 + NADD NS)).
      { apply (fold_c_const (fun s => forall k, NatSet.In k s -> k < NS)); [| exact Hds].
        intros s j Hs Hj. split.
        - intros k Hk'. apply NatSet.add_spec in Hk' as [E | Hk']; [hnf in E; subst k; exact (Hrd x j Hj) | exact (Hs k Hk')].
        - pose proof (nadd_c_le NS j s Hs). unfold NADD. lia. }
      assert (length (rd_get rd x) * (1 + NADD NS) <= RN * (1 + NADD NS)) by (apply Nat.mul_le_mono_r, Hrn).
      assert ((length KS + 1) * (vsize (VStr x) + 1) <= (length KS + 1) * (L + 1)) by (apply Nat.mul_le_mono_l; lia).
      lia.
    - intros k Hk'. apply ds_add1_spec in Hk' as [Hk' | Hk']; [exact (Hds k Hk') | exact (Hrd x k Hk')].
  Qed.

  Lemma ds_add_c_le : forall NS RN rd l ds, rd_ok NS RN rd -> (forall x, In x l -> In (VStr x) KS) ->
    (forall k, NatSet.In k ds -> k < NS) ->
    ds_add_c rd l ds <= 1 + length l * (1 + DA1 NS RN) /\ (forall k, NatSet.In k (ds_add rd l ds) -> k < NS).
  Proof.
    intros NS RN rd l ds Hrd Hl Hds. split.
    - unfold ds_add_c. apply (fold_c_const (fun s => forall k, NatSet.In k s -> k < NS)); [| exact Hds].
      intros s x Hs Hx. destruct (ds_add1_c_le NS RN rd x s Hrd (Hl x Hx) Hs) as [C I]. split; [exact I | lia].
    - intros k Hk. apply ds_add_spec in Hk as [Hk | [x [_ Hj]]]; [exact (Hds k Hk) | exact (proj1 (proj2 Hrd) x k Hj)].
  Qed.

  Lemma ds_of_c_le : forall NS RN rd D, rd_ok NS RN rd -> skeys_in KS D ->
    ds_of_c rd D <= dsof_b NS RN /\ (forall k, NatSet.In k (ds_of rd D) -> k < NS).
  Proof.
    intros NS RN rd D Hrd HD. split.
    - unfold ds_of_c, dsof_b. pose proof (scard_keys KS D HD) as Cd.
      assert (Fo : fold_c (fun ds v => 1 + match v with VStr x => ds_add1_c rd x ds | _ => 0 end)
                     (fun ds v => match v with VStr x => ds_add1 rd x ds | _ => ds end) (RSet.elements D) NatSet.empty <=
                   1 + length (RSet.elements D) * (1 + DA1 NS RN)).
      { apply (fold_c_const (fun s => forall k, NatSet.In k s -> k < NS)).
        - intros s v Hs Hv. assert (Kv : In v KS).
          { apply HD. apply RSet.elements_spec1. apply SetoidList.InA_alt; exists v; split; [reflexivity | exact Hv]. }
          destruct v; try (split; [exact Hs | lia]).
          destruct (ds_add1_c_le NS RN rd s0 s Hrd Kv Hs) as [C I]. split; [exact I | lia].
        - intros k Hk. apply NatSet.empty_spec in Hk. contradiction. }
      rewrite <- RSet.cardinal_spec in Fo.
      assert (RSet.cardinal D * (1 + DA1 NS RN) <= length KS * (1 + DA1 NS RN)) by (apply Nat.mul_le_mono_r, Cd).
      lia.
    - intros k Hk. apply ds_of_spec in Hk as [x [_ Hj]]. exact (proj1 (proj2 Hrd) x k Hj).
  Qed.

  Theorem run_strata_ivm_r_le : forall NS RN rd fuel sps (scs : list nat) i DS (D : rset) P m,
    rd_ok NS RN rd -> (forall k, NatSet.In k DS -> k < NS) ->
    length scs = length sps ->
    (forall i sp prs sc, nth_error sps i = Some (sp, prs) -> nth_error scs i = Some sc ->
       stratum_ok fuel sp prs sc /\ (forall x, In x (sp_reads sp) -> In (VStr x) KS) /\
       (forall x, In x (sp_heads sp) -> In (VStr x) KS)) ->
    mbd ct sz A L MCc sg KS m -> msorted m -> kfun kz m -> cfits cols sg m -> dfits dm sg m -> skeys_in KS D ->
    run_strata_ivm_r_c fuel rd i sps DS D P m <= 1 + list_sum (map (fun p => step_rc NS RN (fst (fst p)) (snd p)) (combine sps scs)).
  Proof.
    intros NS RN rd fuel. induction sps as [|[sp prs] sps IH]; intros scs i DS D P m Hrd HDS Hl Hs Hm Hso Hkf Hcf Hdf HD.
    - cbn. lia.
    - destruct scs as [|sc scs]; [discriminate |]. injection Hl as Hl.
      destruct (Hs 0 sp prs sc eq_refl eq_refl) as [Hok [Hrd' Hhd]].
      assert (Hs' : forall i sp0 prs0 sc0, nth_error sps i = Some (sp0, prs0) -> nth_error scs i = Some sc0 ->
                 stratum_ok fuel sp0 prs0 sc0 /\ (forall x, In x (sp_reads sp0) -> In (VStr x) KS) /\
                 (forall x, In x (sp_heads sp0) -> In (VStr x) KS)) by (intros i0; apply (Hs (S i0))).
      cbn [run_strata_ivm_r_c combine map fst snd]. rewrite lsum_cons.
      pose proof (nmem_c_le NS i DS HDS) as Nm.
      pose proof Hm as [Hk _].
      destruct (NatSet.mem i DS).
      + rewrite !stratum_ivm_off.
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
        destruct (ds_add_c_le NS RN rd (chs m m1 sp) DS Hrd Hchs HDS) as [Da HDS'].
        assert (length (chs m m1 sp) * (1 + SM) <= length (sp_heads sp) * (1 + SM)) by (apply Nat.mul_le_mono_r; exact Lch).
        assert (length (chs m m1 sp) * (1 + DA1 NS RN) <= length (sp_heads sp) * (1 + DA1 NS RN)) by (apply Nat.mul_le_mono_r; exact Lch).
        pose proof (IH scs (S i) _ _ P m1 Hrd HDS' Hl Hs' Hm1 Hso1 Hkf1 Hcf1 Hdf1 HD') as Ic.
        cbn [fst snd]. unfold step_rc at 1, step_c at 1.
        pose proof (Nat.le_trans _ _ _ Da (proj1 (Nat.add_le_mono_l _ _ 1) H0)) as Da'.
        pose proof (Nat.le_trans _ _ _ Ra (proj1 (Nat.add_le_mono_l _ _ 1) H)) as Ra'.
        clear Da Ra H H0.
        generalize dependent (Datatypes.length (sp_heads sp) * (1 + DA1 NS RN)).
        generalize dependent (Datatypes.length (sp_heads sp) * (1 + SM)).
        generalize dependent (Datatypes.length (sp_reads sp) * (1 + SM)).
        generalize dependent (Datatypes.length (sp_heads sp) * (MCc + 1)).
        intros. lia.
      + pose proof (IH scs (S i) DS D P m Hrd HDS Hl Hs' Hm Hso Hkf Hcf Hdf HD) as Ic.
        cbn [fst snd]. unfold step_rc at 1, step_c at 1. lia.
  Qed.
  Lemma rd_get_add1_len : forall i rd x y, length (rd_get (rd_add1 i rd x) y) <= S (length (rd_get rd y)).
  Proof.
    intros i rd x y. unfold rd_get at 1, rd_add1. destruct (string_dec x y) as [E | E].
    - subst y. rewrite RMapF.add_eq_o by reflexivity. cbn [length]. lia.
    - rewrite RMapF.add_neq_o by (intros C; apply E; injection C; auto). fold (rd_get rd y). lia.
  Qed.

  Lemma rd_get_fold_len : forall i l rd y, length (rd_get (fold_left (rd_add1 i) l rd) y) <= length (rd_get rd y) + length l.
  Proof.
    intros i l. induction l as [|x l IH]; intros rd y; cbn [fold_left length]; [lia |].
    pose proof (IH (rd_add1 i rd x) y). pose proof (rd_get_add1_len i rd x y). lia.
  Qed.

  Lemma readers_go_len : forall sps i rd y, length (rd_get (readers_go i sps rd) y) <= length (rd_get rd y) + rdn sps.
  Proof.
    induction sps as [|[sp prs] sps IH]; intros i rd y; cbn [readers_go].
    - unfold rdn. cbn [map list_sum]. lia.
    - unfold rdn. cbn [map fst]. rewrite lsum_cons. fold (rdn sps). pose proof (IH (S i) (fold_left (rd_add1 i) (sp_reads sp) rd) y). pose proof (rd_get_fold_len i (sp_reads sp) rd y). lia.
  Qed.

  Lemma readers_go_keys : forall sps i rd, (forall sp prs, In (sp, prs) sps -> forall x, In x (sp_reads sp) -> In (VStr x) KS) ->
    keys_in KS rd -> keys_in KS (readers_go i sps rd).
  Proof.
    induction sps as [|[sp prs] sps IH]; intros i rd Hs Hk; cbn [readers_go]; [exact Hk |].
    apply IH; [intros sp0 prs0 H; apply (Hs sp0 prs0 (or_intror H)) |].
    assert (G : forall l rd', (forall x, In x l -> In (VStr x) KS) -> keys_in KS rd' -> keys_in KS (fold_left (rd_add1 i) l rd')).
    { induction l as [|x l IHl]; intros rd' Hl Hk'; cbn [fold_left]; [exact Hk' |].
      apply IHl; [intros y Hy; apply Hl; right; exact Hy |]. unfold rd_add1. apply keys_in_add; [exact Hk' | apply Hl; left; reflexivity]. }
    apply G; [apply (Hs sp prs (or_introl eq_refl)) | exact Hk].
  Qed.

  (** The readers table of the strata: positions below their number, at
      most as many readers per relation as the strata have reads. *)
  Lemma readers_ok : forall sps, (forall sp prs, In (sp, prs) sps -> forall x, In x (sp_reads sp) -> In (VStr x) KS) ->
    rd_ok (length sps) (rdn sps) (readers_of sps).
  Proof.
    intros sps Hs. split; [| split].
    - apply readers_go_keys; [exact Hs | apply keys_in_empty].
    - intros y j Hj. apply readers_of_spec in Hj as [e [He _]]. apply nth_error_Some. rewrite He. discriminate.
    - intros y. unfold readers_of. pose proof (readers_go_len sps 0 (RMap.empty (list nat)) y) as H.
      unfold rd_get at 2 in H. rewrite RMapF.empty_o in H. cbn [length] in H. exact H.
  Qed.

  Lemma step_c_rc : forall NS RN sp sc, step_c sp sc <= step_rc NS RN sp sc.
  Proof. intros. unfold step_rc. lia. Qed.

  Lemma steps_c_rc : forall NS RN (sps : list (splan * list prule)) (scs : list nat),
    list_sum (map (fun p => step_c (fst (fst p)) (snd p)) (combine sps scs)) <=
    list_sum (map (fun p => step_rc NS RN (fst (fst p)) (snd p)) (combine sps scs)).
  Proof. intros. apply list_sum_le. intros p _. apply step_c_rc. Qed.
End Strata.
