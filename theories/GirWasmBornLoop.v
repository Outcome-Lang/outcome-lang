(** * Births inside a recursive stratum's rounds (#257, H2)

    genw's recursive cached strata ([GirGen.cg_rec]) compute their heads'
    tables in a loop whose state is a tuple of the tables and the rounds'
    news. A table born in a round's tuple makes the tuple [fsR] against it
    ([tup_birth]); a birth in a let's body makes the let's value so
    ([let_birth], [glet_birth]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirProof GirGen GirSkip GirSkipW
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmLib WasmLibStFoot GirWasmFootSim GirWasmRFoot GirWasmRFootSim GirWasmRFootAll GirWasmRFootCons
  GirWasmRLibFoot GirWasmSkipWProv GirWasmBirth GirWasmBorn GirWasmCarriedLoadClose GirWasmCarriedPrefix
  GirWasmCarriedStepObl GirWasmSkipWOuter GirFuse GirWasmLoop GirWasmLoopSim GirWasmRFootLoop
  GirWasmCarriedSuffixTab GirWasmPipeT WasmMerge WasmMergeV GirWasmPipe WasmLibStRAll WasmArrList WasmPrimArrPtr
  GirWasmSkipWTables.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.



Lemma fsRs_app : forall a b m lim ts1 ws1 vs1 ts2 ws2 vs2,
  fsRs a b m lim ts1 ws1 vs1 -> fsRs a b m lim ts2 ws2 vs2 ->
  fsRs a b m lim (ts1 ++ ts2) (ws1 ++ ws2) (vs1 ++ vs2).
Proof.
  intros a b m lim ts1. induction ts1 as [|t ts1 IH]; intros ws1 vs1 ts2 ws2 vs2 H1 H2;
    destruct vs1 as [|v vs1]; cbn [fsRs] in H1; try contradiction.
  - subst ws1. exact H2.
  - destruct H1 as [Ht H1]. cbn [app fsRs].
    pose proof (rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ Ht)) as Lt.
    rewrite length_firstn in Lt.
    assert (Ln : (length (flat t) <= length ws1)%nat) by (unfold nflat in Lt; lia).
    rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Ln), firstn_O, app_nil_r.
    rewrite skipn_app, (proj2 (Nat.sub_0_le _ _) Ln), skipn_O.
    split; [exact Ht | exact (IH _ _ _ _ _ H1 H2)].
Qed.

Lemma fsRs_below : forall a b m lim ts ws vs, lim <= a -> rflats m lim ts ws vs -> fsRs a b m lim ts ws vs.
Proof.
  intros a b m lim ts. induction ts as [|t ts IH]; intros ws vs L H; destruct vs as [|v vs]; cbn [rflats fsRs] in *;
    try contradiction; [exact H |].
  destruct H as [H1 H2]. split; [exact (fsR_below _ _ _ _ _ _ _ L H1) | exact (IH _ _ L H2)].
Qed.

Lemma fenvR_below : forall a b m lim ls Es vs, lim <= a -> menv m lim ls Es vs -> fenvR a b m lim ls Es vs.
Proof. intros a b m lim ls Es vs L H. eapply Forall2_impl; [| exact H]. intros e v He. exact (fsR_below _ _ _ _ _ _ _ L He). Qed.

(** ** A tuple with a born component *)

Theorem tup_birth : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall es1 e es2 db Gs Rs c ts code c' M F cE G rho s st hp sf stf,
  forallb okA (es1 ++ e :: es2) = true ->
  cexp L db Gs Rs (XTup (es1 ++ e :: es2)) c = Some (YT ts, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists c1 te ce c2 s1 st1 h1 s2 h2 we ve,
    cexp L db Gs Rs e c1 = Some (te, ce, c2) /\ ext c2 cE /\
    minv L db M cE Gs Rs G rho (length (c_locals c1)) h1 s1 /\ grown (length (c_locals c)) hp s h1 s1 /\
    seq (step M (exec F M)) ce s1 st1 = ONormal s2 (rev we ++ st1) /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G rho e = Some ve /\ rflat (mem_bytes (s_mem s2)) h2 te we ve /\
    nth_error ts (length es1) = Some te /\
    (forall a b, outs a b db (N.of_nat (length (c_data cE))) -> born_in a b h1 h2 (mem_bytes (s_mem s2)) te we ve ->
       forall hpf ws v, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
         geval G rho (XTup (es1 ++ e :: es2)) = Some v ->
         b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf (YT ts) ws v).
Proof.
  intros L Lib LibR es1 e es2 db Gs Rs c ts code c' M F cE G rho s st hp sf stf Good Comp Ext Inv Run.
  rewrite cexp_tup in Comp.
  destruct (cexps L db Gs Rs (es1 ++ e :: es2) c) as [[[ts0 codes] c1x]|] eqn:Es; [| discriminate].
  cbn beta iota in Comp.
  destruct (mk_record ts0 c1x) as [mk c3] eqn:Em. injection Comp as <- <- <-.
  destruct (cexps_app_inv _ _ _ _ _ _ _ _ _ _ Es) as (ts1 & codes1 & c1 & ts2' & codes2' & E1 & E2' & -> & ->).
  rewrite cexps_cons in E2'.
  destruct (cexp L db Gs Rs e c1) as [[[te ce] c2]|] eqn:Ee; [| discriminate].
  cbn beta iota in E2'.
  destruct (cexps L db Gs Rs es2 c2) as [[[ts2 codes2] c4]|] eqn:E2; [| discriminate].
  injection E2' as <- <- <-.
  rewrite forallb_app in Good. apply andb_true_iff in Good as [G1 G2]. cbn [forallb] in G2.
  apply andb_true_iff in G2 as [Ge G2].
  assert (Sims1 : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') ->
    sim L db Gs Rs e c t code c') es1).
  { apply Forall_forall. intros x Hx c0 t0 code0 c0' E0. apply (sim_all_ok L Lib db x); [| exact E0].
    exact (proj1 (forallb_forall _ _) G1 x Hx). }
  assert (SimsR2 : Forall (sime_r L db) es2).
  { apply Forall_forall. intros x Hx. apply sime_r_all; [exact Lib | exact LibR |].
    exact (proj1 (forallb_forall _ _) G2 x Hx). }
  assert (Sims2 : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') ->
    sim L db Gs Rs e c t code c') es2).
  { apply Forall_forall. intros x Hx c0 t0 code0 c0' E0. apply (sim_all_ok L Lib db x); [| exact E0].
    exact (proj1 (forallb_forall _ _) G2 x Hx). }
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims1 E1) as [X1 W1].
  destruct (sim_all_ok L Lib db e Ge _ _ _ _ _ _ Ee) as [Xe We].
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims2 E2) as [X2 W2].
  destruct (cexps_simR _ _ _ _ _ _ _ _ _ SimsR2 E2) as [_ WR2].
  pose proof (proj1 (mk_record_ok _ _ _ _ Em)) as Xm.
  assert (Ext4 : ext c4 cE) by (eapply ext_trans; eassumption).
  assert (Ext2 : ext c2 cE) by (eapply ext_trans; eassumption).
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
  rewrite <- !app_assoc in Run.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G rho s st hp cE Ext1 Inv) R1)
    as (Ty1 & h1 & Gr1 & vs1 & wss1 & Evs1 & St1 & Rs1).
  subst st1.
  assert (Inv1 : minv L db M cE Gs Rs G rho (length (c_locals c1)) h1 s1)
    by (eapply minv_after; [exact Inv | exact (ext_length _ _ X1) | exact Ty1 | exact Gr1]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R'').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (We M F G rho s1 (rev wss1 ++ st) h1 cE Ext2 Inv1) R2)
    as (Ty2 & h2 & Gr2 & ve & we & Eve & St2 & Rve).
  subst st2.
  exists c1, te, ce, c2, s1, (rev wss1 ++ st), h1, s2, h2, we, ve.
  split; [exact Ee |]. split; [exact Ext2 |]. split; [exact Inv1 |]. split; [exact Gr1 |].
  split; [exact R2 |]. split; [exact Gr2 |]. split; [exact Eve |]. split; [exact Rve |].
  split.
  { pose proof (cexps_length _ _ _ _ _ _ _ _ _ E1) as Lts1.
    rewrite nth_error_app2 by lia. rewrite Lts1, Nat.sub_diag. reflexivity. }
  intros a b Data (Lo & Hi & Fe) hpf ws v Arf Stf Ev.
  (* the components after: fsR against the born rows *)
  assert (Inv2 : minv L db M cE Gs Rs G rho (length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact (ext_length _ _ Xe) | exact Ty2 | exact Gr2]).
  assert (Le1 : hp <= h1) by exact (proj2 (proj2 (proj2 (proj2 Gr1)))).
  pose proof Inv as (_ & _ & _ & _ & EnvG & EnvR & _).
  assert (Pre2 : fpreR a b L db M cE Gs Rs G rho (length (c_locals c2)) h2 s2).
  { split; [exact Inv2 |]. split; [exact Hi |]. split; [exact Data |].
    pose proof Inv as (_ & _ & _ & _ & _ & _ & BG & BR).
    split.
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ ltac:(lia) EnvG) | exact BG | |].
      + eapply (frame_trans _ (length (c_locals c1))); [apply ext_length; exact X1 | exact (proj1 Gr1) | exact (proj1 Gr2)].
      + eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr1))) | exact (proj2 (proj2 (proj2 Gr2)))].
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ ltac:(lia) EnvR) | exact BR | |].
      + eapply (frame_trans _ (length (c_locals c1))); [apply ext_length; exact X1 | exact (proj1 Gr1) | exact (proj1 Gr2)].
      + eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr1))) | exact (proj2 (proj2 (proj2 Gr2)))]. }
  destruct (cl_run_app _ _ _ _ _ _ _ _ R'') as (s3 & st3 & R3 & R4).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W2 M F G rho s2 (rev we ++ rev wss1 ++ st) h2 cE Ext4 Inv2) R3)
    as (Ty3 & h3 & Gr3 & vs2 & wss2 & Evs2 & St3 & Rs2).
  pose proof (cl_wp_run _ _ _ _ _ _ _ _ (WR2 M F G rho s2 (rev we ++ rev wss1 ++ st) h2 cE a b Ext4 Pre2) R3)
    as (_ & h3' & Gr3' & vs2' & wss2' & Evs2' & St3' & FRs2).
  assert (Eh3 : h3' = h3) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr3'))) | exact (proj1 (proj2 (proj2 Gr3)))]).
  subst h3'. rewrite Evs2 in Evs2'. injection Evs2' as <-.
  rewrite St3 in St3'. apply GirWasmFootSim.rev_app_inj in St3'. subst wss2'. subst st3.
  (* all the fields, fsR at the end of the components *)
  assert (Mo13 : mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem s3)) h1 h3)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr2))) | exact (proj2 (proj2 (proj2 Gr3)))]).
  assert (F1 : fsRs a b (mem_bytes (s_mem s3)) h3 ts1 wss1 vs1)
    by (eapply fsRs_mono; [exact Mo13 | exact (fsRs_below _ _ _ _ _ _ _ Lo Rs1)]).
  assert (Fe3 : fsR a b (mem_bytes (s_mem s3)) h3 te we ve)
    by (eapply fsR_mono; [exact (proj2 (proj2 (proj2 Gr3))) | exact Fe]).
  assert (Lwe : length we = length (flat te)) by exact (rflat_length _ _ _ _ _ Rve).
  assert (Fone : fsRs a b (mem_bytes (s_mem s3)) h3 [te] we [ve]).
  { cbn [fsRs]. rewrite firstn_all2, skipn_all2 by lia. split; [exact Fe3 | reflexivity]. }
  pose proof (fsRs_app _ _ _ _ _ _ _ _ _ _ F1 (fsRs_app _ _ _ _ _ _ _ _ _ _ Fone FRs2)) as FAll.
  cbn [app] in FAll.
  (* the record *)
  assert (Le3 : b <= h3) by (destruct Gr3 as (_ & _ & _ & [_ L3]); lia).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) as Mod.
  pose proof (mk_record_okR _ _ _ _ Em M F s3 st h3 cE (wss1 ++ we ++ wss2) (vs1 ++ ve :: vs2) a b Ext
    (mod_ok_alloc _ _ _ Mod) Ty3 (proj1 (proj2 (proj2 Gr3))) FAll Le3) as Wm.
  assert (Stk : rev wss2 ++ rev we ++ rev wss1 ++ st = rev (wss1 ++ we ++ wss2) ++ st)
    by (rewrite !rev_app_distr, <- !app_assoc; reflexivity).
  rewrite Stk in R4.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Wm R4) as (_ & h4 & Gr4 & ws4 & St4 & Fs4).
  assert (Eh4 : hpf = h4) by (eapply GirWasmFootSim.arena_top; [exact Arf | exact (proj1 (proj2 (proj2 Gr4)))]).
  subst hpf. rewrite Stf in St4. apply GirWasmFootSim.rev_app_inj in St4. subst ws4.
  assert (Ev' : v = GT (vs1 ++ ve :: vs2)).
  { rewrite geval_tup, gevals_app' in Ev. rewrite Evs1 in Ev. cbn [gevals] in Ev. rewrite Eve, Evs2 in Ev.
    injection Ev as <-. reflexivity. }
  subst v.
  split; [destruct Gr4 as (_ & _ & _ & [_ L4]); lia | exact Fs4].
Qed.

Theorem tup_birth_f : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall es1 e es2 db Gs Rs c ts code c' M F cE G rho s st hp sf stf,
  forallb okA (es1 ++ e :: es2) = true ->
  cexp L db Gs Rs (XTup (es1 ++ e :: es2)) c = Some (YT ts, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  Forall (fun t => fb_indep t = true) ts ->
  exists c1 te ce c2 s1 st1 h1 s2 h2 we ve,
    cexp L db Gs Rs e c1 = Some (te, ce, c2) /\ ext c2 cE /\
    minv L db M cE Gs Rs G rho (length (c_locals c1)) h1 s1 /\ grown (length (c_locals c)) hp s h1 s1 /\
    seq (step M (exec F M)) ce s1 st1 = ONormal s2 (rev we ++ st1) /\
    grown (length (c_locals c1)) h1 s1 h2 s2 /\
    geval G rho e = Some ve /\ rflat (mem_bytes (s_mem s2)) h2 te we ve /\
    nth_error ts (length es1) = Some te /\
    (forall te' off, te = YA te' -> nth_error (offsets 0 ts) (length es1) = Some off ->
       forall hpf ws, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
         fwords (mem_bytes (s_mem sf)) ws off = we) /\
    (forall d td off', (d < length es1)%nat -> nth_error ts d = Some (YA td) -> nth_error (offsets 0 ts) d = Some off' ->
       forall hpf ws, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
         rhi (msize td) (fwords (mem_bytes (s_mem sf)) ws off') <= h1) /\
    (forall a b, outs a b db (N.of_nat (length (c_data cE))) -> born_in a b h1 h2 (mem_bytes (s_mem s2)) te we ve ->
       forall hpf ws v, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
         geval G rho (XTup (es1 ++ e :: es2)) = Some v ->
         b <= hpf /\ fsR a b (mem_bytes (s_mem sf)) hpf (YT ts) ws v).
Proof.
  intros L Lib LibR es1 e es2 db Gs Rs c ts code c' M F cE G rho s st hp sf stf Good Comp Ext Inv Run Fb.
  rewrite cexp_tup in Comp.
  destruct (cexps L db Gs Rs (es1 ++ e :: es2) c) as [[[ts0 codes] c1x]|] eqn:Es; [| discriminate].
  cbn beta iota in Comp.
  destruct (mk_record ts0 c1x) as [mk c3] eqn:Em. injection Comp as <- <- <-.
  destruct (cexps_app_inv _ _ _ _ _ _ _ _ _ _ Es) as (ts1 & codes1 & c1 & ts2' & codes2' & E1 & E2' & -> & ->).
  rewrite cexps_cons in E2'.
  destruct (cexp L db Gs Rs e c1) as [[[te ce] c2]|] eqn:Ee; [| discriminate].
  cbn beta iota in E2'.
  destruct (cexps L db Gs Rs es2 c2) as [[[ts2 codes2] c4]|] eqn:E2; [| discriminate].
  injection E2' as <- <- <-.
  rewrite forallb_app in Good. apply andb_true_iff in Good as [G1 G2]. cbn [forallb] in G2.
  apply andb_true_iff in G2 as [Ge G2].
  assert (Sims1 : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') ->
    sim L db Gs Rs e c t code c') es1).
  { apply Forall_forall. intros x Hx c0 t0 code0 c0' E0. apply (sim_all_ok L Lib db x); [| exact E0].
    exact (proj1 (forallb_forall _ _) G1 x Hx). }
  assert (SimsR2 : Forall (sime_r L db) es2).
  { apply Forall_forall. intros x Hx. apply sime_r_all; [exact Lib | exact LibR |].
    exact (proj1 (forallb_forall _ _) G2 x Hx). }
  assert (Sims2 : Forall (fun e => forall c t code c', cexp L db Gs Rs e c = Some (t, code, c') ->
    sim L db Gs Rs e c t code c') es2).
  { apply Forall_forall. intros x Hx c0 t0 code0 c0' E0. apply (sim_all_ok L Lib db x); [| exact E0].
    exact (proj1 (forallb_forall _ _) G2 x Hx). }
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims1 E1) as [X1 W1].
  destruct (sim_all_ok L Lib db e Ge _ _ _ _ _ _ Ee) as [Xe We].
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims2 E2) as [X2 W2].
  destruct (cexps_simR _ _ _ _ _ _ _ _ _ SimsR2 E2) as [_ WR2].
  pose proof (proj1 (mk_record_ok _ _ _ _ Em)) as Xm.
  assert (Ext4 : ext c4 cE) by (eapply ext_trans; eassumption).
  assert (Ext2 : ext c2 cE) by (eapply ext_trans; eassumption).
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
  rewrite <- !app_assoc in Run.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G rho s st hp cE Ext1 Inv) R1)
    as (Ty1 & h1 & Gr1 & vs1 & wss1 & Evs1 & St1 & Rs1).
  subst st1.
  assert (Inv1 : minv L db M cE Gs Rs G rho (length (c_locals c1)) h1 s1)
    by (eapply minv_after; [exact Inv | exact (ext_length _ _ X1) | exact Ty1 | exact Gr1]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R'').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (We M F G rho s1 (rev wss1 ++ st) h1 cE Ext2 Inv1) R2)
    as (Ty2 & h2 & Gr2 & ve & we & Eve & St2 & Rve).
  subst st2.
  exists c1, te, ce, c2, s1, (rev wss1 ++ st), h1, s2, h2, we, ve.
  split; [exact Ee |]. split; [exact Ext2 |]. split; [exact Inv1 |]. split; [exact Gr1 |].
  split; [exact R2 |]. split; [exact Gr2 |]. split; [exact Eve |]. split; [exact Rve |].
  split.
  { pose proof (cexps_length _ _ _ _ _ _ _ _ _ E1) as Lts1.
    rewrite nth_error_app2 by lia. rewrite Lts1, Nat.sub_diag. reflexivity. }
  (* the later components and the record, as words *)
  assert (Inv2 : minv L db M cE Gs Rs G rho (length (c_locals c2)) h2 s2)
    by (eapply minv_after; [exact Inv1 | exact (ext_length _ _ Xe) | exact Ty2 | exact Gr2]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ R'') as (s3 & st3 & R3 & R4).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W2 M F G rho s2 (rev we ++ rev wss1 ++ st) h2 cE Ext4 Inv2) R3)
    as (Ty3 & h3 & Gr3 & vs2 & wss2 & Evs2 & St3 & Rs2).
  subst st3.
  assert (Stk : rev wss2 ++ rev we ++ rev wss1 ++ st = rev (wss1 ++ we ++ wss2) ++ st)
    by (rewrite !rev_app_distr, <- !app_assoc; reflexivity).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) as Mod.
  split.
  { intros te' off Ete Eoff hpf ws Arf Stf. subst te.
    destruct (rflats_split _ _ _ _ _ Rs1) as (Ew1 & Tw1 & Lv1 & Hv1).
    destruct (rflats_split _ _ _ _ _ Rs2) as (Ew2 & Tw2 & Lv2 & Hv2).
    set (wl := split_ws ts1 wss1 ++ [we] ++ split_ws ts2 wss2).
    assert (Cw : concat wl = wss1 ++ we ++ wss2).
    { unfold wl. rewrite !concat_app. cbn [concat]. rewrite app_nil_r, <- Ew1, <- Ew2. reflexivity. }
    assert (Lsw1 : List.length (split_ws ts1 wss1) = List.length ts1).
    { pose proof (Forall2_length Tw1) as LL. lia. }
    assert (Lts1 : List.length ts1 = List.length es1) by exact (cexps_length _ _ _ _ _ _ _ _ _ E1).
    assert (Mo13 : mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem s3)) h1 h3)
      by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr2))) | exact (proj2 (proj2 (proj2 Gr3)))]).
    assert (Wm : wp M (exec F M) mk s3 (rev (concat wl) ++ st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      grown (length (c_locals c4)) h3 s3 (h3 + msize (YT (ts1 ++ YA te' :: ts2))) s' /\
      st' = V32 (Z.of_N h3) :: st /\ wfields (mem_bytes (s_mem s')) (ts1 ++ YA te' :: ts2) wl h3 0)).
    { apply (mk_record_wf _ _ _ _ Em M F s3 st h3 cE wl (vs1 ++ ve :: vs2) Ext (mod_ok_alloc _ _ _ Mod) Ty3
        (proj1 (proj2 (proj2 Gr3))) Fb).
      - unfold wl. apply Forall2_app; [exact Tw1 |]. constructor; [exact (rflat_shape _ _ _ _ _ Rve) | exact Tw2].
      - rewrite !length_app. cbn [List.length]. lia.
      - intros d t0 w0 v0 E1d E2d E3d.
        destruct (Nat.lt_ge_cases d (List.length ts1)) as [Ld | Ld].
        + rewrite nth_error_app1 in E1d by lia. unfold wl in E2d. rewrite nth_error_app1 in E2d by lia.
          rewrite nth_error_app1 in E3d by lia.
          eapply rflat_mono; [exact Mo13 | exact (Hv1 d t0 w0 v0 E1d E2d E3d)].
        + rewrite nth_error_app2 in E1d by lia. unfold wl in E2d. rewrite nth_error_app2 in E2d by lia.
          rewrite nth_error_app2 in E3d by lia.
          rewrite Lsw1 in E2d. rewrite Lv1 in E3d.
          destruct (d - List.length ts1)%nat as [|d'] eqn:Ed.
          * cbn in E1d, E2d, E3d.
            repeat match goal with H : Some _ = Some _ |- _ => injection H; clear H; intros end. subst.
            eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr3))) | exact Rve].
          * cbn [nth_error app] in E1d, E2d, E3d.
            exact (Hv2 d' t0 w0 v0 E1d E2d E3d). }
    rewrite Stk, <- Cw in R4.
    destruct (cl_wp_run _ _ _ _ _ _ _ _ Wm R4) as (_ & Gr4 & Out & Wf).
    rewrite Stf in Out. change (V32 (Z.of_N h3) :: st) with (rev [V32 (Z.of_N h3)] ++ st) in Out.
    apply GirWasmFootSim.rev_app_inj in Out. subst ws.
    assert (Ewd : nth_error wl (List.length es1) = Some we).
    { unfold wl. rewrite nth_error_app2 by lia. rewrite Lsw1, Lts1, Nat.sub_diag. reflexivity. }
    assert (Etd : nth_error (ts1 ++ YA te' :: ts2) (List.length es1) = Some (YA te')).
    { rewrite nth_error_app2 by lia. rewrite Lts1, Nat.sub_diag. reflexivity. }
    pose proof (wfields_nth _ _ _ _ _ _ _ _ _ Wf Etd Ewd Eoff) as Rd.
    destruct (rflat_YA _ _ _ _ _ Rve) as (x & y & l & Ewe & _ & Px & (Cy & C32) & _).
    subst we.
    destruct (fbytes_ya_ld _ _ _ _ _ Rd Px ltac:(lia)) as [L0 L4].
    cbn [fwords]. rewrite N2Z.id, L0, L4. reflexivity. }
  split.
  { intros dd td off' Ldd Etd Eoff hpf ws Arf Stf.
    destruct (rflats_split _ _ _ _ _ Rs1) as (Ew1 & Tw1 & Lv1 & Hv1).
    destruct (rflats_split _ _ _ _ _ Rs2) as (Ew2 & Tw2 & Lv2 & Hv2).
    set (wl := split_ws ts1 wss1 ++ [we] ++ split_ws ts2 wss2).
    assert (Cw : concat wl = wss1 ++ we ++ wss2).
    { unfold wl. rewrite !concat_app. cbn [concat]. rewrite app_nil_r, <- Ew1, <- Ew2. reflexivity. }
    assert (Lsw1 : List.length (split_ws ts1 wss1) = List.length ts1).
    { pose proof (Forall2_length Tw1) as LL. lia. }
    assert (Lts1 : List.length ts1 = List.length es1) by exact (cexps_length _ _ _ _ _ _ _ _ _ E1).
    assert (Mo13 : mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem s3)) h1 h3)
      by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr2))) | exact (proj2 (proj2 (proj2 Gr3)))]).
    assert (Wm : wp M (exec F M) mk s3 (rev (concat wl) ++ st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      grown (length (c_locals c4)) h3 s3 (h3 + msize (YT (ts1 ++ te :: ts2))) s' /\
      st' = V32 (Z.of_N h3) :: st /\ wfields (mem_bytes (s_mem s')) (ts1 ++ te :: ts2) wl h3 0)).
    { apply (mk_record_wf _ _ _ _ Em M F s3 st h3 cE wl (vs1 ++ ve :: vs2) Ext (mod_ok_alloc _ _ _ Mod) Ty3
        (proj1 (proj2 (proj2 Gr3))) Fb).
      - unfold wl. apply Forall2_app; [exact Tw1 |]. constructor; [exact (rflat_shape _ _ _ _ _ Rve) | exact Tw2].
      - rewrite !length_app. cbn [List.length]. lia.
      - intros d t0 w0 v0 E1d E2d E3d.
        destruct (Nat.lt_ge_cases d (List.length ts1)) as [Ld | Ld].
        + rewrite nth_error_app1 in E1d by lia. unfold wl in E2d. rewrite nth_error_app1 in E2d by lia.
          rewrite nth_error_app1 in E3d by lia.
          eapply rflat_mono; [exact Mo13 | exact (Hv1 d t0 w0 v0 E1d E2d E3d)].
        + rewrite nth_error_app2 in E1d by lia. unfold wl in E2d. rewrite nth_error_app2 in E2d by lia.
          rewrite nth_error_app2 in E3d by lia.
          rewrite Lsw1 in E2d. rewrite Lv1 in E3d.
          destruct (d - List.length ts1)%nat as [|d'] eqn:Ed.
          * cbn in E1d, E2d, E3d.
            repeat match goal with H : Some _ = Some _ |- _ => injection H; clear H; intros end. subst.
            eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr3))) | exact Rve].
          * cbn [nth_error app] in E1d, E2d, E3d.
            exact (Hv2 d' t0 w0 v0 E1d E2d E3d). }
    rewrite Stk, <- Cw in R4.
    destruct (cl_wp_run _ _ _ _ _ _ _ _ Wm R4) as (_ & Gr4 & Out & Wf).
    rewrite Stf in Out. change (V32 (Z.of_N h3) :: st) with (rev [V32 (Z.of_N h3)] ++ st) in Out.
    apply GirWasmFootSim.rev_app_inj in Out. subst ws.
    assert (Etd' : nth_error ts1 dd = Some (YA td)) by (rewrite nth_error_app1 in Etd by lia; exact Etd).
    destruct (nth_error (split_ws ts1 wss1) dd) as [wd|] eqn:Ewd; [| apply nth_error_None in Ewd; lia].
    destruct (nth_error vs1 dd) as [vd|] eqn:Evd; [| apply nth_error_None in Evd; apply nth_error_Some_length' in Etd'; lia].
    pose proof (Hv1 dd _ _ _ Etd' Ewd Evd) as Rd1.
    assert (Ewd' : nth_error wl dd = Some wd) by (unfold wl; rewrite nth_error_app1 by lia; exact Ewd).
    pose proof (wfields_nth _ _ _ _ _ _ _ _ _ Wf Etd Ewd' Eoff) as Rd.
    destruct (rflat_YA _ _ _ _ _ Rd1) as (x & y & l & Ewe & _ & Px & (Cy & C32) & Inb & _).
    subst wd.
    destruct (fbytes_ya_ld _ _ _ _ _ Rd Px ltac:(lia)) as [L0 L4].
    cbn [fwords rhi]. rewrite N2Z.id, L0, L4. unfold inb in Inb. subst y. replace (Z.to_N (Z.of_nat (length l))) with (N.of_nat (length l)) by lia. exact Inb. }
  intros a b Data (Lo & Hi & Fe) hpf ws v Arf Stf Ev.
  (* the components after: fsR against the born rows *)
  assert (Le1 : hp <= h1) by exact (proj2 (proj2 (proj2 (proj2 Gr1)))).
  pose proof Inv as (_ & _ & _ & _ & EnvG & EnvR & _).
  assert (Pre2 : fpreR a b L db M cE Gs Rs G rho (length (c_locals c2)) h2 s2).
  { split; [exact Inv2 |]. split; [exact Hi |]. split; [exact Data |].
    pose proof Inv as (_ & _ & _ & _ & _ & _ & BG & BR).
    split.
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ ltac:(lia) EnvG) | exact BG | |].
      + eapply (frame_trans _ (length (c_locals c1))); [apply ext_length; exact X1 | exact (proj1 Gr1) | exact (proj1 Gr2)].
      + eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr1))) | exact (proj2 (proj2 (proj2 Gr2)))].
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ ltac:(lia) EnvR) | exact BR | |].
      + eapply (frame_trans _ (length (c_locals c1))); [apply ext_length; exact X1 | exact (proj1 Gr1) | exact (proj1 Gr2)].
      + eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr1))) | exact (proj2 (proj2 (proj2 Gr2)))]. }
  pose proof (cl_wp_run _ _ _ _ _ _ _ _ (WR2 M F G rho s2 (rev we ++ rev wss1 ++ st) h2 cE a b Ext4 Pre2) R3)
    as (_ & h3' & Gr3' & vs2' & wss2' & Evs2' & St3' & FRs2).
  assert (Eh3 : h3' = h3) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr3'))) | exact (proj1 (proj2 (proj2 Gr3)))]).
  subst h3'. rewrite Evs2 in Evs2'. injection Evs2' as <-.
  apply GirWasmFootSim.rev_app_inj in St3'. subst wss2'.
  (* all the fields, fsR at the end of the components *)
  assert (Mo13 : mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem s3)) h1 h3)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr2))) | exact (proj2 (proj2 (proj2 Gr3)))]).
  assert (F1 : fsRs a b (mem_bytes (s_mem s3)) h3 ts1 wss1 vs1)
    by (eapply fsRs_mono; [exact Mo13 | exact (fsRs_below _ _ _ _ _ _ _ Lo Rs1)]).
  assert (Fe3 : fsR a b (mem_bytes (s_mem s3)) h3 te we ve)
    by (eapply fsR_mono; [exact (proj2 (proj2 (proj2 Gr3))) | exact Fe]).
  assert (Lwe : length we = length (flat te)) by exact (rflat_length _ _ _ _ _ Rve).
  assert (Fone : fsRs a b (mem_bytes (s_mem s3)) h3 [te] we [ve]).
  { cbn [fsRs]. rewrite firstn_all2, skipn_all2 by lia. split; [exact Fe3 | reflexivity]. }
  pose proof (fsRs_app _ _ _ _ _ _ _ _ _ _ F1 (fsRs_app _ _ _ _ _ _ _ _ _ _ Fone FRs2)) as FAll.
  cbn [app] in FAll.
  (* the record *)
  assert (Le3 : b <= h3) by (destruct Gr3 as (_ & _ & _ & [_ L3]); lia).
  pose proof (mk_record_okR _ _ _ _ Em M F s3 st h3 cE (wss1 ++ we ++ wss2) (vs1 ++ ve :: vs2) a b Ext
    (mod_ok_alloc _ _ _ Mod) Ty3 (proj1 (proj2 (proj2 Gr3))) FAll Le3) as Wm.
  rewrite Stk in R4.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Wm R4) as (_ & h4 & Gr4 & ws4 & St4 & Fs4).
  assert (Eh4 : hpf = h4) by (eapply GirWasmFootSim.arena_top; [exact Arf | exact (proj1 (proj2 (proj2 Gr4)))]).
  subst hpf. rewrite Stf in St4. apply GirWasmFootSim.rev_app_inj in St4. subst ws4.
  assert (Ev' : v = GT (vs1 ++ ve :: vs2)).
  { rewrite geval_tup, gevals_app' in Ev. rewrite Evs1 in Ev. cbn [gevals] in Ev. rewrite Eve, Evs2 in Ev.
    injection Ev as <-. reflexivity. }
  subst v.
  split; [destruct Gr4 as (_ & _ & _ & [_ L4]); lia | exact Fs4].
Qed.

Timeout 300 Print Assumptions tup_birth_f.


Timeout 300 Print Assumptions tup_birth.

(** ** A let's body: its run, from the bound value *)

Theorem let_body_run : forall L, lib_ok alloc L -> forall db Gs Rs a b c t code c' M F cE G rho s st hp sf stf,
  okA a = true -> okA b = true -> cexp L db Gs Rs (XLet a b) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists ta k c2 cb va hb sb,
    cexp L db Gs ((ta, k) :: Rs) b c2 = Some (t, cb, c') /\
    minv L db M cE Gs ((ta, k) :: Rs) G (va :: rho) (length (c_locals c2)) hb sb /\
    grown (length (c_locals c)) hp s hb sb /\
    seq (step M (exec F M)) cb sb st = ONormal sf stf /\ geval G rho a = Some va.
Proof.
  intros L Lib db Gs Rs a b c t code c' M F cE G rho s st hp sf stf Ga Gb Comp Ext Inv Run.
  cbn [cexp] in Comp.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Comp. cbn [fst snd] in Comp.
  destruct (cexp L db Gs ((ta, length (c_locals c1)) :: Rs) b
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Comp as <- <- <-.
  destruct (sim_all_ok L Lib db a Ga _ _ _ _ _ _ E1) as [X1 W1].
  destruct (sim_all_ok L Lib db b Gb _ _ _ _ _ _ E2) as [X2 _].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE) by (eapply ext_trans; eassumption).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G rho s st hp cE He1 Inv) R1) as (Ht1 & hp1 & Gr1 & va & wsa & Eva & St1 & Ra).
  subst st1.
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv L01 Ht1 Gr1) as Hi1.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
  assert (Wb : wp M (exec F M) (set_vars (length (c_locals c1)) (nflat ta)) s1 (rev wsa ++ st)
    (fun s' st' => st' = st /\ exists ls2, s' = with_locals s1 ls2 /\ map typeof ls2 = map typeof (s_locals s1) /\
       frame (length (c_locals c1)) (s_locals s1) ls2 /\ lslice ls2 (length (c_locals c1)) (nflat ta) = wsa)).
  { apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
      [exact (rflat_length _ _ _ _ _ Ra) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra) |].
    intros ls2 T2 O2 S2. split; [reflexivity |]. exists ls2. split; [reflexivity |]. split; [exact T2 |].
    split; [intros i Hi'; apply O2; lia | exact S2]. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Wb R2) as (-> & ls2 & -> & T2 & F2 & S2).
  assert (Hi2 : minv L db M cE Gs ((ta, length (c_locals c1)) :: Rs) G (va :: rho)
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    apply (minv_bind _ _ _ _ _ _ _ _ (length (c_locals c1))); [exact Hi1 | lia | exact T2 | exact F2 |].
    unfold gloc. rewrite S2. exact Ra. }
  exists ta, (length (c_locals c1)), (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)), cb, va, hp1,
    (with_locals s1 ls2).
  split; [exact E2 |]. split; [exact Hi2 |].
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2]. }
  split; [exact R3 | exact Eva].
Qed.

Theorem glet_body_run : forall L, lib_ok alloc L -> forall db Gs Rs a b c t code c' M F cE G rho s st hp sf stf,
  okA a = true -> okA b = true -> cexp L db Gs Rs (XGLet a b) c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists ta k c1 ca c2 cb va wsa s1 hb sb,
    cexp L db Gs Rs a c = Some (ta, ca, c1) /\ ext c1 cE /\
    seq (step M (exec F M)) ca s st = ONormal s1 (rev wsa ++ st) /\
    cexp L db (Gs ++ [(ta, k)]) Rs b c2 = Some (t, cb, c') /\
    minv L db M cE (Gs ++ [(ta, k)]) Rs (G ++ [va]) rho (length (c_locals c2)) hb sb /\
    grown (length (c_locals c)) hp s hb sb /\
    seq (step M (exec F M)) cb sb st = ONormal sf stf /\ geval G rho a = Some va /\
    lslice (s_locals sb) k (nflat ta) = wsa /\ s_mem sb = s_mem s1 /\
    (length (c_locals c) <= k)%nat /\ length (c_locals c2) = (k + nflat ta)%nat.
Proof.
  intros L Lib db Gs Rs a b c t code c' M F cE G rho s st hp sf stf Ga Gb Comp Ext Inv Run.
  cbn [cexp] in Comp.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
  unfold fresh in Comp. cbn [fst snd] in Comp.
  destruct (cexp L db (Gs ++ [(ta, length (c_locals c1))]) Rs b
             (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
    [| discriminate].
  injection Comp as <- <- <-.
  destruct (sim_all_ok L Lib db a Ga _ _ _ _ _ _ E1) as [X1 W1].
  destruct (sim_all_ok L Lib db b Gb _ _ _ _ _ _ E2) as [X2 _].
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by apply ext_fresh.
  assert (He2 : ext (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) cE) by (eapply ext_trans; eassumption).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G rho s st hp cE He1 Inv) R1) as (Ht1 & hp1 & Gr1 & va & wsa & Eva & St1 & Ra).
  subst st1.
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv L01 Ht1 Gr1) as Hi1.
  destruct (fresh_at (s_locals s1) c1 (flat ta) cE Ht1 He2) as [Lk Tk].
  destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
  assert (Wb : wp M (exec F M) (set_vars (length (c_locals c1)) (nflat ta)) s1 (rev wsa ++ st)
    (fun s' st' => st' = st /\ exists ls2, s' = with_locals s1 ls2 /\ map typeof ls2 = map typeof (s_locals s1) /\
       frame (length (c_locals c1)) (s_locals s1) ls2 /\ lslice ls2 (length (c_locals c1)) (nflat ta) = wsa)).
  { apply (wp_bind M (exec F M) (nflat ta) (length (c_locals c1)) wsa s1 st);
      [exact (rflat_length _ _ _ _ _ Ra) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Ra) |].
    intros ls2 T2 O2 S2. split; [reflexivity |]. exists ls2. split; [reflexivity |]. split; [exact T2 |].
    split; [intros i Hi'; apply O2; lia | exact S2]. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ Wb R2) as (-> & ls2 & -> & T2 & F2 & S2).
  assert (Hi2 : minv L db M cE (Gs ++ [(ta, length (c_locals c1))]) Rs (G ++ [va]) rho
                  (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
  { replace (length (c_locals (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))))
      with (length (c_locals c1) + nflat ta)%nat by (cbn; rewrite length_app; reflexivity).
    eapply minv_bindg'; [exact Hi1 | lia | exact T2 | exact F2 |]. unfold gloc. rewrite S2. exact Ra. }
  exists ta, (length (c_locals c1)), c1, ca, (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)), cb, va, wsa, s1, hp1,
    (with_locals s1 ls2).
  split; [reflexivity |]. split; [exact He1 |]. split; [exact R1 |]. split; [exact E2 |]. split; [exact Hi2 |].
  split.
  { eapply grown_trans; [exact L01 | exact Gr1 |].
    apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2]. }
  split; [exact R3 |]. split; [exact Eva |]. split; [exact S2 |]. split; [reflexivity |].
  split; [lia | cbn; rewrite length_app; reflexivity].
Qed.

Timeout 300 Print Assumptions let_body_run.
Timeout 300 Print Assumptions glet_body_run.

(** ** A loop over a record of tables: one field's array, born in the loop or the start's *)



(** The field's array: the start's, or born at or above [h0] with the record [fsR] against it. *)
Definition lprov (h0 : N) (W0 : list val) (sz off : N) (ta : gty) (m : N -> byte) (hp : N) (ws : list val) (v : gv) : Prop :=
  fwords m ws off = W0 \/
  born_in (rlo (fwords m ws off)) (rhi sz (fwords m ws off)) h0 hp m ta ws v.

Lemma fwords_mono : forall m m' lim lim' tsa i te off ws v,
  nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  rflat m lim (YT tsa) ws v -> mono m m' lim lim' -> fwords m' ws off = fwords m ws off.
Proof.
  intros m m' lim lim' tsa i te off ws v Ei Eo R [Sb _].
  destruct (rflat_rec _ _ _ _ _ R) as (p & l & -> & _ & _ & _).
  pose proof (rec_field_bound _ _ _ _ _ _ _ _ R Ei Eo) as B.
  cbn [fwords]. f_equal; [| f_equal]; f_equal; apply ld_ext; intros x Hx; apply (Sb x); lia.
Qed.

Lemma lprov_mono : forall h0 W0 sz off tsa i te m m' hp hp' ws v,
  nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  rflat m hp (YT tsa) ws v -> mono m m' hp hp' ->
  lprov h0 W0 sz off (YT tsa) m hp ws v -> lprov h0 W0 sz off (YT tsa) m' hp' ws v.
Proof.
  intros h0 W0 sz off tsa i te m m' hp hp' ws v Ei Eo R Mo H.
  unfold lprov in *. rewrite (fwords_mono _ _ _ _ _ _ _ _ _ _ Ei Eo R Mo).
  destruct H as [E | (Lo & Hi & Fs)]; [left; exact E | right].
  split; [exact Lo |]. split; [destruct Mo as [_ L]; lia | exact (fsR_mono _ _ _ _ _ _ _ _ _ Mo Fs)].
Qed.

Lemma wp_store_acc' : forall M run c cE pre t post ws v s st hp (P : state -> list val -> Prop),
  map typeof (s_locals s) = c_locals cE -> ext c cE -> c_locals c = pre ++ flat t ++ post ->
  rflat (mem_bytes (s_mem s)) hp t ws v ->
  (forall ls', map typeof ls' = map typeof (s_locals s) ->
     (forall i, (i < length pre \/ length pre + nflat t <= i)%nat -> nth_error ls' i = nth_error (s_locals s) i) ->
     gloc (mem_bytes (s_mem s)) hp ls' t (length pre) v -> lslice ls' (length pre) (nflat t) = ws ->
     P (with_locals s ls') st) ->
  wp M run (set_vars (length pre) (nflat t)) s (rev ws ++ st) P.
Proof.
  intros M run c cE pre t post ws v s st hp P Ht He Hc R HP.
  destruct (slice_at (s_locals s) c cE pre (flat t) post Ht He Hc) as [Lk Tk].
  apply (wp_bind M run (nflat t) (length pre) ws s st);
    [exact (rflat_length _ _ _ _ _ R) | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ R) |].
  intros ls' T O S. apply HP; [exact T | exact O | | exact S]. unfold gloc. rewrite S. exact R.
Qed.

(** The loop: started from global [g0]'s record, each round's record
    keeps the field's array or has it born that round
    ([HB]); the loop's record then has the start's array, or one born
    during the loop with the record [fsR] against it. *)
Theorem while_birth : forall L, lib_ok alloc L ->
  forall db Gs Rs en g0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cc cb kn ks k0 tsa i te off sz,
  kn = length (c_locals c2) -> ks = S kn ->
  sim L db Gs Rs en c tn cn c1 ->
  nth_error Gs g0 = Some (ts, k0) -> c2 = c1 ->
  ext c2 c4 -> c_locals c4 = c_locals c2 ++ [I64] ++ flat ta ->
  sim L db Gs ((ta, ks) :: Rs) ec c4 tc cc c5 -> sim L db Gs ((ta, ks) :: Rs) eb c5 tb cb c6 ->
  simR L db Gs ((ta, ks) :: Rs) eb c5 tb cb c6 ->
  sub tn YI = true -> sub ts ta = true -> sub tb ta = true -> sub tc YB = true ->
  ta = YT tsa -> nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  (forall M F cE G rho s1 hp1 acc s2 wb hp2 vb, ext c6 cE ->
     minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1 s1 ->
     seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
     arena (s_globals s2) (s_mem s2) hp2 -> geval G (acc :: rho) eb = Some vb ->
     rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
     fwords (mem_bytes (s_mem s2)) wb off = fwords (mem_bytes (s_mem s1)) (lslice (s_locals s1) ks (nflat ta)) off \/
     born_in (rlo (fwords (mem_bytes (s_mem s2)) wb off)) (rhi sz (fwords (mem_bytes (s_mem s2)) wb off))
       hp1 hp2 (mem_bytes (s_mem s2)) tb wb vb) ->
  forall M F G rho s st hp cE, ext c6 cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  wp M (exec F M)
    (cn ++ [ILocalSet kn] ++ get_vars k0 (nflat ts) ++ set_vars ks (nflat ta) ++
     [IBlock None [ILoop None (
        [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
        cc ++ [IEqz I32; IBrIf 1] ++
        cb ++ set_vars ks (nflat ta) ++
        [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0])]] ++
     get_vars ks (nflat ta)) s st
    (fun sf stf => exists hpf v ws, stf = rev ws ++ st /\ grown (length (c_locals c)) hp s hpf sf /\
       geval G rho (XWhile en (XGlob g0) ec eb) = Some v /\ rflat (mem_bytes (s_mem sf)) hpf ta ws v /\
       lprov hp (fwords (mem_bytes (s_mem s)) (lslice (s_locals s) k0 (nflat ts)) off) sz off ta
         (mem_bytes (s_mem sf)) hpf ws v).
Proof.
  intros L Lib db Gs Rs en g0 ec eb c c1 c2 c4 c5 c6 tn ts ta tc tb cn cc cb kn ks k0 tsa i te off sz Ekn Eks
    Sn Eg0 Ec12 X24 L4 Sc Sb SbR Su1 Su2 Su3 Su4 Eta Ei Eo HB.
  subst c2.
  pose proof (proj1 Sn) as X1. pose proof (proj1 Sc) as X5. pose proof (proj1 Sb) as X6.
  intros M F G rho s st hp cE He Hi.
  assert (He5 : ext c5 cE) by (eapply ext_trans; [exact X6 | exact He]).
  assert (He4 : ext c4 cE) by (eapply ext_trans; [exact X5 | exact He5]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X24 | exact He4]).
  assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
  assert (L45 : (length (c_locals c4) <= length (c_locals c5))%nat) by (apply ext_length, X5).
  assert (L4' : length (c_locals c4) = (ks + nflat ta)%nat) by (rewrite L4, !length_app; unfold nflat; cbn; lia).
  set (n0 := length (c_locals c)) in *.
  assert (Tkn : forall ls, map typeof ls = c_locals cE -> exists w, nth_error ls kn = Some w /\ typeof w = I64).
  { intros ls T. apply (loc_at ls c4 cE kn I64 T He4). rewrite L4, Ekn, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (Lks : c_locals c4 = (c_locals c1 ++ [I64]) ++ flat ta ++ []) by (rewrite L4, app_nil_r, <- app_assoc; reflexivity).
  assert (Eks' : ks = length (c_locals c1 ++ [I64])) by (rewrite length_app; cbn; lia).
  pose proof Hi as (Mod0 & Ty0 & Ar0 & Dat0 & Env0 & EnvR0 & BG0 & BR0).
  (* the start's record and its field *)
  destruct (menv_nth _ _ _ _ _ _ _ Env0 Eg0) as (v0 & Ev0 & R0). unfold gloc in R0. cbn [fst snd] in R0.
  set (ws0 := lslice (s_locals s) k0 (nflat ts)) in *.
  set (W0 := fwords (mem_bytes (s_mem s)) ws0 off).
  assert (Kg0 : (k0 + nflat ts <= n0)%nat).
  { unfold mbound in BG0. rewrite Forall_forall in BG0. exact (BG0 _ (nth_error_In _ _ Eg0)). }
  (* the bound *)
  apply wp_app. apply (sim_run0 _ _ _ _ _ _ _ _ _ M F G rho s st hp cE _ Sn He1 Hi).
  intros s1 hp1 vn wsn T1 Gr1 En R1.
  apply (rflat_sub _ _ _ _ _ _ Su1) in R1. apply rflat_YI in R1 as [Kb [-> [-> HK]]]. cbn [rev app].
  destruct (Tkn _ T1) as [w1 [Ew1 Tw1]].
  apply (wp_lset' M _ kn _ s1 st _ (V64 (wrap I64 Kb)) w1 Ew1 ltac:(rewrite Tw1; reflexivity)).
  assert (T1' : map typeof (s_locals (setl s1 kn (V64 (wrap I64 Kb)))) = c_locals cE)
    by (apply (typeof_setl' _ _ _ w1); [exact Ew1 | rewrite Tw1; reflexivity | exact T1]).
  assert (Gr1' : grown n0 hp s hp1 (setl s1 kn (V64 (wrap I64 Kb)))) by (eapply grown_then_setl; [exact Gr1 | lia | exact Ew1]).
  assert (K1 : lv (setl s1 kn (V64 (wrap I64 Kb))) kn (V64 (wrap I64 Kb))) by (eapply lv_setl_same; exact Ew1).
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 T1' Gr1') as Hi1.
  (* the initial state: global [g0] *)
  set (s2 := setl s1 kn (V64 (wrap I64 Kb))) in *.
  assert (Sl2 : lslice (s_locals s2) k0 (nflat ts) = ws0).
  { unfold ws0. apply (lslice_frame n0); [exact (proj1 Gr1') | exact Kg0]. }
  apply wp_get_vars; [rewrite <- (length_map typeof (s_locals s2)), T1'; pose proof (ext_length _ _ He1); lia |].
  rewrite Sl2.
  assert (R2 : rflat (mem_bytes (s_mem s2)) hp1 ta ws0 v0).
  { apply (rflat_sub _ _ _ _ _ _ Su2). eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr1'))) | exact R0]. }
  apply wp_app. rewrite Eks'.
  apply (wp_store_acc' M _ c4 cE _ ta [] ws0 v0 s2 st hp1 _ T1' He4 Lks R2).
  rewrite <- Eks'. intros ls3 T3 O3 G3 S3. cbv beta.
  rewrite (app_assoc cb).
  change (IBlock None [ILoop None ?b0]) with (loop b0).
  set (N := Z.to_nat Kb).
  pose proof Dat0 as [DB _].
  (* the environment before the loop, against a region above its start *)
  assert (EnvAt : forall a b sx hx, hp <= a -> frame n0 (s_locals s) (s_locals sx) ->
    mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sx)) hp hx ->
    fenvR a b (mem_bytes (s_mem sx)) hx (s_locals sx) Gs G /\ fenvR a b (mem_bytes (s_mem sx)) hx (s_locals sx) Rs rho).
  { intros a b sx hx La Fx Mx. split.
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ La Env0) | exact BG0 | exact Fx | exact Mx].
    - eapply fenvR_after; [exact (fenvR_below a b _ hp _ _ _ La EnvR0) | exact BR0 | exact Fx | exact Mx]. }
  apply (wp_while_loop M kn Kb cc (cb ++ set_vars ks (nflat ta))
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc /\
              lprov hp W0 sz off ta (mem_bytes (s_mem s')) hp' (lslice (s_locals s') ks (nflat ta)) acc)
           (fun j s' => exists acc hp', while_go G rho ec eb (N - j) acc = while_go G rho ec eb N v0 /\
              geval G (acc :: rho) ec = Some (GB false) /\
              map typeof (s_locals s') = c_locals cE /\ grown n0 hp s hp' s' /\
              gloc (mem_bytes (s_mem s')) hp' (s_locals s') ta ks acc /\
              lprov hp W0 sz off ta (mem_bytes (s_mem s')) hp' (lslice (s_locals s') ks (nflat ta)) acc)
           F (with_locals s2 ls3) st (get_vars ks (nflat ta)) _ HK).
  - (* one round *)
    intros F' j s' Hj [acc [hp' [Ew [Ts [Grs [Gls Lp]]]]]] Hk'.
    assert (Hb0 : minv L db M cE Gs Rs G rho n0 hp' s') by (eapply minv_after; [exact Hi | lia | exact Ts | exact Grs]).
    assert (Hic : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c4)) hp' s')
      by (apply (minv_cons _ _ _ _ _ _ _ _ n0); [exact Hb0 | exact Gls | lia | lia]).
    eapply wp_mono; [| apply (proj2 Sc M F' G (acc :: rho) s' [] hp' cE He5 Hic)].
    intros s1c st1 [T1c [hp1c [Gr1c [vc [wsc [Evc [-> Rc]]]]]]].
    apply (rflat_sub _ _ _ _ _ _ Su4) in Rc. apply rflat_YB in Rc as [bc [-> ->]].
    assert (Kc : lv s1c kn (V64 (wrap I64 (Kb - Z.of_nat j)))) by (eapply lv_frame; [exact (proj1 Gr1c) | lia | exact Hk']).
    exists bc. split; [reflexivity |]. split; [exact Kc |].
    (* the state after the condition *)
    assert (Sl1c : lslice (s_locals s1c) ks (nflat ta) = lslice (s_locals s') ks (nflat ta))
      by (apply (lslice_frame (length (c_locals c4))); [exact (proj1 Gr1c) | lia]).
    assert (Gl1c : gloc (mem_bytes (s_mem s1c)) hp1c (s_locals s1c) ta ks acc)
      by (eapply gloc_after; [exact Gls | exact (proj1 Gr1c) | lia | exact (proj2 (proj2 (proj2 Gr1c)))]).
    assert (Lp1c : lprov hp W0 sz off ta (mem_bytes (s_mem s1c)) hp1c (lslice (s_locals s1c) ks (nflat ta)) acc).
    { rewrite Sl1c. subst ta. eapply lprov_mono; [exact Ei | exact Eo | exact Gls | exact (proj2 (proj2 (proj2 Gr1c))) | exact Lp]. }
    destruct bc.
    + assert (Hib : minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1c s1c)
        by (eapply minv_after; [exact Hic | exact L45 | exact T1c | exact Gr1c]).
      apply wp_app. eapply wp_mono; [| apply GirWasmCarriedStep.wp_record_run; apply (proj2 Sb M F' G (acc :: rho) s1c [] hp1c cE He Hib)].
      intros s2b st2 [Rn2 [T2b [hp2b [Gr2b [vb [wsb [Evb [-> Rb]]]]]]]].
      rewrite app_nil_r in Rn2.
      assert (Grb : grown n0 hp s hp2b s2b)
        by (apply (grown_trans n0 (length (c_locals c5)) _ _ _ _ _ _ ltac:(lia)
                 (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) Gr2b)).
      (* the round's record: the field kept or born *)
      assert (Lpb : lprov hp W0 sz off ta (mem_bytes (s_mem s2b)) hp2b wsb vb).
      { destruct (HB M F' cE G rho s1c hp1c acc s2b wsb hp2b vb He Hib Rn2 (proj1 (proj2 (proj2 Gr2b))) Evb Rb)
          as [Keep | Born].
        - destruct Lp1c as [Eq | (Lo & Hbb & Fs)].
          + left. rewrite Keep. exact Eq.
          + (* born before: the round keeps the record fsR against it *)
            right. rewrite Keep.
            set (a := rlo (fwords (mem_bytes (s_mem s1c)) (lslice (s_locals s1c) ks (nflat ta)) off)) in *.
            set (b := rhi sz (fwords (mem_bytes (s_mem s1c)) (lslice (s_locals s1c) ks (nflat ta)) off)) in *.
            assert (Fr0 : frame n0 (s_locals s) (s_locals s1c)).
            { eapply (frame_trans _ (length (c_locals c4))); [lia | exact (proj1 Grs) |].
              exact (proj1 Gr1c). }
            assert (Mo0 : mono (mem_bytes (s_mem s)) (mem_bytes (s_mem s1c)) hp hp1c)
              by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Grs))) | exact (proj2 (proj2 (proj2 Gr1c)))]).
            destruct (EnvAt a b s1c hp1c Lo Fr0 Mo0) as [EG ER].
            pose proof (cl_wp_run _ _ _ _ _ _ _ _ (SbR M F' G (acc :: rho) s1c [] hp1c cE a b He Hib Hbb
              ltac:(intros y Hy1 Hy2; left; lia) EG (@Forall2_cons _ _ (fun e v => fsR a b (mem_bytes (s_mem s1c)) hp1c (fst e) (lslice (s_locals s1c) (snd e) (nflat (fst e))) v) (ta, ks) acc _ _ Fs ER)) Rn2) as Post.
            split; [exact Lo |]. split; [destruct Gr2b as (_ & _ & _ & [_ L2]); lia |].
            apply (fsR_sub _ _ _ _ _ _ _ _ Su3).
            exact (Post hp2b vb wsb Gr2b ltac:(rewrite app_nil_r; reflexivity) Evb Rb).
        - right. destruct Born as (Lo & Hi2 & Fs).
          split; [destruct Grs as (_ & _ & _ & [_ L1]); destruct Gr1c as (_ & _ & _ & [_ L2]); lia |].
          split; [exact Hi2 | exact (fsR_sub _ _ _ _ _ _ _ _ Su3 Fs)]. }
      apply (rflat_sub _ _ _ _ _ _ Su3) in Rb.
      rewrite Eks'. apply (wp_store_acc' M _ c4 cE _ ta [] wsb vb s2b [] hp2b _ T2b He4 Lks Rb).
      rewrite <- Eks'. intros ls4 T4 O4 G4 S4. cbv beta.
      assert (K4 : lv (with_locals s2b ls4) kn (V64 (wrap I64 (Kb - Z.of_nat j)))).
      { unfold lv. cbn [s_locals with_locals]. rewrite O4 by lia. eapply lv_frame; [exact (proj1 Gr2b) | lia | exact Kc]. }
      split; [exact K4 |].
      exists vb, hp2b. split.
      { rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia. cbn [while_go]. rewrite Evc, Evb. reflexivity. }
      split; [apply (typeof_setl' _ _ _ _ _ K4); [reflexivity | cbn [s_locals with_locals]; rewrite T4; exact T2b] |].
      assert (Sset : lslice (s_locals (setl (with_locals s2b ls4) kn (V64 (wrap I64 (Kb - Z.of_nat (S j)))))) ks (nflat ta) = wsb).
      { rewrite <- S4. unfold setl. cbn [s_locals with_locals]. apply lslice_ext. intros i0 Hi0.
        apply nth_error_lset1_other; [eapply (lv_length (with_locals s2b ls4)); exact K4 | lia]. }
      split.
      * eapply grown_then_setl; [| lia | exact K4].
        apply grown_then_locals; [exact Grb | intros i0 Hi0; apply O4; lia].
      * split.
        -- apply (gloc_frame _ _ ls4); [exact G4 |]. intros i0 Hi0. unfold setl. cbn [s_locals with_locals].
           apply nth_error_lset1_other; [eapply (lv_length (with_locals s2b ls4)); exact K4 | lia].
        -- rewrite Sset. cbn [s_mem setl with_locals]. exact Lpb.
    + exists acc, hp1c. split; [exact Ew |]. split; [exact Evc |]. split; [exact T1c |].
      split; [exact (grown_trans n0 (length (c_locals c4)) _ _ _ _ _ _ ltac:(lia) Grs Gr1c) |].
      split; [exact Gl1c | exact Lp1c].
  - (* before the first round *)
    exists v0, hp1. split; [rewrite Nat.sub_0_r; reflexivity |].
    split; [cbn [s_locals with_locals]; rewrite T3; exact T1' |].
    split; [apply grown_then_locals; [exact Gr1' | intros i0 Hi0; apply O3; lia] |].
    split; [exact G3 |].
    cbn [s_locals s_mem with_locals]. rewrite S3. left.
    unfold W0. subst ta. eapply fwords_mono; [exact Ei | exact Eo | | exact (proj2 (proj2 (proj2 Gr1')))].
    exact (rflat_sub _ _ _ _ _ _ Su2 R0).
  - unfold lv. cbn [s_locals with_locals]. rewrite O3 by lia. exact K1.
  - (* the condition false at round [j] *)
    intros j sf Hj [acc [hpf [Ew [Ec [Tf [Grf [Gf Lpf]]]]]]].
    rewrite <- (app_nil_r (get_vars ks (nflat ta))). apply wp_get_vars.
    { rewrite <- (length_map typeof (s_locals sf)), Tf. pose proof (ext_length _ _ He4). lia. }
    apply wp_nil. exists hpf, acc, (lslice (s_locals sf) ks (nflat ta)).
    split; [reflexivity |]. split; [exact Grf |].
    split.
    { rewrite geval_while, En. change (geval G rho (XGlob g0)) with (nth_error G g0). rewrite Ev0. fold N. rewrite <- Ew. replace (N - j)%nat with (S (N - S j)) by lia.
      cbn [while_go]. rewrite Ec. reflexivity. }
    split; [exact Gf | exact Lpf].
Qed.

Timeout 300 Print Assumptions while_birth.

Theorem proj_var_run : forall L db Gs Rs n i g ts kg c te code c' M F cE G rho s st hp sf stf,
  nth_error Rs g = Some (YT ts, kg) ->
  cexp L db Gs Rs (XProj n i (XVar g)) c = Some (YA te, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists prec off, lslice (s_locals s) kg 1 = [V32 prec] /\ nth_error ts i = Some (YA te) /\
    nth_error (offsets 0 ts) i = Some off /\ s_mem sf = s_mem s /\
    stf = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + off) 4);
               V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + (off + 4)) 4)] ++ st.
Proof.
  intros L db Gs Rs n i g ts kg c te code c' M F cE G rho s st hp sf stf Eg Comp Ext Inv Run.
  cbn [cexp] in Comp. rewrite Eg in Comp. cbn [obind] in Comp.
  destruct (Nat.eqb (length ts) n) eqn:Ln; [| discriminate].
  destruct (nth_error ts i) as [ti|] eqn:Ei; [| discriminate].
  destruct (nth_error (offsets 0 ts) i) as [off|] eqn:Eo; [| discriminate].
  unfold fresh_vt in Comp. cbn [obind] in Comp. injection Comp as -> <- <-.
  pose proof Inv as (_ & Ty & Ar & _ & Env & EnvR & BG0 & BG).
  destruct (menv_nth _ _ _ _ _ _ _ EnvR Eg) as (vg & Evg & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
  change (nflat (YT ts)) with 1%nat in Rg.
  destruct (lslice (s_locals s) kg 1) as [|[prec|prec] [|]] eqn:Sl; destruct vg; cbn [rflat] in Rg; try contradiction.
  destruct Rg as [Pp Fl].
  destruct (flds_nth _ _ _ _ _ _ _ _ Fl Ei Eo) as (x & Ex & Rx).
  assert (Ib : Z.to_N prec + off + 8 <= hp)
    by (destruct x; cbn [rmem] in Rx; try contradiction; destruct Rx as [Ib _]; unfold inb in Ib; exact Ib).
  pose proof (arena_facts _ _ _ Ar) as (Hm & _ & _).
  exists prec, off. split; [reflexivity |]. split; [reflexivity |]. split; [first [reflexivity | exact Eo] |].
  assert (Kg : (kg + 1 <= length (s_locals s))%nat).
  { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
    change (nflat (YT ts)) with 1%nat in B0.
    destruct Ext as [[extra Ex'] _]. cbn [c_locals] in Ex'.
    rewrite <- (length_map typeof (s_locals s)), Ty, Ex', !length_app. cbn [List.length]. lia. }
  set (kp := length (c_locals c)).
  assert (Tk : nth_error (map typeof (s_locals s)) kp = Some I32).
  { rewrite Ty. destruct Ext as [[extra Ex'] _]. cbn [c_locals] in Ex'. rewrite Ex'. unfold kp.
    rewrite <- app_assoc, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  rewrite nth_error_map in Tk. destruct (nth_error (s_locals s) kp) as [w0|] eqn:E0; [| discriminate].
  injection Tk as T0.
  assert (Kl : (kp < length (s_locals s))%nat) by (apply nth_error_Some; congruence).
  assert (W : wp M (exec F M) (get_vars kg (nflat (YT ts)) ++ [ILocalSet kp] ++ load_at kp off (YA te)) s st
    (fun s0 st0 => s_mem s0 = s_mem s /\
       st0 = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + off) 4);
                  V32 (ld (mem_bytes (s_mem s)) (Z.to_N prec + (off + 4)) 4)] ++ st)).
  { apply wp_get_vars; [exact Kg |]. change (nflat (YT ts)) with 1%nat. rewrite Sl. cbn [rev app load_at].
    apply wp_lset with (w := w0); [exact E0 | rewrite T0; reflexivity |].
    apply wp_lget with (w := V32 prec); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    apply wp_lget with (w := V32 prec); [cbn [with_locals s_locals]; apply nth_error_lset1_same; exact Kl |].
    apply wp_load32; [exact Pp | cbn [with_locals s_mem]; lia |].
    apply wp_nil. cbn [with_locals s_mem]. split; reflexivity. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run) as [Ms Out]. split; [exact Ms | exact Out].
Qed.


(** ** A round's tuple ([GirGen.round_tup] after its news' lets): a table's field *)

(** A round's table component: the table before merged with the round's news. *)
Definition round_comp (ts : list ty) (g r : nat) : ge :=
  XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob g]; XVar r]].

Lemma round_comp_tsf : forall ts g r, tsf [g] (round_comp ts g r).
Proof.
  intros ts g r. unfold round_comp. apply tsf_arr.
  change (PMergeRows ts) with (mv_prim false ts). apply vsf_merge; [apply vsf_tolist | reflexivity].
Qed.

Theorem lets_round : forall ds es1 ts g r es2 db Gs Rs c t code c' M F cE G rho s st hp sf stf a kg tst off,
  forallb okA ds = true -> forallb okA (es1 ++ es2) = true ->
  nth_error Gs g = Some (YA (YT a), kg) -> forallb WasmRows.flat_col a = true ->
  cexp proved_lib_st db Gs Rs (lets ds (XTup (es1 ++ round_comp ts g r :: es2))) c = Some (t, code, c') ->
  ext c' cE -> minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  t = YT tst -> Forall (fun t => fb_indep t = true) tst -> nth_error (offsets 0 tst) (length es1) = Some off ->
  forall hpf ws v, arena (s_globals sf) (s_mem sf) hpf -> stf = rev ws ++ st ->
    geval G rho (lets ds (XTup (es1 ++ round_comp ts g r :: es2))) = Some v ->
    fwords (mem_bytes (s_mem sf)) ws off = lslice (s_locals s) kg 2 \/
    born_in (rlo (fwords (mem_bytes (s_mem sf)) ws off)) (rhi (msize (YT a)) (fwords (mem_bytes (s_mem sf)) ws off))
      hp hpf (mem_bytes (s_mem sf)) t ws v /\
    (forall d td off', (d < length es1)%nat -> nth_error tst d = Some (YA td) -> nth_error (offsets 0 tst) d = Some off' ->
       rhi (msize td) (fwords (mem_bytes (s_mem sf)) ws off') <= rlo (fwords (mem_bytes (s_mem sf)) ws off)).
Proof.
  induction ds as [|d ds IH]; intros es1 ts g r es2 db Gs Rs c t code c' M F cE G rho s st hp sf stf a kg tst off
    Gd Ges Eg Fl Comp Ext Inv Run Et Fb Eoff hpf ws v Arf Stf Ev; subst t.
  - (* the tuple *)
    cbn [lets] in Comp, Ev.
    assert (Good : forallb okA (es1 ++ round_comp ts g r :: es2) = true).
    { rewrite forallb_app in Ges |- *. apply andb_true_iff in Ges as [G1 G2]. rewrite G1. cbn [forallb].
      rewrite G2. reflexivity. }
    destruct (tup_birth_f proved_lib_st proved_lib_st_ok proved_lib_st_okR es1 _ es2 db Gs Rs c tst code c' M F cE G rho s st hp sf stf
      Good Comp Ext Inv Run Fb)
      as (c1 & te & ce & c2 & s1 & st1 & h1 & s2 & h2 & we & ve & Ee & X2 & Inv1 & Gr1 & R2 & Gr2 & Eve & Rve & Ete & Fw & Pfx & Birth).
    assert (TyA : gtypedA Gs a [g]) by (intros g' [<- | []]; exists kg; exact Eg).
    destruct (tsf_ty_A _ _ _ (round_comp_tsf ts g r) _ _ _ _ _ _ _ Fl TyA Ee) as [-> | ->].
    { exfalso. exact (rflat_bot _ _ _ _ Rve). }
    pose proof (Fw (YT a) off eq_refl Eoff hpf ws Arf Stf) as Fws. rewrite Fws. clear Fws.
    destruct (tsf_prov db [g] _ (round_comp_tsf ts g r) Gs Rs c1 a (YA (YT a)) ce c2 M F cE G rho s1 st1 h1 s2
      (rev we ++ st1) Fl (gtypedA_gtyped _ _ _ TyA) Ee X2 Inv1 R2) as (hp' & v' & ws' & Gr' & St' & Ev' & Rv' & TP).
    apply GirWasmFootSim.rev_app_inj in St'. subst ws'.
    rewrite Eve in Ev'. injection Ev' as <-.
    assert (Eh : hp' = h2) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr'))) | exact (proj1 (proj2 (proj2 Gr2)))]).
    subst hp'.
    cbn [tprov] in TP.
    destruct TP as [Bv | (g' & [<- | []] & [(t' & k' & Eg' & Ew) | (te' & k' & p & Eg' & Ep & Ew)])].
    + (* born in the round *)
      right. destruct (rflat_YA _ _ _ _ _ Rve) as (x & y & l & Ewe & _). subst we.
      pose proof (born_in_vector _ _ _ _ _ _ _ Fl Bv Rve) as Bn.
      pose proof Inv1 as (_ & _ & _ & [DB _] & _).
      destruct Bn as (Lo & Hi & Fs).
      destruct (Birth (Z.to_N x) (Z.to_N x + msize (YT a) * Z.to_N y)
        ltac:(intros z Hz1 Hz2; left; lia) (conj Lo (conj Hi Fs)) hpf ws v Arf Stf Ev) as [Bb FsR].
      split.
      { cbn [rlo rhi]. split; [destruct Gr1 as (_ & _ & _ & [_ L1]); lia |]. split; [exact Bb | exact FsR]. }
      intros d td off' Ld Etd Eo'. pose proof (Pfx d td off' Ld Etd Eo' hpf ws Arf Stf) as Bd.
      cbn [rlo]. lia.
    + (* the table before *)
      left. rewrite Eg in Eg'. injection Eg' as <- <-. change (nflat (YA (YT a))) with 2%nat in Ew.
      rewrite Ew. pose proof Inv as (_ & _ & _ & _ & _ & _ & BG & _).
      unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
      exact (lslice_frame _ _ _ _ _ (proj1 Gr1) B0).
    + rewrite Eg in Eg'. discriminate Eg'.
  - (* a news' let *)
    cbn [lets] in Comp, Ev. cbn [forallb] in Gd. apply andb_true_iff in Gd as [Gd1 Gd2].
    assert (Gb : okA (lets ds (XTup (es1 ++ round_comp ts g r :: es2))) = true).
    { apply lets_okA; [exact Gd2 |]. cbn [okA]. rewrite forallb_app in Ges |- *.
      apply andb_true_iff in Ges as [G1 G2]. rewrite G1. cbn [forallb]. rewrite G2. reflexivity. }
    destruct (let_body_run proved_lib_st proved_lib_st_ok db Gs Rs d _ c _ code c' M F cE G rho s st hp sf stf
      Gd1 Gb Comp Ext Inv Run) as (ta & k & c2 & cb & va & hb & sb & Eb & Invb & Grb & Rb & Eva).
    cbn [geval] in Ev. rewrite Eva in Ev.
    destruct (IH es1 ts g r es2 db Gs ((ta, k) :: Rs) c2 (YT tst) cb c' M F cE G (va :: rho) sb st hb sf stf a kg tst off
      Gd2 Ges Eg Fl Eb Ext Invb Rb eq_refl Fb Eoff hpf ws v Arf Stf Ev) as [Keep | Born].
    + left. rewrite Keep. pose proof Inv as (_ & _ & _ & _ & _ & _ & BG & _).
      unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
      exact (lslice_frame _ _ _ _ _ (proj1 Grb) B0).
    + right. destruct Born as ((Lo & Hi & Fs) & Pre).
      split; [| exact Pre]. split; [destruct Grb as (_ & _ & _ & [_ L1]); lia |]. split; assumption.
Qed.

Timeout 300 Print Assumptions lets_round.

(** ** A loop body's state fields as globals ([GirProof.xglets]) *)

Lemma proj_var_inv : forall L db Gs Rs n i r c t code c' tsa k, nth_error Rs r = Some (YT tsa, k) ->
  cexp L db Gs Rs (XProj n i (XVar r)) c = Some (t, code, c') -> nth_error tsa i = Some t.
Proof.
  intros L db Gs Rs n i r c t code c' tsa k Er H. cbn [cexp] in H. rewrite Er in H. cbn [obind] in H.
  destruct (Nat.eqb (length tsa) n); [| discriminate].
  destruct (nth_error tsa i) as [ti|] eqn:Ei; [| discriminate]. cbn [obind] in H.
  destruct (nth_error (offsets 0 tsa) i); [| discriminate]. cbn [obind] in H.
  unfold fresh_vt in H. injection H as <- _ _. reflexivity.
Qed.

Theorem xglets_run : forall n i b db Gs Rs c t code c' M F cE G rho s st hp sf stf tsa ks0,
  (i <= n)%nat -> okA b = true ->
  nth_error Rs 0 = Some (YT tsa, ks0) ->
  cexp proved_lib_st db Gs Rs (xglets n i b) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists Gs' c2 cb G' sb hb,
    cexp proved_lib_st db Gs' Rs b c2 = Some (t, cb, c') /\
    minv proved_lib_st db M cE Gs' Rs G' rho (length (c_locals c2)) hb sb /\
    grown (length (c_locals c)) hp s hb sb /\ (length (c_locals c) <= length (c_locals c2))%nat /\
    seq (step M (exec F M)) cb sb st = ONormal sf stf /\
    List.length Gs' = (List.length Gs + i)%nat /\ (exists more, Gs' = Gs ++ more) /\
    geval G rho (xglets n i b) = geval G' rho b /\
    (forall m te off, (m < i)%nat -> nth_error tsa (n - i + 1 + m) = Some (YA te) ->
       nth_error (offsets 0 tsa) (n - i + 1 + m) = Some off ->
       exists km, nth_error Gs' (List.length Gs + m) = Some (YA te, km) /\
         lslice (s_locals sb) km 2 = fwords (mem_bytes (s_mem s)) (lslice (s_locals s) ks0 1) off).
Proof.
  intros n i. induction i as [|i IH]; intros b db Gs Rs c t code c' M F cE G rho s st hp sf stf tsa ks0 Li Gb E0 Comp Ext Inv Run.
  - cbn [xglets] in Comp |- *. exists Gs, c, code, G, s, hp.
    split; [exact Comp |]. split; [exact Inv |]. split; [apply grown_refl; exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv) |].
    split; [lia |].
    split; [exact Run |]. split; [lia |]. split; [exists []; rewrite app_nil_r; reflexivity |].
    split; [reflexivity | intros m te off Hm; lia].
  - cbn [xglets] in Comp |- *.
    assert (Ga : okA (XProj (S n) (n - i) (XVar 0)) = true) by reflexivity.
    assert (Gb' : okA (xglets n i b) = true) by exact (xglets_okA n i b Gb).
    destruct (glet_body_run proved_lib_st proved_lib_st_ok db Gs Rs _ _ c t code c' M F cE G rho s st hp sf stf
      Ga Gb' Comp Ext Inv Run)
      as (ta & k & c1 & ca & c2 & cb & va & wsa & s1 & hb & sb & Ea & X1 & Ra & Eb & Invb & Grb & Rb & Eva & Slot & Msb & Lk & Lc2).
    destruct (IH b db (Gs ++ [(ta, k)]) Rs c2 t cb c' M F cE (G ++ [va]) rho sb st hb sf stf tsa ks0
      ltac:(lia) Gb E0 Eb Ext Invb Rb)
      as (Gs' & c3 & cb' & G' & sb' & hb' & Eb' & Inv' & Gr' & L23 & Rb' & LGs' & [more Emore] & Ev' & Flds).
    exists Gs', c3, cb', G', sb', hb'.
    split; [exact Eb' |]. split; [exact Inv' |].
    split; [eapply grown_trans; [| exact Grb | exact Gr']; lia |].
    split; [lia |]. split; [exact Rb' |].
    split; [rewrite LGs', length_app; cbn [List.length]; lia |].
    split; [exists ((ta, k) :: more); rewrite Emore, <- app_assoc; reflexivity |].
    split; [rewrite geval_glet, Eva; exact Ev' |].
    pose proof Inv as (_ & _ & _ & _ & _ & EnvR & _ & BR).
    destruct (menv_nth _ _ _ _ _ _ _ EnvR E0) as (acc & _ & Racc). unfold gloc in Racc. cbn [fst snd] in Racc.
    change (nflat (YT tsa)) with 1%nat in Racc.
    assert (Kr : (ks0 + 1 <= length (c_locals c))%nat).
    { unfold mbound in BR. rewrite Forall_forall in BR. exact (BR _ (nth_error_In _ _ E0)). }
    assert (Ssb : lslice (s_locals sb) ks0 1 = lslice (s_locals s) ks0 1)
      by exact (lslice_frame _ _ _ _ _ (proj1 Grb) Kr).
    intros m te off Hm Ete Eoff.
    destruct m as [|m].
    + (* the first: this projection *)
      replace (n - S i + 1 + 0)%nat with (n - i)%nat in Ete, Eoff by lia.
      pose proof (proj_var_inv _ _ _ _ _ _ _ _ _ _ _ _ _ E0 Ea) as Eta. rewrite Ete in Eta. injection Eta as <-.
      destruct (proj_var_run proved_lib_st db Gs Rs (S n) (n - i) 0 tsa ks0 c te ca c1 M F cE G rho s st hp s1
        (rev wsa ++ st) E0 Ea X1 Inv Ra) as (prec & off' & Sp & _ & Eoff' & _ & Ew).
      rewrite Eoff in Eoff'. injection Eoff' as <-.
      apply GirWasmFootSim.rev_app_inj in Ew. rewrite Ew in Slot. clear Ew.
      exists k. split.
      * rewrite Emore, <- app_assoc, Nat.add_0_r, nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * change (nflat (YA te)) with 2%nat in Slot, Lc2.
        rewrite (lslice_frame (length (c_locals c2)) (s_locals sb) (s_locals sb') k 2 (proj1 Gr') ltac:(lia)), Slot, Sp. cbn [fwords].
        rewrite N.add_assoc. reflexivity.
    + (* the later ones *)
      replace (n - S i + 1 + S m)%nat with (n - i + 1 + m)%nat in Ete, Eoff by lia.
      destruct (Flds m te off ltac:(lia) Ete Eoff) as (km & Ekm & Skm).
      exists km. split.
      * rewrite length_app in Ekm. cbn [List.length] in Ekm. replace (List.length Gs + S m)%nat with (List.length Gs + 1 + m)%nat by lia.
        exact Ekm.
      * rewrite Skm, Ssb. eapply fwords_mono; [exact Ete | exact Eoff | | exact (proj2 (proj2 (proj2 Grb)))].
        exact Racc.
Qed.

Timeout 300 Print Assumptions xglets_run.

(** ** A round's tuple: its fields' types and the table component *)

Definition ybya (t : gty) : Prop := t = YB \/ exists x, t = YA x.

Lemma join_ybya : forall x y, ybya x -> join x y = Some y -> ybya y /\ msize x = msize y /\ galign x = galign y.
Proof.
  intros x y [-> | [x' ->]] J; destruct y; cbn [join] in J; try discriminate;
    try (injection J as E; discriminate E).
  - split; [left; reflexivity | auto].
  - destruct (join x' y) as [z|] eqn:Jz; cbn [option_map] in J; [| discriminate].
    split; [right; eauto | auto].
Qed.

Lemma offsets_size : forall xs ys off, Forall2 (fun x y => msize x = msize y /\ galign x = galign y) xs ys ->
  offsets off xs = offsets off ys.
Proof.
  intros xs ys off H. revert off. induction H as [|x y xs ys [Ms Ga] H IH]; intros off; [reflexivity |].
  cbn [offsets]. rewrite Ms, Ga. f_equal. apply IH.
Qed.

(** A record whose fields are booleans or arrays, below another: the same offsets. *)
Lemma sub_offsets : forall xs ys, Forall ybya xs -> join_list join xs ys = Some ys -> offsets 0 xs = offsets 0 ys.
Proof.
  intros xs ys Fx J. apply offsets_size.
  revert ys J. induction Fx as [|x xs Hx Fx IH]; intros [|y ys] J; cbn [join_list] in J; try discriminate;
    [constructor |].
  destruct (join x y) as [z|] eqn:Jxy; [| discriminate].
  destruct (join_list join xs ys) as [zs|] eqn:J'; [| discriminate]. injection J as <- <-.
  destruct (join_ybya _ _ Hx Jxy) as (_ & M1 & G1).
  constructor; [auto | exact (IH _ J')].
Qed.

Lemma ybya_join_r : forall x y, ybya x -> join x y = Some y -> ybya y.
Proof. intros x y H J. exact (proj1 (join_ybya _ _ H J)). Qed.

Definition ybb (t : gty) : Prop := t = YBot \/ ybya t.

Lemma parr_type : forall db Gs Rs e c t code c', cexp proved_lib_st db Gs Rs (XPrim PArr [e]) c = Some (t, code, c') -> ybb t.
Proof.
  intros db Gs Rs e c t code c' H.
  rewrite cexp_prim_gen in H by (intros a0 b0 [E _]; discriminate E).
  cbn [cexps] in H.
  destruct (cexp proved_lib_st db Gs Rs e c) as [[[te ce] ci]|]; [| discriminate].
  cbn beta iota in H. unfold cprim, cprim0 in H. cbn [reads_tables andb] in H.
  destruct (existsb (gty_eqb YBot) [te]); [injection H as <- _ _; left; reflexivity |].
  unfold lib_call in H. destruct (pl_inst proved_lib_st PArr [te]) as [[rt f]|] eqn:I; [| discriminate].
  injection H as <- _ _. right. right.
  change (proved_inst_st PArr [te] = Some (rt, f)) in I. unfold proved_inst_st in I.
  destruct (proved_inst PArr [te]) as [[r0 f0]|] eqn:E0.
  - injection I as <- _. unfold proved_inst in E0.
    destruct te; try discriminate.
    + destruct (arr_list_ready te); [| discriminate]. injection E0 as <- _. eauto.
    + injection E0 as <- _. eauto.
  - unfold st_inst in I. destruct te; try discriminate.
    destruct te; try (destruct (arr_ptr_ready _); [injection I as <- _; eauto | discriminate]).
    injection I as <- _. eauto.
Qed.

Lemma any_new_type : forall k j db Gs Rs c t code c', cexp proved_lib_st db Gs Rs (any_new k j) c = Some (t, code, c') ->
  t = YB \/ t = YBot.
Proof.
  intros k j. induction j as [|j IH]; intros db Gs Rs c t code c' H.
  - cbn [any_new cexp cconst] in H. injection H as <- _ _. left; reflexivity.
  - cbn [any_new] in H. cbn [cexp] in H.
    destruct (nth_error Rs (k - S j)) as [[tl kl]|]; cbn [obind] in H; [| discriminate]. set (c1 := c) in H.
    destruct tl as [| | | | | | |te|te|te|te|tys]; try discriminate.
    + injection H as <- _ _. right; reflexivity.
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh te c2) as [kh c3]. destruct (fresh_vt I32 c3) as [kt c4].
      destruct (cexp proved_lib_st db Gs Rs (any_new k j) c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
      cbn [cexp cconst] in H.
      destruct (jc t1 YB) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 _) as [kk c7]. injection H as <- _ _.
      destruct (IH _ _ _ _ _ _ _ En) as [-> | ->]; cbn [jc join] in J; injection J as <-; auto.
    + destruct (fresh_vt I32 c1) as [kp c2]. destruct (fresh_vt I32 c2) as [kn c3].
      destruct (fresh te c3) as [kh c4]. destruct (fresh (YV te) c4) as [kt c5].
      destruct (cexp proved_lib_st db Gs Rs (any_new k j) c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
      cbn [cexp cconst] in H.
      destruct (jc t1 YB) as [t0|] eqn:J; [| discriminate].
      destruct (fresh t0 _) as [kk c8]. injection H as <- _ _.
      destruct (IH _ _ _ _ _ _ _ En) as [-> | ->]; cbn [jc join] in J; injection J as <-; auto.
Qed.

Lemma cexps_forall : forall (P : gty -> Prop) L db Gs Rs es c ts codes c',
  (forall e c t code c', In e es -> cexp L db Gs Rs e c = Some (t, code, c') -> P t) ->
  cexps L db Gs Rs es c = Some (ts, codes, c') -> Forall P ts.
Proof.
  intros P L db Gs Rs es. induction es as [|e es IH]; intros c ts codes c' H E; cbn [cexps] in E.
  - injection E as <- _ _. constructor.
  - destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:E1; [| discriminate].
    destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:E2; [| discriminate].
    injection E as <- _ _. constructor; [exact (H e c t code c1 (or_introl eq_refl) E1) |].
    apply (IH c1 ts' codes' c2); [intros e0 c0 t0 code0 c0' Hin E0; exact (H e0 c0 t0 code0 c0' (or_intror Hin) E0) | exact E2].
Qed.

Lemma round_tup_types : forall k tss tabs db Gs Rs c ts code c',
  cexp proved_lib_st db Gs Rs (round_tup k tss tabs) c = Some (YT ts, code, c') -> Forall ybb ts.
Proof.
  intros k tss tabs db Gs Rs c ts code c' H. unfold round_tup in H.
  destruct (cexp_tup_types _ _ _ _ _ _ _ _ _ H) as (ts' & codes & c1 & Es & Et). injection Et as <-.
  refine (cexps_forall ybb _ _ _ _ _ _ _ _ _ _ Es).
  intros e c0 t0 code0 c0' Hin E0. destruct Hin as [<- | Hin].
  - destruct (any_new_type _ _ _ _ _ _ _ _ _ E0) as [-> | ->]; [right; left; reflexivity | left; reflexivity].
  - apply in_app_iff in Hin as [Hin | Hin]; apply in_map_iff in Hin as [x [<- _]]; exact (parr_type _ _ _ _ _ _ _ _ E0).
Qed.

(** A round's table component, at its place in the round's tuple. *)
Lemma round_tup_split : forall k tss tabs j tab ts, List.length tabs = k -> List.length tss = k ->
  nth_error tabs j = Some tab -> nth_error tss j = Some ts ->
  exists es1 es2, round_tup k tss tabs = XTup (es1 ++ round_comp ts tab (k - S j) :: es2) /\ List.length es1 = S j.
Proof.
  intros k tss tabs j tab ts Lt Ls Et Es.
  assert (Jk : (j < k)%nat) by (apply nth_error_Some_length' in Et; lia).
  set (f := fun jt : nat * (nat * list ty) => XPrim PArr [XPrim (PMergeRows (snd (snd jt)))
               [XPrim PToList [XGlob (fst (snd jt))]; XVar (k - S (fst jt))]]).
  assert (En : nth_error (map f (combine (List.seq 0%nat k) (combine tabs tss))) j = Some (round_comp ts tab (k - S j))).
  { rewrite nth_error_map. rewrite (nth_error_combine' (List.seq 0%nat k) (combine tabs tss) j j (tab, ts)).
    - reflexivity.
    - apply nth_error_seq'. exact Jk.
    - exact (nth_error_combine' _ _ _ _ _ Et Es). }
  destruct (nth_error_split _ j En) as (l1 & l2 & El & L1).
  exists (any_new k k :: l1), (l2 ++ map (fun j0 => XPrim PArr [XVar (k - S j0)]) (List.seq 0%nat k)).
  split; [| cbn; lia].
  unfold round_tup. fold f. rewrite El. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

(** The type of [lets ds b]: [b]'s, in the lets' locals. *)
Lemma lets_type : forall L db ds Gs Rs b c t code c', cexp L db Gs Rs (lets ds b) c = Some (t, code, c') ->
  exists Rs' c1 cb, cexp L db Gs (Rs' ++ Rs) b c1 = Some (t, cb, c').
Proof.
  intros L db ds. induction ds as [|d ds IH]; intros Gs Rs b c t code c' H.
  - exists [], c, code. exact H.
  - cbn [lets cexp] in H.
    destruct (cexp L db Gs Rs d c) as [[[ta ca] c1]|]; [| discriminate].
    unfold fresh in H. cbn [fst snd] in H.
    destruct (cexp L db Gs ((ta, length (c_locals c1)) :: Rs) (lets ds b)
      (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E; [| discriminate].
    injection H as <- _ <-.
    destruct (IH _ _ _ _ _ _ _ E) as (Rs' & c4 & cb' & Eb).
    exists (Rs' ++ [(ta, length (c_locals c1))]), c4, cb'. rewrite <- app_assoc. exact Eb.
Qed.



Timeout 300 Print Assumptions round_tup_types.
Timeout 300 Print Assumptions round_tup_split.

(** ** A recursive stratum's round, in the loop *)

Lemma xglets_okA_inv : forall n i b, okA (xglets n i b) = true -> okA b = true.
Proof. intros n i. induction i as [|i IH]; intros b H; [exact H |]. cbn [xglets okA] in H. exact (IH b H). Qed.

Lemma lets_okA_inv : forall ds b, okA (lets ds b) = true -> forallb okA ds = true /\ okA b = true.
Proof.
  induction ds as [|d ds IH]; intros b H; [split; [reflexivity | exact H] |].
  cbn [lets okA] in H. apply andb_true_iff in H as [Hd H]. destruct (IH b H) as [H1 H2].
  split; [cbn [forallb]; rewrite Hd, H1; reflexivity | exact H2].
Qed.

Lemma ybb_ybya : forall t, ybb t -> t <> YBot -> ybya t.
Proof. intros t [-> | H] N; [contradiction | exact H]. Qed.

Lemma ybya_fb : forall t, ybya t -> fb_indep t = true.
Proof. intros t [-> | [x ->]]; reflexivity. Qed.

(** The round in the loop's body: each table field kept from the state, or born in the round. *)
Theorem rec_body_step : forall k tss news j ts_j a db Gs Rs0 ta ks c tb cb c' M F cE G acc rho s1 hp1 s2 wb hp2 vb tsa off,
  (j < k)%nat -> List.length tss = k -> nth_error tss j = Some ts_j ->
  forallb WasmRows.flat_col a = true ->
  ta = YT tsa -> nth_error tsa (S j) = Some (YA (YT a)) -> nth_error (offsets 0 tsa) (S j) = Some off ->
  sub tb ta = true ->
  okA (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) = true ->
  cexp proved_lib_st db Gs ((ta, ks) :: Rs0)
    (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) c = Some (tb, cb, c') ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs ((ta, ks) :: Rs0) G (acc :: rho) (length (c_locals c)) hp1 s1 ->
  seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
  arena (s_globals s2) (s_mem s2) hp2 ->
  geval G (acc :: rho) (xglets (k + k) (k + k) (lets news (round_tup k tss (List.seq (List.length Gs) k)))) = Some vb ->
  rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
  fwords (mem_bytes (s_mem s2)) wb off = fwords (mem_bytes (s_mem s1)) (lslice (s_locals s1) ks (nflat ta)) off \/
  born_in (rlo (fwords (mem_bytes (s_mem s2)) wb off)) (rhi (msize (YT a)) (fwords (mem_bytes (s_mem s2)) wb off))
    hp1 hp2 (mem_bytes (s_mem s2)) tb wb vb.
Proof.
  intros k tss news j ts_j a db Gs Rs0 ta ks c tb cb c' M F cE G acc rho s1 hp1 s2 wb hp2 vb tsa off
    Jk Ltss Etj Fl Eta Etsa Eoff Sub Gb Comp Ext Inv Run Ar2 Ev Rv.
  subst ta.
  pose proof (xglets_okA_inv _ _ _ Gb) as Gl. destruct (lets_okA_inv _ _ Gl) as [Gnews Gtup].
  destruct (xglets_run (k + k) (k + k) _ db Gs ((YT tsa, ks) :: Rs0) c tb cb c' M F cE G (acc :: rho) s1 [] hp1 s2
    (rev wb) tsa ks ltac:(lia) Gl eq_refl Comp Ext Inv Run)
    as (Gs' & c2 & cbb & G' & sb & hb & Eb & Invb & Grb & Lc & Rb & LGs' & [more Emore] & Evb & Flds).
  destruct (Flds j (YT a) off ltac:(lia) ltac:(replace (k + k - (k + k) + 1 + j)%nat with (S j) by lia; exact Etsa)
    ltac:(replace (k + k - (k + k) + 1 + j)%nat with (S j) by lia; exact Eoff)) as (km & Ekm & Skm).
  destruct (round_tup_split k tss (List.seq (List.length Gs) k) j (List.length Gs + j) ts_j
    ltac:(rewrite length_seq; reflexivity) Ltss ltac:(apply nth_error_seq'; exact Jk) Etj) as (es1 & es2 & Esplit & Les1).
  rewrite Esplit in Eb, Gtup, Evb.
  (* the round's tuple type: booleans and arrays *)
  assert (Etb : exists tst, tb = YT tst).
  { apply sub_join in Sub. destruct tb; cbn [join] in Sub; try discriminate; eauto.
    exfalso. exact (rflat_bot _ _ _ _ Rv). }
  destruct Etb as [tst ->].
  rewrite <- Esplit in Eb.
  destruct (lets_type _ _ _ _ _ _ _ _ _ _ Eb) as (Rs' & c4 & cb4 & Et4).
  pose proof (round_tup_types _ _ _ _ _ _ _ _ _ _ Et4) as Ty.
  pose proof (rflat_nobot_fields _ _ _ _ _ Rv) as Nb.
  assert (TyA : Forall ybya tst).
  { rewrite Forall_forall in Ty, Nb |- *. intros t Ht. exact (ybb_ybya t (Ty t Ht) (Nb t Ht)). }
  assert (Fb : Forall (fun t => fb_indep t = true) tst).
  { eapply Forall_impl; [| exact TyA]. intros t H. exact (ybya_fb t H). }
  assert (Eoffs : offsets 0 tst = offsets 0 tsa).
  { apply sub_join in Sub. cbn [join] in Sub.
    destruct (join_list join tst tsa) as [zs|] eqn:Jl; [| discriminate]. injection Sub as Ezs. subst zs.
    exact (sub_offsets _ _ TyA Jl). }
  rewrite Esplit in Eb.
  assert (Ges : forallb okA (es1 ++ es2) = true).
  { cbn [okA] in Gtup. rewrite forallb_app in Gtup |- *.
    apply andb_true_iff in Gtup as [G1 G2]. cbn [forallb] in G2. apply andb_true_iff in G2 as [_ G2].
    rewrite G1, G2. reflexivity. }
  assert (Ekm' : nth_error Gs' (List.length Gs + j) = Some (YA (YT a), km)) by exact Ekm.
  destruct (lets_round news es1 ts_j (List.length Gs + j) (k - S j) es2 db Gs' ((YT tsa, ks) :: Rs0) c2 (YT tst) cbb c'
    M F cE G' (acc :: rho) sb [] hb s2 (rev wb) a km tst off Gnews Ges Ekm' Fl Eb Ext Invb Rb eq_refl Fb
    ltac:(rewrite Eoffs, Les1; exact Eoff) hp2 wb vb Ar2 ltac:(rewrite app_nil_r; reflexivity)
    ltac:(rewrite <- Evb, <- Esplit; exact Ev)) as [Keep | Born].
  - left. rewrite Keep, Skm. reflexivity.
  - right. destruct Born as ((Lo & Hi & Fs) & _). split; [destruct Grb as (_ & _ & _ & [_ L1]); lia |]. split; assumption.
Qed.

Timeout 300 Print Assumptions rec_body_step.

(** [while_birth] from the loop's compile. *)
Theorem while_birth_c : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall db Gs Rs en g0 ec eb c ta code c' tsa i te off sz,
  okA en = true -> okA ec = true -> okA eb = true ->
  cexp L db Gs Rs (XWhile en (XGlob g0) ec eb) c = Some (ta, code, c') ->
  ta = YT tsa -> nth_error tsa i = Some (YA te) -> nth_error (offsets 0 tsa) i = Some off ->
  (forall c5 tb cb c6 ks, cexp L db Gs ((ta, ks) :: Rs) eb c5 = Some (tb, cb, c6) -> sub tb ta = true ->
     forall M F cE G rho s1 hp1 acc s2 wb hp2 vb, ext c6 cE ->
     minv L db M cE Gs ((ta, ks) :: Rs) G (acc :: rho) (length (c_locals c5)) hp1 s1 ->
     seq (step M (exec F M)) cb s1 [] = ONormal s2 (rev wb) ->
     arena (s_globals s2) (s_mem s2) hp2 -> geval G (acc :: rho) eb = Some vb ->
     rflat (mem_bytes (s_mem s2)) hp2 tb wb vb ->
     fwords (mem_bytes (s_mem s2)) wb off = fwords (mem_bytes (s_mem s1)) (lslice (s_locals s1) ks (nflat ta)) off \/
     born_in (rlo (fwords (mem_bytes (s_mem s2)) wb off)) (rhi sz (fwords (mem_bytes (s_mem s2)) wb off))
       hp1 hp2 (mem_bytes (s_mem s2)) tb wb vb) ->
  forall M F G rho s st hp cE sf stf, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists t0 k0 hpf v ws, nth_error Gs g0 = Some (t0, k0) /\ sub t0 ta = true /\
    stf = rev ws ++ st /\ grown (length (c_locals c)) hp s hpf sf /\
    geval G rho (XWhile en (XGlob g0) ec eb) = Some v /\ rflat (mem_bytes (s_mem sf)) hpf ta ws v /\
    lprov hp (fwords (mem_bytes (s_mem s)) (lslice (s_locals s) k0 (nflat t0)) off) sz off ta
      (mem_bytes (s_mem sf)) hpf ws v.
Proof.
  intros L Lib LibR db Gs Rs en g0 ec eb c ta code c' tsa i te off sz Gn Gc Gb Hc Eta Ei Eo HB
    M F G rho s st hp cE sf stf Ext Inv Run.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs en c) as [[[tn cn] c1]|] eqn:E1; [| discriminate].
  destruct (nth_error Gs g0) as [[ts k0]|] eqn:Eg0; [| discriminate]. cbn [obind] in Hc.
  unfold memo_body, fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta'|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R ec ?cc] =>
    destruct (cexp L db Gs R ec cc) as [[[tc cc0] c5]|] eqn:Ec; [| discriminate] end.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c6]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub tn YI && sub ts ta' && sub tb ta' && sub tc YB) eqn:Hs; [| discriminate].
  apply andb_true_iff in Hs as [Hs S4]. apply andb_true_iff in Hs as [Hs S3]. apply andb_true_iff in Hs as [S1 S2].
  injection Hc as Eta' <- <-. subst ta'.
  pose proof (while_birth L Lib db Gs Rs en g0 ec eb c c1 c1
    (mk_cst ((c_locals c1 ++ [I64]) ++ flat ta) (c_data c1) (c_insts c1)) c5 c6 tn ts ta tc tb cn cc0 cb
    (length (c_locals c1)) (length (c_locals c1 ++ [I64])) k0 tsa i te off sz
    eq_refl ltac:(rewrite length_app; cbn; lia)
    (sim_all_ok L Lib db en Gn _ _ _ _ _ _ E1) Eg0 eq_refl
    ltac:(split; [exists ([I64] ++ flat ta); cbn; rewrite <- app_assoc; reflexivity |
                  split; exists []; cbn; rewrite app_nil_r; reflexivity])
    ltac:(cbn; rewrite <- app_assoc; reflexivity)
    (sim_all_ok L Lib db ec Gc _ _ _ _ _ _ Ec) (sim_all_ok L Lib db eb Gb _ _ _ _ _ _ Eb)
    (proj2 (sime_r_all L db eb Lib LibR Gb) _ _ _ _ _ _ Eb)
    S1 S2 S3 S4 Eta Ei Eo
    ltac:(intros M0 F0 cE0 G0 rho0 s1 hp1 acc s2 wb hp2 vb; apply (HB _ _ _ _ _ Eb S3))
    M F G rho s st hp cE Ext Inv) as W.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run) as (hpf & v & ws & St & Gr & Ev & Rv & Lp).
  exists ts, k0, hpf, v, ws. auto 8.
Qed.

Timeout 300 Print Assumptions while_birth_c.
