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
  GirWasmCarriedStepObl GirWasmSkipWOuter GirFuse.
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
    lslice (s_locals sb) k (nflat ta) = wsa /\ s_mem sb = s_mem s1.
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
  split; [exact R3 |]. split; [exact Eva |]. split; [exact S2 | reflexivity].
Qed.

Timeout 300 Print Assumptions let_body_run.
Timeout 300 Print Assumptions glet_body_run.
