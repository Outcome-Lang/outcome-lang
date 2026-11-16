(** * Recovering definition executions from a completed compiled prefix *)
From Stdlib Require Import List Bool Lia NArith.
From OC Require Import Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmSimAll
  GirWasmCons GirWasmCarriedLoadClose.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** One definition's actual run, with the descriptor and global value
    located in the final environments. The memory after its expression
    agrees below that expression's top with the final memory. *)
Definition definition_event L db M F cE Gsf Gf sf hpf locbound entry j d lo : Prop :=
  exists Gsb Gb Gsa Ga ci rt body cb k sb se hb he ws v,
    Gsf = Gsb ++ (rt, k) :: Gsa /\ Gf = Gb ++ v :: Ga /\
    List.length Gsb = (entry + j)%nat /\ List.length Gb = List.length Gsb /\
    lo <= hb /\
    cexp L db Gsb [] d ci = Some (rt, body, cb) /\ ext cb cE /\
    minv L db M cE Gsb [] Gb [] (List.length (c_locals ci)) hb sb /\
    seq (step M (exec F M)) body sb [] = ONormal se (rev ws) /\
    grown (List.length (c_locals ci)) hb sb he se /\
    geval Gb [] d = Some v /\ rflat (mem_bytes (s_mem se)) he rt ws v /\
    mono (mem_bytes (s_mem se)) (mem_bytes (s_mem sf)) he hpf /\
    frame (List.length (c_locals ci)) (s_locals sb) (s_locals sf) /\
    lslice (s_locals sf) k (nflat rt) = ws /\
    (List.length (c_locals ci) <= locbound)%nat /\
    (k + nflat rt <= locbound)%nat.

Lemma minv_globals_length : forall L db M cE Gs Rs G rho n hp s,
  minv L db M cE Gs Rs G rho n hp s -> List.length Gs = List.length G.
Proof.
  intros L db M cE Gs Rs G rho n hp s (_ & _ & _ & _ & Gv & _).
  eapply Forall2_length; exact Gv.
Qed.

Theorem cdefs_definition_events : forall L,
  lib_ok alloc L ->
  forall ds db Gs c Gsf code cf M F cE G s hp sf,
  forallb okA ds = true ->
  cdefs L db Gs ds c = Some (Gsf, code, cf) -> ext cf cE ->
  minv L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s [] = ONormal sf [] ->
  exists hpf Gf D V,
    Gsf = Gs ++ D /\ Gf = G ++ V /\ List.length D = List.length ds /\
    grown (List.length (c_locals c)) hp s hpf sf /\
    run_defs G ds = Some Gf /\
    minv L db M cE Gsf [] Gf [] (List.length (c_locals cf)) hpf sf /\
    forall j d, nth_error ds j = Some d ->
      definition_event L db M F cE Gsf Gf sf hpf (List.length (c_locals cf)) (List.length Gs) j d hp.
Proof.
  intros L Lib ds. induction ds as [|d ds IH];
    intros db Gs c Gsf code cf M F cE G s hp sf Good Comp Ext Inv Run.
  - cbn [cdefs] in Comp. injection Comp as <- <- <-.
    cbn [seq] in Run. injection Run as <-.
    exists hp, G, [], []. rewrite !app_nil_r.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply grown_refl; exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv) |].
    split; [reflexivity |]. split; [exact Inv |]. intros [|j] e E; discriminate.
  - cbn [forallb] in Good. apply andb_true_iff in Good as [GoodD GoodRest].
    cbn [cdefs] in Comp.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp.
    set (k := List.length (c_locals c1)) in *.
    set (c2 := mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) in *.
    destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E2; [| discriminate].
    injection Comp as <- <- <-.
    destruct (sim_all_ok L Lib db d GoodD _ _ _ _ _ _ E1) as [X1 W1].
    assert (BG : mbound (List.length (c_locals c)) Gs)
      by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv))))))).
    assert (BG2 : mbound (List.length (c_locals c2)) (Gs ++ [(t, k)])).
    { unfold c2, k. cbn [c_locals]. rewrite length_app.
      apply mbound_app.
      - eapply mbound_mono; [| exact BG]. pose proof (ext_length _ _ X1). lia.
      - constructor; [cbn; unfold nflat; lia | constructor]. }
    destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H)
      _ _ _ _ _ _ _ GoodRest BG2 E2) as [B3 [X3 W3]].
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (Ext2 : ext c2 cE) by (eapply ext_trans; eassumption).
    assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
    assert (L01 : (List.length (c_locals c) <= k)%nat) by exact (ext_length _ _ X1).
    assert (L2 : List.length (c_locals c2) = (k + nflat t)%nat)
      by (unfold c2; cbn [c_locals]; rewrite length_app; reflexivity).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R23).
    destruct (cl_run_app _ _ _ _ _ _ _ _ R23) as (s2 & st2 & R2 & R3).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G [] s [] hp cE Ext1 Inv) R1)
      as (T1 & hp1 & Gr1 & v & ws & Ev & Stack & Rv).
    rewrite app_nil_r in Stack. subst st1.
    assert (Inv1 : minv L db M cE Gs [] G [] k hp1 s1)
      by (eapply minv_after; [exact Inv | exact L01 | exact T1 | exact Gr1]).
    destruct (fresh_at (s_locals s1) c1 (flat t) cE T1 Ext2) as [Room SlotTy].
    set (P2 := fun (s' : state) (st' : list val) => st' = [] /\ exists ls',
      s' = with_locals s1 ls' /\ map typeof ls' = map typeof (s_locals s1) /\
      (forall i, (i < k \/ k + nflat t <= i)%nat ->
        nth_error ls' i = nth_error (s_locals s1) i) /\ lslice ls' k (nflat t) = ws).
    assert (W2 : wp M (exec F M) (set_vars k (nflat t)) s1 (rev ws) P2).
    { rewrite <- (app_nil_r (rev ws)).
      apply wp_bind; [exact (rflat_length _ _ _ _ _ Rv) | exact Room |
        unfold nflat, k; rewrite SlotTy; symmetry; exact (rflat_shape _ _ _ _ _ Rv) |].
      intros ls' T' O' Slice. split; [reflexivity |]. exists ls'. auto. }
    destruct (cl_wp_run _ _ _ _ _ _ _ _ W2 R2) as (-> & ls2 & -> & T2 & O2 & Slice2).
    assert (Frame2 : frame k (s_locals s1) ls2) by (intros i Hi; apply O2; lia).
    assert (Inv2 : minv L db M cE (Gs ++ [(t, k)]) [] (G ++ [v]) []
      (List.length (c_locals c2)) hp1 (with_locals s1 ls2)).
    { rewrite L2. apply (minv_bindg L db M cE Gs G k hp1 s1 t k v ls2 Inv1);
        [lia | exact T2 | exact Frame2 |].
      unfold gloc. rewrite Slice2. exact Rv. }
    destruct (IH db (Gs ++ [(t, k)]) c2 G2 codes c3 M F cE (G ++ [v])
      (with_locals s1 ls2) hp1 sf GoodRest E2 Ext Inv2 R3)
      as (hpf & Gf & D & V & G2eq & Gfeq & LD & Gr3 & RunDefs & InvF & Events).
    pose proof Gr3 as (Frame3 & Tail3 & Arena3 & Same3 & Le3).
    assert (Grow : grown (List.length (c_locals c)) hp s hpf sf).
    { eapply grown_trans; [exact L01 | exact Gr1 |].
      eapply grown_trans; [| apply grown_locals; [exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv1) | exact Frame2] | exact Gr3].
      rewrite L2. lia. }
    exists hpf, Gf, ((t, k) :: D), (v :: V).
    split; [rewrite G2eq, <- app_assoc; reflexivity |].
    split; [rewrite Gfeq, <- app_assoc; reflexivity |].
    split; [cbn [List.length]; rewrite LD; reflexivity |].
    split; [exact Grow |]. split; [cbn; rewrite Ev; exact RunDefs |].
    split; [exact InvF |].
    intros [|j] e E.
    + cbn [nth_error] in E. injection E as <-.
      exists Gs, G, D, V, c, t, cd, c1, k, s, s1, hp, hp1, ws, v.
      split; [rewrite G2eq, <- app_assoc; reflexivity |].
      split; [rewrite Gfeq, <- app_assoc; reflexivity |].
      split; [lia |]. split; [symmetry; eapply minv_globals_length; exact Inv |].
      split; [lia |].
      split; [exact E1 |]. split; [exact Ext1 |]. split; [exact Inv |].
      split; [exact R1 |]. split; [exact Gr1 |]. split; [exact Ev |]. split; [exact Rv |].
      split; [split; [exact Same3 | exact Le3] |].
      split; [exact (proj1 Grow) |]. split.
      * rewrite <- Slice2. apply lslice_ext. intros i Hi. apply Frame3. rewrite L2. lia.
      * split; [| rewrite <- L2; exact (ext_length _ _ X3)].
        pose proof (ext_length _ _ X3). rewrite L2 in H. lia.
    + cbn [nth_error] in E. pose proof (Events j e E) as Event. unfold definition_event in *.
      destruct Event as (Gsb & Gb & Gsa & Ga & ci & rt & body & cb & kl & sb & se & hb0 & he & w & value &
        Egs & Eg & Lgs & Lg & Lower & Rest).
      exists Gsb, Gb, Gsa, Ga, ci, rt, body, cb, kl, sb, se, hb0, he, w, value.
      split; [exact Egs |]. split; [exact Eg |]. split; [rewrite length_app in Lgs; cbn in Lgs; lia |].
      split; [exact Lg |]. split; [pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))); lia | exact Rest].
Qed.

Timeout 300 Print Assumptions cdefs_definition_events.

Lemma definition_event_frame : forall L db M F cE Gsf Gf sf hpf locbound entry j d lo sf' hp',
  definition_event L db M F cE Gsf Gf sf hpf locbound entry j d lo ->
  grown locbound hpf sf hp' sf' ->
  definition_event L db M F cE Gsf Gf sf' hp' locbound entry j d lo.
Proof.
  intros L db M F cE Gsf Gf sf hpf locbound entry j d lo sf' hp'
    (Gsb & Gb & Gsa & Ga & ci & rt & body & cb & k & sb & se & hb & he & ws & v &
      EGs & EG & LGs & LG & Lower & Compile & Ext & Inv & Run & Gr & Eval & Value &
      Memory & Locals & Slice & StartBound & SlotBound) Grow.
  exists Gsb, Gb, Gsa, Ga, ci, rt, body, cb, k, sb, se, hb, he, ws, v.
  do 12 (split; [assumption |]).
  split; [eapply mono_trans; [exact Memory | exact (proj2 (proj2 (proj2 Grow)))] |].
  split.
  - eapply frame_trans; [exact Locals |]. eapply frame_mono; [exact StartBound | exact (proj1 Grow)].
  - split.
    + rewrite (lslice_frame locbound (s_locals sf) (s_locals sf')) by assumption || exact (proj1 Grow).
      exact Slice.
    + auto.
Qed.

Timeout 300 Print Assumptions definition_event_frame.
