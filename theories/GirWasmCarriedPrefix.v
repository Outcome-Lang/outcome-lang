(** * Ordinary prefix simulation with live carried views

    The protected regions are the carried headers and the unused gap.
    Neither is replaced by their interval hull: static data may lie
    between them. This file stops before any insertion call. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir GirFrame WasmSub GirWasm GirWasmAlloc
  GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmLibFoot GirWasmTickOut
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedLayout GirWasmCarriedOwn.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma tab_fenv_at : forall a b m g1 hp sts rows Gt ls base,
  g1 <= hp -> List.length rows = List.length sts -> List.length Gt = List.length sts ->
  (forall j tys, nth_error sts j = Some tys ->
    nth_error Gt j = Some (YRef (tab_ty tys), (base + j)%nat)) ->
  (forall j, (j < List.length sts)%nat ->
    nth_error ls (base + j) = Some (V32 (Z.of_N (tab_hdr j)))) ->
  (forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    ctabF a b m g1 j tys l) ->
  fenv a b m hp ls Gt (tagged rows).
Proof.
  intros a b m g1 hp sts rows Gt ls base Le Lr Lt Et El Tab.
  apply Forall2_nth_intro; [rewrite length_tagged; lia |].
  intros j e v Ee Ev. assert (Hj : (j < List.length sts)%nat)
    by (rewrite <- Lt; apply nth_error_Some; congruence).
  destruct (nth_error sts j) as [tys|] eqn:Ej; [| apply nth_error_None in Ej; lia].
  destruct (nth_error rows j) as [l|] eqn:Er; [| apply nth_error_None in Er; lia].
  rewrite (Et j tys Ej) in Ee. injection Ee as <-.
  rewrite (nth_tagged rows j l Er) in Ev. injection Ev as <-.
  cbn [fst snd nflat flat List.length].
  rewrite (lslice_S _ _ _ _ (El j Hj)). unfold lslice at 1. cbn [firstn].
  apply (fsY_mono a b m m g1 hp); [split; [intros x Hx; reflexivity | exact Le] | exact (Tab j tys l Ej Er)].
Qed.

(** The locals written by tab_globals are live table handles, with BOTH
    footprints, directly from cinv_owned. No copied-table assumption. *)
Theorem carried_live_fenv : forall M sts rows hp g1 tail m Gt ls base gap,
  cinv_owned M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail) m ->
  List.length Gt = List.length sts ->
  (forall j tys, nth_error sts j = Some tys ->
    nth_error Gt j = Some (YRef (tab_ty tys), (base + j)%nat)) ->
  (forall j, (j < List.length sts)%nat ->
    nth_error ls (base + j) = Some (V32 (Z.of_N (tab_hdr j)))) ->
  fenv tab_base (heap_base (List.length sts)) (mem_bytes m) hp ls Gt (tagged rows) /\
  fenv g1 gap (mem_bytes m) hp ls Gt (tagged rows).
Proof.
  intros M sts rows hp g1 tail m Gt ls base gap [C [lim [Eg Own]]] Lt Et El.
  cbn in Eg. injection Eg as Eg. apply N2Z.inj in Eg. subst lim.
  destruct C as (h & g & tl & E & A & Bounds & D & Lr & Tab).
  injection E as Eh Eg Etl. apply N2Z.inj in Eh, Eg. subst h g tl.
  split; apply (tab_fenv_at _ _ _ g1 hp sts rows Gt ls base);
    try exact (proj2 Bounds); try assumption.
  - exact (proj1 Own).
  - intros j tys l Ej Er. apply fsY_below; [lia | exact (Tab j tys l Ej Er)].
Qed.

Lemma cinv_owned_grown : forall M sts rows n hp s hp' s',
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  arena (s_globals s) (s_mem s) hp -> grown n hp s hp' s' ->
  cinv_owned M sts rows (s_globals s') (s_mem s').
Proof.
  intros M sts rows n hp s hp' s' C A Gr.
  pose proof (proj1 C) as (h & g1 & tail & Eg & Ah & B & D & Len & Tab).
  pose proof (GirWasmCarriedFoot.arena_top _ _ _ _ A Ah) as E. subst h.
  destruct Gr as [Fr [Tg [A' [Same Le]]]].
  destruct A' as [tail' [Eg' Ab]].
  rewrite Eg, Eg' in Tg. cbn in Tg. subst tail'.
  rewrite Eg'. eapply cinv_owned_write.
  - rewrite <- Eg. exact C.
  - intros x Hx. apply Same. lia.
  - exists (V32 (Z.of_N g1) :: tail). auto.
  - lia.
Qed.

(** Compilation of a tuple's prefix is independent of its later slots.
    In particular these equations expose the code before PInsRows. *)
Lemma cexps_app_inv : forall L db Gs Rs es tail c ts code c',
  cexps L db Gs Rs (es ++ tail) c = Some (ts, code, c') ->
  exists ts1 code1 c1 ts2 code2,
    cexps L db Gs Rs es c = Some (ts1, code1, c1) /\
    cexps L db Gs Rs tail c1 = Some (ts2, code2, c') /\
    ts = ts1 ++ ts2 /\ code = code1 ++ code2.
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros tail c ts code c' E.
  - exists [], [], c, ts, code. auto.
  - cbn [app cexps] in E.
    destruct (cexp L db Gs Rs e c) as [[[t ce] c0]|] eqn:Ee; [| discriminate].
    destruct (cexps L db Gs Rs (es ++ tail) c0) as [[[tr cr] c2]|] eqn:Er; [| discriminate].
    injection E as <- <- <-.
    destruct (IH _ _ _ _ _ Er) as (ts1 & code1 & c1 & ts2 & code2 & E1 & E2 & -> & ->).
    exists (t :: ts1), (ce ++ code1), c1, ts2, code2.
    split; [cbn [cexps]; rewrite Ee, E1; reflexivity |].
    split; [exact E2 |]. split; [reflexivity | apply app_assoc].
Qed.

(** Two instances of the companion describe one deterministic execution;
    the result values, stack words, and arena bound therefore agree. *)
Lemma cexps_simF2 : forall L db Gs Rs es c ts code c',
  Forall (sime_f L db) es -> cexps L db Gs Rs es c = Some (ts, code, c') ->
  forall M F G rho s st hp cE a b d e,
    ext c' cE ->
    fpre a b L db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
    fpre d e L db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
    wp M (exec F M) code s st (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (List.length (c_locals c)) hp s hp' s' /\
      exists vs ws, gevals G rho es = Some vs /\ st' = rev ws ++ st /\
        fsYs a b (mem_bytes (s_mem s')) hp' ts ws vs /\
        fsYs d e (mem_bytes (s_mem s')) hp' ts ws vs).
Proof.
  intros L db Gs Rs es c ts code c' H E M F G rho s st hp cE a b d e X Ha Hd.
  destruct (cexps_simF _ _ _ _ _ _ _ _ _ H E) as [_ W].
  eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _
    (W M F G rho s st hp cE a b X Ha) (W M F G rho s st hp cE d e X Hd))].
  intros s' st' [[T [hp1 [Gr [vs [ws [Ev [St Ra]]]]]]]
    [_ [hp2 [Gr2 [vs2 [ws2 [Ev2 [St2 Rd]]]]]]]].
  assert (Eh : hp2 = hp1) by
    (eapply GirWasmCarriedFoot.arena_top; [exact (proj1 (proj2 (proj2 Gr2))) | exact (proj1 (proj2 (proj2 Gr)))]).
  subst hp2. rewrite Ev in Ev2. injection Ev2 as <-.
  assert (Ew : ws2 = ws).
  { assert (R : rev ws2 = rev ws) by (apply app_inv_tail with (l := st); congruence).
    pose proof (f_equal (@rev val) R) as RR. rewrite !rev_involutive in RR. exact RR. }
  subst ws2. split; [exact T |]. exists hp1. split; [exact Gr |]. exists vs, ws. auto.
Qed.

(** Definitions followed by the output/add/delete slots of the tuple.
    The continuation receives the computed globals and stack values,
    both footprints, and the original carried tables still owned. *)
Theorem carried_prefix_sim : forall L db ds es Gs c Gs1 cd c1 ts ce c2,
  lib_ok alloc L -> lib_okF alloc L -> forallb okA ds = true -> forallb okA es = true ->
  mbound (List.length (c_locals c)) Gs ->
  cdefs L db Gs ds c = Some (Gs1, cd, c1) ->
  cexps L db Gs1 [] es c1 = Some (ts, ce, c2) ->
  forall M F G s st hp cE sts rows g1 gap,
    ext c2 cE -> cinv_owned M sts rows (s_globals s) (s_mem s) ->
    fpre tab_base db L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
    fpre g1 gap L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
    wp M (exec F M) (cd ++ ce) s st (fun s' st' =>
      exists hp' G' vs ws,
        run_defs G ds = Some G' /\ gevals G' [] es = Some vs /\
        st' = rev ws ++ st /\ grown (List.length (c_locals c)) hp s hp' s' /\
        minv L db M cE Gs1 [] G' [] (List.length (c_locals c1)) hp' s' /\
        fenv tab_base db (mem_bytes (s_mem s')) hp' (s_locals s') Gs1 G' /\
        fenv g1 gap (mem_bytes (s_mem s')) hp' (s_locals s') Gs1 G' /\
        fsYs tab_base db (mem_bytes (s_mem s')) hp' ts ws vs /\
        fsYs g1 gap (mem_bytes (s_mem s')) hp' ts ws vs /\
        cinv_owned M sts rows (s_globals s') (s_mem s')).
Proof.
  intros L db ds es Gs c Gs1 cd c1 ts ce c2 Lib LibF Hd He BG Ed Ee
    M F G s st hp cE sts rows g1 gap X C Ha Hb.
  assert (Sim : forall e db, okA e = true -> sime_f L db e)
    by (intros; apply sime_f_all; assumption).
  assert (Sim0 : forall e db, okA e = true -> sime L db e)
    by (intros e db' H; exact (proj1 (Sim e db' H))).
  assert (Sims : Forall (sime_f L db) es).
  { apply Forall_forall. intros e H. apply Sim. exact (proj1 (forallb_forall _ _) He e H). }
  destruct (cexps_simF _ _ _ _ _ _ _ _ _ Sims Ee) as [X12 _].
  pose proof (ext_trans _ _ _ X12 X) as X1.
  destruct (cdefs_sim L okA Sim0 ds db Gs c Gs1 cd c1 Hd BG Ed) as [B1 [X01 Wd]].
  destruct Ha as [Hi [Ba [Da [Ga Ra]]]]. destruct Hb as [_ [Bb [Db [Gb Rb]]]].
  apply wp_app. eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _
    (Wd M F G s st hp cE X1 Hi)
    (wp_and _ _ _ _ _ _ _
      (cdefs_fc L okA Sim ds db Gs c Gs1 cd c1 Hd BG Ed M F G s st hp cE tab_base db X1 Hi Ba Da Ga)
      (cdefs_fc L okA Sim ds db Gs c Gs1 cd c1 Hd BG Ed M F G s st hp cE g1 gap X1 Hi Bb Db Gb)))].
  intros s1 st1 [[-> [hp1 [Gr1 [G' [Er Hi1]]]]] [Fa Fb]].
  pose proof (Fa hp1 G' Gr1 Er) as Ga1. pose proof (Fb hp1 G' Gr1 Er) as Gb1. clear Fa Fb.
  assert (Ba1 : db <= hp1) by (destruct Gr1 as [_ [_ [_ [_ Le]]]]; lia).
  assert (Bb1 : gap <= hp1) by (destruct Gr1 as [_ [_ [_ [_ Le]]]]; lia).
  assert (Pa : fpre tab_base db L db M cE Gs1 [] G' [] (List.length (c_locals c1)) hp1 s1)
    by (split; [exact Hi1 |]; split; [exact Ba1 |]; split; [exact Da |]; split; [exact Ga1 | constructor]).
  assert (Pb : fpre g1 gap L db M cE Gs1 [] G' [] (List.length (c_locals c1)) hp1 s1)
    by (split; [exact Hi1 |]; split; [exact Bb1 |]; split; [exact Db |]; split; [exact Gb1 | constructor]).
  eapply wp_mono; [| exact (cexps_simF2 L db Gs1 [] es c1 ts ce c2 Sims Ee
    M F G' [] s1 st hp1 cE tab_base db g1 gap X Pa Pb)].
  intros s2 st2 [T2 [hp2 [Gr2 [vs [ws [Ev [St [Fa Fb]]]]]]]].
  pose proof (grown_trans _ _ _ _ _ _ _ _ (ext_length _ _ X01) Gr1 Gr2) as Gr.
  exists hp2, G', vs, ws. split; [exact Er |]. split; [exact Ev |]. split; [exact St |].
  split; [exact Gr |].
  split; [exact (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1 (Nat.le_refl _) T2 Gr2) |].
  split; [eapply GirWasmCarriedFoot.fenv_after; [exact Ga1 | exact B1 | exact (proj1 Gr2) | exact (proj2 (proj2 (proj2 Gr2)))] |].
  split; [eapply GirWasmCarriedFoot.fenv_after; [exact Gb1 | exact B1 | exact (proj1 Gr2) | exact (proj2 (proj2 (proj2 Gr2)))] |].
  split; [exact Fa |]. split; [exact Fb |].
  exact (cinv_owned_grown M sts rows _ hp s hp2 s2 C (minv_arena _ _ _ _ _ _ _ _ _ _ _ Hi) Gr).
Qed.

Timeout 300 Print Assumptions tab_fenv_at.
Timeout 300 Print Assumptions carried_live_fenv.
Timeout 300 Print Assumptions cinv_owned_grown.
Timeout 300 Print Assumptions cexps_app_inv.
Timeout 300 Print Assumptions cexps_simF2.
Timeout 300 Print Assumptions carried_prefix_sim.
