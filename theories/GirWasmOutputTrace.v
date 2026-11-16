(** * Composing expression footprints through an actual output run *)
From Stdlib Require Import List Bool Lia NArith.
From OC Require Import Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmSimAll
  GirWasmCons GirWasmWrites GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmCarriedLoadClose GirWasmCarriedStepObl.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

Theorem cexps_future_footprint : forall L,
  lib_ok alloc L ->
  forall es db Gs c ts code c' M F cE G s st hp sf stf hpf a b,
  forallb okA es = true -> cexps L db Gs [] es c = Some (ts, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  arena (s_globals sf) (s_mem sf) hpf ->
  (forall e, In e es -> forall ci t body cf sb stb hb se ste he v words,
    cexp L db Gs [] e ci = Some (t, body, cf) -> ext cf cE ->
    minv L db M cE Gs [] G [] (List.length (c_locals ci)) hb sb ->
    seq (step M (exec F M)) body sb stb = ONormal se ste ->
    grown (List.length (c_locals ci)) hb sb he se ->
    geval G [] e = Some v -> ste = rev words ++ stb ->
    mono (mem_bytes (s_mem se)) (mem_bytes (s_mem sf)) he hpf ->
    frame (List.length (c_locals cf)) (s_locals se) (s_locals sf) ->
    fsY a b (mem_bytes (s_mem se)) he t words v) ->
  map typeof (s_locals sf) = c_locals cE /\ grown (List.length (c_locals c)) hp s hpf sf /\
  exists vs ws, gevals G [] es = Some vs /\ stf = rev ws ++ st /\
    fsYs a b (mem_bytes (s_mem sf)) hpf ts ws vs.
Proof.
  intros L Lib es. induction es as [|e es IH];
    intros db Gs c ts code c' M F cE G s st hp sf stf hpf a b Good Comp Ext Inv Run Ar Each.
  - rewrite cexps_nil in Comp. injection Comp as <- <- <-.
    cbn [seq] in Run. injection Run as <- <-.
    assert (Hp : hp = hpf) by (eapply arena_top; [eapply minv_arena; exact Inv | exact Ar]). subst hpf.
    split; [exact (proj1 (proj2 Inv)) |]. split; [apply grown_refl; exact Ar |].
    exists [], []. split; [reflexivity |]. split; reflexivity.
  - cbn [forallb] in Good. apply andb_true_iff in Good as [Ge Ges].
    rewrite cexps_cons in Comp.
    destruct (cexp L db Gs [] e c) as [[[t ce] c1]|] eqn:E1; [| discriminate].
    destruct (cexps L db Gs [] es c1) as [[[ts1 ces] c2]|] eqn:E2; [| discriminate].
    injection Comp as <- <- <-.
    destruct (sim_all_ok L Lib db e Ge _ _ _ _ _ _ E1) as [X1 W1].
    pose proof (cexps_ext_okA L Lib es db Gs [] c1 ts1 ces c2 Ges E2) as X2.
    assert (Ext1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact Ext]).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run2).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ (W1 M F G [] s st hp cE Ext1 Inv) Run1)
      as (Ty1 & hp1 & Gr1 & v & words & Eval & Stack & Value).
    assert (Inv1 : minv L db M cE Gs [] G [] (List.length (c_locals c1)) hp1 s1)
      by (eapply minv_after; [exact Inv | exact (ext_length _ _ X1) | exact Ty1 | exact Gr1]).
    destruct (IH db Gs c1 ts1 ces c2 M F cE G s1 st1 hp1 sf stf hpf a b Ges E2 Ext Inv1 Run2 Ar
      ltac:(intros e0 InE; apply (Each e0 (or_intror InE))))
      as (Ty & Gr2 & vs & ws & Evals & Stacks & Foots).
    pose proof (Each e (or_introl eq_refl) c t ce c1 s st hp s1 st1 hp1 v words
      E1 Ext1 Inv Run1 Gr1 Eval Stack (proj2 (proj2 (proj2 Gr2))) (proj1 Gr2)) as Foot.
    split; [exact Ty |]. split.
    + eapply grown_trans; [exact (ext_length _ _ X1) | exact Gr1 | exact Gr2].
    + exists (v :: vs), (words ++ ws). split; [cbn [gevals]; rewrite Eval, Evals; reflexivity |].
      split; [rewrite Stacks, Stack, rev_app_distr, <- app_assoc; reflexivity |].
      cbn [fsYs]. pose proof (rflat_length _ _ _ _ _ Value) as Len. unfold nflat in Len.
      rewrite <- Len, firstn_app_exact, skipn_app_exact. split; [| exact Foots].
      eapply fsY_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Foot].
Qed.

Timeout 300 Print Assumptions cexps_future_footprint.
