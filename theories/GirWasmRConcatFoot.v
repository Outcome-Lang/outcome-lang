(** * The footprint companion of concatenation (item 8a, F2)

    The chain's result is one fresh string at the top [concat_code]
    allocates from ([concat_code_ok]: its words are [[V32 hp; V32 n]] for
    the top [hp] after the operands), so it is [fsR a b] for every
    [b <= hp] whatever the operands' footprints: [concat_simR],
    [concat_sime_r]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmPrim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmMap GirWasmIntOp GirWasmConcat
  GirWasmFoot GirWasmRFoot GirWasmRLibFoot.
Import ListNotations.

Local Open Scope Z_scope.

Lemma concat_simR : forall L db x y, chain_ok L db x -> chain_ok L db y ->
  forall Gs Rs c t code c', cexp L db Gs Rs (XPrim (PBin OConcat) [x; y]) c = Some (t, code, c') ->
  simR L db Gs Rs (XPrim (PBin OConcat) [x; y]) c t code c'.
Proof.
  intros L db x y Hx Hy Gs Rs c t code c' Hc. rewrite cexp_concat in Hc.
  destruct (cchain L db Gs Rs x c) as [[[ks codes] c1]|] eqn:E1; [| discriminate].
  destruct (cchain L db Gs Rs y c1) as [[[ks' codes'] c2]|] eqn:E2; [| discriminate].
  destruct (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N eqn:Hn; [| discriminate]. apply N.ltb_lt in Hn.
  unfold fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  set (k := length (c_locals c2)) in *.
  replace (length (c_locals c2 ++ [I64])) with (k + 1)%nat in Hc by (rewrite length_app; reflexivity).
  replace (length ((c_locals c2 ++ [I64]) ++ [I32])) with (k + 2)%nat in Hc by (rewrite !length_app; cbn; lia).
  replace (length (((c_locals c2 ++ [I64]) ++ [I32]) ++ [I32])) with (k + 3)%nat in Hc by (rewrite !length_app; cbn; lia).
  injection Hc as <- <- <-.
  destruct (Hx _ _ _ _ _ _ E1) as [X1 [K1 W1]]. destruct (Hy _ _ _ _ _ _ E2) as [X2 [K2 W2]].
  pose proof (ext_length _ _ X1) as L1. pose proof (ext_length _ _ X2) as L2.
  assert (X3 : ext c2 (mk_cst ((((c_locals c2 ++ [I64]) ++ [I32]) ++ [I32]) ++ [I32]) (c_data c2) (c_insts c2))).
  { split; [exists [I64; I32; I32; I32]; cbn [c_locals]; rewrite <- !app_assoc; reflexivity |].
    split; exists []; cbn; rewrite app_nil_r; reflexivity. }
  intros M F G rho s st hp cE a b He Hi Hb _ _ _.
  assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X3 | exact He]).
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He2]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE He1 Hi)].
  intros s1 st1 [-> [Ht1 [hp1 [Gr1 [sa [Ea Sa]]]]]].
  pose proof (minv_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L1 Ht1 Gr1) as Hi1.
  apply wp_app. eapply wp_mono; [| apply (W2 M F G rho s1 st hp1 cE He2 Hi1)].
  intros s2 st2 [-> [Ht2 [hp2 [Gr2 [sb [Eb Sb]]]]]].
  pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))) as Le1. pose proof (proj2 (proj2 (proj2 (proj2 Gr2)))) as Le2.
  pose proof He as [[xx Ex] _]. cbn [c_locals] in Ex.
  assert (Ty : forall i, (i < 4)%nat -> nth_error (map typeof (s_locals s2)) (k + i) = nth_error [I64; I32; I32; I32] i)
    by (intros i Hi'; rewrite Ht2, Ex; apply nth_fresh4'; exact Hi').
  eapply wp_mono; [| apply (concat_code_ok M F (ks ++ ks') (sa ++ sb) k s2 st hp2)].
  - intros s3 st3 [T3 [F3 [hp3 [G3 [A3 [M3 [ws [-> [R3 [n Ews]]]]]]]]]].
    intros hp' v ws' Gr Est _ Hr.
    apply res_inj in Est. subst ws'.
    rewrite (arena_hp_uniq _ _ _ _ (proj1 (proj2 (proj2 Gr))) A3) in Hr |- *. subst ws.
    apply fsR_str_fresh; [rewrite N2Z.id; lia | exact Hr].
  - exact (mod_ok_alloc _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Hi)).
  - exact (proj1 (proj2 (proj2 Gr2))).
  - apply Forall2_app; [| exact Sb].
    destruct Gr2 as [F2 [_ [_ M2]]].
    eapply strs_lift; [exact M2 | exact F2 | | exact Sa].
    eapply Forall_impl; [| exact K1]. intros k' Hk. cbn beta in Hk |- *. lia.
  - exact Hn.
  - apply Forall_app. split.
    + eapply Forall_impl; [| exact K1]. intros k' Hk. cbn beta in Hk |- *. lia.
    + eapply Forall_impl; [| exact K2]. intros k' Hk. cbn beta in Hk |- *. lia.
  - apply is64_of. rewrite <- (Nat.add_0_r k), Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
  - apply is32_of. rewrite Ty by lia. reflexivity.
Qed.

Lemma concat_sime_r : forall L db x y, chain_ok L db x -> chain_ok L db y -> sime_r L db (XPrim (PBin OConcat) [x; y]).
Proof.
  intros L db x y Hx Hy. split; [exact (concat_sim L db x y Hx Hy) |].
  intros Gs Rs c t code c' Hc. exact (concat_simR L db x y Hx Hy Gs Rs c t code c' Hc).
Qed.

Print Assumptions concat_sime_r.
