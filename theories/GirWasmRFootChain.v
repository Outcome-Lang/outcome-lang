(** * Footprint companions for concatenation chains. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmConcat GirWasmFoot GirWasmRFoot GirWasmRFootSim.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition strs_inR (a b : N) (m : N -> Byte.byte) (lim : N) (ls : list val) (ks : list nat) (strs : list String.string) : Prop :=
  Forall2 (fun k x => fsR a b m lim YS (lslice ls k 2) (GS x)) ks strs.

Lemma strs_liftR : forall a b m m' lim lim' ls ls' n ks strs, mono m m' lim lim' -> frame n ls ls' ->
  Forall (fun k => (k + 2 <= n)%nat) ks -> strs_inR a b m lim ls ks strs -> strs_inR a b m' lim' ls' ks strs.
Proof.
  intros a b m m' lim lim' ls ls' n ks strs Hm F B H. induction H as [|k x ks strs Hk Hr IH]; constructor.
  - inversion B; subst. rewrite (lslice_frame n ls ls') by assumption. eapply fsR_mono; eauto.
  - apply IH. inversion B; auto.
Qed.

(** ** The induction predicate over the chain *)

Definition chain_simFull (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (ks : list nat)
    (code : list instr) (c' : cst) : Prop :=
  ext c c' /\ Forall (fun k => (List.length (c_locals c) <= k /\ k + 2 <= List.length (c_locals c'))%nat) ks /\
  forall M F G rho s st hp cE a b, ext c' cE -> fpreR a b L db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
    wp M (exec F M) code s st (fun s' st' => st' = st /\ map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (List.length (c_locals c)) hp s hp' s' /\
      exists strs, geval G rho e = Some (GS (sconcat strs)) /\ strs_inR a b (mem_bytes (s_mem s')) hp' (s_locals s') ks strs).

Definition chain_full_ok (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c ks code c', cchain L db Gs Rs e c = Some (ks, code, c') -> chain_simFull L db Gs Rs e c ks code c'.


Definition chain_okR (L : prim_lib) (db : N) (e : ge) : Prop :=
  chain_ok L db e /\ chain_full_ok L db e.

Lemma chain_leafR : forall L db e, is_cat e = false -> sime_r L db e -> chain_okR L db e.
Proof.
  intros L db e Hc He. split; [exact (chain_leaf L db e Hc (proj1 He)) |].
  intros Gs Rs c ks code c' H. rewrite cchain_leaf in H by exact Hc.
  destruct (cexp L db Gs Rs e c) as [[[t ce] c1]|] eqn:E; [| discriminate].
  destruct (gty_eqb t YS) eqn:Et.
  2:{ (* an operand of type [YBot]: its code never ends normally *)
    destruct (gty_eqb t YBot) eqn:Eb; [| discriminate]. apply gty_eqb_eq in Eb. subst t.
    unfold fresh in H. cbn [fst snd flat] in H. injection H as <- <- <-.
    pose proof (proj1 (proj1 He _ _ _ _ _ _ E)) as X1.
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ He E) as W1.
    assert (X12 : ext c1 (mk_cst (c_locals c1 ++ [I32; I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
    pose proof (ext_length _ _ X1) as L1.
    split; [eapply ext_trans; [exact X1 | exact X12] |].
    split; [constructor; [cbn [c_locals]; rewrite length_app; cbn [List.length]; lia | constructor] |].
    intros M F G rho s st hp cE a b He2 Hi.
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [_ R]]]]]]]. exfalso. exact (fsR_bot _ _ _ _ _ _ R). }
  apply gty_eqb_eq in Et. subst t.
  unfold fresh in H. cbn [fst snd flat] in H. injection H as <- <- <-.
  pose proof (proj1 (proj1 He _ _ _ _ _ _ E)) as X1.
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ He E) as W1.
  assert (X12 : ext c1 (mk_cst (c_locals c1 ++ [I32; I32]) (c_data c1) (c_insts c1))) by apply ext_fresh.
  pose proof (ext_length _ _ X1) as L1.
  split; [eapply ext_trans; [exact X1 | exact X12] |].
  split; [constructor; [cbn [c_locals]; rewrite length_app; cbn [List.length]; lia | constructor] |].
  intros M F G rho s st hp cE a b He2 Hi.
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> R]]]]]]].
  pose proof (fsR_rflat _ _ _ _ _ _ _ R) as R0.
  destruct (fresh_at (s_locals s1) c1 [I32; I32] cE Ht1 He2) as [Lk Tk]. cbn [List.length] in Lk, Tk.
  apply (wp_bind M (exec F M) 2 (List.length (c_locals c1)) ws s1 st);
    [exact (rflat_length _ _ _ _ _ R0) | exact Lk | rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ R0) |].
  intros ls2 T2 O2 S2.
  split; [reflexivity |]. split; [cbn [s_locals with_locals]; rewrite T2; exact Ht1 |].
  exists hp1. split.
  - eapply grown_trans; [apply le_n | exact Gr1 |].
    apply grown_locals; [exact (proj1 (proj2 (proj2 Gr1))) | intros i Hi'; apply O2; lia].
  - destruct (rflat_YS _ _ _ _ R0) as [x ->]. exists [x]. rewrite sconcat1. split; [exact Ev |].
    constructor; [| constructor]. cbn [s_mem s_locals with_locals]. rewrite S2. exact R.
Qed.

Lemma chain_nodeR : forall L db x y, chain_okR L db x -> chain_okR L db y -> chain_okR L db (XPrim (PBin OConcat) [x; y]).
Proof.
  intros L db x y Hx Hy. split; [exact (chain_node L db x y (proj1 Hx) (proj1 Hy)) |].
  intros Gs Rs c ks code c' H. cbn [cchain] in H.
  destruct (cchain L db Gs Rs x c) as [[[kx cx] c1]|] eqn:E1; [| discriminate].
  destruct (cchain L db Gs Rs y c1) as [[[ky cy] c2]|] eqn:E2; [| discriminate].
  injection H as <- <- <-.
  destruct (proj2 Hx _ _ _ _ _ _ E1) as [X1 [K1 W1]]. destruct (proj2 Hy _ _ _ _ _ _ E2) as [X2 [K2 W2]].
  pose proof (ext_length _ _ X1) as L1. pose proof (ext_length _ _ X2) as L2.
  split; [eapply ext_trans; [exact X1 | exact X2] |].
  split.
  { apply Forall_app. split.
    - eapply Forall_impl; [| exact K1]. intros k Hk. cbn beta in Hk |- *. lia.
    - eapply Forall_impl; [| exact K2]. intros k Hk. cbn beta in Hk |- *. lia. }
  intros M F G rho s st hp cE a b He Hi.
  assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact He]).
  apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
  intros s1 st1 [-> [Ht1 [hp1 [Gr1 [sx [Ex Sx]]]]]].
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L1 Ht1 Gr1) as Hi1.
  eapply wp_mono; [| apply (W2 M F G rho s1 st hp1 cE a b He Hi1)].
  intros s2 st2 [-> [Ht2 [hp2 [Gr2 [sy [Ey Sy]]]]]].
  split; [reflexivity |]. split; [exact Ht2 |]. exists hp2.
  split; [eapply grown_trans; [exact L1 | exact Gr1 | exact Gr2] |].
  exists (sx ++ sy). split.
  - rewrite geval_prim. cbn [gevals]. rewrite Ex, Ey, sconcat_app. reflexivity.
  - apply Forall2_app; [| exact Sy].
    destruct Gr2 as [F2 [_ [_ M2]]].
    eapply strs_liftR; [exact M2 | exact F2 | | exact Sx].
    eapply Forall_impl; [| exact K1]. intros k Hk. cbn beta in Hk |- *. lia.
Qed.

Timeout 300 Print Assumptions strs_liftR.
Timeout 300 Print Assumptions chain_leafR.
Timeout 300 Print Assumptions chain_nodeR.
