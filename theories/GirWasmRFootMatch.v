(** * The footprint companion: list matches (item 8a, F1)

    [matchl_sim] with [fsR]: the head is loaded from a cell or an array
    element ([load_at_wpR]), the tail is the cell's next link (its cells
    and links are the list's) or the array's rest (its elements are the
    array's). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirFacts WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmCons GirWasmFoot GirWasmRFoot GirWasmRFootMem GirWasmRFootSim GirWasmRFootCons.
Import ListNotations.

Local Open Scope Z_scope.

Lemma fpreR_bind2 : forall a b L db M cE Gs Rs G rho n n' hp s t1 k1 v1 t2 k2 v2 ls',
  fpreR a b L db M cE Gs Rs G rho n hp s -> (n <= k1)%nat -> (k1 + nflat t1 <= k2)%nat -> (k2 + nflat t2 <= n')%nat ->
  map typeof ls' = map typeof (s_locals s) -> frame k1 (s_locals s) ls' ->
  fsR a b (mem_bytes (s_mem s)) hp t1 (lslice ls' k1 (nflat t1)) v1 ->
  fsR a b (mem_bytes (s_mem s)) hp t2 (lslice ls' k2 (nflat t2)) v2 ->
  fpreR a b L db M cE Gs ((t1, k1) :: (t2, k2) :: Rs) G (v1 :: v2 :: rho) n' hp (with_locals s ls').
Proof.
  intros a b L db M cE Gs Rs G rho n n' hp s t1 k1 v1 t2 k2 v2 ls' [Hi [Hb [Hd [HG HR]]]] L1 L2 L3 T F G1 G2.
  pose proof Hi as [_ [_ [_ [_ [_ [_ [BG BR]]]]]]].
  split; [eapply minv_bind2; [exact Hi | exact L1 | exact L2 | exact L3 | exact T | exact F
                             | unfold gloc; eapply fsR_rflat; exact G1 | unfold gloc; eapply fsR_rflat; exact G2] |].
  split; [exact Hb |]. split; [exact Hd |]. cbn [s_mem s_locals with_locals].
  split; [eapply (fenvR_after _ _ _ _ _ _ _ _ k1); [exact HG | eapply mbound_mono; [| exact BG]; lia | exact F | apply mono_refl] |].
  constructor; [exact G1 | constructor; [exact G2 |]].
  eapply (fenvR_after _ _ _ _ _ _ _ _ k1); [exact HR | eapply mbound_mono; [| exact BR]; lia | exact F | apply mono_refl].
Qed.

Lemma fsR_list : forall a b m lim te ws v, fsR a b m lim (YL te) ws v ->
  exists p l, ws = [V32 p] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ cells (rR a b m lim te) m lim (Z.to_N p) l /\
    cellsO (fun _ _ => True) a b m (Z.to_N p) l.
Proof.
  intros a b m lim te ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [fsR] in H; try contradiction.
  destruct H as [[Hp Hc] O]. exists p, l. auto.
Qed.

Lemma fsR_vec : forall a b m lim te ws v, fsR a b m lim (YV te) ws v ->
  exists p n l, ws = [V32 p; V32 n] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ 0 <= n < 2 ^ 32 /\
    arr (relt a b m lim te (rR a b m lim te)) (msize te) lim (Z.to_N p) n l.
Proof.
  intros a b m lim te ws v H. destruct ws as [|[p|p] [|[n|n] [|]]]; destruct v; cbn [fsR] in H; try contradiction.
  destruct H as [Hp [Hn Ha]]. exists p, n, l. auto.
Qed.

Lemma matchl_simR : forall L db el en ec, sime_r L db el -> sime_r L db en -> sime_r L db ec -> sime_r L db (XMatchL el en ec).
Proof.
  intros L db el en ec IHl IHn IHc. split; [apply matchl_sim; [apply IHl | apply IHn | apply IHc] |].
  intros Gs Rs c t code c' Hc. apply full_simR. cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs el c) as [[[tl cl] c1]|] eqn:E1; [| discriminate].
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHl E1) as W1. destruct (proj1 IHl _ _ _ _ _ _ E1) as [X1 _].
  destruct tl as [| | | | |xs|a1 a2|te|x|te|x|xs]; try discriminate.
  { injection Hc as <- <- <-. intros M F G rho s st hp cE a b He Hi.
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He Hi)].
    intros s1 st1 [_ [hp1 [_ [v [ws [_ [-> Rv]]]]]]]. exfalso. exact (fsR_bot _ _ _ _ _ _ Rv). }
  - (* cells *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh te c2) as [kh c3] eqn:F3.
    destruct (fresh_vt I32 c3) as [kt c4] eqn:F4.
    destruct (cexp L db Gs Rs en c4) as [[[t1 cn] c5]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YL te, kt) :: Rs) ec c5) as [[[t2 ccd] c6]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c6) as [k c7] eqn:F7.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F4. unfold fresh in F3, F7.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F7 as <- E7.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X7 : ext c6 c7) by (rewrite <- E7; apply ext_fresh).
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHn En) as Wn. destruct (proj1 IHn _ _ _ _ _ _ En) as [Xn _].
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHc Ec) as Wc. destruct (proj1 IHc _ _ _ _ _ _ Ec) as [Xc _].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = (length (c_locals c2) + nflat te)%nat) by (rewrite <- E3; cbn; rewrite length_app; reflexivity).
    assert (L4 : length (c_locals c4) = S (length (c_locals c3))) by (rewrite <- E4; cbn; rewrite length_app; cbn; lia).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L45. pose proof (ext_length _ _ Xc) as L56.
    intros M F G rho s st hp cE a b He Hi.
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (fsR_list _ _ _ _ _ _ _ Ra) as [p [l0 [-> [-> [Hp [Hcl Ocl]]]]]].
    destruct (fresh_vt_at (s_locals s1) c1 I32 cE Ht1 ltac:(rewrite E2; exact He2)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c1) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (s1' := with_locals s1 (lset (s_locals s1) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : fpreR a b L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply fpreR_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk0.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1')
      by (apply grown_locals; [exact A1 | apply frame_lset; [lia | exact Hk0]]).
    pose proof (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := p); [exact Ekp | exact Hp |].
    apply wp_if. rewrite wrap32_b01.
    destruct (Z.eqb_spec p 0) as [Hp0 | Hp0]; destruct l0 as [|x r]; cbn [cells cellsO] in Hcl, Ocl;
      [| destruct Hcl as [Hne _]; subst p; exfalso; apply Hne; reflexivity
       | exfalso; apply Hp0; apply (f_equal Z.of_N) in Hcl; rewrite Z2N.id in Hcl by lia; exact Hcl |];
      cbn [Z.eqb Pos.eqb].
    + apply wp_app. eapply wp_mono; [| apply (Wn M F G rho s1' [] hp1 cE a b He5
                                               (fpreR_raise _ _ _ _ _ _ _ _ _ _ _ (length (c_locals c4)) _ _ Hi1' ltac:(lia)))].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_postR; [exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [| exact Gl1 | exact Gr3]. lia.
    + destruct Hcl as [_ [Hin [Hx Hr]]]. destruct Ocl as [_ [_ Or]]. unfold inb, payload in Hin.
      apply wp_app. eapply load_at_wpR; [exact Ekp' | lia | exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx. pose proof (fsR_rflat _ _ _ _ _ _ _ Rx) as Rx'.
      destruct (fresh_at (s_locals s1') c2 (flat te) cE Ht1' ltac:(rewrite E3; exact He3)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c2)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx') |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      apply wp_lget with (w := V32 p); [exact Ekp2 |].
      apply wp_load32; [exact Hp | change (s_mem (with_locals s1' ls2)) with (s_mem s1); lia |].
      rewrite N.add_0_r. change (s_mem (with_locals s1' ls2)) with (s_mem s1).
      set (q := ld (mem_bytes (s_mem s1)) (Z.to_N p) 4).
      destruct (fresh_vt_at ls2 c3 I32 cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite E4; exact He4)) as [w1 [Ew1 Tw1]].
      assert (Hk3 : (length (c_locals c3) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
      set (ls3 := lset ls2 (length (c_locals c3)) [V32 q]).
      assert (Hic : fpreR a b L db M cE Gs ((te, length (c_locals c2)) :: (YL te, length (c_locals c3)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c5)) hp1 (with_locals s1' ls3)).
      { eapply fpreR_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ w1 Ew1) by (rewrite Tw1; reflexivity). exact T2.
        - intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia). apply O2. lia.
        - rewrite (lslice_frame (length (c_locals c3)) ls2 ls3); [rewrite S2; exact Rx | apply frame_lset; [lia | exact Hk3] | lia].
        - cbn [nflat flat length]. rewrite (lslice_one _ _ (V32 q)) by (apply nth_error_lset1_same, Hk3).
          cbn [fsR]. split; [split; [apply ld4_range | exact Hr] | exact Or]. }
      apply wp_app. eapply wp_mono; [| apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE a b He6 Hic)].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_postR; [rewrite jc_comm; exact J | rewrite E7; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact Gr3]; [lia |].
      intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (exact Hk3 || lia). apply O2. lia.
  - (* an array *)
    destruct (fresh_vt I32 c1) as [kp c2] eqn:F2.
    destruct (fresh_vt I32 c2) as [kn c3] eqn:F3.
    destruct (fresh te c3) as [kh c4] eqn:F4.
    destruct (fresh (YV te) c4) as [kt c5] eqn:F5.
    destruct (cexp L db Gs Rs en c5) as [[[t1 cn] c6]|] eqn:En; [| discriminate].
    destruct (cexp L db Gs ((te, kh) :: (YV te, kt) :: Rs) ec c6) as [[[t2 ccd] c7]|] eqn:Ec; [| discriminate].
    destruct (jc t1 t2) as [t0|] eqn:J; [| discriminate].
    destruct (fresh t0 c7) as [k c8] eqn:F8.
    injection Hc as <- <- <-.
    unfold fresh_vt in F2, F3. unfold fresh in F4, F5, F8.
    injection F2 as <- E2. injection F3 as <- E3. injection F4 as <- E4. injection F5 as <- E5. injection F8 as <- E8.
    assert (X2 : ext c1 c2) by (rewrite <- E2; apply ext_fresh).
    assert (X3 : ext c2 c3) by (rewrite <- E3; apply ext_fresh).
    assert (X4 : ext c3 c4) by (rewrite <- E4; apply ext_fresh).
    assert (X5 : ext c4 c5) by (rewrite <- E5; apply ext_fresh).
    assert (X8 : ext c7 c8) by (rewrite <- E8; apply ext_fresh).
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHn En) as Wn. destruct (proj1 IHn _ _ _ _ _ _ En) as [Xn _].
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHc Ec) as Wc. destruct (proj1 IHc _ _ _ _ _ _ Ec) as [Xc _].
    assert (L2 : length (c_locals c2) = S (length (c_locals c1))) by (rewrite <- E2; cbn; rewrite length_app; cbn; lia).
    assert (L3 : length (c_locals c3) = S (length (c_locals c2))) by (rewrite <- E3; cbn; rewrite length_app; cbn; lia).
    assert (L4 : length (c_locals c4) = (length (c_locals c3) + nflat te)%nat) by (rewrite <- E4; cbn; rewrite length_app; reflexivity).
    assert (L5 : length (c_locals c5) = (length (c_locals c4) + 2)%nat) by (rewrite <- E5; cbn; rewrite length_app; reflexivity).
    pose proof (ext_length _ _ X1) as L01. pose proof (ext_length _ _ Xn) as L56. pose proof (ext_length _ _ Xc) as L67.
    intros M F G rho s st hp cE a b He Hi.
    assert (He7 : ext c7 cE) by (eapply ext_trans; eauto).
    assert (He6 : ext c6 cE) by (eapply ext_trans; eauto).
    assert (He5 : ext c5 cE) by (eapply ext_trans; eauto).
    assert (He4 : ext c4 cE) by (eapply ext_trans; eauto).
    assert (He3 : ext c3 cE) by (eapply ext_trans; eauto).
    assert (He2 : ext c2 cE) by (eapply ext_trans; eauto).
    assert (He1 : ext c1 cE) by (eapply ext_trans; eauto).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G rho s st hp cE a b He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [va [wsa [Eva [-> Ra]]]]]]].
    pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof Gr1 as [_ [_ [A1 _]]]. pose proof A1 as [g1 [_ [Hm1 [H81 [H321 _]]]]].
    destruct (fsR_vec _ _ _ _ _ _ _ Ra) as [p [cnt [l0 [-> [-> [Hp [Hcnt Har]]]]]]].
    destruct Har as [[Ecnt _] [Hin Hel]]. unfold inb in Hin.
    destruct (fresh_vt_at (s_locals s1) c2 I32 cE Ht1 ltac:(rewrite E3; exact He3)) as [w0 [Ew0 Tw0]].
    assert (Hk0 : (length (c_locals c2) < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    cbn [rev app]. apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
    set (sa := with_locals s1 (lset (s_locals s1) (length (c_locals c2)) [V32 cnt])).
    assert (Hia : fpreR a b L db M cE Gs Rs G rho (length (c_locals c1)) hp1 sa)
      by (eapply fpreR_setl; [exact Hi1 | lia | exact Ew0 | exact Tw0]).
    destruct (fresh_vt_at (s_locals sa) c1 I32 cE (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hia) ltac:(rewrite E2; exact He2)) as [w1 [Ew1 Tw1]].
    assert (Hk1 : (length (c_locals c1) < length (s_locals sa))%nat) by (apply nth_error_Some; congruence).
    apply wp_lset with (w := w1); [exact Ew1 | exact Tw1 |].
    set (s1' := with_locals sa (lset (s_locals sa) (length (c_locals c1)) [V32 p])).
    assert (Hi1' : fpreR a b L db M cE Gs Rs G rho (length (c_locals c1)) hp1 s1')
      by (eapply fpreR_setl; [exact Hia | lia | exact Ew1 | exact Tw1]).
    assert (Ekp : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 p)) by apply nth_error_lset1_same, Hk1.
    assert (Ekp' : nth_error (s_locals s1') (length (c_locals c1)) = Some (V32 (Z.of_N (Z.to_N p))))
      by (rewrite Z2N.id by lia; exact Ekp).
    assert (Ekn : nth_error (s_locals s1') (length (c_locals c2)) = Some (V32 cnt)).
    { unfold s1'. cbn [s_locals with_locals]. rewrite nth_error_lset1_other by (exact Hk1 || lia).
      unfold sa. cbn [s_locals with_locals]. apply nth_error_lset1_same, Hk0. }
    assert (Gl1 : grown (length (c_locals c1)) hp1 s1 hp1 s1').
    { change s1' with (with_locals s1 (s_locals s1')). apply grown_locals; [exact A1 |]. intros i Hi'. unfold s1', sa. cbn [s_locals with_locals].
      rewrite nth_error_lset1_other by (exact Hk1 || lia). apply nth_error_lset1_other; [exact Hk0 | lia]. }
    pose proof (fpreR_types _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1') as Ht1'.
    apply wp_eqz_local with (a := cnt); [exact Ekn | exact Hcnt |].
    apply wp_if. rewrite wrap32_b01.
    destruct l0 as [|x r]; cbn [length] in Ecnt; subst cnt; cbn [elems] in Hel.
    + cbn [Z.eqb Pos.eqb Z.of_nat].
      apply wp_app. eapply wp_mono; [| apply (Wn M F G rho s1' [] hp1 cE a b He6
                                               (fpreR_raise _ _ _ _ _ _ _ _ _ _ _ (length (c_locals c5)) _ _ Hi1' ltac:(lia)))].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_postR; [exact J | rewrite E8; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [| exact Gl1 | exact Gr3]. lia.
    + replace (Z.of_nat (S (length r)) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [Z.eqb Pos.eqb].
      destruct Hel as [Hx Hr].
      set (sz := msize te) in *.
      assert (Hsz : (sz <= sz * N.of_nat (length (x :: r)))%N) by (cbn [length]; nia).
      apply wp_app. eapply load_at_wpR_elt with (off := 0%N); [exact Ekp' | lia | rewrite N.add_0_r; exact Hx | exact Hm1 | exact H321 |].
      intros wsx Rx. pose proof (fsR_rflat _ _ _ _ _ _ _ Rx) as Rx'.
      destruct (fresh_at (s_locals s1') c3 (flat te) cE Ht1' ltac:(rewrite E4; exact He4)) as [Lk Tk].
      apply wp_app.
      apply (wp_bind M (exec F M) (nflat te) (length (c_locals c3)) wsx s1' []);
        [exact (rflat_length _ _ _ _ _ Rx') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rx') |].
      intros ls2 T2 O2 S2. cbn [app].
      assert (Ekp2 : nth_error ls2 (length (c_locals c1)) = Some (V32 p)) by (rewrite O2 by lia; exact Ekp).
      assert (Ekn2 : nth_error ls2 (length (c_locals c2)) = Some (V32 (Z.of_nat (S (length r))))) by (rewrite O2 by lia; exact Ekn).
      destruct (fresh_at ls2 c4 (flat (YV te)) cE ltac:(rewrite T2; exact Ht1') ltac:(rewrite <- E5 in He5; exact He5)) as [Lk5 Tk5].
      cbn [flat length] in Lk5, Tk5.
      destruct (nth_error ls2 (length (c_locals c4))) as [wa|] eqn:Ewa; [| apply nth_error_None in Ewa; lia].
      destruct (nth_error ls2 (S (length (c_locals c4)))) as [wb|] eqn:Ewb; [| apply nth_error_None in Ewb; lia].
      rewrite (lslice_two _ _ wa wb Ewa Ewb) in Tk5. cbn [map] in Tk5. injection Tk5 as Twa Twb.
      assert (Hl4 : (S (length (c_locals c4)) < length ls2)%nat) by (apply nth_error_Some; congruence).
      apply wp_add32 with (a := p); [exact Ekp2 | exact Hp | lia |].
      apply wp_lset with (w := wa); [exact Ewa | exact Twa |].
      set (q := wrap I32 (p + Z.of_N sz)).
      assert (Eq : q = p + Z.of_N sz) by (apply wrap_small; rewrite modulus32; cbn [length] in Hin; lia).
      apply wp_sub32 with (a := Z.of_nat (S (length r)));
        [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ekn2 | lia | lia |].
      apply wp_lset with (w := wb); [cbn [s_locals with_locals]; rewrite nth_error_lset1_other by lia; exact Ewb | exact Twb |].
      set (n1 := wrap I32 (Z.of_nat (S (length r)) - 1)).
      assert (En1 : n1 = Z.of_nat (length r)) by (unfold n1; rewrite wrap_small by (rewrite modulus32; lia); lia).
      set (ls3 := lset (lset ls2 (length (c_locals c4)) [V32 q]) (S (length (c_locals c4))) [V32 n1]).
      assert (O3 : forall i, (i < length (c_locals c4))%nat -> nth_error ls3 i = nth_error ls2 i).
      { intros i Hi'. unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia).
        apply nth_error_lset1_other; lia. }
      assert (Hic : fpreR a b L db M cE Gs ((te, length (c_locals c3)) :: (YV te, length (c_locals c4)) :: Rs) G
                      (x :: GL r :: rho) (length (c_locals c6)) hp1 (with_locals s1' ls3)).
      { eapply fpreR_bind2 with (n := length (c_locals c1)); [exact Hi1' | lia | lia | cbn [nflat flat length]; lia | | | |].
        - unfold ls3. rewrite (typeof_lset _ _ _ wb) by (rewrite ?nth_error_lset1_other by lia; first [exact Ewb | exact Twb]).
          rewrite (typeof_lset _ _ _ wa Ewa) by exact Twa. exact T2.
        - intros i Hi'. rewrite O3 by lia. apply O2. lia.
        - rewrite (lslice_ext ls3 ls2); [rewrite S2; exact Rx |]. intros i Hi'. apply O3. lia.
        - cbn [nflat flat length].
          rewrite (lslice_two _ _ (V32 q) (V32 n1)).
          + cbn [fsR]. rewrite Eq, En1. split; [lia |]. split; [lia |].
            replace (Z.to_N (p + Z.of_N sz)) with (Z.to_N p + sz)%N by lia.
            split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [length] in Hin; lia | exact Hr].
          + unfold ls3. rewrite nth_error_lset1_other by (rewrite ?lset1_length; lia). apply nth_error_lset1_same. lia.
          + unfold ls3. apply nth_error_lset1_same. rewrite lset1_length; lia. }
      apply wp_app. eapply wp_mono; [| apply (Wc M F G (x :: GL r :: rho) (with_locals s1' ls3) [] hp1 cE a b He7 Hic)].
      intros s3 st3 [Ht3 [hp3 [Gr3 [v3 [ws3 [Ev3 [-> R3]]]]]]].
      eapply branch_postR; [rewrite jc_comm; exact J | rewrite E8; exact He | lia | exact Ht3 | | cbn [geval]; rewrite Eva; exact Ev3 | exact R3].
      eapply grown_trans; [exact L01 | exact Gr1 |]. eapply grown_trans; [apply le_n | exact Gl1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact Gr3]; [lia |].
      intros i Hi'. rewrite O3 by lia. apply O2. lia.
Qed.

Print Assumptions matchl_simR.
