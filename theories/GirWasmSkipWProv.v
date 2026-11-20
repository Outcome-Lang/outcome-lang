(** * genw's prefix provenance: the generic composition (#257 items b, c)

    [GirWasmCarriedSuffixView.prefix_tables_v] for the skip path's prefix
    asks, for each next table [k] (descriptor [pt, ct], capacity
    [C_k = [pt, cap_hi tk pt ct)]): where its descriptor comes from
    ([tab_src]), its capacity below the top, the other tables' arrays and
    values outside [C_k], its own rows' payloads outside [C_k], and the
    outputs outside [C_k]. Here all of it but the first two from one fact
    about the definitions: at the end of the step's definitions the whole
    environment is row-relocatable-footprint ([fsR]) against [C_k], with
    [C_k] below the top ([fpreR], [defs_prov]); plus the arrays pairwise
    apart. So what is left for genw is [defs_prov] (the descriptor
    provenance and births of item b) and the apartness.

    - [cdefs_simR]: [fpreR] across definitions (the [fsR] companion of
      [GirWasmSim.cdefs_sim]): once a region is below the top and the
      environment is [fsR] against it, every later definition keeps it.
    - [fsR_tab_fsY]: an [fsR] table whose rows lie outside the region is
      [fsY] against it.
    - [fsR_tab_payloads]: an [fsR] table against its own capacity has its
      rows' payloads outside it ([arr_payloads_out]).
    - [prefix_tables_v_of_prov]: the composition, given the run of the
      outputs from the end of the definitions ([step_output_run_by]) and
      output types where [fsR] is [fsY] ([WasmLibRFoot.transparent]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFrame GirWasmLoopSim
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot
  GirWasmRFoot GirWasmRFootSim GirWasmRFootCons GirWasmRFootAll GirWasmRLibFoot WasmLibRFoot
  WasmRows WasmMergeV
  GirWasmCarried GirWasmCarriedLoad GirWasmCarriedLoadOwn GirWasmCarriedStep GirWasmCarriedSuffixTab GirWasmCarriedSuffixView
  GirWasmCarriedEntry GirWasmCarriedLoadClose
  WasmLib WasmLibStFoot WasmLibStRAll GirWasmCarriedStateful GirWasmSkipWStep.
From OC Require Static WasmMerge GirWasmTick.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** [fpreR] across definitions *)

Lemma cdefs_simR : forall L ds db Gs c Gs' code c',
  Forall (sime_r L db) ds -> mbound (length (c_locals c)) Gs -> cdefs L db Gs ds c = Some (Gs', code, c') ->
  mbound (length (c_locals c')) Gs' /\ ext c c' /\
  forall M F G s st hp cE a b, ext c' cE -> fpreR a b L db M cE Gs [] G [] (length (c_locals c)) hp s ->
    wp M (exec F M) code s st (fun s' st' => st' = st /\ exists hp', grown (length (c_locals c)) hp s hp' s' /\
       exists G', run_defs G ds = Some G' /\ fpreR a b L db M cE Gs' [] G' [] (length (c_locals c')) hp' s').
Proof.
  intros L ds. induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hok BG Hc.
  - cbn in Hc. injection Hc as <- <- <-. split; [exact BG |]. split; [apply ext_refl |].
    intros M F G s st hp cE a b He Hi. apply wp_nil. split; [reflexivity |]. exists hp.
    split; [apply grown_refl, (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi) |]. exists G. split; [reflexivity | exact Hi].
  - inversion Hok as [| ? ? Hd Hds]; subst.
    cbn [cdefs] in Hc.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs L db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    pose proof (sime_f_full _ _ _ _ _ _ _ _ _ Hd E1) as W1. destruct (proj1 Hd _ _ _ _ _ _ E1) as [X1 _].
    assert (L01 : (length (c_locals c) <= length (c_locals c1))%nat) by (apply ext_length, X1).
    assert (BG' : mbound (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))))
                         (Gs ++ [(t, length (c_locals c1))])).
    { cbn. rewrite length_app. apply mbound_app; [eapply mbound_mono; [| exact BG]; lia | constructor; [cbn; unfold nflat; lia | constructor]]. }
    destruct (IH _ _ _ Gs2 codes c3 Hds BG' E2) as [B2 [X2 W2]].
    assert (X12 : ext c1 (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) by apply ext_fresh.
    split; [exact B2 |]. split; [eapply ext_trans; [exact X1 | eapply ext_trans; [exact X12 | exact X2]] |].
    intros M F G s st hp cE a b He Hi.
    assert (He2 : ext (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) cE)
      by (eapply ext_trans; [exact X2 | exact He]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    apply wp_app. eapply wp_mono; [| apply (W1 M F G [] s st hp cE a b He1 Hi)].
    intros s1 st1 [Ht1 [hp1 [Gr1 [v [ws [Ev [-> Rv]]]]]]].
    pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi L01 Ht1 Gr1) as Hi1.
    pose proof (fsR_rflat _ _ _ _ _ _ _ Rv) as Rv'.
    destruct (fresh_at (s_locals s1) c1 (flat t) cE Ht1 He2) as [Lk Tk].
    apply wp_app.
    apply (wp_bind M (exec F M) (nflat t) (length (c_locals c1)) ws s1 st);
      [exact (rflat_length _ _ _ _ _ Rv') | exact Lk | unfold nflat; rewrite Tk; symmetry; exact (rflat_shape _ _ _ _ _ Rv') |].
    intros ls2 T2 O2 S2.
    assert (F2 : frame (length (c_locals c1)) (s_locals s1) ls2) by (intros i Hi'; apply O2; lia).
    assert (Hi2 : fpreR a b L db M cE (Gs ++ [(t, length (c_locals c1))]) [] (G ++ [v]) []
                    (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)))) hp1 (with_locals s1 ls2)).
    { replace (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))))
        with (length (c_locals c1) + nflat t)%nat by (cbn; rewrite length_app; reflexivity).
      apply fpreR_bindg' with (n := length (c_locals c1)); [exact Hi1 | lia | exact T2 | exact F2 |].
      rewrite S2. exact Rv. }
    eapply wp_mono; [| apply (W2 M F (G ++ [v]) (with_locals s1 ls2) st hp1 cE a b He Hi2)].
    intros s3 st3 [-> [hp3 [Gr3 [G' [Ed Hi3]]]]].
    split; [reflexivity |]. exists hp3. split.
    + eapply grown_trans; [exact L01 | exact Gr1 |].
      eapply grown_trans; [| apply grown_locals; [exact (fpreR_arena _ _ _ _ _ _ _ _ _ _ _ _ _ Hi1) | exact F2] | exact Gr3].
      cbn. rewrite length_app. lia.
    + exists G'. split; [cbn; rewrite Ev; exact Ed | exact Hi3].
Qed.

(** ** A table's flat rows: from [fsR] to [fsY] and to its payloads *)

Lemma rrow_rY_fields : forall a b m lim ts q off l, forallb WasmRows.flat_col ts = true ->
  flds (fun t q' v => rmem m lim t q' v /\ sfld a b m t q' v) ts q off l ->
  outs a b (q + off) (fend ts off - off) ->
  flds (rY a b m lim) ts q off l.
Proof.
  induction ts as [|t ts IH]; intros q off l Fl R O; destruct l as [|v l]; cbn [flds] in *; try contradiction; try exact I.
  cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fl].
  destruct R as [[Rv Sv] Rl]. cbn [fend fold_left] in O.
  fold (fend ts (up (galign t) off + msize t)) in O.
  pose proof (fend_ge ts (up (galign t) off + msize t)) as End.
  pose proof (up_ge (galign t) off (galign_pos t)) as Up.
  split.
  - assert (Ot : outs a b (q + up (galign t) off) (msize t)).
    { eapply outs_sub; [| | exact O]; lia. }
    destruct t; try discriminate; destruct v; cbn [rY rmem sfld msize] in *; try contradiction; try exact I.
    + split; [exact Rv | exact Ot].
    + split; [exact Rv | exact Ot].
    + split; [exact Rv |]. split; [exact Ot | exact Sv].
  - apply (IH q _ l Fl Rl). eapply outs_sub; [| | exact O]; lia.
Qed.

(** The tables are rows of [tab_ty tk]: fields of flat columns. *)
Lemma tab_ty_flat_row : forall tk, forallb GirWasm.flat_col tk = true -> GirWasmRFoot.flat_row (tab_ty tk) = true.
Proof.
  intros tk H. unfold tab_ty. cbn [GirWasmRFoot.flat_row]. rewrite forallb_forall in H |- *. intros t Hin.
  apply in_map_iff in Hin as [u [<- Hin]]. specialize (H u Hin). destruct u; try discriminate; reflexivity.
Qed.

Lemma tab_ty_flat_cols' : forall tys, forallb GirWasm.flat_col tys = true ->
  forallb WasmRows.flat_col (map ty_gty tys) = true.
Proof.
  intros tys F. rewrite forallb_forall in F |- *. intros t Hin.
  apply in_map_iff in Hin as [u [<- Hin]]. specialize (F u Hin).
  destruct u; try discriminate; reflexivity.
Qed.

Theorem fsR_tab_fsY : forall a b m lim tk pt ct v, forallb GirWasm.flat_col tk = true ->
  fsR a b m lim (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  outs a b (Z.to_N pt) (cap_hi tk pt ct - Z.to_N pt) ->
  fsY a b m lim (YA (tab_ty tk)) [V32 pt; V32 ct] v.
Proof.
  intros a b m lim tk pt ct v Fl H O.
  assert (Rows : forall l, arr (relt a b m lim (tab_ty tk) (rR a b m lim (tab_ty tk))) (msize (tab_ty tk)) lim (Z.to_N pt) ct l ->
    arr (rY a b m lim (tab_ty tk)) (msize (tab_ty tk)) lim (Z.to_N pt) ct l).
  { intros l [[Hc C32] [Ib E]]. split; [split; assumption |]. split; [exact Ib |].
    apply WasmMergeV.elems_intro. intros j x Ej.
    pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ E Ej) as Rx.
    unfold relt in Rx. rewrite (tab_ty_flat_row _ Fl) in Rx.
    assert (Hj : (j < List.length l)%nat) by (apply nth_error_Some; congruence).
    unfold tab_ty in Rx |- *. destruct x; cbn [rrow] in Rx; try contradiction. cbn [rY].
    pose proof (WasmMerge.msize_YT_fend (map ty_gty tk)) as Sz.
    change (GirWasmProof.fend (map ty_gty tk) 0 <= msize (YT (map ty_gty tk))) in Sz.
    apply (rrow_rY_fields a b m lim _ _ 0 l0 (tab_ty_flat_cols' _ Fl) Rx).
    rewrite N.add_0_r, N.sub_0_r.
    eapply outs_sub; [| | exact O].
    - nia.
    - unfold cap_hi, tab_ty. rewrite Hc, GirWasmTick.ZN_nat.
      assert (Hj1 : (N.of_nat j + 1 <= N.of_nat (List.length l))%N) by lia.
      assert (Hm : ((N.of_nat j + 1) * msize (YT (map ty_gty tk)) <= N.of_nat (List.length l) * msize (YT (map ty_gty tk)))%N)
        by (apply N.mul_le_mono_r; exact Hj1).
      lia. }
  destruct v; cbn [fsR fsY] in H |- *; try contradiction;
    (destruct H as [Pa [Pc A]]; split; [exact Pa |]; split; [exact Pc | exact (Rows _ A)]).
Qed.

Theorem fsR_tab_payloads : forall m lim tk pt ct v, forallb GirWasm.flat_col tk = true ->
  fsR (Z.to_N pt) (cap_hi tk pt ct) m lim (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  arr_payloads_out m tk pt ct (List.length (rows_of v)).
Proof.
  intros m lim tk pt ct v Fl H.
  assert (A : exists l, rows_of v = l /\
    arr (relt (Z.to_N pt) (cap_hi tk pt ct) m lim (tab_ty tk) (rR (Z.to_N pt) (cap_hi tk pt ct) m lim (tab_ty tk)))
      (msize (tab_ty tk)) lim (Z.to_N pt) ct l).
  { destruct v; cbn [fsR rows_of] in H |- *; try contradiction; (exists l; split; [reflexivity | exact (proj2 (proj2 H))]). }
  destruct A as [l [El [_ [_ E]]]]. rewrite El.
  unfold arr_payloads_out. intros i o x Hi Ho. cbv zeta. intros Hx.
  destruct (nth_error l i) as [r|] eqn:Er; [| apply nth_error_None in Er; lia].
  pose proof (GirWasmLoopSim.elems_nth _ _ _ _ _ _ E Er) as Rr.
  unfold relt in Rr. rewrite (tab_ty_flat_row _ Fl) in Rr.
  unfold str_offs in Ho. apply in_map_iff in Ho as [[t q] [Eq Hq]]. cbn in Eq. subst q.
  apply filter_In in Hq as [Hq T]. destruct t; try discriminate.
  apply In_nth_error in Hq as [j Hj]. apply Static.nth_error_combine2 in Hj as [Et Eo].
  assert (Em : nth_error (map ty_gty tk) j = Some YS) by (rewrite nth_error_map, Et; reflexivity).
  unfold tab_ty in Rr. destruct r; cbn [rrow] in Rr; try contradiction.
  destruct (flds_nth _ _ _ _ _ _ _ _ Rr Em Eo) as [w [Ew [Rw Sw]]].
  destruct w; cbn [rmem sfld] in Rw, Sw; try contradiction.
  destruct Rw as [Ib [Str Len]].
  replace (Z.to_N pt + N.of_nat i * msize (YT (map ty_gty tk))) with (Z.to_N pt + msize (tab_ty tk) * N.of_nat i)
    in Sw, Len by (unfold tab_ty; lia).
  rewrite Len, GirWasmTick.ZN_nat in Hx.
  destruct (Sw x ltac:(lia) ltac:(lia)); lia.
Qed.

(** ** The outputs' run, for any generator

    [GirWasmCarriedStateTrace.step_output_run] at [step_pre_by]: the
    definitions end in a state [sd] (top [hd]), from which the outputs'
    code runs to the prefix's end. *)

Theorem step_output_run_by {gen rep} : forall L q p F s st G,
  lib_ok alloc L -> step_pre_by gen rep L q -> plan_static L q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  exists sd hd,
    minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
      (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hd sd /\
    seq (step (si_module q) (exec F (si_module q))) (cp_ce p) sd [] = ONormal s st.
Proof.
  intros L q p F s st G Lib Pre Static Reach Rd.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & X2 & Hd & He &
    Defs & Exps & Mod & Start & B & Y & Flat & Code & DataTail).
  pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & Bound & Gap & _).
  unfold step_reached in Reach.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Reach) as (s0 & st0 & Ri & Rp).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (step_input_wp L q p F Pre Static) Ri)
    as (-> & Ty & Globals & Own & Data & FH & FG).
  assert (Gap' : si_top q <= N.of_nat (si_base q) <= si_hp q).
  { split; [exact Gap |]. rewrite Nat2N.inj_add in Bound. lia. }
  pose proof (proj1 Own) as (hp0 & g10 & tl0 & Eg0 & A0 & Bnd0 & _).
  rewrite Globals in Eg0. unfold si_globals in Eg0. injection Eg0 as Eh0 Eg10 Etl0.
  apply N2Z.inj in Eh0, Eg10. subst hp0 g10 tl0.
  pose proof (carried_prologue_wp L (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
    (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p)
    (cp_c p) (cp_cE p) (si_hp q) (si_top q) (N.of_nat (si_base q)) (si_tail q) s0 []
    Tabs Fresh X Mod Ty Globals Own FlatS Start Data Gap' B Y FH FG) as P0.
  unfold cp_prefix in Rp.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Rp) as (s1 & st1 & Rpro & Rrest).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ P0 Rpro) as (-> & G1 & C1 & Pa & Pb & Other).
  pose proof (proj1 Pa) as Inv1.
  assert (BG : mbound (List.length (c_locals (cp_c p))) (cp_Gi p ++ cp_Gt p))
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Inv1))))))).
  assert (Sims : Forall (fun e => forall c t code c',
    cexp L (heap_base (List.length (si_sts q))) (cp_Gs p) [] e c = Some (t, code, c') ->
    sim L (heap_base (List.length (si_sts q))) (cp_Gs p) [] e c t code c') (cp_es p)).
  { apply Forall_forall. intros e InE. apply sim_all_ok; [exact Lib |].
    exact (proj1 (forallb_forall _ _) He e InE). }
  destruct (cexps_sim _ _ _ _ _ _ _ _ _ Sims Exps) as [Xout Wout].
  assert (Ext1 : ext (cp_c1 p) (cp_cE p)) by (eapply ext_trans; eassumption).
  destruct (cdefs_sim L okA (fun e db H => sim_all_ok L Lib db e H)
    _ _ _ _ _ _ _ Hd BG Defs) as [_ [_ Wdefs]].
  destruct (cl_run_app _ _ _ _ _ _ _ _ Rrest) as (sd & std & Rdefs & Routs).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wdefs (si_module q) F
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) s1 [] (si_hp q) (cp_cE p) Ext1 Inv1) Rdefs)
    as (-> & hd & Gd & GD & RGD & ID).
  assert (EqG : GD = G) by congruence. rewrite EqG in ID.
  exists sd, hd. auto.
Qed.

(** ** The composition *)

(** Table [k]'s provenance at the end of the definitions (state [sd], top
    [hd]): its descriptor's source, and the definitions' environment
    [fsR] against its capacity, which is below the top. *)
Definition defs_prov L q p G sd hd k tk pt ct : Prop :=
  tab_src q k pt ct /\
  fpreR (Z.to_N pt) (cap_hi tk pt ct) L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hd sd.

Lemma tab_arr_fsR : forall a b m lim q p G s k tk pt ct v,
  fenvR a b m lim (s_locals s) (cp_Gs p) G -> tab_arr q p G s k tk pt ct v ->
  fsR a b m lim (YA (tab_ty tk)) [V32 pt; V32 ct] v.
Proof.
  intros a b m lim q p G s k tk pt ct v Env (St & i & lk & Ti & Si & Sl & Vi).
  destruct (fenvR_nth _ _ _ _ _ _ _ _ _ Env Si) as (v0 & E0 & R0).
  rewrite Vi in E0. injection E0 as <-. cbn [fst snd] in R0.
  change (nflat (YA (tab_ty tk))) with 2%nat in R0. rewrite Sl in R0. exact R0.
Qed.

Theorem prefix_tables_v_of_prov : forall L, lib_ok alloc L -> lib_okR alloc L ->
  forall q p F s st hp G vs ws sd hd,
  plan_static L q p -> forallb (forallb GirWasm.flat_col) (si_sts q) = true ->
  forallb transparent (cp_ts p) = true ->
  seq (step (si_module q) (exec F (si_module q))) (cp_ce p) sd [] = ONormal s st ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  (forall k tk pt ct v, tab_arr q p G s k tk pt ct v -> defs_prov L q p G sd hd k tk pt ct) ->
  (forall k tk pt ct v k' tk' pt' ct' v', tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' ->
     k' <> k -> outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt')) ->
  prefix_tables_v q p G vs ws s hp.
Proof.
  intros L Lib LibR q p F s st hp G vs ws sd hd Static FlatS Tr Run Ev Stack Inv Prov Apart
    k tk pt ct v Tab.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X2 & _ & He & _ & Exps & _).
  destruct (Prov k tk pt ct v Tab) as [Src Pre].
  assert (Sims : Forall (sime_r L (heap_base (List.length (si_sts q)))) (cp_es p)).
  { apply Forall_forall. intros e InE. apply sime_r_all; [exact Lib | exact LibR |].
    exact (proj1 (forallb_forall _ _) He e InE). }
  destruct (cexps_simR _ _ _ _ _ _ _ _ _ Sims Exps) as [_ W].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W (si_module q) F G [] sd [] hd (cp_cE p) _ _ X2 Pre) Run)
    as (Ty & hp' & Gr & vs' & wss & Ev' & Stack' & Fs).
  assert (Eh : hp' = hp)
    by (eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv)]).
  subst hp'.
  rewrite Ev in Ev'. injection Ev' as <-.
  rewrite app_nil_r in Stack'. subst st.
  assert (Ew : wss = ws).
  { apply (f_equal (@rev val)) in Stack'. rewrite !rev_involutive in Stack'. exact (eq_sym Stack'). }
  subst wss.
  pose proof (fpreR_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pre (le_n _) Ty Gr) as PreS.
  destruct PreS as (_ & Hb & _ & Env & _).
  assert (Flk : forall k0 tk0, nth_error (si_sts q) k0 = Some tk0 -> forallb GirWasm.flat_col tk0 = true).
  { intros k0 tk0 E. rewrite forallb_forall in FlatS. exact (FlatS tk0 (nth_error_In _ _ E)). }
  split; [exact Src |]. split; [exact Hb |]. split.
  - intros k' tk' pt' ct' v' Ne Tab'. split; [exact (Apart _ _ _ _ _ _ _ _ _ _ Tab Tab' Ne) |].
    apply fsR_tab_fsY; [exact (Flk k' tk' (proj1 Tab')) | exact (tab_arr_fsR _ _ _ _ _ _ _ _ _ _ _ _ _ Env Tab') |].
    exact (Apart _ _ _ _ _ _ _ _ _ _ Tab Tab' Ne).
  - split.
    + apply (fsR_tab_payloads _ hp); [exact (Flk k tk (proj1 Tab)) |].
      exact (tab_arr_fsR _ _ _ _ _ _ _ _ _ _ _ _ _ Env Tab).
    + exact (fsRs_fsYs_tr _ _ _ _ _ _ _ Tr Fs).
Qed.

Timeout 300 Print Assumptions cdefs_simR.
Timeout 300 Print Assumptions fsR_tab_fsY.
Timeout 300 Print Assumptions fsR_tab_payloads.
Timeout 300 Print Assumptions step_output_run_by.
Timeout 300 Print Assumptions prefix_tables_v_of_prov.

(** ** For genw: [step_prefix_tables_w] from the definitions' provenance

    The Section hypothesis of [GirWasmEndToEndW] and [GirWasmEndToEndWLoad]
    follows from [defs_prov_w] at the end of genw's definitions: the
    outputs' types transparent, each next table's [defs_prov], and the
    next tables' arrays pairwise apart. *)
Definition defs_prov_w q p G sd hd s : Prop :=
  forallb transparent (cp_ts p) = true /\
  (forall k tk pt ct v, tab_arr q p G s k tk pt ct v -> defs_prov proved_lib_st q p G sd hd k tk pt ct) /\
  (forall k tk pt ct v k' tk' pt' ct' v', tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' ->
     k' <> k -> outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt')).

Theorem step_prefix_tables_w_of_prov :
  (forall q p F s st G sd hd, step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
     step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
     run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
     minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
       (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hd sd ->
     seq (step (si_module q) (exec F (si_module q))) (cp_ce p) sd [] = ONormal s st ->
     defs_prov_w q p G sd hd s) ->
  forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.
Proof.
  intros Prov q p F s st hp G vs ws Pre Static Reach Rd Ev Stack Inv.
  destruct (step_output_run_by proved_lib_st q p F s st G proved_lib_st_ok Pre Static Reach Rd)
    as (sd & hd & InvD & RunOut).
  destruct (Prov q p F s st G sd hd Pre Static Reach Rd InvD RunOut) as (Tr & Each & Apart).
  pose proof Pre as (_ & _ & _ & _ & FlatS & _).
  exact (prefix_tables_v_of_prov proved_lib_st proved_lib_st_ok proved_lib_st_okR q p F s st hp G vs ws sd hd
    Static FlatS Tr RunOut Ev Stack Inv Each Apart).
Qed.

Timeout 300 Print Assumptions step_prefix_tables_w_of_prov.
