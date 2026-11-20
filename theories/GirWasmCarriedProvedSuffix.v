(** * The carried step's suffix under [proved_lib]

    [GirWasmCarriedProvedStep.proved_step_stateless]: under [proved_lib]
    the step has no table, so its suffix is the row-results epilogue only
    (the record of the outputs, [rows_epi]; no table result, no header
    write). This file proves [step_suffix_save] for [proved_lib] from the
    footprint output code ([GirWasmFootOutCode]) and the prefix's frame
    (local 0 and the globals' tail survive the input and prefix code), and
    closes [step_gst_sound] for [proved_lib]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import GirWasmKeepViewObl Types Order Expr Rules Plan Gir GirGen GirFrame WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll GirWasmFootUnion GirWasmFootOut GirWasmLibFoot
  GirWasmCarried GirWasmCarriedImg GirWasmCarriedInput GirWasmCarriedOwn GirWasmCarriedEntry GirWasmCarriedPrefix
  GirWasmCarriedScanValue GirWasmCarriedStepObl GirWasmCarriedKeepMem GirWasmCarriedKeepTrack GirWasmCarriedKeepRun
  GirWasmCarriedStep GirWasmCarriedLoadObl GirWasmCarriedProvedStep GirWasmFootOutCode WasmLib WasmLibFoot
  GirWasmCarriedLib GirWasmCons GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmWrites.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** The input code keeps local 0 (the inputs' base). *)
Theorem encoded_input_local0_wp : forall M F schemas facts b img hp m g Gi ip c0 cE fn,
  in_globals 0 schemas (GirWasm.mk_cst [I32] [] []) = (Gi, ip, c0) ->
  ext c0 cE -> fn_locals fn = skipn 1 (c_locals cE) ->
  arena g m hp -> encode_rels schemas facts b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp ->
  wp M (exec F M) ip (mk_state (call_locals fn [V32 (Z.of_nat b)]) g m) []
    (fun s _ => lv s 0 (V32 (Z.of_nat b))).
Proof.
  intros M F schemas facts b img hp m g Gi ip c0 cE fn InG X Locals A Enc Agree Bound.
  destruct (in_globals_static _ _ _ _ _ _ InG) as [Ec0 [LG NG]].
  destruct X as [[sfx Esfx] Xrest]. rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
  set (s0 := mk_state (call_locals fn [V32 (Z.of_nat b)]) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE).
  { change (map typeof (call_locals fn [V32 (Z.of_nat b)]) = c_locals cE).
    unfold call_locals. rewrite map_app, typeof_defaults, Locals, Esfx. reflexivity. }
  assert (Ty0 : map typeof (s_locals s0) = c_locals (GirWasm.mk_cst [I32] [] []) ++
    repeat I32 (2 * List.length schemas) ++ sfx) by (rewrite T0, Esfx; reflexivity).
  destruct (fresh_types (s_locals s0) (GirWasm.mk_cst [I32] [] []) (repeat I32 (2 * List.length schemas)) sfx Ty0)
    as [LocBound SliceTy]. rewrite repeat_length in LocBound, SliceTy.
  assert (Hbl : (b + List.length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_fsY m (N.to_nat hp) 0 (N.of_nat b) schemas facts b img Enc Agree Hbl (N.le_refl _))
    as (hsc & Lh & Lf & Headers & Reps).
  pose proof A as (gt & Eg & Size & H8 & H32 & Pg).
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  apply (in_globals_wp M (exec F M) schemas 0 (GirWasm.mk_cst [I32] [] []) Gi ip c0 s0 [] _ (Z.of_nat b) hs InG).
  - reflexivity.
  - lia.
  - cbn. lia.
  - exact LocBound.
  - exact SliceTy.
  - unfold hs. rewrite length_map. exact Lh.
  - intros j pc Ej. unfold hs in Ej. rewrite nth_error_map in Ej.
    destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| discriminate]. injection Ej as <-.
    destruct (Headers j pcn Ejn) as [E0 [E4 Rest]]. cbn [s0 s_mem fst snd].
    replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j))) with (N.of_nat (b + 8 * j)) by lia.
    replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4)) with (N.of_nat (b + 8 * j + 4)) by lia.
    assert (J : (j < List.length schemas)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
    assert (Img : (8 * List.length schemas <= List.length img)%nat)
      by (destruct (encode_rels_bounds _ _ _ _ Enc); lia).
    split; [unfold mem_size in *; lia | auto].
  - intros ls1 Types Outside Slice. unfold lv. cbn [with_locals s_locals].
    rewrite (Outside 0%nat) by (left; cbn; lia). reflexivity.
Qed.

Lemma input_local0 {gen rep} : forall L q p F, step_pre_by gen rep L q -> plan_static L q p ->
  wp (si_module q) (exec F (si_module q)) (cp_ip p) (entry_state q p)
    [] (fun s _ => lv s 0 (V32 (Z.of_nat (si_base q)))).
Proof.
  intros L q p F Pre Static.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as [Step [Input Rest]].
  pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct.
  pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
  assert (X0 : ext (cp_c0 p) (cp_cE p)).
  { eapply ext_trans; [| exact X]. apply (ext_trans (cp_c0 p) (cp_ct p) (cp_c p)).
    - rewrite Ct. apply ext_fresh.
    - rewrite Cc. apply ext_fresh. }
  pose proof Pre as (_ & _ & _ & [Owned Self] & _ & Enc & Agree & Bound & Gap & Semantic).
  pose proof (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tables).
  unfold si_globals in Globals. injection Globals as Eh _ _. apply N2Z.inj in Eh. subst hp.
  pose proof (entry_state_types L q p Static) as T0.
  assert (L0 : nth_error (s_locals (entry_state q p)) 0 = Some (V32 (Z.of_nat (si_base q)))).
  { rewrite (entry_state_local L q p 0 Static); [reflexivity |].
    intros I. pose proof (proj2 (cp_kps_typed L q p Static 0 I)). lia. }
  destruct (entry_state_parts q p) as [EG EM].
  rewrite (state_eta (entry_state q p)), EG, EM.
  eapply wp_mono; [| exact (encoded_input_wp_at (si_module q) F (si_ins q) (si_facts q) (si_base q) (si_image q)
      (si_hp q) (si_mem q) (si_globals q) (cp_Gi p) (cp_ip p) (cp_c0 p) (cp_cE p) (s_locals (entry_state q p))
      0 (N.of_nat (si_base q)) Input X0 T0 L0 A Enc Agree Bound (N.le_refl _))].
  intros s st (_ & _ & _ & _ & _ & Out). unfold lv. rewrite (Out 0%nat ltac:(left; lia)). exact L0.
Qed.

(** The prefix keeps local 0 and the globals' tail (no table: the
    prologue is empty, and the prefix simulation frames them). *)
Lemma proved_prefix_frame : forall q p F s st,
  step_pre proved_lib q -> plan_static proved_lib q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  lv s 0 (V32 (Z.of_nat (si_base q))) /\ tl (s_globals s) = V32 (Z.of_N (si_top q)) :: si_tail q /\
  exists hpx, nth_error (s_globals s) 0 = Some (V32 (Z.of_N hpx)) /\ si_hp q <= hpx.
Proof.
  intros q p F s st Pre Static Reach.
  pose proof (proved_step_stateless q p Pre Static) as E0.
  assert (W : wp (si_module q) (exec F (si_module q)) (cp_ip p ++ cp_prefix p)
    (entry_state q p) []
    (fun s' _ => lv s' 0 (V32 (Z.of_nat (si_base q))) /\ tl (s_globals s') = V32 (Z.of_N (si_top q)) :: si_tail q /\
       exists hpx, nth_error (s_globals s') 0 = Some (V32 (Z.of_N hpx)) /\ si_hp q <= hpx)).
  { apply wp_app.
    eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ (step_input_wp proved_lib q p F Pre Static)
      (input_local0 proved_lib q p F Pre Static))].
    intros s0 st0 [Ready L0].
    pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps & Mod & Start & B & Y & Flat & Code & DataTail).
    pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & Bound & Gap & _).
    destruct Ready as (-> & Ty & Globals & Own & Data & FH & FG).
    assert (Gap' : si_top q <= N.of_nat (si_base q) <= si_hp q).
    { split; [exact Gap |]. rewrite Nat2N.inj_add in Bound. lia. }
    pose proof (carried_prologue_wp proved_lib (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
      (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p) (cp_c p) (cp_cE p)
      (si_hp q) (si_top q) (N.of_nat (si_base q)) (si_tail q) s0 [] Tabs Fresh X Mod Ty Globals Own FlatS
      Start Data Gap' B Y FH FG) as P0.
    assert (Epro : cp_tp p ++ counts_pro 0 (cp_ks p) = []).
    { rewrite E0 in Tabs, Fresh. cbn [tab_globals] in Tabs. injection Tabs as _ Etp _.
      cbn [List.length fresh_i32s] in Fresh. injection Fresh as Eks _. rewrite <- Etp, <- Eks. reflexivity. }
    assert (Lc : (1 <= List.length (c_locals (cp_c p)))%nat).
    { destruct Code as [_ [Input _]].
      destruct (in_globals_static _ _ _ _ _ _ Input) as [Ec0 _].
      pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct.
      pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
      rewrite Cc, Ct, Ec0. cbn [c_locals]. rewrite !length_app. cbn [List.length]. lia. }
    rewrite Epro in P0. unfold wp in P0. cbn [seq] in P0.
    destruct P0 as (_ & _ & C0 & Pa & Pb & _).
    assert (BG : mbound (List.length (c_locals (cp_c p))) (cp_Gi p ++ cp_Gt p))
      by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Pa)))))))).
    unfold cp_prefix. rewrite Epro. cbn [app].
    eapply wp_mono; [| exact (carried_prefix_sim proved_lib (heap_base (List.length (si_sts q)))
      (gp_defs (gk_step (si_gc q))) (cp_es p) (cp_Gi p ++ cp_Gt p) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p)
      (cp_ts p) (cp_ce p) (cp_c2 p) proved_lib_ok proved_lib_okF Hd He BG Defs Exps (si_module q) F
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) s0 [] (si_hp q) (cp_cE p) (si_sts q) (si_rows q)
      (si_top q) (N.of_nat (si_base q)) X2 C0 Pa Pb)].
    intros s' st' (hp' & G' & vs & ws & _ & _ & _ & [Fr [Gt [A' [_ Le']]]] & _).
    split; [| split].
    - unfold lv. rewrite (Fr 0%nat Lc). exact L0.
    - rewrite Gt, Globals. reflexivity.
    - pose proof A' as (g' & Eg' & _). exists hp'. rewrite Eg'. split; [reflexivity | exact Le']. }
  unfold step_reached in Reach. unfold wp in W. rewrite Reach in W. exact W.
Qed.

(** ** The suffix: bookkeeping of the compiler's scratch locals *)

Lemma fresh_vt_eq : forall t c k c', fresh_vt t c = (k, c') ->
  k = List.length (c_locals c) /\ c_locals c' = c_locals c ++ [t].
Proof. intros t c k c' H. unfold fresh_vt in H. injection H as <- <-. split; reflexivity. Qed.

Lemma mk_record_ext : forall ts c mk c', mk_record ts c = (mk, c') -> ext c c'.
Proof.
  intros ts c mk c' H. unfold mk_record in H. destruct (fresh_many ts c) as [ks c1] eqn:Ef.
  unfold fresh_vt in H. injection H as _ <-.
  destruct (fresh_many_ext _ _ _ _ Ef) as [X1 _]. eapply ext_trans; [exact X1 | apply ext_fresh].
Qed.

Lemma rows_epi_inv : forall kr ts outs c epi kh c',
  rows_epi kr ts outs c = Some (epi, kh, c') ->
  forallb out_ok (combine ts outs) = true /\ kh = List.length (c_locals c) /\
  c_locals c' = c_locals c ++ [I32; I32; I32; I32; I32; I64; I64] /\
  epi = alloc_into (8 * N.of_nat (List.length outs)) kh ++
        outs_code kr kh (kh + 1) (kh + 2) (kh + 3) (kh + 4) (kh + 5) (kh + 6) 0
          (firstn (List.length outs) ts) (offsets 0 ts) outs.
Proof.
  intros kr ts outs c epi kh c' H. unfold rows_epi in H.
  destruct (Nat.leb (List.length outs) (List.length ts) && forallb out_ok (combine ts outs)) eqn:Ok; [| discriminate].
  apply andb_true_iff in Ok as [_ Ok]. unfold fresh_vt in H. cbn [c_locals c_data c_insts] in H.
  injection H as Ee Ek Ec. split; [exact Ok |]. split; [symmetry; exact Ek |].
  split; [rewrite <- Ec; cbn [c_locals]; rewrite <- !app_assoc; reflexivity |].
  rewrite <- Ee, <- Ek. rewrite !length_app. cbn [List.length].
  repeat rewrite <- Nat.add_assoc. reflexivity.
Qed.

Lemma ext_nth : forall c c' k t, ext c c' -> nth_error (c_locals c) k = Some t -> nth_error (c_locals c') k = Some t.
Proof.
  intros c c' k t [[sfx E] _] H. rewrite E. rewrite nth_error_app1; [exact H |].
  apply nth_error_Some. congruence.
Qed.

Lemma lv_i32 : forall s cF k, map typeof (s_locals s) = cF -> nth_error cF k = Some I32 -> exists z, lv s k (V32 z).
Proof.
  intros s cF k E H. destruct (ltyp s cF k I32 E H) as [w [K T]].
  destruct w as [z|z]; [exists z; exact K | discriminate].
Qed.

Lemma unrows_w_eq : forall v, unrows v = unrows_w v.
Proof. intros [| | | | | | | l | | | ]; reflexivity. Qed.

Lemma cp_c_pos : forall L q p, plan_static L q p -> (1 <= List.length (c_locals (cp_c p)))%nat.
Proof.
  intros L q p Static.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as [_ [Input _]].
  destruct (in_globals_static _ _ _ _ _ _ Input) as [Ec0 _].
  pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct.
  pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
  rewrite Cc, Ct, Ec0. cbn [c_locals]. rewrite !length_app. cbn [List.length]. lia.
Qed.

Definition suffix_post q p (s' : state) (st' : list val) : Prop :=
  st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\ suffix_bound q p rd rows h hp s'.

(** ** [step_suffix_save] for [proved_lib] *)
Theorem proved_step_suffix_save : pinsrows_frame proved_lib -> pinsrows_frameF proved_lib ->
  forall q p F s st, step_pre proved_lib q -> plan_static proved_lib q p -> prefix_ready proved_lib q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s').
Proof.
  intros _ _ q p F s st Pre Static Prefix Reach.
  change (wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (suffix_post q p)).
  pose proof (proved_step_stateless q p Pre Static) as E0.
  destruct (proved_prefix_frame q p F s st Pre Static Reach) as (L0 & Gtl & hpx & Ehpx & Lhpx).
  pose proof (cp_c_pos _ _ _ Static) as Lc.
  destruct Prefix as (hp & G & vs & ws & Rd & Re & Hst & Inv & FH & FG & RH & RG & Own).
  pose proof Static as (Fn & Params & Results & Body & Main & Tail & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps &
    Mod & Start & B & Y & FlatO & Code & DataTail).
  destruct Code as (Step & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & Lts & Ltc & Esuf).
  rewrite E0 in Ltc. destruct tc as [|t0 tc']; [| discriminate Ltc].
  pose proof Pre as (_ & _ & _ & [[Cv _] _] & FlatS & _ & _ & Bound & Gap & _).
  destruct Cv as (hpe & g1e & tle & Ege & _ & _ & _ & LenR & _).
  assert (Rows0 : si_rows q = []) by (apply length_zero_iff_nil; rewrite LenR, E0; reflexivity).
  assert (Etab : cp_tables p = []).
  { destruct (cp_tables p) as [|e es] eqn:Et; [reflexivity |]. exfalso.
    rewrite cexps_cons in Ec. destruct (cexp _ _ _ _ e _) as [[[t code] c1']|]; [| discriminate].
    destruct (cexps _ _ _ _ es c1') as [[[ts' codes] c2']|]; discriminate. }
  rewrite Etab, cexps_nil in Ec. injection Ec as <- <-.
  cbn [tabs_out] in Ete. injection Ete as <-.
  rewrite app_nil_r in Em, E5.
  (* the scratch locals: all after the record's *)
  pose proof (mk_record_ext _ _ _ _ Em) as Xcr.
  assert (Xc2 : ext (cp_c p) (cp_c2 p)).
  { eapply ext_trans; [exact (cdefs_ext_okA proved_lib proved_lib_ok _ _ _ _ _ _ _ Hd Defs) |].
    exact (cexps_ext_okA proved_lib proved_lib_ok _ _ _ _ _ _ _ _ He Exps). }
  set (n := List.length (c_locals cr)).
  assert (Ln : (1 <= n)%nat) by (pose proof (ext_length _ _ Xc2); pose proof (ext_length _ _ Xcr); unfold n; lia).
  destruct (fresh_vt_eq _ _ _ _ E3) as [Ekr L3]. destruct (fresh_vt_eq _ _ _ _ E4) as [Ekf L4].
  destruct (rows_epi_inv _ _ _ _ _ _ _ E5) as (OkO & Ekh & L5 & Eepi).
  destruct (fresh_vt_eq _ _ _ _ E6) as [Ekp L6]. destruct (fresh_vt_eq _ _ _ _ E7) as [Eke L7].
  destruct (fresh_vt_eq _ _ _ _ E8) as [Eks L8]. destruct (fresh_vt_eq _ _ _ _ E9) as [Ekl L9].
  destruct (fresh_vt_eq _ _ _ _ E10) as [Ekd L10]. destruct (fresh_kq_eq _ _ _ _ _ E11) as [Ekq L11]. apply (f_equal c_locals) in L11. cbn [c_locals] in L11.
  assert (LcE : c_locals (cp_cE p) = c_locals cr ++
    [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] ++ (if si_v q then repeat I32 (List.length (si_sts q)) else [])).
  { rewrite L11, L10, L9, L8, L7, L6, L5, L4, L3. rewrite <- !app_assoc. reflexivity. }
  assert (Len3 : List.length (c_locals c3) = (n + 1)%nat) by (rewrite L3, length_app; reflexivity).
  assert (Len4 : List.length (c_locals c4) = (n + 2)%nat) by (rewrite L4, length_app, Len3; cbn; lia).
  assert (Len5 : List.length (c_locals c5) = (n + 9)%nat) by (rewrite L5, length_app, Len4; cbn; lia).
  assert (Len6 : List.length (c_locals c6) = (n + 10)%nat) by (rewrite L6, length_app, Len5; cbn; lia).
  assert (Len7 : List.length (c_locals c7) = (n + 11)%nat) by (rewrite L7, length_app, Len6; cbn; lia).
  assert (Len8 : List.length (c_locals c8) = (n + 12)%nat) by (rewrite L8, length_app, Len7; cbn; lia).
  assert (Len9 : List.length (c_locals c9) = (n + 13)%nat) by (rewrite L9, length_app, Len8; cbn; lia).
  assert (Len10 : List.length (c_locals c10) = (n + 14)%nat) by (rewrite L10, length_app, Len9; cbn; lia).
  rewrite Len3 in Ekf. rewrite Len4 in Ekh. rewrite Len5 in Ekp. rewrite Len6 in Eke. rewrite Len7 in Eks.
  rewrite Len8 in Ekl. rewrite Len9 in Ekd. rewrite Len10 in Ekq. fold n in Ekr.
  assert (TyE : forall i t, nth_error [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] i = Some t ->
    nth_error (c_locals (cp_cE p)) (n + i) = Some t).
  { intros i t Ei. rewrite LcE, nth_error_app2 by (unfold n; lia). unfold n. rewrite Nat.add_comm, Nat.add_sub. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ei. }
  assert (Xr : ext cr (cp_cE p)).
  { pose proof (fresh_vt_ext _ _ _ _ E3) as Y3. pose proof (fresh_vt_ext _ _ _ _ E4) as Y4.
    pose proof (rows_epi_ext _ _ _ _ _ _ _ E5) as Y5. pose proof (fresh_vt_ext _ _ _ _ E6) as Y6.
    pose proof (fresh_vt_ext _ _ _ _ E7) as Y7. pose proof (fresh_vt_ext _ _ _ _ E8) as Y8.
    pose proof (fresh_vt_ext _ _ _ _ E9) as Y9. pose proof (fresh_vt_ext _ _ _ _ E10) as Y10.
    pose proof (fresh_kq_ext _ _ _ _ _ E11) as Y11.
    exact (ext_trans _ _ _ Y3 (ext_trans _ _ _ Y4 (ext_trans _ _ _ Y5 (ext_trans _ _ _ Y6
      (ext_trans _ _ _ Y7 (ext_trans _ _ _ Y8 (ext_trans _ _ _ Y9 (ext_trans _ _ _ Y10 Y11)))))))). }
  assert (Tkr : nth_error (c_locals (cp_cE p)) kr = Some I32)
    by (rewrite Ekr, <- (Nat.add_0_r n); exact (TyE 0%nat I32 eq_refl)).
  assert (Tkf : nth_error (c_locals (cp_cE p)) (cp_kf p) = Some I32) by (rewrite Ekf; exact (TyE 1%nat I32 eq_refl)).
  assert (Tkh : nth_error (c_locals (cp_cE p)) (cp_kh p) = Some I32) by (rewrite Ekh; exact (TyE 2%nat I32 eq_refl)).
  assert (Tkp : nth_error (c_locals (cp_cE p)) (cp_kp p) = Some I32) by (rewrite Ekp; exact (TyE 9%nat I32 eq_refl)).
  assert (Tke : nth_error (c_locals (cp_cE p)) (cp_ke p) = Some I32) by (rewrite Eke; exact (TyE 10%nat I32 eq_refl)).
  assert (Tks : nth_error (c_locals (cp_cE p)) (cp_kscan p) = Some I32) by (rewrite Eks; exact (TyE 11%nat I32 eq_refl)).
  assert (Tkl : nth_error (c_locals (cp_cE p)) (cp_kl p) = Some I32) by (rewrite Ekl; exact (TyE 12%nat I32 eq_refl)).
  assert (Tkd : nth_error (c_locals (cp_cE p)) (cp_kd p) = Some I32) by (rewrite Ekd; exact (TyE 13%nat I32 eq_refl)).
  assert (Tkq : nth_error (c_locals (cp_cE p)) (cp_kq p) = Some I32) by (rewrite Ekq; exact (TyE 14%nat I32 eq_refl)).
  (* the prefix's state *)
  destruct Inv as (Mo & T0 & A0 & Dat0 & _).
  pose proof (mod_ok_alloc _ _ _ Mo) as Hf.
  pose proof Pre as (_ & _ & _ & _ & _ & _ & _ & BoundI & GapI & _).
  assert (Ehp : hp = hpx).
  { pose proof A0 as (g0 & Eg0 & _). rewrite Eg0 in Ehpx. cbn [nth_error] in Ehpx.
    injection Ehpx as E. apply N2Z.inj in E. exact E. }
  subst hpx.
  assert (Hbase : N.of_nat (si_base q) <= hp) by (rewrite Nat2N.inj_add in BoundI; lia).
  destruct (proj1 Own) as (hs0 & g1s & ts0 & Egs & _ & Bnds & Dats & _).
  assert (Eg1 : g1s = si_top q).
  { rewrite Egs in Gtl. cbn [tl] in Gtl. injection Gtl as E _. apply N2Z.inj in E. exact E. }
  subst g1s.
  assert (HB0 : heap_base (List.length (si_sts q)) <= hp) by lia.
  (* the record *)
  rewrite Esuf. rewrite !app_nil_r. cbn [app].
  subst st. replace (rev ws) with (rev ws ++ []) by apply app_nil_r.
  pose proof (mk_record_okF (cp_ts p) (cp_c2 p) mk cr Em (si_module q) F s [] hp (cp_cE p) ws vs
    tab_base (heap_base (List.length (si_sts q))) Xr Hf T0 A0 RH HB0) as W1.
  pose proof (mk_record_okF (cp_ts p) (cp_c2 p) mk cr Em (si_module q) F s [] hp (cp_cE p) ws vs
    (si_top q) (N.of_nat (si_base q)) Xr Hf T0 A0 RG Hbase) as W2.
  apply wp_app. eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ W1 W2)].
  intros s1 st1 [[T1 (hp1 & Gr1 & ws1 & Est1 & Fs1)] [_ (hp2 & Gr2 & ws2 & Est2 & Fs2)]].
  assert (Ews : ws2 = ws1).
  { rewrite Est1 in Est2. rewrite !app_nil_r in Est2. apply (f_equal (@rev val)) in Est2.
    rewrite !rev_involutive in Est2. symmetry. exact Est2. }
  subst ws2.
  assert (Ehp2 : hp1 = hp2).
  { pose proof Gr1 as (_ & _ & (g1' & Eg1' & _) & _). pose proof Gr2 as (_ & _ & (g2' & Eg2' & _) & _).
    rewrite Eg1' in Eg2'. injection Eg2' as E _. apply N2Z.inj in E. exact E. }
  subst hp2.
  pose proof (fsY_rflat _ _ _ _ _ _ _ Fs1) as Rf.
  destruct ws1 as [|[pz|pz] [|w ws1]]; cbn [fsY rflat] in Fs1, Fs2, Rf; try contradiction.
  destruct Fs1 as [Rp HF0]. destruct Fs2 as [_ HF1]. destruct Rf as [_ Hfl].
  pose proof Gr1 as (Fr1 & Tg1 & A1 & [Mn1 Le1]).
  rewrite Est1. cbn [rev app].
  (* kr := the record; kf := 0 *)
  destruct (ltyp s1 _ kr I32 T1 Tkr) as [w0 [K0 Tw0]].
  apply (wp_lset' _ _ kr _ s1 [] _ (V32 pz) w0 K0 Tw0).
  set (s2 := setl s1 kr (V32 pz)).
  assert (T2 : map typeof (s_locals s2) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T1]).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  destruct (ltyp s2 _ (cp_kf p) I32 T2 Tkf) as [wf [Kf0 Twf]].
  apply (wp_lset' _ _ (cp_kf p) _ s2 [] _ (V32 0) wf Kf0 Twf).
  set (s3 := setl s2 (cp_kf p) (V32 0)).
  assert (T3 : map typeof (s_locals s3) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact Kf0 | exact Twf | exact T2]).
  (* the row results' header, then every output *)
  rewrite Eepi. rewrite firstn_all2 by lia. apply wp_app.
  destruct (ltyp s3 _ (cp_kh p) I32 T3 Tkh) as [w1 [K1 Tw1]].
  assert (A3 : arena (s_globals s3) (s_mem s3) hp1) by (unfold s3, s2; rewrite !setl_globals, !setl_mem; exact A1).
  apply (alloc_into_wp _ F s3 [] (cp_kh p) (8 * N.of_nat (List.length (si_outs q))) hp1 w1 _ Hf A3 K1 Tw1).
  intros s4 Ls4 A4 Tg4 Sb4.
  assert (Hk4 : (cp_kh p < List.length (s_locals s3))%nat) by (eapply lv_length; exact K1).
  assert (T4 : map typeof (s_locals s4) = c_locals (cp_cE p))
    by (rewrite Ls4, (typeof_lset _ _ _ w1 K1) by (rewrite Tw1; reflexivity); exact T3).
  assert (Kr4 : lv s4 kr (V32 pz)).
  { unfold lv. rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekr, Ekh; lia).
    unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) kr wf Kf0) by (rewrite Ekr, Ekf; lia).
    exact (lv_setl_same _ _ _ _ K0). }
  assert (Kh4 : lv s4 (cp_kh p) (V32 (Z.of_N hp1))) by (unfold lv; rewrite Ls4; apply nth_error_lset1_same; exact Hk4).
  set (nO := List.length (si_outs q)) in *.
  assert (Hi4 : oinvF tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
     (mem_bytes (s_mem s1)) hp1 hp1 nO [] [] s4 (hp1 + 8 * N.of_nat nO)).
  { apply oinvF_empty; [exact A4 | lia | lia |].
    unfold s3, s2 in Sb4. rewrite !setl_mem in Sb4. exact Sb4. }
  rewrite <- (app_nil_r (outs_code _ _ _ _ _ _ _ _ _ _ _ _)).
  apply (outs_codeF_wp (si_module q) F kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4)
    (cp_kh p + 5) (cp_kh p + 6) (c_locals (cp_cE p)) tab_base (heap_base (List.length (si_sts q))) (si_top q)
    (N.of_nat (si_base q)) (mem_bytes (s_mem s1)) hp1 hp1 nO pz (cp_ts p) 0 vs (si_outs q) 0 [] [] s4
    (hp1 + 8 * N.of_nat nO) [] [] (suffix_post q p) Hf).
  - rewrite Ekr, Ekh. repeat constructor; cbn [In]; lia.
  - exact T4.
  - rewrite Ekh. replace (n + 2 + 1)%nat with (n + 3)%nat by lia. exact (TyE 3%nat I32 eq_refl).
  - rewrite Ekh. replace (n + 2 + 2)%nat with (n + 4)%nat by lia. exact (TyE 4%nat I32 eq_refl).
  - rewrite Ekh. replace (n + 2 + 3)%nat with (n + 5)%nat by lia. exact (TyE 5%nat I32 eq_refl).
  - rewrite Ekh. replace (n + 2 + 4)%nat with (n + 6)%nat by lia. exact (TyE 6%nat I32 eq_refl).
  - rewrite Ekh. replace (n + 2 + 5)%nat with (n + 7)%nat by lia. exact (TyE 7%nat I64 eq_refl).
  - rewrite Ekh. replace (n + 2 + 6)%nat with (n + 8)%nat by lia. exact (TyE 8%nat I64 eq_refl).
  - exact Kr4.
  - exact Kh4.
  - exact Rp.
  - exact Hfl.
  - exact HF0.
  - exact HF1.
  - lia.
  - lia.
  - exact Lts.
  - exact OkO.
  - rewrite flat_cols_wc. exact FlatO.
  - exact Hi4.
  - reflexivity.
  - lia.
  - lia.
  - intros s5 hp5 rd5 Hi5 Erd Kh5 Tg5 Le5 T5 Fr5.
    apply wp_nil. split; [reflexivity |].
    exists rd5, [], [], hp1, hp5.
    assert (Sv : saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
      hp5 hp1 (si_outs q) rd5 s5).
    { cbn [app] in Hi5. exact (oinvF_saved_outputs _ _ _ _ _ _ _ _ _ _ _ _ Hi5). }
    pose proof Hi5 as (A5 & _ & _ & Sb5 & _).
    assert (Gt5 : tl (s_globals s5) = V32 (Z.of_N (si_top q)) :: si_tail q).
    { rewrite Tg5, Tg4. unfold s3, s2. rewrite !setl_globals, Tg1. exact Gtl. }
    assert (Eg5 : s_globals s5 = V32 (Z.of_N hp5) :: V32 (Z.of_N (si_top q)) :: si_tail q).
    { pose proof A5 as (g5 & Eg5 & _). rewrite Eg5 in Gt5 |- *. cbn [tl] in Gt5. rewrite Gt5. reflexivity. }
    assert (L05 : lv s5 0 (V32 (Z.of_nat (si_base q)))).
    { unfold lv. rewrite (Fr5 0%nat) by (rewrite Ekh; lia).
      rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekh; lia).
      unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) 0 wf Kf0) by (rewrite Ekf; lia).
      unfold s2. rewrite (setl_ne s1 kr (V32 pz) 0 w0 K0) by (rewrite Ekr; lia).
      rewrite (Fr1 0%nat) by (pose proof (ext_length _ _ Xc2); lia). exact L0. }
    assert (Mem5 : forall x, x < si_top q -> mem_bytes (s_mem s5) x = mem_bytes (s_mem s) x).
    { intros x Hx. rewrite (Sb5 x ltac:(lia)). apply Mn1. lia. }
    split.
    + (* suffix_ready *)
      split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
      * unfold ir_step, ir_step_ref, run_prog. rewrite Rd, Main, Etab, app_nil_r, geval_tup, Re.
        rewrite Rows0. cbn [tagged combine List.seq List.length map].
        rewrite Nat.sub_0_r, firstn_all, skipn_all.
        rewrite (map_ext unrows unrows_w unrows_w_eq), Erd. reflexivity.
      * reflexivity.
      * rewrite E0. reflexivity.
      * exact A5.
      * exact Eg5.
      * exact Kh5.
      * exact Sv.
      * intros j tys rs Ej Er. destruct j; discriminate Er.
    + (* suffix_bound *)
      unfold suffix_bound. cbv zeta.
      split; [rewrite nat_N_Z; exact L05 |].
      split; [cbn [In]; rewrite Ekp, Eke, Eks, Ekl, Ekd, Ekf, Ekq; lia |].
      split.
      { destruct (lv_i32 _ _ _ T5 Tkp) as [zp Kp]. destruct (lv_i32 _ _ _ T5 Tke) as [ze Ke].
        destruct (lv_i32 _ _ _ T5 Tks) as [zs Ks]. destruct (lv_i32 _ _ _ T5 Tkl) as [zl Kl].
        destruct (lv_i32 _ _ _ T5 Tkq) as [zq Kq]. destruct (lv_i32 _ _ _ T5 Tkd) as [zd Kd].
        destruct (lv_i32 _ _ _ T5 Tkf) as [zf Kf].
        exists zp, ze, zs, zl, zq, zd, zf. auto 10. }
      split; [lia |].
      split; [intros k tk Ek; rewrite E0 in Ek; destruct k; discriminate Ek |].
      split; [intros i j ti tj Ei; rewrite E0 in Ei; destruct i; discriminate Ei |].
      split; [intros k tk rk Ek; rewrite E0 in Ek; destruct k; discriminate Ek |].
      split; [intros k tk rk tg Ek; rewrite E0 in Ek; destruct k; discriminate Ek |].
      split.
      * destruct Sv as (_ & Lsv & Osv). split; [exact Lsv |].
        intros i ts rs Ei Er. destruct (Osv i ts rs Ei Er) as [Ib [l [[F1 F2] Er']]].
        split; [exact Ib |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros k tk Ek; rewrite E0 in Ek; destruct k; discriminate Ek |].
        exists l. split; [exact F1 |]. split; [exact F2 |].
        split; [intros k tk Ek; rewrite E0 in Ek; destruct k; discriminate Ek | exact Er'].
      * unfold dataF. apply Forall_forall. intros d Hdin.
        pose proof (proj1 (Forall_forall _ _) Dats d Hdin) as [Dl Dr].
        split; [| split; [exact (proj1 (Forall_forall _ _) Start d Hdin) |
                          intros k tk Ek; rewrite E0 in Ek; destruct k; discriminate Ek]].
        split; [exact Dl |].
        transitivity (read_bytes (mem_bytes (s_mem s)) (d_offset d) (List.length (d_bytes d))); [| exact Dr].
        apply read_bytes_ext. intros x Hx. apply Mem5. lia.
Qed.

Timeout 300 Print Assumptions proved_step_suffix_save.

(** ** The closed theorem *)

(** [step_gst_sound] for [proved_lib], every premise supplied. *)
Definition step_gst_sound_proved :=
  step_gst_sound_proved_library proved_step_suffix_save.

Timeout 300 Print Assumptions step_gst_sound_proved.

Timeout 300 Print Assumptions encoded_input_local0_wp.
Timeout 300 Print Assumptions proved_prefix_frame.
