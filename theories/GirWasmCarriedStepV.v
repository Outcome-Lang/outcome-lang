(** * The carried step of the keep-view variant ([GirWasmKeepView.cstep_v])

    [cstep_v]'s step function is [cstep]'s with the saved-pointer code
    first ([save_code]: each header's row pointer into a local after
    every other) and its own epilogue: the low-water decisions
    ([keep_lows]) and the keep on the result types with no array left
    ([cp_keep_v]). GirWasmCarriedStep's plan covers both compilers (the
    step input's [si_v]); its input, prefix and suffix theorems are
    shared. Here:
    - the saved locals survive to the epilogue: the code from the input
      code to the row results writes only locals below [kq + 1]
      ([plan_wbelow], [kps_kept]);
    - the step's frame: below the arena's top at the entry, outside the
      headers, no byte changes, and each header's fourth word ends as the
      table's count at the step's start ([prefix_mem_frame] for the
      prefix; the suffix's part is the Section hypothesis
      [step_suffix_save_v]);
    - [lwfY] at the suffix's end, from the frame and the carried
      invariant ([lwfY_of_frame]): an array result whose header has the
      saved row pointer and a count at most the word is on the table's
      step-start rows, whose strings end below global 1;
    - the epilogue through [GirWasmKeepViewRun.keep_view_wp] and
      [keep_results], and [step_sound_v] / [step_tick_sound_v] /
      [step_gst_sound_v], the variant's [step_sound] /
      [step_tick_sound] / [step_gst_sound].
    On flat schemas (as [keep_all_wp]), for libraries meeting [lib_ok] and
    [lib_okF]. GirWasmEndToEndV closes the Section hypothesis at the proved
    library. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried
  GirInPlace GirFrame WasmSub WasmCodec GirWasm GirWasmProof GirWasmFrag GirWasmLoop GirWasmSim
  GirWasmSimAll GirWasmFoot GirWasmFootCons GirWasmLibFoot GirWasmFootAll GirWasmTick
  GirWasmTickOut GirWasmFootOut GirWasmCarried GirWasmCarriedOwn
  GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedTail
  GirWasmCarriedEntry GirWasmCarriedFinish GirWasmCarriedScanValue
  GirWasmCarriedInput GirWasmCarriedLoad GirWasmCarriedStepObl
  GirWasmCarriedKeepCtl GirWasmCarriedLayout GirWasmCarriedKeepMem GirWasmCarriedKeepTrack
  GirWasmCarriedKeepRun Carried GirServer GirWasmLibCongr GirWasmNoIns
  GirWasmWrites GirWasmCarriedCounts GirWasmCarriedPrefix GirWasmCarriedRowPatch GirWasmCarriedLoadOwn
  WasmMergeV GirWasmCarriedStep GirWasmCarriedProvedSuffix GirWasmCarriedSuffixTab
  GirWasmCarriedHdr GirWasmKeepView GirWasmKeepViewObl GirWasmKeepViewRun.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The code before the epilogue writes no saved-pointer local *)

Lemma in_globals_wb : forall tss i c Gs code c', in_globals i tss c = (Gs, code, c') ->
  (List.length (c_locals c) <= List.length (c_locals c'))%nat /\
  forallb (wbelow (List.length (c_locals c'))) code = true.
Proof.
  induction tss as [|tys tss IH]; intros i c Gs code c' H; cbn [in_globals] in H.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - unfold fresh in H. cbn beta iota zeta in H.
    destruct (in_globals (S i) tss _) as [[Gs0 code0] c2] eqn:E.
    injection H as <- <- <-. destruct (IH _ _ _ _ _ E) as [L W]. cbn [c_locals flat] in L.
    rewrite length_app in L. cbn [List.length] in L.
    split; [lia |]. cbn [forallb app]. rewrite W. lit.
Qed.

Lemma tab_globals_wb : forall tss j c Gs code c', tab_globals j tss c = (Gs, code, c') ->
  (List.length (c_locals c) <= List.length (c_locals c'))%nat /\
  forallb (wbelow (List.length (c_locals c'))) code = true.
Proof.
  induction tss as [|tys tss IH]; intros j c Gs code c' H; cbn [tab_globals] in H.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - unfold fresh_vt in H. cbn beta iota zeta in H.
    destruct (tab_globals (S j) tss _) as [[Gs0 code0] c2] eqn:E.
    injection H as <- <- <-. destruct (IH _ _ _ _ _ E) as [L W]. cbn [c_locals] in L.
    rewrite length_app in L. cbn [List.length] in L.
    split; [lia |]. cbn [forallb app]. rewrite W. lit.
Qed.

Lemma counts_pro_wb : forall n ks j, (forall k, In k ks -> (k < n)%nat) -> forallb (wbelow n) (counts_pro j ks) = true.
Proof.
  intros n ks. induction ks as [|k ks IH]; intros j H; [reflexivity |].
  cbn [counts_pro app forallb]. rewrite IH by (intros k' Hk; apply H; right; exact Hk).
  assert (Hk : (k < n)%nat) by (apply H; left; reflexivity). lit.
Qed.

Lemma cexps_wbelow : forall L db Gs Rs es c ts code c', cexps L db Gs Rs es c = Some (ts, code, c') ->
  (List.length (c_locals c) <= List.length (c_locals c'))%nat /\
  forallb (wbelow (List.length (c_locals c'))) code = true.
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros c ts code c' H; cbn [cexps] in H.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] cx]|] eqn:E; [| discriminate].
    destruct (cexps _ _ _ _ _ _) as [[[tr cr] cy]|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    destruct (cexp_wbelow _ _ _ _ _ _ _ _ _ E) as [L1 W1]. destruct (IH _ _ _ _ Er) as [L2 W2].
    split; [lia |]. rewrite forallb_app, W2, (wbelows_mono _ _ _ L2 W1). reflexivity.
Qed.

Lemma cdefs_wbelow : forall L db ds Gs c Gs' code c', cdefs L db Gs ds c = Some (Gs', code, c') ->
  (List.length (c_locals c) <= List.length (c_locals c'))%nat /\
  forallb (wbelow (List.length (c_locals c'))) code = true.
Proof.
  intros L db ds. induction ds as [|e ds IH]; intros Gs c Gs' code c' H; cbn [cdefs] in H.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - destruct (GirWasm.cexp _ _ _ _ _ _) as [[[t ce] cx]|] eqn:E; [| discriminate].
    destruct (fresh t cx) as [k cy] eqn:F.
    destruct (cdefs _ _ _ _ _) as [[[Gr cr] cz]|] eqn:Er; [| discriminate].
    injection H as <- <- <-.
    destruct (cexp_wbelow _ _ _ _ _ _ _ _ _ E) as [L1 W1].
    destruct (IH _ _ _ _ _ Er) as [L2 W2].
    unfold fresh in F. injection F as <- <-. cbn [c_locals] in L2. rewrite length_app in L2.
    split; [lia |]. rewrite !forallb_app, W2, (wbelows_mono (List.length (c_locals cx)) (List.length (c_locals cz)) ce ltac:(lia) W1).
    rewrite set_vars_wb by (unfold nflat; lia). reflexivity.
Qed.

Lemma out_code_wb : forall n kr kh kq kc kd ki kn kb j off rs,
  (kq < n)%nat -> (kc < n)%nat -> (kd < n)%nat -> (ki < n)%nat -> (kn < n)%nat -> (kb < n)%nat ->
  forallb (wbelow n) (out_code kr kh kq kc kd ki kn kb j off rs) = true.
Proof. intros. unfold out_code. lit. Qed.

Lemma outs_code_wb : forall n kr kh kq kc kd ki kn kb ts j offs outs,
  (kq < n)%nat -> (kc < n)%nat -> (kd < n)%nat -> (ki < n)%nat -> (kn < n)%nat -> (kb < n)%nat ->
  forallb (wbelow n) (outs_code kr kh kq kc kd ki kn kb j ts offs outs) = true.
Proof.
  intros n kr kh kq kc kd ki kn kb ts. induction ts as [|t ts IH]; intros j offs outs H1 H2 H3 H4 H5 H6;
    [reflexivity |].
  destruct offs as [|off offs]; [reflexivity |]. destruct outs as [|tys outs]; [reflexivity |].
  cbn [outs_code]. rewrite forallb_app, IH, andb_true_r by assumption.
  destruct t; first [apply out_code_wb; assumption | reflexivity].
Qed.

Lemma tabs_out_wb : forall n kr kf ts j offs code, (kf < n)%nat ->
  tabs_out kr kf j ts offs = Some code -> forallb (wbelow n) code = true.
Proof.
  intros n kr kf ts. induction ts as [|t ts IH]; intros j offs code Hk H; cbn [tabs_out] in H.
  - injection H as <-. reflexivity.
  - destruct offs as [|off offs]; [discriminate |].
    destruct (tab_out kr kf j t off) as [a|] eqn:Ea; [| discriminate].
    destruct (tabs_out kr kf (S j) ts offs) as [b|] eqn:Eb; [| discriminate].
    injection H as <-. rewrite forallb_app, (IH _ _ _ Hk Eb), andb_true_r.
    cbv beta iota zeta delta [tab_out] in Ea. destruct t; try discriminate; injection Ea as <-; lit.
Qed.

Lemma wb_le : forall m n l, forallb (wbelow m) l = true -> (m <= n)%nat -> forallb (wbelow n) l = true.
Proof. intros m n l W Le. exact (wbelows_mono m n l Le W). Qed.

(** Every local the input code, the prologue, the prefix and the suffix
    write is below the saved-pointer locals. *)
Lemma plan_wbelow : forall L q p, plan_static L q p ->
  forallb (wbelow (S (cp_kq p))) (cp_ip p ++ cp_prefix p ++ cp_suffix p) = true.
Proof.
  intros L q p Static.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & _ & _ & _ & _ & Defs & Exps & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & Lts & Ltc & Esuf).
  destruct (in_globals_wb _ _ _ _ _ _ Input) as [_ Wi].
  destruct (tab_globals_wb _ _ _ _ _ _ Tabs) as [Lt Wt].
  destruct (fresh_i32s_static _ _ _ _ Fresh) as [Eks Ec'].
  destruct (cdefs_wbelow _ _ _ _ _ _ _ _ Defs) as [Ld Wd].
  destruct (cexps_wbelow _ _ _ _ _ _ _ _ _ Exps) as [Le We].
  destruct (cexps_wbelow _ _ _ _ _ _ _ _ _ Ec) as [Lc Wc].
  destruct (GirWasmWrites.mk_record_wb _ _ _ _ Em) as [Lm Wm].
  destruct (fresh_vt_eq _ _ _ _ E3) as [Ekr L3]. destruct (fresh_vt_eq _ _ _ _ E4) as [Ekf L4].
  destruct (rows_epi_inv _ _ _ _ _ _ _ E5) as (_ & Ekh & L5 & Eepi).
  destruct (fresh_vt_eq _ _ _ _ E6) as [_ L6]. destruct (fresh_vt_eq _ _ _ _ E7) as [_ L7].
  destruct (fresh_vt_eq _ _ _ _ E8) as [_ L8]. destruct (fresh_vt_eq _ _ _ _ E9) as [_ L9].
  destruct (fresh_vt_eq _ _ _ _ E10) as [_ L10].
  destruct (fresh_kq_eq _ _ _ _ _ E11) as [Ekq _].
  assert (Lcc : List.length (c_locals (cp_c p)) = (List.length (c_locals (cp_ct p)) + List.length (si_sts q))%nat)
    by (rewrite Ec'; cbn [c_locals]; rewrite length_app, repeat_length; reflexivity).
  assert (N10 : (List.length (c_locals cr) + 9 <= List.length (c_locals c10))%nat).
  { rewrite L10, L9, L8, L7, L6, L5, L4, L3. rewrite !length_app. cbn [List.length]. lia. }
  set (n := S (cp_kq p)).
  assert (Hn : (List.length (c_locals c10) < n)%nat) by (unfold n; lia).
  assert (Kr : (kr < n)%nat) by (rewrite Ekr; lia).
  assert (Kf : (cp_kf p < n)%nat) by (rewrite Ekf, L3, length_app; cbn [List.length]; lia).
  rewrite Esuf. unfold cp_prefix. rewrite !forallb_app.
  rewrite (wb_le _ n _ Wi), (wb_le _ n _ Wt) by lia.
  rewrite (counts_pro_wb n (cp_ks p) 0) by (intros k Hk; rewrite Eks in Hk; apply in_seq in Hk; lia).
  rewrite (wb_le _ n _ Wd), (wb_le _ n _ We) by lia.
  rewrite (wb_le _ n _ Wc), (wb_le _ n _ Wm) by lia.
  rewrite (tabs_out_wb n _ _ _ _ _ _ Kf Ete).
  rewrite Eepi, forallb_app, alloc_into_wb, outs_code_wb by (rewrite Ekh, L4, L3, !length_app; cbn [List.length]; lia).
  cbn [forallb wbelow]. rewrite (proj2 (Nat.ltb_lt _ _) Kr), (proj2 (Nat.ltb_lt _ _) Kf). reflexivity.
Qed.

(** So each saved local still holds its table's row pointer at the
    step's start where the suffix ends. *)
Lemma kps_kept : forall L q p F s st, plan_static L q p -> suffix_reached q p F s st ->
  forall i kp, nth_error (cp_kps q p) i = Some kp -> lv s kp (V32 (ld (mem_bytes (si_mem q)) (tab_hdr i) 4)).
Proof.
  intros L q p F s st Static Reach i kp E.
  assert (HF : Forall (fun i => forall s0 st0, wbelow (S (cp_kq p)) i = true ->
      oabove (S (cp_kq p)) s0 (step (si_module q) (exec F (si_module q)) i s0 st0))
    (cp_ip p ++ cp_prefix p ++ cp_suffix p))
    by (apply Forall_forall; intros i0 _ s0 st0 Hi; apply step_keeps; [apply exec_keeps | exact Hi]).
  pose proof (seq_keeps _ _ _ _ HF (entry_state q p) [] (plan_wbelow L q p Static)) as Ab.
  unfold suffix_reached, step_reached in Reach. rewrite Reach in Ab. cbn [oabove] in Ab.
  pose proof (entry_state_saved L q p Static i kp E) as Sv.
  assert (Hk : (S (cp_kq p) <= kp)%nat) by exact (proj2 (cp_kps_typed L q p Static kp (nth_error_In _ _ E))).
  unfold lv in *. rewrite (Ab kp Hk). exact Sv.
Qed.

Timeout 300 Print Assumptions plan_wbelow.
Timeout 300 Print Assumptions kps_kept.

(** ** The prefix's frame *)

Lemma input_mem {gen rep} : forall L q p F, step_pre_by gen rep L q -> plan_static L q p ->
  wp (si_module q) (exec F (si_module q)) (cp_ip p) (entry_state q p)
    [] (fun s _ => s_mem s = si_mem q).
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
  intros s st (_ & _ & _ & Mem & _). exact Mem.
Qed.

(** The prologue writes the headers' fourth words only. *)
Lemma prologue_mem_wp : forall M F sts c0 Gt pro ct ks c cE s st,
  tab_globals 0 sts c0 = (Gt, pro, ct) -> fresh_i32s (List.length sts) ct = (ks, c) -> ext c cE ->
  map typeof (s_locals s) = c_locals cE ->
  tab_hdr (List.length sts) <= mem_size (s_mem s) -> tab_hdr (List.length sts) < 2 ^ 32 ->
  wp M (exec F M) (pro ++ counts_pro 0 ks) s st (fun s' _ =>
    mem_bytes (s_mem s') = mark_counts 0 (List.length sts) (mem_bytes (s_mem s))).
Proof.
  intros M F sts c0 Gt pro ct ks c cE s st Tabs Fresh X Ty Hb H32.
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [Ect [Lt Et]].
  destruct (fresh_i32s_static _ _ _ _ Fresh) as [Eks Ec].
  assert (Lks : List.length ks = List.length sts) by (rewrite Eks, length_seq; reflexivity).
  assert (Lct : List.length (c_locals ct) = (List.length (c_locals c0) + List.length sts)%nat)
    by (rewrite Ect; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Lc : List.length (c_locals c) = (List.length (c_locals ct) + List.length sts)%nat)
    by (rewrite Ec; cbn; rewrite length_app, repeat_length; reflexivity).
  assert (Krange : forall k, In k ks ->
    (List.length (c_locals ct) <= k < List.length (c_locals c))%nat).
  { intros k Hk. rewrite Eks in Hk. apply in_seq in Hk. rewrite Lc. exact Hk. }
  destruct X as [[extra EX] RestX].
  assert (Ktype : forall k, In k ks -> nth_error (c_locals cE) k = Some I32).
  { intros k Hk. pose proof (Krange k Hk) as Kr. rewrite EX.
    rewrite nth_error_app1 by lia. rewrite Ec. cbn [c_locals].
    rewrite nth_error_app2 by lia. apply nth_error_repeat. rewrite Lc in Kr. lia. }
  assert (FreshTy : map typeof (s_locals s) = c_locals c0 ++ repeat I32 (List.length sts) ++
    (repeat I32 (List.length sts) ++ extra)).
  { rewrite Ty, EX, Ec, Ect. cbn [c_locals]. now rewrite <- !app_assoc. }
  destruct (fresh_types _ c0 _ _ FreshTy) as [Room SlotTy]. rewrite repeat_length in Room, SlotTy.
  apply wp_app. apply (tab_globals_wp M (exec F M) sts 0 c0 Gt pro ct s st _ Tabs Room SlotTy).
  - intros i Hi. unfold tab_hdr, tab_base in *. lia.
  - intros ls1 T1 Other Local.
    set (s1 := with_locals s ls1).
    assert (Typed : forall k, In k ks -> exists z, lv s1 k (V32 z)).
    { intros k Hk. destruct (ltyp s1 (c_locals cE) k I32 ltac:(cbn [s1 with_locals s_locals]; congruence)
        (Ktype k Hk)) as [v [V Tv]]. destruct v; [eauto | discriminate]. }
    replace (counts_pro 0 ks) with (counts_pro 0 ks ++ []) by apply app_nil_r.
    apply counts_pro_wp.
    + rewrite Lks. exact Hb.
    + rewrite Lks. exact H32.
    + exact Typed.
    + apply wp_nil. unfold s1. rewrite counts_state_mem, Lks. reflexivity.
Qed.

(** Where the input code, the prologue and the prefix end: below the
    arena's top at the entry, outside the headers, no byte changed, and
    each header's fourth word is its table's count at the step's start. *)
Definition frame_out (q : step_input) (x : N) : Prop :=
  x < tab_base \/ heap_base (List.length (si_sts q)) <= x.

Lemma prefix_mem_frame {gen rep} : forall L q p F s st, lib_ok alloc L -> lib_okF alloc L ->
  step_pre_by gen rep L q -> plan_static L q p -> step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  (forall x, x < si_hp q -> frame_out q x -> mem_bytes (s_mem s) x = mem_bytes (si_mem q) x) /\
  (forall j, (j < List.length (si_sts q))%nat ->
     ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = ld (mem_bytes (si_mem q)) (tab_hdr j + 4) 4).
Proof.
  intros L q p F s st Lib LibF Pre Static Reach.
  assert (W : wp (si_module q) (exec F (si_module q)) (cp_ip p ++ cp_prefix p) (entry_state q p) []
    (fun s' _ =>
      (forall x, x < si_hp q -> frame_out q x -> mem_bytes (s_mem s') x = mem_bytes (si_mem q) x) /\
      (forall j, (j < List.length (si_sts q))%nat ->
         ld (mem_bytes (s_mem s')) (tab_hdr j + 12) 4 = ld (mem_bytes (si_mem q)) (tab_hdr j + 4) 4))).
  { apply wp_app.
    eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ (step_input_wp L q p F Pre Static)
      (input_mem L q p F Pre Static))].
    intros s0 st0 [Ready M0].
    pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps & Mod & Start & B & Y & Flat & Code & DataTail).
    pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & Bound & Gap & _).
    destruct Ready as (-> & Ty & Globals & Own & Data & FH & FG).
    assert (Gap' : si_top q <= N.of_nat (si_base q) <= si_hp q).
    { split; [exact Gap |]. rewrite Nat2N.inj_add in Bound. lia. }
    pose proof (proj1 Own) as (hp0 & g10 & tl0 & Eg0 & A0 & Bnd0 & _).
    rewrite Globals in Eg0. unfold si_globals in Eg0. injection Eg0 as Eh0 Eg10 Etl0.
    apply N2Z.inj in Eh0, Eg10. subst hp0 g10 tl0.
    pose proof A0 as (gt0 & _ & Hsz0 & _ & H320 & _).
    pose proof (carried_prologue_wp L (si_module q) F (si_sts q) (si_rows q) (cp_Gi p)
      (map raw_rows (si_facts q)) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p) (cp_c p) (cp_cE p)
      (si_hp q) (si_top q) (N.of_nat (si_base q)) (si_tail q) s0 [] Tabs Fresh X Mod Ty Globals Own FlatS
      Start Data Gap' B Y FH FG) as P0.
    pose proof (prologue_mem_wp (si_module q) F (si_sts q) (cp_c0 p) (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p)
      (cp_c p) (cp_cE p) s0 [] Tabs Fresh X Ty ltac:(unfold heap_base in Bnd0; lia)
      ltac:(unfold heap_base in Bnd0; lia)) as P1.
    unfold cp_prefix. apply wp_app.
    eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ P0 P1)].
    intros s1 st1 [(-> & G1 & C1 & Pa & Pb & Counts) Mem1].
    assert (BG : mbound (List.length (c_locals (cp_c p))) (cp_Gi p ++ cp_Gt p))
      by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Pa)))))))).
    eapply wp_mono; [| exact (carried_prefix_sim L (heap_base (List.length (si_sts q)))
      (gp_defs (gk_step (si_gc q))) (cp_es p) (cp_Gi p ++ cp_Gt p) (cp_c p) (cp_Gs p) (cp_cd p) (cp_c1 p)
      (cp_ts p) (cp_ce p) (cp_c2 p) Lib LibF Hd He BG Defs Exps (si_module q) F
      (map raw_rows (si_facts q) ++ tagged (si_rows q)) s1 [] (si_hp q) (cp_cE p) (si_sts q) (si_rows q)
      (si_top q) (N.of_nat (si_base q)) X2 C1 Pa Pb)].
    intros s' st' (hp' & G' & vs & ws & _ & _ & _ & [Fr [Gt [A' [Sb Le']]]] & _).
    split.
    - intros x Lx Dx. rewrite (Sb x Lx), Mem1, M0. apply mark_counts_out.
      unfold frame_out in Dx. unfold heap_base in Dx.
      destruct Dx as [Dx | Dx]; [left; unfold tab_hdr in *; lia | right; cbn [Nat.add]; lia].
    - intros j Hj.
      rewrite (ld_ext (mem_bytes (s_mem s')) (mem_bytes (s_mem s1))).
      + rewrite (Counts j Hj), M0. reflexivity.
      + intros y Hy. apply Sb.
        pose proof (tab_hdr_le (S j) (List.length (si_sts q)) ltac:(lia)) as Lh. rewrite tab_hdr_S in Lh.
        unfold heap_base in Bnd0. lia. }
  unfold step_reached in Reach. unfold wp in W. rewrite Reach in W. exact W.
Qed.

Timeout 300 Print Assumptions prefix_mem_frame.

(** ** [lwfY] from the frame and the carried invariant *)

Lemma ctabF_pend : forall a b m lim j tys rows i o,
  ctabF a b m lim j tys rows -> (i < List.length rows)%nat -> In o (str_offs tys) ->
  pend m j tys i o <= lim.
Proof.
  intros a b m lim j tys rows i o H Hi Ho.
  unfold ctabF, fsY in H. rewrite N2Z.id in H. destruct H as [_ H]. cbn [hdr] in H.
  destruct H as [_ [_ [_ [_ [_ [_ El]]]]]].
  destruct (nth_error rows i) as [v|] eqn:Ev; [| apply nth_error_None in Ev; lia].
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ El Ev) as R.
  destruct (row_string_field _ _ _ _ _ _ _ _ R Ho) as [txt [[_ [[S _] E]] _]].
  unfold inb in S. unfold pend, fld, cbuf. rewrite E, ZN_nat. exact S.
Qed.

(** A header with the saved row pointer and a count at most its fourth
    word (the step-start count) is on its table's step-start rows, below
    the arena's top at the entry and outside the headers, which the step
    did not write: their strings end at or below global 1, as the
    carried invariant has them. *)
Lemma lwfY_of_frame : forall (sts : list (list ty)) (g1 hpe : N) (P : nat -> Z) (m0 m : N -> byte) k tk rk n tg,
  ctabF tab_base (heap_base (List.length sts)) m0 g1 k tk rk -> g1 <= hpe ->
  P k = ld m0 (tab_hdr k) 4 ->
  (forall x, x < hpe -> (x < tab_base \/ heap_base (List.length sts) <= x) -> m x = m0 x) ->
  ld m (tab_hdr k + 12) 4 = ld m0 (tab_hdr k + 4) 4 ->
  lwfY g1 P m k tk n tg.
Proof.
  intros sts g1 hpe P m0 m k tk rk n tg CT Le Pk FR W12.
  intros _ Ep Hn Hc i o Hi Ho.
  pose proof (ctab_count _ _ _ _ _ (ctabF_ctab _ _ _ _ _ _ _ CT)) as Cnt.
  assert (Ei : (i < List.length rk)%nat) by lia.
  assert (Cb : cbuf m k = cbuf m0 k) by (unfold cbuf, ldN; rewrite Ep, Pk; reflexivity).
  assert (Fl : fld m k tk i o = fld m0 k tk i o) by (unfold fld; rewrite Cb; reflexivity).
  destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ CT Ei Ho) as [Fb _].
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ CT Ei Ho) as [_ Fo]. cbv zeta in Fo.
  change (ldN m0 (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o) with (fld m0 k tk i o) in Fo.
  assert (Same : forall y, fld m0 k tk i o <= y < fld m0 k tk i o + 8 -> m y = m0 y).
  { intros y Hy. apply FR; [lia |]. destruct (Fo y ltac:(lia) ltac:(lia)); [left | right]; lia. }
  right. unfold pend. rewrite Fl.
  rewrite (ld_ext m m0 (fld m0 k tk i o + 4) 4) by (intros y Hy; apply Same; lia).
  unfold ldN. rewrite (ld_ext m m0 (fld m0 k tk i o) 4) by (intros y Hy; apply Same; lia).
  exact (ctabF_pend _ _ _ _ _ _ _ _ _ CT Ei Ho).
Qed.

Timeout 300 Print Assumptions lwfY_of_frame.

(** ** The decided words leave the capacities' words *)

Lemma lows_cbuf : forall P m0 tgs k, cbuf (lows_mem P m0 0 tgs) k = cbuf m0 k.
Proof. intros. unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (lows_hdr P tgs 0 m0 k x). lia. Qed.

Lemma lows_cend : forall P m0 tgs k tk, cend (lows_mem P m0 0 tgs) k tk = cend m0 k tk.
Proof.
  intros. unfold cend. rewrite lows_cbuf. f_equal. f_equal. f_equal.
  apply ld_ext. intros x Hx. apply (lows_hdr P tgs 0 m0 k x). lia.
Qed.

(** ** The step *)

Section AssemblyV.
Variable L : prim_lib.
Hypothesis library_values : lib_ok alloc L.
Hypothesis library_footprints : lib_okF alloc L.
(** The generator ([GirWasmCarriedStep.step_pre_by]): its code has a
    plan ([GirWasmCarriedStep.step_generated_plan_of] from the code's
    shape), and its prefix applies no insertion. *)
Variable gen : nat -> prog -> option gcodec.
Variable rep : nat -> prog -> ctabs -> db -> Prop.
Hypothesis gen_plan : forall q, step_pre_by gen rep L q -> exists p, plan_static L q p.
Hypothesis gen_ni : forall q p, step_pre_by gen rep L q -> plan_static L q p -> plan_ni q p.
(** The suffix: [step_suffix_save]'s boundary and the suffix's frame.
    Closed at the proved library by
    [GirWasmCarriedSuffixTab.step_suffix_save_tab_fr] (genh's code) and
    [GirWasmCarriedSuffixView.step_suffix_save_view_fr]. *)
Hypothesis step_suffix_save_v : forall q p F s st, step_pre_by gen rep L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').

Let Lni := lib_ok_ni_of alloc L library_values.
Let LniF := lib_okF_ni_of alloc L library_footprints.

(** The suffix's end, pinned by its run: [suffix_bound] and the whole
    step's frame. *)
Lemma suffix_at_v : forall q p F s rd tabs rows h hp,
  step_pre_by gen rep L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  suffix_bound q p rd rows h hp s /\
  (forall x, x < si_hp q -> frame_out q x -> mem_bytes (s_mem s) x = mem_bytes (si_mem q) x) /\
  (forall j, (j < List.length (si_sts q))%nat ->
     ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = ld (mem_bytes (si_mem q)) (tab_hdr j + 4) 4).
Proof.
  intros q p F s rd tabs rows h hp Pre Static Ready Reach.
  assert (W : wp (si_module q) (exec F (si_module q)) (cp_ip p ++ cp_prefix p ++ cp_suffix p)
    (entry_state q p) []
    (fun s' st' => (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
       suffix_bound q p rd rows h hp s') /\
     (forall x, x < si_hp q -> frame_out q x -> mem_bytes (s_mem s') x = mem_bytes (si_mem q) x) /\
     (forall j, (j < List.length (si_sts q))%nat ->
        ld (mem_bytes (s_mem s')) (tab_hdr j + 12) 4 = ld (mem_bytes (si_mem q)) (tab_hdr j + 4) 4))).
  { apply wp_app. eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (step_input_wp L q p F Pre Static))].
    intros s0 st0 [InputRun Ready0]. apply wp_app.
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _
      (step_prefix_wp_by L Lni LniF q p F s0 st0 Pre Static (gen_ni q p Pre Static) Ready0))].
    intros s1 st1 [PrefixRun Prefix].
    assert (Reached : step_reached q p F (cp_ip p ++ cp_prefix p) s1 st1).
    { unfold step_reached. rewrite seq_app, InputRun. exact PrefixRun. }
    destruct (prefix_mem_frame L q p F s1 st1 library_values library_footprints Pre Static Reached) as [PF PW].
    eapply wp_mono; [| exact (step_suffix_save_v q p F s1 st1 Pre Static Prefix Reached)].
    intros s2 st2 [Post [SF SW]]. split; [exact Post |]. split.
    - intros x Lx Dx. rewrite (SF x Lx Dx). exact (PF x Lx Dx).
    - intros j Hj. rewrite (SW j Hj). exact (PW j Hj). }
  unfold suffix_reached, step_reached in Reach. unfold wp in W. rewrite Reach in W.
  destruct W as [[_ (rd' & tabs' & rows' & h' & hp' & Ready' & Bound)] [FR W12]].
  destruct Ready as (Ev & Er & _ & _ & Eg & Kh & _).
  destruct Ready' as (Ev' & Er' & _ & _ & Eg' & Kh' & _).
  rewrite Ev in Ev'. injection Ev' as <- <-.
  rewrite Er in Er'. apply map_GA_inj in Er'. subst rows'.
  rewrite Eg in Eg'. injection Eg' as Eh. apply N2Z.inj in Eh. subst hp'.
  unfold lv in Kh, Kh'. rewrite Kh in Kh'. injection Kh' as Eh. apply N2Z.inj in Eh. subst h'.
  split; [exact Bound |]. split; [exact FR | exact W12].
Qed.

(** [lwfY] for every table where the suffix ends. *)
Lemma suffix_lwfY : forall q p F s rd tabs rows h hp,
  step_pre_by gen rep L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  forall k tk rk tg, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
    nth_error (cp_tgs p) k = Some tg ->
    lwfY (si_top q) (fun i => ld (mem_bytes (si_mem q)) (tab_hdr i) 4) (mem_bytes (s_mem s)) k tk (List.length rk) tg.
Proof.
  intros q p F s rd tabs rows h hp Pre Static Ready Reach k tk rk tg Ek Er Eg.
  destruct (suffix_at_v q p F s rd tabs rows h hp Pre Static Ready Reach) as [_ [FR W12]].
  pose proof Pre as (_ & _ & _ & [[C [lim [Elim Own]]] _] & _ & _ & _ & Bound & Gap & _).
  destruct C as (hp0 & g10 & tl0 & E0 & _ & _ & _ & Len & _).
  unfold si_globals in E0, Elim. injection E0 as _ E2 _. apply N2Z.inj in E2. subst g10.
  cbn [nth_error] in Elim. injection Elim as El. apply N2Z.inj in El. subst lim.
  assert (Kn : (k < List.length (si_rows q))%nat) by (rewrite Len; apply nth_error_Some; congruence).
  destruct (nth_error (si_rows q) k) as [rk0|] eqn:Er0; [| apply nth_error_None in Er0; lia].
  pose proof (proj1 Own k tk rk0 Ek Er0) as CT.
  apply (lwfY_of_frame (si_sts q) (si_top q) (si_hp q) _ (mem_bytes (si_mem q)) (mem_bytes (s_mem s)) k tk rk0
    (List.length rk) tg CT ltac:(rewrite Nat2N.inj_add in Bound; lia) eq_refl).
  - intros x Lx Dx. exact (FR x Lx Dx).
  - apply W12. apply nth_error_Some. congruence.
Qed.

(** The keep-view epilogue (the low-water decisions and the keep) from
    the suffix's end: [keep_view_wp], read through [keep_results]; the
    facts [step_keep_facts] gives for [cstep]'s keep. *)
Lemma step_keep_facts_v : forall q p F s rd tabs rows h hp s',
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s [] =
    ONormal s' [] ->
  exists d f, si_top q <= d <= N.of_nat (si_base q) /\
    lv s' (cp_kd p) (V32 (Z.of_N d)) /\ lv s' (cp_kf p) (V32 f) /\
    s_globals s' = s_globals s /\ mem_pages (s_mem s') = mem_pages (s_mem s) /\
    (forall k tk rk, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
       ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s')) hp k tk rk) /\
    (Z.eqb (wrap I32 f) 0 = true -> forall k tk rk, nth_error (si_sts q) k = Some tk ->
       nth_error rows k = Some rk ->
       ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s')) d k tk rk) /\
    outsF (si_sts q) (si_outs q) rd hp h (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s))
      (mem_bytes (s_mem s')) /\
    dataF (si_module q) (si_sts q) (si_top q) (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
    arena (s_globals s) (s_mem s) hp /\ s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N (si_top q)) :: si_tail q /\
    (forall k tk rk, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
       ins_payloads_out (mem_bytes (s_mem s')) k tk (List.length rk)) /\
    (forall k tk, nth_error (si_sts q) k = Some tk ->
       capF (si_top q) (mem_bytes (s_mem s)) d (mem_bytes (s_mem s')) k tk) /\
    (forall k k' tk tk' rk lim, k <> k' -> nth_error (si_sts q) k = Some tk ->
       nth_error (si_sts q) k' = Some tk' -> nth_error rows k = Some rk ->
       (lim = hp \/ (lim = d /\ Z.eqb (wrap I32 f) 0 = true)) ->
       ctabF (cbuf (mem_bytes (s_mem s')) k') (cend (mem_bytes (s_mem s')) k' tk')
         (mem_bytes (s_mem s')) lim k tk rk) /\
    (forall k k' tk tk', k <> k' -> nth_error (si_sts q) k = Some tk -> nth_error (si_sts q) k' = Some tk' ->
       outs (cbuf (mem_bytes (s_mem s')) k) (cend (mem_bytes (s_mem s')) k tk)
         (cbuf (mem_bytes (s_mem s')) k') (cend (mem_bytes (s_mem s')) k' tk' - cbuf (mem_bytes (s_mem s')) k')).
Proof.
  intros q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep.
  destruct (suffix_at_v q p F s rd tabs rows h hp Pre Static Ready Reach) as [Bd _].
  destruct Bd as (K0 & N0 & (zp & ze & zs & zl & zq & zd & zf & Kp & Ke & Ks & Kl & Kq & Kd & Kf) &
    Bh & Tabs & CapD & Own & Lw & Os & Ds).
  pose proof Ready as (Ev & Er & Lr & A & Eg & Kh & Sv & Ct).
  pose proof Pre as (_ & _ & _ & [Owned _] & FlatS & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & A0 & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & _ & Ltc & _).
  destruct (fresh_kq_vt _ _ _ _ _ E11) as (c11 & E11v & _).
  pose proof (keep_locals_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4 E5 E6 E7 E8 E9 E10 E11v) as Nd8.
  assert (Nd : NoDup [0%nat; cp_kp p; cp_ke p; cp_kscan p; cp_kl p; cp_kd p; cp_kf p; cp_kq p]).
  { constructor; [exact N0 |].
    pose proof (NoDup_remove_1 [cp_kp p; cp_ke p; cp_kscan p; cp_kl p; cp_kd p; cp_kf p; cp_kq p] []
      (cp_kh p) Nd8) as N7. rewrite app_nil_r in N7. exact N7. }
  pose proof A as (gt & Egt & Msz & H8 & H32 & Pg).
  assert (Bnds : si_top q <= N.of_nat (si_base q) /\ N.of_nat (si_base q) <= hp /\ hp < 2 ^ 32) by lia.
  assert (HG1 : nth_error (s_globals s) 1 = Some (V32 (Z.of_N (si_top q)))) by (rewrite Eg; reflexivity).
  assert (Hpg : hp <= mem_pages (s_mem s) * page_size) by exact Msz.
  assert (Lt' : List.length (cp_tgs p) = List.length (si_sts q)) by (rewrite Tg; exact Ltc).
  assert (Lt1 : List.length (map no_ya (cp_tgs p)) = List.length (si_sts q)) by (rewrite length_map; exact Lt').
  set (P := fun i => ld (mem_bytes (si_mem q)) (tab_hdr i) 4).
  assert (HP : forall k, (0 <= P k < 2 ^ 32)%Z) by (intros k; apply ld4_range).
  assert (Hkps : List.length (cp_kps q p) = List.length (cp_tgs p)) by (unfold cp_kps; rewrite V, length_seq; lia).
  pose proof (kps_kept L q p F s [] Static Reach) as Kv.
  assert (Lw' : forall k tk rk tg, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
      nth_error (cp_tgs p) k = Some tg ->
      lwf1x (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) k tk (List.length rk) /\
      lwf2 (si_top q) (mem_bytes (s_mem s)) k tk (List.length rk) tg /\
      lwfY (si_top q) P (mem_bytes (s_mem s)) k tk (List.length rk) tg).
  { intros k tk rk tg Ek Er' Eg'. destruct (Lw k tk rk tg Ek Er' Eg') as [L1 L2].
    split; [exact L1 |]. split; [exact L2 |].
    exact (suffix_lwfY q p F s rd tabs rows h hp Pre Static Ready Reach k tk rk tg Ek Er' Eg'). }
  set (m0 := mem_bytes (s_mem s)) in *.
  pose proof (keep_view_wp (si_module q) (si_sts q) (cp_tgs p) rows (si_outs q) rd hp h (si_top q)
    (N.of_nat (si_base q)) m0 P (cp_kps q p) FlatS ltac:(lia) Hbg Bnds
    (fun k tk Ek => proj1 (proj2 (Tabs k tk Ek))) (fun k tk Ek => proj2 (proj2 (Tabs k tk Ek))) CapD
    (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p) (cp_kf p) (cp_kq p) Nd
    (s_globals s) (mem_pages (s_mem s)) HG1 Hpg (fun k tk Ek => proj1 (Tabs k tk Ek)) Lr Lt' HP Hkps
    F s zp ze zs zl zq zd zf eq_refl eq_refl eq_refl K0 Kp Ke Ks Kl Kq Kd Kf Kv Own Lw' Os Ds) as W.
  unfold wp in W. unfold cp_keep_v in Keep. rewrite Keep in W. destruct W as [_ I].
  set (m1 := lows_mem P m0 0 (cp_tgs p)) in *.
  destruct (keep_results (si_module q) (si_sts q) (map no_ya (cp_tgs p)) rows (si_outs q) rd hp h (si_top q)
    (N.of_nat (si_base q)) m1 FlatS ltac:(lia) Hbg Bnds (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p)
    (cp_kf p) (cp_kq p) (s_globals s) (mem_pages (s_mem s)) Hpg Lr Lt1 s' I)
    as (d & f & Db & Kd' & Kf' & Gl' & Pg' & Val & Ret & Os' & Ds' & Pay & Cap & P1 & P2).
  assert (Cb : forall k, cbuf m1 k = cbuf m0 k) by (intros k; apply lows_cbuf).
  assert (Ce : forall k tk, cend m1 k tk = cend m0 k tk) by (intros k tk; apply lows_cend).
  exists d, f. split; [exact Db |]. split; [exact Kd' |]. split; [exact Kf' |]. split; [exact Gl' |].
  split; [exact Pg' |]. split; [exact Val |]. split; [exact Ret |].
  split.
  { destruct Os' as [Len O]. split; [exact Len |]. intros i ts rs Et Er'.
    destruct (O i ts rs Et Er') as (Ib & Oh & Og & Oc & l & Fh & Fg & Fc & Eu).
    split; [exact Ib |]. split; [exact Oh |]. split; [exact Og |].
    split; [intros k tk Ek; rewrite <- Cb, <- Ce; exact (Oc k tk Ek) |].
    exists l. split; [exact Fh |]. split; [exact Fg |].
    split; [intros k tk Ek; rewrite <- Cb, <- Ce; exact (Fc k tk Ek) | exact Eu]. }
  split.
  { eapply Forall_impl; [| exact Ds']. intros dt [X1 [X2 X3]].
    split; [exact X1 |]. split; [exact X2 |]. intros k tk Ek. rewrite <- Cb, <- Ce. exact (X3 k tk Ek). }
  split; [exact A |]. split; [exact Eg |]. split; [exact Pay |].
  split; [| split; [exact P1 | exact P2]].
  intros k tk Ek. pose proof (Cap k tk Ek) as C. unfold capF, plc in C |- *. rewrite Cb, Ce in C. exact C.
Qed.

(** The epilogue's control: [keep_lows] writes memory only, then
    [cstep]'s keep code on the result types with no array left. *)
Lemma step_keep_control_v : forall q p F s rd tabs rows h hp,
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  wp (si_module q) (exec F (si_module q)) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s []
    (keep_control q p h hp).
Proof.
  intros q p F s rd tabs rows h hp Pre V Static Ready Reach.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & _ & Ltc & _).
  destruct (fresh_kq_vt _ _ _ _ _ E11) as (c11 & E11v & _).
  pose proof (keep_locals_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4 E5 E6 E7 E8 E9 E10 E11v) as Nd.
  pose proof Ready as (_ & _ & _ & A & Eg & Kh & _).
  pose proof Pre as (_ & _ & _ & [Owned _] & FlatS & _ & _ & Bound & Gap & _).
  assert (Top : (si_top q < 2 ^ 32)%N).
  { destruct (proj1 Owned) as (hp0 & g1 & g' & E & A0 & _).
    destruct A0 as (g0 & _ & _ & _ & H32 & _).
    unfold si_globals in E. injection E as E1 _ _. apply N2Z.inj in E1. subst hp0.
    rewrite Nat2N.inj_add in Bound. lia. }
  pose proof A as (gt & Egt & Msz & H8 & H32 & Pg).
  assert (Lt' : List.length (cp_tgs p) = List.length (si_sts q)) by (rewrite Tg; exact Ltc).
  set (P := fun i => ld (mem_bytes (si_mem q)) (tab_hdr i) 4).
  assert (HP : forall k, (0 <= P k < 2 ^ 32)%Z) by (intros k; apply ld4_range).
  assert (Hkps : List.length (cp_kps q p) = List.length (cp_tgs p)) by (unfold cp_kps; rewrite V, length_seq; lia).
  pose proof (kps_kept L q p F s [] Static Reach) as Kv.
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & A0 & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof (proj1 (suffix_at_v q p F s rd tabs rows h hp Pre Static Ready Reach)) as (_ & _ & _ & Bh & _).
  apply (keep_lows_wp (si_module q) (exec F (si_module q)) P HP (cp_tgs p) 0 (cp_kps q p) _ s [] _ Hkps
    ltac:(intros i kp0 E; exact (Kv i kp0 E))).
  { rewrite Lt'. cbn [Nat.add]. unfold heap_base in Hbg. lia. }
  { rewrite Lt'. cbn [Nat.add]. unfold heap_base in Hbg. lia. }
  unfold cp_keep_v. rewrite (deep_keeps_flat 0 (cp_kf p) (si_sts q) FlatS), app_nil_l.
  set (s1 := with_mem s (mk_mem (lows_mem P (mem_bytes (s_mem s)) 0 (cp_tgs p)) (mem_pages (s_mem s)))).
  assert (A1 : arena (s_globals s1) (s_mem s1) hp).
  { exists gt. unfold s1. cbn [with_mem s_globals s_mem mem_pages]. unfold mem_size in *. cbn [mem_pages].
    split; [exact Egt |]. auto. }
  apply (keep_control_wp (si_module q) F (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p)
    (cp_kf p) (cp_kq p) (cp_kh p) (map no_ya (cp_tgs p)) (si_sts q) s1 hp (si_top q) (si_tail q) h Nd
    ltac:(exact Eg) A1 Top ltac:(exact Kh)).
Qed.

Lemma step_keep_values_v : forall q p F s rd tabs rows h hp s',
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s [] =
    ONormal s' [] ->
  forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) hp j tys rs.
Proof.
  intros q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep j tys rs Ej Er.
  destruct (step_keep_facts_v q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep)
    as (d & f & _ & _ & _ & _ & _ & Val & _).
  exact (ctabF_ctab _ _ _ _ _ _ _ (Val j tys rs Ej Er)).
Qed.

Lemma step_keep_outputs_v : forall q p F s rd tabs rows h hp s',
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s [] =
    ONormal s' [] ->
  saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q)
    (N.of_nat (si_base q)) hp h (si_outs q) rd s'.
Proof.
  intros q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep.
  destruct (step_keep_facts_v q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep)
    as (d & f & _ & _ & _ & _ & Pg & _ & _ & [Len O] & _ & A & _).
  pose proof A as (gt & _ & Msz & _).
  split; [unfold mem_size in *; rewrite Pg; exact Msz |]. split; [exact Len |].
  intros i ts rs Et Er. destruct (O i ts rs Et Er) as (Ib & _ & _ & _ & l & Fh & Fg & _ & Ea).
  split; [exact Ib |]. exists l. split; [split; [exact Fh | exact Fg] | exact Ea].
Qed.

Lemma step_retained_bound_v : forall q p F s rd tabs rows h hp s' flag d,
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s [] =
    ONormal s' [] ->
  lv s' (cp_kf p) (V32 flag) -> lv s' (cp_kd p) (V32 (Z.of_N d)) ->
  (forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) hp j tys rs) ->
  let top := kept_top flag d hp in
  heap_base (List.length (si_sts q)) <= top <= hp /\
  Forall (fun dt => data_ok (d_offset dt) (d_bytes dt) (mem_bytes (s_mem s')) top) (wm_data (si_module q)) /\
  forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) top j tys rs.
Proof.
  intros q p F s rd tabs rows h hp s' flag d Pre V Static Ready Reach Keep Kf Kd Vals top.
  destruct (step_keep_facts_v q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep)
    as (d0 & f0 & Db & Kd0 & Kf0 & _ & _ & Val & Ret & _ & Ds & A & Eg).
  unfold lv in Kd, Kd0, Kf, Kf0. rewrite Kd in Kd0. injection Kd0 as Ed. apply N2Z.inj in Ed. subst d0.
  rewrite Kf in Kf0. injection Kf0 as <-.
  pose proof Pre as (_ & _ & _ & [Owned _] & _ & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & _ & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof (proj1 (suffix_at_v q p F s rd tabs rows h hp Pre Static Ready Reach)) as (_ & _ & _ & Bh & _).
  assert (Top : si_top q <= top <= hp).
  { unfold top, kept_top. destruct (Z.eqb (wrap I32 flag) 0); lia. }
  split; [lia |]. split.
  - eapply Forall_impl; [| exact Ds]. intros dt [Hd _].
    apply (data_ok_mono _ _ (mem_bytes (s_mem s')) (mem_bytes (s_mem s')) (si_top q) top);
      [split; [intros x _; reflexivity | lia] | exact Hd].
  - intros j tys rs Ej Er. unfold top, kept_top.
    destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
    + exact (ctabF_ctab _ _ _ _ _ _ _ (Ret eq_refl j tys rs Ej Er)).
    + exact (Vals j tys rs Ej Er).
Qed.

Lemma step_keep_ownership_v : forall q p F s rd tabs rows h hp s' flag d,
  step_pre_by gen rep L q -> si_v q = true -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p) s [] =
    ONormal s' [] ->
  lv s' (cp_kf p) (V32 flag) -> lv s' (cp_kd p) (V32 (Z.of_N d)) ->
  cown (si_sts q) rows (mem_bytes (s_mem s')) (kept_top flag d hp) /\
  (forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ins_payloads_out (mem_bytes (s_mem s')) j tys (List.length rs)) /\
  caps_apart (si_module q) (si_sts q) (mem_bytes (s_mem s')).
Proof.
  intros q p F s rd tabs rows h hp s' flag d Pre V Static Ready Reach Keep Kf Kd.
  destruct (step_keep_facts_v q p F s rd tabs rows h hp s' Pre V Static Ready Reach Keep)
    as (d0 & f0 & Db & Kd0 & Kf0 & _ & _ & Val & Ret & _ & Ds & _ & _ & Pay & Cap & P1 & P2).
  unfold lv in Kd, Kd0, Kf, Kf0. rewrite Kd in Kd0. injection Kd0 as Ed. apply N2Z.inj in Ed. subst d0.
  rewrite Kf in Kf0. injection Kf0 as <-.
  pose proof Pre as (_ & _ & _ & [Owned _] & _ & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & _ & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof (proj1 (suffix_at_v q p F s rd tabs rows h hp Pre Static Ready Reach)) as (_ & _ & _ & Bh & Tabs & _).
  set (m0 := mem_bytes (s_mem s)) in *. set (m := mem_bytes (s_mem s')) in *.
  assert (Lim : forall k k' tk tk' rk, k <> k' -> nth_error (si_sts q) k = Some tk ->
    nth_error (si_sts q) k' = Some tk' -> nth_error rows k = Some rk ->
    ctabF (cbuf m k') (cend m k' tk') m (kept_top flag d hp) k tk rk).
  { intros k k' tk tk' rk Ne Ek Ek' Er. unfold kept_top.
    destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
    - exact (P1 k k' tk tk' rk d Ne Ek Ek' Er (or_intror (conj eq_refl eq_refl))).
    - exact (P1 k k' tk tk' rk hp Ne Ek Ek' Er (or_introl eq_refl)). }
  split; [| split; [exact Pay |]].
  - split; [| split; [| split]].
    + intros j tys l Ej El. unfold kept_top. destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
      * exact (Ret eq_refl j tys l Ej El).
      * exact (Val j tys l Ej El).
    + intros j tys Ej. pose proof (proj2 (proj2 (Tabs j tys Ej))) as H0. cbv zeta in H0. fold m0 in H0.
      destruct (Cap j tys Ej) as [X | [X | X]]; intros x Lo Hi.
      * apply (H0 x); lia.
      * right. lia.
      * lia.
    + intros i j ti tj Ei Ej Ne. exact (P2 i j ti tj Ne Ei Ej).
    + intros i j ti tj l Ei Ej El Ne. exact (Lim j i tj ti l (not_eq_sym Ne) Ej Ei El).
  - intros j tys dt Ej Hd. unfold dataF in Ds. rewrite Forall_forall in Ds. destruct (Ds dt Hd) as [[Dl _] [_ Oc]].
    destruct (Cap j tys Ej) as [X | [X | X]].
    + intros x Lo Hi. destruct (Oc j tys Ej x Lo Hi); lia.
    + intros x Lo Hi. left. lia.
    + intros x Lo Hi. lia.
Qed.

(** The keep-view variant's step: [step_sound]'s statement. *)
Theorem step_sound_v : forall q F s st, step_pre_by gen rep L q -> si_v q = true ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st -> step_result q s st.
Proof.
  intros q F s st Pre V Run.
  destruct (gen_plan q Pre) as [p Static].
  pose proof (fun F => step_input_wp L q p F Pre Static) as Input.
  pose proof Static as (Fn & Params & Results & Body0 & Other).
  assert (Body : fn_body (cp_fn p) = save_code q p ++ cp_ip p ++ cp_prefix p ++ cp_suffix p ++
    keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p ++ cp_finish p).
  { rewrite Body0. unfold cp_epi. rewrite V. reflexivity. }
  pose proof Pre as (_ & _ & _ & [Owned0 _] & _ & _ & _ & _ & _ & _).
  destruct (proj1 Owned0) as (hp0 & g10 & tl0 & E0 & A0 & [Hbg Hle] & _).
  unfold si_globals in E0. injection E0 as E1 E2 E3. apply N2Z.inj in E1, E2. subst hp0 g10 tl0.
  pose proof A0 as (gt0 & _ & Msz0 & _ & H320 & _).
  assert (W : forall f, wp (si_module q) (exec f (si_module q))
    (save_code q p ++ cp_ip p ++ cp_prefix p ++ cp_suffix p ++
     keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p ++ cp_finish p)
    (mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q))
    [] (step_result q)).
  { intros f. unfold save_code. apply saves_wp.
    { cbn [s_mem]. unfold cp_kps. rewrite V, length_seq. unfold heap_base in Hbg. cbn [Nat.add]. lia. }
    { unfold cp_kps. rewrite V, length_seq. unfold heap_base in Hbg. cbn [Nat.add]. lia. }
    { exact (call_kps_typed L q p Static). }
    change (saved_state (mem_bytes (si_mem q)) 0 (cp_kps q p)
      (mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q))) with (entry_state q p).
    apply wp_app. eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (Input f))].
    intros s0 st0 [InputRun Ready]. apply wp_app.
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _
      (step_prefix_wp_by L Lni LniF q p f s0 st0 Pre Static (gen_ni q p Pre Static) Ready))].
    intros s1 st1 [PrefixRun Prefix]. apply wp_app.
    assert (Reached : step_reached q p f (cp_ip p ++ cp_prefix p) s1 st1).
    { unfold step_reached. rewrite seq_app, InputRun. exact PrefixRun. }
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _
      (step_suffix_save_v q p f s1 st1 Pre Static Prefix Reached))].
    intros s2 st2 [SuffixRun [[-> (rd & tabs & rows & h & hp & Saved & _)] _]].
    rewrite app_assoc. apply wp_app.
    assert (Reached2 : suffix_reached q p f s2 []).
    { unfold suffix_reached, step_reached. rewrite !seq_app, InputRun. cbn.
      rewrite seq_app, PrefixRun. exact SuffixRun. }
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _
      (step_keep_control_v q p f s2 rd tabs rows h hp Pre V Static Saved Reached2))].
    intros s3 st3 [Keep [-> [A [Globals [Kh (flag & d & Kf & Kd)]]]]].
    pose proof (step_keep_values_v q p f s2 rd tabs rows h hp s3 Pre V Static Saved Reached2 Keep) as Values.
    destruct (step_retained_bound_v q p f s2 rd tabs rows h hp s3 flag d Pre V Static Saved Reached2 Keep Kf Kd Values)
      as [Bound [Data Tables]].
    destruct (step_keep_ownership_v q p f s2 rd tabs rows h hp s3 flag d Pre V Static Saved Reached2 Keep Kf Kd)
      as [Own [Self Apart]].
    pose proof (step_keep_outputs_v q p f s2 rd tabs rows h hp s3 Pre V Static Saved Reached2 Keep) as Outputs.
    pose proof Saved as (Eval & Erase & Len & Rest).
    assert (C : cinv (si_module q) (si_sts q) rows
      (V32 (Z.of_N hp) :: V32 (Z.of_N (kept_top flag d hp)) :: si_tail q) (s_mem s3)).
    { eapply cinv_keep_top; [rewrite <- Globals; exact A | exact Bound | exact Data | exact Len | exact Tables]. }
    unfold cp_finish. apply (keep_finish_wp (si_module q) (exec f (si_module q))
      (cp_kf p) (cp_kd p) flag (Z.of_N d) (Z.of_N hp) (Z.of_N (si_top q)) (si_tail q) s3 []
      [ILocalGet (cp_kh p)] _ Kf Kd Globals).
    apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |]. apply wp_nil.
    exists rd, tabs, rows, h. split; [exact Eval |]. split; [exact Erase |]. split; [reflexivity |].
    cbn [with_globals s_globals s_mem].
    assert (Et : (if Z.eqb (wrap I32 flag) 0 then Z.of_N d else Z.of_N hp) = Z.of_N (kept_top flag d hp)).
    { unfold kept_top. destruct (Z.eqb (wrap I32 flag) 0); reflexivity. }
    rewrite Et. split.
    - split; [split; [exact C | exists (kept_top flag d hp); split; [reflexivity | exact Own]] | split; [exact Self | exact Apart]].
    - apply (saved_outputs_decode _ _ _ _ _ _ _ _ _ Outputs).
      destruct Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Flat & Code & DataTail). exact Flat. }
  destruct (invoke_prefix_normal (si_module q) (si_entry q) (cp_fn p)
    (save_code q p ++ cp_ip p ++ cp_prefix p ++ cp_suffix p ++
     keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p ++ cp_finish p) []
    (Z.of_nat (si_base q)) (si_globals q) (si_mem q) F s st (step_result q)
    Fn Params ltac:(rewrite app_nil_r; exact Body) ltac:(intros; apply W) Run)
    as (f & s1 & st1 & Ef & Seq & Result & Out).
  destruct Result as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  rewrite Results in Out. cbn [seq] in Out. rewrite Stack in Out.
  cbn [call_out List.length Nat.eqb app s_locals] in Out. injection Out as <- <-.
  exists rd, tabs, rows, h. auto.
Qed.

End AssemblyV.

(** ** On genh's code *)

Section AssemblyVH.
Variable L : prim_lib.
Hypothesis library_values : lib_ok alloc L.
Hypothesis library_footprints : lib_okF alloc L.
Hypothesis step_suffix_save_v : forall q p F s st, step_pre L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').

Let Lni := lib_ok_ni_of alloc L library_values.

Lemma step_sound_vh : forall q F s st, step_pre L q -> si_v q = true ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st -> step_result q s st.
Proof.
  exact (step_sound_v L library_values library_footprints genh_checked (fun _ => crep)
    (step_generated_plan L Lni) (plan_no_ins L) step_suffix_save_v).
Qed.

Theorem step_tick_sound_v : forall q F s st state inputs,
  step_pre L q -> si_v q = true -> crep (si_prog q) (map GA (si_rows q)) state ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm inputs) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st ->
  exists rd tabs rows h state' adds dels outputs,
    genc_tick (si_gc q) (tagged (si_rows q)) inputs = Some (tabs, adds, dels, outputs) /\
    tick (si_fuel q) (si_prog q) state inputs = Some (state', outputs) /\
    gtabs_ok (si_fuel q) (si_prog q) KH tabs state' /\
    crep (si_prog q) (map GA rows) state' /\
    adds = Rules.fresh state' state /\ dels = Rules.fresh state state' /\
    st = [V32 (Z.of_N h)] /\ carried_ready (si_module q) (si_sts q) rows (s_globals s) (s_mem s) /\
    decode_rels (getm (s_mem s)) (si_outs q) (N.to_nat h) =
      (if wc_oks (si_outs q) rd then Some rd else None) /\
    outputs = facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd) /\
    adds = facts_of (gk_states (si_gc q))
      (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd)) /\
    dels = facts_of (gk_states (si_gc q))
      (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd).
Proof.
  intros q F s st state inputs Pre V Rep Facts Run.
  destruct (step_sound_vh q F s st Pre V Run) as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  set (adds := facts_of (gk_states (si_gc q))
    (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd))).
  set (dels := facts_of (gk_states (si_gc q))
    (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd)).
  set (outputs := facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd)).
  assert (Tick : genc_tick (si_gc q) (tagged (si_rows q)) inputs = Some (tabs, adds, dels, outputs)).
  { unfold genc_tick. rewrite <- Facts, Eval. reflexivity. }
  destruct (genh_inplace_spec (si_fuel q) (si_prog q) (si_gc q) (si_rows q) state inputs
    tabs adds dels outputs (proj1 Pre) Rep Tick) as (state' & T & R & A & D & Frame).
  exists rd, tabs, rows, h, state', adds, dels, outputs.
  split; [exact Tick |]. split; [exact T |]. split; [exact R |].
  split; [rewrite <- Erase; exact R |]. auto 12.
Qed.

Theorem step_gst_sound_v : forall q F s st c own t inputs,
  step_pre L q -> si_v q = true -> gst_ok c -> gs_mode c = Some (si_gc q, KH) ->
  gst_tabs c (si_gc q) own = Some t -> pre KH t = tagged (si_rows q) ->
  si_fuel q = cst_fuel (gs_c c) -> si_prog q = cst_prog (gs_c c) ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm inputs) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st ->
  step_result q s st /\ exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick (si_fuel q) (si_prog q) (cst_db (gs_c c)) inputs =
      Some (cst_db (gs_c (gp_new sp)), outputs).
Proof.
  intros q F s st c own t inputs Pre V Ok Mode Tabs Tag Fuel Prog Facts Run.
  pose proof (step_sound_vh q F s st Pre V Run) as Result. split; [exact Result |].
  destruct Result as (rd & tabs & rows & h & Eval & Rest).
  assert (Tick : exists adds dels outputs,
    genc_tick (si_gc q) (pre KH t) inputs = Some (tabs, adds, dels, outputs)).
  { rewrite Tag. unfold genc_tick. rewrite <- Facts, Eval. eauto. }
  destruct Tick as (adds & dels & outputs & Tick).
  set (sp := mk_gstep c (mk_gst (cst_after (gs_c c) adds dels) (gs_mode c) (Some tabs))
    (mk_step (gs_c c) (cst_after (gs_c c) adds dels) adds dels)).
  assert (E : gst_tick c own inputs = Some (sp, outputs)).
  { unfold gst_tick, sp. rewrite Mode, Tabs. cbn [pre_in]. rewrite Tick. reflexivity. }
  pose proof (gst_tick_spec c own inputs Ok) as H. rewrite E in H.
  destruct H as (T & Step & Next & Rest'). exists sp, outputs.
  rewrite Fuel, Prog. auto.
Qed.

End AssemblyVH.

Timeout 300 Print Assumptions suffix_at_v.
Timeout 300 Print Assumptions step_keep_facts_v.
Timeout 300 Print Assumptions step_sound_v.
Timeout 300 Print Assumptions step_tick_sound_v.
Timeout 300 Print Assumptions step_gst_sound_v.
