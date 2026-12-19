(** * Output footprints for the concrete replacement-state prefix *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Rules Gir GirGen GirProof GirInPlace GirFrame GirFuseView
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmSimAll GirWasmWrites
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll GirWasmGlobalFrame
  GirWasmCarried GirWasmCarriedStep GirWasmCarriedStepObl GirWasmCarriedSuffixTab
  GirWasmCarriedStateShape GirWasmCarriedStateLayout GirWasmCarriedStateTrace GirWasmCarriedStateFoot
  GirWasmCarriedStateAlloc GirWasmCarriedRowRelocate GirWasmCarriedOutputOperands GirWasmCarriedDeltaMerge
  GirWasmCarriedLoadClose GirWasmOutputTrace GirGenStateScope WasmLib WasmLibStFoot.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Lemma proved_st_table_available_b : forall use_ins q p G s hp,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k i, nth_error (cp_tables p) k = Some (XGlob i) ->
    exists tk pt ct v, tab_arr q p G s k tk pt ct v.
Proof.
  intros use_ins q p G s hp Pre Static Inv k i Table.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (Step & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & Lts & Ltc & _).
  assert (Lt : List.length tc = List.length (cp_tables p)) by exact (cexps_length _ _ _ _ _ _ _ _ _ Ec).
  assert (K : (k < List.length tc)%nat) by (rewrite Lt; apply nth_error_Some; congruence).
  destruct (nth_error tc k) as [t|] eqn:Et; [| apply nth_error_None in Et; lia].
  destruct (nth_error (si_sts q) k) as [tk|] eqn:Ek; [| apply nth_error_None in Ek; lia].
  destruct (plan_tables_checked _ _ _ Static) as [Checked _].
  rewrite Tg in Checked.
  destruct (tab_type_ok_nth _ _ _ _ _ Checked Ltc Et Ek) as [TypeT | TypeT].
  2: { pose proof (proved_st_tables_arrays_b _ _ _ Pre Static) as Arrays. rewrite Tg, forallb_forall in Arrays.
       specialize (Arrays _ (nth_error_In _ _ Et)). rewrite TypeT in Arrays. discriminate. }
  subst t.
  destruct (cexps_nth_type _ _ _ _ _ _ _ _ _ _ _ Ec Et) as (e & ci & body & cf & Ee & Comp).
  rewrite Table in Ee. injection Ee as <-. cbn [cexp] in Comp.
  destruct (nth_error (cp_Gs p) i) as [[ty kl]|] eqn:Slot; [| discriminate].
  injection Comp as Tyi _ _. subst ty.
  pose proof Inv as (_ & _ & _ & _ & Env & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Slot) as (v & Ev & Rv).
  destruct (rflat_YA _ _ _ _ _ Rv) as (pt & ct & rows & Slice & V & Rest).
  exists tk, pt, ct, v. split; [exact Ek |]. exists i, kl. auto.
Qed.

Lemma proved_st_table_available : forall q p G s hp,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k i, nth_error (cp_tables p) k = Some (XGlob i) ->
    exists tk pt ct v, tab_arr q p G s k tk pt ct v.
Proof. exact (proved_st_table_available_b true). Qed.

Lemma layout_output_cases : forall n xs declared tables es,
  tables = map fst xs ->
  es = declared ++ map (fun x => fst (snd x)) xs ++ map (fun x => snd (snd x)) xs ->
  Forall (next_old_before n) xs -> forallb (globals_below n) declared = true ->
  forall e, In e es -> globals_below n e = true \/
    exists i old tys, (old < n)%nat /\ In (XGlob i) tables /\
      (e = dec_rows (XPrim (PMinusRows tys) [XPrim PToList [XGlob i]; XPrim PToList [XGlob old]]) tys \/
       e = dec_rows (XPrim (PMinusRows tys) [XPrim PToList [XGlob old]; XPrim PToList [XGlob i]]) tys).
Proof.
  intros n xs declared tables es Tables Outputs Olds Scope e InE.
  rewrite Outputs in InE. apply in_app_or in InE as [Decl | Delta].
  - left. exact (proj1 (forallb_forall _ _) Scope _ Decl).
  - right. apply in_app_or in Delta as [Add | Del].
    + apply in_map_iff in Add as (x & Eq & InX).
      destruct (proj1 (Forall_forall _ _) Olds _ InX) as (i & old & tys & Before & X).
      exists i, old, tys. split; [exact Before |]. split.
      * rewrite Tables. apply in_map_iff. exists x. split; [rewrite X; reflexivity | exact InX].
      * left. rewrite X in Eq. cbn [fst snd] in Eq. symmetry; exact Eq.
    + apply in_map_iff in Del as (x & Eq & InX).
      destruct (proj1 (Forall_forall _ _) Olds _ InX) as (i & old & tys & Before & X).
      exists i, old, tys. split; [exact Before |]. split.
      * rewrite Tables. apply in_map_iff. exists x. split; [rewrite X; reflexivity | exact InX].
      * right. rewrite X in Eq. cbn [fst snd] in Eq. symmetry; exact Eq.
Qed.

Lemma tab_arr_unique : forall q p G s k tk pt ct v tk' pt' ct' v',
  tab_arr q p G s k tk pt ct v -> tab_arr q p G s k tk' pt' ct' v' ->
  tk = tk' /\ pt = pt' /\ ct = ct' /\ v = v'.
Proof.
  intros q p G s k tk pt ct v tk' pt' ct' v'
    (St & i & kl & T & Ty & Sl & V) (St' & i' & kl' & T' & Ty' & Sl' & V').
  assert (A : tk = tk') by congruence. subst tk'.
  assert (B : i = i') by congruence. subst i'.
  assert (C : kl = kl') by congruence. subst kl'.
  repeat split; congruence.
Qed.

Lemma proved_st_table_copy_b : forall use_ins q p F s st hp G k tk pt ct v j tj pj cj vj,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  tab_arr q p G s k tk pt ct v -> tab_arr q p G s j tj pj cj vj ->
  exists rows, vj = GA rows /\
    table_copy_certificate (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (tab_ty tj) pj cj rows.
Proof.
  intros use_ins q p F s st hp G k tk pt ct v j tj pj cj vj Pre Static Reach Rd Inv Tab TabJ.
  destruct (proved_st_table_birth_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv _ _ _ _ _ TabJ)
    as (rows & Vj & Value & Birth & DB & Prior).
  exists rows. split; [exact Vj |].
  destruct (Nat.eq_dec j k) as [-> | Ne].
  - destruct (tab_arr_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Tab TabJ) as [T [P [C V]]].
    right. split; [congruence |]. eexists; exact Birth.
  - left. pose proof (proved_st_table_values_apart_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
      _ _ _ _ _ _ _ _ _ _ Tab TabJ Ne) as Foot.
    rewrite Vj in Foot. exact Foot.
Qed.

Lemma proved_st_table_copy : forall q p F s st hp G k tk pt ct v j tj pj cj vj,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  tab_arr q p G s k tk pt ct v -> tab_arr q p G s j tj pj cj vj ->
  exists rows, vj = GA rows /\
    table_copy_certificate (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (tab_ty tj) pj cj rows.
Proof. exact (proved_st_table_copy_b true). Qed.

Lemma mpostF_result_at : forall a b G e t cE n hp sb stb se ste he v words,
  mpostF a b G [] e t (c_locals cE) n hp sb stb se ste ->
  arena (s_globals se) (s_mem se) he -> geval G [] e = Some v -> ste = rev words ++ stb ->
  fsY a b (mem_bytes (s_mem se)) he t words v.
Proof.
  intros a b G e t cE n hp sb stb se ste he v words
    (Ty & he0 & Gr & v0 & ws0 & Eval0 & Stack0 & Foot) Ar Eval Stack.
  assert (V : v0 = v) by congruence. subst v0.
  assert (W : ws0 = words) by (apply (rev_app_inj _ _ stb); congruence). subst ws0.
  assert (H : he0 = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar]).
  subst he0. exact Foot.
Qed.

Theorem proved_st_output_footprints_b : forall use_ins q p F s st hp G vs ws,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v, tab_arr q p G s k tk pt ct v ->
    fsYs (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs.
Proof.
  intros use_ins q p F s st hp G vs ws Pre Static Reach Rd Re Stack Inv k tk pt ct v Tab.
  destruct (proved_st_replacement_layout_b _ _ _ Pre Static)
    as (C & n & earlier & ds & xs & declared & Defs & N & Scope & Replacements & Olds &
      Dscope & Oscope & Tables & Outputs).
  assert (MapTables : cp_tables p = map fst xs)
    by (rewrite Tables, (replacement_defs_tables _ _ _ _ _ Replacements); reflexivity).
  destruct (proved_st_table_birth_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv _ _ _ _ _ Tab)
    as (target_rows & Vtarget & ValueTarget & Birth & DataBound & Prior).
  pose proof Tab as (St & it & kt & TableT & SlotT & SliceT & ValT).
  pose proof (table_global_index _ _ _ _ _ Tables TableT) as Index.
  assert (Visible : (n <= List.length (cp_Gs p))%nat).
  { assert (It : (it < List.length (cp_Gs p))%nat) by (apply nth_error_Some; congruence). lia. }
  assert (Prior0 : forall i0 t0 k0 v0, (i0 < n)%nat ->
    nth_error (cp_Gs p) i0 = Some (t0, k0) -> nth_error G i0 = Some v0 ->
    rflat (mem_bytes (s_mem s)) (Z.to_N pt) t0 (lslice (s_locals s) k0 (nflat t0)) v0).
  { intros i0 t0 k0 v0 Before Et Ev. exact (Prior it i0 t0 k0 v0 TableT ltac:(lia) Et Ev). }
  assert (Data : outs (Z.to_N pt) (cap_hi tk pt ct) (heap_base (List.length (si_sts q)))
    (N.of_nat (List.length (c_data (cp_cE p))))).
  { unfold outs. intros x Lo Hi. left. lia. }
  assert (Order : Z.to_N pt <= cap_hi tk pt ct) by (unfold cap_hi; lia).
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ext2 & _ & Good & _ & CompOut & _).
  assert (Each : forall e, In e (cp_es p) -> forall ci t body cf sb stb hb se ste he value words,
    cexp proved_lib_st (heap_base (List.length (si_sts q))) (cp_Gs p) [] e ci = Some (t, body, cf) ->
    ext cf (cp_cE p) ->
    minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
      (cp_Gs p) [] G [] (List.length (c_locals ci)) hb sb ->
    seq (step (si_module q) (exec F (si_module q))) body sb stb = ONormal se ste ->
    grown (List.length (c_locals ci)) hb sb he se ->
    geval G [] e = Some value -> ste = rev words ++ stb ->
    mono (mem_bytes (s_mem se)) (mem_bytes (s_mem s)) he hp ->
    frame (List.length (c_locals cf)) (s_locals se) (s_locals s) ->
    fsY (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem se)) he t words value).
  { intros e InE ci t body cf sb stb hb se ste he value words Compile Ext InvB Run Gr Eval Out Future Locals.
    assert (Ar : arena (s_globals se) (s_mem se) he) by exact (proj1 (proj2 (proj2 Gr))).
    assert (MoB : mono (mem_bytes (s_mem sb)) (mem_bytes (s_mem s)) hb hp)
      by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr))) | exact Future]).
    assert (FrameB : frame (List.length (c_locals ci)) (s_locals sb) (s_locals s)).
    { eapply frame_trans; [exact (proj1 Gr) |]. eapply frame_mono;
        [exact (proj1 (cexp_wbelow _ _ _ _ _ _ _ _ _ Compile)) | exact Locals]. }
    pose proof (framed_global_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InvB FrameB SlotT ValT) as Rtarget.
    change (rflat (mem_bytes (s_mem sb)) hb (YA (tab_ty tk)) (lslice (s_locals s) kt 2) v) in Rtarget.
    rewrite SliceT in Rtarget.
    pose proof (array_capacity_bound _ _ _ _ _ _ Rtarget) as Bound.
    destruct (layout_output_cases _ _ _ _ _ MapTables Outputs Olds Oscope e InE)
      as [Scoped | (i & old & tys & OldBefore & NextIn & Cases)].
    - assert (Sim : sime_f proved_lib_st (heap_base (List.length (si_sts q))) e).
      { apply sime_f_all; [exact proved_lib_st_ok | exact proved_lib_st_okF |].
        exact (proj1 (forallb_forall _ _) Good _ InE). }
      eapply mpostF_result_at; [| exact Ar | exact Eval | exact Out].
      exact (cl_wp_run _ _ _ _ _ _ _ _
        (scoped_operand_footprint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sim Scoped Visible Compile Ext
          InvB MoB FrameB Order Bound Data Prior0) Run).
    - apply In_nth_error in NextIn as [j Ej].
      destruct (proved_st_table_available_b _ _ _ _ _ _ Pre Static Inv j i Ej) as (tj & pj & cj & vj & TabJ).
      destruct (proved_st_table_copy_b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv Tab TabJ)
        as (rj & Vj & Cert).
      destruct TabJ as (StJ & ij & kj & Ej' & SlotJ & SliceJ & ValJ).
      assert (Ieq : ij = i) by congruence. subst ij. rewrite Vj in ValJ.
      assert (FlatTj : forall ts, tab_ty tj = YT ts -> forallb WasmRows.flat_col ts = true).
      { intros ts0 Ets. pose proof Pre as (_ & _ & _ & _ & FlatAll & _).
        rewrite forallb_forall in FlatAll. specialize (FlatAll tj (nth_error_In _ _ StJ)).
        unfold tab_ty in Ets. injection Ets as <-. exact (tab_ty_flat_cols tj FlatAll). }
      assert (OldScope : globals_below n (XPrim PToList [XGlob old]) = true).
      { cbn [globals_below gok forallb]. rewrite (proj2 (Nat.ltb_lt old n) OldBefore). reflexivity. }
      destruct Cases as [-> | ->];
        eapply mpostF_result_at; [| exact Ar | exact Eval | exact Out | | exact Ar | exact Eval | exact Out].
      all: unfold mpostF;
        match type of Compile with
        cexp _ _ _ _ (dec_rows (XPrim _ [XPrim _ [XGlob ?ix]; XPrim _ [XGlob ?iy]]) _) _ = _ =>
        destruct (delta_expression_normal_footprint (heap_base (List.length (si_sts q))) (cp_Gs p) G i old
          (tab_ty tj) kj pj cj rj ix iy tys ci t body cf (si_module q) F (cp_cE p)
          sb stb hb se ste he s hp n (Z.to_N pt) (cap_hi tk pt ct)
          ltac:(auto) ltac:(auto) ltac:(auto) FlatTj SlotJ ValJ SliceJ Cert OldScope Visible Compile Ext InvB
          Ar Future Locals Order Bound Data Prior0 Run) as (Ty & Grow & vx & wx & Evx & Stx & Fx)
        end;
        split; [exact Ty |]; exists he; split; [exact Grow |]; exists vx, wx; auto.
  }
  destruct (step_output_run proved_lib_st q p F s st G proved_lib_st_ok Pre Static Reach Rd) as (sd & hd & InvD & RunOut).
  destruct (cexps_future_footprint proved_lib_st proved_lib_st_ok (cp_es p)
    (heap_base (List.length (si_sts q))) (cp_Gs p) (cp_c1 p) (cp_ts p) (cp_ce p) (cp_c2 p)
    (si_module q) F (cp_cE p) G sd [] hd s st hp (Z.to_N pt) (cap_hi tk pt ct)
    Good CompOut Ext2 InvD RunOut (minv_arena _ _ _ _ _ _ _ _ _ _ _ Inv) Each)
    as (Ty & Grow & vs0 & ws0 & Eval0 & Stack0 & Foot).
  assert (V : vs0 = vs) by congruence. subst vs0.
  rewrite app_nil_r in Stack0. assert (W : ws0 = ws).
  { apply (f_equal (@rev val)) in Stack0. rewrite Stack, !rev_involutive in Stack0. exact (eq_sym Stack0). }
  subst ws0. exact Foot.
Qed.

Theorem proved_st_output_footprints : forall q p F s st hp G vs ws,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v, tab_arr q p G s k tk pt ct v ->
    fsYs (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs.
Proof. exact (proved_st_output_footprints_b true). Qed.

Timeout 300 Print Assumptions proved_st_output_footprints.

(** Every part of the original provenance obligation, for the actual
    compiled prefix. No table-shape or provenance premise is added. *)
Theorem proved_st_prefix_tables_b : forall use_ins q p F s st hp G vs ws,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables q p G vs ws s hp.
Proof.
  intros use_ins q p F s st hp G vs ws Pre Static Reach Rd Re Stack Inv k tk pt ct v Tab.
  destruct (proved_st_prefix_allocations_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv _ _ _ _ _ Tab)
    as [Fresh [Capacity Payloads]].
  split; [exact Fresh |]. split; [exact Capacity |]. split.
  - intros k' tk' pt' ct' v' Ne Tab'. split.
    + exact (proved_st_table_buffers_apart_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
        _ _ _ _ _ _ _ _ _ _ Tab Tab' Ne).
    + exact (proved_st_table_values_apart_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
        _ _ _ _ _ _ _ _ _ _ Tab Tab' Ne).
  - split; [exact Payloads |].
    exact (proved_st_output_footprints_b _ _ _ _ _ _ _ _ _ _ Pre Static Reach Rd Re Stack Inv _ _ _ _ _ Tab).
Qed.

Theorem proved_st_prefix_tables : forall q p F s st hp G vs ws,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables q p G vs ws s hp.
Proof. exact (proved_st_prefix_tables_b true). Qed.

(** The stateful STEP assembly now has both proof obligations supplied. *)
Definition step_gst_sound_proved_st_b (use_ins : bool) :=
  step_gst_sound_st_from_provenance_b use_ins (proved_st_prefix_tables_b use_ins).

Definition step_gst_sound_proved_st := step_gst_sound_proved_st_b true.

Timeout 300 Print Assumptions proved_st_prefix_tables_b.
Timeout 300 Print Assumptions step_gst_sound_proved_st_b.
Timeout 300 Print Assumptions proved_st_prefix_tables.
Timeout 300 Print Assumptions step_gst_sound_proved_st.
Check step_gst_sound_proved_st.
