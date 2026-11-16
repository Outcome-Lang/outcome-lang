(** * Footprints of the generated delta's concrete minus call *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Gir GirGen WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmSimAll GirWasmFoot GirWasmFootSim GirWasmCons GirWasmGlobalFrame
  GirWasmCarriedStateAlloc GirWasmCarriedStateOrigin GirWasmCarriedRowRelocate
  GirWasmCarriedOutputOperands GirWasmCarriedLoadClose GirWasmCarriedDecode GirWasmCarried
  WasmLib WasmLibStFoot WasmMerge WasmMergeV
  WasmRows WasmRowFoot WasmPrims WasmPrimNil WasmBridge.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Theorem delta_merge_normal_footprint : forall db Gs G next old te kn p cnt rows i1 i2 tys c rt code c'
    M F cE s st hp se ste he sf hpf n a b,
  (i1 = next \/ i1 = old) -> (i2 = next \/ i2 = old) -> (i1 = next \/ i2 = next) ->
  (forall ts, te = YT ts -> forallb WasmRows.flat_col ts = true) ->
  nth_error Gs next = Some (YA te, kn) -> nth_error G next = Some (GA rows) ->
  lslice (s_locals sf) kn 2 = [V32 p; V32 cnt] ->
  table_copy_certificate a b (mem_bytes (s_mem sf)) hpf te p cnt rows ->
  globals_below n (XPrim PToList [XGlob old]) = true -> (n <= List.length Gs)%nat ->
  cexp proved_lib_st db Gs [] (XPrim (PMinusRows tys)
    [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) c = Some (rt, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  arena (s_globals se) (s_mem se) he ->
  mono (mem_bytes (s_mem se)) (mem_bytes (s_mem sf)) he hpf ->
  frame (List.length (c_locals c')) (s_locals se) (s_locals sf) ->
  a <= b -> b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  (forall i0 t0 k0 v0, (i0 < n)%nat -> nth_error Gs i0 = Some (t0, k0) -> nth_error G i0 = Some v0 ->
    rflat (mem_bytes (s_mem sf)) a t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  seq (step M (exec F M)) code s st = ONormal se ste ->
  map typeof (s_locals se) = c_locals cE /\ grown (List.length (c_locals c)) hp s he se /\
  exists v words,
    geval G [] (XPrim (PMinusRows tys) [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) = Some v /\
    ste = rev words ++ st /\ fsY a b (mem_bytes (s_mem se)) he rt words v.
Proof.
  intros db Gs G next old te kn p cnt rows i1 i2 tys c rt code c' M F cE s st hp se ste he sf hpf n a b
    Which1 Which2 OneNext FlatTe Slot Val Slice Cert Scope Visible Comp Ext Inv ArenaEnd Future FutureLocals Order Bound Data Prior Run.
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db
    (XPrim (PMinusRows tys) [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]])
    eq_refl _ _ _ _ _ _ Comp) as [X W].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G [] s st hp cE Ext Inv) Run)
    as (Ty & he0 & Gr & v & words & Eval & Stack & Value).
  assert (EqHe : he0 = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact ArenaEnd]).
  subst he0.
  assert (NotBot : rt <> YBot) by (intros ->; contradiction Value).
  destruct (merge_compile_inv _ _ _ _ true _ _ _ _ _ _ _ Comp NotBot)
    as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & Code & End).
  destruct (cexp_tolist_type _ _ _ _ _ _ _ _ Ea) as [Bot | [eta Eta]]; [contradiction |].
  destruct (cexp_tolist_type _ _ _ _ _ _ _ _ Eb) as [Bot | [etb Etb]]; [contradiction |].
  subst ta tb.
  destruct (proved_minus_vectors _ _ _ _ _ Inst) as (ts & Eeta & Eetb & Ert & Cases).
  assert (FlatTs : forallb WasmRows.flat_col ts = true).
  { apply FlatTe. destruct OneNext as [E1 | E2].
    - subst i1. rewrite (tolist_global_compile db Gs [] next te kn c Slot) in Ea.
      injection Ea as Et _ _. congruence.
    - subst i2. rewrite (tolist_global_compile db Gs [] next te kn c1 Slot) in Eb.
      injection Eb as Et _ _. congruence. }
  destruct Cases as [(Ef & Flat & Pos & Small) | NotFlat];
    [| rewrite FlatTs in NotFlat; discriminate NotFlat].
  subst eta etb rt f code c'.
  assert (Inline : inline_tree (YT ts) = true).
  { cbn [inline_tree]. rewrite forallb_forall in Flat |- *. intros t InT.
    apply flat_col_inline. exact (Flat _ InT). }
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XPrim PToList [XGlob i1]) eq_refl _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XPrim PToList [XGlob i2]) eq_refl _ _ _ _ _ _ Eb) as [Xb Wb].
  assert (Ext2 : ext c2 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; [exact Xb | exact Ext2]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run23).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run23) as (s2 & st2 & Run2 & Run3).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G [] s st hp cE Ext1 Inv) Run1)
    as (Ty1 & hp1 & Gr1 & va & wa & Eva & Stack1 & Rva).
  assert (Inv1 : minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c1)) hp1 s1)
    by (eapply minv_after; [exact Inv | exact (ext_length _ _ Xa) | exact Ty1 | exact Gr1]).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wb M F G [] s1 st1 hp1 cE Ext2 Inv1) Run2)
    as (Ty2 & hp2 & Gr2 & vb & wb & Evb & Stack2 & Rvb).
  destruct (rflat_YV_ws _ _ _ _ _ Rva) as (pa & cta & ra & -> & ->).
  destruct (rflat_YV_ws _ _ _ _ _ Rvb) as (pb & ctb & rb & -> & ->).
  assert (Rva2 : rflat (mem_bytes (s_mem s2)) hp2 (YV (YT ts)) [V32 pa; V32 cta] (GL ra))
    by (eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Rva]).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) as Mod.
  assert (Fn : nth_error (wm_funcs M) (inst_base proved_lib_st + List.length (c_insts c2)) = Some (f_mergev true ts))
    by exact (mod_ok_inst _ _ _ _ _ Mod Ext).
  assert (Str : nth_error (wm_funcs M) 1 = Some f_strcmp)
    by (eapply lib_prefix_funcs; [eapply mod_ok_prefix; exact Mod | reflexivity]).
  assert (Call : step M (exec F M) (ICall (inst_base proved_lib_st + List.length (c_insts c2))) s2
    (rev ([V32 pa; V32 cta] ++ [V32 pb; V32 ctb]) ++ st) = ONormal se ste).
  { cbn [seq] in Run3. destruct (step M (exec F M)
      (ICall (inst_base proved_lib_st + List.length (c_insts c2))) s2 st2) eqn:E; try discriminate.
    rewrite Stack2, Stack1, app_assoc, <- rev_app_distr in E. injection Run3 as <- <-. exact E. }
  destruct (mergev_normal_origin M true ts _ s2 st hp2 pa cta ra pb ctb rb F se ste
    Str (mod_ok_alloc _ _ _ Mod) Fn Flat Pos Small (proj1 (proj2 (proj2 Gr2))) Rva2 Rvb Call)
    as (hp3 & ct & Locals & Globals & Out & Ar3 & Grow3 & Same3 & R3 & Cap3 & Copies3).
  assert (Hp3 : hp3 = he) by (eapply arena_top; [exact Ar3 | exact ArenaEnd]). subst hp3.
  assert (Mo2 : mono (mem_bytes (s_mem s2)) (mem_bytes (s_mem sf)) hp2 hpf)
    by (eapply mono_trans; [split; eassumption | exact Future]).
  assert (Mo1 : mono (mem_bytes (s_mem s1)) (mem_bytes (s_mem sf)) hp1 hpf)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr2))) | exact Mo2]).
  assert (Mo0 : mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) hp hpf)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr1))) | exact Mo1]).
  assert (Frame2 : frame (List.length (c_locals c2)) (s_locals s2) (s_locals sf)).
  { rewrite <- Locals. exact FutureLocals. }
  assert (Frame1 : frame (List.length (c_locals c1)) (s_locals s1) (s_locals sf)).
  { eapply frame_trans; [exact (proj1 Gr2) |]. eapply frame_mono; [exact (ext_length _ _ Xb) | exact Frame2]. }
  assert (Frame0 : frame (List.length (c_locals c)) (s_locals s) (s_locals sf)).
  { eapply frame_trans; [exact (proj1 Gr1) |]. eapply frame_mono; [exact (ext_length _ _ Xa) | exact Frame1]. }
  pose proof (delta_operand_copy db Gs G next old te kn p cnt rows i1 c _ ca c1 M F cE
    s st hp s1 st1 sf hpf n a b Which1 Slot Val Slice Cert Scope Visible Ea Ext1 Inv Mo0 Frame0 Order Bound Data Prior Run1) as Copy1.
  assert (Safe1 : elems (row_relocatable a b (mem_bytes (s_mem s1)) hp1 (YT ts)) (msize (YT ts)) (Z.to_N pa) ra).
  { eapply operand_copy_result_at; [exact Copy1 | reflexivity | exact (proj1 (proj2 (proj2 Gr1))) | exact Eva | exact Stack1 | exact Inline]. }
  assert (Bound1 : b <= hp1) by (pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))); lia).
  pose proof (delta_operand_copy db Gs G next old te kn p cnt rows i2 c1 _ cb c2 M F cE
    s1 st1 hp1 s2 st2 sf hpf n a b Which2 Slot Val Slice Cert Scope Visible Eb Ext2 Inv1 Mo1 Frame1 Order Bound1 Data Prior Run2) as Copy2.
  assert (Safe2 : elems (row_relocatable a b (mem_bytes (s_mem s2)) hp2 (YT ts)) (msize (YT ts)) (Z.to_N pb) rb).
  { eapply operand_copy_result_at; [exact Copy2 | reflexivity | exact (proj1 (proj2 (proj2 Gr2))) | exact Evb | exact Stack2 | exact Inline]. }
  assert (Safe12 : elems (row_relocatable a b (mem_bytes (s_mem s2)) hp2 (YT ts)) (msize (YT ts)) (Z.to_N pa) ra)
    by (eapply vector_relocatable_frame; [exact Rva | exact Safe1 | exact (proj2 (proj2 (proj2 Gr2)))]).
  assert (Bound2 : b <= hp2) by (pose proof (proj2 (proj2 (proj2 (proj2 Gr2)))); lia).
  destruct (mergev_normal_footprint M true ts _ s2 st hp2 pa cta ra pb ctb rb F se ste a b
    Str (mod_ok_alloc _ _ _ Mod) Fn Flat Pos Small (proj1 (proj2 (proj2 Gr2))) Bound2 Rva2 Rvb Safe12 Safe2 Call)
    as (hpf0 & count & Af & Of & Foot).
  assert (Hpf0 : hpf0 = he) by (eapply arena_top; [exact Af | exact ArenaEnd]). subst hpf0.
  assert (Words : words = [V32 (Z.of_N hp2); V32 count]) by (apply (rev_app_inj _ _ st); congruence).
  assert (V : v = GL (gm true ra rb)).
  { rewrite geval_prim in Eval. cbn [gevals] in Eval. rewrite Eva, Evb in Eval. injection Eval as <-. reflexivity. }
  split; [exact Ty |]. split; [exact Gr |]. exists v, words. split; [exact Eval |]. split; [exact Stack |].
  rewrite Words, V. exact Foot.
Qed.

Timeout 300 Print Assumptions delta_merge_normal_footprint.

Theorem delta_expression_normal_footprint : forall db Gs G next old te kn p cnt rows i1 i2 tys c rt code c'
    M F cE s st hp se ste he sf hpf n a b,
  (i1 = next \/ i1 = old) -> (i2 = next \/ i2 = old) -> (i1 = next \/ i2 = next) ->
  (forall ts, te = YT ts -> forallb WasmRows.flat_col ts = true) ->
  nth_error Gs next = Some (YA te, kn) -> nth_error G next = Some (GA rows) ->
  lslice (s_locals sf) kn 2 = [V32 p; V32 cnt] ->
  table_copy_certificate a b (mem_bytes (s_mem sf)) hpf te p cnt rows ->
  globals_below n (XPrim PToList [XGlob old]) = true -> (n <= List.length Gs)%nat ->
  cexp proved_lib_st db Gs [] (dec_rows (XPrim (PMinusRows tys)
    [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) tys) c = Some (rt, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  arena (s_globals se) (s_mem se) he ->
  mono (mem_bytes (s_mem se)) (mem_bytes (s_mem sf)) he hpf ->
  frame (List.length (c_locals c')) (s_locals se) (s_locals sf) ->
  a <= b -> b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  (forall i0 t0 k0 v0, (i0 < n)%nat -> nth_error Gs i0 = Some (t0, k0) -> nth_error G i0 = Some v0 ->
    rflat (mem_bytes (s_mem sf)) a t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  seq (step M (exec F M)) code s st = ONormal se ste ->
  map typeof (s_locals se) = c_locals cE /\ grown (List.length (c_locals c)) hp s he se /\
  exists v words,
    geval G [] (dec_rows (XPrim (PMinusRows tys)
      [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) tys) = Some v /\
    ste = rev words ++ st /\ fsY a b (mem_bytes (s_mem se)) he rt words v.
Proof.
  intros db Gs G next old te kn p cnt rows i1 i2 tys c rt code c' M F cE s st hp se ste he sf hpf n a b
    Which1 Which2 OneNext FlatTe Slot Val Slice Cert Scope Visible Comp Ext Inv ArenaEnd Future FutureLocals Order Bound Data Prior Run.
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db
    (dec_rows (XPrim (PMinusRows tys) [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) tys)
    eq_refl _ _ _ _ _ _ Comp) as [X W].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G [] s st hp cE Ext Inv) Run)
    as (Ty & he0 & Gr & v & words & Eval & Stack & Value).
  assert (EqHe : he0 = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact ArenaEnd]). subst he0.
  destruct (decode_has_input _ _ _ _ _ _ _ _ _ _ Comp) as (tm & cm & cM & Cm).
  destruct (minus_tolist_type _ _ _ _ _ _ _ _ _ _ Cm) as [Bot | [ts TypeM]].
  { subst tm. rewrite (decode_bot _ _ _ _ _ _ _ _ _ Cm) in Comp.
    injection Comp as <- _ _. contradiction Value. }
  subst tm. pose proof (decode_input_type _ _ _ _ _ _ _ _ _ _ _ _ _ Cm Comp) as Ts.
  subst ts. change (cexp proved_lib_st db Gs [] (XPrim (PMinusRows tys)
    [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) c = Some (YV (tab_ty tys), cm, cM)) in Cm.
  rewrite (decode_compile _ _ _ _ _ _ _ _ _ Cm) in Comp. injection Comp as Ert Ecode Eend.
  subst rt code c'.
  assert (ExtM : ext cM cE) by (eapply ext_trans; [exact (decode_tail_ext tys cM) | exact Ext]).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db
    (XPrim (PMinusRows tys) [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]])
    eq_refl _ _ _ _ _ _ Cm) as [Xm Wm].
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (sm & stm & RunM & RunD).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wm M F G [] s st hp cE ExtM Inv) RunM)
    as (TyM & hpM & GrM & vm & wm & EvalM & StackM & ValueM).
  destruct (rflat_YV_ws _ _ _ _ _ ValueM) as (pm & ctm & rm & -> & ->).
  assert (InvM : minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals cM)) hpM sm)
    by (eapply minv_after; [exact Inv | exact (ext_length _ _ Xm) | exact TyM | exact GrM]).
  rewrite StackM in RunD.
  assert (D0 : outs hpM hpM db (N.of_nat (List.length (c_data cE)))).
  { pose proof InvM as (_ & _ & _ & [DB _] & _). unfold outs. intros x Lo Hi. left. lia. }
  assert (F0 : fsY hpM hpM (mem_bytes (s_mem sm)) hpM (YV (tab_ty tys)) [V32 pm; V32 ctm] (GL rm))
    by (apply fsY_below; [apply N.le_refl | exact ValueM]).
  destruct (decode_normal_footprint proved_lib_st db tys cM M F cE Gs G _ sm st hpM hpM hpM rm
    [V32 pm; V32 ctm] se ste proved_lib_st_ok proved_lib_st_okF Ext InvM (N.le_refl _) D0 EvalM F0 RunD)
    as (TyD & hpD & GrD & vd & wd & EvalD & StackD & FootD).
  assert (HpD : hpD = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 GrD))) | exact ArenaEnd]). subst hpD.
  assert (FutureM : mono (mem_bytes (s_mem sm)) (mem_bytes (s_mem sf)) hpM hpf)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 GrD))) | exact Future]).
  assert (FrameM : frame (List.length (c_locals cM)) (s_locals sm) (s_locals sf)).
  { eapply frame_trans; [exact (proj1 GrD) |]. eapply frame_mono;
      [exact (ext_length _ _ (decode_tail_ext tys cM)) | exact FutureLocals]. }
  destruct (delta_merge_normal_footprint db Gs G next old te kn p cnt rows i1 i2 tys c _ cm cM M F cE
    s st hp sm stm hpM sf hpf n a b Which1 Which2 OneNext FlatTe Slot Val Slice Cert Scope Visible Cm ExtM Inv
    (proj1 (proj2 (proj2 GrM))) FutureM FrameM Order Bound Data Prior RunM)
    as (TyF & GrF & vf & wf & EvalF & StackF & FootF).
  assert (Vf : vf = GL rm) by congruence. subst vf.
  assert (Wf : wf = [V32 pm; V32 ctm]) by (apply (rev_app_inj _ _ st); congruence). subst wf.
  assert (BoundM : b <= hpM) by (pose proof (proj2 (proj2 (proj2 (proj2 GrM)))); lia).
  destruct (decode_normal_footprint proved_lib_st db tys cM M F cE Gs G _ sm st hpM a b rm
    [V32 pm; V32 ctm] se ste proved_lib_st_ok proved_lib_st_okF Ext InvM BoundM Data EvalM FootF RunD)
    as (TyOut & hpOut & GrOut & vOut & wOut & EvalOut & StackOut & FootOut).
  assert (HpOut : hpOut = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 GrOut))) | exact ArenaEnd]). subst hpOut.
  assert (VOut : vOut = v) by congruence. subst vOut.
  assert (WOut : wOut = words) by (apply (rev_app_inj _ _ st); congruence). subst wOut.
  split; [exact Ty |]. split; [exact Gr |]. exists v, words. auto.
Qed.

Timeout 300 Print Assumptions delta_expression_normal_footprint.
