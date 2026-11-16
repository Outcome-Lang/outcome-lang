(** * Concrete operands of the generated added/deleted-row expressions *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmSimAll GirWasmPrimAll GirWasmFoot GirWasmFootSim GirWasmFootAll GirWasmCons
  GirWasmWrites GirWasmGlobalFrame GirWasmDefinitionTrace GirWasmCarriedStateAlloc GirWasmCarriedStateFoot
  GirWasmCarriedLoadClose GirWasmCarriedRowRelocate WasmLib WasmPrimToList WasmLibStFoot
  WasmMergeV WasmMerge WasmRows WasmRowFoot WasmPrimNil WasmPrimMergeLL GirWasmLoopSim.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

Lemma proved_tolist_instance : forall ats rt f,
  pl_inst proved_lib_st PToList ats = Some (rt, f) ->
  exists te, ats = [YA te] /\ rt = YV te /\ f = f_tolist.
Proof.
  intros ats rt f H. change (proved_inst_st PToList ats = Some (rt, f)) in H.
  destruct ats as [|t [|t1 ats]]; try discriminate; destruct t; try discriminate.
  injection H as <- <-. eexists. auto.
Qed.

Lemma cprim0_tolist_type : forall ats c t code c',
  cprim0 proved_lib_st PToList ats c = Some (t, code, c') ->
  t = YBot \/ exists te, t = YV te.
Proof.
  intros ats c t code c' H. unfold cprim0 in H.
  destruct (existsb (gty_eqb YBot) ats).
  - injection H as <- <- <-. auto.
  - unfold lib_call in H.
    destruct (pl_inst proved_lib_st PToList ats) as [[rt f]|] eqn:E; [| discriminate].
    injection H as <- <- <-. destruct (proved_tolist_instance _ _ _ E) as (te & A & T & F).
    right. eauto.
Qed.

Lemma cexp_tolist_type : forall db Gs Rs e c t code c',
  cexp proved_lib_st db Gs Rs (XPrim PToList [e]) c = Some (t, code, c') ->
  t = YBot \/ exists te, t = YV te.
Proof.
  intros db Gs Rs e c t code c' H.
  rewrite cexp_prim_gen in H by (intros x y [E _]; discriminate E).
  destruct (cexps proved_lib_st db Gs Rs [e] c) as [[[ats ac] ca]|]; [| discriminate].
  cbn beta iota in H.
  destruct (cprim proved_lib_st PToList ats ca) as [[[rt cp] cb]|] eqn:Ec; [| discriminate].
  injection H as <- <- <-.
  unfold cprim in Ec. destruct (reads_tables PToList && existsb is_ref ats).
  - destruct (view_args ats ca) as [vc cv].
    destruct (cprim0 proved_lib_st PToList (map as_arr ats) cv) as [[[ty pc] cc]|] eqn:E0; [| discriminate].
    injection Ec as <- <- <-. exact (cprim0_tolist_type _ _ _ _ _ E0).
  - exact (cprim0_tolist_type _ _ _ _ _ Ec).
Qed.

Lemma tolist_global_compile : forall db Gs Rs i te k c,
  nth_error Gs i = Some (YA te, k) ->
  cexp proved_lib_st db Gs Rs (XPrim PToList [XGlob i]) c =
    Some (YV te, get_vars k 2 ++ [ICall (inst_base proved_lib_st + List.length (c_insts c))], add_inst f_tolist c).
Proof.
  intros db Gs Rs i te k c E. rewrite cexp_prim_gen by (intros x y [H _]; discriminate H).
  cbn [cexps cexp]. rewrite E.
  change (Some (YV te, (get_vars k 2 ++ []) ++ [ICall (inst_base proved_lib_st + List.length (c_insts c))],
    add_inst f_tolist c) = Some (YV te,
      get_vars k 2 ++ [ICall (inst_base proved_lib_st + List.length (c_insts c))], add_inst f_tolist c)).
  rewrite app_nil_r. reflexivity.
Qed.

Theorem tolist_global_normal : forall db Gs Rs i te k c t code c' M F cE G rho s st hp sf stf p cnt,
  nth_error Gs i = Some (YA te, k) ->
  cexp proved_lib_st db Gs Rs (XPrim PToList [XGlob i]) c = Some (t, code, c') ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
  lslice (s_locals s) k 2 = [V32 p; V32 cnt] ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  t = YV te /\ sf = s /\ stf = rev [V32 p; V32 cnt] ++ st.
Proof.
  intros db Gs Rs i te k c t code c' M F cE G rho s st hp sf stf p cnt Slot Comp Ext Inv Slice Run.
  rewrite (tolist_global_compile _ _ _ _ _ _ _ Slot) in Comp. injection Comp as <- <- <-.
  split; [reflexivity |].
  change (seq (step M (exec F M))
    (get_vars k 2 ++ [ICall (inst_base proved_lib_st + List.length (c_insts c))]) s st = ONormal sf stf) in Run.
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Get & Call).
  assert (W : wp M (exec F M) (get_vars k 2) s st
    (fun s' st' => s' = s /\ st' = rev [V32 p; V32 cnt] ++ st)).
  { rewrite <- (app_nil_r (get_vars k 2)). apply wp_get_slice.
    - rewrite Slice. reflexivity.
    - apply wp_nil. rewrite Slice. auto. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Get) as [-> ->].
  assert (Fn : nth_error (wm_funcs M) (inst_base proved_lib_st + List.length (c_insts c)) = Some f_arr_id).
  { exact (mod_ok_inst _ _ _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) Ext). }
  cbn [seq] in Call.
  destruct (step M (exec F M) (ICall (inst_base proved_lib_st + List.length (c_insts c))) s
    (rev [V32 p; V32 cnt] ++ st)) eqn:C; try discriminate.
  injection Call as <- <-. exact (arr_id_normal _ _ _ _ _ _ _ _ _ Fn C).
Qed.

Timeout 300 Print Assumptions tolist_global_normal.

Lemma proved_minus_vectors : forall tys ta tb rt f,
  pl_inst proved_lib_st (PMinusRows tys) [YV ta; YV tb] = Some (rt, f) ->
  exists ts, ta = YT ts /\ tb = YT ts /\ rt = YV (YT ts) /\
    ((f = f_mergev true ts /\
      forallb WasmRows.flat_col ts = true /\ 0 < msize (YT ts) /\ msize (YT ts) < 2 ^ 32) \/
     forallb WasmRows.flat_col ts = false).
Proof.
  intros tys ta tb rt f H.
  change (proved_inst_st (PMinusRows tys) [YV ta; YV tb] = Some (rt, f)) in H.
  destruct ta; try discriminate; destruct tb; try discriminate.
  unfold proved_inst_st, proved_inst, st_inst in H.
  match type of H with context [flat_row ?a ?b] =>
    destruct (flat_row a b && (0 <? msize (YT a)) && (msize (YT a) <? 2 ^ 32)) eqn:Ready end.
  - injection H as <- <-.
    apply andb_true_iff in Ready as [Ready Small]. apply andb_true_iff in Ready as [Row Pos].
    destruct (flat_row_eq _ _ Row) as [-> Flat]. apply N.ltb_lt in Pos, Small.
    eexists. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    left. repeat split; eauto.
  - (* rows with a list column: the flat instance refused them *)
    match type of H with context [mll_ready ?a ?b] =>
      destruct (mll_ready a b) eqn:Ready2; [| discriminate] end.
    injection H as <- <-. apply mll_ready_spec in Ready2 as (-> & _ & Pos & Small).
    eexists. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. right.
    match goal with |- forallb _ ?l = false =>
      destruct (forallb WasmRows.flat_col l) eqn:Flat; [| reflexivity] end.
    unfold flat_row in Ready. rewrite gty_eqb_refl, Flat in Ready.
    match type of Small with (msize ?t < _) =>
      assert (Small32 : msize t < 2 ^ 32) by lia end.
    apply N.ltb_lt in Pos, Small32. rewrite Pos, Small32 in Ready. discriminate Ready.
Qed.

Timeout 300 Print Assumptions proved_minus_vectors.

Lemma framed_global_value : forall L db M cE Gs G Rs rho ci hp s sf i t k v,
  minv L db M cE Gs Rs G rho (List.length (c_locals ci)) hp s ->
  frame (List.length (c_locals ci)) (s_locals s) (s_locals sf) ->
  nth_error Gs i = Some (t, k) -> nth_error G i = Some v ->
  rflat (mem_bytes (s_mem s)) hp t (lslice (s_locals sf) k (nflat t)) v.
Proof.
  intros L db M cE Gs G Rs rho ci hp s sf i t k v
    (_ & _ & _ & _ & Env & _ & Bounds & _) Frame Es Ev.
  destruct (menv_nth _ _ _ _ _ _ _ Env Es) as (v0 & E0 & R).
  assert (V : v0 = v) by congruence. subst v0.
  unfold mbound in Bounds. rewrite Forall_forall in Bounds.
  specialize (Bounds _ (nth_error_In _ _ Es)). cbn [fst snd] in Bounds.
  rewrite (lslice_frame (List.length (c_locals ci)) (s_locals s) (s_locals sf) _ _ Frame Bounds).
  exact R.
Qed.

Theorem scoped_operand_footprint : forall L db Gs G e c t code c' M F cE s st hp sf hpf n a b,
  sime_f L db e -> globals_below n e = true -> (n <= List.length Gs)%nat ->
  cexp L db Gs [] e c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) hp hpf ->
  frame (List.length (c_locals c)) (s_locals s) (s_locals sf) ->
  a <= b -> b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  (forall i t0 k0 v0, (i < n)%nat -> nth_error Gs i = Some (t0, k0) -> nth_error G i = Some v0 ->
    rflat (mem_bytes (s_mem sf)) a t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  wp M (exec F M) code s st (mpostF a b G [] e t (c_locals cE) (List.length (c_locals c)) hp s st).
Proof.
  intros L db Gs G e c t code c' M F cE s st hp sf hpf n a b
    Sim Scope Visible Comp Ext Inv Mo Frame Order Bound Data Prior.
  assert (Inputs : fenv a b (mem_bytes (s_mem s)) hp (s_locals s) (firstn n Gs) (firstn n G)).
  { eapply prefix_fenv_back; [exact Inv | exact Mo | exact Frame | lia | exact Prior]. }
  pose proof (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv) as LenG.
  assert (Len : List.length (firstn n Gs) = n) by (rewrite length_firstn; lia).
  assert (LenV : List.length (firstn n Gs) = List.length (firstn n G)) by (rewrite !length_firstn, LenG; reflexivity).
  pose proof Comp as Comp0. rewrite <- (firstn_skipn n Gs) in Comp0.
  pose proof Inv as Inv0. rewrite <- (firstn_skipn n Gs), <- (firstn_skipn n G) in Inv0.
  pose proof (cexp_prefix_footprint L db e (firstn n Gs) (skipn n Gs) [] c t code c' M F
    (firstn n G) (skipn n G) [] s st hp cE a b Sim ltac:(rewrite Len; exact Scope)
    LenV Comp0 Ext Inv0 Bound Data Inputs ltac:(constructor)) as W.
  rewrite firstn_skipn in W. exact W.
Qed.

Timeout 300 Print Assumptions scoped_operand_footprint.

Theorem next_operand_copy : forall db Gs G i te k c t code c' M F cE s st hp se ste sf hpf a b p cnt rows,
  nth_error Gs i = Some (YA te, k) -> nth_error G i = Some (GA rows) ->
  lslice (s_locals sf) k 2 = [V32 p; V32 cnt] ->
  cexp proved_lib_st db Gs [] (XPrim PToList [XGlob i]) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) hp hpf ->
  frame (List.length (c_locals c)) (s_locals s) (s_locals sf) ->
  table_copy_certificate a b (mem_bytes (s_mem sf)) hpf te p cnt rows ->
  seq (step M (exec F M)) code s st = ONormal se ste ->
  t = YV te /\ se = s /\ ste = rev [V32 p; V32 cnt] ++ st /\
  rflat (mem_bytes (s_mem s)) hp (YV te) [V32 p; V32 cnt] (GL rows) /\
  (inline_tree te = true ->
    elems (row_relocatable a b (mem_bytes (s_mem s)) hp te) (msize te) (Z.to_N p) rows).
Proof.
  intros db Gs G i te k c t code c' M F cE s st hp se ste sf hpf a b p cnt rows
    Slot Val Slice Comp Ext Inv Mo Frame Cert Run.
  pose proof (framed_global_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Inv Frame Slot Val) as R.
  change (rflat (mem_bytes (s_mem s)) hp (YA te) (lslice (s_locals sf) k 2) (GA rows)) in R.
  rewrite Slice in R.
  assert (Slice0 : lslice (s_locals s) k 2 = [V32 p; V32 cnt]).
  { pose proof Inv as (_ & _ & _ & _ & _ & _ & Bounds & _).
    unfold mbound in Bounds. rewrite Forall_forall in Bounds.
    specialize (Bounds _ (nth_error_In _ _ Slot)). change (k + 2 <= List.length (c_locals c))%nat in Bounds.
    rewrite (lslice_frame _ _ _ _ _ Frame Bounds) in Slice. exact Slice. }
  destruct (tolist_global_normal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Slot Comp Ext Inv Slice0 Run)
    as (T & S & Stack).
  split; [exact T |]. split; [exact S |]. split; [exact Stack |].
  split; [exact R |]. intros Inline.
  exact (table_copy_certificate_back _ _ _ _ _ _ _ _ _ _ Inline (proj1 Mo) R Cert).
Qed.

Timeout 300 Print Assumptions next_operand_copy.

Theorem old_operand_copy : forall db Gs G i c t code c' M F cE s st hp se ste sf hpf n a b,
  globals_below n (XPrim PToList [XGlob i]) = true -> (n <= List.length Gs)%nat ->
  cexp proved_lib_st db Gs [] (XPrim PToList [XGlob i]) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) hp hpf ->
  frame (List.length (c_locals c)) (s_locals s) (s_locals sf) ->
  a <= b -> b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  (forall i0 t0 k0 v0, (i0 < n)%nat -> nth_error Gs i0 = Some (t0, k0) -> nth_error G i0 = Some v0 ->
    rflat (mem_bytes (s_mem sf)) a t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  seq (step M (exec F M)) code s st = ONormal se ste ->
  map typeof (s_locals se) = c_locals cE /\
  exists he te p cnt rows,
    t = YV te /\ grown (List.length (c_locals c)) hp s he se /\
    geval G [] (XPrim PToList [XGlob i]) = Some (GL rows) /\
    ste = rev [V32 p; V32 cnt] ++ st /\
    rflat (mem_bytes (s_mem se)) he (YV te) [V32 p; V32 cnt] (GL rows) /\
    (inline_tree te = true ->
      elems (row_relocatable a b (mem_bytes (s_mem se)) he te) (msize te) (Z.to_N p) rows).
Proof.
  intros db Gs G i c t code c' M F cE s st hp se ste sf hpf n a b
    Scope Visible Comp Ext Inv Mo Frame Order Bound Data Prior Run.
  assert (Sim : sime_f proved_lib_st db (XPrim PToList [XGlob i])).
  { apply sime_f_all; [exact proved_lib_st_ok | exact proved_lib_st_okF | reflexivity]. }
  destruct (cl_wp_run _ _ _ _ _ _ _ _
    (scoped_operand_footprint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sim Scope Visible Comp Ext
      Inv Mo Frame Order Bound Data Prior) Run)
    as (Ty & he & Gr & v & ws & Eval & Stack & Foot).
  pose proof (fsY_rflat _ _ _ _ _ _ _ Foot) as Value.
  destruct (cexp_tolist_type _ _ _ _ _ _ _ _ Comp) as [-> | [te ->]]; [contradiction Value |].
  destruct (rflat_YV_ws _ _ _ _ _ Value) as (p & cnt & rows & -> & ->).
  split; [exact Ty |]. exists he, te, p, cnt, rows.
  split; [reflexivity |]. split; [exact Gr |]. split; [exact Eval |]. split; [exact Stack |].
  split; [exact Value |]. intros Inline.
  exact (vector_relocatable_from_foot _ _ _ _ _ _ _ _ Inline Foot).
Qed.

Timeout 300 Print Assumptions old_operand_copy.

Theorem delta_operand_copy : forall db Gs G next old te kn p cnt rows i c t code c' M F cE
    s st hp se ste sf hpf n a b,
  i = next \/ i = old ->
  nth_error Gs next = Some (YA te, kn) -> nth_error G next = Some (GA rows) ->
  lslice (s_locals sf) kn 2 = [V32 p; V32 cnt] ->
  table_copy_certificate a b (mem_bytes (s_mem sf)) hpf te p cnt rows ->
  globals_below n (XPrim PToList [XGlob old]) = true -> (n <= List.length Gs)%nat ->
  cexp proved_lib_st db Gs [] (XPrim PToList [XGlob i]) c = Some (t, code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs [] G [] (List.length (c_locals c)) hp s ->
  mono (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) hp hpf ->
  frame (List.length (c_locals c)) (s_locals s) (s_locals sf) ->
  a <= b -> b <= hp -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  (forall i0 t0 k0 v0, (i0 < n)%nat -> nth_error Gs i0 = Some (t0, k0) -> nth_error G i0 = Some v0 ->
    rflat (mem_bytes (s_mem sf)) a t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  seq (step M (exec F M)) code s st = ONormal se ste ->
  map typeof (s_locals se) = c_locals cE /\
  exists he te' p' cnt' rows',
    t = YV te' /\ grown (List.length (c_locals c)) hp s he se /\
    geval G [] (XPrim PToList [XGlob i]) = Some (GL rows') /\
    ste = rev [V32 p'; V32 cnt'] ++ st /\
    rflat (mem_bytes (s_mem se)) he (YV te') [V32 p'; V32 cnt'] (GL rows') /\
    (inline_tree te' = true ->
      elems (row_relocatable a b (mem_bytes (s_mem se)) he te') (msize te') (Z.to_N p') rows').
Proof.
  intros db Gs G next old te kn p cnt rows i c t code c' M F cE
    s st hp se ste sf hpf n a b Which Slot Val Slice Cert Scope Visible Comp Ext Inv Mo Frame Order Bound Data Prior Run.
  destruct Which as [-> | ->].
  - destruct (next_operand_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Slot Val Slice Comp Ext
      Inv Mo Frame Cert Run) as (T & -> & Stack & Value & Copy).
    split; [exact (proj1 (proj2 Inv)) |]. exists hp, te, p, cnt, rows.
    split; [exact T |]. split; [apply grown_refl; eapply minv_arena; exact Inv |].
    split.
    + rewrite geval_prim. cbn [gevals geval]. rewrite Val. reflexivity.
    + auto.
  - exact (old_operand_copy db Gs G old c t code c' M F cE s st hp se ste sf hpf n a b
      Scope Visible Comp Ext Inv Mo Frame Order Bound Data Prior Run).
Qed.

Timeout 300 Print Assumptions delta_operand_copy.

Lemma operand_copy_result_at : forall G e c cE s hp se st ste t a b he te p cnt rows,
  (map typeof (s_locals se) = c_locals cE /\
   exists he0 te0 p0 cnt0 rows0,
    t = YV te0 /\ grown (List.length (c_locals c)) hp s he0 se /\
    geval G [] e = Some (GL rows0) /\ ste = rev [V32 p0; V32 cnt0] ++ st /\
    rflat (mem_bytes (s_mem se)) he0 (YV te0) [V32 p0; V32 cnt0] (GL rows0) /\
    (inline_tree te0 = true -> elems (row_relocatable a b (mem_bytes (s_mem se)) he0 te0)
      (msize te0) (Z.to_N p0) rows0)) ->
  t = YV te -> arena (s_globals se) (s_mem se) he ->
  geval G [] e = Some (GL rows) -> ste = rev [V32 p; V32 cnt] ++ st ->
  inline_tree te = true ->
  elems (row_relocatable a b (mem_bytes (s_mem se)) he te) (msize te) (Z.to_N p) rows.
Proof.
  intros G e c cE s hp se st ste t a b he te p cnt rows
    (Ty & he0 & te0 & p0 & cnt0 & rows0 & T & Gr & Eval0 & Stack0 & Value & Safe)
    T0 Ar Eval Stack Inline.
  assert (Et : te0 = te) by congruence. subst te0.
  assert (Er : rows0 = rows) by congruence. subst rows0.
  assert (Ew : [V32 p0; V32 cnt0] = [V32 p; V32 cnt]).
  { apply (rev_app_inj _ _ st). congruence. }
  injection Ew as <- <-.
  assert (Eh : he0 = he) by (eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar]).
  subst he0. exact (Safe Inline).
Qed.

Lemma minus_tolist_type : forall db Gs Rs i1 i2 tys c t code c',
  cexp proved_lib_st db Gs Rs (XPrim (PMinusRows tys)
    [XPrim PToList [XGlob i1]; XPrim PToList [XGlob i2]]) c = Some (t, code, c') ->
  t = YBot \/ exists ts, t = YV (YT ts).
Proof.
  intros db Gs Rs i1 i2 tys c t code c' Comp.
  destruct (gty_eqb t YBot) eqn:Bot; [left; apply gty_eqb_eq; exact Bot |].
  assert (NotBot : t <> YBot) by (intros ->; discriminate Bot).
  destruct (merge_compile_inv _ _ _ _ true _ _ _ _ _ _ _ Comp NotBot)
    as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & Code & End).
  destruct (cexp_tolist_type _ _ _ _ _ _ _ _ Ea) as [E | [eta ->]]; [contradiction |].
  destruct (cexp_tolist_type _ _ _ _ _ _ _ _ Eb) as [E | [etb ->]]; [contradiction |].
  destruct (proved_minus_vectors _ _ _ _ _ Inst) as (ts & _ & _ & T & _). right. eauto.
Qed.

Timeout 300 Print Assumptions minus_tolist_type.
