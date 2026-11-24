(** * Fresh row-buffer certificates for replacement-state computations *)
From Stdlib Require Import List Bool Lia ZArith NArith.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFrame
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmCons
  GirWasmSimAll GirWasmPrimAll GirWasmWrites GirWasmFoot
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin
  WasmLib WasmLibStFoot WasmPrimNil WasmPrimSortL WasmPrimMergeLL
  WasmPrimSortW
  GirWasmCarried GirWasmCarriedLoadCopy GirWasmCarriedLoadClose
  GirWasmCarriedStepObl GirWasmCarriedStateOrigin.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** An array born after lo, retaining a row-copy source snapshot before
    the buffer. This records byte provenance, not merely equal values. *)
Definition born_vector lo (m : N -> byte) hp t ws v : Prop :=
  exists te p cnt rows m0 hp0,
    t = YV te /\ ws = [V32 p; V32 cnt] /\ v = GL rows /\
    lo <= Z.to_N p /\ Z.to_N p + msize te * Z.to_N cnt <= hp /\
    hp0 <= Z.to_N p /\
    same_below hp0 m0 m /\
    elems (RowOrigin.good (origin := fun _ _ => True) te m0 hp0 m)
      (msize te) (Z.to_N p) rows.

Lemma row_origin_forget : forall te m0 hp0 m p v (origin : N -> gv -> Prop),
  RowOrigin.good (origin := origin) te m0 hp0 m p v ->
  RowOrigin.good (origin := fun _ _ => True) te m0 hp0 m p v.
Proof.
  intros te m0 hp0 m p v origin (src & R & O & Copy).
  exists src. split; [exact R |]. split; [exact I | exact Copy].
Qed.

Lemma tab_ty_flat_cols : forall tys, forallb GirWasm.flat_col tys = true ->
  forallb WasmRows.flat_col (map ty_gty tys) = true.
Proof.
  intros tys F. rewrite forallb_forall in F |- *. intros t Hin.
  apply in_map_iff in Hin as [u [<- Hin]]. specialize (F u Hin).
  destruct u; try discriminate; reflexivity.
Qed.

Lemma proved_st_sort_inst : forall ts t rt f,
  pl_inst proved_lib_st (PSortRows ts) [t] = Some (rt, f) ->
  exists a, rt = YV (YT a) /\
    ((t = YL YBot /\ a = map ty_gty ts /\ f = f_nil_vec) \/
     (t = YL (YT a) /\ f = f_sortrows a /\ forallb WasmRows.flat_col a = true /\
      0 < msize (YT a) /\ msize (YT a) < 2 ^ 31) \/
     ((exists a0, t = YL (YT a0)) /\ forallb WasmRows.flat_col a = false)).
Proof.
  intros ts t rt f H. change (proved_inst_st (PSortRows ts) [t] = Some (rt, f)) in H.
  unfold proved_inst_st in H.
  destruct (proved_inst (PSortRows ts) [t]) as [[rt0 fn]|] eqn:E.
  - injection H as <- <-. unfold proved_inst in E.
    destruct t; try discriminate. destruct t as [| | | | |a|a b|te|te|te|te|tys]; try discriminate.
    destruct (forallb WasmRows.flat_col a && (0 <? msize (YT a)) && (msize (YT a) <? 2 ^ 31)) eqn:Ready;
      [| discriminate]. injection E as <- <-.
    apply andb_true_iff in Ready as [R Small]. apply andb_true_iff in R as [Flat Pos].
    apply N.ltb_lt in Pos, Small. exists a. split; [reflexivity | right; left; auto].
  - unfold st_inst in H. destruct t; try discriminate.
    destruct t as [| | | | |a|a b|te|te|te|te|tys]; try discriminate.
    + injection H as <- <-. exists (map ty_gty ts). split; [reflexivity | left; auto].
    + (* a row with a list column: the flat instance refused it *)
      cbv beta iota in H.
      destruct (sortl_ready a) eqn:Ready.
      * injection H as <- <-.
        exists a. split; [reflexivity |]. right. right. split; [eauto |].
        apply sortl_ready_spec in Ready as (_ & Pos & Small).
        destruct (forallb WasmRows.flat_col a) eqn:Flat; [| reflexivity].
        unfold proved_inst in E. rewrite Flat in E.
        apply N.ltb_lt in Pos, Small. rewrite Pos, Small in E. discriminate E.
      * (* rows below the head's schema ([WasmPrimSortW]): sorted at the schema *)
        destruct (sortw_ready ts a) eqn:W; [| discriminate]. injection H as <- <-.
        exists (map ty_gty ts). split; [reflexivity |]. right. right. split; [eauto |].
        exact (proj2 (proj2 (proj2 (proj2 (sortw_ready_spec ts a W))))).
Qed.

Lemma sortrows_compile_inv : forall db Gs Rs ts e c rt code c',
  cexp proved_lib_st db Gs Rs (XPrim (PSortRows ts) [e]) c = Some (rt, code, c') ->
  rt <> YBot ->
  exists a ti f ce ci,
    cexp proved_lib_st db Gs Rs e c = Some (ti, ce, ci) /\
    rt = YV (YT a) /\
    code = ce ++ [ICall (inst_base proved_lib_st + List.length (c_insts ci))] /\
    c' = add_inst f ci /\
    ((ti = YL YBot /\ a = map ty_gty ts /\ f = f_nil_vec) \/
     (ti = YL (YT a) /\ f = f_sortrows a /\ forallb WasmRows.flat_col a = true /\
      0 < msize (YT a) /\ msize (YT a) < 2 ^ 31) \/
     ((exists a0, ti = YL (YT a0)) /\ forallb WasmRows.flat_col a = false)).
Proof.
  intros db Gs Rs ts e c rt code c' Comp NotBot.
  rewrite cexp_prim_gen in Comp by (intros a b [E _]; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp proved_lib_st db Gs Rs e c) as [[[t ce] ci]|] eqn:E; [| discriminate].
  cbn beta iota in Comp. unfold cprim, cprim0 in Comp. cbn [reads_tables andb] in Comp.
  destruct (existsb (gty_eqb YBot) [t]) eqn:Bot.
  - injection Comp as <- <- <-. contradiction.
  - unfold lib_call in Comp.
    destruct (pl_inst proved_lib_st (PSortRows ts) [t]) as [[r f]|] eqn:Inst; [| discriminate].
    injection Comp as <- <- <-.
    destruct (proved_st_sort_inst _ _ _ _ Inst) as (a & -> & Cases).
    exists a, t, f, ce, ci. rewrite app_nil_r. repeat split; auto.
Qed.

Timeout 300 Print Assumptions proved_st_sort_inst.
Timeout 300 Print Assumptions sortrows_compile_inv.

Lemma nil_vec_normal : forall M k s st hp F sf stf,
  nth_error (wm_funcs M) k = Some f_nil_vec -> arena (s_globals s) (s_mem s) hp ->
  step M (exec F M) (ICall k) s (rev [V32 0] ++ st) = ONormal sf stf ->
  sf = s /\ stf = rev [V32 (Z.of_N hp); V32 0] ++ st.
Proof.
  intros M k s st hp F sf stf Fn Ar Run.
  pose proof (nil_vec_step M k s st hp (Nat.max F 1) ltac:(lia) Fn Ar) as E.
  rewrite (step_mono F (Nat.max F 1)) in E by (lia || (rewrite Run; discriminate)).
  rewrite Run in E. injection E as Es Et. destruct s. cbn in Es. auto.
Qed.

Theorem compiled_sortrows_born : forall db Gs Rs ts e c rt code c'
    M F cE G rho s st hp sf stf,
  okA e = true -> rt <> YBot ->
  (forall a, rt = YV (YT a) -> forallb WasmRows.flat_col a = true) ->
  cexp proved_lib_st db Gs Rs (XPrim (PSortRows ts) [e]) c = Some (rt, code, c') ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\
  exists hp', grown (List.length (c_locals c)) hp s hp' sf /\
  exists v ws, geval G rho (XPrim (PSortRows ts) [e]) = Some v /\
    stf = rev ws ++ st /\ rflat (mem_bytes (s_mem sf)) hp' rt ws v /\
    born_vector hp (mem_bytes (s_mem sf)) hp' rt ws v.
Proof.
  intros db Gs Rs ts e c rt code c' M F cE G rho s st hp sf stf
    Good NotBot FlatRt Comp Ext Inv Run.
  destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Comp NotBot)
    as (a & ti & f & ce & ci & Ec & -> & -> & -> & Cases0).
  assert (Cases : (ti = YL YBot /\ a = map ty_gty ts /\ f = f_nil_vec) \/
     (ti = YL (YT a) /\ f = f_sortrows a /\ forallb WasmRows.flat_col a = true /\
      0 < msize (YT a) /\ msize (YT a) < 2 ^ 31)).
  { destruct Cases0 as [C | [C | [_ NotFlat]]]; [left; exact C | right; exact C |].
    rewrite (FlatRt a eq_refl) in NotFlat. discriminate NotFlat. }
  clear Cases0.
  pose proof (sim_all_ok proved_lib_st proved_lib_st_ok db e Good _ _ _ _ _ _ Ec)
    as [X W].
  assert (Exti : ext ci cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G rho s st hp cE Exti Inv) R1)
    as (T1 & hp1 & Gr1 & v1 & ws1 & Ev1 & Stack1 & Val1).
  destruct Cases as [(-> & -> & ->) | (-> & -> & Flat & Pos & Small)].
  { destruct (rflat_nil _ _ _ _ Val1) as [-> ->].
    assert (Ar1 : arena (s_globals s1) (s_mem s1) hp1) by exact (proj1 (proj2 (proj2 Gr1))).
    assert (Call : step M (exec F M)
      (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (rev [V32 0] ++ st) = ONormal sf stf).
    { rewrite Stack1 in R2. cbn [seq] in R2.
      destruct (step M (exec F M)
        (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (rev [V32 0] ++ st));
        try discriminate. exact R2. }
    destruct (nil_vec_normal _ _ _ _ _ _ _ _
      (mod_ok_inst _ _ _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) Ext) Ar1 Call) as [-> Out].
    split; [exact T1 |]. exists hp1. split; [exact Gr1 |].
    exists (GL []), [V32 (Z.of_N hp1); V32 0]. split.
    - rewrite geval_prim. cbn [gevals]. rewrite Ev1. reflexivity.
    - split; [exact Out |]. split.
      + eapply fsY_rflat. exact (fsY_empty_top 0 0 s1 hp1 _ Ar1).
      + exists (YT (map ty_gty ts)), (Z.of_N hp1), 0%Z, [], (mem_bytes (s_mem s1)), hp1.
        do 3 (split; [reflexivity |]). rewrite N2Z.id.
        pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))) as Le.
        split; [exact Le |]. split; [lia |]. split; [lia |].
        split; [intros x Hx; reflexivity | exact I]. }
  destruct (WasmSortCall.rflat_YL _ _ _ _ _ Val1) as (pl & rows & -> & -> & Ptr & Cells).
  cbn [rev app] in Stack1. subst st1.
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) as Mod.
  assert (Str : nth_error (wm_funcs M) 1 = Some f_strcmp).
  { eapply lib_prefix_funcs; [eapply mod_ok_prefix; exact Mod | reflexivity]. }
  assert (Call : step M (exec F M)
    (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (V32 pl :: st) = ONormal sf stf).
  { cbn [seq] in R2. destruct (step M (exec F M)
      (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (V32 pl :: st));
      try discriminate. exact R2. }
  destruct (sortrows_normal_origin M a _ s1 st hp1 pl rows F sf stf
    Flat Pos Small Str (mod_ok_alloc _ _ _ Mod) (mod_ok_inst _ _ _ _ _ Mod Ext)
    (proj1 (proj2 (proj2 Gr1))) Ptr Cells Call)
    as (hp2 & p & cnt & Locals & Globals & Stack & Ar & Grow & Same & Value & Fresh & Bound & Copies).
  split; [rewrite Locals; exact T1 |]. exists hp2.
  split.
  { destruct Gr1 as (Fr1 & Tl1 & Ar1 & Mo1 & Le1).
    split; [rewrite Locals; exact Fr1 |]. split; [rewrite Globals; exact Tl1 |].
    split; [exact Ar |]. split; [| lia].
    intros x Hx. rewrite Same by lia. exact (Mo1 x Hx). }
  exists (GL (sort_dedup Gir.row_cmp rows)), [V32 p; V32 cnt].
  split.
  { rewrite geval_prim. cbn [gevals]. rewrite Ev1. reflexivity. }
  split; [exact Stack |]. split; [exact Value |].
  exists (YT a), p, cnt, (sort_dedup Gir.row_cmp rows), (mem_bytes (s_mem s1)), hp1.
  do 3 (split; [reflexivity |]).
  split; [pose proof (proj2 (proj2 (proj2 (proj2 Gr1)))); lia |].
  split; [exact Bound |]. split; [exact Fresh |].
  split; [exact Same |].
  apply elems_intro. intros j v E. eapply row_origin_forget.
  exact (elems_nth' _ _ _ _ _ _ Copies E).
Qed.

Timeout 300 Print Assumptions compiled_sortrows_born.

Lemma merge_compile_inv : forall L db Gs Rs minus ts a b c rt code c',
  cexp L db Gs Rs (XPrim (mv_prim minus ts) [a; b]) c = Some (rt, code, c') ->
  rt <> YBot ->
  exists ta tb ca cb c1 c2 f,
    cexp L db Gs Rs a c = Some (ta, ca, c1) /\
    cexp L db Gs Rs b c1 = Some (tb, cb, c2) /\
    ta <> YBot /\ tb <> YBot /\
    pl_inst L (mv_prim minus ts) [ta; tb] = Some (rt, f) /\
    code = ca ++ cb ++ [ICall (inst_base L + List.length (c_insts c2))] /\
    c' = add_inst f c2.
Proof.
  intros L db Gs Rs minus ts a b c rt code c' Comp NotBot.
  rewrite cexp_prim_gen in Comp by (intros x y [E _]; destruct minus; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp L db Gs Rs a c) as [[[ta ca] c1]|] eqn:Ea; [| discriminate].
  destruct (cexp L db Gs Rs b c1) as [[[tb cb] c2]|] eqn:Eb; [| discriminate].
  cbn beta iota in Comp. unfold cprim, cprim0 in Comp.
  assert (reads_tables (mv_prim minus ts) = false) as Reads by (destruct minus; reflexivity).
  rewrite Reads in Comp. cbn [andb] in Comp.
  destruct (existsb (gty_eqb YBot) [ta; tb]) eqn:Bot.
  - injection Comp as <- <- <-. contradiction.
  - assert (Ta : ta <> YBot) by (intros ->; discriminate Bot).
    assert (Tb : tb <> YBot).
    { intros ->. cbn [existsb] in Bot. rewrite orb_true_r in Bot. discriminate. }
    unfold lib_call in Comp.
    destruct minus; cbn [mv_prim] in Comp;
    match type of Comp with context [pl_inst L ?op [ta; tb]] =>
      destruct (pl_inst L op [ta; tb]) as [[r f]|] eqn:Inst; [| discriminate]
    end; injection Comp as <- <- <-;
      exists ta, tb, ca, cb, c1, c2, f; rewrite app_nil_r, <- app_assoc; repeat split; assumption || reflexivity.
Qed.

Definition pipeline_type t :=
  t = YL YBot \/ exists a, t = YV (YT a).

Lemma proved_st_merge_vector_inst : forall ts ta a rt f,
  pipeline_type ta ->
  pl_inst proved_lib_st (PMergeRows ts) [ta; YV (YT a)] = Some (rt, f) ->
  rt = YV (YT a) /\
  ((ta = YL YBot /\ f = f_nil_l false) \/
   (ta = YV (YT a) /\ f = f_mergev false a /\
    forallb WasmRows.flat_col a = true /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 32) \/
   (ta = YV (YT a) /\ forallb WasmRows.flat_col a = false)).
Proof.
  intros ts ta a rt f [-> | [b ->]] H.
  - change (proved_inst_st (PMergeRows ts) [YL YBot; YV (YT a)] = Some (rt, f)) in H.
    unfold proved_inst_st, proved_inst, st_inst in H.
    injection H as <- <-. auto.
  - change (proved_inst_st (PMergeRows ts) [YV (YT b); YV (YT a)] = Some (rt, f)) in H.
    unfold proved_inst_st, proved_inst, st_inst in H.
    destruct (flat_row b a && (0 <? msize (YT b)) && (msize (YT b) <? 2 ^ 32)) eqn:Ready.
    + injection H as <- <-.
      apply andb_true_iff in Ready as [R Small]. apply andb_true_iff in R as [Row Pos].
      destruct (flat_row_eq _ _ Row) as [-> Flat]. apply N.ltb_lt in Pos, Small.
      split; [reflexivity |]. right. left. repeat split; auto.
    + (* rows with a list column: the flat instance refused them *)
      destruct (mll_ready b a) eqn:Ready2; [| discriminate]. injection H as <- <-.
      apply mll_ready_spec in Ready2 as (-> & _ & Pos & Small).
      split; [reflexivity |]. right. right. split; [reflexivity |].
      destruct (forallb WasmRows.flat_col b) eqn:Flat; [| reflexivity].
      unfold flat_row in Ready. rewrite GirWasmProof.gty_eqb_refl, Flat in Ready.
      assert (Small32 : msize (YT b) < 2 ^ 32) by lia.
      apply N.ltb_lt in Pos, Small32. rewrite Pos, Small32 in Ready. discriminate Ready.
Qed.

Inductive replacement_pipeline (ts : list ty) : ge -> Prop :=
| pipeline_nil : replacement_pipeline ts XNil
| pipeline_empty : replacement_pipeline ts (XPrim (PSortRows ts) [XNil])
| pipeline_merge : forall base e, replacement_pipeline ts base -> okA e = true ->
    replacement_pipeline ts (XPrim (PMergeRows ts) [base; XPrim (PSortRows ts) [e]]).

Lemma replacement_pipeline_okA : forall ts e,
  replacement_pipeline ts e -> okA e = true.
Proof.
  intros ts e P. induction P; try reflexivity.
  cbn [okA prim_okA2 prim_okA forallb]. rewrite IHP, H. reflexivity.
Qed.

Lemma cg_merge_pipeline : forall rs C ts base e,
  replacement_pipeline ts base -> cg_merge (fun _ => C) ts rs base = Some e ->
  replacement_pipeline ts e.
Proof.
  induction rs as [|r rs IH]; intros C ts base e Base Run; cbn [cg_merge] in Run.
  - injection Run as <-. exact Base.
  - destruct (cg_rule C r) as [body|] eqn:Rule; [| discriminate]. cbn [obind] in Run.
    eapply IH; [| exact Run]. constructor; [exact Base |].
    cbn [okA forallb]. eapply cg_rule_okA; exact Rule.
Qed.

Lemma replacement_pipeline_type : forall ts e,
  replacement_pipeline ts e ->
  forall db Gs Rs c rt code c',
  cexp proved_lib_st db Gs Rs e c = Some (rt, code, c') ->
  rt <> YBot -> pipeline_type rt.
Proof.
  intros ts e P. induction P as [| |base e Base IH Good]; intros db Gs Rs c rt code c' Comp NotBot.
  - cbn [cexp] in Comp. injection Comp as <- <- <-. left; reflexivity.
  - destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Comp NotBot)
      as (a & ti & f & ce & ci & Ee & -> & _). right; eauto.
  - destruct (merge_compile_inv _ _ _ _ false _ _ _ _ _ _ _ Comp NotBot)
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & Code & Cend).
    destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Eb Tb)
      as (a & ti & fn & ce & ci & Ee & -> & _).
    pose proof (IH _ _ _ _ _ _ _ Ea Ta) as Ty.
    destruct (proved_st_merge_vector_inst _ _ _ _ _ Ty Inst) as [-> _].
    right; eauto.
Qed.

Timeout 300 Print Assumptions replacement_pipeline_type.

Lemma born_vector_lower : forall lo lo' m hp t ws v,
  lo' <= lo -> born_vector lo m hp t ws v -> born_vector lo' m hp t ws v.
Proof.
  intros lo lo' m hp t ws v Le (te & p & cnt & rows & m0 & hp0 & Et & Ew & Ev & Lo & Rest).
  exists te, p, cnt, rows, m0, hp0. do 3 (split; [assumption |]).
  split; [lia | exact Rest].
Qed.

Lemma nil_l_normal : forall M k s p cnt st F sf stf,
  nth_error (wm_funcs M) k = Some (f_nil_l false) ->
  step M (exec F M) (ICall k) s (rev ([V32 0] ++ [V32 p; V32 cnt]) ++ st) = ONormal sf stf ->
  sf = s /\ stf = rev [V32 p; V32 cnt] ++ st.
Proof.
  intros M k s p cnt st F sf stf Fn Run.
  pose proof (nil_l_step M k s p cnt st (Nat.max F 1) false ltac:(lia) Fn) as E.
  rewrite (step_mono F (Nat.max F 1)) in E by (lia || (rewrite Run; discriminate)).
  rewrite Run in E. injection E as Es Et. destruct s. cbn in Es. auto.
Qed.

Theorem compiled_pipeline_born : forall ts e,
  replacement_pipeline ts e ->
  forall db Gs Rs c te code c' M F cE G rho s st hp sf stf,
  cexp proved_lib_st db Gs Rs e c = Some (YV te, code, c') ->
  (forall a, te = YT a -> forallb WasmRows.flat_col a = true) ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\
  exists hp', grown (List.length (c_locals c)) hp s hp' sf /\
  exists v ws, geval G rho e = Some v /\ stf = rev ws ++ st /\
    rflat (mem_bytes (s_mem sf)) hp' (YV te) ws v /\
    born_vector hp (mem_bytes (s_mem sf)) hp' (YV te) ws v.
Proof.
  intros ts e Pipeline db Gs Rs c te code c' M F cE G rho s st hp sf stf Comp FlatTe Ext Inv Run.
  assert (FlatV : forall a, YV te = YV (YT a) -> forallb WasmRows.flat_col a = true)
    by (intros a0 E0; injection E0 as E0; exact (FlatTe a0 E0)).
  pose proof (replacement_pipeline_okA _ _ Pipeline) as GoodAll.
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db e GoodAll _ _ _ _ _ _ Comp) as [X W].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G rho s st hp cE Ext Inv) Run)
    as (Ty & hpf & Gr & v & ws & Ev & Stack & Value).
  split; [exact Ty |]. exists hpf. split; [exact Gr |]. exists v, ws.
  split; [exact Ev |]. split; [exact Stack |]. split; [exact Value |].
  destruct Pipeline as [| |base e Base Good]; [discriminate Comp | |].
  { destruct (compiled_sortrows_born db Gs Rs ts XNil c (YV te) code c' M F cE G rho s st hp sf stf
      eq_refl ltac:(discriminate) FlatV Comp Ext Inv Run)
      as (_ & hp0 & Gr0 & v0 & ws0 & Ev0 & Stack0 & Value0 & Birth).
    assert (Hhp : hp0 = hpf) by (eapply GirWasmFootSim.arena_top;
      [exact (proj1 (proj2 (proj2 Gr0))) | exact (proj1 (proj2 (proj2 Gr)))]).
    assert (Hv : v0 = v) by congruence.
    assert (Hw : ws0 = ws) by (apply (GirWasmFootSim.rev_app_inj _ _ st); congruence).
    subst hp0 v0 ws0. exact Birth. }
  destruct (merge_compile_inv _ _ _ _ false _ _ _ _ _ _ _ Comp ltac:(discriminate))
    as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & Code & Cend).
  destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Eb Tb)
    as (a & ti & fn & ce & ci & Ee & Ebt & _). subst tb.
  destruct (proved_st_merge_vector_inst _ _ _ _ _ (replacement_pipeline_type _ _ Base _ _ _ _ _ _ _ Ea Ta) Inst)
    as [Ert Cases0]. injection Ert as Ete. subst te.
  assert (FlatA : forallb WasmRows.flat_col a = true) by exact (FlatTe a eq_refl).
  assert (FlatSort : forall a0, YV (YT a) = YV (YT a0) -> forallb WasmRows.flat_col a0 = true)
    by (intros a0 E0; injection E0 as <-; exact FlatA).
  assert (Cases : (ta = YL YBot /\ f = f_nil_l false) \/
    (ta = YV (YT a) /\ f = f_mergev false a /\
     forallb WasmRows.flat_col a = true /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 32)).
  { destruct Cases0 as [C | [C | [_ NotFlat]]]; [left; exact C | right; exact C |].
    rewrite FlatA in NotFlat. discriminate NotFlat. }
  clear Cases0.
  assert (GoodSort : okA (XPrim (PSortRows ts) [e]) = true)
    by (cbn [okA prim_okA2 prim_okA forallb]; rewrite Good; reflexivity).
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db base
    (replacement_pipeline_okA _ _ Base) _ _ _ _ _ _ Ea) as [Xa Wa].
  destruct (sim_all_ok proved_lib_st proved_lib_st_ok db (XPrim (PSortRows ts) [e])
    GoodSort _ _ _ _ _ _ Eb) as [Xb Wb].
  subst code c'.
  assert (Ext2 : ext c2 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run23).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run23) as (s2 & st2 & Run2 & Run3).
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wa M F G rho s st hp cE Ext1 Inv) Run1)
    as (Ty1 & hp1 & Gr1 & va & wa & Eva & Stack1 & Rva).
  assert (Inv1 : minv proved_lib_st db M cE Gs Rs G rho (List.length (c_locals c1)) hp1 s1)
    by (eapply minv_after; [exact Inv | exact (ext_length _ _ Xa) | exact Ty1 | exact Gr1]).
  destruct (compiled_sortrows_born _ _ _ _ _ _ _ _ _ M F cE G rho s1 st1 hp1 s2 st2
    Good Tb FlatSort Eb Ext2 Inv1 Run2)
    as (Ty2 & hp2 & Gr2 & vb & wb & Evb & Stack2 & Rvb & Birth2).
  pose proof (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) as Mod.
  pose proof (mod_ok_inst _ _ _ _ _ Mod Ext) as Fn.
  assert (Call : step M (exec F M)
    (ICall (inst_base proved_lib_st + List.length (c_insts c2))) s2 st2 = ONormal sf stf).
  { cbn [seq] in Run3. destruct (step M (exec F M)
      (ICall (inst_base proved_lib_st + List.length (c_insts c2))) s2 st2);
      try discriminate. exact Run3. }
  assert (Le1 : hp <= hp1) by exact (proj2 (proj2 (proj2 (proj2 Gr1)))).
  assert (Le2 : hp1 <= hp2) by exact (proj2 (proj2 (proj2 (proj2 Gr2)))).
  destruct (rflat_YV_ws _ _ _ _ _ Rvb) as (pb & cbn & rowsb & -> & ->).
  destruct Cases as [[-> ->] | [-> [-> [Flat [Pos Small]]]]].
  - destruct (rflat_nil _ _ _ _ Rva) as [-> ->].
    rewrite Stack2, Stack1 in Call.
    change (rev [V32 pb; V32 cbn] ++ rev [V32 0] ++ st)
      with (rev ([V32 0] ++ [V32 pb; V32 cbn]) ++ st) in Call.
    destruct (nil_l_normal _ _ _ _ _ _ _ _ _ Fn Call) as [Es Est].
    subst sf.
    assert (Hp : hpf = hp2).
    { eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (proj1 (proj2 (proj2 Gr2)))]. }
    subst hpf.
    assert (Words : ws = [V32 pb; V32 cbn]).
    { apply (GirWasmFootSim.rev_app_inj _ _ st). rewrite <- Stack, Est. reflexivity. }
    assert (Val : v = GL rowsb).
    { rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Eva, Evb in Ev. injection Ev as <-. reflexivity. }
    subst ws v. eapply born_vector_lower; [exact Le1 | exact Birth2].
  - destruct (rflat_YV_ws _ _ _ _ _ Rva) as (pa & can & rowsa & -> & ->).
    assert (Rva2 : rflat (mem_bytes (s_mem s2)) hp2 (YV (YT a)) [V32 pa; V32 can] (GL rowsa)).
    { eapply rflat_mono; [exact (proj2 (proj2 (proj2 Gr2))) | exact Rva]. }
    assert (Str : nth_error (wm_funcs M) 1 = Some f_strcmp).
    { eapply lib_prefix_funcs; [eapply mod_ok_prefix; exact Mod | reflexivity]. }
    rewrite Stack2, Stack1 in Call.
    rewrite app_assoc, <- rev_app_distr in Call.
    destruct (mergev_normal_origin M false a _ s2 st hp2 pa can rowsa pb cbn rowsb F sf stf
      Str (mod_ok_alloc _ _ _ Mod) Fn Flat Pos Small (proj1 (proj2 (proj2 Gr2))) Rva2 Rvb Call)
      as (hp3 & cnt & Locals & Globals & Out & Ar & Grow & Same & Result & Bound & Copies).
    assert (Hp : hpf = hp3).
    { eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar]. }
    subst hpf.
    assert (Words : ws = [V32 (Z.of_N hp2); V32 cnt]).
    { apply (GirWasmFootSim.rev_app_inj _ _ st). rewrite <- Stack, Out. reflexivity. }
    assert (Val : v = GL (gm false rowsa rowsb)).
    { rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Eva, Evb in Ev. injection Ev as <-. reflexivity. }
    subst ws v.
    exists (YT a), (Z.of_N hp2), cnt, (gm false rowsa rowsb), (mem_bytes (s_mem s2)), hp2.
    do 3 (split; [reflexivity |]). rewrite N2Z.id.
    split; [lia |]. split; [exact Bound |]. split; [lia |]. split; [exact Same |].
    apply elems_intro. intros j x E. eapply row_origin_forget.
    exact (elems_nth' _ _ _ _ _ _ Copies E).
Qed.

Timeout 300 Print Assumptions compiled_pipeline_born.

Lemma pipeline_array_compile_inv : forall ts e db Gs Rs c te code c',
  replacement_pipeline ts e -> te <> YBot ->
  cexp proved_lib_st db Gs Rs (XPrim PArr [e]) c = Some (YA te, code, c') ->
  exists ce ci,
    cexp proved_lib_st db Gs Rs e c = Some (YV te, ce, ci) /\
    code = ce ++ [ICall (inst_base proved_lib_st + List.length (c_insts ci))] /\
    c' = add_inst f_arr_id ci.
Proof.
  intros ts e db Gs Rs c te code c' Pipeline NotBot Comp.
  rewrite cexp_prim_gen in Comp by (intros a b [E _]; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp proved_lib_st db Gs Rs e c) as [[[t ce] ci]|] eqn:E; [| discriminate].
  cbn beta iota in Comp. unfold cprim, cprim0 in Comp. cbn [reads_tables andb] in Comp.
  destruct (existsb (gty_eqb YBot) [t]) eqn:Bot; [discriminate |].
  assert (T : t <> YBot) by (intros ->; discriminate Bot).
  destruct (replacement_pipeline_type _ _ Pipeline _ _ _ _ _ _ _ E T) as [-> | [a ->]].
  - unfold lib_call in Comp.
    change (Some (YA YBot, (ce ++ []) ++ [ICall (inst_base proved_lib_st + List.length (c_insts ci))],
      add_inst f_nil_arr ci) = Some (YA te, code, c')) in Comp.
    injection Comp as Et _ _. contradiction NotBot; symmetry; exact Et.
  - unfold lib_call in Comp.
    change (Some (YA (YT a), (ce ++ []) ++ [ICall (inst_base proved_lib_st + List.length (c_insts ci))],
      add_inst f_arr_id ci) = Some (YA te, code, c')) in Comp.
    injection Comp as <- <- <-. exists ce, ci. rewrite app_nil_r. auto.
Qed.

Lemma arr_id_normal : forall M k s p cnt st F sf stf,
  nth_error (wm_funcs M) k = Some f_arr_id ->
  step M (exec F M) (ICall k) s (rev [V32 p; V32 cnt] ++ st) = ONormal sf stf ->
  sf = s /\ stf = rev [V32 p; V32 cnt] ++ st.
Proof.
  intros M k s p cnt st F sf stf Fn Run.
  assert (E : forall fuel, (1 <= fuel)%nat ->
    step M (exec fuel M) (ICall k) s (rev [V32 p; V32 cnt] ++ st) =
      ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 cnt] ++ st)).
  { intros [|fuel] HF; [lia |]. destruct s as [ls gs m].
    unfold f_arr_id in Fn. enter_call Fn. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  specialize (E (Nat.max F 1) ltac:(lia)).
  rewrite (step_mono F (Nat.max F 1)) in E by (lia || (rewrite Run; discriminate)).
  rewrite Run in E. injection E as Es Et. destruct s. cbn in Es. auto.
Qed.

Theorem compiled_head_born : forall C rs h e db Gs Rs c te code c'
    M F cE G rho s st hp sf stf,
  cg_head C rs h XNil = Some e -> te <> YBot ->
  (forall a, te = YT a -> forallb WasmRows.flat_col a = true) ->
  cexp proved_lib_st db Gs Rs e c = Some (YA te, code, c') ->
  ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (List.length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\
  exists hp', grown (List.length (c_locals c)) hp s hp' sf /\
  exists rows p cnt, geval G rho e = Some (GA rows) /\
    stf = rev [V32 p; V32 cnt] ++ st /\
    rflat (mem_bytes (s_mem sf)) hp' (YA te) [V32 p; V32 cnt] (GA rows) /\
    born_vector hp (mem_bytes (s_mem sf)) hp' (YV te) [V32 p; V32 cnt] (GL rows).
Proof.
  intros C rs h e db Gs Rs c te code c' M F cE G rho s st hp sf stf
    Head NotBot FlatTe Comp Ext Inv Run.
  unfold cg_head in Head. destruct (tyof C h) as [ts|]; [| discriminate].
  cbn [obind] in Head. destruct (cg_merge (fun _ => C) ts (rules_of rs h) XNil) as [body|] eqn:Merge;
    [| discriminate]. cbn [obind] in Head. injection Head as <-.
  assert (Pipeline0 : replacement_pipeline ts body) by (eapply cg_merge_pipeline; [constructor | exact Merge]).
  assert (Pipeline : replacement_pipeline ts (typed_empty_rows ts body)).
  { destruct body; try exact Pipeline0. constructor. }
  destruct (pipeline_array_compile_inv _ _ _ _ _ _ _ _ _ Pipeline NotBot Comp)
    as (ce & ci & Ec & -> & ->).
  assert (Exti : ext ci cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
  destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
  destruct (compiled_pipeline_born _ _ Pipeline _ _ _ _ _ _ _ M F cE G rho s st hp s1 st1 Ec FlatTe Exti Inv R1)
    as (Ty & hp1 & Gr & v & ws & Ev & Stack & Value & Birth).
  destruct (rflat_YV_ws _ _ _ _ _ Value) as (p & cnt & rows & -> & ->).
  assert (Call : step M (exec F M)
    (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (rev [V32 p; V32 cnt] ++ st) = ONormal sf stf).
  { rewrite Stack in R2. cbn [seq] in R2.
    destruct (step M (exec F M)
      (ICall (inst_base proved_lib_st + List.length (c_insts ci))) s1 (rev [V32 p; V32 cnt] ++ st));
      try discriminate. exact R2. }
  destruct (arr_id_normal _ _ _ _ _ _ _ _ _ (mod_ok_inst _ _ _ _ _ (minv_mod _ _ _ _ _ _ _ _ _ _ _ Inv) Ext) Call)
    as [-> Out].
  split; [exact Ty |]. exists hp1. split; [exact Gr |].
  exists rows, p, cnt. split.
  - rewrite geval_prim. cbn [gevals]. rewrite Ev. reflexivity.
  - split; [exact Out |]. split; [exact Value | exact Birth].
Qed.

Lemma born_vector_payloads : forall tys lo m hp p cnt rows,
  born_vector lo m hp (YV (tab_ty tys)) [V32 p; V32 cnt] (GL rows) ->
  lo <= Z.to_N p /\ Z.to_N p + msize (tab_ty tys) * Z.to_N cnt <= hp /\
  GirWasmCarriedSuffixTab.arr_payloads_out m tys p cnt (List.length rows).
Proof.
  intros tys lo m hp p cnt rows (te & p0 & cnt0 & rows0 & m0 & hp0 & Et & Ew & Ev & Lo & Hi & Fresh & Same & Copies).
  injection Et as <-. injection Ew as <- <-. injection Ev as <-.
  split; [exact Lo |]. split; [exact Hi |].
  eapply copied_array_payloads_out with (m0 := m0) (hp0 := hp0) (origin := fun _ _ => True);
    [exact Fresh | exact Copies].
Qed.

Timeout 300 Print Assumptions compiled_head_born.
Timeout 300 Print Assumptions born_vector_payloads.

Lemma born_vector_frame : forall lo m hp t ws v m' hp',
  rflat m hp t ws v -> born_vector lo m hp t ws v ->
  mono m m' hp hp' -> born_vector lo m' hp' t ws v.
Proof.
  intros lo m hp t ws v m' hp' Value
    (te & p & cnt & rows & m0 & hp0 & -> & -> & -> & Lo & Hi & Fresh & OriginSame & Copies)
    [Same Grow].
  destruct (load_array_copy_frame te (fun _ _ => True) m0 hp0 m hp m' hp' p cnt rows
    Value Copies Grow Same) as [_ Copies'].
  exists te, p, cnt, rows, m0, hp0. do 3 (split; [reflexivity |]).
  split; [exact Lo |]. split; [lia |]. split; [exact Fresh |]. split; [| exact Copies'].
  intros x Hx. rewrite Same by lia. exact (OriginSame x Hx).
Qed.

Timeout 300 Print Assumptions born_vector_frame.
