(** * Separation of replacement tables in the concrete prefix *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Rules Gir GirGen GirProof GirInPlace GirFrame WasmSub
  GirWasm GirWasmProof GirWasmFrag GirWasmSim GirWasmSimAll GirWasmFoot GirWasmFootSim GirWasmFootAll
  GirWasmGlobalFrame GirWasmDefinitionTrace WasmLib WasmLibStFoot
  GirWasmCarried GirWasmCarriedStep GirWasmCarriedSuffixTab GirWasmCarriedLoadClose
  GirWasmCarriedStateTrace GirWasmCarriedStateLayout GirGenStateScope.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

Lemma array_capacity_bound : forall m hp te pt ct v,
  rflat m hp (YA te) [V32 pt; V32 ct] v ->
  Z.to_N pt + msize te * Z.to_N ct <= hp.
Proof.
  intros m hp te pt ct v R.
  destruct (rflat_YA _ _ _ _ _ R) as (p & c & rows & E & V & P & (C & C32) & Bound & Els).
  injection E as <- <-. rewrite C.
  rewrite <- nat_N_Z, N2Z.id. exact Bound.
Qed.

Lemma table_global_index : forall p n (ds : list ge) k i,
  cp_tables p = map XGlob (List.seq n (List.length ds)) ->
  nth_error (cp_tables p) k = Some (XGlob i) -> i = (n + k)%nat.
Proof.
  intros p n ds k i Tables E.
  assert (K : (k < List.length ds)%nat).
  { assert (K0 : (k < List.length (cp_tables p))%nat) by (apply nth_error_Some; congruence).
    rewrite Tables, length_map, length_seq in K0. exact K0. }
  rewrite Tables, nth_error_map, nth_error_seq' in E by exact K.
  cbn [option_map] in E. congruence.
Qed.

Theorem proved_st_earlier_table_below_b : forall use_ins q p F s st hp G,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> (k' < k)%nat ->
    rflat (mem_bytes (s_mem s)) (Z.to_N pt) (YA (tab_ty tk')) [V32 pt'; V32 ct'] v'.
Proof.
  intros use_ins q p F s st hp G Pre Static Reach Rd Inv k tk pt ct v k' tk' pt' ct' v' T T' Before.
  destruct (proved_st_table_birth_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv _ _ _ _ _ T)
    as (rows & V & Value & Birth & DataBound & Prior).
  destruct T as (St & i & kl & Ei & Ti & Si & Vi).
  destruct T' as (St' & i' & kl' & Ei' & Ti' & Si' & Vi').
  destruct (proved_st_replacement_layout_b _ _ _ Pre Static)
    as (C & n & earlier & ds & xs & outs & Defs & N & Scope & Replacements & Olds &
      Dscope & Oscope & Tables & Outputs).
  pose proof (table_global_index _ _ _ _ _ Tables Ei) as Index.
  pose proof (table_global_index _ _ _ _ _ Tables Ei') as Index'.
  pose proof (Prior i i' (YA (tab_ty tk')) kl' v' Ei ltac:(lia) Ti' Vi') as R.
  change (rflat (mem_bytes (s_mem s)) (Z.to_N pt) (YA (tab_ty tk'))
    (lslice (s_locals s) kl' 2) v') in R. rewrite Si' in R. exact R.
Qed.

Theorem proved_st_earlier_table_below : forall q p F s st hp G,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> (k' < k)%nat ->
    rflat (mem_bytes (s_mem s)) (Z.to_N pt) (YA (tab_ty tk')) [V32 pt'; V32 ct'] v'.
Proof. exact (proved_st_earlier_table_below_b true). Qed.

Theorem proved_st_table_buffers_apart_b : forall use_ins q p F s st hp G,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> k' <> k ->
    outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt').
Proof.
  intros use_ins q p F s st hp G Pre Static Reach Rd Inv k tk pt ct v k' tk' pt' ct' v' T T' Ne.
  destruct (Nat.lt_trichotomy k' k) as [Before | [Eq | After]]; [| contradiction |].
  - pose proof (proved_st_earlier_table_below_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
      _ _ _ _ _ _ _ _ _ _ T T' Before) as R.
    pose proof (array_capacity_bound _ _ _ _ _ _ R) as Bound.
    unfold outs, cap_hi. intros x Lo Hi. left. unfold cap_hi in *. lia.
  - pose proof (proved_st_earlier_table_below_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
      _ _ _ _ _ _ _ _ _ _ T' T After) as R.
    apply outs_above. exact (array_capacity_bound _ _ _ _ _ _ R).
Qed.

Theorem proved_st_table_buffers_apart : forall q p F s st hp G,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> k' <> k ->
    outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt').
Proof. exact (proved_st_table_buffers_apart_b true). Qed.

Timeout 300 Print Assumptions proved_st_table_buffers_apart.

(** Reconstruct a footprint for a visible prefix of globals from their
    final representation below the protected array. The actual execution
    preserves these bytes and the existing local descriptors. *)
Lemma prefix_fenv_back : forall L db M cE Gs G Rs rho ci hb sb sf hpf n a b,
  minv L db M cE Gs Rs G rho (List.length (c_locals ci)) hb sb ->
  mono (mem_bytes (s_mem sb)) (mem_bytes (s_mem sf)) hb hpf ->
  frame (List.length (c_locals ci)) (s_locals sb) (s_locals sf) ->
  a <= hb ->
  (forall i t k v, (i < n)%nat -> nth_error Gs i = Some (t, k) -> nth_error G i = Some v ->
    rflat (mem_bytes (s_mem sf)) a t (lslice (s_locals sf) k (nflat t)) v) ->
  fenv a b (mem_bytes (s_mem sb)) hb (s_locals sb) (firstn n Gs) (firstn n G).
Proof.
  intros L db M cE Gs G Rs rho ci hb sb sf hpf n a b Inv [Same Le] Frame Bound Prior.
  pose proof (minv_globals_length _ _ _ _ _ _ _ _ _ _ _ Inv) as Len.
  pose proof Inv as (_ & _ & _ & _ & _ & _ & GB & _).
  apply Forall2_nth_iff; [rewrite !length_firstn, Len; reflexivity |].
  intros i [t k] v Es Ev.
  rewrite nth_error_firstn in Es, Ev.
  destruct (Nat.ltb i n) eqn:Before; [| discriminate]. apply Nat.ltb_lt in Before.
  specialize (Prior i t k v Before Es Ev).
  unfold mbound in GB. rewrite Forall_forall in GB.
  specialize (GB _ (nth_error_In _ _ Es)). cbn [fst snd] in GB |- *.
  rewrite (lslice_frame (List.length (c_locals ci)) (s_locals sb) (s_locals sf) k (nflat t)
    Frame GB) in Prior.
  eapply fsY_mono; [| apply fsY_below; [apply N.le_refl | exact Prior]].
  split; [| exact Bound]. intros x Hx. symmetry. apply Same. lia.
Qed.

Theorem definition_event_avoids : forall L db M F cE Gsf Gf sf hpf locbound entry j d lo
    n it te kt pt ct vt t k v,
  definition_event L db M F cE Gsf Gf sf hpf locbound entry j d lo ->
  sime_f L db d -> globals_below n d = true -> (n <= entry + j)%nat ->
  (it < entry + j)%nat ->
  nth_error Gsf it = Some (YA te, kt) -> nth_error Gf it = Some vt ->
  lslice (s_locals sf) kt 2 = [V32 pt; V32 ct] ->
  nth_error Gsf (entry + j) = Some (t, k) -> nth_error Gf (entry + j) = Some v ->
  outs (Z.to_N pt) (Z.to_N pt + msize te * Z.to_N ct) db (N.of_nat (List.length (c_data cE))) ->
  (forall i t0 k0 v0, (i < n)%nat -> nth_error Gsf i = Some (t0, k0) -> nth_error Gf i = Some v0 ->
    rflat (mem_bytes (s_mem sf)) (Z.to_N pt) t0 (lslice (s_locals sf) k0 (nflat t0)) v0) ->
  fsY (Z.to_N pt) (Z.to_N pt + msize te * Z.to_N ct) (mem_bytes (s_mem sf)) hpf
    t (lslice (s_locals sf) k (nflat t)) v.
Proof.
  intros L db M F cE Gsf Gf sf hpf locbound entry j d lo n it te kt pt ct vt t k v
    (Gsb & Gb & Gsa & Ga & ci & rt & body & cb & kl & sb & se & hb & he & ws & value &
      EGs & EG & LGs & LG & Lower & Compile & Ext & Inv & Run & Gr & Eval & Value &
      Memory & Locals & Slice & StartBound & SlotBound)
    Sim Scope Visible Before Es Ev Slt Ts Tv Data Prior.
  assert (Index : (entry + j)%nat = List.length Gsb) by lia.
  rewrite EGs, Index, nth_error_app2, Nat.sub_diag in Ts by lia.
  cbn [nth_error] in Ts. injection Ts as Ert Ekl. subst rt k.
  rewrite EG in Tv. replace (entry + j)%nat with (List.length Gb) in Tv by lia.
  rewrite nth_error_app2, Nat.sub_diag in Tv by lia. cbn [nth_error] in Tv.
  injection Tv as <-.
  assert (Es0 : nth_error Gsb it = Some (YA te, kt)).
  { rewrite EGs, nth_error_app1 in Es by lia. exact Es. }
  assert (Ev0 : nth_error Gb it = Some vt).
  { rewrite EG, nth_error_app1 in Ev by lia. exact Ev. }
  pose proof Inv as (_ & _ & _ & _ & Env & _ & GB & _).
  destruct (menv_nth _ _ _ _ _ _ _ Env Es0) as (vt0 & Evt0 & Rvt).
  assert (Vt : vt0 = vt) by congruence. subst vt0.
  pose proof GB as GB0. unfold mbound in GB0. rewrite Forall_forall in GB0.
  specialize (GB0 _ (nth_error_In _ _ Es0)).
  change (kt + 2 <= List.length (c_locals ci))%nat in GB0.
  rewrite (lslice_frame (List.length (c_locals ci)) (s_locals sb) (s_locals sf) kt 2 Locals GB0) in Slt.
  unfold gloc in Rvt. cbn [fst snd] in Rvt.
  change (rflat (mem_bytes (s_mem sb)) hb (YA te) (lslice (s_locals sb) kt 2) vt) in Rvt.
  rewrite Slt in Rvt.
  pose proof (array_capacity_bound _ _ _ _ _ _ Rvt) as Bound.
  assert (Mo : mono (mem_bytes (s_mem sb)) (mem_bytes (s_mem sf)) hb hpf)
    by (eapply mono_trans; [exact (proj2 (proj2 (proj2 Gr))) | exact Memory]).
  assert (Inputs : fenv (Z.to_N pt) (Z.to_N pt + msize te * Z.to_N ct)
    (mem_bytes (s_mem sb)) hb (s_locals sb) (firstn n Gsb) (firstn n Gb)).
  { eapply prefix_fenv_back; [exact Inv | exact Mo | exact Locals | lia |].
    intros i t0 k0 v0 Hi Ei Evi. apply (Prior i t0 k0 v0 Hi).
    - rewrite EGs, nth_error_app1 by lia. exact Ei.
    - rewrite EG, nth_error_app1 by lia. exact Evi. }
  assert (Len : List.length (firstn n Gsb) = n) by (rewrite length_firstn; lia).
  assert (LenV : List.length (firstn n Gsb) = List.length (firstn n Gb))
    by (rewrite !length_firstn; lia).
  pose proof Compile as Compile0. rewrite <- (firstn_skipn n Gsb) in Compile0.
  pose proof Inv as Inv0. rewrite <- (firstn_skipn n Gsb), <- (firstn_skipn n Gb) in Inv0.
  pose proof (cexp_prefix_footprint L db d (firstn n Gsb) (skipn n Gsb) [] ci t body cb M F
    (firstn n Gb) (skipn n Gb) [] sb [] hb cE (Z.to_N pt) (Z.to_N pt + msize te * Z.to_N ct)
    Sim ltac:(rewrite Len; exact Scope) LenV Compile0 Ext Inv0 Bound Data Inputs ltac:(constructor)) as W.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run)
    as (Ty1 & hp1 & Gr1 & v1 & ws1 & Eval1 & Stack1 & Foot).
  rewrite firstn_skipn in Eval1.
  assert (V : v1 = value) by congruence. subst v1.
  rewrite app_nil_r in Stack1. apply (f_equal (@rev val)) in Stack1.
  rewrite !rev_involutive in Stack1. rewrite <- Stack1 in Foot.
  assert (Htop : hp1 = he).
  { eapply arena_top; [exact (proj1 (proj2 (proj2 Gr1))) | exact (proj1 (proj2 (proj2 Gr)))]. }
  subst hp1. rewrite Slice. eapply fsY_mono; [exact Memory | exact Foot].
Qed.

Timeout 300 Print Assumptions definition_event_avoids.

Theorem proved_st_table_values_apart_b : forall use_ins q p F s st hp G,
  step_pre_b use_ins proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> k' <> k ->
    fsY (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp
      (YA (tab_ty tk')) [V32 pt'; V32 ct'] v'.
Proof.
  intros use_ins q p F s st hp G Pre Static Reach Rd Inv k tk pt ct v k' tk' pt' ct' v' T T' Ne.
  destruct (proved_st_table_birth_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv _ _ _ _ _ T)
    as (rows & V & Value & Birth & DataBound & Prior).
  pose proof (array_capacity_bound _ _ _ _ _ _ Value) as Cap.
  destruct (Nat.lt_trichotomy k' k) as [Before | [Eq | After]]; [| contradiction |].
  - pose proof (proved_st_earlier_table_below_b _ _ _ _ _ _ _ _ Pre Static Reach Rd Inv
      _ _ _ _ _ _ _ _ _ _ T T' Before) as R.
    eapply fsY_mono; [| apply fsY_below; [apply N.le_refl | exact R]].
    split; [intros x Hx; reflexivity | lia].
  - destruct T as (St & i & kl & Ei & Ti & Si & Vi).
    destruct T' as (St' & i' & kl' & Ei' & Ti' & Si' & Vi').
    destruct (proved_st_replacement_layout_b _ _ _ Pre Static)
      as (C & n & earlier & ds & xs & outs & Defs & N & Scope & Replacements & Olds &
        Dscope & Oscope & Tables & Outputs).
    pose proof (table_global_index _ _ _ _ _ Tables Ei) as Index.
    pose proof (table_global_index _ _ _ _ _ Tables Ei') as Index'.
    assert (K : (k' < List.length ds)%nat).
    { assert (K0 : (k' < List.length (cp_tables p))%nat) by (apply nth_error_Some; congruence).
      rewrite Tables, length_map, length_seq in K0. exact K0. }
    destruct (nth_error ds k') as [d|] eqn:Ed; [| apply nth_error_None in Ed; lia].
    assert (Eall : nth_error (gp_defs (gk_step (si_gc q))) (List.length earlier + k') = Some d).
    { rewrite Defs, nth_error_app2 by lia.
      replace (List.length earlier + k' - List.length earlier)%nat with k' by lia. exact Ed. }
    pose proof (step_definition_events proved_lib_st q p F s st hp G proved_lib_st_ok
      Pre Static Reach Rd Inv (List.length earlier + k')%nat d Eall) as Event.
    assert (Good : okA d = true).
    { pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hd & _).
      rewrite forallb_forall in Hd. exact (Hd _ (nth_error_In _ _ Eall)). }
    assert (Scoped : globals_below n d = true).
    { rewrite forallb_forall in Dscope. exact (Dscope _ (nth_error_In _ _ Ed)). }
    assert (Ieq : (List.length (cp_Gi p ++ cp_Gt p) + (List.length earlier + k'))%nat = i') by lia.
    unfold cap_hi. rewrite <- Si'.
    eapply definition_event_avoids with (n := n) (it := i) (kt := kl) (vt := v).
    + exact Event.
    + apply sime_f_all; [exact proved_lib_st_ok | exact proved_lib_st_okF | exact Good].
    + exact Scoped.
    + lia.
    + lia.
    + exact Ti.
    + exact Vi.
    + exact Si.
    + rewrite Ieq. exact Ti'.
    + rewrite Ieq. exact Vi'.
    + unfold GirWasmFoot.outs. intros x Lo Hi. left. lia.
    + intros i0 t0 k0 v0 Hi Et Ev. exact (Prior i i0 t0 k0 v0 Ei ltac:(lia) Et Ev).
Qed.

Theorem proved_st_table_values_apart : forall q p F s st hp G,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt ct v k' tk' pt' ct' v',
    tab_arr q p G s k tk pt ct v -> tab_arr q p G s k' tk' pt' ct' v' -> k' <> k ->
    fsY (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp
      (YA (tab_ty tk')) [V32 pt'; V32 ct'] v'.
Proof. exact (proved_st_table_values_apart_b true). Qed.

Timeout 300 Print Assumptions proved_st_table_values_apart.
