(** * Transferring replacement allocation certificates through a prefix *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From OC Require Import Types Rules Gir GirGen GirProof GirInPlace GirFrame WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim
  GirWasmFootSim GirWasmSimAll GirWasmTick WasmLib GirWasmDefinitionTrace GirWasmCarriedStateAlloc
  GirWasmCarried GirWasmCarriedStep GirWasmCarriedInput GirWasmCarriedEntry GirWasmCarriedPrefix
  GirWasmCarriedLoadClose GirWasmCarriedOwn GirWasmCarriedImg GirGenStateScope
  GirWasmCarriedStateLayout GirWasmCarriedSuffixTab GirWasmCarriedLoad.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

Theorem definition_event_head : forall db M F cE Gsf Gf sf hpf locbound entry j d lo C rs h te k,
  definition_event proved_lib_st db M F cE Gsf Gf sf hpf locbound entry j d lo ->
  cg_head C rs h XNil = Some d -> te <> YBot ->
  nth_error Gsf (entry + j) = Some (YA te, k) ->
  exists p cnt rows,
    lslice (s_locals sf) k 2 = [V32 p; V32 cnt] /\
    nth_error Gf (entry + j) = Some (GA rows) /\
    rflat (mem_bytes (s_mem sf)) hpf (YA te) [V32 p; V32 cnt] (GA rows) /\
    born_vector lo (mem_bytes (s_mem sf)) hpf (YV te) [V32 p; V32 cnt] (GL rows).
Proof.
  intros db M F cE Gsf Gf sf hpf locbound entry j d lo C rs h te k
    (Gsb & Gb & Gsa & Ga & ci & rt & body & cb & kl & sb & se & hb & he & ws & v &
      EGs & EG & LGs & LG & Lower & Compile & Ext & Inv & Run & Gr & Eval & Value &
      Memory & Locals & Slice & StartBound & SlotBound) Head NotBot Slot.
  assert (Index : (entry + j)%nat = List.length Gsb) by lia.
  rewrite EGs, Index, nth_error_app2, Nat.sub_diag in Slot by lia.
  cbn [nth_error] in Slot. injection Slot as Ert Ekl. subst rt k.
  assert (Run' : seq (step M (exec F M)) body sb [] = ONormal se (rev ws)) by exact Run.
  destruct (compiled_head_born C rs h d db Gsb [] ci te body cb M F cE Gb [] sb [] hb se (rev ws)
    Head NotBot Compile Ext Inv Run')
    as (Ty & hp1 & Gr1 & rows & p & cnt & Eval1 & Stack1 & Value1 & Birth).
  assert (Htop : he = hp1).
  { eapply arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (proj1 (proj2 (proj2 Gr1)))]. }
  subst he.
  assert (V : v = GA rows) by congruence. subst v.
  rewrite app_nil_r in Stack1. apply (f_equal (@rev val)) in Stack1.
  rewrite !rev_involutive in Stack1. rewrite Stack1 in *; clear Stack1.
  exists p, cnt, rows. split; [exact Slice |]. split.
  - rewrite EG. replace (entry + j)%nat with (List.length Gb) by lia.
    rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [eapply rflat_mono; [exact Memory | exact Value1] |].
    eapply born_vector_lower; [exact Lower |].
    eapply born_vector_frame; [exact Value1 | exact Birth | exact Memory].
Qed.

Print Assumptions definition_event_head.

(** Recover the definition trace from the actual input/prologue/prefix
    execution, and frame it through the compiled output expressions. *)
Theorem step_definition_events : forall L q p F s st hp G,
  lib_ok alloc L ->
  step_pre L q -> plan_static L q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall j d, nth_error (gp_defs (gk_step (si_gc q))) j = Some d ->
    definition_event L (heap_base (List.length (si_sts q))) (si_module q) F (cp_cE p)
      (cp_Gs p) G s hp (List.length (c_locals (cp_c1 p)))
      (List.length (cp_Gi p ++ cp_Gt p)) j d (si_hp q).
Proof.
  intros L q p F s st hp G Lib Pre Static Reach Rd InvF.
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
  destruct (cdefs_definition_events L Lib _ _ _ _ _ _ _ (si_module q) F (cp_cE p)
    (map raw_rows (si_facts q) ++ tagged (si_rows q)) s1 (si_hp q) sd Hd Defs Ext1 Inv1 Rdefs)
    as (hpd & Gf & D & V & EGs & EG & LD & GrDefs & Rd' & InvD & Events).
  assert (EqG : Gf = G) by congruence. rewrite EqG in *; clear EqG.
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (Wout (si_module q) F G [] sd [] hpd (cp_cE p) X2 InvD) Routs)
    as (Tout & hpout & GrOut & vs & ws & EvalOut & StackOut & ValuesOut).
  assert (EqHp : hpout = hp).
  { eapply arena_top; [exact (proj1 (proj2 (proj2 GrOut))) | eapply minv_arena; exact InvF]. }
  subst hpout. intros j d Ej.
  eapply definition_event_frame; [exact (Events j d Ej) | exact GrOut].
Qed.

Print Assumptions step_definition_events.

Lemma replacement_defs_nth : forall C rs start ds xs,
  replacement_defs C rs start ds xs ->
  forall j d, nth_error ds j = Some d ->
  exists x, nth_error xs j = Some x /\ replacement_def C rs (start + j) d x.
Proof.
  intros C rs start ds xs Defs. induction Defs as [i|i d ds x xs Def Defs IH];
    intros [|j] d0 E; cbn [nth_error] in E; try discriminate.
  - injection E as <-. exists x. rewrite Nat.add_0_r. auto.
  - destruct (IH j d0 E) as [x0 [Ex D]]. exists x0.
    split; [exact Ex |]. replace (i + S j)%nat with (S i + j)%nat by lia. exact D.
Qed.

(** The concrete prefix restores freshness, capacity bounds and the
    table's own string-payload separation. Inter-table/output footprints
    are separate remaining parts of prefix_tables. *)
Theorem proved_st_prefix_allocations : forall q p F s st hp G,
  step_pre proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
    (gp_defs (gk_step (si_gc q))) = Some G ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
    (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s ->
  forall k tk pt cnt v, tab_arr q p G s k tk pt cnt v ->
    si_hp q <= Z.to_N pt /\ cap_hi tk pt cnt <= hp /\
    arr_payloads_out (mem_bytes (s_mem s)) tk pt cnt (List.length (rows_of v)).
Proof.
  intros q p F s st hp G Pre Static Reach Rd Inv k tk pt cnt v
    (St & i & kl & Table & Tyi & Slice & Val).
  destruct (proved_st_replacement_layout _ _ Pre Static)
    as (C & n & earlier & ds & xs & outs & Defs & N & Scope & Replacements & Olds &
      Dscope & Oscope & Tables & Outputs).
  assert (K : (k < List.length ds)%nat).
  { assert (K0 : (k < List.length (cp_tables p))%nat) by (apply nth_error_Some; congruence).
    rewrite Tables, length_map, length_seq in K0. exact K0. }
  rewrite Tables, nth_error_map, nth_error_seq' in Table by exact K.
  cbn [option_map] in Table. injection Table as Index.
  assert (Ii : i = (n + k)%nat) by congruence. subst i.
  destruct (nth_error ds k) as [d|] eqn:Ed; [| apply nth_error_None in Ed; lia].
  destruct (replacement_defs_nth _ _ _ _ _ Replacements k d Ed) as (x & Ex & h & old & ts & Hty & Head & Xeq).
  assert (Eall : nth_error (gp_defs (gk_step (si_gc q))) (List.length earlier + k) = Some d).
  { rewrite Defs, nth_error_app2 by lia.
    replace (List.length earlier + k - List.length earlier)%nat with k by lia. exact Ed. }
  pose proof (step_definition_events proved_lib_st q p F s st hp G proved_lib_st_ok
    Pre Static Reach Rd Inv (List.length earlier + k)%nat d Eall) as Event.
  assert (Slot : nth_error (cp_Gs p)
    (List.length (cp_Gi p ++ cp_Gt p) + (List.length earlier + k)) = Some (YA (tab_ty tk), kl)).
  { replace (List.length (cp_Gi p ++ cp_Gt p) + (List.length earlier + k))%nat with (n + k)%nat by lia.
    exact Tyi. }
  destruct (definition_event_head _ _ _ _ _ _ _ _ _ _ _ _ _ C (next_rules (si_prog q)) h (tab_ty tk) kl
    Event Head ltac:(discriminate) Slot)
    as (pt0 & cnt0 & rows & Slice0 & Val0 & Value & Birth).
  rewrite Slice in Slice0. injection Slice0 as Ep Ec.
  subst pt0 cnt0.
  replace (List.length (cp_Gi p ++ cp_Gt p) + (List.length earlier + k))%nat with (n + k)%nat in Val0 by lia.
  rewrite Val in Val0. injection Val0 as Ev. rewrite Ev.
  exact (born_vector_payloads tk _ _ _ _ _ _ Birth).
Qed.

Print Assumptions proved_st_prefix_allocations.
