(** * The next tables at the insertion library: arrays or in-place insertions

    The static half of the suffix obligation at [WasmLibIns.proved_lib_ins]
    (#147): every next table of a step [proved_lib_ins] compiles is either
    a global holding a fresh array ([arr_table], typed [YA (tab_ty tys)]),
    or an in-place insertion into its own carried table ([ins_table], typed
    [YRef (tab_ty tys)]): [PInsRows] on the carried global [nr + j] (the
    header pointer of table [j], typed [YRef (tab_ty tys)]) and a global
    holding the inserted rows as a list or vector of exactly the table's row
    type, compiled to a call of [f_insrows]. Same route as
    [GirWasmCarriedStateShape.proved_st_tables_arrays] (generated sources,
    the compiler's table-type check), plus genh_checked's [frame_ok] for the
    insertion's carried global. *)
From Stdlib Require Import List Bool Lia ZArith NArith.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirProof GirFrame GirInPlace GirCarried
  GirWasmCarriedTail GirWasmCarriedProvedStep
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmWrites GirWasmTick GirWasmCarried
  GirWasmCarriedStep GirWasmCarriedStepObl GirWasmCarriedSuffixTab GirWasmCarriedStateful
  GirWasmCarriedStateShape GirWasmLibCongr GirWasmCarriedInsStep WasmLib WasmLibIns
  WasmInsRowsCode GirWasmCarriedLoadObl.
Import ListNotations.
Set Default Timeout 60.

(** The insertion instance's argument and result types. *)
Lemma ins_inst_inv : forall ts ats rt f,
  pl_inst proved_lib_ins (PInsRows ts) ats = Some (rt, f) ->
  exists ts' tl, ats = [YRef (YT ts'); tl] /\ (tl = YL (YT ts') \/ tl = YV (YT ts')) /\
    rt = YRef (YT ts') /\ f = f_insrows tl ts'.
Proof.
  intros ts ats rt f H.
  change (proved_inst_ins (PInsRows ts) ats = Some (rt, f)) in H.
  assert (N : forall l, proved_inst_st (PInsRows ts) l = None)
    by (intros l; exact (proved_lib_st_no_insertion ts l)).
  unfold proved_inst_ins in H.
  repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x eqn:?
  end; try (rewrite N in H; discriminate H); try discriminate H.
  all: match goal with E : gty_eqb _ _ = true |- _ => apply gty_eqb_eq in E; subst end.
  all: injection H as <- <-.
  all: eexists _, _; split; [reflexivity |]; split; [auto | split; reflexivity].
Qed.

Definition arr_table (q : step_input) (p : carried_step_plan) (j : nat) (tys : list ty) : Prop :=
  exists i k, nth_error (cp_tables p) j = Some (XGlob i) /\ nth_error (cp_Gs p) i = Some (YA (tab_ty tys), k).

Definition ins_table (q : step_input) (p : carried_step_plan) (j : nat) (tys : list ty) : Prop :=
  exists ts gI tl kc kI,
    nth_error (cp_tables p) j = Some (XPrim (PInsRows ts) [XGlob (List.length (si_ins q) + j); XGlob gI]) /\
    nth_error (cp_Gs p) (List.length (si_ins q) + j) = Some (YRef (tab_ty tys), kc) /\
    nth_error (cp_Gs p) gI = Some (tl, kI) /\ (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) /\
    pl_inst proved_lib_ins (PInsRows ts) [YRef (tab_ty tys); tl] =
      Some (YRef (tab_ty tys), f_insrows tl (map ty_gty tys)).

Lemma proved_lib_ins_arr_type : forall ats rt f,
  pl_inst proved_lib_ins PArr ats = Some (rt, f) -> exists te, rt = YA te.
Proof.
  intros ats rt f H. rewrite (proved_inst_ins_off PArr ats eq_refl) in H.
  exact (proved_lib_st_arr_type ats rt f H).
Qed.

Theorem ins_tables_shape : forall q p,
  step_pre proved_lib_ins q -> plan_static proved_lib_ins q p ->
  forall j tys ty, nth_error (si_sts q) j = Some tys -> nth_error (cp_tgs p) j = Some ty ->
  (ty = YA (tab_ty tys) /\ arr_table q p j tys) \/ (ty = YRef (tab_ty tys) /\ ins_table q p j tys).
Proof.
  intros q p Pre Static j tys ty Etys Ety.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct Cinv as (hp0 & g10 & tail & _ & _ & _ & _ & LenRows & _).
  destruct Rep as [LenStates _]. rewrite length_map in LenStates.
  assert (StateNames : gk_states (si_gc q) = states_of (si_prog q)).
  { unfold genh_checked_b in Gen.
    destruct (genh_b true (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Gen as <-.
    exact (proj2 (proj2 (genh_rels _ _ _ Eg))). }
  assert (States : List.length (gk_states (si_gc q)) = List.length (si_sts q)).
  { rewrite StateNames. lia. }
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  unfold genh_checked_b in Gen.
  destruct (genh_b true (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
  destruct (refree_prog (gk_step g) && frame_ok (gk_step g) (List.length (gk_rels g)) (List.length (gk_states g)))
    eqn:Chk; [| discriminate].
  injection Gen as Eqg. subst g.
  apply andb_true_iff in Chk as [_ Frame].
  destruct (genh_next_sources _ _ _ Eg) as (before & tables & MainSrc & LenTables & Sources).
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  assert (Tables : cp_tables p = tables).
  { pose proof Main as M. rewrite MainSrc in M. injection M as M.
    symmetry. eapply equal_app_suffix; [exact M |].
    rewrite LenTables, States, <- Ltc.
    exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  assert (LT : List.length (cp_tables p) = List.length (gk_states (si_gc q))) by (rewrite Tables; exact LenTables).
  destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li _]].
  destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt Nt]].
  assert (LG : List.length (cp_Gi p ++ cp_Gt p) =
    (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q)))%nat).
  { rewrite length_app, Li, Lt, Inputs, States. reflexivity. }
  destruct (cdefs_prefix _ _ _ _ _ _ _ _ Defs) as [more Emore].
  destruct (plan_tables_checked _ _ _ Static) as [Checked _].
  rewrite Tg in Ety.
  assert (Tty : ty = YA (tab_ty tys) \/ ty = YRef (tab_ty tys)).
  { eapply tab_type_ok_nth; [exact Checked | rewrite Tg; exact Ltc | rewrite Tg; exact Ety | exact Etys]. }
  destruct (cexps_nth_type _ _ _ _ _ _ _ _ _ _ _ Ec Ety) as (e & ci & ce & cx' & Ee & Ece).
  (* genh_checked's frame check at table j *)
  assert (TabOk : tab_ok (List.length (gk_rels (si_gc q)))
    (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q))) j
    (gp_defs (gk_step (si_gc q))) e = true).
  { unfold frame_ok in Frame. rewrite Main in Frame. apply andb_true_iff in Frame as [_ Fa].
    rewrite forallb_forall in Fa.
    assert (Sk : skipn (List.length (cp_es p ++ cp_tables p) - List.length (gk_states (si_gc q)))
      (cp_es p ++ cp_tables p) = cp_tables p).
    { rewrite length_app, <- LT, Nat.add_sub, skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity. }
    rewrite Sk in Fa.
    assert (J : (j < List.length (gk_states (si_gc q)))%nat) by (rewrite <- LT; apply nth_error_Some; congruence).
    apply (Fa (j, e)). apply (nth_error_In _ j).
    apply nth_error_combine'; [rewrite nth_error_seq; destruct (Nat.ltb_spec j (List.length (gk_states (si_gc q)))); [reflexivity | lia] | exact Ee]. }
  destruct e as [i0 | i | g0 | a0 b0 | l0 b0 | c0 a0 b0 | l0 | n0 i0 a0 | a0 | a0 | a0 l0 r0 | | h0 t0 |
    l0 i0 b0 | lo hi i0 b0 | n0 s0 c0 b0 | a0 b0 | l0 n0 c0 | p0 es0 |];
    try (cbn [tab_ok] in TabOk; discriminate TabOk).
  - (* a global: an array slot *)
    assert (Src : next_source (List.length (cp_Gi p ++ cp_Gt p)) (gp_defs (gk_step (si_gc q))) (XGlob i)).
    { rewrite LG. rewrite Tables in Ee. rewrite Forall_forall in Sources.
      exact (Sources _ (nth_error_In _ _ Ee)). }
    cbn [cexp] in Ece. destruct (nth_error (cp_Gs p) i) as [[t k]|] eqn:Egi; [| discriminate].
    injection Ece as <- _ _.
    destruct (compiled_array_slot _ proved_lib_ins_arr_type _ _ _ _ _ _ _ _ _ _ Defs Src Egi)
      as [Bot | [elem Arr]]; [destruct Tty; congruence |].
    subst t. destruct Tty as [E | E]; [| discriminate E].
    left. split; [exact E |]. injection E as Eel. rewrite Eel in Egi. exists i, k. split; [exact Ee | exact Egi].
  - (* an insertion on the carried table's global *)
    destruct p0; cbn [tab_ok] in TabOk; try discriminate TabOk.
    repeat match type of TabOk with
    | context [match ?v with _ => _ end] => destruct v; cbn [tab_ok] in TabOk; try discriminate TabOk
    end.
    apply Nat.eqb_eq in TabOk. match type of TabOk with ?c = _ => subst c end.
    match type of Ee with nth_error _ _ = Some (XPrim (PInsRows _) [XGlob _; XGlob ?g]) => rename g into gI end.
    rewrite cexp_prim_gen in Ece by (intros a1 b1 [E0 _]; discriminate E0).
    cbn [cexps cexp] in Ece.
    destruct (nth_error (cp_Gs p) (List.length (gk_rels (si_gc q)) + j)) as [[tc0 kc]|] eqn:Ec0; [| discriminate].
    destruct (nth_error (cp_Gs p) gI) as [[tI kI]|] eqn:EgI; [| discriminate].
    cbn beta iota in Ece.
    destruct (cprim proved_lib_ins (PInsRows ts) [tc0; tI] ci) as [[[rt cp] c2]|] eqn:Ecp; [| discriminate].
    injection Ece as <- _ _.
    unfold cprim in Ecp. cbn [reads_tables andb] in Ecp. unfold cprim0 in Ecp.
    destruct (existsb (gty_eqb YBot) [tc0; tI]).
    { injection Ecp as <- _ _. destruct Tty; discriminate. }
    unfold lib_call in Ecp.
    destruct (pl_inst proved_lib_ins (PInsRows ts) [tc0; tI]) as [[rt0 f]|] eqn:Inst; [| discriminate].
    injection Ecp as <- _ _.
    destruct (ins_inst_inv _ _ _ _ Inst) as (ts' & tl & Eats & Tl & Ert & Ef).
    injection Eats as -> ->. subst rt0.
    destruct Tty as [E | E]; [discriminate E |].
    injection E as Ets. subst ts'. right. split; [reflexivity |].
    exists ts, gI, tl, kc, kI. rewrite Inputs.
    split; [rewrite Ee; reflexivity |].
    split; [rewrite Ec0; reflexivity |].
    split; [exact EgI |].
    split; [exact Tl |].
    change (tab_ty tys) with (YT (map ty_gty tys)). rewrite Inst, Ef. reflexivity.
Qed.

Timeout 300 Print Assumptions ins_inst_inv.
Timeout 300 Print Assumptions ins_tables_shape.
