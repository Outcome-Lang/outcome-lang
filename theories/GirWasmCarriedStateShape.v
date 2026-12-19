(** * The generator's next tables have array types

    The tabled suffix needs this fact independently of memory provenance.
    Every non-inserting next table names a [cg_head] definition, whose
    outer operation is [PArr]. A library without insertion instances can
    compile the other shape only at bottom, which the table-type check
    rejects. *)
From Stdlib Require Import List Bool Lia ZArith NArith.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirProof GirFrame
  GirInPlace GirCarried WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmCons GirWasmWrites GirWasmTick
  GirWasmCarried GirWasmCarriedStep GirWasmCarriedTail GirWasmCarriedKeepRun
  GirWasmCarriedProvedStep GirWasmCarriedStepObl GirWasmCarriedSuffixTab GirWasmCarriedStateful.
Import ListNotations.
Set Default Timeout 20.

Definition array_slot n (ds : list ge) i : Prop :=
  exists j a, i = (n + j)%nat /\ nth_error ds j = Some (XPrim PArr [a]).

Definition next_source n ds (e : ge) : Prop :=
  match e with
  | XGlob i => array_slot n ds i
  | XPrim (PInsRows _) _ => True
  | _ => False
  end.

Lemma array_slot_app : forall n ds more i,
  array_slot n ds i -> array_slot n (ds ++ more) i.
Proof.
  intros n ds more i (j & a & Ei & Ej). exists j, a. split; [exact Ei |].
  rewrite nth_error_app1; [exact Ej | apply nth_error_Some; congruence].
Qed.

Lemma next_source_app : forall n ds more e,
  next_source n ds e -> next_source n (ds ++ more) e.
Proof.
  intros n ds more e H. destruct e; try exact H.
  apply array_slot_app; exact H.
Qed.

Lemma cg_head_array : forall C rs h base e,
  cg_head C rs h base = Some e -> exists a, e = XPrim PArr [a].
Proof.
  intros C rs h base e H. unfold cg_head in H.
  destruct (tyof C h) as [ts|]; [| discriminate]. cbn [obind] in H.
  destruct (cg_merge (fun _ => C) ts (rules_of rs h) base) as [a|]; [| discriminate].
  injection H as <-. eauto.
Qed.

Lemma cgh_next_b_sources : forall use_ins C rs hs n s acc s' nexts,
  gs_ng s = (n + List.length (gs_defs s))%nat ->
  Forall (fun x => next_source n (gs_defs s) (fst x)) acc ->
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  gs_ng s' = (n + List.length (gs_defs s'))%nat /\
  Forall (fun x => next_source n (gs_defs s') (fst x)) nexts.
Proof.
  intros use_ins C rs hs. induction hs as [|[h [c i]] hs IH]; intros n s acc s' nexts Ng Acc Run.
  - cbn [cgh_next_b] in Run. injection Run as <- <-. auto.
  - cbn [cgh_next_b] in Run. destruct (tyof C h) as [ts|]; [| discriminate].
    cbn [obind] in Run. destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)).
    + destruct (cg_merge (fun _ => C) ts
        (filter (fun r => negb (copy_n (List.length ts) r)) (rules_of rs h)) XNil)
        as [a|]; [| discriminate]. cbn [obind] in Run.
      eapply IH; [| | exact Run].
      * cbn [add_def gs_ng gs_defs]. rewrite length_app. cbn. lia.
      * apply Forall_app. split.
        -- eapply Forall_impl; [| exact Acc]. intros x Hx. apply next_source_app; exact Hx.
        -- constructor; [exact I | constructor].
    + destruct (cg_head C rs h XNil) as [d|] eqn:Hd; [| discriminate].
      cbn [obind] in Run. destruct (cg_head_array _ _ _ _ _ Hd) as [a ->].
      eapply IH; [| | exact Run].
      * cbn [add_def gs_ng gs_defs]. rewrite length_app. cbn. lia.
      * apply Forall_app. split.
        -- eapply Forall_impl; [| exact Acc]. intros x Hx. apply next_source_app; exact Hx.
        -- constructor; [| constructor]. cbn [fst next_source gs_defs add_def].
           exists (List.length (gs_defs s)), a. split; [exact Ng |].
           rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma cgh_next_sources : forall C rs hs n s acc s' nexts,
  gs_ng s = (n + List.length (gs_defs s))%nat ->
  Forall (fun x => next_source n (gs_defs s) (fst x)) acc ->
  cgh_next C rs hs s acc = Some (s', nexts) ->
  gs_ng s' = (n + List.length (gs_defs s'))%nat /\
  Forall (fun x => next_source n (gs_defs s') (fst x)) nexts.
Proof. exact (cgh_next_b_sources true). Qed.

Lemma genh_b_next_sources : forall use_ins fuel p g, genh_b use_ins fuel p = Some g ->
  exists before tables,
    gp_main (gk_step g) = XTup (before ++ tables) /\
    List.length tables = List.length (gk_states g) /\
    Forall (next_source (List.length (gk_rels g) + List.length (gk_states g))
      (gp_defs (gk_step g))) tables.
Proof.
  intros use_ins fuel p g H. unfold genh_b in H.
  destruct (negb (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel)) eqn:Ok;
    [discriminate |].
  assert (Fuel : (0 < fuel)%nat).
  { apply negb_false_iff in Ok. apply andb_true_iff in Ok as [_ Ok]. apply Nat.ltb_lt; exact Ok. }
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r))
    (rsort (map rname (decls p))))) as [tys|]; [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some (map (lookup tys) ?st)] =>
    set (states := st) in *; destruct (all_some (map (lookup tys) states)) as [stys|]; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some (map (lookup ?ridx) states)] =>
    destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Esins; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_strata ?f ?s0 ?ss] =>
    destruct (cg_strata f s0 ss) as [s1|] eqn:Estr; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cgh_next_b ?u ?C ?rs ?hs s1 []] =>
    destruct (cgh_next_b u C rs hs s1 []) as [[s2 nexts]|] eqn:Enext; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some ?outl] =>
    destruct (all_some outl) as [outt|]; [| discriminate] end.
  cbn [obind] in H. injection H as <-. cbn [gk_step gp_main gk_rels gk_states gp_defs].
  destruct (cg_strata_ok _ _ _ _ Fuel Estr) as (ds & Ds & Ns & _).
  assert (Ns1 : gs_ng s1 =
    (List.length (rsort (map rname (decls p))) + List.length states + List.length (gs_defs s1))%nat).
  { rewrite Ns, Ds. cbn [gs_ng gs_defs]. rewrite length_app, length_map, length_combine, length_seq.
    rewrite Nat.min_id. lia. }
  destruct (cgh_next_b_sources _ _ _ _ _ _ _ _ _ Ns1 (Forall_nil _) Enext) as [_ Src].
  destruct (cgh_next_b_tail _ _ _ _ _ _ _ _ (Forall_nil _) Enext) as [_ Len].
  exists ((map (fun tt => dec_table (fst tt) (snd tt)) outt ++
    map (fun x => fst (snd x)) nexts) ++ map (fun x => snd (snd x)) nexts), (map fst nexts).
  split; [repeat rewrite app_assoc; reflexivity |].
  split.
  - rewrite length_map. cbn [List.length Nat.add] in Len.
    rewrite !length_combine, length_seq in Len.
    pose proof (all_some_length' _ _ _ Esins) as Lsins.
    rewrite Lsins, !Nat.min_id in Len. exact Len.
  - rewrite Forall_map. exact Src.
Qed.

Lemma genh_next_sources : forall fuel p g, genh fuel p = Some g ->
  exists before tables,
    gp_main (gk_step g) = XTup (before ++ tables) /\
    List.length tables = List.length (gk_states g) /\
    Forall (next_source (List.length (gk_rels g) + List.length (gk_states g))
      (gp_defs (gk_step g))) tables.
Proof. exact (genh_b_next_sources true). Qed.

Timeout 300 Print Assumptions genh_next_sources.

Lemma cdefs_prefix : forall L db ds Gs c Gs' code c',
  cdefs L db Gs ds c = Some (Gs', code, c') -> exists more, Gs' = Gs ++ more.
Proof.
  intros L db ds. induction ds as [|d ds IH]; intros Gs c Gs' code c' H.
  - cbn [cdefs] in H. injection H as <- <- <-. exists []; rewrite app_nil_r; reflexivity.
  - cbn [cdefs] in H.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|]; [| discriminate].
    destruct (fresh t c1) as [k c2].
    destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E; [| discriminate].
    injection H as <- <- <-. destruct (IH _ _ _ _ _ E) as [more ->].
    exists ((t, k) :: more). rewrite <- app_assoc. reflexivity.
Qed.

Lemma cdefs_nth_type : forall L db ds Gs c Gs' code c' j d,
  cdefs L db Gs ds c = Some (Gs', code, c') -> nth_error ds j = Some d ->
  exists Gx ci t ce c1 k,
    cexp L db (Gs ++ Gx) [] d ci = Some (t, ce, c1) /\
    nth_error Gs' (List.length Gs + j) = Some (t, k).
Proof.
  intros L db ds. induction ds as [|d0 ds IH]; intros Gs c Gs' code c' j d H Ej;
    [destruct j; discriminate |].
  cbn [cdefs] in H.
  destruct (cexp L db Gs [] d0 c) as [[[t cd] c1]|] eqn:E0; [| discriminate].
  destruct (fresh t c1) as [k c2].
  destruct (cdefs L db (Gs ++ [(t, k)]) ds c2) as [[[G2 codes] c3]|] eqn:E2; [| discriminate].
  injection H as <- <- <-.
  destruct j as [|j]; cbn [nth_error] in Ej.
  - injection Ej as <-. exists [], c, t, cd, c1, k. split; [rewrite app_nil_r; exact E0 |].
    destruct (cdefs_prefix _ _ _ _ _ _ _ _ E2) as [more ->].
    rewrite <- app_assoc, Nat.add_0_r, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - destruct (IH _ _ _ _ _ _ _ E2 Ej) as (Gx & ci & rt & ce & cx & kk & Ec & Et).
    exists ([(t, k)] ++ Gx), ci, rt, ce, cx, kk. split; [rewrite app_assoc; exact Ec |].
    rewrite length_app in Et. cbn [List.length] in Et.
    replace (List.length Gs + S j)%nat with (List.length Gs + 1 + j)%nat by lia. exact Et.
Qed.

Definition array_or_bot (t : gty) := t = YBot \/ exists te, t = YA te.

Lemma cexp_arr_type : forall L,
  (forall ats rt f, pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te) ->
  forall db Gs Rs es c rt code c',
  cexp L db Gs Rs (XPrim PArr es) c = Some (rt, code, c') -> array_or_bot rt.
Proof.
  intros L Inst db Gs Rs es c rt code c' H.
  rewrite cexp_prim_gen in H by (intros a b [E _]; discriminate E).
  destruct (cexps L db Gs Rs es c) as [[[ats codes] c1]|]; [| discriminate].
  cbn beta iota in H.
  destruct (cprim L PArr ats c1) as [[[ty cp] c2]|] eqn:Ec; [| discriminate].
  injection H as <- <- <-.
  unfold cprim in Ec. cbn [reads_tables andb] in Ec. unfold cprim0 in Ec.
  destruct (existsb (gty_eqb YBot) ats).
  - injection Ec as <- <- <-. left; reflexivity.
  - unfold lib_call in Ec.
    destruct (pl_inst L PArr ats) as [[t f]|] eqn:Ef; [| discriminate].
    injection Ec as <- <- <-. right. exact (Inst _ _ _ Ef).
Qed.

Lemma compiled_array_slot : forall L,
  (forall ats rt f, pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te) ->
  forall db ds Gs c Gs' code c' g t k,
  cdefs L db Gs ds c = Some (Gs', code, c') ->
  array_slot (List.length Gs) ds g -> nth_error Gs' g = Some (t, k) -> array_or_bot t.
Proof.
  intros L Inst db ds Gs c Gs' code c' g t k Defs (j & a & -> & Ej) Eg.
  destruct (cdefs_nth_type _ _ _ _ _ _ _ _ _ _ Defs Ej)
    as (Gx & ci & ty & ce & cx & kk & Ec & Et).
  rewrite Eg in Et. injection Et as <- <-. eapply cexp_arr_type; eauto.
Qed.

Lemma equal_app_suffix : forall (A : Type) (a b c d : list A),
  a ++ b = c ++ d -> List.length b = List.length d -> b = d.
Proof.
  intros A a b c d E Len.
  assert (Front : List.length a = List.length c) by (apply (f_equal (@List.length A)) in E; rewrite !length_app in E; lia).
  apply (f_equal (skipn (List.length a))) in E.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l in E.
  rewrite Front, skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l in E. exact E.
Qed.

Lemma cexps_nth_type : forall L db Gs Rs es c ts codes cx j ty,
  cexps L db Gs Rs es c = Some (ts, codes, cx) -> nth_error ts j = Some ty ->
  exists e ci code c1, nth_error es j = Some e /\
    cexp L db Gs Rs e ci = Some (ty, code, c1).
Proof.
  intros L db Gs Rs es. induction es as [|e es IH]; intros c ts codes cx j ty H Et.
  - rewrite cexps_nil in H. injection H as <- <- <-. destruct j; discriminate.
  - rewrite cexps_cons in H.
    destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:Ec; [| discriminate].
    destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] cx']|] eqn:Es; [| discriminate].
    injection H as <- <- <-. destruct j as [|j]; cbn [nth_error] in Et.
    + injection Et as <-. exists e, c, code, c1. auto.
    + destruct (IH _ _ _ _ _ _ Es Et) as (e' & ci & cd & c' & Ee & Ece).
      exists e', ci, cd, c'. auto.
Qed.

Theorem proved_st_tables_arrays_b : forall use_ins q p,
  step_pre_b use_ins WasmLib.proved_lib_st q -> plan_static WasmLib.proved_lib_st q p ->
  forallb isYA (cp_tgs p) = true.
Proof.
  intros use_ins q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct Cinv as (hp0 & g10 & tail & _ & _ & _ & _ & LenRows & _).
  destruct Rep as [LenStates _]. rewrite length_map in LenStates.
  assert (StateNames : gk_states (si_gc q) = states_of (si_prog q)).
  { unfold genh_checked_b in Gen.
    destruct (genh_b use_ins (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Gen as <-.
    exact (proj2 (proj2 (genh_b_rels _ _ _ _ Eg))). }
  assert (States : List.length (gk_states (si_gc q)) = List.length (si_sts q)).
  { rewrite StateNames. lia. }
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  unfold genh_checked_b in Gen.
  destruct (genh_b use_ins (si_fuel q) (si_prog q)) as [g|] eqn:Eg; [| discriminate].
  match type of Gen with (if ?b then _ else _) = _ => destruct b; [| discriminate] end.
  injection Gen as Eqg. subst g.
  destruct (genh_b_next_sources _ _ _ _ Eg) as (before & tables & MainSrc & LenTables & Sources).
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  assert (Tables : cp_tables p = tables).
  { rewrite MainSrc in Main. injection Main as Main.
    symmetry. eapply equal_app_suffix; [exact Main |].
    rewrite LenTables, States, <- Ltc.
    exact (cexps_length _ _ _ _ _ _ _ _ _ Ec). }
  assert (LG : List.length (cp_Gi p ++ cp_Gt p) =
    (List.length (gk_rels (si_gc q)) + List.length (gk_states (si_gc q)))%nat).
  { destruct (in_globals_static _ _ _ _ _ _ Input) as [_ [Li _]].
    destruct (tab_globals_static _ _ _ _ _ _ Tabs) as [_ [Lt _]].
    rewrite length_app, Li, Lt, Inputs, States. reflexivity. }
  destruct (plan_tables_checked _ _ _ Static) as [Checked _].
  rewrite Tg. apply forallb_forall. intros ty Hty.
  apply In_nth_error in Hty as [j Ej].
  assert (J : (j < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
  destruct (nth_error (si_sts q) j) as [tys|] eqn:Etys; [| apply nth_error_None in Etys; lia].
  assert (Tty : ty = YA (tab_ty tys) \/ ty = YRef (tab_ty tys)).
  { eapply tab_type_ok_nth; [exact Checked | rewrite Tg; exact Ltc | rewrite Tg; exact Ej | exact Etys]. }
  destruct (cexps_nth_type _ _ _ _ _ _ _ _ _ _ _ Ec Ej) as (e & ci & ce & cx' & Ee & Ece).
  assert (Src : next_source (List.length (cp_Gi p ++ cp_Gt p)) (gp_defs (gk_step (si_gc q))) e).
  { rewrite LG. rewrite Tables in Ee. rewrite Forall_forall in Sources.
    exact (Sources _ (nth_error_In _ _ Ee)). }
  destruct Tty as [-> | ->]; [reflexivity |]. exfalso.
  destruct e as [i0 | i | g0 | a0 b0 | l0 b0 | c0 a0 b0 | l0 | n0 i0 a0 | a0 | a0 | a0 l0 r0 | | h0 t0 |
    l0 i0 b0 | lo hi i0 b0 | n0 s0 c0 b0 | a0 b0 | l0 n0 c0 | p0 es0 |];
    try (cbn [next_source] in Src; contradiction).
  - cbn [cexp] in Ece. destruct (nth_error (cp_Gs p) i) as [[t k]|] eqn:Egi; [| discriminate].
    assert (Et : t = YRef (tab_ty tys)) by congruence. subst t.
    destruct (compiled_array_slot _ proved_lib_st_arr_type _ _ _ _ _ _ _ _ _ _ Defs Src Egi)
      as [Bot | [elem Arr]]; discriminate.
  - destruct p0; try (cbn [next_source] in Src; contradiction).
    pose proof (cexp_ins_bot _ _ _ _ _ _ _ _ _ _ proved_lib_st_no_insertion Ece) as Bot. discriminate.
Qed.

Theorem proved_st_tables_arrays : forall q p,
  step_pre WasmLib.proved_lib_st q -> plan_static WasmLib.proved_lib_st q p ->
  forallb isYA (cp_tgs p) = true.
Proof. exact (proved_st_tables_arrays_b true). Qed.

Timeout 300 Print Assumptions proved_st_tables_arrays_b.
Timeout 300 Print Assumptions proved_st_tables_arrays.

(** This intermediate assembly takes prefix provenance as an explicit
    argument. GirWasmCarriedStateOutputs supplies it in the final theorem. *)
Definition step_gst_sound_st_from_provenance_b (use_ins : bool) :=
  step_gst_sound_st_from_prefix_b use_ins (proved_st_tables_arrays_b use_ins).

Definition step_gst_sound_st_from_provenance :=
  step_gst_sound_st_from_provenance_b true.

Timeout 300 Print Assumptions step_gst_sound_st_from_provenance.
