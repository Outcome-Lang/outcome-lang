(** * The skip path's fused step and load (#257, [OL_WASM_FUSE=1])

    The backend [wasm-skip-fused] compiles, as the skip path's step,
    [GirFuseLines.fuse_lines true ni] of [GirSkipWTagged.genwx_checked]'s
    step ([ni] its inputs: the relations, then the carried tables); the load
    and the dump are genwx's. [GirFuseLines.fuse_lines_ok] says that when
    the fused program returns, genwx's returns the same value; so the fused
    step meets the step theorem's requirements once its code is in the
    fragment the generic theorems take. Those shape facts are not proved
    of the pass: the generator [genwxf_checked] checks them ([fshape_ok]:
    every step definition and the main [okA] and [no_ins], the main a tuple
    ending in one global per carried table, and each of those globals a
    slot of genw's kinds, [GirWasmSkipWTables.tab_slot]) and refuses the
    fused code otherwise.

    - [step_pre_wf]: [GirWasmCarriedStep.step_pre_by] at [genwxf_checked].
    - [step_generated_plan_wf], [plan_ni_wf], [step_tables_arrays_wf]: what
      [GirWasmCarriedStepV.step_sound_v] and
      [GirWasmCarriedSuffixView.step_suffix_save_view_fr] take of the
      generator, from the checks.
    - [fuse_gc_tick]: the fused step's tick is genwx's
      ([GirFuseLines.fuse_lines_ok]); with
      [GirSkipWTagged.genwx_tagged_tick_spec], the GIR side.
    - [wasm_compile_wf], [wasm_step_sound_wf]: [GirWasmEndToEndW]'s
      statements for the fused module, with the same one open obligation,
      [step_prefix_tables_wf] ([GirWasmEndToEndW]'s [step_prefix_tables_w]
      at [step_pre_wf]: the fused prefix's provenance), a Section
      hypothesis and so an explicit argument after the Section.
    - [load_genwf_ready], [wasm_load_sound_wf] (closed): the fused module's
      load is genwx's load ([GirWasmSkipWLoad.load_genw_ready]'s proof for a
      generator whose code has genwx's load, dump and carried tables).
    - [wasm_run_sound_wf], [wasm_load_run_sound_wf]: any number of ticks,
      as [GirWasmEndToEndWLoad] has them, with the same hypothesis. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex GirSkipWTagged
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmLibFoot GirWasmFootAll GirWasmFootUnion GirWasmCarried GirWasmCarriedHdr
  GirWasmCarriedImg GirWasmCarriedLoad GirWasmCarriedOwn GirWasmCarriedFoot
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmTick GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot
  GirProof GirWasmCarriedLoadObl
  GirWasmLibCongr GirWasmNoIns GirWasmCarriedLoadClose GirWasmSkipWShape GirWasmCarriedLoadX
  GirWasmCarriedStepObl GirWasmCarriedSuffixTab GirWasmCarriedStateful GirWasmCarriedHost
  WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmCarriedSuffixView
  GirWasmSkipWStep GirWasmSkipWTables GirWasmCarriedTail GirWasmCarriedStateShape GirWasmCarriedProvedStep
  GirWasmEndToEndW GirWasmSkipWLoad GirWasmEndToEndWLoad GirWasmCarriedKeepRun GirWasmWrites GirWasmCarriedProvedStep
  GirFuse GirFuseGroup GirFuseView GirFuseRespProg GirFuseFold GirFuseTab GirFuseLines.
From OC Require GirFacts.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The fused generator *)

(** The step program's inputs: one per relation, then one per carried table. *)
Definition fuse_ni (g : gcodec) : nat := (List.length (gk_rels g) + List.length (gk_states g))%nat.

(** [g] with its step fused, as [girwasm.ml]'s [fuse] does for
    [OL_WASM_FUSE=1] (on a step program, [fuse_lines true]). *)
Definition fuse_gc (g : gcodec) : gcodec :=
  mk_gcodec (fuse_lines true (fuse_ni g) (gk_step g)) (gk_load g) (gk_dump g) (gk_rels g) (gk_outs g) (gk_states g).

(** *** The checks *)

Definition view_of (e : ge) : option nat :=
  match e with XIf (XConst (GB true)) (XGlob c) (XPrim PArr [XNil]) => Some c | _ => None end.

Lemma view_of_ok : forall e c, view_of e = Some c -> e = GirSkipW.view c.
Proof.
  intros e c H. unfold view_of in H.
  repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H
  end.
  injection H as <-. reflexivity.
Qed.

Definition arr_of (e : ge) : option ge := match e with XPrim PArr [a] => Some a | _ => None end.

Lemma arr_of_ok : forall e a, arr_of e = Some a -> e = XPrim PArr [a].
Proof.
  intros e a H. unfold arr_of in H.
  repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H
  end.
  injection H as <-. reflexivity.
Qed.

Definition proj_of (e : ge) : option (nat * nat * nat) :=
  match e with XProj n i (XGlob g) => Some (n, i, g) | _ => None end.

Lemma proj_of_ok : forall e n i g, proj_of e = Some (n, i, g) -> e = XProj n i (XGlob g).
Proof.
  intros e n i g H. unfold proj_of in H.
  repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H
  end.
  injection H as <- <- <-. reflexivity.
Qed.

Definition iftup_of (e : ge) : option (ge * ge * list ge) :=
  match e with XIf e0 a (XTup es) => Some (e0, a, es) | _ => None end.

Lemma iftup_of_ok : forall e e0 a es, iftup_of e = Some (e0, a, es) -> e = XIf e0 a (XTup es).
Proof.
  intros e e0 a es H. unfold iftup_of in H.
  repeat match type of H with
  | match ?x with _ => _ end = _ => destruct x; try discriminate H
  end.
  injection H as <- <- <-. reflexivity.
Qed.

Definition glob_of (e : ge) : option nat := match e with XGlob g => Some g | _ => None end.

Lemma glob_of_ok : forall e g, glob_of e = Some g -> e = XGlob g.
Proof. intros [] g H; try discriminate H. injection H as <-. reflexivity. Qed.

Definition view_slot_b (B : nat) (ds : list ge) (c : nat) : bool :=
  (B <=? c)%nat && match nth_error ds (c - B) with
                   | Some e => match view_of e with Some _ => true | None => false end
                   | None => false
                   end.

Lemma view_slot_b_ok : forall B ds c, view_slot_b B ds c = true -> view_slot B ds c.
Proof.
  intros B ds c H. unfold view_slot_b in H. apply andb_true_iff in H as [Le H]. apply Nat.leb_le in Le.
  destruct (nth_error ds (c - B)) as [e|] eqn:E; [| discriminate].
  destruct (view_of e) as [i|] eqn:V; [| discriminate].
  exists (c - B)%nat, i. split; [lia |]. rewrite E, (view_of_ok _ _ V). reflexivity.
Qed.

Definition array_slot_b (B : nat) (ds : list ge) (g : nat) : bool :=
  (B <=? g)%nat && match nth_error ds (g - B) with
                   | Some e => match arr_of e with Some _ => true | None => false end
                   | None => false
                   end.

Lemma array_slot_b_ok : forall B ds g, array_slot_b B ds g = true -> array_slot B ds g.
Proof.
  intros B ds g H. unfold array_slot_b in H. apply andb_true_iff in H as [Le H]. apply Nat.leb_le in Le.
  destruct (nth_error ds (g - B)) as [e|] eqn:E; [| discriminate].
  destruct (arr_of e) as [a|] eqn:V; [| discriminate].
  exists (g - B)%nat, a. split; [lia |]. rewrite E, (arr_of_ok _ _ V). reflexivity.
Qed.

Definition proj_slot_b (B : nat) (ds : list ge) (g : nat) : bool :=
  (B <=? g)%nat &&
  match nth_error ds (g - B) with
  | Some e =>
      match proj_of e with
      | Some (n, i, gb) =>
          (B <=? gb)%nat &&
          match nth_error ds (gb - B) with
          | Some e' =>
              match iftup_of e' with
              | Some (_, _, es) =>
                  match nth_error es i with
                  | Some x => match glob_of x with Some c => view_slot_b B ds c | None => false end
                  | None => false
                  end
              | None => false
              end
          | None => false
          end
      | None => false
      end
  | None => false
  end.

Lemma proj_slot_b_ok : forall B ds g, proj_slot_b B ds g = true -> proj_slot B ds g.
Proof.
  intros B ds g H. unfold proj_slot_b in H. apply andb_true_iff in H as [Le H]. apply Nat.leb_le in Le.
  destruct (nth_error ds (g - B)) as [e|] eqn:E; [| discriminate].
  destruct (proj_of e) as [[[n i] gb]|] eqn:P; [| discriminate].
  apply andb_true_iff in H as [Leb H]. apply Nat.leb_le in Leb.
  destruct (nth_error ds (gb - B)) as [e'|] eqn:E'; [| discriminate].
  destruct (iftup_of e') as [[[e0 a] es]|] eqn:T; [| discriminate].
  destruct (nth_error es i) as [x|] eqn:Ex; [| discriminate].
  destruct (glob_of x) as [c|] eqn:Gx; [| discriminate].
  exists (g - B)%nat, n, i, (gb - B)%nat, e0, a, es, c.
  split; [lia |]. split.
  { rewrite E, (proj_of_ok _ _ _ _ P). replace (B + (gb - B))%nat with gb by lia. reflexivity. }
  split; [rewrite E', (iftup_of_ok _ _ _ _ T); reflexivity |].
  split; [rewrite Ex, (glob_of_ok _ _ Gx); reflexivity |].
  exact (view_slot_b_ok _ _ _ H).
Qed.

Definition tab_slot_b (B : nat) (ds : list ge) (g : nat) : bool := array_slot_b B ds g || proj_slot_b B ds g.

Lemma tab_slot_b_ok : forall B ds g, tab_slot_b B ds g = true -> tab_slot B ds g.
Proof.
  intros B ds g H. unfold tab_slot_b in H. apply orb_true_iff in H as [H | H].
  - left. exact (array_slot_b_ok _ _ _ H).
  - right. exact (proj_slot_b_ok _ _ _ H).
Qed.

(** A main [XTup (es ++ map XGlob gl)] with [n] globals at its end. *)
Definition main_split (m : ge) (n : nat) : option (list ge * list nat) :=
  match m with
  | XTup l =>
      if (n <=? List.length l)%nat then
        match all_some (map glob_of (skipn (List.length l - n) l)) with
        | Some gl => Some (firstn (List.length l - n) l, gl)
        | None => None
        end
      else None
  | _ => None
  end.

Lemma all_some_globs : forall l gl, all_some (map glob_of l) = Some gl -> l = map XGlob gl.
Proof.
  induction l as [|e l IH]; intros gl H; cbn [map all_some] in H.
  - injection H as <-. reflexivity.
  - destruct (glob_of e) as [g|] eqn:Ee; [| discriminate].
    destruct (all_some (map glob_of l)) as [gs|] eqn:El; [| discriminate].
    injection H as <-. cbn [map]. rewrite (glob_of_ok _ _ Ee), (IH gs eq_refl). reflexivity.
Qed.

Lemma main_split_ok : forall m n es gl, main_split m n = Some (es, gl) ->
  m = XTup (es ++ map XGlob gl) /\ List.length gl = n.
Proof.
  intros m n xs ys H. unfold main_split in H.
  destruct m; try discriminate H. rename es into l.
  destruct (n <=? List.length l)%nat eqn:Le; [| discriminate]. apply Nat.leb_le in Le.
  destruct (all_some (map glob_of (skipn (List.length l - n) l))) as [gs|] eqn:A; [| discriminate].
  injection H as <- <-.
  pose proof (all_some_globs _ _ A) as Eg.
  split.
  - rewrite <- Eg, firstn_skipn. reflexivity.
  - assert (L : List.length (map XGlob gs) = n) by (rewrite <- Eg, length_skipn; lia).
    rewrite length_map in L. exact L.
Qed.

(** The shape facts the generic step theorems take, checked. *)
Definition fshape_ok (g : gcodec) : bool :=
  forallb okN (gp_defs (gk_step g)) && okN (gp_main (gk_step g)) &&
  match main_split (gp_main (gk_step g)) (List.length (gk_states g)) with
  | Some (_, gl) => forallb (tab_slot_b (fuse_ni g) (gp_defs (gk_step g))) gl
  | None => false
  end.

Lemma fshape_facts : forall g, fshape_ok g = true ->
  forallb okA (gp_defs (gk_step g)) = true /\ forallb no_ins (gp_defs (gk_step g)) = true /\
  okA (gp_main (gk_step g)) = true /\ no_ins (gp_main (gk_step g)) = true /\
  exists es gl, gp_main (gk_step g) = XTup (es ++ map XGlob gl) /\
    List.length gl = List.length (gk_states g) /\
    Forall (tab_slot (List.length (gk_rels g) + List.length (gk_states g)) (gp_defs (gk_step g))) gl.
Proof.
  intros g H. unfold fshape_ok in H.
  apply andb_true_iff in H as [H S]. apply andb_true_iff in H as [D M].
  destruct (forallb_okN_and _ D) as [DA DN]. destruct (okN_and _ M) as [MA MN].
  split; [exact DA |]. split; [exact DN |]. split; [exact MA |]. split; [exact MN |].
  destruct (main_split (gp_main (gk_step g)) (List.length (gk_states g))) as [[es gl]|] eqn:E; [| discriminate].
  destruct (main_split_ok _ _ _ _ E) as [Em Lg].
  exists es, gl. split; [exact Em |]. split; [exact Lg |].
  apply Forall_forall. intros x Hx. apply tab_slot_b_ok.
  exact (proj1 (forallb_forall _ _) S x Hx).
Qed.

(** genwx's code with its step fused, when the fused step passes the checks. *)
Definition genwxf_checked (fuel : nat) (p : prog) : option gcodec :=
  match genwx_checked fuel p with
  | Some g => if fshape_ok (fuse_gc g) then Some (fuse_gc g) else None
  | None => None
  end.

Lemma genwxf_inv : forall fuel p g', genwxf_checked fuel p = Some g' ->
  exists g, genwx_checked fuel p = Some g /\ g' = fuse_gc g /\ fshape_ok g' = true.
Proof.
  intros fuel p g' H. unfold genwxf_checked in H.
  destruct (genwx_checked fuel p) as [g|]; [| discriminate].
  destruct (fshape_ok (fuse_gc g)) eqn:Ok; [| discriminate].
  injection H as <-. exists g. auto.
Qed.

(** ** The fused step's tick is genwx's *)

Lemma fuse_gc_tick : forall g rows ins r, List.length rows = List.length (gk_states g) ->
  genc_tick (fuse_gc g) (tagged rows) ins = Some r -> genc_tick g (tagged rows) ins = Some r.
Proof.
  intros g rows ins r L H. unfold genc_tick, ir_step, ir_step_ref in *.
  unfold fuse_gc in H. cbn [gk_step gk_rels gk_outs gk_states] in H.
  destruct (run_prog (fuse_lines true (fuse_ni g) (gk_step g))
    (map raw_rows (split_rels (gk_rels g) (norm ins)) ++ tagged rows)) as [v|] eqn:E; [| discriminate].
  assert (Len : fuse_ni g = List.length (map raw_rows (split_rels (gk_rels g) (norm ins)) ++ tagged rows)).
  { unfold fuse_ni. rewrite length_app, length_map, length_split_rels, length_tagged, L. reflexivity. }
  rewrite Len in E. rewrite (fuse_lines_ok _ _ _ _ E). exact H.
Qed.

(** ** The fused step in the carried step's plan *)

Definition step_pre_wf L q : Prop := step_pre_by genwxf_checked crepwr L q.

Lemma pre_wf_gen : forall L q, step_pre_wf L q ->
  exists g, genwx_checked (si_fuel q) (si_prog q) = Some g /\ si_gc q = fuse_gc g /\ fshape_ok (si_gc q) = true.
Proof. intros L q Pre. exact (genwxf_inv _ _ _ (proj1 Pre)). Qed.

(** The carried rows, as many as genwx's carried tables. *)
Lemma crepwr_length : forall fuel p g rows s, genwx_checked fuel p = Some g ->
  crepwr fuel p (map GA rows) s -> List.length rows = List.length (gk_states g).
Proof.
  intros fuel p g rows s Gen Rep.
  apply genwx_genw in Gen. rewrite (genw_states_length _ _ _ Gen).
  destruct Rep as [Rep _]. unfold crepw in Rep. cbv zeta in Rep. destruct Rep as [Lt _].
  rewrite length_map in Lt. exact Lt.
Qed.

Lemma pre_wf_states_length : forall L q, step_pre_wf L q ->
  List.length (gk_states (si_gc q)) = List.length (si_sts q).
Proof.
  intros L q Pre.
  pose proof Pre as (Gen & _ & _ & [Owned _] & _ & _ & _ & _ & _ & state & inputs & Rep & _).
  destruct (genwxf_inv _ _ _ Gen) as (g & Gw & Eg & _).
  rewrite Eg. change (gk_states (fuse_gc g)) with (gk_states g).
  rewrite <- (crepwr_length _ _ _ _ _ Gw Rep).
  destruct (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tabs).
  lia.
Qed.

Lemma plan_ni_wf : forall L q p, step_pre_wf L q -> plan_static L q p -> plan_ni q p.
Proof.
  intros L q p Pre Static.
  destruct (pre_wf_gen L q Pre) as (g & _ & _ & Ok).
  destruct (fshape_facts _ Ok) as (_ & DefsN & _ & MainN & _).
  pose proof Static as (_ & _ & _ & _ & Main & _).
  rewrite Main in MainN. cbn [no_ins] in MainN. rewrite forallb_app in MainN.
  apply andb_true_iff in MainN as [EsN _]. split; assumption.
Qed.

Section Plan.
Variable L : prim_lib.
Hypothesis library_values : lib_ok_ni alloc L.

Theorem step_generated_plan_wf : forall q, step_pre_wf L q ->
  exists p, plan_static L q p /\ exists gl, cp_tables p = map XGlob gl.
Proof.
  intros q Pre.
  destruct (pre_wf_gen L q Pre) as (g & Gw & Eg & Ok). apply genwx_genw in Gw.
  destruct (fshape_facts _ Ok) as (DefsA & DefsN & MainA & MainN & es & gl & Main & Lgl & _).
  destruct (genw_okA_no_ins _ _ _ Gw)
    as (_ & _ & LoadD & LoadM & DumpD & DumpM & _ & _ & LoadN & DumpN).
  assert (LoadD' : forallb okA (gp_defs (gk_load (si_gc q))) = true) by (rewrite Eg; exact LoadD).
  assert (LoadM' : okA (gp_main (gk_load (si_gc q))) = true) by (rewrite Eg; exact LoadM).
  assert (DumpD' : forallb okA (gp_defs (gk_dump (si_gc q))) = true) by (rewrite Eg; exact DumpD).
  assert (DumpM' : okA (gp_main (gk_dump (si_gc q))) = true) by (rewrite Eg; exact DumpM).
  assert (LoadN' : prog_no_ins (gk_load (si_gc q)) = true) by (rewrite Eg; exact LoadN).
  assert (DumpN' : prog_no_ins (gk_dump (si_gc q)) = true) by (rewrite Eg; exact DumpN).
  rewrite Main in MainA, MainN. cbn [okA] in MainA. cbn [no_ins] in MainN.
  rewrite forallb_app in MainA, MainN.
  apply andb_true_iff in MainA as [EsA _]. apply andb_true_iff in MainN as [EsN _].
  assert (Tail : Forall carried_tail_expr (map XGlob gl)).
  { apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [y [<- _]]. exact I. }
  assert (Lt : List.length (map XGlob gl) = List.length (si_sts q)).
  { rewrite length_map, Lgl. exact (pre_wf_states_length L q Pre). }
  destruct (step_generated_plan_of L library_values q es (map XGlob gl) Pre Main Tail Lt
    DefsA EsA LoadD' LoadM' DumpD' DumpM' DefsN EsN LoadN' DumpN') as (p & Static & _ & Et).
  exists p. split; [exact Static | exists gl; exact Et].
Qed.

Corollary step_plan_wf : forall q, step_pre_wf L q -> exists p, plan_static L q p.
Proof. intros q Pre. destruct (step_generated_plan_wf q Pre) as (p & Static & _). exists p. exact Static. Qed.

End Plan.

(** The fused step's next tables compile to arrays: [step_tables_arrays_w]'s
    argument, with the slots from the check. *)
Theorem step_tables_arrays_wf : forall L, (forall ats rt f, pl_inst L PArr ats = Some (rt, f) -> exists te, rt = YA te) ->
  forall q p, step_pre_wf L q -> plan_static L q p -> forallb isYA (cp_tgs p) = true.
Proof.
  intros L Arr q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [[Cinv _] _] & _ & Enc & _ & _ & _ & state & inputs & Rep & Facts).
  destruct (genwxf_inv _ _ _ Gen) as (g & _ & _ & Ok).
  pose proof (pre_wf_states_length L q Pre) as States.
  assert (Inputs : List.length (si_ins q) = List.length (gk_rels (si_gc q))).
  { rewrite (encode_rels_length _ _ _ _ Enc), Facts, length_split_rels. reflexivity. }
  destruct (fshape_facts _ Ok) as (_ & _ & _ & _ & es & gl & MainG & Lgl & Slots).
  pose proof Static as (_ & _ & _ & _ & Main & Tail & Tabs & _ & _ & _ & _ & _ & Defs & _ & _ & _ & _ & _ & _ & Code & _).
  pose proof Code as (_ & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tg & _ & Ltc & _).
  assert (Tables : cp_tables p = map XGlob gl).
  { rewrite MainG in Main. injection Main as Main.
    symmetry. eapply equal_app_suffix; [exact Main |].
    rewrite length_map, Lgl, States, <- Ltc.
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
  rewrite Tables in Ec.
  assert (Jg : (j < List.length gl)%nat) by (rewrite Lgl, States; exact J).
  destruct (nth_error gl j) as [gj|] eqn:Egj; [| apply nth_error_None in Egj; lia].
  destruct (cexps_nth_glob L _ _ _ _ _ _ _ _ j gj Ec ltac:(rewrite nth_error_map, Egj; reflexivity))
    as (t & k & Egt & Etj). rewrite Ej in Etj. injection Etj as <-.
  rewrite Forall_forall in Slots. specialize (Slots gj (nth_error_In _ _ Egj)). rewrite <- LG in Slots.
  destruct (tab_slot_type L Arr _ _ _ _ _ _ _ _ _ _ Defs Slots Egt) as [-> | [te0 ->]]; [| reflexivity].
  destruct Tty; discriminate.
Qed.

(** ** The module *)

Definition wasm_compile_wf (fuel : nat) (p : prog) : option wasm_program :=
  match genwxf_checked fuel p with
  | Some k =>
      match relation_schemas (ix_prog p) (gk_rels k), genwx_sts p, relation_schemas (ix_prog p) (gk_outs k) with
      | Some ins, Some sts, Some outs =>
          if forallb (forallb GirWasm.flat_col) sts then
            match compile_carried_v proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts sts (outs ++ sts ++ sts) with
            | Some M => Some (mk_wasm_program fuel p k ins sts outs M)
            | None => None
            end
          else None
      | _, _, _ => None
      end
  | None => None
  end.

Lemma wasm_compile_wf_inv : forall fuel p W, wasm_compile_wf fuel p = Some W ->
  wp_fuel W = fuel /\ wp_prog W = p /\
  genwxf_checked fuel p = Some (wp_code W) /\
  genwx_sts p = Some (wp_sts W) /\
  forallb (forallb GirWasm.flat_col) (wp_sts W) = true /\
  compile_carried_v proved_lib_st (gk_step (wp_code W)) (gk_load (wp_code W)) (gk_dump (wp_code W))
    (wp_ins W) (wp_sts W) (wp_sts W) (wp_rows W) = Some (wp_module W).
Proof.
  intros fuel p W H. unfold wasm_compile_wf in H.
  destruct (genwxf_checked fuel p) as [k|] eqn:Gen; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_rels k)) as [ins|]; [| discriminate].
  destruct (genwx_sts p) as [sts|] eqn:Sts; [| discriminate].
  destruct (relation_schemas (ix_prog p) (gk_outs k)) as [outs|]; [| discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [| discriminate].
  destruct (compile_carried_v proved_lib_st (gk_step k) (gk_load k) (gk_dump k) ins sts sts (outs ++ sts ++ sts))
    as [M|] eqn:Comp; [| discriminate].
  injection H as <-. cbn. repeat split; assumption || reflexivity.
Qed.

(** ** The step *)

Section WF.

(** The obligation left: [GirWasmEndToEndW]'s [step_prefix_tables_w] for
    the fused prefix (each next table's array fresh or the view of its own
    carried rows, the arrays apart, other values and outputs outside
    them). *)
Hypothesis step_prefix_tables_wf : forall q p F s st hp G vs ws,
  step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Lemma wf_suffix_save : forall q p F s st, step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  prefix_ready proved_lib_st q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').
Proof.
  exact (step_suffix_save_view_fr proved_lib_st proved_lib_st_ok proved_lib_st_okF proved_lib_st_no_insertion
    genwxf_checked crepwr (step_tables_arrays_wf proved_lib_st proved_lib_st_arr_type) step_prefix_tables_wf).
Qed.

Theorem step_sound_wf : forall q F s st, step_pre_wf proved_lib_st q -> si_v q = true ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))] (si_globals q) (si_mem q) = ONormal s st ->
  step_result q s st.
Proof.
  exact (step_sound_v proved_lib_st proved_lib_st_ok proved_lib_st_okF genwxf_checked crepwr
    (step_plan_wf proved_lib_st (lib_ok_ni_of alloc proved_lib_st proved_lib_st_ok)) (plan_ni_wf proved_lib_st)
    wf_suffix_save).
Qed.

(** [GirWasmEndToEndW.step_tick_sound_w]'s statement for the fused step:
    the fused step's tick is genwx's ([fuse_gc_tick]), which is the
    program's tick ([genwx_tagged_tick_spec]). *)
Theorem step_tick_sound_wf : forall q F s st state inputs,
  step_pre_wf proved_lib_st q -> si_v q = true -> crepwr (si_fuel q) (si_prog q) (map GA (si_rows q)) state ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm (ix_strip inputs)) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))] (si_globals q) (si_mem q) = ONormal s st ->
  exists rd tabs rows h state' adds dels outputs,
    genc_tick (si_gc q) (tagged (si_rows q)) (ix_strip inputs) = Some (tabs, adds, dels, outputs) /\
    tick (si_fuel q) (si_prog q) state inputs = Some (state', outputs) /\
    crepwr (si_fuel q) (si_prog q) (map GA rows) state' /\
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
  destruct (step_sound_wf q F s st Pre V Run) as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  set (adds := facts_of (gk_states (si_gc q))
    (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd))).
  set (dels := facts_of (gk_states (si_gc q))
    (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd)).
  set (outputs := facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd)).
  assert (Tick : genc_tick (si_gc q) (tagged (si_rows q)) (ix_strip inputs) = Some (tabs, adds, dels, outputs)).
  { unfold genc_tick. rewrite <- Facts, Eval. reflexivity. }
  destruct (pre_wf_gen proved_lib_st q Pre) as (g & Gw & Eg & _).
  assert (TickG : genc_tick g (tagged (si_rows q)) (ix_strip inputs) = Some (tabs, adds, dels, outputs)).
  { apply fuse_gc_tick; [exact (crepwr_length _ _ _ _ _ Gw Rep) |]. rewrite <- Eg. exact Tick. }
  destruct (genwx_tagged_tick_spec (si_fuel q) (si_prog q) g (si_rows q) state inputs
    tabs adds dels outputs Gw Rep TickG) as (state' & T & R & A & D).
  exists rd, tabs, rows, h, state', adds, dels, outputs.
  split; [exact Tick |]. split; [exact T |]. split; [rewrite <- Erase; exact R |]. auto 12.
Qed.

(** [GirWasmEndToEndW.wasm_step_sound_w] for [wasm_compile_wf]. *)
Theorem wasm_step_sound_wf : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_wf fuel p = Some W ->
  holds_w W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds_w W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof.
  intros fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_wf_inv _ _ _ Comp) as (Ef & Ep & Gen & _ & Flat & Module).
  pose proof (holds_w_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct Host as (hp0 & top0 & tail & hp1 & _ & Eg' & _ & _ & _).
  subst g'. cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base img hp' top tail m' k true).
  rewrite Ef, Ep in Rep.
  assert (Pre : step_pre_wf proved_lib_st q).
  { unfold step_pre_wf, step_pre_by.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists s, (ix_strip inputs). split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_tick_sound_wf q F sf st s inputs Pre eq_refl Rep eq_refl Run')
    as (rd & tabs & rows' & h & s' & adds & dels & outputs & _ & Tick & Rep' & Ea & Ed &
      Stack & Ready' & Decode & Eo & Ea' & Ed').
  exists s', outputs, h.
  split; [exact Tick |]. split; [exact Stack |]. split.
  - exists rows'. rewrite Ef, Ep. split; [exact Rep' | exact Ready'].
  - intros rd0 Dec. cbn [q si_outs si_gc] in Decode, Eo, Ea', Ed'.
    rewrite Dec in Decode.
    destruct (wc_oks (wp_rows W) rd); [| discriminate Decode].
    injection Decode as ->. subst adds dels. auto.
Qed.

End WF.

(** ** The load

    [GirWasmSkipWLoad.load_genw_ready] for the fused generator: its proof
    reads the generator's code only through its load, its dump and its
    carried tables, which fusion leaves as genwx's. *)

Section GenwfLoad.
Variable Lb : prim_lib.
Variable schema_ok : list ty -> Prop.
Hypothesis L_values : lib_ok_ni alloc Lb.
Hypothesis L_footprints : lib_okF_ni alloc Lb.
Hypothesis L_arr_list : arr_list_instances Lb schema_ok.
Hypothesis schema_ok_flat : forall its, forallb GirWasm.flat_col its = true -> schema_ok its.
Hypothesis L_heads : forall ts, xdef_inst Lb (XDHead ts).

Theorem load_genwf_ready : forall q F s st,
  load_pre_by genwxf_checked true Lb q ->
  genwx_sts (li_prog q) = Some (li_sts q) ->
  invoke F (li_module q) (li_entry q) [V32 (Z.of_nat (li_base q))]
    (li_globals q) (li_mem q) = ONormal s st ->
  exists rows top, genc_load (li_gc q) (li_state q) = Some (map GA rows) /\
    crepwr (li_fuel q) (li_prog q) (map GA rows) (li_state q) /\ st = [V32 0] /\
    carried_ready (li_module q) (li_sts q) rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)).
Proof.
  intros q F s st Pre Sts Run.
  pose proof Pre as (Gen & Sorted & State & Hd & Hm & Hdd & Hmd & Comp & Export & A & Data & Enc & Agree & Bound & Base & Flat).
  destruct (genwxf_inv _ _ _ Gen) as (g0 & Gen0 & Eg0 & _).
  destruct (genwx_checked_genwx _ _ _ Gen0) as [Gx0 _].
  assert (Gw0 : genw (li_fuel q) (ix_prog (li_prog q)) = Some g0).
  { unfold genwx, genwx_by in Gx0. destruct (ix_hyg (li_prog q)); [exact Gx0 | discriminate]. }
  assert (Eload : gk_load (li_gc q) = gk_load g0) by (rewrite Eg0; reflexivity).
  assert (Edump : gk_dump (li_gc q) = gk_dump g0) by (rewrite Eg0; reflexivity).
  assert (Estates : gk_states (li_gc q) = gk_states g0) by (rewrite Eg0; reflexivity).
  destruct (genw_okA_no_ins _ _ _ Gw0) as (_ & _ & _ & _ & _ & _ & _ & _ & NL & ND).
  rewrite <- Eload in NL. rewrite <- Edump in ND.
  pose proof NL as NL'. unfold prog_no_ins in NL'. apply andb_true_iff in NL' as [NLd NLm].
  pose proof ND as ND'. unfold prog_no_ins in ND'. apply andb_true_iff in ND' as [NDd NDm].
  destruct (genw_load_x _ _ _ _ Gw0 Sts) as (stys & htys & Hdefs & Hmain & Ests & Lstates).
  rewrite <- Eload in Hdefs, Hmain. rewrite <- Estates in Lstates.
  set (xs := genw_xdefs (ix_prog (li_prog q)) htys) in *.
  assert (Xinst : Forall (xdef_inst Lb) xs).
  { apply Forall_forall. intros [ts | bs] _; [exact (L_heads ts) | exact I]. }
  assert (Xsts : forall i x, nth_error xs i = Some x -> nth_error (li_sts q) ((List.length stys) + i) = Some (xdef_tys x)).
  { intros i x Ex. rewrite Ests, nth_error_app2 by lia. replace ((List.length stys) + i - (List.length stys))%nat with i by lia.
    rewrite nth_error_map, Ex. reflexivity. }
  set (facts := split_rels (gk_states (li_gc q)) (li_state q)).
  destruct (load_sound_boundary_sh Lb okN (fun e db He => sime_f_ni Lb db e L_values L_footprints He)
    (gk_load (li_gc q)) (gk_dump (li_gc q)) (li_sts q) (li_module q) facts (li_base q) (li_image q) F
    (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st
    (forallb_okN _ Hd NLd) (okN_intro _ Hm NLm) (forallb_okN _ Hdd NDd) (okN_intro _ Hmd NDm)
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (tabs & Eval & Stack & Len & C & top & Top & Foot & Trace).
  assert (Load : genc_load (li_gc q) (li_state q) = Some tabs).
  { unfold genc_load, ir_load, ir_load_ref. fold facts.
    change (map raw_rows facts) with (map raw_rel facts). rewrite Eval. reflexivity. }
  assert (Load0 : genc_load g0 (li_state q) = Some tabs).
  { unfold genc_load in Load |- *. rewrite <- Eload, <- Estates. exact Load. }
  pose proof (genwx_load_spec _ _ _ _ _ Gx0 Sorted State Load0) as Repw.
  assert (LF : List.length facts = ((List.length stys) + List.length xs)%nat) by (unfold facts; rewrite split_rels_length; exact Lstates).
  assert (Lir : ir_load (gk_load (li_gc q)) facts = Some tabs) by exact Load.
  destruct (load_prog_rows_x stys xs (gk_load (li_gc q)) facts tabs Hdefs Hmain LF Lir) as [SemE SemX].
  assert (Lsts : List.length (li_sts q) = ((List.length stys) + List.length xs)%nat)
    by (rewrite Ests, length_app, length_map; reflexivity).
  assert (Tabs : forall j v, nth_error tabs j = Some v ->
    exists l, v = GA l /\ forallb refree l = true).
  { intros j v Ev.
    assert (Hj : (j < (List.length stys) + List.length xs)%nat) by (rewrite <- Lsts, <- Len; apply nth_error_Some; congruence).
    destruct (Nat.lt_ge_cases j (List.length stys)) as [Hjk | Hjk].
    - destruct (nth_error stys j) as [tys|] eqn:Esj; [| apply nth_error_None in Esj; lia].
      destruct (nth_error facts j) as [fs|] eqn:Efs; [| apply nth_error_None in Efs; lia].
      destruct (SemE j tys fs v Esj Efs Ev) as (l & -> & Enc').
      exists l. split; [reflexivity | exact (refree_enc_rows _ _ _ Enc')].
    - destruct (nth_error xs (j - (List.length stys))) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      pose proof (SemX (j - (List.length stys))%nat x v Ex ltac:(replace ((List.length stys) + (j - (List.length stys)))%nat with j by lia; exact Ev)) as ->.
      exists (xdef_rows x). split; [reflexivity | apply refree_xdef_rows]. }
  set (rows := map rows_of tabs) in *.
  assert (Etabs : map GA rows = tabs).
  { unfold rows. apply map_GA_rows_of. apply Forall_forall. intros v Hv.
    apply In_nth_error in Hv as [j Ej]. destruct (Tabs j v Ej) as [l [-> _]]. eauto. }
  assert (Refree : forallb refree tabs = true).
  { apply forallb_forall. intros v Hv. apply In_nth_error in Hv as [j Ej].
    destruct (Tabs j v Ej) as [l [-> R]]. rewrite refree_GA. exact R. }
  assert (SOk : forall j its, nth_error (li_sts q) j = Some its -> schema_ok its).
  { intros j its Ej. apply schema_ok_flat.
    exact (proj1 (forallb_forall _ _) Flat its (nth_error_In _ _ Ej)). }
  destruct (load_exec_x Lb schema_ok L_values L_footprints L_arr_list schema_ok_flat
    (gk_load (li_gc q)) (gk_dump (li_gc q)) (li_sts q) (li_module q) facts (li_base q) (li_image q) F
    (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st stys xs
    SOk Xinst Xsts Hdefs Hmain NL Hd Hm Hdd Hmd (or_introl ND)
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (top' & ptr & cnt & rws & Top' & PerJ & Order).
  assert (Etop : top' = top).
  { rewrite Top in Top'. injection Top' as E. apply N2Z.inj. symmetry. exact E. }
  subst top'.
  rewrite <- Etabs in Trace.
  destruct (load_boundary_arrays (li_sts q) rows _ _ _ _ Trace)
    as (m3 & p & c & Le & Same & Ag & Arrays & Headers).
  assert (Desc : forall j tys, nth_error (li_sts q) j = Some tys ->
    Z.to_N (p j) = Z.to_N (ptr j) /\ c j = cnt j).
  { intros j tys Ej. destruct (PerJ j tys Ej) as (H0 & H4 & _).
    destruct (Headers j tys Ej) as (G0 & G4 & _). split; congruence. }
  assert (Hb : heap_base (List.length (li_sts q)) <= li_hp q).
  { rewrite Nat2N.inj_add in Bound. lia. }
  assert (Copies : load_copies_x (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c).
  { intros j tys l Ej El.
    destruct (PerJ j tys Ej) as (_ & _ & Tab). destruct (Desc j tys Ej) as [Ep Ec].
    assert (R : rflat m3 top (YA (tab_ty tys)) [V32 (p j); V32 (c j)] (GA l))
      by exact (fsY_rflat _ _ _ _ _ _ _ (Arrays j tys l Ej El)).
    assert (Ev : nth_error tabs j = Some (GA l)) by (rewrite <- Etabs, nth_error_map, El; reflexivity).
    destruct Tab as [(Hjk & Esj & fs & Efs & Fin) | (Hjk & x & Ex & Etys & Lo & Hi & Cnt)].
    - destruct (SemE j tys fs (GA l) Esj Efs Ev) as (l' & El' & Enc'). injection El' as <-.
      destruct Fin as (Lo & Hi & Cnt & CopiesW & Enc2).
      assert (Eu : rws j = l) by exact (eq_sym (row_enc_rows_unique tys fs l (rws j) Enc' Enc2)).
      rewrite Eu in CopiesW, Cnt.
      split; [exact R |]. split; [rewrite Ep; exact Lo |]. left.
      eapply RowOrigin.elems_good_frame; [rewrite Ep; exact CopiesW |].
      intros y Hy. symmetry. apply Ag.
      + rewrite Cnt, <- nat_N_Z, N2Z.id in Hi. rewrite Ep in Hy. lia.
      + right. rewrite Ep in Hy. lia.
    - pose proof (SemX (j - (List.length stys))%nat x (GA l) Ex ltac:(replace ((List.length stys) + (j - (List.length stys)))%nat with j by lia; exact Ev)) as El'.
      injection El' as El'.
      split; [exact R |]. split; [rewrite Ep; exact Lo |].
      destruct x as [ts | bs].
      + left. cbn [xdef_rows] in El'. subst l. exact I.
      + right. rewrite Etys. cbn [xdef_tys]. apply scalar_repeat_bool. }
  assert (Separate : load_buffers_separate (li_sts q) p c).
  { apply (load_fresh_intervals_separate (li_sts q) p c (fun j => Z.to_N (p j))
      (fun j => match nth_error (li_sts q) j with
                | Some tys => Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) | None => 0 end)).
    - intros j tys Ej. rewrite Ej. lia.
    - intros i j ti tj Ei Ej Lt. rewrite Ei.
      destruct (Desc i ti Ei) as [Epi Eci]. destruct (Desc j tj Ej) as [Epj _].
      rewrite Epi, Eci, Epj. exact (Order i j ti Lt (nth_error_Some_length' _ _ _ Ej) Ei). }
  assert (U32 : top < 2 ^ 32).
  { destruct C as (hp' & g1 & tail & Globals & Arena & Bounds & Rest).
    rewrite Globals in Top. cbn in Top. injection Top as Et. apply N2Z.inj in Et. subst g1.
    destruct Arena as (gt & Eg & Size & H8 & H32 & Pg). lia. }
  assert (DataBelow : Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= li_hp q)
    (wm_data (li_module q))).
  { eapply Forall_impl; [| exact Data]. intros d [Hdo _]. exact Hdo. }
  pose proof (load_ready_certificate_x (li_module q) (li_sts q) rows (s_globals s) (s_mem s)
    (mem_bytes (li_mem q)) m3 (li_hp q) top p c C Top Flat Hb Le U32 DataBelow Same Ag Copies Separate Headers)
    as Ready.
  exists rows, top. rewrite Etabs.
  split; [exact Load |]. split; [split; [exact Repw | exact Refree] |].
  split; [exact Stack |]. split; [exact Ready | exact Top].
Qed.

End GenwfLoad.

Definition load_genwf_ready_st :=
  load_genwf_ready proved_lib_st flat_schema (lib_ok_ni_of _ _ proved_lib_st_ok) (lib_okF_ni_of _ _ proved_lib_st_okF)
    proved_lib_st_arr_list (fun its H => H) proved_st_heads.

(** [GirWasmEndToEndWLoad.wasm_load_sound_w] for [wasm_compile_wf]. *)
Theorem wasm_load_sound_wf : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_wf fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds_w W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_wf_inv _ _ _ Comp) as (Ef & Ep & Gen & Sts & Flat & Module).
  destruct Loadable as (hp0 & z1 & tail & -> & A & Le & Base & Data0).
  cbn in G0. injection G0 as E0. apply N2Z.inj in E0. subst hp0.
  assert (Data : Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data (wp_module W))).
  { eapply Forall_impl; [| exact Data0]. intros d Hd.
    exact (data_ok_mono _ _ _ _ lim hp (conj (fun x _ => eq_refl) Le) Hd). }
  destruct (genwxf_inv _ _ _ Gen) as (g0 & Gen0 & Eg0 & _).
  destruct (genwx_checked_genwx _ _ _ Gen0) as [Gx _].
  destruct (genwx_okN _ _ _ Gx) as (_ & _ & Ld & Lm & Dd & Dm).
  destruct (forallb_okN_and _ Ld) as [Ld' _]. destruct (forallb_okN_and _ Dd) as [Dd' _].
  destruct (okN_and _ Lm) as [Lm' _]. destruct (okN_and _ Dm) as [Dm' _].
  assert (Ld'' : forallb okA (gp_defs (gk_load (wp_code W))) = true) by (rewrite Eg0; exact Ld').
  assert (Lm'' : okA (gp_main (gk_load (wp_code W))) = true) by (rewrite Eg0; exact Lm').
  assert (Dd'' : forallb okA (gp_defs (gk_dump (wp_code W))) = true) by (rewrite Eg0; exact Dd').
  assert (Dm'' : okA (gp_main (gk_dump (wp_code W))) = true) by (rewrite Eg0; exact Dm').
  set (q := Build_load_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    s base img hp z1 tail m k).
  assert (Base' : heap_base (List.length (wp_sts W)) <= N.of_nat base) by lia.
  assert (Pre : load_pre_by genwxf_checked true proved_lib_st q).
  { unfold load_pre_by, compile_var. cbn [q li_fuel li_prog li_gc li_ins li_sts li_outs li_module li_state li_base
      li_image li_hp li_z1 li_tail li_mem li_entry]. unfold li_globals.
    cbn [li_hp li_z1 li_tail]. auto 20. }
  destruct (load_genwf_ready_st q F sf st Pre Sts Run) as (rows & top & Load & Rep & Stack & Ready & _).
  split; [exact Stack |]. exists rows. rewrite Ef, Ep. split; [exact Rep | exact Ready].
Qed.

(** ** Any number of ticks, as [GirWasmEndToEndWLoad] has them *)

Section RunWF.

Hypothesis step_prefix_tables_wf : forall q p F s st hp G vs ws,
  step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem wasm_run_sound_wf : forall fuel p W k,
  wasm_compile_wf fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds_w W s g m -> wasm_run_w W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs.
  induction evs as [|[inputs rd] rest IH]; intros s g m g' m' Holds Run.
  - inversion Run; subst. exists s. split; [reflexivity | exact Holds].
  - inversion Run as [| g0 m0 g1 m1 hp1 top inputs0 base img F sf h rd0 rest0 g2 m2
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest]; subst.
    destruct (wasm_step_sound_wf step_prefix_tables_wf fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' _ _ g' m' Holds' Rest) as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
Qed.

Theorem wasm_load_run_sound_wf : forall fuel p W kl ks s g m lim hp base img F sf st evs g' m',
  wasm_compile_wf fuel p = Some W ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc ks) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  wasm_run_w W ks (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W kl ks s g m lim hp base img F sf st evs g' m'
    Comp El Es Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  destruct (wasm_load_sound_wf fuel p W s g m lim hp base img kl F sf st
    Comp Sorted States Loadable G0 El Enc Agree Gap Bound Load) as [Stack Holds].
  split; [exact Stack |].
  exact (wasm_run_sound_wf fuel p W ks Comp Es evs s _ _ g' m' Holds Run).
Qed.

End RunWF.

Timeout 300 Print Assumptions step_tables_arrays_wf.
Timeout 300 Print Assumptions step_generated_plan_wf.
Timeout 300 Print Assumptions fuse_gc_tick.
Timeout 300 Print Assumptions wasm_step_sound_wf.
Timeout 300 Print Assumptions wasm_load_sound_wf.
Timeout 300 Print Assumptions wasm_run_sound_wf.
Timeout 300 Print Assumptions wasm_load_run_sound_wf.
