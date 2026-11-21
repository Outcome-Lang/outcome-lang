(** * genw's step in the carried step's plan (#257)

    [GirWasmCarriedStep.step_pre_by] at the skip path's generator
    [GirIndex.genwx] with its step's constants checked ref-free
    ([GirSkipWTagged.genwx_checked]), and [GirSkipWTagged.crepwr]
    ([GirSkipW.crepw] on the rewritten program [ix_prog], ref-free tables)
    for what the carried tables stand for: [step_pre_w]. Here what the generic step theorems
    ([GirWasmCarriedStepV.step_sound_v],
    [GirWasmCarriedSuffixView.step_suffix_save_view_fr]) take of the
    generator:
    - its plan ([step_generated_plan_w]), from
      [GirWasmCarriedStep.step_generated_plan_of] and genw's shape facts
      ([GirWasmSkipWShape.genw_okA_no_ins], [genw_tables_globs]): every
      next table is a global;
    - its prefix applies no insertion ([plan_ni_w]: genw applies none). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirSkip GirSkipW GirIndex
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmSimAll GirWasmLibCongr GirWasmCarried GirWasmCarriedOwn
  GirWasmCarriedTail GirWasmCarriedStepObl GirWasmNoIns GirWasmCarriedStep GirWasmSkipWShape GirSkipWTagged.
Import ListNotations.
Set Default Timeout 60.

(** ** The skip path's precondition *)

Definition step_pre_w L q : Prop := step_pre_by genwx_checked crepwr L q.

Lemma genwx_genw : forall fuel p g, genwx_checked fuel p = Some g -> genw fuel (ix_prog p) = Some g.
Proof.
  intros fuel p g H. destruct (genwx_checked_genwx _ _ _ H) as [H' _].
  unfold genwx, genwx_by in H'. destruct (ix_hyg p); [exact H' | discriminate].
Qed.

Lemma genw_states_length : forall fuel p g, genw fuel p = Some g ->
  List.length (gk_states g) = (List.length (states_of p) + List.length (wheads p) + 1)%nat.
Proof.
  intros fuel p g H. destruct (genw_shape fuel p g H) as (tys & stys & htys & _ & _ & _ & Hst & _).
  rewrite Hst, length_app, wnames_length. lia.
Qed.

(** One carried table per state relation of the rewritten program, per
    cached head, and the flags row: as many as the schemas. *)
Lemma pre_w_states_length : forall L q, step_pre_w L q ->
  List.length (gk_states (si_gc q)) = List.length (si_sts q).
Proof.
  intros L q Pre.
  pose proof Pre as (Gen & _ & _ & [Owned _] & _ & _ & _ & _ & _ & state & inputs & Rep & _).
  apply genwx_genw in Gen.
  rewrite (genw_states_length _ _ _ Gen).
  destruct Rep as [Rep _]. unfold crepw in Rep. cbv zeta in Rep. destruct Rep as [Lt _]. rewrite length_map in Lt.
  destruct (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tabs).
  lia.
Qed.

(** ** The plan *)

Lemma plan_ni_w : forall L q p, step_pre_w L q -> plan_static L q p -> plan_ni q p.
Proof.
  intros L q p Pre Static.
  pose proof Pre as (Gen & _). apply genwx_genw in Gen.
  destruct (genw_okA_no_ins _ _ _ Gen) as (_ & _ & _ & _ & _ & _ & DefsN & MainN & _).
  pose proof Static as (_ & _ & _ & _ & Main & _).
  rewrite Main in MainN. cbn [no_ins] in MainN. rewrite forallb_app in MainN.
  apply andb_true_iff in MainN as [EsN _]. split; assumption.
Qed.

Section Plan.
Variable L : prim_lib.
Hypothesis library_values : lib_ok_ni alloc L.

Theorem step_generated_plan_w : forall q, step_pre_w L q ->
  exists p, plan_static L q p /\ exists gl, cp_tables p = map XGlob gl.
Proof.
  intros q Pre.
  pose proof Pre as (Gen & _). apply genwx_genw in Gen.
  destruct (genw_tables_globs _ _ _ Gen) as (es & gl & Main & Lgl & Tail).
  destruct (genw_okA_no_ins _ _ _ Gen)
    as (DefsA & MainA & LoadD & LoadM & DumpD & DumpM & DefsN & MainN & LoadN & DumpN).
  rewrite Main in MainA, MainN. cbn [okA] in MainA. cbn [no_ins] in MainN.
  rewrite forallb_app in MainA, MainN.
  apply andb_true_iff in MainA as [EsA _]. apply andb_true_iff in MainN as [EsN _].
  assert (Lt : List.length (map XGlob gl) = List.length (si_sts q)).
  { rewrite length_map, Lgl. exact (pre_w_states_length L q Pre). }
  destruct (step_generated_plan_of L library_values q es (map XGlob gl) Pre Main Tail Lt
    DefsA EsA LoadD LoadM DumpD DumpM DefsN EsN LoadN DumpN) as (p & Static & _ & Et).
  exists p. split; [exact Static | exists gl; exact Et].
Qed.

Corollary step_plan_w : forall q, step_pre_w L q -> exists p, plan_static L q p.
Proof. intros q Pre. destruct (step_generated_plan_w q Pre) as (p & Static & _). exists p. exact Static. Qed.

End Plan.

Timeout 300 Print Assumptions step_generated_plan_w.
Timeout 300 Print Assumptions plan_ni_w.
