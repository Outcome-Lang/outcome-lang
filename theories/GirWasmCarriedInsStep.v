(** * The carried step at the library with in-place insertion

    [WasmLibIns.proved_lib_ins] meets the assembly's library hypotheses
    off insertion ([lib_ok_ni]/[lib_okF_ni], from [proved_lib_st]'s
    theorems: the two libraries agree on every other primitive) and the
    insertion contracts ([pinsrows_frame]/[pinsrows_frameF], from
    [WasmInsRowsRun.f_insrows_frame] as for [mixed_lib]). So
    [GirWasmCarriedStep]'s theorems hold at it with one premise left: the
    suffix obligation [step_suffix_save] (the next tables, some of them
    carried tables inserted into in place). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmLibFoot
  GirWasmCarried GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmLibCongr GirWasmCarriedStep
  WasmLib WasmLibStFoot WasmInsRowsCode WasmInsRowsRun WasmLibIns WasmBridge WasmInsRowsOrigin WasmPrims.
Import ListNotations.
Set Default Timeout 60.

Lemma proved_inst_ins_off : forall p ats, ins_prim p = false ->
  pl_inst proved_lib_ins p ats = pl_inst proved_lib_st p ats.
Proof. intros p ats E. destruct p; try discriminate E; reflexivity. Qed.

Theorem proved_lib_ins_ok : lib_ok_ni GirWasm.alloc proved_lib_ins.
Proof.
  intros p ats rt f E H. rewrite (proved_inst_ins_off p ats E) in H.
  apply (inst_ok_funcs GirWasm.alloc proved_lib_st proved_lib_ins); [reflexivity |].
  exact (proved_lib_st_ok p ats rt f H).
Qed.

Theorem proved_lib_ins_okF : lib_okF_ni GirWasm.alloc proved_lib_ins.
Proof.
  intros p ats rt f E H. rewrite (proved_inst_ins_off p ats E) in H.
  apply (inst_okF_funcs GirWasm.alloc proved_lib_st proved_lib_ins); [reflexivity |].
  exact (proved_lib_st_okF p ats rt f H).
Qed.

(** The insertion instance is [f_insrows], at the table's row type exactly. *)
Lemma ins_f_insrows_selected : forall tys tl fn,
  pl_inst proved_lib_ins (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), fn) ->
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) /\ fn = f_insrows tl (map ty_gty tys).
Proof.
  intros tys tl fn H. cbn [proved_lib_ins pl_inst proved_inst_ins tab_ty] in H.
  destruct tl; try discriminate H;
    destruct (gty_eqb (YT (map ty_gty tys)) tl) eqn:E; try discriminate H;
    apply gty_eqb_eq in E; subst tl; injection H as <-; unfold tab_ty; auto.
Qed.

Theorem ins_pinsrows_frame : pinsrows_frame proved_lib_ins.
Proof.
  intros tys tl fn M k F s st hp j ws old ins s' st' Inst Prefix Hk Ar Pre Run.
  pose proof (proj2 (ins_f_insrows_selected tys tl fn Inst)) as Ef.
  subst fn.
  destruct (f_insrows_frame tys tl M k F s st hp j ws old ins s' st'
    (lib_prefix_alloc _ _ Prefix)
    (lib_prefix_funcs proved_lib_ins M 0 f_strcmp Prefix eq_refl) Hk Ar Pre Run)
    as [Stack [Post Copies]]. exact (conj Stack Post).
Qed.

Theorem ins_pinsrows_frameF : pinsrows_frameF proved_lib_ins.
Proof.
  intros tys tl fn M k F s st hp j ws old ins s' st' Inst Prefix Hk Ar Pre Run hp' Ar'.
  pose proof (proj2 (ins_f_insrows_selected tys tl fn Inst)) as Ef.
  subst fn.
  destruct (f_insrows_frame tys tl M k F s st hp j ws old ins s' st'
    (lib_prefix_alloc _ _ Prefix)
    (lib_prefix_funcs proved_lib_ins M 0 f_strcmp Prefix eq_refl) Hk Ar Pre Run)
    as [Stack [Post Copies]]. split; [| split].
  - exact (pins_origin_foot_post _ _ _ _ _ _ _ _ _ _ Pre Post Ar' Copies).
  - exact (pins_origin_payloads_out _ _ _ _ _ _ _ _ _ Pre Post Copies).
  - exact Copies.
Qed.

(** The assembly at [proved_lib_ins]: every premise but [step_suffix_save]
    supplied. *)
Definition step_sound_ins :=
  step_sound proved_lib_ins proved_lib_ins_ok proved_lib_ins_okF ins_pinsrows_frame ins_pinsrows_frameF.
Definition step_tick_sound_ins :=
  step_tick_sound proved_lib_ins proved_lib_ins_ok proved_lib_ins_okF ins_pinsrows_frame ins_pinsrows_frameF.
Definition step_gst_sound_ins :=
  step_gst_sound proved_lib_ins proved_lib_ins_ok proved_lib_ins_okF ins_pinsrows_frame ins_pinsrows_frameF.

Timeout 300 Print Assumptions proved_lib_ins_ok.
Timeout 300 Print Assumptions proved_lib_ins_okF.
Timeout 300 Print Assumptions ins_pinsrows_frame.
Timeout 300 Print Assumptions ins_pinsrows_frameF.
Timeout 300 Print Assumptions step_tick_sound_ins.
Timeout 300 Print Assumptions step_gst_sound_ins.
Check step_tick_sound_ins.
