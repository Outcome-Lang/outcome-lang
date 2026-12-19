(** * Instance obligations for the stateful carried library

    These facts apply to the superset library, without using the
    state-free impossibility theorem. The intermediate assembly
    [step_gst_sound_st_from_prefix] takes the generator's table-shape fact
    and the prefix's allocation provenance as explicit premises.
    GirWasmCarriedStateShape supplies the first; GirWasmCarriedStateOutputs
    proves the second and assembles [step_gst_sound_proved_st]. *)
From OC Require Import Gir WasmSub GirWasm WasmLib WasmLibStFoot
  GirWasmCarriedSuffixTab.
Set Default Timeout 20.

Lemma proved_lib_st_no_insertion : no_insertion proved_lib_st.
Proof. intros ts ats. reflexivity. Qed.

Lemma proved_inst_arr_type : forall ats rt f,
  proved_inst PArr ats = Some (rt, f) -> exists te, rt = YA te.
Proof.
  intros ats rt f H. unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  end; injection H as <- <-; eauto.
Qed.

Lemma st_inst_arr_type : forall ats rt f,
  st_inst PArr ats = Some (rt, f) -> exists te, rt = YA te.
Proof.
  intros ats rt f H. unfold st_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  end; injection H as <- <-; eauto.
Qed.

Lemma proved_lib_st_arr_type : forall ats rt f,
  pl_inst proved_lib_st PArr ats = Some (rt, f) -> exists te, rt = YA te.
Proof.
  intros ats rt f H.
  change (proved_inst_st PArr ats = Some (rt, f)) in H.
  unfold proved_inst_st in H.
  destruct (proved_inst PArr ats) as [[ty fn]|] eqn:E.
  - injection H as <- <-. eapply proved_inst_arr_type; exact E.
  - eapply st_inst_arr_type; exact H.
Qed.

Definition step_gst_sound_st_from_prefix_b (use_ins : bool) :=
  step_gst_sound_L_b proved_lib_st proved_lib_st_ok proved_lib_st_okF
    proved_lib_st_no_insertion use_ins.

Definition step_gst_sound_st_from_prefix := step_gst_sound_st_from_prefix_b true.

Timeout 300 Print Assumptions proved_lib_st_no_insertion.
Timeout 300 Print Assumptions proved_lib_st_arr_type.
Timeout 300 Print Assumptions step_gst_sound_st_from_prefix.
