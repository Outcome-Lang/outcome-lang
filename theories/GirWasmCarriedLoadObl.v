(** * Concrete library and execution certificates for the carried load

    The ordinary value and footprint contracts belong to proved_lib.
    In particular its insertion contracts below are vacuous: proved_inst
    has no PInsRows case. They say nothing about mixed_lib's f_insrows. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmFootAll GirWasmCarried
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep WasmArrList WasmLib WasmLibFoot.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma proved_arr_list_instance : forall te,
  arr_list_ready te = true ->
  pl_inst proved_lib PArr [YL te] = Some (YA te, f_arr_list te).
Proof.
  intros te Ready. cbn [proved_lib pl_inst proved_inst]. now rewrite Ready.
Qed.

(** Successful compilation with proved_lib supplies readiness; unlike
    mixed_lib there is no fallback to an unproved list implementation. *)
Lemma proved_arr_list_instance_inv : forall te rt f,
  pl_inst proved_lib PArr [YL te] = Some (rt, f) ->
  arr_list_ready te = true /\ rt = YA te /\ f = f_arr_list te.
Proof.
  intros te rt f Inst. cbn [proved_lib pl_inst proved_inst] in Inst.
  destruct (arr_list_ready te) eqn:Ready; [| discriminate].
  injection Inst as <- <-. auto.
Qed.

Lemma proved_pinsrows_frame : pinsrows_frame proved_lib.
Proof.
  intros tys tl f M k F s st hp j ws old ins s' st' Inst.
  rewrite proved_lib_no_ins in Inst. discriminate.
Qed.

Lemma proved_pinsrows_frameF : pinsrows_frameF proved_lib.
Proof.
  intros tys tl f M k F s st hp j ws old ins s' st' Inst.
  rewrite proved_lib_no_ins in Inst. discriminate.
Qed.

(** No library or expression-simulation premise remains in these terms.
    The stronger recurrent load invariant still needs its two separately
    named obligations from GirWasmCarriedLoadReady. *)
Definition load_sound_boundary_proved :=
  GirWasmCarriedLoad.load_sound_boundary proved_lib okA proved_sime_f.

Definition load_genh_boundary_proved :=
  load_genh_boundary proved_lib okA proved_sime_f.

(** All library premises are supplied. The seven step execution premises
    remain explicit arguments; this is not unconditional step correctness. *)
Definition step_gst_sound_proved_library :=
  step_gst_sound proved_lib proved_lib_ok proved_lib_okF
    proved_pinsrows_frame proved_pinsrows_frameF.

Print Assumptions proved_arr_list_instance.
Print Assumptions proved_arr_list_instance_inv.
Print Assumptions proved_pinsrows_frame.
Print Assumptions proved_pinsrows_frameF.
Print Assumptions load_genh_sound_proved.
Print Assumptions load_sound_foot_proved.
Print Assumptions load_sound_boundary_proved.
Print Assumptions load_genh_boundary_proved.
Print Assumptions dump_sound_proved.
Print Assumptions step_gst_sound_proved_library.
