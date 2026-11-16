(** * Closed specializations and the boundary of the ordinary library contract *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmFootAll GirWasmCarried GirWasmCarriedGen
  GirWasmCarriedLoad WasmLib WasmLibFoot.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Theorem proved_sime_f : forall e db, okA e = true -> sime_f proved_lib db e.
Proof.
  intros e db He. exact (sime_f_all proved_lib db e proved_lib_ok proved_lib_okF He).
Qed.

(** These are fully specialized theorem terms: no remaining library or
    expression-simulation hypotheses. *)
Definition load_genh_sound_proved :=
  load_genh_sound_okA proved_lib proved_lib_ok proved_lib_okF.

Definition load_sound_foot_proved :=
  load_sound_foot proved_lib okA proved_sime_f.

Definition dump_sound_proved :=
  dump_sound proved_lib okA (fun e db He => proj1 (proved_sime_f e db He)).

(** The proved library refuses insertion; the runtime uses mixed_lib for
    it. A theorem specialized to proved_lib must not be advertised as a
    theorem about that mixed-library insertion. *)
Lemma proved_lib_no_ins : forall ts ats,
  pl_inst proved_lib (PInsRows ts) ats = None.
Proof. intros ts ats. destruct ats; reflexivity. Qed.

Lemma ctab_count : forall m hp j tys rows,
  ctab m hp j tys rows ->
  (tab_hdr j + 12 <= hp)%N /\
  ld m (tab_hdr j + 4) 4 = Z.of_nat (List.length rows).
Proof.
  intros m hp j tys rows H. unfold ctab in H. cbn [rflat] in H.
  rewrite N2Z.id in H. destruct H as [_ [_ [Hb [_ [_ [[Ec _] _]]]]]].
  exact (conj Hb Ec).
Qed.

Lemma rflat_ref_ctab : forall m hp j tys rows ws,
  rflat m hp (YRef (tab_ty tys)) ws (GRef j rows) -> ctab m hp j tys rows.
Proof.
  intros m hp j tys rows ws H.
  destruct ws as [|[p|p] [|w ws]]; cbn [rflat] in H; try contradiction.
  destruct H as [Rp Hh].
  pose proof Hh as [Eh _].
  unfold ctab. cbn [rflat]. rewrite N2Z.id. split.
  - rewrite <- Eh. rewrite Z2N.id by lia. exact Rp.
  - rewrite <- Eh. exact Hh.
Qed.

Lemma ctab_same_below_length : forall m m' hp hp' j tys old new,
  ctab m hp j tys old -> ctab m' hp' j tys new -> same_below hp m m' ->
  List.length old = List.length new.
Proof.
  intros m m' hp hp' j tys old new H H' Sb.
  destruct (ctab_count _ _ _ _ _ H) as [Hb Ec].
  destruct (ctab_count _ _ _ _ _ H') as [_ Ec'].
  apply Nat2Z.inj. rewrite <- Ec, <- Ec'. symmetry. apply ld_ext.
  intros x Hx. apply Sb. lia.
Qed.

(** A normal insertion which changes a table's number of rows cannot
    satisfy call_spec, independently of the implementation of ins_fn.
    An additional frame hypothesis does not remove same_below from it. *)
Theorem call_spec_ref_length : forall s s' st st' hp j tys old new,
  ctab (mem_bytes (s_mem s)) hp j tys old ->
  call_spec (ONormal s' st') s st hp (YRef (tab_ty tys)) (Some (GRef j new)) ->
  List.length old = List.length new.
Proof.
  intros s s' st st' hp j tys old new H Hcall.
  destruct Hcall as (v & hp' & res & Ev & Est & El & Eg & A & Le & Sb & R).
  injection Ev as <-. eapply ctab_same_below_length;
    [exact H | eapply rflat_ref_ctab; exact R | exact Sb].
Qed.

Timeout 300 Print Assumptions proved_sime_f.
Timeout 300 Print Assumptions load_genh_sound_proved.
Timeout 300 Print Assumptions load_sound_foot_proved.
Timeout 300 Print Assumptions dump_sound_proved.
Timeout 300 Print Assumptions proved_lib_no_ins.
Timeout 300 Print Assumptions ctab_count.
Timeout 300 Print Assumptions rflat_ref_ctab.
Timeout 300 Print Assumptions ctab_same_below_length.
Timeout 300 Print Assumptions call_spec_ref_length.
