(** A check on emitted scalar code. The accepted fragment uses the operand
    stack and the activation's existing locals. It cannot grow or touch
    linear memory, call another function, or jump back to an earlier opcode. *)
From Stdlib Require Import List Bool ZArith.
From OC Require Import WasmSub.
Import ListNotations.

Fixpoint local_instr (i : instr) : bool :=
  match i with
  | IConst _ _ | IBin _ _ | IRel _ _ | IEqz _ | IWrap | IExtendS | IExtendU
  | IDrop | ISelect | INop | ILocalGet _ | ILocalSet _ | ILocalTee _ | IUnreachable => true
  | IBlock _ body => forallb local_instr body
  | IIf _ yes no => forallb local_instr yes && forallb local_instr no
  | _ => false
  end.
Definition local_code := forallb local_instr.

Definition preserved (s : state) (o : outcome) :=
  match o with
  | ONormal t _ => s_mem t = s_mem s /\ s_globals t = s_globals s /\
                   length (s_locals t) = length (s_locals s)
  | OTrap | OOutOfFuel => True
  | _ => False
  end.

Lemma set_val_length : forall vs k v ws, set_val vs k v = Some ws -> length ws = length vs.
Proof.
  induction vs; intros [|k] v ws; cbn; try discriminate.
  - destruct (vt_eqb _ _); intro H; inversion H; reflexivity.
  - destruct (set_val _ _ _) eqn:E; intro H; inversion H; subst. cbn. f_equal. eauto.
Qed.

Lemma preserved_seq : forall run code,
  Forall (fun i => local_instr i = true -> forall s st, preserved s (run i s st)) code ->
  local_code code = true -> forall s st, preserved s (seq run code s st).
Proof.
  intros run code I. induction I; intros L s st; [repeat split|].
  apply andb_true_iff in L as [X T]. specialize (H X s st).
  cbn [seq]. destruct (run x s st); cbn in H |- *; try contradiction; auto.
  specialize (IHI T s0 st0). destruct (seq run l s0 st0); cbn in *; intuition congruence.
Qed.

Lemma preserved_block : forall s n st o, preserved s o -> preserved s (block_out n st o).
Proof.
  intros s n st []; cbn; try tauto. destruct (Nat.eqb _ _); cbn; tauto.
Qed.

Lemma local_step : forall M run i, local_instr i = true ->
  forall s st, preserved s (step M run i s st).
Proof.
  intros M run i. induction i as [bt body IH|bt body IH|bt a b A B|i H1 H2 H3] using instr_ind';
    intros L s st.
  - apply preserved_block, preserved_seq; assumption.
  - discriminate.
  - apply andb_true_iff in L as [La Lb]. destruct st as [|[z|z] st]; cbn [step]; try exact I.
    destruct (Z.eqb _ _); apply preserved_block, preserved_seq; assumption.
  - destruct i; try discriminate; try solve [exfalso; eapply H1; reflexivity | exfalso; eapply H3; reflexivity];
      cbn [step exec_basic]; repeat match goal with
      | |- context [match ?d with _ => _ end] => destruct d eqn:?
      end; cbn [preserved with_locals s_mem s_globals s_locals]; eauto using set_val_length; try (repeat split; eauto using set_val_length).
Qed.

Theorem local_code_preserves : forall code, local_code code = true ->
  forall fuel M s st, preserved s (exec fuel M code s st).
Proof.
  intros code C [|fuel] M s st; [exact I|]. cbn [exec].
  apply preserved_seq; [apply Forall_forall; intros i _ H; exact (local_step M (exec fuel M) i H)|exact C].
Qed.
