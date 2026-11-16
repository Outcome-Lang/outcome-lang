(** * An added export changes no behaviour

    The host adds one export to the carried module before encoding it
    ("ctop": global 1, the carried region's top, so that it reads the global
    instead of calling [reset]). [WasmSub]'s semantics never reads a
    module's exports, so the module with the export instantiates to the
    same store and every invocation has the same outcome: the end-to-end
    theorems (GirWasmEndToEnd), stated for the compiler's module, hold for
    the module the host runs. *)
From Stdlib Require Import List String.
From OC Require Import WasmSub.
Import ListNotations.

Definition add_export (M : wmodule) (e : string * export_desc) : wmodule :=
  mk_wmodule (wm_funcs M) (wm_globals M) (wm_mem_min M) (wm_mem_max M) (wm_data M)
    (wm_exports M ++ [e]).

Lemma seq_ext : forall (e1 e2 : instr -> state -> list val -> outcome) is,
  Forall (fun i => forall s st, e1 i s st = e2 i s st) is ->
  forall s st, seq e1 is s st = seq e2 is s st.
Proof.
  intros e1 e2 is Hall. induction Hall as [| i r Hi Hr IH]; intros s st; [reflexivity |].
  cbn [seq]. rewrite (Hi s st). destruct (e2 i s st); try reflexivity. apply IH.
Qed.

Lemma step_add_export : forall M e run run',
  (forall is s st, run' is s st = run is s st) ->
  forall i s st, step (add_export M e) run' i s st = step M run i s st.
Proof.
  intros M e run run' Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind';
    intros s st.
  - cbn [step]. rewrite (seq_ext _ _ body IHb s []). reflexivity.
  - cbn [step]. rewrite (seq_ext _ _ body IHb s []).
    destruct (seq (step M run) body s []) as [s' st' | [|k] s' st' | s' st' | |]; try reflexivity.
    apply Hr.
  - cbn [step]. destruct st as [|[c|c] st']; try reflexivity.
    rewrite (seq_ext _ _ b IHb s []), (seq_ext _ _ a IHa s []). reflexivity.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try reflexivity.
    cbn [step add_export wm_funcs]. destruct (nth_error (wm_funcs M) n) as [fn|]; [| reflexivity].
    rewrite Hr. reflexivity.
Qed.

Lemma exec_add_export : forall F M e is s st,
  exec F (add_export M e) is s st = exec F M is s st.
Proof.
  induction F as [|F IH]; intros M e is s st; [reflexivity |].
  rewrite !exec_S. apply seq_ext. apply Forall_forall. intros i _ s0 st0.
  apply step_add_export. intros is' s1 st1. apply IH.
Qed.

(** Every invocation has the same outcome. *)
Theorem invoke_add_export : forall F M e k args g m,
  invoke F (add_export M e) k args g m = invoke F M k args g m.
Proof.
  intros F M e k args g m. unfold invoke. apply step_add_export.
  intros is s st. apply exec_add_export.
Qed.

(** The fresh store is the same. *)
Theorem instantiate_add_export : forall M e, instantiate (add_export M e) = instantiate M.
Proof. reflexivity. Qed.

(** The exports the compiler gave are still found. *)
Theorem find_export_add : forall name M e d,
  find_export name (wm_exports M) = Some d ->
  find_export name (wm_exports (add_export M e)) = Some d.
Proof.
  intros name M e d. cbn [add_export wm_exports].
  induction (wm_exports M) as [|[n x] r IH]; intros H; [discriminate |].
  cbn [find_export app] in *. destruct (String.eqb n name); [exact H | exact (IH H)].
Qed.

Print Assumptions invoke_add_export.
Print Assumptions instantiate_add_export.
Print Assumptions find_export_add.
