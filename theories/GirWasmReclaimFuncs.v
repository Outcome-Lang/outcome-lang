(** * An appended function changes no other function's behaviour

    [GirWasmReclaim.add_func M name f] appends [f] to [M]'s functions and
    exports it. When every call in [M] is to one of [M]'s own functions
    ([calls_ok]), running [M]'s code in the new module is running it in
    [M]: [WasmSub.step] reads a module only through its function list (at
    the called index, which is below [M]'s length and so unchanged) and its
    memory limit (unchanged). So every invocation of one of [M]'s functions
    has the same outcome ([invoke_add_func]), instantiation gives the same
    store ([instantiate_add_func]), and every export [M] had is found as
    before ([find_export_add_func]). *)
From Stdlib Require Import Arith List Bool Lia String.
From OC Require Import WasmSub GirWasmReclaim.
Import ListNotations.

Lemma calls_below_forall : forall n l,
  forallb (calls_below n) l = true <-> Forall (fun i => calls_below n i = true) l.
Proof. intros n l. rewrite forallb_forall, Forall_forall. reflexivity. Qed.

Section Append.
Variables (M : wmodule) (name : string) (f : func).
Local Notation M' := (add_func M name f).
Local Notation nM := (List.length (wm_funcs M)).

Hypothesis Ok : calls_ok M = true.

Lemma func_ok : forall k fn, nth_error (wm_funcs M) k = Some fn ->
  forallb (calls_below nM) (fn_body fn) = true.
Proof.
  intros k fn E. unfold calls_ok in Ok. rewrite forallb_forall in Ok.
  apply (Ok fn). eapply nth_error_In. exact E.
Qed.

Lemma nth_add_func : forall k, (k < nM)%nat -> nth_error (wm_funcs M') k = nth_error (wm_funcs M) k.
Proof. intros k Hk. cbn [add_func wm_funcs]. rewrite nth_error_app1 by exact Hk. reflexivity. Qed.

Lemma seq_eq : forall (e1 e2 : instr -> state -> list val -> outcome) is,
  Forall (fun i => forall s st, e1 i s st = e2 i s st) is ->
  forall s st, seq e1 is s st = seq e2 is s st.
Proof.
  intros e1 e2 is Hall. induction Hall as [| i r Hi Hr IH]; intros s st; [reflexivity |].
  cbn [seq]. rewrite (Hi s st). destruct (e2 i s st); try reflexivity. apply IH.
Qed.

(** One instruction whose calls are below [n], with runners that agree on
    code whose calls are below [n]. *)
Lemma step_add_func : forall run run',
  (forall is s st, forallb (calls_below nM) is = true -> run' is s st = run is s st) ->
  forall i s st, calls_below nM i = true -> step M' run' i s st = step M run i s st.
Proof.
  intros run run' Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind';
    intros s st Hc.
  - cbn [calls_below] in Hc. apply calls_below_forall in Hc.
    cbn [step]. rewrite (seq_eq (step M' run') (step M run) body); [reflexivity |].
    rewrite Forall_forall in IHb, Hc |- *. intros i Hi s0 st0. apply IHb; [exact Hi | exact (Hc i Hi)].
  - cbn [calls_below] in Hc. pose proof Hc as Hc0. apply calls_below_forall in Hc.
    cbn [step]. rewrite (seq_eq (step M' run') (step M run) body).
    + destruct (seq (step M run) body s []) as [s' st' | [|k] s' st' | s' st' | |]; try reflexivity.
      apply Hr. cbn [forallb calls_below]. rewrite Hc0. reflexivity.
    + rewrite Forall_forall in IHb, Hc |- *. intros i Hi s0 st0. apply IHb; [exact Hi | exact (Hc i Hi)].
  - cbn [calls_below] in Hc. apply andb_true_iff in Hc as [Ha Hb].
    apply calls_below_forall in Ha, Hb.
    cbn [step]. destruct st as [|[c|c] st']; try reflexivity.
    rewrite (seq_eq (step M' run') (step M run) b), (seq_eq (step M' run') (step M run) a);
      [reflexivity | |].
    + rewrite Forall_forall in IHa, Ha |- *. intros i Hi s0 st0. apply IHa; [exact Hi | exact (Ha i Hi)].
    + rewrite Forall_forall in IHb, Hb |- *. intros i Hi s0 st0. apply IHb; [exact Hi | exact (Hb i Hi)].
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try reflexivity.
    cbn [calls_below] in Hc. apply Nat.ltb_lt in Hc.
    cbn [step]. rewrite (nth_add_func n Hc).
    destruct (nth_error (wm_funcs M) n) as [fn|] eqn:E; [| reflexivity].
    rewrite (Hr _ _ _ (func_ok n fn E)). reflexivity.
Qed.

Lemma exec_add_func : forall F is s st, forallb (calls_below nM) is = true ->
  exec F M' is s st = exec F M is s st.
Proof.
  induction F as [|F IH]; intros is s st Hc; [reflexivity |].
  rewrite !exec_S. apply seq_eq. apply calls_below_forall in Hc.
  rewrite Forall_forall in Hc |- *. intros i Hi s0 st0.
  apply step_add_func; [| exact (Hc i Hi)].
  intros is' s1 st1 H1. apply IH. exact H1.
Qed.

(** Every invocation of one of [M]'s functions has the same outcome. *)
Theorem invoke_add_func : forall F k args g m, (k < nM)%nat ->
  invoke F M' k args g m = invoke F M k args g m.
Proof.
  intros F k args g m Hk. unfold invoke. apply step_add_func.
  - intros is s st H. apply exec_add_func. exact H.
  - cbn [calls_below]. apply Nat.ltb_lt. exact Hk.
Qed.

Theorem instantiate_add_func : instantiate M' = instantiate M.
Proof. reflexivity. Qed.

Lemma find_export_app : forall nm es es' d,
  find_export nm es = Some d -> find_export nm (es ++ es') = Some d.
Proof.
  intros nm es es' d. induction es as [|[n0 d0] es IH]; cbn [find_export app]; [discriminate |].
  destruct (String.eqb n0 nm); [tauto | exact IH].
Qed.

(** Every export [M] had is found in the new module as before. *)
Theorem find_export_add_func : forall nm d,
  find_export nm (wm_exports M) = Some d -> find_export nm (wm_exports M') = Some d.
Proof. intros nm d H. cbn [add_func wm_exports]. apply find_export_app. exact H. Qed.

(** The new export, when [M] had no export of that name. *)
Theorem find_export_added : find_export name (wm_exports M) = None ->
  find_export name (wm_exports M') = Some (EFunc nM).
Proof.
  intros H. cbn [add_func wm_exports]. induction (wm_exports M) as [|[n0 d0] es IH]; cbn [find_export app] in *.
  - rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb n0 name); [discriminate | exact (IH H)].
Qed.

(** The new function sits at index [n]. *)
Theorem nth_added : nth_error (wm_funcs M') nM = Some f.
Proof. cbn [add_func wm_funcs]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

End Append.

Timeout 300 Print Assumptions invoke_add_func.
Timeout 300 Print Assumptions instantiate_add_func.
Timeout 300 Print Assumptions find_export_add_func.
Timeout 300 Print Assumptions find_export_added.
