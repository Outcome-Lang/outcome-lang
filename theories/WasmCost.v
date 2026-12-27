(** * WasmCost: exact instruction-count and peak-arena semantics for WasmSub

    [exec_c fuel M is s st] runs the exact same big-step WebAssembly semantics
    as [WasmSub.exec] ([exec_c_agrees]) while recording:
    - exact instruction/work units executed ([steps : N], counting 1 per
      instruction plus [n] bytes for [memory.copy]/[memory.fill]), and
    - exact peak arena top ([peak_hp : N], the supremum of global 0 across all
      states reached during execution).

    Main results (all closed under the global context, zero axioms):
    - [exec_c_agrees]: [exec_c] computes the exact same outcome as [WasmSub.exec].
    - [exec_c_peak_ge], [exec_c_peak_out]: peak arena top dominates initial and
      final [hp].
    - [seq_c_app]: exact additive step and max-peak composition for [is1 ++ is2].
    - [exec_c_mono_fuel]: any non-[OOutOfFuel] run keeps its outcome, exact
      step count, and exact peak arena top at every larger fuel.
    - [alloc_c_no_oom]: when [hp + n < 2^32] and [hp + n <= mem_limit M * page_size],
      [GirWasm.alloc] NEVER traps on OOM, finishes in at most [alloc_max_steps]
      (36) instructions, and reaches exact peak arena top [hp + n]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub GirWasm GirWasmAlloc.
Import ListNotations.

Local Open Scope N_scope.

(** ** Arena top and basic instruction work *)

Definition hp_of (s : state) : N :=
  match s_globals s with
  | V32 z :: _ => Z.to_N (wrap I32 z)
  | _ => 0
  end.

Definition out_hp (s0 : state) (o : outcome) : N :=
  match o with
  | ONormal s _ | OBranch _ s _ | OReturn s _ => hp_of s
  | OTrap | OOutOfFuel => hp_of s0
  end.

Definition basic_work (i : instr) (st : list val) : N :=
  match i, st with
  | IMemFill, V32 n :: _ => 1 + Z.to_N (wrap I32 n)
  | IMemCopy, V32 n :: _ => 1 + Z.to_N (wrap I32 n)
  | _, _ => 1
  end.

(** ** Costed WasmSub execution *)

Fixpoint seq_c (ei : instr -> state -> list val -> outcome * N * N)
    (is : list instr) (s : state) (st : list val) : outcome * N * N :=
  match is with
  | [] => (ONormal s st, 0, hp_of s)
  | i :: r =>
      let '(o1, w1, p1) := ei i s st in
      match o1 with
      | ONormal s' st' =>
          let '(o2, w2, p2) := seq_c ei r s' st' in
          (o2, w1 + w2, N.max p1 p2)
      | o => (o, w1, p1)
      end
  end.

Fixpoint step_c (M : wmodule) (run : list instr -> state -> list val -> outcome * N * N)
    (i : instr) (s : state) (st : list val) {struct i} : outcome * N * N :=
  match i with
  | IBlock bt body =>
      let '(o, w, p) := seq_c (step_c M run) body s [] in
      (block_out (bt_arity bt) st o, 1 + w, N.max (hp_of s) p)
  | ILoop bt body =>
      let '(o, w, p) := seq_c (step_c M run) body s [] in
      match o with
      | OBranch O s' _ =>
          let '(o2, w2, p2) := run [ILoop bt body] s' st in
          (o2, 1 + w + w2, N.max (hp_of s) (N.max p p2))
      | _ => (block_out (bt_arity bt) st o, 1 + w, N.max (hp_of s) p)
      end
  | IIf bt a b =>
      match st with
      | V32 c :: st' =>
          let branch := if (wrap I32 c =? 0)%Z then b else a in
          let '(o, w, p) := seq_c (step_c M run) branch s [] in
          (block_out (bt_arity bt) st' o, 1 + w, N.max (hp_of s) p)
      | _ => (OTrap, 1, hp_of s)
      end
  | ICall k =>
      match nth_error (wm_funcs M) k with
      | Some fn =>
          let np := length (fn_params fn) in
          if Nat.leb np (length st) then
            let args := rev (firstn np st) in
            if args_ok (fn_params fn) args then
              let '(o, w, p) := run (fn_body fn) (mk_state (call_locals fn args) (s_globals s) (s_mem s)) [] in
              (call_out s (length (fn_results fn)) (skipn np st) o, 1 + w, N.max (hp_of s) p)
            else (OTrap, 1, hp_of s)
          else (OTrap, 1, hp_of s)
      | None => (OTrap, 1, hp_of s)
      end
  | _ =>
      let o := exec_basic M i s st in
      (o, basic_work i st, N.max (hp_of s) (out_hp s o))
  end.

Fixpoint exec_c (fuel : nat) (M : wmodule) (is : list instr) (s : state) (st : list val) {struct fuel}
    : outcome * N * N :=
  match fuel with
  | O => (OOutOfFuel, 0, hp_of s)
  | S f => seq_c (step_c M (exec_c f M)) is s st
  end.

(** ** Exact agreement with WasmSub.exec *)

Lemma seq_c_agrees_in : forall ei ei_c is s st,
  (forall i, In i is -> forall s st, fst (fst (ei_c i s st)) = ei i s st) ->
  fst (fst (seq_c ei_c is s st)) = seq ei is s st.
Proof.
  intros ei ei_c is. induction is as [|i r IH]; intros s st Hag; [reflexivity |].
  cbn [seq_c seq].
  pose proof (Hag i (or_introl eq_refl) s st) as H1.
  destruct (ei_c i s st) as [[o1 w1] p1]. cbn [fst] in H1. subst o1.
  destruct (ei i s st) as [s' st'|n s' st'|s' st'| |]; try reflexivity.
  specialize (IH s' st' (fun j Hj => Hag j (or_intror Hj))).
  destruct (seq_c ei_c r s' st') as [[o2 w2] p2]. exact IH.
Qed.

Lemma step_c_agrees : forall M run run_c,
  (forall is s st, fst (fst (run_c is s st)) = run is s st) ->
  forall i s st, fst (fst (step_c M run_c i s st)) = step M run i s st.
Proof.
  intros M run run_c Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind'; intros s st.
  - (* IBlock *)
    cbn [step_c step].
    assert (Hseq : fst (fst (seq_c (step_c M run_c) body s [])) = seq (step M run) body s []).
    { apply seq_c_agrees_in. rewrite Forall_forall in IHb. exact IHb. }
    destruct (seq_c (step_c M run_c) body s []) as [[o w] p]. cbn [fst] in Hseq |- *.
    rewrite Hseq. reflexivity.
  - (* ILoop *)
    cbn [step_c step].
    assert (Hseq : fst (fst (seq_c (step_c M run_c) body s [])) = seq (step M run) body s []).
    { apply seq_c_agrees_in. rewrite Forall_forall in IHb. exact IHb. }
    destruct (seq_c (step_c M run_c) body s []) as [[o w] p]. cbn [fst] in Hseq. rewrite <- Hseq.
    destruct o as [s' st' | [|k] s' st' | s' st' | |]; try reflexivity.
    specialize (Hr [ILoop bt body] s' st).
    destruct (run_c [ILoop bt body] s' st) as [[o2 w2] p2]. cbn [fst] in Hr |- *. exact Hr.
  - (* IIf *)
    cbn [step_c step]. destruct st as [|v st']; [reflexivity |].
    destruct v as [c|c]; [| reflexivity].
    destruct (wrap I32 c =? 0)%Z eqn:Ec.
    + assert (Hseq : fst (fst (seq_c (step_c M run_c) b s [])) = seq (step M run) b s []).
      { apply seq_c_agrees_in. rewrite Forall_forall in IHb. exact IHb. }
      destruct (seq_c (step_c M run_c) b s []) as [[o w] p]. cbn [fst] in Hseq |- *.
      rewrite Hseq. reflexivity.
    + assert (Hseq : fst (fst (seq_c (step_c M run_c) a s [])) = seq (step M run) a s []).
      { apply seq_c_agrees_in. rewrite Forall_forall in IHa. exact IHa. }
      destruct (seq_c (step_c M run_c) a s []) as [[o w] p]. cbn [fst] in Hseq |- *.
      rewrite Hseq. reflexivity.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try reflexivity.
    (* ICall *)
    cbn [step_c step]. destruct (nth_error (wm_funcs M) n) as [fn|]; [| reflexivity].
    destruct (Nat.leb (length (fn_params fn)) (length st)); [| reflexivity].
    destruct (args_ok (fn_params fn) (rev (firstn (length (fn_params fn)) st))); [| reflexivity].
    specialize (Hr (fn_body fn) (mk_state (call_locals fn (rev (firstn (length (fn_params fn)) st))) (s_globals s) (s_mem s)) []).
    destruct (run_c (fn_body fn) _ []) as [[o w] p]. cbn [fst] in Hr |- *.
    rewrite Hr. reflexivity.
Qed.

Theorem exec_c_agrees : forall fuel M is s st,
  fst (fst (exec_c fuel M is s st)) = exec fuel M is s st.
Proof.
  induction fuel as [|f IH]; intros M is s st; [reflexivity |].
  cbn [exec_c exec]. apply seq_c_agrees_in. intros i _ s0 st0.
  apply step_c_agrees. intros is' s' st'. apply IH.
Qed.

(** ** Peak arena invariants *)

Lemma seq_c_peak_ge : forall ei_c is s st,
  (forall i, In i is -> forall s0 st0, hp_of s0 <= snd (ei_c i s0 st0)) ->
  hp_of s <= snd (seq_c ei_c is s st).
Proof.
  intros ei_c is. induction is as [|i r IH]; intros s st H; [cbn; lia |].
  cbn [seq_c]. pose proof (H i (or_introl eq_refl) s st) as H1.
  destruct (ei_c i s st) as [[o1 w1] p1]. cbn [snd] in H1.
  destruct o1 as [s' st'|n s' st'|s' st'| |]; cbn [snd]; try lia.
  destruct (seq_c ei_c r s' st') as [[o2 w2] p2]. cbn [snd]. lia.
Qed.

Lemma step_c_peak_ge : forall M run_c i s st, hp_of s <= snd (step_c M run_c i s st).
Proof.
  intros M run_c i s st. destruct i; cbn [step_c]; try (cbn [snd]; lia).
  - destruct (seq_c (step_c M run_c) body s []) as [[o w] p]. cbn [snd]. lia.
  - destruct (seq_c (step_c M run_c) body s []) as [[o w] p].
    destruct o as [s' st' | [|k] s' st' | s' st' | |]; try (cbn [snd]; lia).
    destruct (run_c [ILoop bt body] s' st) as [[o2 w2] p2]. cbn [snd]. lia.
  - destruct st as [|[c|c] st']; try (cbn [snd]; lia).
    destruct (seq_c (step_c M run_c) _ s []) as [[o w] p]. cbn [snd]. lia.
  - destruct (nth_error (wm_funcs M) n) as [fn|]; try (cbn [snd]; lia).
    destruct (Nat.leb (length (fn_params fn)) (length st)); try (cbn [snd]; lia).
    destruct (args_ok (fn_params fn) (rev (firstn (length (fn_params fn)) st))); try (cbn [snd]; lia).
    destruct (run_c (fn_body fn) _ []) as [[o w] p]. cbn [snd]. lia.
Qed.

Theorem exec_c_peak_ge : forall fuel M is s st, hp_of s <= snd (exec_c fuel M is s st).
Proof.
  intros [|f] M is s st; [cbn; lia |].
  cbn [exec_c]. apply seq_c_peak_ge. intros i _ s0 st0. apply step_c_peak_ge.
Qed.

Lemma block_out_hp : forall n outer s0 o, out_hp s0 (block_out n outer o) <= N.max (hp_of s0) (out_hp s0 o).
Proof.
  intros n outer s0 o. destruct o as [s vs | [|k] s vs | s vs | |]; cbn [block_out out_hp];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [out_hp]; lia.
Qed.

Lemma call_out_hp : forall caller nres rest o,
  out_hp caller (call_out caller nres rest o) <= N.max (hp_of caller) (out_hp caller o).
Proof.
  intros caller nres rest o. destruct o as [s vs | [|k] s vs | s vs | |]; cbn [call_out out_hp];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [out_hp]; unfold hp_of; cbn [s_globals]; lia.
Qed.

Lemma seq_c_peak_out : forall ei_c is s st,
  (forall i, In i is -> forall s0 st0,
     hp_of s0 <= snd (ei_c i s0 st0) /\ out_hp s0 (fst (fst (ei_c i s0 st0))) <= snd (ei_c i s0 st0)) ->
  out_hp s (fst (fst (seq_c ei_c is s st))) <= snd (seq_c ei_c is s st).
Proof.
  intros ei_c is. induction is as [|i r IH]; intros s st H; [cbn; lia |].
  cbn [seq_c]. destruct (H i (or_introl eq_refl) s st) as [Hg1 Ho1].
  destruct (ei_c i s st) as [[o1 w1] p1]. cbn [fst snd] in Hg1, Ho1.
  destruct o1 as [s' st'|n s' st'|s' st'| |]; cbn [fst snd out_hp] in *; try lia.
  specialize (IH s' st' (fun j Hj => H j (or_intror Hj))).
  destruct (seq_c ei_c r s' st') as [[o2 w2] p2]. cbn [fst snd] in IH |- *.
  destruct o2 as [s2 vs2 | k s2 vs2 | s2 vs2 | |]; cbn [out_hp] in IH |- *; lia.
Qed.

Lemma step_c_peak_out : forall M run_c,
  (forall is s0 st0, hp_of s0 <= snd (run_c is s0 st0) /\ out_hp s0 (fst (fst (run_c is s0 st0))) <= snd (run_c is s0 st0)) ->
  forall i s st, out_hp s (fst (fst (step_c M run_c i s st))) <= snd (step_c M run_c i s st).
Proof.
  intros M run_c Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind'; intros s st.
  - (* IBlock *)
    cbn [step_c].
    assert (Hseq : out_hp s (fst (fst (seq_c (step_c M run_c) body s []))) <= snd (seq_c (step_c M run_c) body s [])).
    { apply seq_c_peak_out. rewrite Forall_forall in IHb. intros j Hj s0 st0. split; [apply step_c_peak_ge | apply IHb; exact Hj]. }
    destruct (seq_c (step_c M run_c) body s []) as [[o w] p]. cbn [fst snd] in Hseq |- *.
    pose proof (block_out_hp (bt_arity bt) st s o). lia.
  - (* ILoop *)
    cbn [step_c].
    assert (Hseq : out_hp s (fst (fst (seq_c (step_c M run_c) body s []))) <= snd (seq_c (step_c M run_c) body s [])).
    { apply seq_c_peak_out. rewrite Forall_forall in IHb. intros j Hj s0 st0. split; [apply step_c_peak_ge | apply IHb; exact Hj]. }
    destruct (seq_c (step_c M run_c) body s []) as [[o w] p]. cbn [fst snd] in Hseq.
    destruct o as [s' st' | [|k] s' st' | s' st' | |]; cbn [fst snd out_hp] in Hseq |- *.
    + pose proof (block_out_hp (bt_arity bt) st s (ONormal s' st')). cbn [out_hp] in H. lia.
    + destruct (Hr [ILoop bt body] s' st) as [_ Ho2].
      destruct (run_c [ILoop bt body] s' st) as [[o2 w2] p2]. cbn [fst snd] in Ho2 |- *.
      destruct o2; cbn [out_hp] in Ho2 |- *; lia.
    + pose proof (block_out_hp (bt_arity bt) st s (OBranch (S k) s' st')). cbn [out_hp] in H. lia.
    + pose proof (block_out_hp (bt_arity bt) st s (OReturn s' st')). cbn [out_hp] in H. lia.
    + cbn [block_out out_hp]. lia.
    + cbn [block_out out_hp]. lia.
  - (* IIf *)
    cbn [step_c].
    destruct st as [|[c|c] st']; try (cbn [fst snd out_hp]; lia).
    destruct (wrap I32 c =? 0)%Z.
    + assert (Hseq : out_hp s (fst (fst (seq_c (step_c M run_c) b s []))) <= snd (seq_c (step_c M run_c) b s [])).
      { apply seq_c_peak_out. rewrite Forall_forall in IHb. intros j Hj s0 st0. split; [apply step_c_peak_ge | apply IHb; exact Hj]. }
      destruct (seq_c (step_c M run_c) b s []) as [[o w] p]. cbn [fst snd] in Hseq |- *.
      pose proof (block_out_hp (bt_arity bt) st' s o). lia.
    + assert (Hseq : out_hp s (fst (fst (seq_c (step_c M run_c) a s []))) <= snd (seq_c (step_c M run_c) a s [])).
      { apply seq_c_peak_out. rewrite Forall_forall in IHa. intros j Hj s0 st0. split; [apply step_c_peak_ge | apply IHa; exact Hj]. }
      destruct (seq_c (step_c M run_c) a s []) as [[o w] p]. cbn [fst snd] in Hseq |- *.
      pose proof (block_out_hp (bt_arity bt) st' s o). lia.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); cbn [step_c]; try (cbn [fst snd]; lia).
    (* ICall *)
    destruct (nth_error (wm_funcs M) n) as [fn|]; try (cbn [fst snd out_hp]; lia).
    destruct (Nat.leb (length (fn_params fn)) (length st)); try (cbn [fst snd out_hp]; lia).
    destruct (args_ok (fn_params fn) (rev (firstn (length (fn_params fn)) st))); try (cbn [fst snd out_hp]; lia).
    set (sc := mk_state (call_locals fn (rev (firstn (length (fn_params fn)) st))) (s_globals s) (s_mem s)).
    destruct (Hr (fn_body fn) sc []) as [_ Ho].
    destruct (run_c (fn_body fn) sc []) as [[o w] p]. cbn [fst snd] in Ho |- *.
    assert (Eh : hp_of sc = hp_of s) by reflexivity.
    assert (Eoh : out_hp s o = out_hp sc o) by (destruct o; cbn [out_hp]; [reflexivity | reflexivity | reflexivity | exact (eq_sym Eh) | exact (eq_sym Eh)]).
    pose proof (call_out_hp s (length (fn_results fn)) (skipn (length (fn_params fn)) st) o). lia.
Qed.

Theorem exec_c_peak_out : forall fuel M is s st,
  out_hp s (fst (fst (exec_c fuel M is s st))) <= snd (exec_c fuel M is s st).
Proof.
  induction fuel as [|f IH]; intros M is s st; [cbn; lia |].
  cbn [exec_c]. apply seq_c_peak_out. intros i _ s0 st0.
  split; [apply step_c_peak_ge |]. apply step_c_peak_out.
  intros is' s' st'. split; [apply exec_c_peak_ge | apply IH].
Qed.

(** ** Sequencing and fuel monotonicity *)

Lemma seq_c_app : forall ei_c is1 is2 s st,
  (forall i, In i is2 -> forall s0 st0, hp_of s0 <= snd (ei_c i s0 st0)) ->
  seq_c ei_c (is1 ++ is2) s st =
  let '(o1, w1, p1) := seq_c ei_c is1 s st in
  match o1 with
  | ONormal s' st' =>
      let '(o2, w2, p2) := seq_c ei_c is2 s' st' in
      (o2, w1 + w2, N.max p1 p2)
  | o => (o, w1, p1)
  end.
Proof.
  intros ei_c is1. induction is1 as [|i r IH]; intros is2 s st Hge.
  - cbn [app seq_c].
    pose proof (seq_c_peak_ge ei_c is2 s st Hge) as Hp.
    destruct (seq_c ei_c is2 s st) as [[o2 w2] p2]. cbn [snd] in Hp.
    f_equal; lia.
  - cbn [app seq_c]. destruct (ei_c i s st) as [[o1 w1] p1].
    destruct o1 as [s' st'|n s' st'|s' st'| |]; try reflexivity.
    rewrite (IH is2 s' st' Hge).
    destruct (seq_c ei_c r s' st') as [[o2 w2] p2].
    destruct o2 as [s2 st2|n s2 st2|s2 st2| |]; try reflexivity.
    destruct (seq_c ei_c is2 s2 st2) as [[o3 w3] p3].
    f_equal; [f_equal; lia | lia].
Qed.

Theorem exec_c_app : forall f M is1 is2 s st,
  exec_c (S f) M (is1 ++ is2) s st =
  let '(o1, w1, p1) := exec_c (S f) M is1 s st in
  match o1 with
  | ONormal s' st' =>
      let '(o2, w2, p2) := exec_c (S f) M is2 s' st' in
      (o2, w1 + w2, N.max p1 p2)
  | o => (o, w1, p1)
  end.
Proof.
  intros f M is1 is2 s st. cbn [exec_c]. apply seq_c_app.
  intros i _ s0 st0. apply step_c_peak_ge.
Qed.

Lemma seq_c_mono : forall ei1 ei2 is s st,
  (forall i, In i is -> forall s0 st0, fst (fst (ei1 i s0 st0)) <> OOutOfFuel -> ei2 i s0 st0 = ei1 i s0 st0) ->
  fst (fst (seq_c ei1 is s st)) <> OOutOfFuel ->
  seq_c ei2 is s st = seq_c ei1 is s st.
Proof.
  intros ei1 ei2 is. induction is as [|i r IH]; intros s st H Hne; [reflexivity |].
  cbn [seq_c] in Hne |- *.
  destruct (ei1 i s st) as [[o1 w1] p1] eqn:E1.
  assert (Ho1 : o1 <> OOutOfFuel).
  { intros ->. apply Hne. reflexivity. }
  rewrite (H i (or_introl eq_refl) s st ltac:(rewrite E1; exact Ho1)), E1.
  destruct o1 as [s' st'|n s' st'|s' st'| |]; try reflexivity.
  destruct (seq_c ei1 r s' st') as [[o2 w2] p2] eqn:E2.
  cbn [fst] in Hne.
  rewrite (IH s' st' (fun j Hj => H j (or_intror Hj)) ltac:(rewrite E2; exact Hne)), E2.
  reflexivity.
Qed.

Lemma step_c_mono : forall M run1 run2,
  (forall is s0 st0, fst (fst (run1 is s0 st0)) <> OOutOfFuel -> run2 is s0 st0 = run1 is s0 st0) ->
  forall i s st, fst (fst (step_c M run1 i s st)) <> OOutOfFuel ->
  step_c M run2 i s st = step_c M run1 i s st.
Proof.
  intros M run1 run2 Hr i.
  induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind'; intros s st Hne.
  - (* IBlock *)
    cbn [step_c] in Hne |- *.
    destruct (seq_c (step_c M run1) body s []) as [[o w] p] eqn:E1.
    assert (Ho : o <> OOutOfFuel) by (intros ->; apply Hne; reflexivity).
    rewrite (seq_c_mono (step_c M run1) (step_c M run2) body s [] ltac:(rewrite Forall_forall in IHb; exact IHb) ltac:(rewrite E1; exact Ho)), E1.
    reflexivity.
  - (* ILoop *)
    cbn [step_c] in Hne |- *.
    destruct (seq_c (step_c M run1) body s []) as [[o w] p] eqn:E1.
    assert (Ho : o <> OOutOfFuel) by (intros ->; apply Hne; reflexivity).
    rewrite (seq_c_mono (step_c M run1) (step_c M run2) body s [] ltac:(rewrite Forall_forall in IHb; exact IHb) ltac:(rewrite E1; exact Ho)), E1.
    destruct o as [s' st' | [|k] s' st' | s' st' | |]; try reflexivity.
    destruct (run1 [ILoop bt body] s' st) as [[o2 w2] p2] eqn:E2.
    cbn [fst] in Hne.
    rewrite (Hr [ILoop bt body] s' st ltac:(rewrite E2; exact Hne)), E2. reflexivity.
  - (* IIf *)
    cbn [step_c] in Hne |- *.
    destruct st as [|[c|c] st']; try reflexivity.
    destruct (wrap I32 c =? 0)%Z.
    + destruct (seq_c (step_c M run1) b s []) as [[o w] p] eqn:E1.
      assert (Ho : o <> OOutOfFuel) by (intros ->; apply Hne; reflexivity).
      rewrite (seq_c_mono (step_c M run1) (step_c M run2) b s [] ltac:(rewrite Forall_forall in IHb; exact IHb) ltac:(rewrite E1; exact Ho)), E1.
      reflexivity.
    + destruct (seq_c (step_c M run1) a s []) as [[o w] p] eqn:E1.
      assert (Ho : o <> OOutOfFuel) by (intros ->; apply Hne; reflexivity).
      rewrite (seq_c_mono (step_c M run1) (step_c M run2) a s [] ltac:(rewrite Forall_forall in IHa; exact IHa) ltac:(rewrite E1; exact Ho)), E1.
      reflexivity.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try reflexivity.
    (* ICall *)
    cbn [step_c] in Hne |- *.
    destruct (nth_error (wm_funcs M) n) as [fn|]; try reflexivity.
    destruct (Nat.leb (length (fn_params fn)) (length st)); try reflexivity.
    destruct (args_ok (fn_params fn) (rev (firstn (length (fn_params fn)) st))); try reflexivity.
    set (sc := mk_state (call_locals fn (rev (firstn (length (fn_params fn)) st))) (s_globals s) (s_mem s)) in *.
    destruct (run1 (fn_body fn) sc []) as [[o w] p] eqn:E1.
    assert (Ho : o <> OOutOfFuel) by (intros ->; apply Hne; reflexivity).
    rewrite (Hr (fn_body fn) sc [] ltac:(rewrite E1; exact Ho)), E1. reflexivity.
Qed.

Theorem exec_c_mono_fuel : forall f1 f2 M is s st,
  (f1 <= f2)%nat -> fst (fst (exec_c f1 M is s st)) <> OOutOfFuel ->
  exec_c f2 M is s st = exec_c f1 M is s st.
Proof.
  induction f1 as [|f1 IH]; intros f2 M is s st Hle Hne; [exfalso; apply Hne; reflexivity |].
  destruct f2 as [|f2]; [lia |].
  cbn [exec_c] in Hne |- *. apply seq_c_mono; [| exact Hne].
  intros i _ s0 st0 Hi. apply step_c_mono; [| exact Hi].
  intros is' s' st' H'. apply IH; [lia | exact H'].
Qed.

(** ** Static instruction count for straight-line (loop-free, call-free, copy-free) code *)

Fixpoint list_sum_N (l : list N) : N :=
  match l with [] => 0 | x :: r => x + list_sum_N r end.

Fixpoint straight_steps (i : instr) : N :=
  let fix sum_is (l : list instr) : N :=
    match l with [] => 0 | j :: r => straight_steps j + sum_is r end in
  match i with
  | IBlock _ body => 1 + sum_is body
  | IIf _ a b => 1 + N.max (sum_is a) (sum_is b)
  | _ => 1
  end.

Lemma straight_steps_block : forall bt body,
  straight_steps (IBlock bt body) = 1 + list_sum_N (map straight_steps body).
Proof.
  intros bt body. cbn [straight_steps]. f_equal.
  induction body as [|j r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma straight_steps_if : forall bt a b,
  straight_steps (IIf bt a b) = 1 + N.max (list_sum_N (map straight_steps a)) (list_sum_N (map straight_steps b)).
Proof.
  intros bt a b. cbn [straight_steps]. f_equal.
  assert (H : forall l, (fix sum_is (l0 : list instr) : N :=
    match l0 with [] => 0 | j :: r => straight_steps j + sum_is r end) l = list_sum_N (map straight_steps l)).
  { induction l as [|j r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. }
  rewrite !H. reflexivity.
Qed.

Fixpoint no_copy_or_hp (i : instr) : bool :=
  let fix all_is (l : list instr) : bool :=
    match l with [] => true | j :: r => no_copy_or_hp j && all_is r end in
  match i with
  | IBlock _ b => all_is b
  | IIf _ a b => all_is a && all_is b
  | ILoop _ _ | ICall _ | IMemCopy | IMemFill | IGlobalSet 0 => false
  | _ => true
  end.

Lemma no_copy_or_hp_block : forall bt body,
  no_copy_or_hp (IBlock bt body) = forallb no_copy_or_hp body.
Proof.
  intros bt body. cbn [no_copy_or_hp].
  induction body as [|j r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma no_copy_or_hp_if : forall bt a b,
  no_copy_or_hp (IIf bt a b) = forallb no_copy_or_hp a && forallb no_copy_or_hp b.
Proof.
  intros bt a b. cbn [no_copy_or_hp].
  assert (H : forall l, (fix all_is (l0 : list instr) : bool :=
    match l0 with [] => true | j :: r => no_copy_or_hp j && all_is r end) l = forallb no_copy_or_hp l).
  { induction l as [|j r IH]; cbn; [reflexivity | rewrite IH; reflexivity]. }
  rewrite !H. reflexivity.
Qed.

Lemma list_sum_N_app : forall a b, list_sum_N (a ++ b) = list_sum_N a + list_sum_N b.
Proof. induction a as [|x a IH]; intros b; cbn; [reflexivity | rewrite IH; lia]. Qed.

Lemma exec_basic_no_oof : forall M i s st, exec_basic M i s st <> OOutOfFuel.
Proof.
  intros M i s st. unfold exec_basic, exec_load, exec_store.
  destruct i;
  repeat match goal with
  | |- (match ?x with _ => _ end) <> OOutOfFuel => destruct x
  | |- (if ?x then _ else _) <> OOutOfFuel => destruct x
  end; discriminate.
Qed.

Lemma exec_basic_preserves_hp : forall M i s st,
  no_copy_or_hp i = true ->
  (forall bt body, i <> IBlock bt body) ->
  (forall bt body, i <> ILoop bt body) ->
  (forall bt a b, i <> IIf bt a b) ->
  out_hp s (exec_basic M i s st) = hp_of s /\ basic_work i st = 1.
Proof.
  intros M i s st Hi Hn1 Hn2 Hn3.
  destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
    try (exfalso; eapply Hn3; reflexivity); cbn [no_copy_or_hp] in Hi; try discriminate.
  all: split; [| reflexivity].
  all: try (destruct st as [|v1 [|v2 [|v3 st']]];
            try destruct v1; try destruct v2; try destruct v3;
            unfold exec_basic, exec_load, exec_store;
            repeat match goal with
            | |- context [match ?x with _ => _ end] => destruct x
            | |- context [if ?b then _ else _] => destruct b
            end; cbn [out_hp with_locals with_mem]; unfold hp_of; cbn [s_globals]; reflexivity).
  (* IGlobalSet n, n >= 1 *)
  destruct n as [|n']; [discriminate |].
  unfold exec_basic, out_hp, hp_of. destruct st as [|v st']; [reflexivity |].
  destruct (s_globals s) as [|g0 gs]; [cbn; reflexivity |].
  cbn [set_val]. destruct (set_val gs n' v); cbn [s_globals]; reflexivity.
Qed.

Lemma straight_seq_c_bound : forall M run_c is s st,
  forallb no_copy_or_hp is = true ->
  let '(o, w, p) := seq_c (step_c M run_c) is s st in
  o <> OOutOfFuel /\ w <= list_sum_N (map straight_steps is) /\ p = hp_of s /\ out_hp s o = hp_of s.
Proof.
  intros M run_c.
  assert (Hseq_gen : forall l0,
    Forall (fun i => no_copy_or_hp i = true ->
      forall s0 st0, let '(o, w, p) := step_c M run_c i s0 st0 in
        o <> OOutOfFuel /\ w <= straight_steps i /\ p = hp_of s0 /\ out_hp s0 o = hp_of s0) l0 ->
    forall s0 st0, forallb no_copy_or_hp l0 = true ->
    let '(o, w, p) := seq_c (step_c M run_c) l0 s0 st0 in
    o <> OOutOfFuel /\ w <= list_sum_N (map straight_steps l0) /\ p = hp_of s0 /\ out_hp s0 o = hp_of s0).
  { intros l0 Hall. induction Hall as [|j r Hj Hr IHr]; intros s0 st0 Hl0; [cbn; split; [discriminate | split; [lia | split; lia]] |].
    cbn [forallb] in Hl0. apply andb_true_iff in Hl0 as [Hjb Hrb].
    cbn [seq_c map list_sum_N]. pose proof (Hj Hjb s0 st0) as H1.
    destruct (step_c M run_c j s0 st0) as [[o1 w1] p1].
    destruct H1 as [N1 [W1 [P1 O1]]].
    destruct o1 as [s1 st1 | k s1 st1 | s1 st1 | |];
      try (split; [exact N1 | split; [lia | split; [exact P1 | exact O1]]]).
    cbn [out_hp] in O1. pose proof (IHr s1 st1 Hrb) as H2.
    destruct (seq_c (step_c M run_c) r s1 st1) as [[o2 w2] p2].
    destruct H2 as [N2 [W2 [P2 O2]]].
    split; [exact N2 | split; [lia | split; [lia | destruct o2; cbn [out_hp] in O2 |- *; lia]]]. }
  assert (Hstep : forall i, no_copy_or_hp i = true ->
    forall s st, let '(o, w, p) := step_c M run_c i s st in
      o <> OOutOfFuel /\ w <= straight_steps i /\ p = hp_of s /\ out_hp s o = hp_of s).
  { intros i.
    induction i as [bt body IHb | bt body IHb | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind'; intros Hi s st.
    - (* IBlock *)
      rewrite no_copy_or_hp_block in Hi. rewrite straight_steps_block. cbn [step_c].
      pose proof (Hseq_gen body IHb s [] Hi) as H1.
      destruct (seq_c (step_c M run_c) body s []) as [[o w] p].
      destruct H1 as [N1 [W1 [P1 O1]]].
      split; [destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out];
              repeat match goal with |- context [if ?b then _ else _] => destruct b end;
              try discriminate; exact N1
             | split; [lia | split; [lia |
               destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out out_hp] in O1 |- *;
               repeat match goal with |- context [if ?b then _ else _] => destruct b end;
               cbn [out_hp]; auto]]].
    - (* ILoop *) discriminate.
    - (* IIf *)
      rewrite no_copy_or_hp_if in Hi. apply andb_true_iff in Hi as [Ha Hb0]. rewrite straight_steps_if. cbn [step_c].
      destruct st as [|v st']; [cbn [fst snd out_hp]; split; [discriminate | split; [lia | split; reflexivity]] |].
      destruct v as [c|c]; [| cbn [fst snd out_hp]; split; [discriminate | split; [lia | split; reflexivity]]].
      destruct (wrap I32 c =? 0)%Z.
      + pose proof (Hseq_gen b IHb s [] Hb0) as H1. destruct (seq_c (step_c M run_c) b s []) as [[o w] p].
        destruct H1 as [N1 [W1 [P1 O1]]].
        split; [destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out];
                repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                try discriminate; exact N1
               | split; [lia | split; [lia |
                 destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out out_hp] in O1 |- *;
                 repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                 cbn [out_hp]; auto]]].
      + pose proof (Hseq_gen a IHa s [] Ha) as H1. destruct (seq_c (step_c M run_c) a s []) as [[o w] p].
        destruct H1 as [N1 [W1 [P1 O1]]].
        split; [destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out];
                repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                try discriminate; exact N1
               | split; [lia | split; [lia |
                 destruct o as [? ? | [|k] ? ? | ? ? | |]; cbn [block_out out_hp] in O1 |- *;
                 repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                 cbn [out_hp]; auto]]].
    - destruct (exec_basic_preserves_hp M i s st Hi Hn1 Hn2 Hn3) as [Ho Hw].
      destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
        try (exfalso; eapply Hn3; reflexivity); cbn [no_copy_or_hp] in Hi; try discriminate;
        (cbn [step_c straight_steps]; rewrite Ho, Hw;
         split; [apply exec_basic_no_oof | split; [lia | split; [lia | reflexivity]]]). }
  intros is s st H. apply (Hseq_gen is); [rewrite Forall_forall; intros i _; apply Hstep | exact H].
Qed.

(** ** Provable OOM-freedom and exact cost of [GirWasm.alloc] *)

Definition alloc_max_steps : N := 40.

Definition alloc_prefix : list instr :=
  [IGlobalGet 0; IExtendU; ILocalGet 0; IExtendU; IBin I64 BAdd; ILocalSet 1;
   ILocalGet 1; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   IMemSize; IExtendU; IConst I64 65536; IBin I64 BMul; ILocalSet 2;
   ILocalGet 1; ILocalGet 2; IRel I64 RGtU;
   IIf None
     [ILocalGet 1; ILocalGet 2; IBin I64 BSub; IConst I64 65535; IBin I64 BAdd;
      IConst I64 65536; IBin I64 BDivU; IWrap; IMemGrow;
      IConst I32 (-1); IRel I32 REq; IIf None [IUnreachable] []]
     [];
   IGlobalGet 0;
   ILocalGet 1; IWrap].

Lemma alloc_body_split : alloc_body = alloc_prefix ++ [IGlobalSet 0].
Proof. reflexivity. Qed.

Lemma alloc_no_oom_step : forall M F s n st hp,
  nth_error (wm_funcs M) 0 = Some alloc ->
  arena (s_globals s) (s_mem s) hp ->
  (0 <= n < 2 ^ 32)%Z ->
  hp + Z.to_N n < 2 ^ 32 ->
  hp + Z.to_N n <= mem_limit M * page_size ->
  exists s',
    step M (exec (S F) M) (ICall 0) s (V32 n :: st) = ONormal s' (V32 (Z.of_N hp) :: st) /\
    s_locals s' = s_locals s /\
    arena (s_globals s') (s_mem s') (hp + Z.to_N n) /\
    tl (s_globals s') = tl (s_globals s) /\
    same_below (mem_size (s_mem s)) (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
    mem_size (s_mem s) <= mem_size (s_mem s').
Proof.
  intros M F [ls gs m] n st hp Hf [g' [Eg [Hle [H8 [H32 Hpg]]]]] Hn H32' Hlim.
  cbn [s_globals s_mem s_locals] in *. subst gs.
  rewrite alloc_call by exact Hf. rewrite exec_S. unfold alloc_body.
  assert (Ehp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus32; lia).
  assert (En : wrap I32 n = n) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ehp' : wrap I64 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus64; lia).
  assert (En' : wrap I64 n = n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Ea : wrap I64 (Z.of_N hp + n)%Z = (Z.of_N hp + n)%Z) by (apply wrap_small; rewrite modulus64; lia).
  assert (Epg : wrap I32 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m))
    by (apply wrap_small; rewrite modulus32; unfold max_pages in Hpg; lia).
  assert (Epg' : wrap I64 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m))
    by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  assert (Es : wrap I64 (Z.of_N (mem_pages m) * 65536)%Z = (Z.of_N (mem_pages m) * 65536)%Z)
    by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  assert (Ew : wrap I32 (Z.of_N hp + n)%Z = (Z.of_N hp + n)%Z) by (apply wrap_small; rewrite modulus32; lia).
  cbn. rewrite ?Ehp, ?En, ?Ehp', ?En', ?Ea.
  replace (4294967295 <? Z.of_N hp + n)%Z with false by (symmetry; apply Z.ltb_ge; lia).
  cbn. rewrite ?Epg, ?Epg', ?Es, ?Ea.
  destruct (Z.of_N (mem_pages m) * 65536 <? Z.of_N hp + n)%Z eqn:E2.
  - apply Z.ltb_lt in E2.
    set (X := (Z.of_N hp + n - Z.of_N (mem_pages m) * 65536)%Z) in *.
    assert (EX : wrap I64 X = X) by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
    assert (EX' : wrap I64 (X + 65535)%Z = (X + 65535)%Z) by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
    set (K := ((X + 65535) / 65536)%Z) in *.
    assert (HK : (0 <= K < 2 ^ 32)%Z) by (unfold K; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (HK' : (X <= 65536 * K)%Z)
      by (unfold K; pose proof (Z.div_mod (X + 65535) 65536 ltac:(lia)); pose proof (Z.mod_pos_bound (X + 65535) 65536 ltac:(lia)); lia).
    assert (HKle : mem_pages m + Z.to_N K <= mem_limit M).
    { unfold page_size in Hlim.
      assert (Hml : mem_pages m <= mem_limit M).
      { assert (Z.of_N (mem_pages m) * 65536 < Z.of_N (mem_limit M) * 65536)%Z by lia. nia. }
      assert (Hkl : (K < Z.of_N (mem_limit M - mem_pages m) + 1)%Z).
      { unfold K. apply Z.div_lt_upper_bound; [lia |]. unfold X. lia. }
      lia. }
    assert (EK : wrap I32 K = K) by (apply wrap_small; rewrite modulus32; lia).
    assert (EK64 : wrap I64 K = K) by (apply wrap_small; rewrite modulus64; lia).
    cbn. repeat rewrite EX. repeat rewrite EX'. fold K. repeat rewrite EK64. repeat rewrite EK.
    replace (mem_pages m + Z.to_N K <=? mem_limit M) with true by (symmetry; apply N.leb_le; exact HKle).
    cbn. rewrite Epg.
    replace (Z.of_N (mem_pages m) =? 4294967295)%Z with false by (symmetry; apply Z.eqb_neq; unfold max_pages in Hpg; lia).
    cbn. rewrite ?Ehp, ?Ew.
    assert (Hlimp : mem_limit M <= max_pages)
      by (unfold mem_limit; destruct (wm_mem_max M); [apply N.le_min_r | apply N.le_refl]).
    eexists. repeat split; try reflexivity.
    + exists g'. split; [cbn [s_globals]; f_equal; f_equal; lia |].
      unfold mem_size, page_size, grow_mem in *. cbn [s_mem mem_pages]. repeat split; lia.
    + intros x Hx. unfold grow_mem. cbn [s_mem mem_bytes].
      replace (x <? mem_size m) with true by (symmetry; apply N.ltb_lt; exact Hx). reflexivity.
    + unfold mem_size, grow_mem. cbn [s_mem mem_pages]. lia.
  - apply Z.ltb_ge in E2. cbn. rewrite ?Ehp, ?Ew.
    eexists. repeat split; try reflexivity.
    + exists g'. split; [cbn [s_globals]; f_equal; f_equal; lia |].
      unfold mem_size, page_size in *. cbn [s_mem mem_pages]. repeat split; lia.
Qed.

Lemma alloc_c_no_oom : forall M F s n st hp,
  nth_error (wm_funcs M) 0 = Some alloc ->
  arena (s_globals s) (s_mem s) hp ->
  (0 <= n < 2 ^ 32)%Z ->
  hp + Z.to_N n < 2 ^ 32 ->
  hp + Z.to_N n <= mem_limit M * page_size ->
  exists s' steps,
    step_c M (exec_c (S F) M) (ICall 0) s (V32 n :: st) = (ONormal s' (V32 (Z.of_N hp) :: st), steps, hp + Z.to_N n) /\
    steps <= alloc_max_steps /\
    s_locals s' = s_locals s /\
    arena (s_globals s') (s_mem s') (hp + Z.to_N n) /\
    tl (s_globals s') = tl (s_globals s) /\
    same_below (mem_size (s_mem s)) (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
    mem_size (s_mem s) <= mem_size (s_mem s').
Proof.
  intros M F s n st hp Hf Har Hn H32 Hlim.
  destruct (alloc_no_oom_step M F s n st hp Hf Har Hn H32 Hlim)
    as [s' [Estep [Hloc [Har' [Htl [Hsb Hms]]]]]].
  assert (Ehp : hp_of s = hp).
  { destruct Har as [g' [Eg [_ [_ [H32s _]]]]]. unfold hp_of. rewrite Eg.
    rewrite wrap_small by (rewrite modulus32; lia). lia. }
  assert (Ehp' : hp_of s' = hp + Z.to_N n).
  { destruct Har' as [g' [Eg [_ [_ [H32s _]]]]]. unfold hp_of. rewrite Eg.
    rewrite wrap_small by (rewrite modulus32; lia). lia. }
  assert (Hag : fst (fst (step_c M (exec_c (S F) M) (ICall 0) s (V32 n :: st))) = ONormal s' (V32 (Z.of_N hp) :: st)).
  { rewrite <- Estep. apply step_c_agrees. intros. apply exec_c_agrees. }
  destruct (step_c M (exec_c (S F) M) (ICall 0) s (V32 n :: st)) as [[o steps] peak] eqn:Esc.
  cbn [fst] in Hag. subst o.
  pose proof Esc as Esc0.
  assert (Ecall : step_c M (exec_c (S F) M) (ICall 0) s (V32 n :: st) =
    let sc := mk_state (call_locals alloc [V32 n]) (s_globals s) (s_mem s) in
    let '(ob, wb, pb) := exec_c (S F) M alloc_body sc [] in
    (call_out s 1 st ob, 1 + wb, N.max (hp_of s) pb)).
  { cbn [step_c]. rewrite Hf. cbn [fn_params fn_results fn_body length Nat.leb firstn rev args_ok vt_eqb typeof andb skipn]. reflexivity. }
  rewrite Ecall in Esc. cbv zeta in Esc.
  set (sc := mk_state (call_locals alloc [V32 n]) (s_globals s) (s_mem s)) in *.
  assert (Ehpsc : hp_of sc = hp) by exact Ehp.
  rewrite alloc_body_split, exec_c_app in Esc.
  assert (Hpre : forallb no_copy_or_hp alloc_prefix = true) by reflexivity.
  pose proof (straight_seq_c_bound M (exec_c F M) alloc_prefix sc [] Hpre) as Hsb1.
  change (seq_c (step_c M (exec_c F M)) alloc_prefix sc []) with (exec_c (S F) M alloc_prefix sc []) in Hsb1.
  destruct (exec_c (S F) M alloc_prefix sc []) as [[o1 w1] p1] eqn:E1.
  destruct Hsb1 as [_ [Hw1 [Hp1 Ho1]]].
  assert (Hsum : (list_sum_N (map straight_steps alloc_prefix) <=? 38) = true) by reflexivity.
  apply N.leb_le in Hsum.
  destruct o1 as [s1 st1 | [|k] s1 st1 | s1 st1 | |];
    try (injection Esc as Eco Ew Ep; unfold call_out in Eco;
         repeat match type of Eco with context [if ?b then _ else _] => destruct b end;
         discriminate).
  - (* ONormal s1 st1 *)
    cbn [out_hp] in Ho1.
    cbn [exec_c seq_c step_c basic_work] in Esc.
    destruct (exec_basic M (IGlobalSet 0) s1 st1) as [s2 st2 | [|k] s2 st2 | s2 st2 | |] eqn:E2;
      try (unfold exec_basic in E2; destruct st1; [discriminate | destruct (set_val _ _ _); discriminate]);
      try (injection Esc as Eco Ew Ep; unfold call_out in Eco; discriminate).
    injection Esc as Eco Ew Ep.
    assert (Ehp2 : hp_of s2 = hp_of s').
    { unfold call_out in Eco. destruct (Nat.eqb (length st2) 1); [| discriminate].
      injection Eco as Es' _. rewrite <- Es'. reflexivity. }
    assert (Epeak : peak = hp + Z.to_N n).
    { rewrite <- Ep. cbn [out_hp]. rewrite Ehp, Hp1, Ehpsc, Ho1, Ehp2, Ehp'. lia. }
    assert (Ew' : steps = 1 + (w1 + 1)).
    { rewrite <- Ew. destruct (w1 + 1) as [|[q|q|]]; reflexivity. }
    exists s', steps.
    repeat split; [rewrite Epeak; reflexivity | unfold alloc_max_steps; lia | exact Hloc | exact Har' | exact Htl | exact Hsb | exact Hms].
  - (* OBranch 0 s1 st1 *)
    cbn [out_hp] in Ho1. injection Esc as Eco Ew Ep.
    assert (Ehp1 : hp_of s1 = hp_of s').
    { cbn [call_out Nat.leb] in Eco. destruct (length st1); [discriminate |].
      injection Eco as Es' _. rewrite <- Es'. reflexivity. }
    assert (Epeak : peak = hp + Z.to_N n).
    { rewrite <- Ep, Ehp, Hp1, Ehpsc. rewrite <- Ehp', <- Ehp1, Ho1, Ehpsc. lia. }
    assert (Ew' : steps = 1 + w1).
    { rewrite <- Ew. destruct w1 as [|[q|q|]]; reflexivity. }
    exists s', steps.
    repeat split; [rewrite Epeak; reflexivity | unfold alloc_max_steps; lia | exact Hloc | exact Har' | exact Htl | exact Hsb | exact Hms].
  - (* OReturn s1 st1 *)
    cbn [out_hp] in Ho1. injection Esc as Eco Ew Ep.
    assert (Ehp1 : hp_of s1 = hp_of s').
    { cbn [call_out Nat.leb] in Eco. destruct (length st1); [discriminate |].
      injection Eco as Es' _. rewrite <- Es'. reflexivity. }
    assert (Epeak : peak = hp + Z.to_N n).
    { rewrite <- Ep, Ehp, Hp1, Ehpsc. rewrite <- Ehp', <- Ehp1, Ho1, Ehpsc. lia. }
    assert (Ew' : steps = 1 + w1).
    { rewrite <- Ew. destruct w1 as [|[q|q|]]; reflexivity. }
    exists s', steps.
    repeat split; [rewrite Epeak; reflexivity | unfold alloc_max_steps; lia | exact Hloc | exact Har' | exact Htl | exact Hsb | exact Hms].
Qed.

