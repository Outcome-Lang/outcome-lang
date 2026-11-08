(** * Loops of the compiled code

    Every loop the compiler emits ([XFoldR], [XRange], [XWhile], [map_code],
    the output copies) has the shape [IBlock None [ILoop None body]]: the
    body runs on an empty operand stack, [br 0] re-enters the loop (the
    operand stack is dropped, so whatever the loop carries is in locals) and
    [br 1] leaves the block. WasmSub spends one unit of fuel on each
    re-entry.

    This file gives
    - [wpx]: a weakest precondition that also reads branches out of a
      sequence, with a parameter for what running out of fuel means (True:
      partial correctness, as [wp]; False: the code does not run out);
    - [wp_loop]: partial correctness of the loop from an invariant on
      states, at any fuel;
    - [wpx_loop_total]: with a measure bounded by [n] that every
      continuing iteration decreases, and a body that does not run out of
      fuel from [K] on, the loop does not run out of fuel from [K + n] on.

    Nothing here depends on [post] or on the memory representation. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import WasmSub GirWasm GirWasmAlloc GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** A weakest precondition with branches *)

Definition wpx (oof : Prop) (M : wmodule) (run : list instr -> state -> list val -> outcome) (code : list instr)
    (s : state) (st : list val) (P : state -> list val -> Prop) (B : nat -> state -> list val -> Prop) : Prop :=
  match seq (step M run) code s st with
  | ONormal s' st' => P s' st'
  | OBranch n s' st' => B n s' st'
  | OReturn _ _ => False
  | OTrap => True
  | OOutOfFuel => oof
  end.

Lemma wp_wpx : forall M run code s st P B, wp M run code s st P -> wpx True M run code s st P B.
Proof. intros. unfold wp, wpx in *. destruct (seq (step M run) code s st); auto; contradiction. Qed.

Lemma wpx_wp : forall M run code s st P,
  wpx True M run code s st P (fun _ _ _ => False) -> wp M run code s st P.
Proof. intros. unfold wp, wpx in *. destruct (seq (step M run) code s st); auto. Qed.

Lemma wpx_nil : forall oof M run s st P B, P s st -> wpx oof M run [] s st P B.
Proof. intros. exact H. Qed.

Lemma wpx_mono : forall (oof oof' : Prop) M run code s st (P P' : state -> list val -> Prop) (B B' : nat -> state -> list val -> Prop),
  (oof -> oof') -> (forall s' st', P s' st' -> P' s' st') -> (forall n s' st', B n s' st' -> B' n s' st') ->
  wpx oof M run code s st P B -> wpx oof' M run code s st P' B'.
Proof. intros. unfold wpx in *. destruct (seq (step M run) code s st); auto. Qed.

Lemma wpx_app : forall oof M run a b s st P B,
  wpx oof M run a s st (fun s1 st1 => wpx oof M run b s1 st1 P B) B -> wpx oof M run (a ++ b) s st P B.
Proof.
  intros oof M run a b s st P B H. unfold wpx in *. rewrite seq_app.
  destruct (seq (step M run) a s st); auto.
Qed.

Lemma wpx_cons : forall oof M run i rest s st P B,
  match step M run i s st with
  | ONormal s1 st1 => wpx oof M run rest s1 st1 P B
  | OBranch n s1 st1 => B n s1 st1
  | OReturn _ _ => False
  | OTrap => True
  | OOutOfFuel => oof
  end -> wpx oof M run (i :: rest) s st P B.
Proof. intros. unfold wpx. cbn [seq]. destruct (step M run i s st); auto. Qed.

Lemma wpx_br : forall oof M run n rest s st P (B : nat -> state -> list val -> Prop),
  B n s st -> wpx oof M run (IBr n :: rest) s st P B.
Proof. intros. apply wpx_cons. exact H. Qed.

Lemma wpx_brif : forall oof M run n rest s z st P (B : nat -> state -> list val -> Prop),
  (if wrap I32 z =? 0 then wpx oof M run rest s st P B else B n s st) ->
  wpx oof M run (IBrIf n :: rest) s (V32 z :: st) P B.
Proof. intros. apply wpx_cons. cbn [step exec_basic]. destruct (wrap I32 z =? 0); exact H. Qed.

Lemma wpx_trap : forall oof M run rest s st P B, wpx oof M run (IUnreachable :: rest) s st P B.
Proof. intros. apply wpx_cons. exact I. Qed.

(** Partial correctness of a prefix read by [wp]. *)
Lemma wpx_wp_app : forall M run a b s st P B,
  wp M run a s st (fun s1 st1 => wpx True M run b s1 st1 P B) -> wpx True M run (a ++ b) s st P B.
Proof. intros. apply wpx_app. apply wp_wpx. exact H. Qed.

(** Code with no loop and no call does not run out of fuel. *)
Lemma wpx_straight : forall oof M run code s st P B,
  forallb straight code = true -> wpx True M run code s st P B -> wpx oof M run code s st P B.
Proof.
  intros oof M run code s st P B Hs H. unfold wpx in *.
  pose proof (seq_straight_fuel M run code s st Hs).
  destruct (seq (step M run) code s st); auto. congruence.
Qed.

Lemma wp_straight_total : forall M run code s st P B,
  forallb straight code = true -> wp M run code s st P -> wpx False M run code s st P B.
Proof. intros. apply wpx_straight; [exact H |]. apply wp_wpx. exact H0. Qed.

(** ** The loop construct *)

Definition loop (body : list instr) : instr := IBlock None [ILoop None body].

Lemma step_loop : forall M run body s,
  step M run (ILoop None body) s [] =
  match seq (step M run) body s [] with
  | OBranch O s' _ => run [ILoop None body] s' []
  | o => block_out 0 [] o
  end.
Proof. reflexivity. Qed.

Lemma step_block_loop : forall M run body s st,
  step M run (loop body) s st =
  block_out 0 st (match step M run (ILoop None body) s [] with ONormal s' st' => ONormal s' st' | o => o end).
Proof. reflexivity. Qed.

Lemma exec_one : forall F M i s st,
  exec (S F) M [i] s st = match step M (exec F M) i s st with ONormal s' st' => ONormal s' st' | o => o end.
Proof. intros. rewrite exec_S. cbn [seq]. destruct (step M (exec F M) i s st); reflexivity. Qed.

(** What an iteration may do: re-enter with the invariant, or leave with
    the postcondition (by [br 1], or by falling off the end with an empty
    stack). *)
Definition lb (I Q : state -> Prop) (n : nat) (s' : state) (st' : list val) : Prop :=
  match n with O => I s' | 1%nat => Q s' | _ => False end.

Definition lnormal (Q : state -> Prop) (s' : state) (st' : list val) : Prop := st' = [] -> Q s'.

(** The inner [loop] from a state with the invariant. *)
Definition lout (oof : Prop) (Q : state -> Prop) (o : outcome) : Prop :=
  match o with
  | ONormal s' st' => st' = [] /\ Q s'
  | OBranch O s' _ => Q s'
  | OTrap => True
  | OOutOfFuel => oof
  | _ => False
  end.

(** Reading the whole construct from what its inner [loop] does. *)
Lemma wpx_loop_of : forall oof Q M run body s st rest (P : state -> list val -> Prop) (B : nat -> state -> list val -> Prop),
  lout oof Q (step M run (ILoop None body) s []) -> (forall s', Q s' -> wpx oof M run rest s' st P B) ->
  wpx oof M run (loop body :: rest) s st P B.
Proof.
  intros oof Q M run body s st rest P B Ho HQ. apply wpx_cons. rewrite step_block_loop.
  destruct (step M run (ILoop None body) s []) as [s1 st1 | [|k] s1 st1 | s1 st1 | |];
    cbn in Ho |- *; try contradiction; auto.
  all: try (destruct Ho as [-> Hq]; cbn; apply HQ, Hq).
Qed.

Lemma iloop_partial : forall M body (I Q : state -> Prop),
  (forall F s, I s -> wpx True M (exec F M) body s [] (lnormal Q) (lb I Q)) ->
  forall F s, I s -> lout True Q (step M (exec F M) (ILoop None body) s []).
Proof.
  intros M body I Q Hb F. induction F as [|F IH]; intros s Hs; rewrite step_loop;
    [specialize (Hb 0%nat s Hs) | specialize (Hb (S F) s Hs)]; unfold wpx in Hb;
    destruct (seq (step M _) body s []) as [s1 st1 | [|[|k]] s1 st1 | s1 st1 | |];
    cbn [block_out lout lb lnormal] in *; auto; try contradiction.
  all: try (destruct st1; cbn; [split; auto | exact Logic.I]).
  all: rewrite exec_one; specialize (IH s1 Hb).
  destruct (step M (exec F M) (ILoop None body) s1 []) as [? ? | [|?] ? ? | ? ? | |]; exact IH.
Qed.

(** Partial correctness: if every iteration from the invariant re-enters
    with it ([br 0]) or leaves with [Q] ([br 1], or the end of the body on
    an empty stack), or traps or runs out of fuel, then the loop leaves the
    operand stack as it was and ends in [Q], at any fuel. *)
Lemma wp_loop : forall M body (I Q : state -> Prop) F s st rest P,
  (forall F' s', I s' -> wpx True M (exec F' M) body s' [] (lnormal Q) (lb I Q)) ->
  I s -> (forall s', Q s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop body :: rest) s st P.
Proof.
  intros M body I Q F s st rest P Hb Hs HQ. apply wpx_wp. apply (wpx_loop_of True Q).
  - apply (iloop_partial M body I Q Hb F s Hs).
  - intros s' Hq. apply wp_wpx, HQ, Hq.
Qed.

Lemma wp_loop_only : forall M body (I Q : state -> Prop) F s st,
  (forall F' s', I s' -> wpx True M (exec F' M) body s' [] (lnormal Q) (lb I Q)) ->
  I s -> wp M (exec F M) [loop body] s st (fun s' st' => st' = st /\ Q s').
Proof.
  intros. eapply wp_loop; [exact H | exact H0 |]. intros s' Hq. split; [reflexivity | exact Hq].
Qed.

(** ** Fuel *)

(** An iteration that re-enters must decrease the measure [mu]. *)
Definition lbm (I Q : state -> Prop) (mu : state -> nat) (s : state) (n : nat) (s' : state) (st' : list val) : Prop :=
  match n with O => I s' /\ (mu s' < mu s)%nat | 1%nat => Q s' | _ => False end.

Lemma iloop_total : forall M body (I Q : state -> Prop) (mu : state -> nat) K,
  (forall F s, (K <= F)%nat -> I s -> wpx False M (exec F M) body s [] (lnormal Q) (lbm I Q mu s)) ->
  forall F s, I s -> (K + mu s <= F)%nat -> lout False Q (step M (exec F M) (ILoop None body) s []).
Proof.
  intros M body I Q mu K Hb F. induction F as [|F IH]; intros s Hs HF; rewrite step_loop;
    [specialize (Hb 0%nat s ltac:(lia) Hs) | specialize (Hb (S F) s ltac:(lia) Hs)]; unfold wpx in Hb;
    destruct (seq (step M _) body s []) as [s1 st1 | [|[|k]] s1 st1 | s1 st1 | |];
    cbn [block_out lout lbm lnormal] in *; auto; try contradiction.
  all: try (destruct st1; cbn; [split; auto | exact Logic.I]).
  all: try lia.
  destruct Hb as [Hs1 Hlt]. rewrite exec_one. specialize (IH s1 Hs1 ltac:(lia)).
    destruct (step M (exec F M) (ILoop None body) s1 []) as [? ? | [|?] ? ? | ? ? | |]; exact IH.
Qed.

(** Total: the loop does not run out of fuel when the fuel covers the
    body's own need [K] plus one re-entry per unit of the measure. *)
Lemma wpx_loop_total : forall M body (I Q : state -> Prop) (mu : state -> nat) K F s st rest P B,
  (forall F' s', (K <= F')%nat -> I s' -> wpx False M (exec F' M) body s' [] (lnormal Q) (lbm I Q mu s')) ->
  I s -> (K + mu s <= F)%nat -> (forall s', Q s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop body :: rest) s st P B.
Proof.
  intros M body I Q mu K F s st rest P B Hb Hs HF HQ. apply (wpx_loop_of False Q); [| exact HQ].
  apply (iloop_total M body I Q mu K Hb F s Hs HF).
Qed.

(** With a bound [n] on the measure over the invariant: fuel [K + n]
    suffices from every state with the invariant. *)
Lemma loop_fuel : forall M body (I Q : state -> Prop) (mu : state -> nat) K n F s st,
  (forall F' s', (K <= F')%nat -> I s' -> wpx False M (exec F' M) body s' [] (lnormal Q) (lbm I Q mu s')) ->
  (forall s', I s' -> (mu s' <= n)%nat) -> I s -> (K + n <= F)%nat ->
  step M (exec F M) (loop body) s st <> OOutOfFuel.
Proof.
  intros M body I Q mu K n F s st Hb Hn Hs HF.
  pose proof (wpx_loop_total M body I Q mu K F s st [] (fun _ _ => True) (fun _ _ _ => True) Hb Hs
                ltac:(specialize (Hn s Hs); lia) (fun s' _ => Logic.I)) as W.
  unfold wpx in W. cbn [seq] in W. destruct (step M (exec F M) (loop body) s st); try discriminate; contradiction.
Qed.

(** Both at once: partial correctness at every fuel, and at fuel [K + n]
    no running out (a trap is still allowed). *)
Lemma loop_total_ends : forall M body (I Q : state -> Prop) (mu : state -> nat) K F s st,
  (forall F' s', (K <= F')%nat -> I s' -> wpx False M (exec F' M) body s' [] (lnormal Q) (lbm I Q mu s')) ->
  I s -> (K + mu s <= F)%nat ->
  match step M (exec F M) (loop body) s st with
  | ONormal s' st' => st' = st /\ Q s'
  | OTrap => True
  | _ => False
  end.
Proof.
  intros M body I Q mu K F s st Hb Hs HF.
  pose proof (wpx_loop_total M body I Q mu K F s st [] (fun s' st' => st' = st /\ Q s') (fun _ _ _ => False) Hb Hs HF)
    as W.
  assert (W' : wpx False M (exec F M) (loop body :: []) s st (fun s' st' => st' = st /\ Q s') (fun _ _ _ => False)).
  { apply W. intros s' Hq. split; [reflexivity | exact Hq]. }
  unfold wpx in W'. cbn [seq] in W'. destruct (step M (exec F M) (loop body) s st); auto.
Qed.

(** ** Indexed invariants

    The loops carry their state in locals, which the invariant relates to
    the abstract loop state; the forms below index the invariant by a
    number instead of asking for a measure on states: [R m s] with [m] the
    re-entries still allowed (total), or [R j s] with [j] the iterations
    done (partial, and total with a bound [N]). This is how GIR's loops are
    read: [XFoldR] by the suffix left, [XRange] and [XWhile] by the rounds
    done. *)

Definition lbi (R : nat -> state -> Prop) (Q : state -> Prop) (m : nat) (n : nat) (s' : state) (st' : list val) : Prop :=
  match n with O => exists m', (m' < m)%nat /\ R m' s' | 1%nat => Q s' | _ => False end.

Lemma iloop_total_idx : forall M body (R : nat -> state -> Prop) (Q : state -> Prop) K,
  (forall F m s, (K <= F)%nat -> R m s -> wpx False M (exec F M) body s [] (lnormal Q) (lbi R Q m)) ->
  forall F m s, R m s -> (K + m <= F)%nat -> lout False Q (step M (exec F M) (ILoop None body) s []).
Proof.
  intros M body R Q K Hb F. induction F as [|F IH]; intros m s Hs HF; rewrite step_loop;
    [specialize (Hb 0%nat m s ltac:(lia) Hs) | specialize (Hb (S F) m s ltac:(lia) Hs)]; unfold wpx in Hb;
    destruct (seq (step M _) body s []) as [s1 st1 | [|[|k]] s1 st1 | s1 st1 | |];
    cbn [block_out lout lbi lnormal] in *; auto; try contradiction.
  all: try (destruct st1; cbn; [split; auto | exact Logic.I]).
  all: try (destruct Hb as [m' [Hlt _]]; lia).
  destruct Hb as [m' [Hlt Hs1]]. rewrite exec_one. specialize (IH m' s1 Hs1 ltac:(lia)).
  destruct (step M (exec F M) (ILoop None body) s1 []) as [? ? | [|?] ? ? | ? ? | |]; exact IH.
Qed.

Lemma wpx_loop_total_idx : forall M body (R : nat -> state -> Prop) (Q : state -> Prop) K F m s st rest P B,
  (forall F' m' s', (K <= F')%nat -> R m' s' -> wpx False M (exec F' M) body s' [] (lnormal Q) (lbi R Q m')) ->
  R m s -> (K + m <= F)%nat -> (forall s', Q s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop body :: rest) s st P B.
Proof.
  intros M body R Q K F m s st rest P B Hb Hs HF HQ. apply (wpx_loop_of False Q); [| exact HQ].
  apply (iloop_total_idx M body R Q K Hb F m s Hs HF).
Qed.

(** Counting up: [R j s] after [j] iterations; a re-entry goes from [j] to
    [S j] and is allowed only below [N]. *)
Definition lbc (R : nat -> state -> Prop) (Q : state -> Prop) (N j : nat) (n : nat) (s' : state) (st' : list val) : Prop :=
  match n with O => (j < N)%nat /\ R (S j) s' | 1%nat => Q s' | _ => False end.

Lemma wp_loop_count : forall M body (R : nat -> state -> Prop) (Q : state -> Prop) N F j s st rest P,
  (forall F' j' s', R j' s' -> wpx True M (exec F' M) body s' [] (lnormal Q) (lbc R Q N j')) ->
  R j s -> (forall s', Q s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop body :: rest) s st P.
Proof.
  intros M body R Q N F j s st rest P Hb Hs HQ.
  apply (wp_loop M body (fun s' => exists j', R j' s') Q); [| exists j; exact Hs | exact HQ].
  intros F' s' [j' Hj]. eapply wpx_mono; [| | | apply (Hb F' j' s' Hj)]; auto.
  intros [|[|k]] s1 st1; cbn; [intros [_ H]; eauto | auto | auto].
Qed.

Lemma wpx_loop_total_count : forall M body (R : nat -> state -> Prop) (Q : state -> Prop) K N F j s st rest P B,
  (forall F' j' s', (K <= F')%nat -> R j' s' -> wpx False M (exec F' M) body s' [] (lnormal Q) (lbc R Q N j')) ->
  R j s -> (K + (N - j) <= F)%nat -> (forall s', Q s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop body :: rest) s st P B.
Proof.
  intros M body R Q K N F j s st rest P B Hb Hs HF HQ.
  apply (wpx_loop_total_idx M body (fun m s' => exists j', m = (N - j')%nat /\ R j' s') Q K F (N - j)%nat);
    [| exists j; auto | exact HF | exact HQ].
  intros F' m s' HK [j' [-> Hj]]. eapply wpx_mono; [| | | apply (Hb F' j' s' HK Hj)]; auto.
  intros [|[|k]] s1 st1; cbn; auto. intros [Hlt H]. exists (N - S j')%nat. split; [lia | eauto].
Qed.

Print Assumptions wp_loop.
Print Assumptions wp_loop_only.
Print Assumptions wpx_loop_total.
Print Assumptions loop_fuel.
Print Assumptions loop_total_ends.
Print Assumptions iloop_total_idx.
Print Assumptions wpx_loop_total_idx.
Print Assumptions wp_loop_count.
Print Assumptions wpx_loop_total_count.
