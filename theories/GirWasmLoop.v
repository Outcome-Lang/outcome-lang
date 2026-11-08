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

    Nothing here depends on [post] or on the memory representation
    ([GirWasmFrag] is imported only for its lemmas on locals). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag.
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

(** ** Guarded loops

    Every loop body the compiler emits starts with a guard that pushes one
    i32 and leaves the loop when it is nonzero ([br_if 1]), and ends with
    [br 0]. *)

Definition wpt (M : wmodule) (run : list instr -> state -> list val -> outcome) (code : list instr)
    (s : state) (st : list val) (P : state -> list val -> Prop) : Prop :=
  wpx False M run code s st P (fun _ _ _ => False).

Lemma wpt_wp : forall M run code s st P, wpt M run code s st P -> wp M run code s st P.
Proof. intros. unfold wpt, wpx, wp in *. destruct (seq (step M run) code s st); auto. Qed.

Lemma wpt_app : forall M run a b s st P,
  wpt M run a s st (fun s1 st1 => wpt M run b s1 st1 P) -> wpt M run (a ++ b) s st P.
Proof. intros. apply wpx_app. exact H. Qed.

Lemma wpt_wpx : forall M run code s st P (B : nat -> state -> list val -> Prop),
  wpt M run code s st P -> wpx False M run code s st P B.
Proof. intros. eapply wpx_mono; [| | | exact H]; auto. intros _ _ _ []. Qed.

Lemma wpx_wpt_app : forall M run a b s st P B,
  wpt M run a s st (fun s1 st1 => wpx False M run b s1 st1 P B) -> wpx False M run (a ++ b) s st P B.
Proof. intros. apply wpx_app. apply wpt_wpx. exact H. Qed.

(** More fuel keeps an outcome that did not run out. *)
Lemma wpx_fuel_mono : forall M F F' code s st P B, (F <= F')%nat ->
  wpx False M (exec F M) code s st P B -> wpx False M (exec F' M) code s st P B.
Proof.
  intros M F F' code s st P B L H. unfold wpx in *.
  assert (N : seq (step M (exec F M)) code s st <> OOutOfFuel)
    by (destruct (seq (step M (exec F M)) code s st); try discriminate; contradiction).
  rewrite (seq_agree (step M (exec F M)) (step M (exec F' M)) code); [exact H | | exact N].
  apply Forall_forall. intros i _ s0 st0 Hi. apply step_mono; assumption.
Qed.

Lemma wpt_fuel_mono : forall M F F' code s st P, (F <= F')%nat ->
  wpt M (exec F M) code s st P -> wpt M (exec F' M) code s st P.
Proof. intros. apply (wpx_fuel_mono M F F'); assumption. Qed.

(** What a guard leaves: one i32; zero continues ([mid] then [br 0]) and
    must step the index, nonzero leaves with [Q]. *)
Definition gpost (Q : state -> Prop) (cont : state -> Prop) (s1 : state) (st1 : list val) : Prop :=
  exists z, st1 = [V32 z] /\ if wrap I32 z =? 0 then cont s1 else Q s1.

Lemma wp_guarded_loop : forall M guard mid (R : nat -> state -> Prop) (Q : state -> Prop) N F j s st rest P,
  (forall F' j' s', R j' s' -> wp M (exec F' M) guard s' []
     (gpost Q (fun s1 => (j' < N)%nat /\ wp M (exec F' M) mid s1 [] (fun s2 _ => R (S j') s2)))) ->
  R j s -> (forall s', Q s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop (guard ++ IBrIf 1 :: mid ++ [IBr 0]) :: rest) s st P.
Proof.
  intros M guard mid R Q N F j s st rest P Hg Hs HQ.
  apply (wp_loop_count M _ R Q N F j s st rest P); [| exact Hs | exact HQ].
  intros F' j' s' Hr. apply wpx_wp_app. eapply wp_mono; [| apply Hg; exact Hr].
  intros s1 st1 [z [-> Hz]]. apply wpx_brif. destruct (wrap I32 z =? 0).
  - destruct Hz as [Hlt Hm]. apply wpx_wp_app. eapply wp_mono; [| exact Hm].
    intros s2 st2 Hs2. apply wpx_br. cbn. auto.
  - exact Hz.
Qed.

Lemma wpx_guarded_loop_total : forall M guard mid (R : nat -> state -> Prop) (Q : state -> Prop) K N F j s st rest P B,
  (forall F' j' s', (K <= F')%nat -> R j' s' -> wpt M (exec F' M) guard s' []
     (gpost Q (fun s1 => (j' < N)%nat /\ wpt M (exec F' M) mid s1 [] (fun s2 _ => R (S j') s2)))) ->
  R j s -> (K + (N - j) <= F)%nat -> (forall s', Q s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop (guard ++ IBrIf 1 :: mid ++ [IBr 0]) :: rest) s st P B.
Proof.
  intros M guard mid R Q K N F j s st rest P B Hg Hs HF HQ.
  apply (wpx_loop_total_count M _ R Q K N F j s st rest P B); [| exact Hs | exact HF | exact HQ].
  intros F' j' s' HK Hr. apply wpx_wpt_app. eapply wpx_mono; [| | | apply Hg; [exact HK | exact Hr]]; auto.
  intros s1 st1 [z [-> Hz]]. apply wpx_brif. destruct (wrap I32 z =? 0).
  - destruct Hz as [Hlt Hm]. apply wpx_wpt_app. eapply wpx_mono; [| | | exact Hm]; auto.
    intros s2 st2 Hs2. apply wpx_br. cbn. auto.
  - exact Hz.
Qed.

(** ** Arithmetic on locals *)

Definition lv (s : state) (k : nat) (v : val) : Prop := nth_error (s_locals s) k = Some v.

Definition setl (s : state) (k : nat) (v : val) : state := with_locals s (lset (s_locals s) k [v]).

Lemma lv_setl_same : forall s k v w, lv s k w -> lv (setl s k v) k v.
Proof.
  intros s k v w H. unfold lv, setl in *. cbn. apply nth_error_lset1_same. apply nth_error_Some. congruence.
Qed.

Lemma lv_setl_other : forall s k v w i u, lv s k w -> i <> k -> lv s i u -> lv (setl s k v) i u.
Proof.
  intros s k v w i u H D Hi. unfold lv, setl in *. cbn. rewrite nth_error_lset1_other; [exact Hi | | exact D].
  apply nth_error_Some. congruence.
Qed.

Lemma setl_globals : forall s k v, s_globals (setl s k v) = s_globals s.
Proof. reflexivity. Qed.

Lemma setl_mem : forall s k v, s_mem (setl s k v) = s_mem s.
Proof. reflexivity. Qed.

Lemma wp_lset' : forall M run k rest s st P v w, lv s k w -> typeof w = typeof v ->
  wp M run rest (setl s k v) st P -> wp M run (ILocalSet k :: rest) s (v :: st) P.
Proof. intros. eapply wp_lset; eauto. Qed.

Lemma modulus_pos : forall t, 0 < modulus t.
Proof. intros []; reflexivity. Qed.

Lemma wrap_wrap : forall t z, wrap t (wrap t z) = wrap t z.
Proof. intros. unfold wrap. apply Z.mod_mod. pose proof (modulus_pos t). lia. Qed.

Lemma wrap_sub_l : forall t x y, wrap t (wrap t x - y) = wrap t (x - y).
Proof. intros. unfold wrap. apply Zminus_mod_idemp_l. Qed.

Lemma wrap_sub_r : forall t x y, wrap t (x - wrap t y) = wrap t (x - y).
Proof. intros. unfold wrap. apply Zminus_mod_idemp_r. Qed.

Lemma wrap_add_l : forall t x y, wrap t (wrap t x + y) = wrap t (x + y).
Proof. intros. unfold wrap. apply Zplus_mod_idemp_l. Qed.

Lemma wrap_add_r : forall t x y, wrap t (x + wrap t y) = wrap t (x + y).
Proof. intros. unfold wrap. apply Zplus_mod_idemp_r. Qed.

Lemma wrap32_small : forall z, 0 <= z < 2 ^ 32 -> wrap I32 z = z.
Proof. intros. unfold wrap. apply Z.mod_small. exact H. Qed.

Lemma in_range_signed : forall a b, in_range a = true -> in_range b = true ->
  (signed I64 (wrap I64 (wrap I64 a)) <=? signed I64 (wrap I64 (wrap I64 b))) = (a <=? b).
Proof. intros. rewrite !wrap_wrap, !wrap_signed64 by assumption. reflexivity. Qed.

Ltac wsimp := repeat (rewrite ?wrap_wrap, ?wrap_sub_l, ?wrap_sub_r, ?wrap_add_l, ?wrap_add_r).

(** [kk <= klo] on i64 locals holding GIR integers. *)
Lemma wp_le64 : forall M run kk klo a l s (P : state -> list val -> Prop),
  in_range a = true -> in_range l = true -> lv s kk (V64 (wrap I64 a)) -> lv s klo (V64 (wrap I64 l)) ->
  P s [V32 (if a <=? l then 1 else 0)] ->
  wp M run [ILocalGet kk; ILocalGet klo; IRel I64 RLeS] s [] P.
Proof.
  intros M run kk klo a l s P Ha Hl Hk Ho HP.
  apply wp_lget with (w := V64 (wrap I64 a)); [exact Hk |].
  apply wp_lget with (w := V64 (wrap I64 l)); [exact Ho |].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val]. rewrite in_range_signed by assumption. exact HP.
Qed.

(** [k := k - 1] on an i64 local. *)
Lemma wp_dec64 : forall M run k a s st rest P,
  lv s k (V64 (wrap I64 a)) ->
  wp M run rest (setl s k (V64 (wrap I64 (a - 1)))) st P ->
  wp M run ([ILocalGet k; IConst I64 1; IBin I64 BSub; ILocalSet k] ++ rest) s st P.
Proof.
  intros M run k a s st rest P Hk H. cbn [app].
  apply wp_lget with (w := V64 (wrap I64 a)); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  eapply (wp_lset' M run k rest s st P _ (V64 (wrap I64 a)) Hk); [reflexivity |].
  replace (wrap I64 (wrap I64 (wrap I64 (wrap I64 a) - wrap I64 (wrap I64 1)))) with (wrap I64 (a - 1))
    by (wsimp; reflexivity).
  exact H.
Qed.

(** [k := k - 1] on an i32 local holding a positive count. *)
Lemma wp_dec32 : forall M run k (n : nat) s st rest P,
  lv s k (V32 (Z.of_nat (S n))) -> (Z.of_nat (S n) < 2 ^ 32) ->
  wp M run rest (setl s k (V32 (Z.of_nat n))) st P ->
  wp M run ([ILocalGet k; IConst I32 1; IBin I32 BSub; ILocalSet k] ++ rest) s st P.
Proof.
  intros M run k n s st rest P Hk Hn H. cbn [app].
  apply wp_lget with (w := V32 (Z.of_nat (S n))); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  eapply (wp_lset' M run k rest s st P _ (V32 (Z.of_nat (S n))) Hk); [reflexivity |].
  match goal with |- wp _ _ _ (setl _ _ (V32 ?x)) _ _ => replace x with (Z.of_nat n)
    by (wsimp; change (wrap I32 1) with 1; rewrite wrap32_small; lia) end.
  exact H.
Qed.

(** [k := k + 1] on an i32 local holding a count below [2^32 - 1]. *)
Lemma wp_inc32 : forall M run k (n : nat) s st rest P,
  lv s k (V32 (Z.of_nat n)) -> (Z.of_nat (S n) < 2 ^ 32) ->
  wp M run rest (setl s k (V32 (Z.of_nat (S n)))) st P ->
  wp M run ([ILocalGet k; IConst I32 1; IBin I32 BAdd; ILocalSet k] ++ rest) s st P.
Proof.
  intros M run k n s st rest P Hk Hn H. cbn [app].
  apply wp_lget with (w := V32 (Z.of_nat n)); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  eapply (wp_lset' M run k rest s st P _ (V32 (Z.of_nat n)) Hk); [reflexivity |].
  match goal with |- wp _ _ _ (setl _ _ (V32 ?x)) _ _ => replace x with (Z.of_nat (S n))
    by (wsimp; change (wrap I32 1) with 1; rewrite wrap32_small; lia) end.
  exact H.
Qed.

(** [k == 0] on an i32 count. *)
Lemma wp_eqz32 : forall M run k (n : nat) s (P : state -> list val -> Prop),
  lv s k (V32 (Z.of_nat n)) -> (Z.of_nat n < 2 ^ 32) ->
  P s [V32 (if Nat.eqb n 0 then 1 else 0)] ->
  wp M run [ILocalGet k; IEqz I32] s [] P.
Proof.
  intros M run k n s P Hk Hn HP.
  apply wp_lget with (w := V32 (Z.of_nat n)); [exact Hk |].
  apply wp_cons. cbn [step exec_basic as_t bool_val]. rewrite wrap32_small by lia.
  replace (Z.of_nat n =? 0) with (Nat.eqb n 0) by (destruct n; reflexivity). exact HP.
Qed.

(** [ki == kn] on i32 counts. *)
Lemma wp_eq32 : forall M run ki kn (i n : nat) s (P : state -> list val -> Prop),
  lv s ki (V32 (Z.of_nat i)) -> lv s kn (V32 (Z.of_nat n)) -> (Z.of_nat i < 2 ^ 32) -> (Z.of_nat n < 2 ^ 32) ->
  P s [V32 (if Nat.eqb i n then 1 else 0)] ->
  wp M run [ILocalGet ki; ILocalGet kn; IRel I32 REq] s [] P.
Proof.
  intros M run ki kn i n s P Hi Hn Li Ln HP.
  apply wp_lget with (w := V32 (Z.of_nat i)); [exact Hi |].
  apply wp_lget with (w := V32 (Z.of_nat n)); [exact Hn |].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val]. rewrite !wrap32_small by lia.
  replace (Z.of_nat i =? Z.of_nat n) with (Nat.eqb i n)
    by (symmetry; destruct (Nat.eqb_spec i n); [subst; apply Z.eqb_refl | apply Z.eqb_neq; lia]).
  exact HP.
Qed.

(** ** The counter loops of [cexp]

    Each lemma takes the loop as [cexp] emits it, with the part of the body
    that depends on the program ([body_rest]: the element's load, the
    body's code, the accumulator's store) given by a hypothesis on states,
    and an invariant [A j s] after [j] iterations that the caller chooses
    (for the simulation: the GIR environment, the arena, and the
    accumulator holding the loop's value after [j] rounds). *)

Lemma in_range_between : forall a b x, in_range a = true -> in_range b = true -> a <= x <= b -> in_range x = true.
Proof.
  unfold in_range. intros a b x Ha Hb Hx.
  apply andb_true_iff in Ha as [H1 H2]. apply andb_true_iff in Hb as [H3 H4].
  apply Z.leb_le in H1, H2, H3, H4. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma if_wrap1 : forall (A B : Prop), (if wrap I32 1 =? 0 then A else B) = B.
Proof. reflexivity. Qed.

Lemma if_wrap0 : forall (A B : Prop), (if wrap I32 0 =? 0 then A else B) = A.
Proof. reflexivity. Qed.

(** [XRange]'s general loop: the index local [kk] counts down from [h] to
    [l] (local [klo]); round [j] (from 0) runs the body at index
    [h - (j + 1)], as [Gir]'s [go (S j)] does. *)
Lemma wp_range_loop : forall M kk klo l h body_rest (A : nat -> state -> Prop) F s st rest P,
  in_range l = true -> in_range h = true -> kk <> klo ->
  (forall F' j s', (j < Z.to_nat (h - l))%nat -> A j s' ->
     lv s' kk (V64 (wrap I64 (h - Z.of_nat j))) -> lv s' klo (V64 (wrap I64 l)) ->
     wp M (exec F' M) body_rest (setl s' kk (V64 (wrap I64 (h - Z.of_nat (S j))))) []
        (fun s2 _ => A (S j) s2 /\ lv s2 kk (V64 (wrap I64 (h - Z.of_nat (S j)))) /\ lv s2 klo (V64 (wrap I64 l)))) ->
  A O s -> lv s kk (V64 (wrap I64 h)) -> lv s klo (V64 (wrap I64 l)) ->
  (forall s', A (Z.to_nat (h - l)) s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop ([ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
                          ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++ body_rest ++ [IBr 0]) :: rest) s st P.
Proof.
  intros M kk klo l h body_rest A F s st rest P Hl Hh D HB HA Hk Ho HQ.
  set (N := Z.to_nat (h - l)).
  apply (wp_guarded_loop M [ILocalGet kk; ILocalGet klo; IRel I64 RLeS]
           ([ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++ body_rest)
           (fun j s' => (j <= N)%nat /\ A j s' /\ lv s' kk (V64 (wrap I64 (h - Z.of_nat j))) /\ lv s' klo (V64 (wrap I64 l)))
           (A N) N F 0%nat s st rest P).
  - intros F' j s' [Hj [Ha [Hk' Ho']]].
    assert (Hr : in_range (h - Z.of_nat j) = true).
    { destruct (Z_le_gt_dec h l) as [L | L].
      - assert (j = O) by (unfold N in Hj; lia). subst j. rewrite Z.sub_0_r. exact Hh.
      - apply (in_range_between l h); [exact Hl | exact Hh | unfold N in Hj; lia]. }
    apply (wp_le64 M _ kk klo (h - Z.of_nat j) l s' _ Hr Hl Hk' Ho').
    eexists. split; [reflexivity |].
    destruct (h - Z.of_nat j <=? l) eqn:E.
    + rewrite if_wrap1. apply Z.leb_le in E.
      replace N with j by (unfold N in *; lia). exact Ha.
    + rewrite if_wrap0. apply Z.leb_gt in E.
      split; [unfold N; lia |].
      apply (wp_dec64 M _ kk (h - Z.of_nat j) s' [] body_rest _ Hk').
      replace (h - Z.of_nat j - 1) with (h - Z.of_nat (S j)) by lia.
      eapply wp_mono; [| apply HB; [unfold N in *; lia | exact Ha | exact Hk' | exact Ho']].
      intros s2 _ [Ha2 [Hk2 Ho2]]. split; [unfold N in *; lia |]. auto.
  - split; [lia |]. split; [exact HA |]. split; [rewrite Z.sub_0_r; exact Hk | exact Ho].
  - exact HQ.
Qed.

(** The same, total: a body that does not run out of fuel from [K] on
    gives a loop that does not from [K + (h - l)] on. *)
Lemma wpx_range_loop_total : forall M kk klo l h body_rest (A : nat -> state -> Prop) K F s st rest P B,
  in_range l = true -> in_range h = true -> kk <> klo ->
  (forall F' j s', (K <= F')%nat -> (j < Z.to_nat (h - l))%nat -> A j s' ->
     lv s' kk (V64 (wrap I64 (h - Z.of_nat j))) -> lv s' klo (V64 (wrap I64 l)) ->
     wpt M (exec F' M) body_rest (setl s' kk (V64 (wrap I64 (h - Z.of_nat (S j))))) []
        (fun s2 _ => A (S j) s2 /\ lv s2 kk (V64 (wrap I64 (h - Z.of_nat (S j)))) /\ lv s2 klo (V64 (wrap I64 l)))) ->
  A O s -> lv s kk (V64 (wrap I64 h)) -> lv s klo (V64 (wrap I64 l)) -> (K + Z.to_nat (h - l) <= F)%nat ->
  (forall s', A (Z.to_nat (h - l)) s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop ([ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
                          ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++ body_rest ++ [IBr 0]) :: rest) s st P B.
Proof.
  intros M kk klo l h body_rest A K F s st rest P B Hl Hh D HB HA Hk Ho HF HQ.
  set (N := Z.to_nat (h - l)) in *.
  apply (wpx_guarded_loop_total M [ILocalGet kk; ILocalGet klo; IRel I64 RLeS]
           ([ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++ body_rest)
           (fun j s' => (j <= N)%nat /\ A j s' /\ lv s' kk (V64 (wrap I64 (h - Z.of_nat j))) /\ lv s' klo (V64 (wrap I64 l)))
           (A N) K N F 0%nat s st rest P B).
  - intros F' j s' HK [Hj [Ha [Hk' Ho']]].
    assert (Hr : in_range (h - Z.of_nat j) = true).
    { destruct (Z_le_gt_dec h l) as [L | L].
      - assert (j = O) by (unfold N in Hj; lia). subst j. rewrite Z.sub_0_r. exact Hh.
      - apply (in_range_between l h); [exact Hl | exact Hh | unfold N in Hj; lia]. }
    apply wp_straight_total; [reflexivity |].
    apply (wp_le64 M _ kk klo (h - Z.of_nat j) l s' _ Hr Hl Hk' Ho').
    eexists. split; [reflexivity |].
    destruct (h - Z.of_nat j <=? l) eqn:E.
    + rewrite if_wrap1. apply Z.leb_le in E.
      replace N with j by (unfold N in *; lia). exact Ha.
    + rewrite if_wrap0. apply Z.leb_gt in E.
      split; [unfold N; lia |].
      apply wpt_app. apply wp_straight_total; [reflexivity |].
      apply (wp_dec64 M _ kk (h - Z.of_nat j) s' [] [] _ Hk'). unfold wp. cbn [seq].
      replace (h - Z.of_nat j - 1) with (h - Z.of_nat (S j)) by lia.
      eapply wpx_mono; [| | | apply HB; [exact HK | unfold N in *; lia | exact Ha | exact Hk' | exact Ho']]; auto.
      intros s2 _ [Ha2 [Hk2 Ho2]]. split; [unfold N in *; lia |]. auto.
  - split; [lia |]. split; [exact HA |]. split; [rewrite Z.sub_0_r; exact Hk | exact Ho].
  - lia.
  - exact HQ.
Qed.

(** The count-down loop of [XFoldR] (over an input array, and the second
    loop over a list's cells): local [kn] (i32) goes from [n] down to 0;
    round [j] runs the body with [kn = n - (j + 1)] (the element of index
    [n - (j + 1)]: [GirWasm]'s fold goes from the last element to the
    first). *)
Lemma wp_down_loop : forall M kn (n : nat) body_rest (A : nat -> state -> Prop) F s st rest P,
  (Z.of_nat n < 2 ^ 32) ->
  (forall F' j s', (j < n)%nat -> A j s' -> lv s' kn (V32 (Z.of_nat (n - j))) ->
     wp M (exec F' M) body_rest (setl s' kn (V32 (Z.of_nat (n - S j)))) []
        (fun s2 _ => A (S j) s2 /\ lv s2 kn (V32 (Z.of_nat (n - S j))))) ->
  A O s -> lv s kn (V32 (Z.of_nat n)) ->
  (forall s', A n s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop ([ILocalGet kn; IEqz I32; IBrIf 1;
                          ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body_rest ++ [IBr 0]) :: rest) s st P.
Proof.
  intros M kn n body_rest A F s st rest P Hn HB HA Hk HQ.
  apply (wp_guarded_loop M [ILocalGet kn; IEqz I32]
           ([ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body_rest)
           (fun j s' => (j <= n)%nat /\ A j s' /\ lv s' kn (V32 (Z.of_nat (n - j))))
           (A n) n F 0%nat s st rest P).
  - intros F' j s' [Hj [Ha Hk']].
    apply (wp_eqz32 M _ kn (n - j) s' _ Hk' ltac:(lia)).
    eexists. split; [reflexivity |].
    destruct (Nat.eqb (n - j) 0) eqn:E.
    + rewrite if_wrap1. apply Nat.eqb_eq in E. replace n with j by lia. exact Ha.
    + rewrite if_wrap0. apply Nat.eqb_neq in E.
      split; [lia |].
      replace (n - j)%nat with (S (n - S j)) in Hk' by lia.
      apply (wp_dec32 M _ kn (n - S j) s' [] body_rest _ Hk' ltac:(lia)).
      eapply wp_mono; [| apply HB; [lia | exact Ha | replace (n - j)%nat with (S (n - S j)) by lia; exact Hk']].
      intros s2 _ [Ha2 Hk2]. split; [lia |]. auto.
  - split; [lia |]. split; [exact HA |]. rewrite Nat.sub_0_r. exact Hk.
  - exact HQ.
Qed.

Lemma wpx_down_loop_total : forall M kn (n : nat) body_rest (A : nat -> state -> Prop) K F s st rest P B,
  (Z.of_nat n < 2 ^ 32) ->
  (forall F' j s', (K <= F')%nat -> (j < n)%nat -> A j s' -> lv s' kn (V32 (Z.of_nat (n - j))) ->
     wpt M (exec F' M) body_rest (setl s' kn (V32 (Z.of_nat (n - S j)))) []
        (fun s2 _ => A (S j) s2 /\ lv s2 kn (V32 (Z.of_nat (n - S j))))) ->
  A O s -> lv s kn (V32 (Z.of_nat n)) -> (K + n <= F)%nat ->
  (forall s', A n s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop ([ILocalGet kn; IEqz I32; IBrIf 1;
                          ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body_rest ++ [IBr 0]) :: rest) s st P B.
Proof.
  intros M kn n body_rest A K F s st rest P B Hn HB HA Hk HF HQ.
  apply (wpx_guarded_loop_total M [ILocalGet kn; IEqz I32]
           ([ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++ body_rest)
           (fun j s' => (j <= n)%nat /\ A j s' /\ lv s' kn (V32 (Z.of_nat (n - j))))
           (A n) K n F 0%nat s st rest P B).
  - intros F' j s' HK [Hj [Ha Hk']].
    apply wp_straight_total; [reflexivity |].
    apply (wp_eqz32 M _ kn (n - j) s' _ Hk' ltac:(lia)).
    eexists. split; [reflexivity |].
    destruct (Nat.eqb (n - j) 0) eqn:E.
    + rewrite if_wrap1. apply Nat.eqb_eq in E. replace n with j by lia. exact Ha.
    + rewrite if_wrap0. apply Nat.eqb_neq in E.
      split; [lia |].
      assert (Hk1 : lv s' kn (V32 (Z.of_nat (S (n - S j))))) by (replace (S (n - S j)) with (n - j)%nat by lia; exact Hk').
      apply wpt_app. apply wp_straight_total; [reflexivity |].
      apply (wp_dec32 M _ kn (n - S j) s' [] [] _ Hk1 ltac:(lia)). unfold wp. cbn [seq].
      eapply wpx_mono; [| | | apply HB; [exact HK | lia | exact Ha | exact Hk']]; auto.
      intros s2 _ [Ha2 Hk2]. split; [lia |]. auto.
  - split; [lia |]. split; [exact HA |]. rewrite Nat.sub_0_r. exact Hk.
  - rewrite Nat.sub_0_r. exact HF.
  - exact HQ.
Qed.

(** [map_code]'s loop: local [ki] (i32) counts up from 0 to [n] (local
    [kn]); round [j] runs the body with [ki = j], then [ki := j + 1]. The
    body may change [ki] in between only back to [j]; its result after
    the increment is what the invariant is about. *)
Lemma wp_up_loop : forall M ki kn (n : nat) body_rest (A : nat -> state -> Prop) F s st rest P,
  (Z.of_nat n < 2 ^ 32) -> ki <> kn ->
  (forall F' j s', (j < n)%nat -> A j s' -> lv s' ki (V32 (Z.of_nat j)) -> lv s' kn (V32 (Z.of_nat n)) ->
     wp M (exec F' M) body_rest s' []
        (fun s2 _ => lv s2 ki (V32 (Z.of_nat j)) /\ lv s2 kn (V32 (Z.of_nat n)) /\
                     A (S j) (setl s2 ki (V32 (Z.of_nat (S j)))))) ->
  A O s -> lv s ki (V32 0) -> lv s kn (V32 (Z.of_nat n)) ->
  (forall s', A n s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop ([ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
                         [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0]) :: rest) s st P.
Proof.
  intros M ki kn n body_rest A F s st rest P Hn D HB HA Hi Hk HQ.
  assert (E : [ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
              [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0] =
              [ILocalGet ki; ILocalGet kn; IRel I32 REq] ++ IBrIf 1 ::
              (body_rest ++ [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki]) ++ [IBr 0])
    by (cbn; rewrite <- app_assoc; reflexivity).
  rewrite E.
  apply (wp_guarded_loop M [ILocalGet ki; ILocalGet kn; IRel I32 REq]
           (body_rest ++ [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki])
           (fun j s' => (j <= n)%nat /\ A j s' /\ lv s' ki (V32 (Z.of_nat j)) /\ lv s' kn (V32 (Z.of_nat n)))
           (A n) n F 0%nat s st rest P).
  - intros F' j s' [Hj [Ha [Hi' Hk']]].
    apply (wp_eq32 M _ ki kn j n s' _ Hi' Hk' ltac:(lia) Hn).
    eexists. split; [reflexivity |].
    destruct (Nat.eqb j n) eqn:Ej.
    + rewrite if_wrap1. apply Nat.eqb_eq in Ej. subst j. exact Ha.
    + rewrite if_wrap0. apply Nat.eqb_neq in Ej.
      split; [lia |].
      apply wp_app. eapply wp_mono; [| apply (HB F' j s'); [lia | exact Ha | exact Hi' | exact Hk']].
      intros s2 st2 [Hi2 [Hk2 Ha2]].
      apply (wp_inc32 M _ ki j s2 st2 [] _ Hi2 ltac:(lia)). unfold wp. cbn [seq].
      split; [lia |]. split; [exact Ha2 |]. split; [eapply lv_setl_same; exact Hi2 |].
      eapply lv_setl_other; [exact Hi2 | congruence | exact Hk2].
  - split; [lia |]. split; [exact HA |]. split; [exact Hi | exact Hk].
  - exact HQ.
Qed.

Lemma wpx_up_loop_total : forall M ki kn (n : nat) body_rest (A : nat -> state -> Prop) K F s st rest P B,
  (Z.of_nat n < 2 ^ 32) -> ki <> kn ->
  (forall F' j s', (K <= F')%nat -> (j < n)%nat -> A j s' -> lv s' ki (V32 (Z.of_nat j)) -> lv s' kn (V32 (Z.of_nat n)) ->
     wpt M (exec F' M) body_rest s' []
        (fun s2 _ => lv s2 ki (V32 (Z.of_nat j)) /\ lv s2 kn (V32 (Z.of_nat n)) /\
                     A (S j) (setl s2 ki (V32 (Z.of_nat (S j)))))) ->
  A O s -> lv s ki (V32 0) -> lv s kn (V32 (Z.of_nat n)) -> (K + n <= F)%nat ->
  (forall s', A n s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop ([ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
                         [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0]) :: rest) s st P B.
Proof.
  intros M ki kn n body_rest A K F s st rest P B Hn D HB HA Hi Hk HF HQ.
  assert (E : [ILocalGet ki; ILocalGet kn; IRel I32 REq; IBrIf 1] ++ body_rest ++
              [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki; IBr 0] =
              [ILocalGet ki; ILocalGet kn; IRel I32 REq] ++ IBrIf 1 ::
              (body_rest ++ [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki]) ++ [IBr 0])
    by (cbn; rewrite <- app_assoc; reflexivity).
  rewrite E.
  apply (wpx_guarded_loop_total M [ILocalGet ki; ILocalGet kn; IRel I32 REq]
           (body_rest ++ [ILocalGet ki; IConst I32 1; IBin I32 BAdd; ILocalSet ki])
           (fun j s' => (j <= n)%nat /\ A j s' /\ lv s' ki (V32 (Z.of_nat j)) /\ lv s' kn (V32 (Z.of_nat n)))
           (A n) K n F 0%nat s st rest P B).
  - intros F' j s' HK [Hj [Ha [Hi' Hk']]].
    apply wp_straight_total; [reflexivity |].
    apply (wp_eq32 M _ ki kn j n s' _ Hi' Hk' ltac:(lia) Hn).
    eexists. split; [reflexivity |].
    destruct (Nat.eqb j n) eqn:Ej.
    + rewrite if_wrap1. apply Nat.eqb_eq in Ej. subst j. exact Ha.
    + rewrite if_wrap0. apply Nat.eqb_neq in Ej.
      split; [lia |].
      apply wpt_app. eapply wpx_mono; [| | | apply (HB F' j s'); [exact HK | lia | exact Ha | exact Hi' | exact Hk']]; auto.
      intros s2 st2 [Hi2 [Hk2 Ha2]].
      apply wp_straight_total; [reflexivity |].
      apply (wp_inc32 M _ ki j s2 st2 [] _ Hi2 ltac:(lia)). unfold wp. cbn [seq].
      split; [lia |]. split; [exact Ha2 |]. split; [eapply lv_setl_same; exact Hi2 |].
      eapply lv_setl_other; [exact Hi2 | congruence | exact Hk2].
  - split; [lia |]. split; [exact HA |]. split; [exact Hi | exact Hk].
  - rewrite Nat.sub_0_r. exact HF.
  - exact HQ.
Qed.

(** [XWhile]'s bound check: trap unless the round counter is positive. *)
Lemma wp_pos64 : forall M run k a s st rest P,
  in_range a = true -> lv s k (V64 (wrap I64 a)) -> (0 < a -> wp M run rest s st P) ->
  wp M run ([ILocalGet k; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++ rest) s st P.
Proof.
  intros M run k a s st rest P Ha Hk H. cbn [app].
  apply wp_lget with (w := V64 (wrap I64 a)); [exact Hk |].
  apply wp_cons. cbn [step exec_basic mkval].
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite in_range_signed by (try exact Ha; reflexivity).
  apply wp_if. destruct (a <=? 0) eqn:E.
  - change (wrap I32 1 =? 0) with false. cbv beta iota. apply wp_trap.
  - change (wrap I32 0 =? 0) with true. cbv beta iota. apply wp_nil. split; [reflexivity |].
    apply H. apply Z.leb_gt in E. exact E.
Qed.

(** [XWhile]'s loop: local [kn] (i64) holds the rounds left, [Kb - j]
    after [j] rounds; each round traps unless it is positive (GIR bails
    when its bound runs out), runs the condition [cc] and leaves when it is
    false, else runs the body ([body_rest]: the body's code and the new
    state's store) and decrements [kn]. [E j s] is what the condition
    leaves when it is false at round [j]. *)
Lemma wp_while_loop : forall M kn Kb cc body_rest (A : nat -> state -> Prop) (E : nat -> state -> Prop) F s st rest P,
  in_range Kb = true ->
  (forall F' j s', (j < Z.to_nat Kb)%nat -> A j s' -> lv s' kn (V64 (wrap I64 (Kb - Z.of_nat j))) ->
     wp M (exec F' M) cc s' []
       (fun s1 st1 => exists b : bool, st1 = [V32 (if b then 1 else 0)] /\
          lv s1 kn (V64 (wrap I64 (Kb - Z.of_nat j))) /\
          if b then wp M (exec F' M) body_rest s1 []
                      (fun s2 _ => lv s2 kn (V64 (wrap I64 (Kb - Z.of_nat j))) /\
                                   A (S j) (setl s2 kn (V64 (wrap I64 (Kb - Z.of_nat (S j))))))
          else E j s1)) ->
  A O s -> lv s kn (V64 (wrap I64 Kb)) ->
  (forall j s', (j < Z.to_nat Kb)%nat -> E j s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (loop ([ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
                         cc ++ [IEqz I32; IBrIf 1] ++ body_rest ++
                         [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0]) :: rest) s st P.
Proof.
  intros M kn Kb cc body_rest A E F s st rest P HK HC HA Hk HQ.
  set (N := Z.to_nat Kb) in *.
  assert (Eq : [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
               cc ++ [IEqz I32; IBrIf 1] ++ body_rest ++
               [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0] =
               ([ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++ cc ++ [IEqz I32]) ++
               IBrIf 1 :: (body_rest ++ [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn]) ++ [IBr 0])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Eq.
  apply (wp_guarded_loop M _ _
           (fun j s' => (j <= N)%nat /\ A j s' /\ lv s' kn (V64 (wrap I64 (Kb - Z.of_nat j))))
           (fun s' => exists j, (j < N)%nat /\ E j s') N F 0%nat s st rest P).
  - intros F' j s' [Hj [Ha Hk']].
    assert (Hr : in_range (Kb - Z.of_nat j) = true).
    { destruct (Z_le_gt_dec Kb 0) as [L | L].
      - assert (j = O) by (unfold N in Hj; lia). subst j. rewrite Z.sub_0_r. exact HK.
      - apply (in_range_between 0 Kb); [reflexivity | exact HK | unfold N in Hj; lia]. }
    apply (wp_pos64 M _ kn (Kb - Z.of_nat j) s' [] _ _ Hr Hk'). intros Hpos.
    apply wp_app. eapply wp_mono; [| apply (HC F' j s'); [unfold N; lia | exact Ha | exact Hk']].
    intros s1 st1 [b [-> [Hk1 Hb]]].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. apply wp_nil.
    exists (if b then 0 else 1). split; [destruct b; reflexivity |].
    destruct b.
    + rewrite if_wrap0. split; [unfold N; lia |].
      apply wp_app. eapply wp_mono; [| exact Hb].
      intros s2 st2 [Hk2 Ha2].
      apply (wp_dec64 M _ kn (Kb - Z.of_nat j) s2 st2 [] _ Hk2). unfold wp. cbn [seq].
      replace (Kb - Z.of_nat j - 1) with (Kb - Z.of_nat (S j)) by lia.
      split; [unfold N; lia |]. split; [exact Ha2 | eapply lv_setl_same; exact Hk2].
    + rewrite if_wrap1. exists j. split; [unfold N; lia | exact Hb].
  - split; [lia |]. split; [exact HA |]. rewrite Z.sub_0_r. exact Hk.
  - intros s' [j [Hj He]]. apply (HQ j s' Hj He).
Qed.

Lemma wpx_while_loop_total : forall M kn Kb cc body_rest (A : nat -> state -> Prop) (E : nat -> state -> Prop) K F s st rest P B,
  in_range Kb = true ->
  (forall F' j s', (K <= F')%nat -> (j < Z.to_nat Kb)%nat -> A j s' -> lv s' kn (V64 (wrap I64 (Kb - Z.of_nat j))) ->
     wpt M (exec F' M) cc s' []
       (fun s1 st1 => exists b : bool, st1 = [V32 (if b then 1 else 0)] /\
          lv s1 kn (V64 (wrap I64 (Kb - Z.of_nat j))) /\
          if b then wpt M (exec F' M) body_rest s1 []
                      (fun s2 _ => lv s2 kn (V64 (wrap I64 (Kb - Z.of_nat j))) /\
                                   A (S j) (setl s2 kn (V64 (wrap I64 (Kb - Z.of_nat (S j))))))
          else E j s1)) ->
  A O s -> lv s kn (V64 (wrap I64 Kb)) -> (K + Z.to_nat Kb <= F)%nat ->
  (forall j s', (j < Z.to_nat Kb)%nat -> E j s' -> wpx False M (exec F M) rest s' st P B) ->
  wpx False M (exec F M) (loop ([ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
                         cc ++ [IEqz I32; IBrIf 1] ++ body_rest ++
                         [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0]) :: rest) s st P B.
Proof.
  intros M kn Kb cc body_rest A E K F s st rest P B HK HC HA Hk HF HQ.
  set (N := Z.to_nat Kb) in *.
  assert (Eq : [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
               cc ++ [IEqz I32; IBrIf 1] ++ body_rest ++
               [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0] =
               ([ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++ cc ++ [IEqz I32]) ++
               IBrIf 1 :: (body_rest ++ [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn]) ++ [IBr 0])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Eq.
  apply (wpx_guarded_loop_total M _ _
           (fun j s' => (j <= N)%nat /\ A j s' /\ lv s' kn (V64 (wrap I64 (Kb - Z.of_nat j))))
           (fun s' => exists j, (j < N)%nat /\ E j s') K N F 0%nat s st rest P B).
  - intros F' j s' HKF [Hj [Ha Hk']].
    assert (Hr : in_range (Kb - Z.of_nat j) = true).
    { destruct (Z_le_gt_dec Kb 0) as [L | L].
      - assert (j = O) by (unfold N in Hj; lia). subst j. rewrite Z.sub_0_r. exact HK.
      - apply (in_range_between 0 Kb); [reflexivity | exact HK | unfold N in Hj; lia]. }
    apply wpt_app. apply wp_straight_total; [reflexivity |].
    apply (wp_pos64 M _ kn (Kb - Z.of_nat j) s' [] [] _ Hr Hk'). intros Hpos. apply wp_nil.
    apply wpt_app. eapply wpx_mono; [| | | apply (HC F' j s'); [exact HKF | unfold N; lia | exact Ha | exact Hk']]; auto.
    intros s1 st1 [b [-> [Hk1 Hb]]].
    apply wp_straight_total; [reflexivity |].
    apply wp_cons. cbn [step exec_basic as_t bool_val]. apply wp_nil.
    exists (if b then 0 else 1). split; [destruct b; reflexivity |].
    destruct b.
    + rewrite if_wrap0. split; [unfold N; lia |].
      apply wpt_app. eapply wpx_mono; [| | | exact Hb]; auto.
      intros s2 st2 [Hk2 Ha2].
      apply wp_straight_total; [reflexivity |].
      apply (wp_dec64 M _ kn (Kb - Z.of_nat j) s2 st2 [] _ Hk2). apply wp_nil.
      replace (Kb - Z.of_nat j - 1) with (Kb - Z.of_nat (S j)) by lia.
      split; [unfold N; lia |]. split; [exact Ha2 | eapply lv_setl_same; exact Hk2].
    + rewrite if_wrap1. exists j. split; [unfold N; lia | exact Hb].
  - split; [lia |]. split; [exact HA |]. rewrite Z.sub_0_r. exact Hk.
  - rewrite Nat.sub_0_r. exact HF.
  - intros s' [j [Hj He]]. apply (HQ j s' Hj He).
Qed.

(** ** GIR's loops, named

    [Gir.geval] writes the loops of [XFoldR], [XRange] and [XWhile] as
    anonymous fixpoints; here they are named, so that a loop invariant can
    state "the accumulator holds the loop's value after [j] rounds". *)

Fixpoint foldr_go (G rho : list gv) (b : ge) (vi : gv) (xs : list gv) : option gv :=
  match xs with
  | [] => Some vi
  | x :: r => match foldr_go G rho b vi r with Some acc => geval G (x :: acc :: rho) b | None => None end
  end.

Lemma geval_foldr : forall G rho l i b,
  geval G rho (XFoldR l i b) =
  match geval G rho l, geval G rho i with
  | Some (GL xs), Some vi => foldr_go G rho b vi xs
  | _, _ => None
  end.
Proof.
  intros. cbn [geval].
  destruct (geval G rho l) as [[| | | | | | | xs | | |]|]; try reflexivity.
  destruct (geval G rho i) as [vi|]; [| reflexivity].
  induction xs as [|x r IH]; [reflexivity |]. cbn. rewrite IH. reflexivity.
Qed.

(** Folding from the back: the value of the suffix from [k] comes from the
    suffix from [k + 1] and element [k]. *)
Lemma foldr_go_skipn : forall G rho b vi xs k x, nth_error xs k = Some x ->
  foldr_go G rho b vi (skipn k xs) =
  match foldr_go G rho b vi (skipn (S k) xs) with Some acc => geval G (x :: acc :: rho) b | None => None end.
Proof. intros. rewrite (skipn_nth_error xs k x H). reflexivity. Qed.

Lemma foldr_go_all : forall G rho b vi xs, foldr_go G rho b vi (skipn (length xs) xs) = Some vi.
Proof. intros. rewrite skipn_all. reflexivity. Qed.

Fixpoint range_go (G rho : list gv) (b : ge) (h : Z) (vi : gv) (k : nat) : option gv :=
  match k with
  | O => Some vi
  | S k' => match range_go G rho b h vi k' with
            | Some acc => geval G (GI (h - Z.of_nat (S k')) :: acc :: rho) b
            | None => None
            end
  end.

Lemma geval_range : forall G rho lo hi i b,
  geval G rho (XRange lo hi i b) =
  match geval G rho lo, geval G rho hi, geval G rho i with
  | Some (GI l), Some (GI h), Some vi => range_go G rho b h vi (Z.to_nat (h - l))
  | _, _, _ => None
  end.
Proof.
  intros. cbn [geval].
  destruct (geval G rho lo) as [[| | l | | | | | | | |]|]; try reflexivity.
  destruct (geval G rho hi) as [[| | h | | | | | | | |]|]; try reflexivity.
  destruct (geval G rho i) as [vi|]; [| reflexivity].
  generalize (Z.to_nat (h - l)). intros k.
  induction k as [|k IH]; [reflexivity |]. cbn [range_go]. rewrite IH. reflexivity.
Qed.

Fixpoint while_go (G rho : list gv) (c b : ge) (k : nat) (st : gv) : option gv :=
  match k with
  | O => None
  | S k' =>
      match geval G (st :: rho) c with
      | Some (GB true) => match geval G (st :: rho) b with Some st' => while_go G rho c b k' st' | None => None end
      | Some (GB false) => Some st
      | _ => None
      end
  end.

Lemma geval_while : forall G rho n s c b,
  geval G rho (XWhile n s c b) =
  match geval G rho n, geval G rho s with
  | Some (GI k), Some s0 => while_go G rho c b (Z.to_nat k) s0
  | _, _ => None
  end.
Proof.
  intros. cbn [geval].
  destruct (geval G rho n) as [[| | k | | | | | | | |]|]; try reflexivity.
  destruct (geval G rho s) as [s0|]; [| reflexivity].
  generalize (Z.to_nat k) s0. intros m. induction m as [|m IH]; intros st; [reflexivity |].
  cbn [while_go]. destruct (geval G (st :: rho) c) as [[| [|] | | | | | | | | |]|]; try reflexivity.
  destruct (geval G (st :: rho) b); [apply IH | reflexivity].
Qed.

Print Assumptions wp_range_loop.
Print Assumptions wpx_range_loop_total.
Print Assumptions wp_down_loop.
Print Assumptions wpx_down_loop_total.
Print Assumptions wp_up_loop.
Print Assumptions wpx_up_loop_total.
Print Assumptions wp_while_loop.
Print Assumptions wpx_while_loop_total.
Print Assumptions geval_foldr.
Print Assumptions geval_range.
Print Assumptions geval_while.
Print Assumptions wp_guarded_loop.
Print Assumptions wpx_guarded_loop_total.
Print Assumptions wpx_fuel_mono.
Print Assumptions foldr_go_skipn.
