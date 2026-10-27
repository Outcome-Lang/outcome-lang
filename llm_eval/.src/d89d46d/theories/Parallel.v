(** * Parallel ticks: a batch of events, run at once on one state.

    The runtime takes the events waiting for it in [rid] order, runs all of
    their ticks at the same time on the current state [st] (each tick's inputs,
    and so its [rid], are fixed before it runs), and then commits a prefix of
    the results in [rid] order: every tick up to and including the first one
    whose new state differs from [st]. A tick before that one left the state as
    it was, so the next tick of a serial run would have started from [st] too,
    and computed exactly what it computed in parallel. The ticks after the
    first writer would have seen its new state instead, so they run again, in
    the next batch.

    [commit_count] is that scheduling decision, and it is extracted and run by
    the runtime; what stays trusted is running the ticks on several domains and
    handing their results back in order.

    Main results:
    - [commit_serial]: the committed results are exactly those of a serial run
      of the same events, one after the other, in [rid] order.
    - [commit_progress]: every batch commits at least one tick.
    - [serial_outputs], [serial_reach]: every tick of such a serial run is a
      tick of a run [Platform.reach_ev] covers, so [reach_ev_props] and
      [reach_ev_outputs] hold of everything a parallel run commits and sends.

    A tick "fails" when it reaches no fixpoint, or when the runtime's own
    check of it ([ok]: the run-time monitors of [checked] outcomes) rejects
    it; then the state stays as it was. Every theorem holds for any [ok]. *)

From Stdlib Require Import List Bool Arith Lia.
From OC Require Import Types Rules Platform.
Import ListNotations.

Section Batch.

Variable ok : db -> db -> db -> bool.
Variable fuel : nat.
Variable p : prog.

(** One tick as the platform takes it: from [st], with inputs [inp], the new
    state and the outputs, or [None] when it failed. *)
Definition step (st inp : db) : option (db * db) :=
  match tick fuel p st inp with
  | Some (st', out) => if ok inp st' out then Some (st', out) else None
  | None => None
  end.

(** The state after a tick's result: a failed tick leaves it as it was. *)
Definition after (st : db) (r : option (db * db)) : db :=
  match r with Some (st', _) => st' | None => st end.

(** A serial run: each tick starts from the state the one before left. *)
Fixpoint serial (st : db) (ins : list db) : list (option (db * db)) :=
  match ins with
  | [] => []
  | inp :: ins' => let r := step st inp in r :: serial (after st r) ins'
  end.

(** Equality of databases, fact by fact ([fact_cmp] is the order states are
    kept in). *)
Fixpoint db_eqb (a b : db) : bool :=
  match a, b with
  | [], [] => true
  | f :: a', g :: b' => match fact_cmp f g with Eq => db_eqb a' b' | _ => false end
  | _, _ => false
  end.

Lemma db_eqb_eq : forall a b, db_eqb a b = true -> a = b.
Proof.
  induction a as [|f a IH]; destruct b as [|g b]; simpl; intros H; try discriminate; auto.
  destruct (fact_cmp f g) eqn:E; try discriminate.
  apply fact_cmp_eq in E. subst. f_equal. auto.
Qed.

(** How many of a batch's results, all computed from [st], to commit: every
    one that left [st] as it was, then the first one that did not. *)
Fixpoint commit_count (st : db) (rs : list (option (db * db))) : nat :=
  match rs with
  | [] => 0
  | r :: rs' => if db_eqb (after st r) st then S (commit_count st rs') else 1
  end.

Theorem commit_serial : forall st ins,
  let k := commit_count st (map (step st) ins) in
  serial st (firstn k ins) = firstn k (map (step st) ins).
Proof.
  intros st ins. simpl. induction ins as [|inp ins IH]; [reflexivity |].
  simpl. destruct (db_eqb (after st (step st inp)) st) eqn:E.
  - apply db_eqb_eq in E. simpl. rewrite E, IH. reflexivity.
  - reflexivity.
Qed.

Theorem commit_progress : forall st ins, ins <> [] -> 1 <= commit_count st (map (step st) ins).
Proof.
  intros st [|inp ins] H; [contradiction |]. simpl.
  destruct (db_eqb (after st (step st inp)) st); lia.
Qed.

Lemma commit_count_le : forall st rs, commit_count st rs <= length rs.
Proof.
  intros st. induction rs as [|r rs IH]; simpl; [lia |].
  destruct (db_eqb (after st r) st); simpl; lia.
Qed.

(** The state after the committed ticks: that of the serial run. *)
Definition final (st : db) (rs : list (option (db * db))) : db := fold_left after rs st.

(** ** Serial runs are runs of the platform *)

Variable Sch : schema.
Variable init : db.

(** Each tick's inputs are those of an event ([Platform.inputs_of]). *)
Definition from_events (ins : list db) : Prop :=
  forall inp, In inp ins -> exists ev, inp = inputs_of (decls p) Sch ev.

Lemma after_reach : forall st inp, reach_ev fuel p Sch init st ->
  (exists ev, inp = inputs_of (decls p) Sch ev) -> reach_ev fuel p Sch init (after st (step st inp)).
Proof.
  intros st inp Hr [ev ->]. unfold after, step.
  destruct (tick fuel p st (inputs_of (decls p) Sch ev)) as [[st' out]|] eqn:Ht; [| exact Hr].
  destruct (ok _ st' out); [eapply rev_step; eauto | exact Hr].
Qed.

Theorem serial_reach : forall ins st, reach_ev fuel p Sch init st -> from_events ins ->
  reach_ev fuel p Sch init (final st (serial st ins)).
Proof.
  unfold from_events, final. induction ins as [|inp ins IH]; intros st Hr Hins; simpl; [exact Hr |].
  apply IH; [apply after_reach; auto; apply Hins; left; reflexivity |].
  intros i Hi. apply Hins. right. exact Hi.
Qed.

(** Every tick a serial run commits is a tick, from a reachable state, of an
    event: what [reach_ev_props] and [reach_ev_outputs] are about. *)
Theorem serial_outputs : forall ins st, reach_ev fuel p Sch init st -> from_events ins ->
  forall st' out, In (Some (st', out)) (serial st ins) ->
  exists s ev, reach_ev fuel p Sch init s /\ tick fuel p s (inputs_of (decls p) Sch ev) = Some (st', out).
Proof.
  unfold from_events. induction ins as [|inp ins IH]; intros st Hr Hins st' out Hin; simpl in Hin; [contradiction |].
  destruct Hin as [Hin | Hin].
  - destruct (Hins inp (or_introl eq_refl)) as [ev ->]. exists st, ev. split; [exact Hr |].
    unfold step in Hin. destruct (tick fuel p st _) as [[s1 o1]|]; try discriminate.
    destruct (ok _ s1 o1); [exact Hin | discriminate].
  - eapply IH; [| | exact Hin].
    + apply after_reach; auto. apply Hins. left. reflexivity.
    + intros i Hi. apply Hins. right. exact Hi.
Qed.

(** So what a batch commits is covered: each committed tick is a tick of a
    reachable state. *)
Corollary commit_outputs : forall st ins, reach_ev fuel p Sch init st -> from_events ins ->
  forall st' out, In (Some (st', out)) (firstn (commit_count st (map (step st) ins)) (map (step st) ins)) ->
  exists s ev, reach_ev fuel p Sch init s /\ tick fuel p s (inputs_of (decls p) Sch ev) = Some (st', out).
Proof.
  intros st ins Hr Hins st' out Hin. rewrite <- commit_serial in Hin.
  eapply serial_outputs; [exact Hr | | exact Hin].
  intros i Hi. apply Hins. eapply in_firstn. exact Hi.
Qed.

End Batch.
