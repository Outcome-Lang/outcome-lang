(** A secondary index stores positions, so it remains valid when the
    indexed keys at those positions are unchanged, even if other columns
    change. The extracted check reads array slots through accessors. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Fixpoint same_keys {K} (eqkey : K -> K -> bool) (n : nat)
    (old current : nat -> K) : bool :=
  match n with
  | O => true
  | S k => if eqkey (old k) (current k) then same_keys eqkey k old current else false
  end.

(** Passing the arrays themselves avoids allocating accessor closures at
    every call in the native adapter. The access operation remains abstract. *)
Fixpoint same_array {A K} (get : A -> nat -> K) (eqkey : K -> K -> bool)
    (n : nat) (old current : A) : bool :=
  match n with
  | O => true
  | S k => if eqkey (get old k) (get current k)
      then same_array get eqkey k old current else false
  end.

Theorem same_array_keys : forall A K get eqkey n (old current : A),
  @same_array A K get eqkey n old current = same_keys eqkey n (get old) (get current).
Proof.
  intros A K get eqkey n. induction n; intros old current; [reflexivity|].
  cbn [same_array same_keys]. destruct (eqkey (get old n) (get current n)); auto.
Qed.

(** Compare the saved key array directly with selected environment slots.
    Neither the caller nor this loop constructs a query-key array. *)
Fixpoint same_selected {A I K} (get : A -> nat -> K) (slot : I -> nat -> nat)
    (eqkey : K -> K -> bool) (n : nat) (old current : A) (columns : I) : bool :=
  match n with
  | O => true
  | S k => if eqkey (get old k) (get current (slot columns k))
      then same_selected get slot eqkey k old current columns else false
  end.

Theorem same_selected_keys : forall A I K get slot eqkey n (old current : A) (columns : I),
  @same_selected A I K get slot eqkey n old current columns =
    same_keys eqkey n (get old) (fun i => get current (slot columns i)).
Proof.
  intros A I K get slot eqkey n. induction n; intros old current columns; [reflexivity|].
  cbn [same_selected same_keys]. destruct (eqkey (get old n) (get current (slot columns n))); auto.
Qed.

Theorem same_keys_sound : forall K eqkey n (old current : nat -> K),
  (forall a b, eqkey a b = true -> a = b) ->
  same_keys eqkey n old current = true ->
  forall i, i < n -> old i = current i.
Proof.
  intros K eqkey n. induction n as [|n IH]; intros old current Heq Hsame i Hi; [lia|].
  cbn [same_keys] in Hsame. destruct (eqkey (old n) (current n)) eqn:E; [|discriminate].
  destruct (Nat.eq_dec i n) as [->|Hne]; [apply Heq; exact E|].
  eapply IH; eauto. lia.
Qed.

Theorem same_keys_complete : forall K eqkey n (old current : nat -> K),
  (forall a, eqkey a a = true) ->
  (forall i, i < n -> old i = current i) ->
  same_keys eqkey n old current = true.
Proof.
  intros K eqkey n. induction n as [|n IH]; intros old current Heq Hsame; [reflexivity|].
  cbn [same_keys]. rewrite (Hsame n ltac:(lia)), Heq.
  apply IH; [exact Heq|]. intros i Hi. apply Hsame. lia.
Qed.

Theorem same_selected_sound : forall A I K get slot eqkey n (old current : A) (columns : I),
  (forall a b, eqkey a b = true -> a = b) ->
  @same_selected A I K get slot eqkey n old current columns = true ->
  forall i, i < n -> get old i = get current (slot columns i).
Proof.
  intros A I K get slot eqkey n old current columns Heq Hsame.
  rewrite same_selected_keys in Hsame. eapply same_keys_sound; eauto.
Qed.

(** Cost model: one unit per indexed-key comparison. It excludes the
    comparator's own cost, compiler/runtime effects, and the outer cache. *)
Fixpoint key_comparisons {K} (eqkey : K -> K -> bool) (n : nat)
    (old current : nat -> K) : nat :=
  match n with
  | O => O
  | S k => if eqkey (old k) (current k)
      then S (key_comparisons eqkey k old current) else 1
  end.

Theorem key_comparisons_bound : forall K eqkey n (old current : nat -> K),
  key_comparisons eqkey n old current <= n.
Proof.
  intros K eqkey n. induction n as [|n IH]; intros old current; [reflexivity|].
  cbn [key_comparisons]. destruct (eqkey (old n) (current n)); [specialize (IH old current)|]; lia.
Qed.

Theorem equal_keys_comparisons : forall K eqkey n (old current : nat -> K),
  same_keys eqkey n old current = true -> key_comparisons eqkey n old current = n.
Proof.
  intros K eqkey n. induction n as [|n IH]; intros old current H; [reflexivity|].
  cbn [same_keys] in H. cbn [key_comparisons].
  destruct (eqkey (old n) (current n)); [rewrite (IH old current H); reflexivity|discriminate].
Qed.

(** Includes arbitrary position order and duplicates. In particular it
    covers the descending folds and restricted ranges used by fold_index. *)
Theorem selected_positions_unchanged : forall K eqkey n (old current : nat -> K) key positions,
  (forall a b, eqkey a b = true -> a = b) ->
  same_keys eqkey n old current = true ->
  Forall (fun i => i < n) positions ->
  filter (fun i => eqkey (old i) key) positions =
  filter (fun i => eqkey (current i) key) positions.
Proof.
  intros K eqkey n old current key positions Heq Hsame Hbound.
  induction Hbound as [|i positions Hi Hrest IH]; [reflexivity|].
  cbn [filter]. rewrite (same_keys_sound K eqkey n old current Heq Hsame i Hi), IH.
  reflexivity.
Qed.

(** A lower bound for exact checks with no certificate or prior knowledge:
    a terminating deterministic decision tree can only learn equality at
    an index by querying its Boolean oracle. On the all-equal input every
    index below n must be queried. This is not a machine-time lower bound,
    and deliberately does not cover version stamps or maintained indexes. *)
Inductive key_decision :=
| KeyDone (answer : bool)
| KeyAsk (index : nat) (yes no : key_decision).

Fixpoint decision_result (tree : key_decision) (oracle : nat -> bool) : bool :=
  match tree with
  | KeyDone answer => answer
  | KeyAsk i yes no => decision_result (if oracle i then yes else no) oracle
  end.

Fixpoint decision_queries (tree : key_decision) (oracle : nat -> bool) : list nat :=
  match tree with
  | KeyDone _ => []
  | KeyAsk i yes no => i :: decision_queries (if oracle i then yes else no) oracle
  end.

Lemma decision_trace_agreement : forall tree first second,
  (forall i, In i (decision_queries tree first) -> first i = second i) ->
  decision_result tree first = decision_result tree second.
Proof.
  induction tree as [answer|i yes IHyes no IHno]; intros first second H; [reflexivity|].
  assert (E : first i = second i) by (apply H; cbn; auto).
  cbn [decision_result]. rewrite <- E.
  destruct (first i) eqn:Ei.
  - apply IHyes. intros j Hj. apply H. cbn [decision_queries]. rewrite Ei. right. exact Hj.
  - apply IHno. intros j Hj. apply H. cbn [decision_queries]. rewrite Ei. right. exact Hj.
Qed.

Theorem exact_check_queries_every_key : forall tree n,
  (forall oracle, decision_result tree oracle = true <->
     forall i, i < n -> oracle i = true) ->
  forall i, i < n -> In i (decision_queries tree (fun _ => true)).
Proof.
  intros tree n Hcorrect i Hi.
  destruct (in_dec Nat.eq_dec i (decision_queries tree (fun _ => true))) as [H|H]; [exact H|].
  exfalso.
  pose (changed := fun j => negb (Nat.eqb j i)).
  assert (E : decision_result tree (fun _ => true) = decision_result tree changed).
  { apply decision_trace_agreement. intros j Hj. unfold changed.
    destruct (Nat.eqb j i) eqn:Eji; [apply Nat.eqb_eq in Eji; subst; contradiction|reflexivity]. }
  assert (Hall : decision_result tree (fun _ => true) = true).
  { apply Hcorrect. auto. }
  rewrite E in Hall.
  pose proof ((proj1 (Hcorrect changed)) Hall i Hi) as Hbad.
  unfold changed in Hbad. rewrite Nat.eqb_refl in Hbad. discriminate.
Qed.

Theorem exact_check_linear_lower_bound : forall tree n,
  (forall oracle, decision_result tree oracle = true <->
     forall i, i < n -> oracle i = true) ->
  n <= length (decision_queries tree (fun _ => true)).
Proof.
  intros tree n Hcorrect.
  replace n with (length (seq 0 n)) at 1 by apply length_seq.
  apply NoDup_incl_length; [apply seq_NoDup|].
  intros i Hi. apply in_seq in Hi.
  eapply exact_check_queries_every_key; eauto. lia.
Qed.

Print Assumptions same_keys_sound.
Print Assumptions same_array_keys.
Print Assumptions same_selected_keys.
Print Assumptions same_selected_sound.
Print Assumptions selected_positions_unchanged.
Print Assumptions same_keys_complete.
Print Assumptions key_comparisons_bound.
Print Assumptions equal_keys_comparisons.
Print Assumptions exact_check_linear_lower_bound.
