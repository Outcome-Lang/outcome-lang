(** A checked, replayable journal boundary for the delegation service.

    The host persists a prepared event before publishing its successor state or
    response. SQLite durability and the host's adherence to that ordering remain
    existing I/O assumptions. Event numbering, deterministic reconstruction and
    response comparison are executable definitions here, not host policy. *)
From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Coordination DelegationProtocol.
Import ListNotations.
Open Scope Z_scope.

Definition journal_config_matches (stored supplied : string) : bool :=
  String.eqb stored supplied.

Theorem journal_config_matches_exact : forall stored supplied,
  journal_config_matches stored supplied = true <-> stored = supplied.
Proof. intros; apply String.eqb_eq. Qed.

Record journal_event := {
  je_sequence : Z;
  je_time : Z;
  je_entropy : string;
  je_method : string;
  je_path : string;
  je_headers : list (string * string);
  je_body : string;
  je_status : Z;
  je_response : string
}.

Record journal_state := {
  js_sequence : Z;
  js_time : Z;
  js_core : coord_state
}.

Definition journal_start (s : coord_state) : journal_state :=
  {| js_sequence := 0; js_time := 0; js_core := s |}.

Definition journal_prepare (s : journal_state) (now : Z)
    (entropy meth path : string) (headers : list (string * string))
    (body : string) : journal_event * journal_state :=
  let effective_now := Z.max (js_time s) now in
  let '(next, (status, response)) :=
    protocol_apply effective_now entropy meth path headers body (js_core s) in
  ({| je_sequence := js_sequence s + 1; je_time := effective_now;
      je_entropy := entropy; je_method := meth; je_path := path;
      je_headers := headers; je_body := body;
      je_status := status; je_response := response |},
   {| js_sequence := js_sequence s + 1; js_time := effective_now; js_core := next |}).

Definition journal_accept (s : journal_state) (e : journal_event)
    : option journal_state :=
  if Z.eqb (je_sequence e) (js_sequence s + 1) && Z.leb (js_time s) (je_time e) then
    let '(next, (status, response)) := protocol_apply (je_time e)
      (je_entropy e) (je_method e) (je_path e) (je_headers e)
      (je_body e) (js_core s) in
    if Z.eqb status (je_status e) && String.eqb response (je_response e)
    then Some {| js_sequence := je_sequence e; js_time := je_time e; js_core := next |}
    else None
  else None.

Fixpoint journal_replay (s : journal_state) (events : list journal_event)
    : option journal_state :=
  match events with
  | [] => Some s
  | e :: rest =>
      match journal_accept s e with
      | Some next => journal_replay next rest
      | None => None
      end
  end.

Theorem journal_prepare_replays : forall s now entropy meth path headers body e next,
  journal_prepare s now entropy meth path headers body = (e, next) ->
  journal_accept s e = Some next.
Proof.
  intros s now entropy meth path headers body e next H.
  unfold journal_prepare in H.
  destruct (protocol_apply (Z.max (js_time s) now) entropy meth path headers body (js_core s))
    as [core [status response]] eqn:E.
  inversion H; subst; clear H. unfold journal_accept; simpl.
  rewrite Z.eqb_refl; simpl.
  assert (T : (js_time s <=? Z.max (js_time s) now) = true).
  { apply Z.leb_le. apply Z.le_max_l. }
  rewrite T, E; simpl.
  rewrite Z.eqb_refl, String.eqb_refl. reflexivity.
Qed.

Theorem journal_accept_sequence : forall s e next,
  journal_accept s e = Some next ->
  js_sequence next = js_sequence s + 1.
Proof.
  intros s e next H. unfold journal_accept in H.
  destruct (Z.eqb (je_sequence e) (js_sequence s + 1) && Z.leb (js_time s) (je_time e)) eqn:N; try discriminate.
  destruct (protocol_apply (je_time e) (je_entropy e) (je_method e)
    (je_path e) (je_headers e) (je_body e) (js_core s)) as [core [status response]].
  destruct (Z.eqb status (je_status e) && String.eqb response (je_response e));
    try discriminate.
  inversion H; subst. simpl. apply andb_true_iff in N as [N _].
  apply Z.eqb_eq in N. exact N.
Qed.

Theorem journal_accept_exact : forall s e next,
  journal_accept s e = Some next ->
  protocol_apply (je_time e) (je_entropy e) (je_method e) (je_path e)
    (je_headers e) (je_body e) (js_core s) =
    (js_core next, (je_status e, je_response e)).
Proof.
  intros s e next H. unfold journal_accept in H.
  destruct (Z.eqb (je_sequence e) (js_sequence s + 1) && Z.leb (js_time s) (je_time e)); try discriminate.
  destruct (protocol_apply (je_time e) (je_entropy e) (je_method e)
    (je_path e) (je_headers e) (je_body e) (js_core s))
    as [core [status response]] eqn:E.
  destruct (Z.eqb status (je_status e) && String.eqb response (je_response e))
    eqn:R; try discriminate.
  apply andb_true_iff in R. destruct R as [HS HR].
  apply Z.eqb_eq in HS. apply String.eqb_eq in HR.
  inversion H; subst. reflexivity.
Qed.

Theorem journal_time_monotone : forall s e next,
  journal_accept s e = Some next -> js_time s <= js_time next.
Proof.
  intros s e next H. unfold journal_accept in H.
  destruct (Z.eqb (je_sequence e) (js_sequence s + 1) && Z.leb (js_time s) (je_time e)) eqn:G;
    try discriminate.
  apply andb_true_iff in G as [_ T]. apply Z.leb_le in T.
  destruct (protocol_apply (je_time e) (je_entropy e) (je_method e)
    (je_path e) (je_headers e) (je_body e) (js_core s)) as [core [status response]].
  destruct (Z.eqb status (je_status e) && String.eqb response (je_response e)); try discriminate.
  inversion H; subst. exact T.
Qed.

Theorem journal_replay_app : forall a b s,
  journal_replay s (a ++ b) =
  match journal_replay s a with
  | Some mid => journal_replay mid b
  | None => None
  end.
Proof.
  induction a as [|e rest IH]; intros b s; simpl; auto.
  destruct (journal_accept s e); auto.
Qed.

Theorem journal_replay_append : forall events initial current now entropy meth path headers body e next,
  journal_replay initial events = Some current ->
  journal_prepare current now entropy meth path headers body = (e, next) ->
  journal_replay initial (events ++ [e]) = Some next.
Proof.
  intros events initial current now entropy meth path headers body e next R P.
  rewrite journal_replay_app, R. simpl.
  rewrite (journal_prepare_replays _ _ _ _ _ _ _ _ _ P). reflexivity.
Qed.

Theorem journal_replay_length : forall events initial next,
  journal_replay initial events = Some next ->
  js_sequence next = js_sequence initial + Z.of_nat (List.length events).
Proof.
  induction events as [|e rest IH]; intros initial next H; simpl in H.
  - inversion H; subst; simpl; lia.
  - destruct (journal_accept initial e) as [mid|] eqn:A; try discriminate.
    specialize (IH mid next H).
    pose proof (journal_accept_sequence initial e mid A).
    change (js_sequence next = js_sequence initial + Z.of_nat (S (List.length rest))).
    rewrite Nat2Z.inj_succ. lia.
Qed.

(** Compose the wire interpreter and journal with any invariant of the core.
    This connects the deployed raw-request path to the coordination proofs. *)
Lemma journal_protocol_invariant : forall (P : coord_state -> Prop),
  (forall now entropy credential key cmd s,
    P s -> P (fst (coord_apply now entropy credential key cmd s))) ->
  forall now entropy meth path headers body s,
    P s -> P (fst (protocol_apply now entropy meth path headers body s)).
Proof.
  intros P Preserve now entropy meth path headers body s H.
  unfold protocol_apply.
  destruct (protocol_decode meth path headers body) as [[credential [key cmd]]|];
    [|exact H].
  specialize (Preserve now entropy credential key cmd s H).
  destruct (coord_apply now entropy credential key cmd s) as [next response].
  exact Preserve.
Qed.

Theorem journal_replay_invariant : forall (P : coord_state -> Prop),
  (forall now entropy credential key cmd s,
    P s -> P (fst (coord_apply now entropy credential key cmd s))) ->
  forall events initial next,
    P (js_core initial) -> journal_replay initial events = Some next ->
    P (js_core next).
Proof.
  intros P Preserve events. induction events as [|e events IH]; intros initial next H R.
  - simpl in R. inversion R; subst. exact H.
  - simpl in R. destruct (journal_accept initial e) as [mid|] eqn:A; try discriminate.
    eapply IH; [|exact R].
    pose proof (journal_protocol_invariant P Preserve (je_time e) (je_entropy e)
      (je_method e) (je_path e) (je_headers e) (je_body e) (js_core initial) H) as K.
    rewrite (journal_accept_exact initial e mid A) in K. exact K.
Qed.

Theorem journal_service_safety : forall now config initial events next,
  protocol_init now config = Some initial ->
  journal_replay (journal_start initial) events = Some next ->
  CoordValid (js_core next) /\
  exists credentials edges roots,
    decode_config now config = Some (credentials, edges, roots) /\
    CoordProvenance roots (js_core next).
Proof.
  intros now config initial events next Init Replay.
  pose proof (protocol_init_checked now config initial Init)
    as [credentials [edges [roots [Decoded Checked]]]].
  split.
  - eapply (journal_replay_invariant CoordValid coord_apply_preserves);
      [|exact Replay]. simpl. eapply coord_init_valid; eauto.
  - exists credentials, edges, roots. split; [exact Decoded|].
    eapply (journal_replay_invariant (CoordProvenance roots)
      (coord_apply_provenance roots)); [|exact Replay].
    simpl. eapply coord_init_provenance; eauto.
Qed.
