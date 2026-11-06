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

(** The clock floor starts at the genesis time: a host clock reading earlier
    than genesis can never make a root look not yet issued. *)
Definition journal_start (s : coord_state) (genesis_time : Z) : journal_state :=
  {| js_sequence := 0; js_time := genesis_time; js_core := s |}.

(** Raise the clock floor without an event, e.g. from a persisted high-water
    mark of requests that were answered but needed no journal entry. *)
Definition journal_raise_time (s : journal_state) (t : Z) : journal_state :=
  {| js_sequence := js_sequence s; js_time := Z.max (js_time s) t; js_core := js_core s |}.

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

Theorem journal_service_safety : forall now config initial t events next,
  protocol_init now config = Some initial ->
  journal_replay (journal_start initial t) events = Some next ->
  CoordValid (js_core next) /\
  exists credentials edges roots,
    decode_config now config = Some (credentials, edges, roots) /\
    CoordProvenance roots (js_core next).
Proof.
  intros now config initial t events next Init Replay.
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

(** ** Which requests are journaled

    Only a fresh, authenticated request that succeeds changes the authority
    state. Everything else (undecodable or unauthenticated requests, exact
    retries, conflicts and denials) leaves the core state unchanged, so it is
    answered without a journal entry. Unauthenticated callers therefore cannot
    grow the durable journal, and replay stays proportional to real operations. *)

Definition journal_records (core : coord_state) (meth path : string)
    (headers : list (string * string)) (body : string) : bool :=
  match protocol_decode meth path headers body with
  | Some (credential, (rid, _)) =>
      match coord_authenticate credential (coord_credentials core) with
      | Some principal =>
          negb (String.eqb rid "") &&
          match coord_lookup_receipt principal rid (coord_receipts core) with
          | None => true
          | Some _ => false
          end
      | None => false
      end
  | None => false
  end.

Lemma protocol_status_ok : forall path r,
  fst (protocol_response path r) <> 200 -> response_ok r = false.
Proof.
  intros path r H. destruct (response_ok r) eqn:O; [|reflexivity].
  exfalso; apply H. rewrite (protocol_response_ok path r O). reflexivity.
Qed.

Theorem protocol_apply_unchanged : forall t entropy meth path headers body core,
  journal_records core meth path headers body = false \/
  fst (snd (protocol_apply t entropy meth path headers body core)) <> 200 ->
  fst (protocol_apply t entropy meth path headers body core) = core.
Proof.
  intros t entropy meth path headers body core H. unfold protocol_apply in *.
  unfold journal_records in H.
  destruct (protocol_decode meth path headers body) as [[credential [rid cmd]]|]; [|reflexivity].
  destruct H as [H|H].
  - unfold coord_apply. revert H.
    destruct (coord_authenticate credential (coord_credentials core)) as [principal|];
      [|reflexivity].
    destruct (String.eqb rid ""); [reflexivity|].
    destruct (coord_lookup_receipt principal rid (coord_receipts core)) as [rc|].
    + destruct (coord_command_eq_dec cmd (receipt_command rc)); reflexivity.
    + simpl; discriminate.
  - destruct (coord_apply t entropy credential rid cmd core) as [next r] eqn:A.
    simpl in H |- *. apply protocol_status_ok in H.
    pose proof (coord_apply_failure_no_change t entropy credential rid cmd core) as F.
    rewrite A in F. simpl in F. apply F, H.
Qed.

Definition journal_handle (s : journal_state) (now : Z) (entropy meth path : string)
    (headers : list (string * string)) (body : string)
    : option journal_event * journal_state * (Z * string) :=
  let '(e, next) := journal_prepare s now entropy meth path headers body in
  if journal_records (js_core s) meth path headers body && Z.eqb (je_status e) 200
  then (Some e, next, (je_status e, je_response e))
  else (None, {| js_sequence := js_sequence s; js_time := js_time next; js_core := js_core s |},
        (je_status e, je_response e)).

Theorem journal_handle_recorded : forall s now entropy meth path headers body e next reply,
  journal_handle s now entropy meth path headers body = (Some e, next, reply) ->
  journal_prepare s now entropy meth path headers body = (e, next) /\
  reply = (je_status e, je_response e).
Proof.
  intros s now entropy meth path headers body e next reply H. unfold journal_handle in H.
  destruct (journal_prepare s now entropy meth path headers body) as [e0 n0] eqn:P.
  destruct (_ && Z.eqb (je_status e0) 200); inversion H; subst; auto.
Qed.

Theorem journal_handle_unrecorded : forall s now entropy meth path headers body next reply,
  journal_handle s now entropy meth path headers body = (None, next, reply) ->
  js_core next = js_core s /\ js_sequence next = js_sequence s /\
  js_time next = Z.max (js_time s) now /\
  protocol_apply (js_time next) entropy meth path headers body (js_core s) = (js_core s, reply).
Proof.
  intros s now entropy meth path headers body next reply H. unfold journal_handle in H.
  unfold journal_prepare in H.
  destruct (protocol_apply (Z.max (js_time s) now) entropy meth path headers body (js_core s))
    as [core [status response]] eqn:P.
  cbn [je_status je_response js_time] in H.
  destruct (journal_records (js_core s) meth path headers body && Z.eqb status 200) eqn:R;
    inversion H; subst; clear H.
  cbn [js_core js_sequence js_time]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  assert (U : core = js_core s).
  { pose proof (protocol_apply_unchanged (Z.max (js_time s) now) entropy meth path headers body
      (js_core s)) as Un. rewrite P in Un. apply Un.
    apply andb_false_iff in R as [R|R]; [left; exact R|right; simpl].
    intro E; rewrite E in R; discriminate. }
  rewrite P, U; reflexivity.
Qed.

(** The state rebuilt from the persisted events agrees with the live state on
    everything but the clock floor, which the live state may hold higher. *)
Definition journal_related (replayed live : journal_state) : Prop :=
  js_core replayed = js_core live /\ js_sequence replayed = js_sequence live /\
  js_time replayed <= js_time live.

Theorem journal_related_refl : forall s, journal_related s s.
Proof. intros s; repeat split; lia. Qed.

Theorem journal_raise_related : forall s t, journal_related s (journal_raise_time s t).
Proof. intros s t; unfold journal_related, journal_raise_time; simpl; repeat split; lia. Qed.

Lemma journal_accept_related : forall replayed live e,
  journal_related replayed live -> js_time live <= je_time e ->
  journal_accept replayed e = journal_accept live e.
Proof.
  intros [rs rt rc] [ls lt lc] e [C [S T]] L; simpl in *; subst.
  unfold journal_accept; simpl.
  assert (A1 : Z.leb rt (je_time e) = true) by (apply Z.leb_le; lia).
  assert (A2 : Z.leb lt (je_time e) = true) by (apply Z.leb_le; lia).
  rewrite A1, A2; reflexivity.
Qed.

Theorem journal_handle_replays : forall initial events replayed live
    now entropy meth path headers body oe next reply,
  journal_replay initial events = Some replayed -> journal_related replayed live ->
  journal_handle live now entropy meth path headers body = (oe, next, reply) ->
  exists replayed',
    journal_replay initial (events ++ match oe with Some e => [e] | None => [] end) =
      Some replayed' /\
    journal_related replayed' next.
Proof.
  intros initial events replayed live now entropy meth path headers body oe next reply R Rel H.
  destruct oe as [e|].
  - apply journal_handle_recorded in H as [P _].
    exists next. split; [|apply journal_related_refl].
    rewrite journal_replay_app, R. simpl.
    assert (T : js_time live <= je_time e).
    { unfold journal_prepare in P.
      destruct (protocol_apply (Z.max (js_time live) now) entropy meth path headers body
        (js_core live)) as [core [status response]].
      inversion P; subst; simpl; lia. }
    rewrite (journal_accept_related replayed live e Rel T).
    rewrite (journal_prepare_replays _ _ _ _ _ _ _ _ _ P). reflexivity.
  - apply journal_handle_unrecorded in H as [C [S [T _]]].
    exists replayed. rewrite app_nil_r. split; [exact R|].
    destruct Rel as [C' [S' T']]. unfold journal_related.
    rewrite C, S, T. repeat split; try assumption. lia.
Qed.
