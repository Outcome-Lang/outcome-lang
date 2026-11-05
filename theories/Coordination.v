(** * A validating, serial delegation coordinator.

    All policy and state transitions here are extracted. The host supplies an
    ordered sequence of requests, a clock and fresh candidate identifiers, and
    durably records that sequence before returning a response. A committed
    reservation IS the protected local effect; there is no claim about exactly
    once execution of an arbitrary remote operation. Pending reservations remain
    charged until an authenticated release, including after restart. *)

From Stdlib Require Import String List Bool ZArith Lia.
From OC Require Import Delegation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Record coord_credential := mkCoordCredential {
  credential_secret : string;
  credential_principal : string
}.

Inductive coord_phase := Pending | Committed | Released.

Record coord_reservation := mkCoordReservation {
  reservation_id : string;
  reservation_owner : string;
  reservation_token : string;
  reservation_chain : list grant;
  reservation_audience : string;
  reservation_scope : string;
  reservation_resource : string;
  reservation_amount : Z;
  reservation_phase : coord_phase
}.

Inductive coord_command :=
| CmdExchange (subject_token target_client : string)
    (want_audiences want_scopes want_resources : list string)
    (want_expires want_depth want_budget want_uses : Z)
| CmdReserve (token audience scope resource : string) (amount : Z)
| CmdCommit (reservation : string)
| CmdRelease (reservation : string)
| CmdRevoke (token : string)
| CmdStatus (reservation : string).

Definition coord_command_eq_dec : forall a b : coord_command, {a = b} + {a <> b}.
Proof.
  decide equality; try apply string_dec; try apply Z.eq_dec;
    apply list_eq_dec; apply string_dec.
Defined.

Record coord_response := mkCoordResponse {
  response_ok : bool;
  response_status : string;
  response_reservation : string;
  response_receipt : string;
  response_token : string;
  response_expires : Z
}.

Record coord_receipt := mkCoordReceipt {
  receipt_principal : string;
  receipt_key : string;
  receipt_command : coord_command;
  receipt_response : coord_response
}.

Record coord_state := mkCoordState {
  coord_credentials : list coord_credential;
  coord_edges : list (string * string);
  coord_grants : list grant;
  coord_revoked : list string;
  coord_reservations : list coord_reservation;
  coord_receipts : list coord_receipt
}.

Definition coord_error (reason : string) :=
  mkCoordResponse false reason "" "" "" 0.
Definition coord_success (status rid : string) :=
  mkCoordResponse true status rid (if String.eqb status "committed" then rid else "") "" 0.

Definition coord_authenticate (secret : string) (cs : list coord_credential) : option string :=
  match filter (fun c => String.eqb secret (credential_secret c)) cs with
  | [c] => Some (credential_principal c)
  | _ => None
  end.

Definition coord_known (principal : string) (cs : list coord_credential) : bool :=
  existsb (fun c => String.eqb principal (credential_principal c)) cs.

Definition coord_edge_allowed (principal target : string) (edges : list (string * string)) : bool :=
  existsb (fun edge => String.eqb principal (fst edge) && String.eqb target (snd edge)) edges.

Lemma coord_edge_allowed_spec : forall principal target edges,
  coord_edge_allowed principal target edges = true <-> In (principal, target) edges.
Proof.
  intros principal target edges; unfold coord_edge_allowed; rewrite existsb_exists.
  split.
  - intros [[source dest] [Hin H]]. simpl in H.
    apply andb_true_iff in H as [Hs Hd]. apply String.eqb_eq in Hs, Hd. subst; assumption.
  - intros Hin; exists (principal, target); split; [assumption|].
    simpl; rewrite !String.eqb_refl; reflexivity.
Qed.

Fixpoint coord_nodupb (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (memberb x rest) && coord_nodupb rest
  end.

Lemma coord_nodupb_spec : forall xs, coord_nodupb xs = true <-> NoDup xs.
Proof.
  induction xs as [|x xs IH]; simpl.
  - split; intro; constructor.
  - rewrite andb_true_iff, not_memberb_spec, IH.
    split; [intros [H1 H2]; constructor; assumption | intro H; inversion H; auto].
Qed.

Fixpoint coord_lookup_grant (id : string) (gs : list grant) : option grant :=
  match gs with
  | [] => None
  | g :: rest => if String.eqb id (grant_id g) then Some g else coord_lookup_grant id rest
  end.

Lemma coord_lookup_grant_sound : forall id gs g,
  coord_lookup_grant id gs = Some g -> In g gs /\ grant_id g = id.
Proof.
  intros id gs; induction gs as [|a gs IH]; intros g H; simpl in H; [discriminate |].
  destruct (String.eqb id (grant_id a)) eqn:E.
  - injection H as <-. apply String.eqb_eq in E. split; [left; reflexivity | symmetry; assumption].
  - apply IH in H as [H1 H2]. split; [right; assumption | assumption].
Qed.

(** Chains are reconstructed from authoritative immutable records. Fuel makes
    missing roots and cycles reject; the grant checker independently verifies
    uniqueness and every parent edge. Callers cannot provide a chain. *)
Fixpoint coord_load_chain (fuel : nat) (gs : list grant) (id : string) : option (list grant) :=
  match fuel with
  | O => None
  | S n =>
      match coord_lookup_grant id gs with
      | None => None
      | Some g =>
          match parent_id g with
          | None => Some [g]
          | Some pid =>
              match coord_load_chain n gs pid with
              | Some rest => Some (g :: rest)
              | None => None
              end
          end
      end
  end.

Definition coord_chain (s : coord_state) (id : string) :=
  coord_load_chain (S (List.length (coord_grants s))) (coord_grants s) id.

Lemma coord_load_chain_authoritative : forall fuel gs id chain,
  coord_load_chain fuel gs id = Some chain ->
  Forall (fun g => In g gs) chain /\
  exists leaf rest, chain = leaf :: rest /\ grant_id leaf = id.
Proof.
  induction fuel as [|n IH]; intros gs id chain H; simpl in H; [discriminate |].
  destruct (coord_lookup_grant id gs) as [g|] eqn:E; [|discriminate].
  pose proof (coord_lookup_grant_sound _ _ _ E) as [Hg Hid].
  destruct (parent_id g) as [pid|].
  - destruct (coord_load_chain n gs pid) as [rest|] eqn:L; [|discriminate].
    injection H as <-. apply IH in L as [L _]. split.
    + constructor; assumption.
    + exists g, rest; auto.
  - injection H as <-. split.
    + constructor; [assumption | constructor].
    + exists g, []; auto.
Qed.

Definition coord_lookup_reservation (id : string) (rs : list coord_reservation) :=
  find (fun r => String.eqb id (reservation_id r)) rs.
Definition coord_lookup_receipt (principal key : string) (rs : list coord_receipt) :=
  find (fun r => String.eqb principal (receipt_principal r) && String.eqb key (receipt_key r)) rs.

Definition coord_is_charged (r : coord_reservation) : bool :=
  match reservation_phase r with Released => false | _ => true end.
Definition coord_charges (id : string) (r : coord_reservation) : bool :=
  coord_is_charged r && memberb id (map grant_id (reservation_chain r)).
Definition coord_budget_used (id : string) (rs : list coord_reservation) : Z :=
  fold_right (fun r total => if coord_charges id r then reservation_amount r + total else total) 0 rs.
Definition coord_uses_used (id : string) (rs : list coord_reservation) : Z :=
  fold_right (fun r total => if coord_charges id r then 1 + total else total) 0 rs.

Definition coord_quota_okb (gs : list grant) (rs : list coord_reservation) : bool :=
  forallb (fun g =>
    (0 <=? coord_budget_used (grant_id g) rs) &&
    (coord_budget_used (grant_id g) rs <=? budget_limit g) &&
    (0 <=? coord_uses_used (grant_id g) rs) &&
    (coord_uses_used (grant_id g) rs <=? uses_limit g)) gs.

Definition CoordQuotaSafe (s : coord_state) : Prop :=
  forall g, In g (coord_grants s) ->
    0 <= coord_budget_used (grant_id g) (coord_reservations s) <= budget_limit g /\
    0 <= coord_uses_used (grant_id g) (coord_reservations s) <= uses_limit g.

Lemma coord_quota_okb_spec : forall s,
  coord_quota_okb (coord_grants s) (coord_reservations s) = true <-> CoordQuotaSafe s.
Proof.
  intros s; unfold coord_quota_okb, CoordQuotaSafe. rewrite forallb_forall.
  split; intros H g Hg; specialize (H g Hg);
    repeat rewrite andb_true_iff in *; repeat rewrite Z.leb_le in *; tauto.
Qed.

Definition coord_reservation_wfb (gs : list grant) (r : coord_reservation) : bool :=
  (0 <=? reservation_amount r) &&
  negb (String.eqb (reservation_id r) "") &&
  forallb (fun g => existsb (grant_eqb g) gs) (reservation_chain r).

Definition coord_validb (s : coord_state) : bool :=
  coord_nodupb (map grant_id (coord_grants s)) &&
  forallb grant_wfb (coord_grants s) &&
  coord_nodupb (map reservation_id (coord_reservations s)) &&
  forallb (coord_reservation_wfb (coord_grants s)) (coord_reservations s) &&
  coord_quota_okb (coord_grants s) (coord_reservations s).

Definition CoordValid (s : coord_state) : Prop :=
  NoDup (map grant_id (coord_grants s)) /\
  Forall GrantWF (coord_grants s) /\
  NoDup (map reservation_id (coord_reservations s)) /\
  Forall (fun r => 0 <= reservation_amount r /\ reservation_id r <> "" /\
    Forall (fun g => In g (coord_grants s)) (reservation_chain r)) (coord_reservations s) /\
  CoordQuotaSafe s.

Lemma coord_reservation_wfb_spec : forall gs r,
  coord_reservation_wfb gs r = true <->
  0 <= reservation_amount r /\ reservation_id r <> "" /\
  Forall (fun g => In g gs) (reservation_chain r).
Proof.
  intros gs r; unfold coord_reservation_wfb.
  repeat rewrite andb_true_iff. rewrite Z.leb_le, Bool.negb_true_iff, String.eqb_neq.
  assert (E : forallb (fun g => existsb (grant_eqb g) gs) (reservation_chain r) = true <->
    Forall (fun g => In g gs) (reservation_chain r)).
  { rewrite forallb_forall, Forall_forall. split; intros H g Hg.
    - specialize (H g Hg). apply existsb_exists in H as [g' [Hin Heq]].
      apply grant_eqb_spec in Heq. subst; assumption.
    - apply existsb_exists. exists g. split; [apply H; assumption | apply grant_eqb_spec; reflexivity]. }
  rewrite E. tauto.
Qed.

Theorem coord_validb_spec : forall s, coord_validb s = true <-> CoordValid s.
Proof.
  intros s; unfold coord_validb, CoordValid.
  repeat rewrite andb_true_iff. rewrite !coord_nodupb_spec, coord_quota_okb_spec.
  assert (G : forallb grant_wfb (coord_grants s) = true <-> Forall GrantWF (coord_grants s)).
  { rewrite forallb_forall, Forall_forall; split; intros H g Hg; apply grant_wfb_spec; auto. }
  assert (R : forallb (coord_reservation_wfb (coord_grants s)) (coord_reservations s) = true <->
    Forall (fun r => 0 <= reservation_amount r /\ reservation_id r <> "" /\
      Forall (fun g => In g (coord_grants s)) (reservation_chain r)) (coord_reservations s)).
  { rewrite forallb_forall, Forall_forall; split; intros H r Hr; apply coord_reservation_wfb_spec; auto. }
  rewrite G, R. tauto.
Qed.

Definition coord_init (now : Z) (cs : list coord_credential)
    (edges : list (string * string)) (roots : list grant) : option coord_state :=
  let s := mkCoordState cs edges roots [] [] [] in
  if coord_nodupb (map credential_secret cs) &&
     coord_nodupb (map credential_principal cs) &&
     forallb (fun c => negb (String.eqb (credential_secret c) "") &&
       negb (String.eqb (credential_principal c) "")) cs &&
     forallb (fun edge => coord_known (fst edge) cs && coord_known (snd edge) cs) edges &&
     forallb (fun g => check_chain now [] [g] && coord_known (actor g) cs &&
       negb (String.eqb (grant_id g) "") && negb (String.eqb (subject g) "") &&
       negb (String.eqb (tenant g) "")) roots && coord_validb s
  then Some s else None.

Definition coord_with_grants (s : coord_state) gs :=
  mkCoordState (coord_credentials s) (coord_edges s) gs (coord_revoked s) (coord_reservations s) (coord_receipts s).
Definition coord_with_reservations (s : coord_state) rs :=
  mkCoordState (coord_credentials s) (coord_edges s) (coord_grants s) (coord_revoked s) rs (coord_receipts s).
Definition coord_with_revoked (s : coord_state) revoked :=
  mkCoordState (coord_credentials s) (coord_edges s) (coord_grants s) revoked (coord_reservations s) (coord_receipts s).
Definition coord_with_receipt (s : coord_state) r :=
  mkCoordState (coord_credentials s) (coord_edges s) (coord_grants s) (coord_revoked s) (coord_reservations s) (r :: coord_receipts s).

Definition coord_set_phase (phase : coord_phase) (r : coord_reservation) :=
  mkCoordReservation (reservation_id r) (reservation_owner r) (reservation_token r)
    (reservation_chain r) (reservation_audience r) (reservation_scope r)
    (reservation_resource r) (reservation_amount r) phase.
Definition coord_replace_phase id phase rs :=
  map (fun r => if String.eqb id (reservation_id r) then coord_set_phase phase r else r) rs.

(** [coord_step] constructs a candidate. [coord_apply] validates the ENTIRE
    candidate ledger before accepting it, including charges on every ancestor.
    This is a proved validating transition system, not unchecked SQL counters. *)
Definition coord_step (now : Z) (entropy principal : string) (cmd : coord_command) (s : coord_state)
    : coord_state * coord_response :=
  match cmd with
  | CmdExchange token target wa ws wr exp depth budget uses =>
      match coord_lookup_grant token (coord_grants s), coord_chain s token with
      | Some parent, Some chain =>
          let child := mkGrant entropy (Some token) (subject parent) (tenant parent)
            principal target ws wr wa now exp depth budget uses in
          if negb (String.eqb entropy "") &&
             negb (memberb entropy (map grant_id (coord_grants s))) &&
             coord_known target (coord_credentials s) &&
             coord_edge_allowed principal target (coord_edges s) &&
             check_chain now (coord_revoked s) chain && child_ok now principal parent child
          then (coord_with_grants s (child :: coord_grants s),
            mkCoordResponse true "issued" "" "" entropy (exp - now))
          else (s, coord_error "invalid_grant")
      | _, _ => (s, coord_error "invalid_grant")
      end
  | CmdReserve token audience scope resource amount =>
      match coord_chain s token with
      | Some chain =>
          if negb (String.eqb entropy "") &&
             negb (memberb entropy (map reservation_id (coord_reservations s))) &&
             (0 <=? amount) && eligible now (coord_revoked s) principal audience scope resource chain
          then let r := mkCoordReservation entropy principal token chain audience scope resource amount Pending in
            (coord_with_reservations s (r :: coord_reservations s), coord_success "pending" entropy)
          else (s, coord_error "invalid_grant")
      | None => (s, coord_error "invalid_grant")
      end
  | CmdCommit id =>
      match coord_lookup_reservation id (coord_reservations s) with
      | Some r =>
          if String.eqb principal (reservation_owner r) then
            match reservation_phase r with
            | Pending =>
                match coord_chain s (reservation_token r) with
                | Some chain =>
                    if eligible now (coord_revoked s) principal (reservation_audience r)
                      (reservation_scope r) (reservation_resource r) chain
                    then (coord_with_reservations s (coord_replace_phase id Committed (coord_reservations s)),
                      coord_success "committed" id)
                    else (s, coord_error "invalid_grant")
                | None => (s, coord_error "invalid_grant")
                end
            | Committed => (s, coord_success "committed" id)
            | Released => (s, coord_error "already_released")
            end
          else (s, coord_error "wrong_owner")
      | None => (s, coord_error "unknown_reservation")
      end
  | CmdRelease id =>
      match coord_lookup_reservation id (coord_reservations s) with
      | Some r =>
          if String.eqb principal (reservation_owner r) then
            match reservation_phase r with
            | Pending => (coord_with_reservations s (coord_replace_phase id Released (coord_reservations s)),
                coord_success "released" id)
            | Released => (s, coord_success "released" id)
            | Committed => (s, coord_error "already_committed")
            end
          else (s, coord_error "wrong_owner")
      | None => (s, coord_error "unknown_reservation")
      end
  | CmdRevoke token =>
      match coord_lookup_grant token (coord_grants s) with
      | Some g =>
          if String.eqb principal (actor g) || String.eqb principal (grantor g)
          then (coord_with_revoked s (if memberb token (coord_revoked s) then coord_revoked s else token :: coord_revoked s),
            coord_success "revoked" "")
          else (s, coord_error "wrong_owner")
      | None => (s, coord_error "invalid_grant")
      end
  | CmdStatus id =>
      match coord_lookup_reservation id (coord_reservations s) with
      | Some r =>
          if String.eqb principal (reservation_owner r)
          then (s, coord_success (match reservation_phase r with
            Pending => "pending" | Committed => "committed" | Released => "released" end) id)
          else (s, coord_error "wrong_owner")
      | None => (s, coord_error "unknown_reservation")
      end
  end.

Definition coord_apply (now : Z) (entropy credential request_id : string)
    (cmd : coord_command) (s : coord_state) : coord_state * coord_response :=
  match coord_authenticate credential (coord_credentials s) with
  | None => (s, coord_error "invalid_client")
  | Some principal =>
      if String.eqb request_id "" then (s, coord_error "invalid_request") else
      match coord_lookup_receipt principal request_id (coord_receipts s) with
      | Some r =>
          if coord_command_eq_dec cmd (receipt_command r)
          then (s, receipt_response r)
          else (s, coord_error "idempotency_conflict")
      | None =>
          let '(candidate, answer) := coord_step now entropy principal cmd s in
          if coord_validb candidate
          then (coord_with_receipt candidate (mkCoordReceipt principal request_id cmd answer), answer)
          else let denied := coord_error "quota_or_state_conflict" in
            (coord_with_receipt s (mkCoordReceipt principal request_id cmd denied), denied)
      end
  end.

Record coord_event := mkCoordEvent {
  event_now : Z;
  event_entropy : string;
  event_credential : string;
  event_request_id : string;
  event_command : coord_command
}.

Definition coord_event_apply (s : coord_state) (e : coord_event) :=
  coord_apply (event_now e) (event_entropy e) (event_credential e)
    (event_request_id e) (event_command e) s.
Fixpoint coord_replay (s : coord_state) (events : list coord_event) : coord_state :=
  match events with
  | [] => s
  | e :: rest => coord_replay (fst (coord_event_apply s e)) rest
  end.

Definition coord_effects (s : coord_state) : list coord_reservation :=
  filter (fun r => match reservation_phase r with Committed => true | _ => false end)
    (coord_reservations s).

(** ** Authentication and verified genesis *)

Theorem coord_authenticate_sound : forall secret cs principal,
  coord_authenticate secret cs = Some principal ->
  exists c, In c cs /\ credential_secret c = secret /\ credential_principal c = principal.
Proof.
  intros secret cs principal H; unfold coord_authenticate in H.
  destruct (filter (fun c => String.eqb secret (credential_secret c)) cs) as [|c [|c' rest]] eqn:E;
    try discriminate.
  injection H as <-. exists c.
  assert (Hin : In c (filter (fun c => String.eqb secret (credential_secret c)) cs))
    by (rewrite E; left; reflexivity).
  apply filter_In in Hin as [Hin Heq]. apply String.eqb_eq in Heq. auto.
Qed.

Theorem coord_init_valid : forall now cs edges roots s,
  coord_init now cs edges roots = Some s -> CoordValid s.
Proof.
  intros now cs edges roots s H; unfold coord_init in H.
  destruct (_ && coord_validb _) eqn:E; [|discriminate].
  injection H as <-. apply coord_validb_spec. apply andb_true_iff in E; tauto.
Qed.

Theorem coord_init_roots : forall now cs edges roots s,
  coord_init now cs edges roots = Some s ->
  Forall (fun g => Chain now [] [g]) roots /\
  NoDup (map credential_secret cs) /\ NoDup (map credential_principal cs).
Proof.
  intros now cs edges roots s H; unfold coord_init in H.
  destruct (_ && coord_validb _) eqn:E; [|discriminate].
  repeat rewrite andb_true_iff in E.
  destruct E as [[[[[Hsec Hpri] _] _] Hr] _].
  split.
  - apply Forall_forall. intros g Hg. apply forallb_forall with (x := g) in Hr; [|assumption].
    repeat rewrite andb_true_iff in Hr. apply check_chain_spec; tauto.
  - split; apply coord_nodupb_spec; assumption.
Qed.

(** ** The shared ledger is safe at every accepted transition. *)

Lemma coord_with_receipt_validb : forall s r,
  coord_validb (coord_with_receipt s r) = coord_validb s.
Proof. reflexivity. Qed.

Theorem coord_apply_validb : forall now entropy credential key cmd s,
  coord_validb s = true ->
  coord_validb (fst (coord_apply now entropy credential key cmd s)) = true.
Proof.
  intros now entropy credential key cmd s H; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|exact H].
  destruct (String.eqb key ""); [exact H|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [receipt|].
  - destruct (coord_command_eq_dec cmd (receipt_command receipt)); exact H.
  - destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate) eqn:E; simpl; rewrite coord_with_receipt_validb; assumption.
Qed.

Theorem coord_apply_preserves : forall now entropy credential key cmd s,
  CoordValid s -> CoordValid (fst (coord_apply now entropy credential key cmd s)).
Proof.
  intros; apply coord_validb_spec, coord_apply_validb, coord_validb_spec; assumption.
Qed.

Corollary coord_no_overspend : forall now entropy credential key cmd s,
  CoordValid s -> CoordQuotaSafe (fst (coord_apply now entropy credential key cmd s)).
Proof.
  intros. pose proof (coord_apply_preserves now entropy credential key cmd s H).
  unfold CoordValid in H0; tauto.
Qed.

Theorem coord_reserve_fits_every_ancestor : forall s id principal token chain audience scope resource amount g,
  In g chain -> In g (coord_grants s) ->
  let r := mkCoordReservation id principal token chain audience scope resource amount Pending in
  coord_validb (coord_with_reservations s (r :: coord_reservations s)) = true ->
  amount + coord_budget_used (grant_id g) (coord_reservations s) <= budget_limit g /\
  1 + coord_uses_used (grant_id g) (coord_reservations s) <= uses_limit g.
Proof.
  intros s id principal token chain audience scope resource amount g Hg Hstore r Hvalid.
  apply coord_validb_spec in Hvalid.
  destruct Hvalid as [_ [_ [_ [_ Hquota]]]].
  specialize (Hquota g Hstore). unfold coord_with_reservations in Hquota; simpl in Hquota.
  assert (M : memberb (grant_id g) (map grant_id chain) = true).
  { apply memberb_spec, in_map; assumption. }
  assert (C : coord_charges (grant_id g) r = true).
  { unfold coord_charges, coord_is_charged, r; simpl; exact M. }
  change (0 <= (if coord_charges (grant_id g) r then
    amount + coord_budget_used (grant_id g) (coord_reservations s)
    else coord_budget_used (grant_id g) (coord_reservations s)) <= budget_limit g /\
    0 <= (if coord_charges (grant_id g) r then
    1 + coord_uses_used (grant_id g) (coord_reservations s)
    else coord_uses_used (grant_id g) (coord_reservations s)) <= uses_limit g) in Hquota.
  rewrite C in Hquota.
  tauto.
Qed.

(** ** A successful reservation or new commit carries authoritative permission.
    A cached reply cannot enter either transition: [coord_apply] returns it
    without running [coord_step]. *)

Theorem coord_reserve_authorized : forall now entropy principal token audience scope resource amount s s' answer,
  coord_step now entropy principal (CmdReserve token audience scope resource amount) s = (s', answer) ->
  response_ok answer = true ->
  exists chain, coord_chain s token = Some chain /\
    Eligible now (coord_revoked s) principal audience scope resource chain /\
    Forall (fun g => In g (coord_grants s)) chain /\ 0 <= amount.
Proof.
  intros now entropy principal token audience scope resource amount s s' answer H Hok.
  cbn [coord_step] in H.
  destruct (coord_chain s token) as [chain|] eqn:E; [|inversion H; subst; discriminate].
  destruct (_ && eligible now (coord_revoked s) principal audience scope resource chain) eqn:G;
    inversion H; subst; simpl in Hok; try discriminate.
  exists chain. repeat rewrite andb_true_iff in G.
  split; [reflexivity|]. split; [apply eligible_spec; tauto|].
  split.
  - unfold coord_chain in E. apply coord_load_chain_authoritative in E; tauto.
  - apply Z.leb_le; tauto.
Qed.

Theorem coord_commit_pending_authorized : forall now entropy principal id s s' answer r,
  coord_lookup_reservation id (coord_reservations s) = Some r ->
  reservation_phase r = Pending ->
  coord_step now entropy principal (CmdCommit id) s = (s', answer) ->
  response_ok answer = true ->
  principal = reservation_owner r /\
  exists chain, coord_chain s (reservation_token r) = Some chain /\
    Eligible now (coord_revoked s) principal (reservation_audience r)
      (reservation_scope r) (reservation_resource r) chain /\
    Forall (fun g => In g (coord_grants s)) chain.
Proof.
  intros now entropy principal id s s' answer r L P H Hok.
  cbn [coord_step] in H. rewrite L in H.
  destruct (String.eqb principal (reservation_owner r)) eqn:O; [|inversion H; subst; discriminate].
  rewrite P in H. destruct (coord_chain s (reservation_token r)) as [chain|] eqn:E;
    [|inversion H; subst; discriminate].
  destruct (eligible now (coord_revoked s) principal (reservation_audience r)
    (reservation_scope r) (reservation_resource r) chain) eqn:A;
    inversion H; subst; simpl in Hok; try discriminate.
  split; [apply String.eqb_eq; assumption|]. exists chain.
  split; [reflexivity|]. split; [apply eligible_spec; assumption|].
  unfold coord_chain in E. apply coord_load_chain_authoritative in E; tauto.
Qed.

Theorem coord_issue_authorized : forall now entropy principal token target wa ws wr exp depth budget uses s s' answer,
  coord_step now entropy principal (CmdExchange token target wa ws wr exp depth budget uses) s = (s', answer) ->
  response_ok answer = true ->
  exists parent chain,
    coord_lookup_grant token (coord_grants s) = Some parent /\
    coord_chain s token = Some chain /\ Chain now (coord_revoked s) chain /\
    ChildOK now principal parent
      (mkGrant entropy (Some token) (subject parent) (tenant parent) principal target
        ws wr wa now exp depth budget uses) /\
    coord_grants s' = mkGrant entropy (Some token) (subject parent) (tenant parent)
      principal target ws wr wa now exp depth budget uses :: coord_grants s.
Proof.
  intros now entropy principal token target wa ws wr exp depth budget uses s s' answer H Hok.
  cbn [coord_step] in H.
  destruct (coord_lookup_grant token (coord_grants s)) as [parent|] eqn:L;
    [|inversion H; subst; discriminate].
  destruct (coord_chain s token) as [chain|] eqn:C; [|inversion H; subst; discriminate].
  destruct (_ && child_ok _ _ _ _) eqn:G;
    inversion H; subst; simpl in Hok; try discriminate.
  repeat rewrite andb_true_iff in G.
  exists parent, chain. split; [reflexivity|]. split; [reflexivity|].
  split; [apply check_chain_spec; tauto|]. split; [apply child_ok_spec; tauto|]. reflexivity.
Qed.

Theorem coord_revoke_authorized : forall now entropy principal token s s' answer,
  coord_step now entropy principal (CmdRevoke token) s = (s', answer) ->
  response_ok answer = true ->
  exists g, coord_lookup_grant token (coord_grants s) = Some g /\
    (principal = actor g \/ principal = grantor g).
Proof.
  intros now entropy principal token s s' answer H Hok; cbn [coord_step] in H.
  destruct (coord_lookup_grant token (coord_grants s)) as [g|] eqn:L; [|inversion H; subst; discriminate].
  destruct (String.eqb principal (actor g) || String.eqb principal (grantor g)) eqn:A;
    inversion H; subst; simpl in Hok; try discriminate.
  exists g. split; [reflexivity|]. apply orb_true_iff in A.
  destruct A as [A|A]; [left|right]; apply String.eqb_eq; assumption.
Qed.

(** ** Exact request replay is separate from fresh authorization. *)

Theorem coord_invalid_client_no_change : forall now entropy credential key cmd s,
  coord_authenticate credential (coord_credentials s) = None ->
  coord_apply now entropy credential key cmd s = (s, coord_error "invalid_client").
Proof. intros; unfold coord_apply; rewrite H; reflexivity. Qed.

Theorem coord_retry_exact : forall now entropy credential key cmd s principal r,
  coord_authenticate credential (coord_credentials s) = Some principal ->
  key <> "" -> coord_lookup_receipt principal key (coord_receipts s) = Some r ->
  cmd = receipt_command r ->
  coord_apply now entropy credential key cmd s = (s, receipt_response r).
Proof.
  intros now entropy credential key cmd s principal r A K L C.
  unfold coord_apply; rewrite A.
  assert (E : String.eqb key "" = false) by (apply String.eqb_neq; assumption).
  rewrite E, L. destruct (coord_command_eq_dec cmd (receipt_command r)); [reflexivity|contradiction].
Qed.

Theorem coord_retry_conflict : forall now entropy credential key cmd s principal r,
  coord_authenticate credential (coord_credentials s) = Some principal ->
  key <> "" -> coord_lookup_receipt principal key (coord_receipts s) = Some r ->
  cmd <> receipt_command r ->
  coord_apply now entropy credential key cmd s = (s, coord_error "idempotency_conflict").
Proof.
  intros now entropy credential key cmd s principal r A K L C.
  unfold coord_apply; rewrite A.
  assert (E : String.eqb key "" = false) by (apply String.eqb_neq; assumption).
  rewrite E, L. destruct (coord_command_eq_dec cmd (receipt_command r)); [contradiction|reflexivity].
Qed.

Theorem coord_committed_no_second_effect : forall now entropy principal id s r,
  coord_lookup_reservation id (coord_reservations s) = Some r ->
  reservation_owner r = principal -> reservation_phase r = Committed ->
  coord_step now entropy principal (CmdCommit id) s = (s, coord_success "committed" id).
Proof.
  intros; cbn [coord_step]; rewrite H, H0, String.eqb_refl, H1; reflexivity.
Qed.

(** ** Replay and the local protected effect ledger. *)

Theorem coord_replay_append : forall events more s,
  coord_replay s (events ++ more) = coord_replay (coord_replay s events) more.
Proof. induction events as [|e events IH]; intros more s; simpl; [reflexivity|apply IH]. Qed.

Theorem coord_replay_preserves : forall events s,
  CoordValid s -> CoordValid (coord_replay s events).
Proof.
  induction events as [|e events IH]; intros s H; simpl; [assumption|].
  apply IH, coord_apply_preserves; assumption.
Qed.

Theorem coord_restart_recovery : forall genesis committed later,
  coord_replay genesis (committed ++ later) = coord_replay (coord_replay genesis committed) later.
Proof. intros; apply coord_replay_append. Qed.

Lemma coord_filter_ids_nodup : forall rs,
  NoDup (map reservation_id rs) ->
  NoDup (map reservation_id
    (filter (fun r => match reservation_phase r with Committed => true | _ => false end) rs)).
Proof.
  induction rs as [|r rs IH]; simpl; intros H; [constructor|].
  inversion H as [|id ids Hnot Hdup]; subst.
  destruct (reservation_phase r); simpl; try (apply IH; assumption).
  constructor; [|apply IH; assumption]. intro Hin; apply Hnot.
  apply in_map_iff in Hin as [x [Eq Hin]]. apply filter_In in Hin as [Hin _].
  apply in_map_iff; exists x; auto.
Qed.

Theorem coord_effects_once : forall s, CoordValid s ->
  NoDup (map reservation_id (coord_effects s)).
Proof.
  intros s H; unfold coord_effects; apply coord_filter_ids_nodup.
  unfold CoordValid in H; tauto.
Qed.

Theorem coord_success_authenticated : forall now entropy credential key cmd s,
  response_ok (snd (coord_apply now entropy credential key cmd s)) = true ->
  exists principal, coord_authenticate credential (coord_credentials s) = Some principal.
Proof.
  intros now entropy credential key cmd s H; unfold coord_apply in H.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|] eqn:E.
  - exists principal; reflexivity.
  - discriminate.
Qed.

Theorem coord_fresh_success : forall now entropy credential key cmd s s' answer principal,
  coord_authenticate credential (coord_credentials s) = Some principal ->
  key <> "" -> coord_lookup_receipt principal key (coord_receipts s) = None ->
  coord_apply now entropy credential key cmd s = (s', answer) -> response_ok answer = true ->
  exists candidate, coord_step now entropy principal cmd s = (candidate, answer) /\
    coord_validb candidate = true /\
    s' = coord_with_receipt candidate (mkCoordReceipt principal key cmd answer).
Proof.
  intros now entropy credential key cmd s s' answer principal A K L H Hok.
  unfold coord_apply in H; rewrite A in H.
  assert (E : String.eqb key "" = false) by (apply String.eqb_neq; assumption).
  rewrite E, L in H.
  destruct (coord_step now entropy principal cmd s) as [candidate reply] eqn:S.
  destruct (coord_validb candidate) eqn:V; inversion H; subst; simpl in Hok; try discriminate.
  exists candidate; auto.
Qed.

Theorem coord_release_committed_forbidden : forall now entropy principal id s r,
  coord_lookup_reservation id (coord_reservations s) = Some r ->
  reservation_owner r = principal -> reservation_phase r = Committed ->
  coord_step now entropy principal (CmdRelease id) s = (s, coord_error "already_committed").
Proof. intros; cbn [coord_step]; rewrite H, H0, String.eqb_refl, H1; reflexivity. Qed.
Theorem coord_step_credentials_immutable : forall now entropy principal cmd s,
  coord_credentials (fst (coord_step now entropy principal cmd s)) = coord_credentials s.
Proof.
  intros; destruct cmd; cbn [coord_step];
    repeat match goal with
    | |- context [match ?e with _ => _ end] => destruct e eqn:?
    end; reflexivity.
Qed.

Theorem coord_step_grants_grow : forall now entropy principal cmd s g,
  In g (coord_grants s) -> In g (coord_grants (fst (coord_step now entropy principal cmd s))).
Proof.
  intros now entropy principal cmd s g Hin; destruct cmd; cbn [coord_step];
    repeat match goal with
    | |- context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl; auto.
Qed.

Theorem coord_step_revocation_monotone : forall now entropy principal cmd s id,
  In id (coord_revoked s) -> In id (coord_revoked (fst (coord_step now entropy principal cmd s))).
Proof.
  intros now entropy principal cmd s id Hin; destruct cmd; cbn [coord_step];
    repeat match goal with
    | |- context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl; auto.
Qed.

Theorem coord_apply_revocation_monotone : forall now entropy credential key cmd s id,
  In id (coord_revoked s) -> In id (coord_revoked (fst (coord_apply now entropy credential key cmd s))).
Proof.
  intros now entropy credential key cmd s id Hin; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|exact Hin].
  destruct (String.eqb key ""); [exact Hin|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); exact Hin.
  - pose proof (coord_step_revocation_monotone now entropy principal cmd s id Hin) as M.
    destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate); simpl in *; assumption.
Qed.

(** ** The operator's mandatory delegation graph and trusted root provenance. *)

Theorem coord_issue_uses_allowed_edge : forall now entropy principal token target wa ws wr exp depth budget uses s s' answer,
  coord_step now entropy principal (CmdExchange token target wa ws wr exp depth budget uses) s = (s', answer) ->
  response_ok answer = true -> In (principal, target) (coord_edges s).
Proof.
  intros now entropy principal token target wa ws wr exp depth budget uses s s' answer H Hok.
  cbn [coord_step] in H.
  destruct (coord_lookup_grant token (coord_grants s)) as [parent|] eqn:L;
    [|inversion H; subst; discriminate].
  destruct (coord_chain s token) as [chain|] eqn:C; [|inversion H; subst; discriminate].
  destruct (_ && child_ok _ _ _ _) eqn:G;
    inversion H; subst; simpl in Hok; try discriminate.
  repeat rewrite andb_true_iff in G. apply coord_edge_allowed_spec; tauto.
Qed.

Theorem coord_step_edges_immutable : forall now entropy principal cmd s,
  coord_edges (fst (coord_step now entropy principal cmd s)) = coord_edges s.
Proof.
  intros; destruct cmd; cbn [coord_step];
    repeat match goal with
    | |- context [match ?e with _ => _ end] => destruct e eqn:?
    end; reflexivity.
Qed.

Theorem coord_apply_edges_immutable : forall now entropy credential key cmd s,
  coord_edges (fst (coord_apply now entropy credential key cmd s)) = coord_edges s.
Proof.
  intros; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|reflexivity].
  destruct (String.eqb key ""); [reflexivity|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); reflexivity.
  - pose proof (coord_step_edges_immutable now entropy principal cmd s) as M.
    destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate); simpl in *; auto.
Qed.

Inductive CoordDerived (roots : list grant) : grant -> Prop :=
| CoordRoot : forall g, In g roots -> CoordDerived roots g
| CoordChild : forall parent child, CoordDerived roots parent -> Edge parent child -> CoordDerived roots child.

Definition CoordProvenance (roots : list grant) (s : coord_state) : Prop :=
  Forall (CoordDerived roots) (coord_grants s).

Theorem coord_step_grant_origin : forall now entropy principal cmd s g,
  In g (coord_grants (fst (coord_step now entropy principal cmd s))) ->
  In g (coord_grants s) \/ exists parent, In parent (coord_grants s) /\ Edge parent g.
Proof.
  intros now entropy principal cmd s g Hin.
  destruct cmd as [token target wa ws wr exp depth budget uses|token audience scope resource amount|id|id|token|id].
  - cbn [coord_step] in Hin.
    destruct (coord_lookup_grant token (coord_grants s)) as [parent|] eqn:L;
      [|simpl in Hin; auto].
    destruct (coord_chain s token) as [chain|] eqn:C; [|simpl in Hin; auto].
    destruct (_ && child_ok _ _ _ _) eqn:G; simpl in Hin; [|auto].
    destruct Hin as [<-|Hin]; [|auto]. right; exists parent; split.
    + apply coord_lookup_grant_sound in L; tauto.
    + repeat rewrite andb_true_iff in G.
      assert (A : child_ok now principal parent
        (mkGrant entropy (Some token) (subject parent) (tenant parent) principal target
          ws wr wa now exp depth budget uses) = true) by tauto.
      apply child_ok_spec in A. unfold ChildOK in A; tauto.
  - cbn [coord_step] in Hin;
    repeat match type of Hin with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in Hin; auto.
  - cbn [coord_step] in Hin;
    repeat match type of Hin with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in Hin; auto.
  - cbn [coord_step] in Hin;
    repeat match type of Hin with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in Hin; auto.
  - cbn [coord_step] in Hin;
    repeat match type of Hin with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in Hin; auto.
  - cbn [coord_step] in Hin;
    repeat match type of Hin with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in Hin; auto.
Qed.

Theorem coord_step_provenance : forall roots now entropy principal cmd s,
  CoordProvenance roots s -> CoordProvenance roots (fst (coord_step now entropy principal cmd s)).
Proof.
  intros roots now entropy principal cmd s H; unfold CoordProvenance in *.
  apply Forall_forall; intros g Hg.
  apply coord_step_grant_origin in Hg as [Old|[parent [Hp Hedge]]].
  - apply Forall_forall with (x := g) in H; assumption.
  - eapply CoordChild; [|exact Hedge]. apply Forall_forall with (x := parent) in H; assumption.
Qed.

Theorem coord_apply_provenance : forall roots now entropy credential key cmd s,
  CoordProvenance roots s -> CoordProvenance roots (fst (coord_apply now entropy credential key cmd s)).
Proof.
  intros roots now entropy credential key cmd s H; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|exact H].
  destruct (String.eqb key ""); [exact H|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); exact H.
  - pose proof (coord_step_provenance roots now entropy principal cmd s H) as M.
    destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate); unfold CoordProvenance in *; simpl in *; assumption.
Qed.

Theorem coord_init_provenance : forall now cs edges roots s,
  coord_init now cs edges roots = Some s -> CoordProvenance roots s.
Proof.
  intros now cs edges roots s H; unfold coord_init in H.
  destruct (_ && coord_validb _) eqn:E; [|discriminate].
  injection H as <-. unfold CoordProvenance; simpl.
  apply Forall_forall; intros g Hg; apply CoordRoot; assumption.
Qed.

Theorem coord_replay_provenance : forall events roots s,
  CoordProvenance roots s -> CoordProvenance roots (coord_replay s events).
Proof.
  induction events as [|e events IH]; intros roots s H; simpl; [assumption|].
  apply IH, coord_apply_provenance; assumption.
Qed.

Theorem coord_apply_credentials_immutable : forall now entropy credential key cmd s,
  coord_credentials (fst (coord_apply now entropy credential key cmd s)) = coord_credentials s.
Proof.
  intros; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|reflexivity].
  destruct (String.eqb key ""); [reflexivity|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); reflexivity.
  - pose proof (coord_step_credentials_immutable now entropy principal cmd s) as M.
    destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate); simpl in *; auto.
Qed.

Theorem coord_apply_grants_grow : forall now entropy credential key cmd s g,
  In g (coord_grants s) -> In g (coord_grants (fst (coord_apply now entropy credential key cmd s))).
Proof.
  intros now entropy credential key cmd s g Hin; unfold coord_apply.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|exact Hin].
  destruct (String.eqb key ""); [exact Hin|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); exact Hin.
  - pose proof (coord_step_grants_grow now entropy principal cmd s g Hin) as M.
    destruct (coord_step now entropy principal cmd s) as [candidate answer].
    destruct (coord_validb candidate); simpl in *; assumption.
Qed.

Theorem coord_step_failure_no_change : forall now entropy principal cmd s,
  response_ok (snd (coord_step now entropy principal cmd s)) = false ->
  fst (coord_step now entropy principal cmd s) = s.
Proof.
  intros now entropy principal cmd s H; destruct cmd; cbn [coord_step] in H |- *;
    repeat match type of H with
    | context [match ?e with _ => _ end] => destruct e eqn:?
    end; simpl in H |- *; try discriminate; reflexivity.
Qed.

Theorem coord_failure_no_effect : forall now entropy credential key cmd s,
  response_ok (snd (coord_apply now entropy credential key cmd s)) = false ->
  coord_effects (fst (coord_apply now entropy credential key cmd s)) = coord_effects s.
Proof.
  intros now entropy credential key cmd s H; unfold coord_apply in H |- *.
  destruct (coord_authenticate credential (coord_credentials s)) as [principal|]; [|reflexivity].
  destruct (String.eqb key ""); [reflexivity|].
  destruct (coord_lookup_receipt principal key (coord_receipts s)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); reflexivity.
  - destruct (coord_step now entropy principal cmd s) as [candidate answer] eqn:E.
    destruct (coord_validb candidate); [|reflexivity]. simpl in H.
    assert (C : candidate = s).
    { pose proof (coord_step_failure_no_change now entropy principal cmd s) as P.
      rewrite E in P. simpl in P. apply P; assumption. }
    subst; reflexivity.
Qed.

Theorem coord_release_authorized : forall now entropy principal id s s' answer,
  coord_step now entropy principal (CmdRelease id) s = (s', answer) ->
  response_ok answer = true ->
  exists r, coord_lookup_reservation id (coord_reservations s) = Some r /\
    principal = reservation_owner r /\ reservation_phase r <> Committed.
Proof.
  intros now entropy principal id s s' answer H Hok; cbn [coord_step] in H.
  destruct (coord_lookup_reservation id (coord_reservations s)) as [r|] eqn:L;
    [|inversion H; subst; discriminate].
  destruct (String.eqb principal (reservation_owner r)) eqn:O;
    [|inversion H; subst; discriminate].
  destruct (reservation_phase r) eqn:P; inversion H; subst; simpl in Hok; try discriminate;
    (exists r; split; [reflexivity|]; split; [apply String.eqb_eq; assumption|rewrite P; discriminate]).
Qed.

Theorem coord_status_authorized : forall now entropy principal id s s' answer,
  coord_step now entropy principal (CmdStatus id) s = (s', answer) ->
  response_ok answer = true ->
  exists r, coord_lookup_reservation id (coord_reservations s) = Some r /\ principal = reservation_owner r.
Proof.
  intros now entropy principal id s s' answer H Hok; cbn [coord_step] in H.
  destruct (coord_lookup_reservation id (coord_reservations s)) as [r|] eqn:L;
    [|inversion H; subst; discriminate].
  destruct (String.eqb principal (reservation_owner r)) eqn:O;
    [|inversion H; subst; discriminate].
  exists r; split; [reflexivity|apply String.eqb_eq; assumption].
Qed.

Theorem coord_released_commit_forbidden : forall now entropy principal id s r,
  coord_lookup_reservation id (coord_reservations s) = Some r ->
  reservation_owner r = principal -> reservation_phase r = Released ->
  coord_step now entropy principal (CmdCommit id) s = (s, coord_error "already_released").
Proof. intros; cbn [coord_step]; rewrite H, H0, String.eqb_refl, H1; reflexivity. Qed.
