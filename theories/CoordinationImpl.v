(** * An indexed implementation of the coordinator, proved to refine the spec.

    [Coordination.v] states the coordinator over lists, which keeps its
    theorems simple but makes every request linear in the history. Here the
    same machine keeps balanced search trees (AVL maps):

    - grants and revocations by id;
    - each reservation's current version by id;
    - the budget and use totals charged to every grant;
    - for each grant, the reservations whose chain includes it;
    - receipts by (principal, request key).

    The spec's lists of grants, revocations, reservation ids and receipts are
    still kept, but only ever prepended to (constant time); no request walks
    them. [impl_abs] maps an implementation state to the spec state it
    represents, and [impl_apply_refines] proves that every request produces
    exactly the spec's successor state and response. All theorems about
    [coord_apply] therefore hold for the deployed implementation.

    Per request the cost is logarithmic in the number of grants, reservations
    and receipts, times the delegation depth; a revocation additionally visits
    the reservations charged under the revoked grant. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Stdlib Require Import FMapAVL FMapFacts OrderedTypeEx.
From OC Require Import Delegation Coordination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module SM := FMapAVL.Make String_as_OT.
Module SF := FMapFacts.WFacts SM.
Module KeyOT := PairOrderedType String_as_OT String_as_OT.
Module PM := FMapAVL.Make KeyOT.
Module PF := FMapFacts.WFacts PM.

Lemma sm_find_add : forall A (m : SM.t A) x y v,
  SM.find y (SM.add x v m) = if String.eqb x y then Some v else SM.find y m.
Proof.
  intros A m x y v. destruct (String.eqb x y) eqn:E.
  - apply String.eqb_eq in E. apply SF.add_eq_o. exact E.
  - apply String.eqb_neq in E. apply SF.add_neq_o. exact E.
Qed.

Lemma sm_mem_find : forall A (m : SM.t A) x,
  SM.mem x m = match SM.find x m with Some _ => true | None => false end.
Proof. intros; apply SF.mem_find_b. Qed.

Lemma pm_find_add : forall A (m : PM.t A) p k p' k' v,
  PM.find (p', k') (PM.add (p, k) v m) =
  if String.eqb p p' && String.eqb k k' then Some v else PM.find (p', k') m.
Proof.
  intros A m p k p' k' v.
  destruct (String.eqb p p') eqn:E1; destruct (String.eqb k k') eqn:E2; simpl.
  - apply String.eqb_eq in E1, E2. apply PF.add_eq_o. split; assumption.
  - apply PF.add_neq_o. intros [_ H]. apply String.eqb_neq in E2. exact (E2 H).
  - apply PF.add_neq_o. intros [H _]. apply String.eqb_neq in E1. exact (E1 H).
  - apply PF.add_neq_o. intros [H _]. apply String.eqb_neq in E1. exact (E1 H).
Qed.

(** ** State *)

Record coord_impl := mkImpl {
  ci_credentials : list coord_credential;
  ci_edges : list (string * string);
  ci_grants : list grant;
  ci_grant_map : SM.t grant;
  ci_grant_count : nat;
  ci_revoked : list string;
  ci_revoked_map : SM.t unit;
  ci_log : list string;
  ci_res : SM.t coord_reservation;
  ci_charges : SM.t (Z * Z);
  ci_deps : SM.t (list string);
  ci_receipts : list coord_receipt;
  ci_receipt_map : PM.t coord_receipt
}.

(** The reservations in log order, each in its current version. *)
Fixpoint res_of (m : SM.t coord_reservation) (log : list string) : list coord_reservation :=
  match log with
  | [] => []
  | id :: rest =>
      match SM.find id m with
      | Some r => r :: res_of m rest
      | None => res_of m rest
      end
  end.

Definition impl_abs (i : coord_impl) : coord_state :=
  mkCoordState (ci_credentials i) (ci_edges i) (ci_grants i) (ci_revoked i)
    (res_of (ci_res i) (ci_log i)) (ci_receipts i).

Definition charge_of (x : string) (c : SM.t (Z * Z)) : Z * Z :=
  match SM.find x c with Some v => v | None => (0, 0) end.
Definition deps_of (x : string) (d : SM.t (list string)) : list string :=
  match SM.find x d with Some l => l | None => [] end.

Definition ResInv (log : list string) (res : SM.t coord_reservation)
    (charges : SM.t (Z * Z)) (deps : SM.t (list string)) : Prop :=
  NoDup log /\
  (forall id, SM.find id res <> None <-> In id log) /\
  (forall id r, SM.find id res = Some r -> reservation_id r = id) /\
  (forall x, fst (charge_of x charges) = coord_budget_used x (res_of res log) /\
             snd (charge_of x charges) = coord_uses_used x (res_of res log)) /\
  (forall r g, In r (res_of res log) -> In g (reservation_chain r) ->
     In (reservation_id r) (deps_of (grant_id g) deps)) /\
  (forall r, In r (res_of res log) -> NoDup (map grant_id (reservation_chain r))).

Definition ImplInv (i : coord_impl) : Prop :=
  (forall id, SM.find id (ci_grant_map i) = coord_lookup_grant id (ci_grants i)) /\
  ci_grant_count i = List.length (ci_grants i) /\
  (forall id, SM.mem id (ci_revoked_map i) = memberb id (ci_revoked i)) /\
  ResInv (ci_log i) (ci_res i) (ci_charges i) (ci_deps i) /\
  (forall p k, PM.find (p, k) (ci_receipt_map i) = coord_lookup_receipt p k (ci_receipts i)).

(** ** Indexed versions of the spec's lookups and checks *)

Fixpoint impl_load_chain (fuel : nat) (m : SM.t grant) (id : string) : option (list grant) :=
  match fuel with
  | O => None
  | S n =>
      match SM.find id m with
      | None => None
      | Some g =>
          match parent_id g with
          | None => Some [g]
          | Some pid =>
              match impl_load_chain n m pid with
              | Some rest => Some (g :: rest)
              | None => None
              end
          end
      end
  end.

Definition impl_chain (i : coord_impl) (id : string) :=
  impl_load_chain (S (ci_grant_count i)) (ci_grant_map i) id.

Fixpoint impl_check_chain (now : Z) (rv : SM.t unit) (chain : list grant) : bool :=
  match chain with
  | [] => false
  | g :: rest =>
      (liveb now g && negb (SM.mem (grant_id g) rv)) &&
      negb (memberb (grant_id g) (map grant_id rest)) &&
      match rest with
      | [] => root_ok g
      | parent :: _ => check_edge parent g && impl_check_chain now rv rest
      end
  end.

Definition impl_eligible (now : Z) (rv : SM.t unit)
    (principal audience scope resource : string) (chain : list grant) : bool :=
  match chain with
  | [] => false
  | leaf :: _ => impl_check_chain now rv chain &&
      String.eqb principal (actor leaf) &&
      memberb audience (audiences leaf) && memberb scope (scopes leaf) &&
      memberb resource (resources leaf)
  end.

Definition impl_exchange_gate (now : Z) (entropy principal target : string)
    (parent : grant) (chain : list grant) (i : coord_impl) : bool :=
  negb (String.eqb entropy "") &&
  negb (SM.mem entropy (ci_grant_map i)) &&
  coord_known target (ci_credentials i) &&
  coord_edge_allowed principal target (ci_edges i) &&
  impl_check_chain now (ci_revoked_map i) chain &&
  String.eqb principal (actor parent).

Definition impl_fits (chain : list grant) (amount : Z) (c : SM.t (Z * Z)) : bool :=
  forallb (fun g =>
    (amount + fst (charge_of (grant_id g) c) <=? budget_limit g) &&
    (1 + snd (charge_of (grant_id g) c) <=? uses_limit g)) chain.

Fixpoint charges_add (chain : list grant) (db du : Z) (c : SM.t (Z * Z)) : SM.t (Z * Z) :=
  match chain with
  | [] => c
  | g :: rest =>
      charges_add rest db du
        (SM.add (grant_id g)
          (fst (charge_of (grant_id g) c) + db, snd (charge_of (grant_id g) c) + du) c)
  end.

Fixpoint deps_add (chain : list grant) (id : string) (d : SM.t (list string)) : SM.t (list string) :=
  match chain with
  | [] => d
  | g :: rest => deps_add rest id (SM.add (grant_id g) (id :: deps_of (grant_id g) d) d)
  end.

Definition impl_release_one (id : string) (rc : SM.t coord_reservation * SM.t (Z * Z))
    : SM.t coord_reservation * SM.t (Z * Z) :=
  let '(res, charges) := rc in
  match SM.find id res with
  | Some r =>
      if coord_pending r then
        (SM.add id (coord_set_phase Released r) res,
         charges_add (reservation_chain r) (- reservation_amount r) (-1) charges)
      else rc
  | None => rc
  end.

Definition impl_release_dependent (token : string) (rc : SM.t coord_reservation * SM.t (Z * Z))
    (id : string) : SM.t coord_reservation * SM.t (Z * Z) :=
  match SM.find id (fst rc) with
  | Some r =>
      if memberb token (map grant_id (reservation_chain r)) then impl_release_one id rc else rc
  | None => rc
  end.

(** ** State updates *)

Definition impl_with_grant (i : coord_impl) (g : grant) :=
  mkImpl (ci_credentials i) (ci_edges i) (g :: ci_grants i)
    (SM.add (grant_id g) g (ci_grant_map i)) (S (ci_grant_count i))
    (ci_revoked i) (ci_revoked_map i) (ci_log i) (ci_res i) (ci_charges i) (ci_deps i)
    (ci_receipts i) (ci_receipt_map i).

Definition impl_with_reservation (i : coord_impl) (r : coord_reservation) :=
  mkImpl (ci_credentials i) (ci_edges i) (ci_grants i) (ci_grant_map i) (ci_grant_count i)
    (ci_revoked i) (ci_revoked_map i) (reservation_id r :: ci_log i)
    (SM.add (reservation_id r) r (ci_res i))
    (charges_add (reservation_chain r) (reservation_amount r) 1 (ci_charges i))
    (deps_add (reservation_chain r) (reservation_id r) (ci_deps i))
    (ci_receipts i) (ci_receipt_map i).

Definition impl_with_res (i : coord_impl) (rc : SM.t coord_reservation * SM.t (Z * Z)) :=
  mkImpl (ci_credentials i) (ci_edges i) (ci_grants i) (ci_grant_map i) (ci_grant_count i)
    (ci_revoked i) (ci_revoked_map i) (ci_log i) (fst rc) (snd rc) (ci_deps i)
    (ci_receipts i) (ci_receipt_map i).

Definition impl_with_revoked (i : coord_impl) (token : string) :=
  if SM.mem token (ci_revoked_map i) then i else
  mkImpl (ci_credentials i) (ci_edges i) (ci_grants i) (ci_grant_map i) (ci_grant_count i)
    (token :: ci_revoked i) (SM.add token tt (ci_revoked_map i)) (ci_log i) (ci_res i)
    (ci_charges i) (ci_deps i) (ci_receipts i) (ci_receipt_map i).

Definition impl_with_receipt (i : coord_impl) (r : coord_receipt) :=
  mkImpl (ci_credentials i) (ci_edges i) (ci_grants i) (ci_grant_map i) (ci_grant_count i)
    (ci_revoked i) (ci_revoked_map i) (ci_log i) (ci_res i) (ci_charges i) (ci_deps i)
    (r :: ci_receipts i) (PM.add (receipt_principal r, receipt_key r) r (ci_receipt_map i)).

(** ** The implementation's transition, mirroring [coord_step] *)

Definition impl_step (now : Z) (entropy principal : string) (cmd : coord_command) (i : coord_impl)
    : coord_impl * coord_response :=
  match cmd with
  | CmdExchange token target wa ws wr exp depth budget uses =>
      match SM.find token (ci_grant_map i), impl_chain i token with
      | Some parent, Some chain =>
          let child := mkGrant entropy (Some token) (subject parent) (tenant parent)
            principal target ws wr wa now exp depth budget uses in
          if impl_exchange_gate now entropy principal target parent chain i
          then if subsetb wa (audiences parent) && subsetb wr (resources parent)
            then if child_ok now principal parent child
              then (impl_with_grant i child,
                mkCoordResponse true "issued" "" "" entropy (exp - now))
              else (i, coord_error "invalid_grant")
            else (i, coord_error "invalid_target")
          else (i, coord_error "invalid_grant")
      | _, _ => (i, coord_error "invalid_grant")
      end
  | CmdReserve token audience scope resource amount =>
      match impl_chain i token with
      | Some chain =>
          if negb (String.eqb entropy "") && negb (SM.mem entropy (ci_res i)) &&
             (0 <=? amount) &&
             impl_eligible now (ci_revoked_map i) principal audience scope resource chain
          then if impl_fits chain amount (ci_charges i)
            then (impl_with_reservation i
                (mkCoordReservation entropy principal token chain audience scope resource amount Pending),
              coord_success "pending" entropy)
            else (i, coord_error "quota_or_state_conflict")
          else (i, coord_error "invalid_grant")
      | None => (i, coord_error "invalid_grant")
      end
  | CmdCommit id =>
      match SM.find id (ci_res i) with
      | Some r =>
          if String.eqb principal (reservation_owner r) then
            match reservation_phase r with
            | Pending =>
                match impl_chain i (reservation_token r) with
                | Some chain =>
                    if impl_eligible now (ci_revoked_map i) principal (reservation_audience r)
                      (reservation_scope r) (reservation_resource r) chain
                    then (impl_with_res i (SM.add id (coord_set_phase Committed r) (ci_res i), ci_charges i),
                      coord_success "committed" id)
                    else (i, coord_error "invalid_grant")
                | None => (i, coord_error "invalid_grant")
                end
            | Committed => (i, coord_success "committed" id)
            | Released => (i, coord_error "already_released")
            end
          else (i, coord_error "invalid_reservation")
      | None => (i, coord_error "invalid_reservation")
      end
  | CmdRelease id =>
      match SM.find id (ci_res i) with
      | Some r =>
          if String.eqb principal (reservation_owner r) then
            match reservation_phase r with
            | Pending => (impl_with_res i (impl_release_one id (ci_res i, ci_charges i)),
                coord_success "released" id)
            | Released => (i, coord_success "released" id)
            | Committed => (i, coord_error "already_committed")
            end
          else (i, coord_error "invalid_reservation")
      | None => (i, coord_error "invalid_reservation")
      end
  | CmdRevoke token =>
      match SM.find token (ci_grant_map i) with
      | Some g =>
          if coord_may_revoke principal g
          then (impl_with_revoked (impl_with_res i
                  (fold_left (impl_release_dependent token) (deps_of token (ci_deps i))
                    (ci_res i, ci_charges i))) token,
            coord_success "revoked" "")
          else (i, coord_error "invalid_grant")
      | None => (i, coord_error "invalid_grant")
      end
  | CmdStatus id =>
      match SM.find id (ci_res i) with
      | Some r =>
          if String.eqb principal (reservation_owner r)
          then (i, coord_success (match reservation_phase r with
            Pending => "pending" | Committed => "committed" | Released => "released" end) id)
          else (i, coord_error "invalid_reservation")
      | None => (i, coord_error "invalid_reservation")
      end
  end.

Definition impl_apply (now : Z) (entropy credential request_id : string)
    (cmd : coord_command) (i : coord_impl) : coord_impl * coord_response :=
  match coord_authenticate credential (ci_credentials i) with
  | None => (i, coord_error "invalid_client")
  | Some principal =>
      if String.eqb request_id "" then (i, coord_error "invalid_request") else
      match PM.find (principal, request_id) (ci_receipt_map i) with
      | Some r =>
          if coord_command_eq_dec cmd (receipt_command r)
          then (i, receipt_response r)
          else (i, coord_error "idempotency_conflict")
      | None =>
          let '(candidate, answer) := impl_step now entropy principal cmd i in
          if response_ok answer
          then (impl_with_receipt candidate (mkCoordReceipt principal request_id cmd answer), answer)
          else (i, answer)
      end
  end.

(** A spec state with no history yet, e.g. a validated genesis. *)
Definition impl_init (s : coord_state) : coord_impl :=
  mkImpl (coord_credentials s) (coord_edges s) (coord_grants s)
    (fold_right (fun g m => SM.add (grant_id g) g m) (SM.empty grant) (coord_grants s))
    (List.length (coord_grants s)) [] (SM.empty unit) [] (SM.empty coord_reservation)
    (SM.empty (Z * Z)) (SM.empty (list string)) [] (PM.empty coord_receipt).

(** ** List facts about the spec *)

Lemma lookup_grant_cons : forall id g gs,
  coord_lookup_grant id (g :: gs) =
  if String.eqb id (grant_id g) then Some g else coord_lookup_grant id gs.
Proof. reflexivity. Qed.

Lemma memberb_grant_ids : forall x gs,
  memberb x (map grant_id gs) =
  match coord_lookup_grant x gs with Some _ => true | None => false end.
Proof.
  intros x gs; induction gs as [|g gs IH]; [reflexivity|].
  rewrite lookup_grant_cons. unfold memberb in *; simpl.
  destruct (String.eqb x (grant_id g)); [reflexivity|exact IH].
Qed.

Lemma memberb_reservation_ids : forall x rs,
  memberb x (map reservation_id rs) =
  match coord_lookup_reservation x rs with Some _ => true | None => false end.
Proof.
  intros x rs; induction rs as [|r rs IH]; [reflexivity|].
  unfold coord_lookup_reservation, memberb in *; simpl.
  destruct (String.eqb x (reservation_id r)); [reflexivity|exact IH].
Qed.

Lemma set_when_ext : forall p q phase rs,
  (forall r, In r rs -> p r = q r) -> coord_set_when p phase rs = coord_set_when q phase rs.
Proof.
  intros p q phase rs H; induction rs as [|r rs IH]; [reflexivity|].
  rewrite !coord_set_when_cons, H by (left; reflexivity).
  rewrite IH; [reflexivity|]. intros r' Hr'; apply H; right; exact Hr'.
Qed.

Lemma set_when_none : forall p phase rs,
  (forall r, In r rs -> p r = false) -> coord_set_when p phase rs = rs.
Proof.
  intros p phase rs H; induction rs as [|r rs IH]; [reflexivity|].
  rewrite coord_set_when_cons, H by (left; reflexivity).
  rewrite IH; [reflexivity|]. intros r' Hr'; apply H; right; exact Hr'.
Qed.

Lemma set_when_in : forall p phase rs r,
  In r (coord_set_when p phase rs) ->
  exists r0, In r0 rs /\ reservation_id r = reservation_id r0 /\
    reservation_chain r = reservation_chain r0.
Proof.
  intros p phase rs r; induction rs as [|r0 rs IH]; [contradiction|].
  rewrite coord_set_when_cons. intros [E|H].
  - exists r0. split; [left; reflexivity|]. subst r. destruct (p r0); split; reflexivity.
  - destruct (IH H) as [r1 [A B]]. exists r1. split; [right; exact A|exact B].
Qed.

Lemma set_when_compose_released : forall p q rs,
  (forall r, q (coord_set_phase Released r) = false) ->
  coord_set_when q Released (coord_set_when p Released rs) =
  coord_set_when (fun r => p r || q r) Released rs.
Proof.
  intros p q rs Hq; induction rs as [|r rs IH]; [reflexivity|].
  rewrite !coord_set_when_cons, IH.
  destruct (p r) eqn:P; simpl.
  - rewrite Hq. reflexivity.
  - destruct (q r); reflexivity.
Qed.

Lemma used_release_one : forall rs r x id,
  NoDup (map reservation_id rs) -> In r rs -> reservation_id r = id -> coord_pending r = true ->
  let rs' := coord_set_when (fun y => String.eqb id (reservation_id y) && coord_pending y)
    Released rs in
  coord_budget_used x rs' = coord_budget_used x rs -
    (if memberb x (map grant_id (reservation_chain r)) then reservation_amount r else 0) /\
  coord_uses_used x rs' = coord_uses_used x rs -
    (if memberb x (map grant_id (reservation_chain r)) then 1 else 0).
Proof.
  intros rs; induction rs as [|h t IH]; intros r x id N Hin Hid Hp rs'; [contradiction|].
  subst rs' id. simpl in N. inversion N as [|? ? Hnot Ht]; subst.
  rewrite coord_set_when_cons, !coord_budget_cons, !coord_uses_cons. cbv beta.
  assert (Ch : forall y, coord_pending y = true ->
    coord_charges x y = memberb x (map grant_id (reservation_chain y))).
  { intros y Py. unfold coord_charges, coord_is_charged, coord_pending in *.
    destruct (reservation_phase y); try discriminate; reflexivity. }
  destruct (String.eqb (reservation_id r) (reservation_id h)) eqn:E.
  - (* h is the released reservation *)
    apply String.eqb_eq in E.
    assert (Hh : h = r \/ In r t) by (destruct Hin; [left; auto|right; auto]).
    assert (Same : h = r).
    { destruct Hh as [Hh|Hh]; [exact Hh|].
      exfalso; apply Hnot; rewrite <- E; apply in_map; exact Hh. }
    subst h. rewrite Hp; cbn [andb].
    rewrite set_when_none.
    2: { intros y Hy. destruct (String.eqb (reservation_id r) (reservation_id y)) eqn:F;
         [|reflexivity]. apply String.eqb_eq in F. exfalso; apply Hnot; rewrite F.
         apply in_map; exact Hy. }
    assert (C : coord_charges x (coord_set_phase Released r) = false) by reflexivity.
    rewrite C, (Ch r Hp). cbn [andb].
    destruct (memberb x (map grant_id (reservation_chain r))); split; lia.
  - (* h is untouched *)
    assert (Hrt : In r t).
    { destruct Hin as [Hin|Hin]; [subst h; rewrite String.eqb_refl in E; discriminate|exact Hin]. }
    cbn [andb].
    destruct (IH r x (reservation_id r) Ht Hrt eq_refl Hp) as [U1 U2].
    rewrite U1, U2. destruct (coord_charges x h);
      destruct (memberb x (map grant_id (reservation_chain r))); split; lia.
Qed.

(** ** Facts about the indexes *)

Lemma res_of_key : forall m log r,
  (forall id r, SM.find id m = Some r -> reservation_id r = id) ->
  In r (res_of m log) -> SM.find (reservation_id r) m = Some r.
Proof.
  intros m log r K; induction log as [|id rest IH]; simpl; [contradiction|].
  destruct (SM.find id m) as [r'|] eqn:F.
  - intros [<-|H]; [rewrite (K id r' F); exact F|exact (IH H)].
  - exact IH.
Qed.

Lemma res_of_ids : forall m log y,
  (forall id r, SM.find id m = Some r -> reservation_id r = id) ->
  In y (map reservation_id (res_of m log)) -> In y log.
Proof.
  intros m log y K; induction log as [|id rest IH]; simpl; [contradiction|].
  destruct (SM.find id m) as [r|] eqn:F; simpl.
  - intros [E|H]; [left; rewrite <- E; symmetry; exact (K id r F)|right; exact (IH H)].
  - intros H; right; exact (IH H).
Qed.

Lemma res_of_nodup : forall m log,
  (forall id r, SM.find id m = Some r -> reservation_id r = id) ->
  NoDup log -> NoDup (map reservation_id (res_of m log)).
Proof.
  intros m log K N; induction N as [|id rest Hnot N IH]; simpl; [constructor|].
  destruct (SM.find id m) as [r|] eqn:F; [simpl|exact IH].
  constructor; [|exact IH]. rewrite (K id r F). intro H; apply Hnot.
  exact (res_of_ids m rest id K H).
Qed.

Lemma lookup_res_of : forall m log x,
  (forall id r, SM.find id m = Some r -> reservation_id r = id) ->
  (forall id, SM.find id m <> None -> In id log) ->
  coord_lookup_reservation x (res_of m log) = SM.find x m.
Proof.
  intros m log x K L.
  assert (G : forall l, coord_lookup_reservation x (res_of m l) =
    if existsb (String.eqb x) l then SM.find x m else None).
  { induction l as [|id rest IH]; [reflexivity|]. simpl.
    destruct (SM.find id m) as [r|] eqn:F.
    - unfold coord_lookup_reservation in *; simpl. rewrite (K id r F).
      destruct (String.eqb x id) eqn:E; simpl.
      + apply String.eqb_eq in E; subst; symmetry; exact F.
      + exact IH.
    - rewrite IH. destruct (String.eqb x id) eqn:E; simpl; [|reflexivity].
      apply String.eqb_eq in E; subst. rewrite F. destruct (existsb _ rest); reflexivity. }
  rewrite G. destruct (existsb (String.eqb x) log) eqn:E; [reflexivity|].
  destruct (SM.find x m) eqn:F; [|reflexivity]. exfalso.
  assert (H : In x log) by (apply L; rewrite F; discriminate).
  assert (H' : existsb (String.eqb x) log = true).
  { apply existsb_exists. exists x. split; [exact H|apply String.eqb_refl]. }
  congruence.
Qed.

Lemma res_of_add_fresh : forall m log e r,
  ~ In e log -> res_of (SM.add e r m) log = res_of m log.
Proof.
  intros m log e r H; induction log as [|id rest IH]; [reflexivity|]. simpl.
  rewrite sm_find_add. destruct (String.eqb e id) eqn:E.
  - apply String.eqb_eq in E; subst; exfalso; apply H; left; reflexivity.
  - rewrite IH; [reflexivity|]. intro Hin; apply H; right; exact Hin.
Qed.

Lemma res_of_update : forall (P : coord_reservation -> bool) phase m m' log,
  (forall id, SM.find id m' =
    match SM.find id m with
    | Some r => Some (if P r then coord_set_phase phase r else r)
    | None => None
    end) ->
  res_of m' log = coord_set_when P phase (res_of m log).
Proof.
  intros P phase m m' log H; induction log as [|id rest IH]; [reflexivity|]. simpl.
  rewrite H. destruct (SM.find id m); [rewrite coord_set_when_cons, IH; reflexivity|exact IH].
Qed.

Lemma res_of_find_in : forall m log id r,
  SM.find id m = Some r -> In id log -> In r (res_of m log).
Proof.
  intros m log id r F; induction log as [|id' rest IH]; [contradiction|]. simpl.
  intros [E|H].
  - subst id'. rewrite F. left; reflexivity.
  - destruct (SM.find id' m); [right|]; exact (IH H).
Qed.

Lemma charge_of_add : forall x y v c,
  charge_of x (SM.add y v c) = if String.eqb y x then v else charge_of x c.
Proof. intros; unfold charge_of; rewrite sm_find_add; destruct (String.eqb y x); reflexivity. Qed.

Lemma charges_add_spec : forall chain db du c x,
  NoDup (map grant_id chain) ->
  charge_of x (charges_add chain db du c) =
  if memberb x (map grant_id chain)
  then (fst (charge_of x c) + db, snd (charge_of x c) + du) else charge_of x c.
Proof.
  induction chain as [|g rest IH]; intros db du c x N; [reflexivity|].
  simpl in N; inversion N as [|? ? Hnot Hrest]; subst. cbn [charges_add].
  rewrite IH by exact Hrest. rewrite !charge_of_add.
  unfold memberb; cbn [map existsb].
  destruct (String.eqb x (grant_id g)) eqn:E.
  - apply String.eqb_eq in E; subst x. rewrite String.eqb_refl.
    assert (F : existsb (String.eqb (grant_id g)) (map grant_id rest) = false).
    { destruct (existsb _ _) eqn:X; [|reflexivity]. exfalso; apply Hnot.
      apply existsb_exists in X as [y [Hy Ey]]. apply String.eqb_eq in Ey; subst; exact Hy. }
    rewrite F. reflexivity.
  - rewrite String.eqb_sym, E. reflexivity.
Qed.

Lemma deps_of_add : forall x y v d,
  deps_of x (SM.add y v d) = if String.eqb y x then v else deps_of x d.
Proof. intros; unfold deps_of; rewrite sm_find_add; destruct (String.eqb y x); reflexivity. Qed.

Lemma deps_add_grow : forall chain id d x y,
  In y (deps_of x d) -> In y (deps_of x (deps_add chain id d)).
Proof.
  induction chain as [|g rest IH]; intros id d x y H; [exact H|]. cbn [deps_add].
  apply IH. rewrite deps_of_add. destruct (String.eqb (grant_id g) x) eqn:E; [|exact H].
  apply String.eqb_eq in E; subst; right; exact H.
Qed.

Lemma deps_add_has : forall chain id d g,
  In g chain -> In id (deps_of (grant_id g) (deps_add chain id d)).
Proof.
  induction chain as [|g' rest IH]; intros id d g H; [contradiction|]. cbn [deps_add].
  destruct H as [<-|H]; [|apply IH; exact H].
  apply deps_add_grow. rewrite deps_of_add, String.eqb_refl. left; reflexivity.
Qed.

Lemma impl_load_chain_eq : forall fuel m gs id,
  (forall x, SM.find x m = coord_lookup_grant x gs) ->
  impl_load_chain fuel m id = coord_load_chain fuel gs id.
Proof.
  induction fuel as [|n IH]; intros m gs id H; [reflexivity|]. cbn [impl_load_chain coord_load_chain].
  rewrite H. destruct (coord_lookup_grant id gs) as [g|]; [|reflexivity].
  destruct (parent_id g) as [pid|]; [|reflexivity]. rewrite (IH m gs pid H). reflexivity.
Qed.

Lemma impl_check_chain_eq : forall now rv revoked chain,
  (forall x, SM.mem x rv = memberb x revoked) ->
  impl_check_chain now rv chain = check_chain now revoked chain.
Proof.
  intros now rv revoked chain H; induction chain as [|g rest IH]; [reflexivity|].
  cbn [impl_check_chain check_chain]. unfold activeb. rewrite H.
  destruct rest as [|p rest']; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma impl_eligible_eq : forall now rv revoked principal audience scope resource chain,
  (forall x, SM.mem x rv = memberb x revoked) ->
  impl_eligible now rv principal audience scope resource chain =
  eligible now revoked principal audience scope resource chain.
Proof.
  intros now rv revoked principal audience scope resource chain H.
  destruct chain as [|leaf rest]; [reflexivity|]. unfold impl_eligible, eligible.
  rewrite (impl_check_chain_eq now rv revoked (leaf :: rest) H). reflexivity.
Qed.

(** ** The refinement *)

Section Refinement.

Variable i : coord_impl.
Hypothesis Inv : ImplInv i.

Lemma inv_grants : forall x, SM.find x (ci_grant_map i) = coord_lookup_grant x (ci_grants i).
Proof. apply Inv. Qed.
Lemma inv_revoked : forall x, SM.mem x (ci_revoked_map i) = memberb x (ci_revoked i).
Proof. apply Inv. Qed.
Lemma inv_res : ResInv (ci_log i) (ci_res i) (ci_charges i) (ci_deps i).
Proof. apply Inv. Qed.

Lemma abs_chain : forall token, coord_chain (impl_abs i) token = impl_chain i token.
Proof.
  intros token. unfold coord_chain, impl_chain. cbn [impl_abs coord_grants].
  destruct Inv as [_ [C _]]. rewrite C. symmetry; apply impl_load_chain_eq, inv_grants.
Qed.

Lemma abs_grant : forall x, coord_lookup_grant x (coord_grants (impl_abs i)) = SM.find x (ci_grant_map i).
Proof. intros x; symmetry; apply inv_grants. Qed.

Lemma abs_gate : forall now entropy principal target parent chain,
  coord_exchange_gate now entropy principal target parent chain (impl_abs i) =
  impl_exchange_gate now entropy principal target parent chain i.
Proof.
  intros. unfold coord_exchange_gate, impl_exchange_gate. cbn [impl_abs coord_grants
    coord_credentials coord_edges coord_revoked].
  rewrite memberb_grant_ids, <- inv_grants, <- sm_mem_find.
  rewrite (impl_check_chain_eq now (ci_revoked_map i) (ci_revoked i) chain inv_revoked).
  reflexivity.
Qed.

Lemma abs_res_lookup : forall x,
  coord_lookup_reservation x (coord_reservations (impl_abs i)) = SM.find x (ci_res i).
Proof.
  intros x. cbn [impl_abs coord_reservations]. destruct inv_res as [_ [L [K _]]].
  apply lookup_res_of; [exact K|]. intros id H; apply L; exact H.
Qed.

Lemma abs_res_mem : forall x,
  memberb x (map reservation_id (coord_reservations (impl_abs i))) = SM.mem x (ci_res i).
Proof. intros x. rewrite memberb_reservation_ids, abs_res_lookup, sm_mem_find. reflexivity. Qed.

Lemma abs_eligible : forall now principal audience scope resource chain,
  eligible now (coord_revoked (impl_abs i)) principal audience scope resource chain =
  impl_eligible now (ci_revoked_map i) principal audience scope resource chain.
Proof. intros. symmetry. apply impl_eligible_eq, inv_revoked. Qed.

Lemma abs_fits : forall chain amount,
  coord_fits chain amount (coord_reservations (impl_abs i)) = impl_fits chain amount (ci_charges i).
Proof.
  intros chain amount. unfold coord_fits, impl_fits. cbn [impl_abs coord_reservations].
  destruct inv_res as [_ [_ [_ [Ch _]]]].
  induction chain as [|g rest IH]; [reflexivity|]. cbn [forallb].
  destruct (Ch (grant_id g)) as [B U]. rewrite B, U, IH. reflexivity.
Qed.

Lemma abs_revoked_mem : forall x, memberb x (coord_revoked (impl_abs i)) = SM.mem x (ci_revoked_map i).
Proof. intros x; symmetry; apply inv_revoked. Qed.

End Refinement.

(** Releasing one pending reservation, as both [CmdRelease] and revocation do. *)
Lemma release_one_spec : forall log res charges deps id,
  ResInv log res charges deps ->
  let rc := impl_release_one id (res, charges) in
  ResInv log (fst rc) (snd rc) deps /\
  res_of (fst rc) log =
    coord_set_when (fun y => String.eqb id (reservation_id y) && coord_pending y) Released
      (res_of res log).
Proof.
  intros log res charges deps id R rc. subst rc.
  pose proof R as [N [L [K [Ch [D NC]]]]].
  unfold impl_release_one.
  destruct (SM.find id res) as [r|] eqn:F.
  2: { cbn [fst snd]. split; [exact R|]. symmetry; apply set_when_none.
       intros y Hy. destruct (String.eqb id (reservation_id y)) eqn:E; [|reflexivity].
       apply String.eqb_eq in E. pose proof (res_of_key res log y K Hy) as Fy.
       rewrite <- E, F in Fy. discriminate. }
  assert (Kr : reservation_id r = id) by exact (K id r F).
  assert (Inr : In r (res_of res log)).
  { apply (res_of_find_in res log id r F). apply L. rewrite F; discriminate. }
  destruct (coord_pending r) eqn:P.
  2: { cbn [fst snd]. split; [exact R|]. symmetry; apply set_when_none.
       intros y Hy. destruct (String.eqb id (reservation_id y)) eqn:E; [|reflexivity].
       apply String.eqb_eq in E. pose proof (res_of_key res log y K Hy) as Fy.
       rewrite <- E, F in Fy. injection Fy as ->. rewrite P. reflexivity. }
  cbn [fst snd].
  set (Pr := fun y => String.eqb id (reservation_id y) && coord_pending y).
  assert (Up : res_of (SM.add id (coord_set_phase Released r) res) log =
    coord_set_when Pr Released (res_of res log)).
  { apply res_of_update. intros x. rewrite sm_find_add.
    destruct (String.eqb id x) eqn:E.
    - apply String.eqb_eq in E; subst x. rewrite F. unfold Pr. rewrite Kr, String.eqb_refl, P.
      reflexivity.
    - destruct (SM.find x res) as [y|] eqn:Fx; [|reflexivity].
      unfold Pr. rewrite (K x y Fx), E. reflexivity. }
  split; [|exact Up].
  unfold ResInv. split; [exact N|]. split.
  { intros id0; split.
    - intros H. apply L. rewrite sm_find_add in H. destruct (String.eqb id id0) eqn:E; [|exact H].
      apply String.eqb_eq in E; subst; rewrite F; discriminate.
    - intros H. rewrite sm_find_add. destruct (String.eqb id id0); [discriminate|]. apply L; exact H. }
  split; [|split; [|split]].
  - intros x y Fx. rewrite sm_find_add in Fx. destruct (String.eqb id x) eqn:E.
    + injection Fx as <-. apply String.eqb_eq in E; subst x. exact Kr.
    + exact (K x y Fx).
  - intros x. rewrite Up, charges_add_spec by exact (NC r Inr).
    destruct (used_release_one (res_of res log) r x id (res_of_nodup res log K N) Inr Kr P)
      as [U1 U2].
    fold Pr in U1, U2. rewrite U1, U2. destruct (Ch x) as [B B']. rewrite <- B, <- B'.
    destruct (memberb x (map grant_id (reservation_chain r))); cbn [fst snd]; split; lia.
  - intros y g Hy Hg. rewrite Up in Hy. destruct (set_when_in _ _ _ _ Hy) as [y0 [Hy0 [E1 E2]]].
    rewrite E1. rewrite E2 in Hg. exact (D y0 g Hy0 Hg).
  - intros y Hy. rewrite Up in Hy. destruct (set_when_in _ _ _ _ Hy) as [y0 [Hy0 [_ E2]]].
    rewrite E2. exact (NC y0 Hy0).
Qed.

Lemma release_dependents_spec : forall token L log res charges deps,
  ResInv log res charges deps ->
  let rc := fold_left (impl_release_dependent token) L (res, charges) in
  ResInv log (fst rc) (snd rc) deps /\
  res_of (fst rc) log =
    coord_set_when (fun y => memberb (reservation_id y) L && coord_pending y &&
      memberb token (map grant_id (reservation_chain y))) Released (res_of res log).
Proof.
  intros token L; induction L as [|h L IH]; intros log res charges deps R rc; subst rc.
  - split; [exact R|]. symmetry; apply set_when_none. intros; reflexivity.
  - cbn [fold_left].
    set (step := impl_release_dependent token (res, charges) h).
    assert (S1 : ResInv log (fst step) (snd step) deps /\
      res_of (fst step) log = coord_set_when (fun y => String.eqb h (reservation_id y) &&
        coord_pending y && memberb token (map grant_id (reservation_chain y))) Released
        (res_of res log)).
    { pose proof R as [N [Lk [K _]]]. subst step. unfold impl_release_dependent. cbn [fst].
      destruct (SM.find h res) as [r|] eqn:F.
      2: { split; [exact R|]. symmetry; apply set_when_none. intros y Hy.
           destruct (String.eqb h (reservation_id y)) eqn:E; [|reflexivity].
           apply String.eqb_eq in E. pose proof (res_of_key res log y K Hy) as Fy.
           rewrite <- E, F in Fy; discriminate. }
      destruct (memberb token (map grant_id (reservation_chain r))) eqn:T.
      - destruct (release_one_spec log res charges deps h R) as [A B]. split; [exact A|].
        rewrite B. apply set_when_ext. intros y Hy.
        destruct (String.eqb h (reservation_id y)) eqn:E; [|reflexivity].
        apply String.eqb_eq in E. pose proof (res_of_key res log y K Hy) as Fy.
        rewrite <- E, F in Fy. injection Fy as ->. rewrite T.
        destruct (coord_pending y); reflexivity.
      - split; [exact R|]. symmetry; apply set_when_none. intros y Hy.
        destruct (String.eqb h (reservation_id y)) eqn:E; [|reflexivity].
        apply String.eqb_eq in E. pose proof (res_of_key res log y K Hy) as Fy.
        rewrite <- E, F in Fy. injection Fy as ->. rewrite T, andb_false_r. reflexivity. }
    destruct S1 as [R1 E1].
    destruct step as [res1 charges1] eqn:Hs. cbn [fst snd] in R1, E1.
    destruct (IH log res1 charges1 deps R1) as [R2 E2].
    split; [exact R2|]. rewrite E2, E1.
    rewrite set_when_compose_released.
    2: { intros r. unfold coord_pending; cbn [coord_set_phase reservation_phase].
         rewrite andb_false_r, andb_false_l. reflexivity. }
    apply set_when_ext. intros y _. cbn [coord_set_phase].
    cbv beta.
    change (memberb (reservation_id y) (h :: L)) with
      (String.eqb (reservation_id y) h || memberb (reservation_id y) L).
    rewrite (String.eqb_sym (reservation_id y) h).
    destruct (String.eqb h (reservation_id y)); destruct (coord_pending y);
      destruct (memberb token (map grant_id (reservation_chain y)));
      destruct (memberb (reservation_id y) L); reflexivity.
Qed.

Ltac leaf H Inv := inversion H; subst; split; [reflexivity|exact Inv].

Ltac proj := cbn [ci_credentials ci_edges ci_grants ci_grant_map ci_grant_count ci_revoked
  ci_revoked_map ci_log ci_res ci_charges ci_deps ci_receipts ci_receipt_map coord_credentials
  coord_edges coord_grants coord_revoked coord_reservations coord_receipts].

Lemma mk_inv : forall i,
  (forall id, SM.find id (ci_grant_map i) = coord_lookup_grant id (ci_grants i)) ->
  ci_grant_count i = List.length (ci_grants i) ->
  (forall id, SM.mem id (ci_revoked_map i) = memberb id (ci_revoked i)) ->
  ResInv (ci_log i) (ci_res i) (ci_charges i) (ci_deps i) ->
  (forall p k, PM.find (p, k) (ci_receipt_map i) = coord_lookup_receipt p k (ci_receipts i)) ->
  ImplInv i.
Proof. intros; unfold ImplInv; tauto. Qed.

Lemma mk_resinv : forall log res charges deps,
  NoDup log ->
  (forall id, SM.find id res <> None <-> In id log) ->
  (forall id r, SM.find id res = Some r -> reservation_id r = id) ->
  (forall x, fst (charge_of x charges) = coord_budget_used x (res_of res log) /\
             snd (charge_of x charges) = coord_uses_used x (res_of res log)) ->
  (forall r g, In r (res_of res log) -> In g (reservation_chain r) ->
     In (reservation_id r) (deps_of (grant_id g) deps)) ->
  (forall r, In r (res_of res log) -> NoDup (map grant_id (reservation_chain r))) ->
  ResInv log res charges deps.
Proof. intros; unfold ResInv; tauto. Qed.

Theorem impl_step_refines : forall now entropy principal cmd i i' answer,
  ImplInv i -> impl_step now entropy principal cmd i = (i', answer) ->
  coord_step now entropy principal cmd (impl_abs i) = (impl_abs i', answer) /\ ImplInv i'.
Proof.
  intros now entropy principal cmd i i' answer Inv H.
  pose proof Inv as [IG [IC [IR [RI IP]]]].
  pose proof RI as [N [L [K [Ch [D NC]]]]].
  destruct cmd as [token target wa ws wr exp depth budget uses|token audience scope resource amount
    |id|id|token|id]; cbn [coord_step]; cbn [impl_step] in H.
  - (* exchange *)
    rewrite (abs_grant i Inv), (abs_chain i Inv).
    destruct (SM.find token (ci_grant_map i)) as [parent|]; [|leaf H Inv].
    destruct (impl_chain i token) as [chain|]; [|leaf H Inv].
    rewrite (abs_gate i Inv).
    destruct (impl_exchange_gate now entropy principal target parent chain i); [|leaf H Inv].
    destruct (subsetb wa (audiences parent) && subsetb wr (resources parent)); [|leaf H Inv].
    match type of H with context [if child_ok ?a ?b ?c ?d then _ else _] =>
      destruct (child_ok a b c d) end; [|leaf H Inv].
    inversion H; subst; clear H. split; [reflexivity|].
    apply mk_inv; unfold impl_with_grant; proj.
    + intros x. rewrite sm_find_add, lookup_grant_cons, IG. cbn [grant_id].
      rewrite String.eqb_sym. reflexivity.
    + cbn [List.length]. rewrite IC. reflexivity.
    + exact IR.
    + exact RI.
    + exact IP.
  - (* reserve *)
    rewrite (abs_chain i Inv).
    destruct (impl_chain i token) as [chain|]; [|leaf H Inv].
    rewrite (abs_res_mem i Inv), (abs_eligible i Inv).
    destruct (negb (String.eqb entropy "") && negb (SM.mem entropy (ci_res i)) && (0 <=? amount) &&
      impl_eligible now (ci_revoked_map i) principal audience scope resource chain) eqn:G;
      [|leaf H Inv].
    rewrite (abs_fits i Inv).
    destruct (impl_fits chain amount (ci_charges i)); [|leaf H Inv].
    inversion H; subst; clear H.
    repeat rewrite andb_true_iff in G. destruct G as [[[_ Fresh] _] El].
    apply Bool.negb_true_iff in Fresh. rewrite sm_mem_find in Fresh.
    assert (NotLog : ~ In entropy (ci_log i)).
    { intro Hin. apply L in Hin. destruct (SM.find entropy (ci_res i)); [discriminate|].
      apply Hin; reflexivity. }
    assert (NCh : NoDup (map grant_id chain)).
    { rewrite <- (abs_eligible i Inv) in El. destruct chain as [|leaf rest]; [discriminate|].
      unfold eligible in El. repeat rewrite andb_true_iff in El.
      apply (chain_unique_ids now (coord_revoked (impl_abs i))). apply check_chain_spec; tauto. }
    assert (Abs : res_of (SM.add entropy
        (mkCoordReservation entropy principal token chain audience scope resource amount Pending)
        (ci_res i)) (entropy :: ci_log i) =
      mkCoordReservation entropy principal token chain audience scope resource amount Pending ::
        res_of (ci_res i) (ci_log i)).
    { cbn [res_of]. rewrite sm_find_add, String.eqb_refl, res_of_add_fresh by exact NotLog.
      reflexivity. }
    split.
    + unfold impl_abs, impl_with_reservation, coord_with_reservations. proj.
      cbn [reservation_id]. rewrite Abs. reflexivity.
    + apply mk_inv; unfold impl_with_reservation; proj;
        cbn [reservation_id reservation_chain reservation_amount].
      * exact IG.
      * exact IC.
      * exact IR.
      * apply mk_resinv.
        -- constructor; assumption.
        -- intros id; split.
           ++ intros Hf. rewrite sm_find_add in Hf. destruct (String.eqb entropy id) eqn:E.
              ** apply String.eqb_eq in E; subst; left; reflexivity.
              ** right; apply L; exact Hf.
           ++ intros [E|Hin]; rewrite sm_find_add.
              ** subst. rewrite String.eqb_refl. discriminate.
              ** destruct (String.eqb entropy id); [discriminate|]. apply L; exact Hin.
        -- intros x y Fx. rewrite sm_find_add in Fx. destruct (String.eqb entropy x) eqn:E.
           ++ injection Fx as <-. apply String.eqb_eq in E; subst; reflexivity.
           ++ exact (K x y Fx).
        -- intros x. rewrite Abs, coord_budget_cons, coord_uses_cons, charges_add_spec by exact NCh.
           destruct (Ch x) as [B U].
           unfold coord_charges, coord_is_charged; cbn [reservation_phase reservation_chain
             reservation_amount andb].
           destruct (memberb x (map grant_id chain)); cbn [fst snd]; split; lia.
        -- intros y g Hy Hg. rewrite Abs in Hy. destruct Hy as [<-|Hy].
           ++ apply deps_add_has. exact Hg.
           ++ apply deps_add_grow. exact (D y g Hy Hg).
        -- intros y Hy. rewrite Abs in Hy. destruct Hy as [<-|Hy]; [exact NCh|exact (NC y Hy)].
      * exact IP.
  - (* commit *)
    rewrite (abs_res_lookup i Inv).
    destruct (SM.find id (ci_res i)) as [r|] eqn:F; [|leaf H Inv].
    destruct (String.eqb principal (reservation_owner r)); [|leaf H Inv].
    destruct (reservation_phase r) eqn:Ph; [|leaf H Inv|leaf H Inv].
    rewrite (abs_chain i Inv).
    destruct (impl_chain i (reservation_token r)) as [chain|]; [|leaf H Inv].
    rewrite (abs_eligible i Inv).
    destruct (impl_eligible now (ci_revoked_map i) principal (reservation_audience r)
      (reservation_scope r) (reservation_resource r) chain); [|leaf H Inv].
    inversion H; subst; clear H.
    set (Pc := fun y => String.eqb id (reservation_id y) && coord_pending y).
    assert (Kr : reservation_id r = id) by exact (K id r F).
    assert (Up : res_of (SM.add id (coord_set_phase Committed r) (ci_res i)) (ci_log i) =
      coord_set_when Pc Committed (res_of (ci_res i) (ci_log i))).
    { apply res_of_update. intros x. rewrite sm_find_add.
      destruct (String.eqb id x) eqn:E.
      - apply String.eqb_eq in E; subst x. rewrite F. unfold Pc.
        rewrite Kr, String.eqb_refl. unfold coord_pending; rewrite Ph. reflexivity.
      - destruct (SM.find x (ci_res i)) as [y|] eqn:Fx; [|reflexivity].
        unfold Pc. rewrite (K x y Fx), E. reflexivity. }
    split.
    + unfold impl_abs, impl_with_res, coord_with_reservations, coord_replace_phase. proj.
      cbn [fst snd]. rewrite Up. reflexivity.
    + apply mk_inv; unfold impl_with_res; proj; cbn [fst snd].
      * exact IG.
      * exact IC.
      * exact IR.
      * apply mk_resinv.
        -- exact N.
        -- intros id0; split.
           ++ intros Hf. apply L. rewrite sm_find_add in Hf. destruct (String.eqb id id0) eqn:E;
                [|exact Hf]. apply String.eqb_eq in E; subst; rewrite F; discriminate.
           ++ intros Hin. rewrite sm_find_add. destruct (String.eqb id id0); [discriminate|].
              apply L; exact Hin.
        -- intros x y Fx. rewrite sm_find_add in Fx. destruct (String.eqb id x) eqn:E.
           ++ injection Fx as <-. apply String.eqb_eq in E; subst x. exact Kr.
           ++ exact (K x y Fx).
        -- intros x. rewrite Up.
           destruct (coord_commit_used_eq Pc x (res_of (ci_res i) (ci_log i))) as [U1 U2].
           { intros y P; unfold Pc in P; apply andb_true_iff in P; tauto. }
           rewrite U1, U2. apply Ch.
        -- intros y g Hy Hg. rewrite Up in Hy.
           destruct (set_when_in _ _ _ _ Hy) as [y0 [Hy0 [E1 E2]]].
           rewrite E1. rewrite E2 in Hg. exact (D y0 g Hy0 Hg).
        -- intros y Hy. rewrite Up in Hy. destruct (set_when_in _ _ _ _ Hy) as [y0 [Hy0 [_ E2]]].
           rewrite E2. exact (NC y0 Hy0).
      * exact IP.
  - (* release *)
    rewrite (abs_res_lookup i Inv).
    destruct (SM.find id (ci_res i)) as [r|] eqn:F; [|leaf H Inv].
    destruct (String.eqb principal (reservation_owner r)); [|leaf H Inv].
    destruct (reservation_phase r) eqn:Ph; [|leaf H Inv|leaf H Inv].
    inversion H; subst; clear H.
    destruct (release_one_spec (ci_log i) (ci_res i) (ci_charges i) (ci_deps i) id RI) as [R' E'].
    unfold impl_release_one in R', E'. cbv beta iota zeta in R', E'.
    split.
    + unfold impl_abs, impl_with_res, coord_with_reservations, coord_replace_phase. proj.
      rewrite E'. reflexivity.
    + apply mk_inv; unfold impl_with_res; proj; [exact IG|exact IC|exact IR|exact R'|exact IP].
  - (* revoke *)
    rewrite (abs_grant i Inv).
    destruct (SM.find token (ci_grant_map i)) as [g|]; [|leaf H Inv].
    destruct (coord_may_revoke principal g); [|leaf H Inv].
    match type of H with context [fold_left ?f ?l ?a] =>
      remember (fold_left f l a) as rc eqn:Hrc end.
    injection H as Hi Ha; subst i' answer.
    assert (Hrc' : rc = fold_left (impl_release_dependent token) (deps_of token (ci_deps i))
      (ci_res i, ci_charges i)) by (rewrite Hrc; reflexivity).
    destruct (release_dependents_spec token (deps_of token (ci_deps i)) (ci_log i) (ci_res i)
      (ci_charges i) (ci_deps i) RI) as [R' E'].
    rewrite <- Hrc' in R', E'.
    assert (Rel : res_of (fst rc) (ci_log i) =
      coord_release_dependents token (res_of (ci_res i) (ci_log i))).
    { rewrite E'. unfold coord_release_dependents. apply set_when_ext. intros y Hy.
      destruct (coord_pending y); [|rewrite andb_false_r; reflexivity].
      destruct (memberb token (map grant_id (reservation_chain y))) eqn:T;
        [|rewrite !andb_false_r; reflexivity].
      rewrite !andb_true_r. apply memberb_spec.
      apply memberb_spec, in_map_iff in T as [g' [Eg Hg']]. subst token.
      exact (D y g' Hy Hg'). }
    rewrite (abs_revoked_mem i Inv).
    destruct (SM.mem token (ci_revoked_map i)) eqn:M;
      unfold impl_with_revoked, impl_with_res; proj; rewrite M.
    + split.
      * unfold impl_abs. proj. rewrite Rel. reflexivity.
      * apply mk_inv; proj; [exact IG|exact IC|exact IR|exact R'|exact IP].
    + split.
      * unfold impl_abs. proj. rewrite Rel. reflexivity.
      * apply mk_inv; proj; [exact IG|exact IC| |exact R'|exact IP].
        intros x. rewrite sm_mem_find, sm_find_add.
        change (memberb x (token :: ci_revoked i)) with
          (String.eqb x token || memberb x (ci_revoked i)).
        rewrite (String.eqb_sym x token).
        destruct (String.eqb token x); [reflexivity|].
        rewrite <- sm_mem_find, IR. reflexivity.
  - (* status *)
    rewrite (abs_res_lookup i Inv).
    destruct (SM.find id (ci_res i)) as [r|]; [|leaf H Inv].
    destruct (String.eqb principal (reservation_owner r)); leaf H Inv.
Qed.

Theorem impl_apply_refines : forall now entropy credential key cmd i i' answer,
  ImplInv i -> impl_apply now entropy credential key cmd i = (i', answer) ->
  coord_apply now entropy credential key cmd (impl_abs i) = (impl_abs i', answer) /\ ImplInv i'.
Proof.
  intros now entropy credential key cmd i i' answer Inv H.
  unfold impl_apply in H. unfold coord_apply.
  change (coord_credentials (impl_abs i)) with (ci_credentials i).
  destruct (coord_authenticate credential (ci_credentials i)) as [principal|]; [|leaf H Inv].
  destruct (String.eqb key ""); [leaf H Inv|].
  pose proof Inv as [IG [IC [IR [RI IP]]]].
  change (coord_receipts (impl_abs i)) with (ci_receipts i). rewrite <- IP.
  destruct (PM.find (principal, key) (ci_receipt_map i)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); leaf H Inv.
  - destruct (impl_step now entropy principal cmd i) as [c a] eqn:S.
    destruct (impl_step_refines now entropy principal cmd i c a Inv S) as [E Ic].
    rewrite E.
    destruct (response_ok a); inversion H; subst; clear H.
    + split; [reflexivity|].
      pose proof Ic as [IG' [IC' [IR' [RI' IP']]]].
      apply mk_inv; unfold impl_with_receipt; proj; [exact IG'|exact IC'|exact IR'|exact RI'|].
      intros p k. rewrite pm_find_add, IP'. unfold coord_lookup_receipt.
      cbn [List.find receipt_principal receipt_key].
      rewrite (String.eqb_sym principal p), (String.eqb_sym key k). reflexivity.
    + split; [reflexivity|exact Inv].
Qed.

Theorem impl_apply_failure_no_change : forall now entropy credential key cmd i,
  response_ok (snd (impl_apply now entropy credential key cmd i)) = false ->
  fst (impl_apply now entropy credential key cmd i) = i.
Proof.
  intros now entropy credential key cmd i H; unfold impl_apply in H |- *.
  destruct (coord_authenticate credential (ci_credentials i)) as [principal|]; [|reflexivity].
  destruct (String.eqb key ""); [reflexivity|].
  destruct (PM.find (principal, key) (ci_receipt_map i)) as [r|].
  - destruct (coord_command_eq_dec cmd (receipt_command r)); reflexivity.
  - destruct (impl_step now entropy principal cmd i) as [c a].
    destruct (response_ok a) eqn:O; [simpl in H; congruence|reflexivity].
Qed.

Theorem impl_init_spec : forall s,
  coord_revoked s = [] -> coord_reservations s = [] -> coord_receipts s = [] ->
  impl_abs (impl_init s) = s /\ ImplInv (impl_init s).
Proof.
  intros [cs es gs rv rs rc] Hrv Hrs Hrc; cbn in Hrv, Hrs, Hrc; subst.
  split; [reflexivity|].
  apply mk_inv; unfold impl_init; proj.
  - intros x. induction gs as [|g gs IH]; [apply SF.empty_o|]. cbn [fold_right].
    rewrite sm_find_add, lookup_grant_cons, IH, String.eqb_sym. reflexivity.
  - reflexivity.
  - intros x. rewrite SF.mem_find_b, SF.empty_o. reflexivity.
  - apply mk_resinv; cbn [res_of].
    + constructor.
    + intros x; split; [intros H; exfalso; apply H; apply SF.empty_o|intros []].
    + intros x r F. rewrite SF.empty_o in F; discriminate.
    + intros x. unfold charge_of; rewrite SF.empty_o; split; reflexivity.
    + intros r g [].
    + intros r [].
  - intros p k. apply PF.empty_o.
Qed.
