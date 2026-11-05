(** * Validated, attenuating delegation grants.

    These executable checks are the authority checks used by the coordinator.
    Permissions are exact byte strings, with no wildcard or prefix semantics.
    Every numeric security field is [Z]; extraction preserves exact arithmetic.
    Chains are ordered leaf first, root last. Authoritative storage and credential
    resolution are defined in [Coordination.v], rather than inferred from claims.
    The clock and provisioned root authority remain platform inputs. *)

From Stdlib Require Import String List Bool ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.

Record grant : Type := mkGrant {
  grant_id : string;
  parent_id : option string;
  subject : string;
  tenant : string;
  grantor : string;
  actor : string;
  scopes : list string;
  resources : list string;
  audiences : list string;
  issued_at : Z;
  expires_at : Z;
  remaining_depth : Z;
  budget_limit : Z;
  uses_limit : Z
}.

Definition grant_eq_dec : forall a b : grant, {a = b} + {a <> b}.
Proof.
  decide equality; try apply Z.eq_dec; try apply string_dec;
    try (apply list_eq_dec; apply string_dec); decide equality; apply string_dec.
Defined.

Definition grant_eqb (a b : grant) : bool :=
  if grant_eq_dec a b then true else false.

Lemma grant_eqb_spec : forall a b, grant_eqb a b = true <-> a = b.
Proof. intros a b; unfold grant_eqb; destruct (grant_eq_dec a b); intuition congruence. Qed.

Definition memberb (s : string) (xs : list string) : bool :=
  existsb (String.eqb s) xs.

Lemma memberb_spec : forall s xs, memberb s xs = true <-> In s xs.
Proof.
  intros s xs; unfold memberb; rewrite existsb_exists.
  split.
  - intros [x [Hx Heq]]. apply String.eqb_eq in Heq. subst; assumption.
  - intro H; exists s; split; [assumption | apply String.eqb_refl].
Qed.

Lemma not_memberb_spec : forall s xs, negb (memberb s xs) = true <-> ~ In s xs.
Proof.
  intros s xs. rewrite Bool.negb_true_iff.
  split.
  - intros H Hin. apply memberb_spec in Hin. congruence.
  - intros H. destruct (memberb s xs) eqn:E; auto.
    exfalso; apply H; now apply memberb_spec.
Qed.

Definition subsetb (xs ys : list string) : bool :=
  forallb (fun x => memberb x ys) xs.

Definition Subset (xs ys : list string) : Prop :=
  forall x, In x xs -> In x ys.

Lemma subsetb_spec : forall xs ys, subsetb xs ys = true <-> Subset xs ys.
Proof.
  intros xs ys; unfold subsetb, Subset; rewrite forallb_forall.
  split; intros H x Hin; apply memberb_spec; auto.
Qed.

Lemma subset_refl : forall xs, Subset xs xs.
Proof. unfold Subset; auto. Qed.

Lemma subset_trans : forall xs ys zs, Subset xs ys -> Subset ys zs -> Subset xs zs.
Proof. unfold Subset; eauto. Qed.

(** Well-formed grants can grant no authority (empty permission sets or zero
    quotas), but never a negative quantity or an empty validity interval. *)
Definition grant_wfb (g : grant) : bool :=
  (0 <=? issued_at g) && (issued_at g <? expires_at g) &&
  (0 <=? remaining_depth g) && (0 <=? budget_limit g) && (0 <=? uses_limit g).

Definition GrantWF (g : grant) : Prop :=
  0 <= issued_at g /\ issued_at g < expires_at g /\
  0 <= remaining_depth g /\ 0 <= budget_limit g /\ 0 <= uses_limit g.

Lemma grant_wfb_spec : forall g, grant_wfb g = true <-> GrantWF g.
Proof.
  intros g; unfold grant_wfb, GrantWF.
  repeat rewrite andb_true_iff; repeat rewrite Z.leb_le;
    repeat rewrite Z.ltb_lt; tauto.
Qed.

Definition liveb (now : Z) (g : grant) : bool :=
  grant_wfb g && (issued_at g <=? now) && (now <? expires_at g).

Definition Live (now : Z) (g : grant) : Prop :=
  GrantWF g /\ issued_at g <= now /\ now < expires_at g.

Lemma liveb_spec : forall now g, liveb now g = true <-> Live now g.
Proof.
  intros now g; unfold liveb, Live.
  repeat rewrite andb_true_iff; rewrite grant_wfb_spec, Z.leb_le, Z.ltb_lt; tauto.
Qed.

Definition activeb (now : Z) (revoked : list string) (g : grant) : bool :=
  liveb now g && negb (memberb (grant_id g) revoked).

Definition Active (now : Z) (revoked : list string) (g : grant) : Prop :=
  Live now g /\ ~ In (grant_id g) revoked.

Lemma activeb_spec : forall now revoked g,
    activeb now revoked g = true <-> Active now revoked g.
Proof.
  intros; unfold activeb, Active.
  rewrite andb_true_iff, liveb_spec, not_memberb_spec; reflexivity.
Qed.

Definition root_ok (g : grant) : bool :=
  match parent_id g with
  | None => String.eqb (grantor g) (subject g)
  | Some _ => false
  end.

Definition Root (g : grant) : Prop :=
  parent_id g = None /\ grantor g = subject g.

Lemma root_ok_spec : forall g, root_ok g = true <-> Root g.
Proof.
  intros g; unfold root_ok, Root; destruct (parent_id g) eqn:E;
    [split; [discriminate | intros [H _]; discriminate] |].
  rewrite String.eqb_eq; tauto.
Qed.

Definition parentb (parent child : grant) : bool :=
  match parent_id child with
  | None => false
  | Some id => String.eqb id (grant_id parent)
  end.

Lemma parentb_spec : forall parent child,
    parentb parent child = true <-> parent_id child = Some (grant_id parent).
Proof.
  intros parent child; unfold parentb; destruct (parent_id child) as [id |] eqn:E.
  - rewrite String.eqb_eq. split; congruence.
  - split; discriminate.
Qed.

(** Local edges do not themselves authenticate a caller or consult revocation.
    [child_ok] binds the authenticated grantor and [check_chain] checks the whole
    current path. The child may voluntarily give up more than one depth step. *)
Definition check_edge (parent child : grant) : bool :=
  parentb parent child &&
  String.eqb (subject child) (subject parent) &&
  String.eqb (tenant child) (tenant parent) &&
  String.eqb (grantor child) (actor parent) &&
  subsetb (scopes child) (scopes parent) &&
  subsetb (resources child) (resources parent) &&
  subsetb (audiences child) (audiences parent) &&
  (issued_at parent <=? issued_at child) &&
  (expires_at child <=? expires_at parent) &&
  (remaining_depth child <? remaining_depth parent) &&
  (budget_limit child <=? budget_limit parent) &&
  (uses_limit child <=? uses_limit parent).

Definition Edge (parent child : grant) : Prop :=
  parent_id child = Some (grant_id parent) /\
  subject child = subject parent /\ tenant child = tenant parent /\
  grantor child = actor parent /\
  Subset (scopes child) (scopes parent) /\
  Subset (resources child) (resources parent) /\
  Subset (audiences child) (audiences parent) /\
  issued_at parent <= issued_at child /\ expires_at child <= expires_at parent /\
  remaining_depth child < remaining_depth parent /\
  budget_limit child <= budget_limit parent /\ uses_limit child <= uses_limit parent.

Lemma check_edge_spec : forall parent child,
    check_edge parent child = true <-> Edge parent child.
Proof.
  intros parent child; unfold check_edge, Edge.
  repeat rewrite andb_true_iff; rewrite parentb_spec;
    repeat rewrite String.eqb_eq; repeat rewrite subsetb_spec;
    repeat rewrite Z.leb_le; repeat rewrite Z.ltb_lt; tauto.
Qed.

Fixpoint check_chain (now : Z) (revoked : list string) (chain : list grant) : bool :=
  match chain with
  | [] => false
  | g :: rest =>
      activeb now revoked g &&
      negb (memberb (grant_id g) (map grant_id rest)) &&
      match rest with
      | [] => root_ok g
      | parent :: _ => check_edge parent g && check_chain now revoked rest
      end
  end.

Fixpoint Chain (now : Z) (revoked : list string) (chain : list grant) : Prop :=
  match chain with
  | [] => False
  | g :: rest =>
      Active now revoked g /\ ~ In (grant_id g) (map grant_id rest) /\
      match rest with
      | [] => Root g
      | parent :: _ => Edge parent g /\ Chain now revoked rest
      end
  end.

Theorem check_chain_spec : forall now revoked chain,
    check_chain now revoked chain = true <-> Chain now revoked chain.
Proof.
  intros now revoked chain; induction chain as [|g rest IH].
  - simpl; split; [discriminate | contradiction].
  - change (activeb now revoked g &&
      negb (memberb (grant_id g) (map grant_id rest)) &&
      (match rest with [] => root_ok g
       | parent :: _ => check_edge parent g && check_chain now revoked rest end) = true <->
      Active now revoked g /\ ~ In (grant_id g) (map grant_id rest) /\
      match rest with [] => Root g
      | parent :: _ => Edge parent g /\ Chain now revoked rest end).
    repeat rewrite andb_true_iff; rewrite activeb_spec, not_memberb_spec.
    destruct rest as [|parent rest].
    + rewrite root_ok_spec; tauto.
    + rewrite andb_true_iff, check_edge_spec, IH; tauto.
Qed.

Corollary check_chain_sound : forall now revoked chain,
    check_chain now revoked chain = true -> Chain now revoked chain.
Proof. intros; now apply check_chain_spec. Qed.

Definition child_ok (now : Z) (principal : string) (parent child : grant) : bool :=
  liveb now parent && liveb now child &&
  String.eqb principal (actor parent) && check_edge parent child.

Definition ChildOK (now : Z) (principal : string) (parent child : grant) : Prop :=
  Live now parent /\ Live now child /\ principal = actor parent /\ Edge parent child.

Theorem child_ok_spec : forall now principal parent child,
    child_ok now principal parent child = true <-> ChildOK now principal parent child.
Proof.
  intros; unfold child_ok, ChildOK; repeat rewrite andb_true_iff;
    repeat rewrite liveb_spec; rewrite String.eqb_eq, check_edge_spec; tauto.
Qed.

Corollary child_ok_sound : forall now principal parent child,
    child_ok now principal parent child = true -> ChildOK now principal parent child.
Proof. intros; now apply child_ok_spec. Qed.

Definition eligible (now : Z) (revoked : list string)
    (principal audience scope resource : string) (chain : list grant) : bool :=
  match chain with
  | [] => false
  | leaf :: _ => check_chain now revoked chain &&
      String.eqb principal (actor leaf) &&
      memberb audience (audiences leaf) && memberb scope (scopes leaf) &&
      memberb resource (resources leaf)
  end.

Definition Eligible (now : Z) (revoked : list string)
    (principal audience scope resource : string) (chain : list grant) : Prop :=
  exists leaf rest, chain = leaf :: rest /\ Chain now revoked chain /\
    principal = actor leaf /\ In audience (audiences leaf) /\
    In scope (scopes leaf) /\ In resource (resources leaf).

Theorem eligible_spec : forall now revoked principal audience scope resource chain,
    eligible now revoked principal audience scope resource chain = true <->
    Eligible now revoked principal audience scope resource chain.
Proof.
  intros now revoked principal audience scope resource [|leaf rest].
  - unfold eligible, Eligible; split; [discriminate | intros [? [? [H _]]]; discriminate].
  - unfold eligible, Eligible; fold (check_chain now revoked (leaf :: rest)).
    repeat rewrite andb_true_iff; rewrite check_chain_spec, String.eqb_eq;
      repeat rewrite memberb_spec.
    split.
    + intros H; exists leaf, rest; tauto.
    + intros [g [tail [Heq H]]]; inversion Heq; subst; tauto.
Qed.

Corollary eligible_sound : forall now revoked principal audience scope resource chain,
    eligible now revoked principal audience scope resource chain = true ->
    Eligible now revoked principal audience scope resource chain.
Proof. intros; now apply eligible_spec. Qed.

(** ** Consequences independent of the representation of the checker *)

Theorem chain_nonempty : forall now revoked chain,
    Chain now revoked chain -> chain <> [].
Proof. intros now revoked [|g rest] H; simpl in H; [contradiction | discriminate]. Qed.

Theorem chain_all_active : forall now revoked chain,
    Chain now revoked chain -> Forall (Active now revoked) chain.
Proof.
  intros now revoked chain; induction chain as [|g rest IH]; intro H.
  - contradiction.
  - destruct H as [Hg [_ Hrest]]. constructor; [exact Hg |].
    destruct rest as [|parent rest]; [constructor | apply IH; tauto].
Qed.

Theorem chain_unique_ids : forall now revoked chain,
    Chain now revoked chain -> NoDup (map grant_id chain).
Proof.
  intros now revoked chain; induction chain as [|g rest IH]; intro H.
  - contradiction.
  - destruct H as [_ [Hfresh Hrest]]. simpl; constructor; [exact Hfresh |].
    destruct rest as [|parent rest]; [constructor | apply IH; tauto].
Qed.

Theorem chain_rooted : forall now revoked chain,
    Chain now revoked chain -> exists prefix root, chain = prefix ++ [root] /\ Root root.
Proof.
  intros now revoked chain; induction chain as [|g rest IH]; intro H.
  - contradiction.
  - destruct H as [_ [_ Hrest]]. destruct rest as [|parent rest].
    + exists [], g; simpl; auto.
    + destruct Hrest as [_ Htail]. destruct (IH Htail) as [prefix [root [Heq Hr]]].
      exists (g :: prefix), root; simpl; split; [now rewrite Heq | exact Hr].
Qed.

Theorem chain_ancestor_active : forall now revoked chain ancestor,
    Chain now revoked chain -> In ancestor chain -> Active now revoked ancestor.
Proof.
  intros now revoked chain ancestor H Hin.
  apply chain_all_active in H; rewrite Forall_forall in H; auto.
Qed.

Theorem revoked_ancestor_rejected : forall now revoked chain ancestor,
    In ancestor chain -> In (grant_id ancestor) revoked ->
    check_chain now revoked chain = false.
Proof.
  intros now revoked chain ancestor Hin Hrev.
  destruct (check_chain now revoked chain) eqn:E; [|reflexivity].
  apply check_chain_sound in E.
  destruct (chain_ancestor_active now revoked chain ancestor E Hin) as [_ Hnot].
  contradiction.
Qed.

Theorem expired_ancestor_rejected : forall now revoked chain ancestor,
    In ancestor chain -> expires_at ancestor <= now ->
    check_chain now revoked chain = false.
Proof.
  intros now revoked chain ancestor Hin Hexp.
  destruct (check_chain now revoked chain) eqn:E; [|reflexivity].
  apply check_chain_sound in E.
  destruct (chain_ancestor_active now revoked chain ancestor E Hin) as [[_ [_ Hlt]] _].
  lia.
Qed.

(** Restrictions compose, even though immediate grantor/parent links do not. *)
Definition Restricts (ancestor leaf : grant) : Prop :=
  subject leaf = subject ancestor /\ tenant leaf = tenant ancestor /\
  Subset (scopes leaf) (scopes ancestor) /\
  Subset (resources leaf) (resources ancestor) /\
  Subset (audiences leaf) (audiences ancestor) /\
  issued_at ancestor <= issued_at leaf /\ expires_at leaf <= expires_at ancestor /\
  remaining_depth leaf <= remaining_depth ancestor /\
  budget_limit leaf <= budget_limit ancestor /\ uses_limit leaf <= uses_limit ancestor.

Lemma restricts_refl : forall g, Restricts g g.
Proof. intro g; unfold Restricts; repeat split; try apply subset_refl; lia. Qed.

Lemma edge_restricts : forall parent child, Edge parent child -> Restricts parent child.
Proof. intros parent child H; unfold Edge in H; unfold Restricts; intuition lia. Qed.

Lemma restricts_trans : forall ancestor middle leaf,
    Restricts ancestor middle -> Restricts middle leaf -> Restricts ancestor leaf.
Proof.
  intros ancestor middle leaf Ha Hl; unfold Restricts in *.
  destruct Ha as [Hs [Ht [Hsc [Hr [Hau [Hi [He [Hd [Hb Hu]]]]]]]]].
  destruct Hl as [Hs' [Ht' [Hsc' [Hr' [Hau' [Hi' [He' [Hd' [Hb' Hu']]]]]]]]].
  repeat split; try congruence; try lia; eapply subset_trans; eauto.
Qed.

Theorem chain_ancestor_restricts : forall now revoked leaf rest ancestor,
    Chain now revoked (leaf :: rest) -> In ancestor (leaf :: rest) ->
    Restricts ancestor leaf.
Proof.
  intros now revoked leaf rest; revert leaf.
  induction rest as [|parent rest IH]; intros leaf ancestor H Hin.
  - simpl in Hin; destruct Hin as [<- | []]; apply restricts_refl.
  - destruct Hin as [<- | Hin]; [apply restricts_refl |].
    destruct H as [_ [_ [Hedge Hchain]]].
    eapply restricts_trans; [eapply IH; eauto | now apply edge_restricts].
Qed.

Theorem eligible_ancestor_permissions : forall now revoked principal audience scope resource
    chain ancestor,
    eligible now revoked principal audience scope resource chain = true ->
    In ancestor chain ->
    In audience (audiences ancestor) /\ In scope (scopes ancestor) /\
    In resource (resources ancestor).
Proof.
  intros now revoked principal audience scope resource chain ancestor H Hin.
  apply eligible_sound in H.
  destruct H as [leaf [rest [-> [Hchain [_ [Ha [Hs Hr]]]]]]].
  pose proof (chain_ancestor_restricts now revoked leaf rest ancestor Hchain Hin) as H.
  unfold Restricts, Subset in H; intuition eauto.
Qed.

Theorem child_authenticated_grantor : forall now principal parent child,
    child_ok now principal parent child = true -> grantor child = principal.
Proof.
  intros now principal parent child H; apply child_ok_sound in H.
  unfold ChildOK, Edge in H; intuition congruence.
Qed.

Theorem no_delegation_at_zero_depth : forall now principal parent child,
    remaining_depth parent = 0 -> child_ok now principal parent child = false.
Proof.
  intros now principal parent child Hzero.
  destruct (child_ok now principal parent child) eqn:E; [|reflexivity].
  apply child_ok_sound in E; unfold ChildOK, Live, GrantWF, Edge in E; intuition lia.
Qed.

Theorem check_chain_prepend : forall now revoked principal parent rest child,
    check_chain now revoked (parent :: rest) = true ->
    child_ok now principal parent child = true ->
    ~ In (grant_id child) revoked ->
    ~ In (grant_id child) (map grant_id (parent :: rest)) ->
    check_chain now revoked (child :: parent :: rest) = true.
Proof.
  intros now revoked principal parent rest child Hchain Hchild Hrev Hfresh.
  apply check_chain_spec; apply check_chain_spec in Hchain; apply child_ok_spec in Hchild.
  destruct Hchild as [_ [Hlive [_ Hedge]]].
  split; [split; assumption |].
  split; [exact Hfresh | split; assumption].
Qed.

Theorem chain_revocation_monotone : forall now old_revoked new_revoked chain,
    Subset old_revoked new_revoked ->
    check_chain now new_revoked chain = true -> check_chain now old_revoked chain = true.
Proof.
  intros now old_revoked new_revoked chain Hsub.
  repeat rewrite check_chain_spec.
  induction chain as [|g rest IH]; intro H; [contradiction |].
  destruct H as [[Hlive Hrev] [Hfresh Hrest]].
  split; [split; [exact Hlive | unfold Subset in Hsub; intro Hin; apply Hrev; auto] |].
  split; [exact Hfresh |].
  destruct rest as [|parent rest]; [exact Hrest |].
  destruct Hrest as [Hedge Htail]; split; auto.
Qed.
