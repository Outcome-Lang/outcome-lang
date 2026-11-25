(** * The state a server carries, and what each committed step changed

    [IncrState.ist] carries what incremental ticks need, and gives the facts
    each tick added to and removed from the state. This file builds on it
    what the rest of a server's step needs, so that none of it reads the
    whole state:

    - [cst]: an [ist], plus, for each viewer relation of a scoped share
      ([Replica.scoped]), its facts [v(c, x)] both ways: the values [x] of
      each connection [c], and the connections [c] of each value [x]
      ([view], [vok]). They are kept up to date from each tick's delta.
    - [cstep]: one committed step: the state before and after, and the facts
      added and removed. Built only by [cst_tick] (a tick) and [cst_set]
      (any other new state: a parallel batch's, a restored one), and every
      step they build is right ([step_ok]): the facts added and removed are
      exactly the difference of the two states.
    - [share_step]: every connection's messages for a step, from its delta
      ([share_step_correct]: exactly [Share.share_def]'s messages, in the
      same order). The open relations' changes are read off the delta; for
      a scoped relation, the connections whose view did not change are sent
      the changed facts they see (found through the viewer's connections of
      each changed fact's value), and only a connection whose view changed
      is sent a diff of its whole view of the relation.
    - [snap_step]: a connection's first copy of a shared relation, from the
      relation's facts (and the connection's view) instead of the whole
      state ([snap_step_correct]).
    - [cst_rows]: one relation's facts, from the carried map ([cst_rows_spec]).

    Each [cst] built by [cst_new], [cst_set] and [cst_tick] satisfies
    [cst_ok] ([cst_built_ok]), and from one that does, [cst_tick] is [tick]
    ([cst_tick_spec]). *)

From Stdlib Require Import ZArith String List Bool Sorting.Sorted.
From Stdlib Require Import MSets FMapFacts SetoidList OrdersEx.
From OC Require Import Types Order Expr Rules Safety Semantics Outcomes Props Protocol Incr IncrProof IncrState SparseIndex Replica Parallel Share.
From OC Require IdMap.
Import IdMap (ifind, ientry_facts, ifind_ag, efirst).
Import ListNotations.
Open Scope list_scope.

(** ** Sets of connections *)

(* Integers as an ordered type, with only what sets need (the standard
   library's [Z_as_OT] carries more, which extraction does not keep apart
   from its interface). *)
Module ZOT <: Orders.OrderedType.
  Definition t := Z.
  Definition eq := @Logic.eq Z.
  Global Instance eq_equiv : Equivalence eq := eq_equivalence.
  Definition lt := Z.lt.
  Global Instance lt_strorder : StrictOrder lt.
  Proof. split; [intros x H; exact (Z.lt_irrefl x H) | intros x y z; apply Z.lt_trans]. Qed.
  Global Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' Ex y y' Ey. unfold eq in *. subst. reflexivity. Qed.
  Definition compare := Z.compare.
  Lemma compare_spec : forall x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof. exact Z.compare_spec. Qed.
  Definition eq_dec := Z.eq_dec.
End ZOT.

Module ZSet := MSetRBT.Make ZOT.

Definition zset_add (l : list Z) (s : ZSet.t) : ZSet.t := fold_left (fun s x => ZSet.add x s) l s.

Lemma zset_add_spec : forall l s x, ZSet.In x (zset_add l s) <-> ZSet.In x s \/ In x l.
Proof.
  induction l as [|y l IH]; intros s x; simpl.
  - tauto.
  - rewrite IH, ZSet.add_spec. intuition (subst; auto).
Qed.

Lemma inA_eq : forall (x : Z) l, InA eq x l <-> In x l.
Proof.
  intros x l. rewrite InA_alt. split.
  - intros [y [-> H]]. exact H.
  - intros H. exists x. auto.
Qed.

Lemma nodupA_eq : forall (l : list Z), NoDupA eq l -> NoDup l.
Proof. induction 1; constructor; auto. rewrite <- inA_eq. assumption. Qed.

Lemma zset_elements : forall s x, In x (ZSet.elements s) <-> ZSet.In x s.
Proof. intros s x. rewrite <- inA_eq. apply ZSet.elements_spec1. Qed.

Lemma zset_nodup : forall s, NoDup (ZSet.elements s).
Proof. intros s. apply nodupA_eq, ZSet.elements_spec2w. Qed.

Definition zset (l : list Z) : list Z := ZSet.elements (zset_add l ZSet.empty).

Lemma zset_in : forall l x, In x (zset l) <-> In x l.
Proof.
  intros l x. unfold zset. rewrite zset_elements, zset_add_spec.
  split; [intros [H|H]; [exfalso; apply (ZSet.empty_spec H) | exact H] | auto].
Qed.

Lemma zset_nd : forall l, NoDup (zset l).
Proof. intros l. apply zset_nodup. Qed.

(** ** Maps from values to lists *)

Definition mget {A} (m : VMap.t (list A)) (k : value) : list A :=
  match VMap.find k m with Some l => l | None => [] end.

Definition madd {A} (k : value) (x : A) (m : VMap.t (list A)) : VMap.t (list A) :=
  VMap.add k (x :: mget m k) m.

Definition mdel {A} (eqb : A -> A -> bool) (k : value) (x : A) (m : VMap.t (list A)) : VMap.t (list A) :=
  VMap.add k (filter (fun y => negb (eqb y x)) (mget m k)) m.

Lemma mget_add : forall A k (l : list A) m k',
  mget (VMap.add k l m) k' = if value_eq_dec k k' then l else mget m k'.
Proof.
  intros A k l m k'. unfold mget. rewrite VMapF.add_o.
  destruct (VMap.E.eq_dec k k') as [E|E]; destruct (value_eq_dec k k') as [E'|E']; try reflexivity;
    unfold VMap.E.eq, ValueOTF.eq in *; congruence.
Qed.

Lemma mget_empty : forall A k, mget (VMap.empty (list A)) k = [].
Proof. intros A k. unfold mget. rewrite VMapF.empty_o. reflexivity. Qed.

Lemma madd_in : forall A k (x : A) m k' y,
  In y (mget (madd k x m) k') <-> In y (mget m k') \/ (k = k' /\ y = x).
Proof.
  intros A k x m k' y. unfold madd. rewrite mget_add.
  destruct (value_eq_dec k k') as [<-|E]; simpl; [intuition (subst; auto) |].
  split; [auto | intros [H|[H _]]; [exact H | contradiction]].
Qed.

Lemma mdel_in : forall A (eqb : A -> A -> bool), (forall a b, eqb a b = true <-> a = b) ->
  forall k x m k' y, In y (mget (mdel eqb k x m) k') <-> In y (mget m k') /\ ~ (k = k' /\ y = x).
Proof.
  intros A eqb Heq k x m k' y. unfold mdel. rewrite mget_add.
  destruct (value_eq_dec k k') as [<-|E].
  - rewrite filter_In, negb_true_iff. split.
    + intros [H Hn]. split; [exact H |]. intros [_ ->]. assert (eqb x x = true) by (apply Heq; reflexivity). congruence.
    + intros [H Hn]. split; [exact H |]. destruct (eqb y x) eqn:E; [| reflexivity].
      apply Heq in E. exfalso. apply Hn. auto.
  - split; [intros H; split; [exact H | intros [C _]; contradiction] | tauto].
Qed.

Lemma value_eqb_iff : forall a b, value_eqb a b = true <-> a = b.
Proof.
  intros a b. split; [apply value_eqb_eq |]. intros <-. unfold value_eqb.
  destruct (value_eq_dec a a); congruence.
Qed.

(** ** Viewers, both ways *)

(** [Some (c, x)] when [f] is [v(c, x)]. *)
Definition vfact_of (v : rel) (f : fact) : option (Z * value) :=
  match f with
  | (r, [VInt c; x]) => if String.eqb r v then Some (c, x) else None
  | _ => None
  end.

Lemma vfact_of_iff : forall v f c x, vfact_of v f = Some (c, x) <-> f = (v, [VInt c; x]).
Proof.
  intros v f c x. split.
  - destruct f as [r vs]. unfold vfact_of.
    destruct vs as [|v0 vs]; [discriminate |]. destruct v0; try discriminate.
    destruct vs as [|x0 vs]; [discriminate |]. destruct vs; [| discriminate].
    destruct (String.eqb r v) eqn:E; [| discriminate].
    intros H. injection H as <- <-. apply String.eqb_eq in E. subst. reflexivity.
  - intros ->. simpl. rewrite String.eqb_refl. reflexivity.
Qed.

(** The facts of the viewer relation [vw_rel]: for each connection (as
    [VInt c]) its values, and for each value its connections. *)
Record view : Type := mk_view {
  vw_rel : rel;
  vw_fwd : VMap.t (list value);
  vw_rev : VMap.t (list Z)
}.

Definition vok (vw : view) (s : db) : Prop :=
  forall c x, (In x (mget (vw_fwd vw) (VInt c)) <-> In (vw_rel vw, [VInt c; x]) s) /\
              (In c (mget (vw_rev vw) x) <-> In (vw_rel vw, [VInt c; x]) s).

(** Adds ([b]) or removes one fact. *)
Definition vw_fact (b : bool) (vw : view) (f : fact) : view :=
  match vfact_of (vw_rel vw) f with
  | Some (c, x) =>
      if b then mk_view (vw_rel vw) (madd (VInt c) x (vw_fwd vw)) (madd x c (vw_rev vw))
      else mk_view (vw_rel vw) (mdel value_eqb (VInt c) x (vw_fwd vw)) (mdel Z.eqb x c (vw_rev vw))
  | None => vw
  end.

Lemma fact_vc_eq : forall (r : rel) c x c' x', (r, [VInt c'; x']) = (r, [VInt c; x]) <-> c' = c /\ x' = x.
Proof. split; [intros H; injection H; auto | intros [-> ->]; reflexivity]. Qed.

Lemma vint_eq : forall a b, VInt a = VInt b <-> a = b.
Proof. split; [intros H; injection H; auto | intros ->; reflexivity]. Qed.

Lemma vw_fact_spec : forall b vw f c x,
  vw_rel (vw_fact b vw f) = vw_rel vw /\
  (In x (mget (vw_fwd (vw_fact b vw f)) (VInt c)) <->
     if b then In x (mget (vw_fwd vw) (VInt c)) \/ f = (vw_rel vw, [VInt c; x])
     else In x (mget (vw_fwd vw) (VInt c)) /\ f <> (vw_rel vw, [VInt c; x])) /\
  (In c (mget (vw_rev (vw_fact b vw f)) x) <->
     if b then In c (mget (vw_rev vw) x) \/ f = (vw_rel vw, [VInt c; x])
     else In c (mget (vw_rev vw) x) /\ f <> (vw_rel vw, [VInt c; x])).
Proof.
  intros b vw f c x. unfold vw_fact.
  destruct (vfact_of (vw_rel vw) f) as [[c' x']|] eqn:E.
  - apply vfact_of_iff in E. subst f.
    destruct b; cbn [vw_rel vw_fwd vw_rev]; (split; [reflexivity |]).
    + rewrite !madd_in, !fact_vc_eq, !vint_eq.
      split; split; (intros [H|[H1 H2]]; [left; exact H | right; subst; auto]).
    + rewrite (mdel_in _ _ value_eqb_iff), (mdel_in _ _ Z.eqb_eq), !fact_vc_eq, !vint_eq.
      split; split; (intros [H Hn]; split; [exact H | intros [H1 H2]; apply Hn; subst; auto]).
  - assert (Hn : f <> (vw_rel vw, [VInt c; x])).
    { intros ->. simpl in E. rewrite String.eqb_refl in E. discriminate. }
    split; [reflexivity |]. destruct b; split; split; try tauto; intros [H|H]; tauto.
Qed.

Lemma vw_fold_spec : forall b L vw c x,
  vw_rel (fold_left (vw_fact b) L vw) = vw_rel vw /\
  (In x (mget (vw_fwd (fold_left (vw_fact b) L vw)) (VInt c)) <->
     if b then In x (mget (vw_fwd vw) (VInt c)) \/ In (vw_rel vw, [VInt c; x]) L
     else In x (mget (vw_fwd vw) (VInt c)) /\ ~ In (vw_rel vw, [VInt c; x]) L) /\
  (In c (mget (vw_rev (fold_left (vw_fact b) L vw)) x) <->
     if b then In c (mget (vw_rev vw) x) \/ In (vw_rel vw, [VInt c; x]) L
     else In c (mget (vw_rev vw) x) /\ ~ In (vw_rel vw, [VInt c; x]) L).
Proof.
  intros b L. induction L as [|f L IH]; intros vw c x; simpl.
  - destruct b; tauto.
  - destruct (IH (vw_fact b vw f) c x) as [R [F V]].
    destruct (vw_fact_spec b vw f c x) as [R1 [F1 V1]].
    rewrite R1 in R, F, V. rewrite R. split; [reflexivity |].
    destruct b; rewrite F, V, F1, V1; tauto.
Qed.

Definition view_build (v : rel) (s : db) : view :=
  fold_left (vw_fact true) s (mk_view v (VMap.empty _) (VMap.empty _)).

Lemma view_build_ok : forall v s, vw_rel (view_build v s) = v /\ vok (view_build v s) s.
Proof.
  intros v s. unfold view_build. destruct (vw_fold_spec true s (mk_view v (VMap.empty _) (VMap.empty _)) 0 VUnit) as [R _].
  split; [exact R |]. unfold vok. rewrite R. intros c x.
  destruct (vw_fold_spec true s (mk_view v (VMap.empty _) (VMap.empty _)) c x) as [_ [F V]].
  rewrite F, V. cbn [vw_fwd vw_rev vw_rel]. rewrite !mget_empty. simpl. tauto.
Qed.

(** The view after a step that removed [dels] and added [adds]. *)
Definition vw_update (vw : view) (adds dels : db) : view :=
  fold_left (vw_fact true) adds (fold_left (vw_fact false) dels vw).

Lemma vw_update_ok : forall vw old new, vok vw old -> StronglySorted flt old -> StronglySorted flt new ->
  vw_rel (vw_update vw (fresh new old) (fresh old new)) = vw_rel vw /\
  vok (vw_update vw (fresh new old) (fresh old new)) new.
Proof.
  intros vw old new Hv So Sn. unfold vw_update.
  set (d := fold_left (vw_fact false) (fresh old new) vw).
  destruct (vw_fold_spec true (fresh new old) d 0 VUnit) as [R _].
  destruct (vw_fold_spec false (fresh old new) vw 0 VUnit) as [Rd _].
  fold d in Rd. rewrite R, Rd. split; [reflexivity |]. intros c x.
  destruct (vw_fold_spec true (fresh new old) d c x) as [_ [F V]].
  destruct (vw_fold_spec false (fresh old new) vw c x) as [_ [Fd Vd]]. fold d in Fd, Vd.
  rewrite R, Rd in *. rewrite F, V, Fd, Vd. destruct (Hv c x) as [H1 H2]. rewrite H1, H2.
  rewrite !fresh_iff by assumption.
  set (g := (vw_rel vw, [VInt c; x])).
  destruct (in_dec fact_eq_dec g new); destruct (in_dec fact_eq_dec g old); split; split; tauto.
Qed.

(** ** One relation's facts, from the carried map *)

Definition ps_rows (i : ist) (ps : pstate) (r : rel) : db :=
  match ps_dirty ps with
  | Some _ => if mem r (ip_hs (ist_plan i)) then [] else norm (rm_get (ps_map ps) (VStr r))
  | None => norm (rm_get (ps_map ps) (VStr r))
  end.

Definition ist_rows (i : ist) (r : rel) : db :=
  match ist_c i with
  | COld ps _ => ps_rows i ps r
  | CId T M _ _ _ => if mem r (ip_hs (ist_plan i)) then [] else norm (ientry_facts (ifind T M r))
  | CNone => rows_of r (ist_db i)
  | CIx m _ => rfacts m r
  end.

Lemma ps_rows_spec : forall i ps Po r, ist_cplan i = Plan.cplan_of (ist_prog i) -> ghost_ok i ps Po ->
  ps_rows i ps r = rows_of r (ist_db i).
Proof.
  intros i ps Po r Hp [Hwf [Hdb [Hps _]]]. unfold ps_rows.
  destruct ps as [m dty]. destruct Hps as [Ss [W Hc]]. cbn [ps_map ps_dirty] in *.
  destruct dty as [ch|].
  - destruct Hc as [Hsep [A [Hnh _]]].
    unfold ist_plan. rewrite Hp. cbn [Plan.cplan_of Plan.cp_ip ip_hs iplan_of].
    destruct (mem r (flat_map heads (strata (ist_prog i)))) eqn:Hm.
    + apply mem_iff in Hm.
      destruct (rows_of r (ist_db i)) as [|f l] eqn:Er; [reflexivity |].
      exfalso. assert (Hf : In f (rows_of r (ist_db i))) by (rewrite Er; left; reflexivity).
      apply rows_of_iff in Hf as [Hf Hr]. apply (strata_sep_nh _ _ _ Hsep Hm). rewrite <- Hr. apply Hnh, Hf.
    + apply fsorted_unique; [apply norm_spec | apply sorted_filter, Ss |].
      intros f. rewrite (proj1 (norm_spec _)), rows_of_iff. apply A.
      intros C. apply mem_iff in C. congruence.
  - apply fsorted_unique; [apply norm_spec | apply sorted_filter, Ss |].
    intros f. rewrite (proj1 (norm_spec _)), rows_of_iff. apply Hc. exact I.
Qed.

Lemma ist_rows_spec : forall i r, ist_ok i -> ist_rows i r = rows_of r (ist_db i).
Proof.
  intros i r [Hp [Hi [Hw Hc]]]. unfold ist_rows.
  destruct (ist_c i) as [| ps Po | T M chd Po K | m bs]; [reflexivity | exact (ps_rows_spec i ps Po r Hp Hc) | |].
  - destruct Hc as [_ [ps [Pg [G [Hd [_ [_ [_ [_ [HA _]]]]]]]]]].
    rewrite <- (ps_rows_spec i ps Pg r Hp G). unfold ps_rows. rewrite Hd.
    rewrite (ifind_ag T M (ps_map ps) r HA). reflexivity.
  - destruct Hc as [Ss [Hm _]]. destruct (Hm r) as [Sr Ir].
    apply fsorted_unique; [exact Sr | apply sorted_filter, Ss |]. intros f. rewrite Ir, rows_of_iff. reflexivity.
Qed.

(** ** An index of a state: each relation's facts

    After a tick through generated code ([GirServer.cst_after]), [CIx]
    holds the relation rows read by [ist_rows] and the buckets read by
    [ist_first]. Both are patched from the tick's delta. *)

Definition ix_build (s : db) : rmap :=
  fold_left (fun m r => rm_set m r (rows_of r s)) (fact_rels s) (RMap.empty rentry).

Definition ix_upd (m : rmap) (adds dels : db) : rmap :=
  fold_left (fun m' r => rm_set m' r (apply_delta (rfacts m r) (rows_of r adds) (rows_of r dels)))
            (fact_rels (adds ++ dels)) m.

(** The index of a state's next state, from its delta. *)
Definition ix_next (i : ist) (adds dels : db) : rmap :=
  ix_upd (match ist_c i with CIx m _ => m | _ => ix_build (ist_db i) end) adds dels.

(** Each relation's facts in an index. *)
Definition ix_ag (m : rmap) (s : db) : Prop :=
  forall r, StronglySorted flt (rfacts m r) /\ forall f, In f (rfacts m r) <-> In f s /\ fst f = r.

Lemma fold_set_get : forall (g : rel -> list fact) L m r,
  rfacts (fold_left (fun m x => rm_set m x (g x)) L m) r = if mem r L then g r else rfacts m r.
Proof.
  intros g L. induction L as [|x L IH]; intros m r; [reflexivity |]. cbn [fold_left]. rewrite IH.
  unfold rfacts. rewrite rm_get_set. cbn [mem existsb]. destruct (String.eqb r x) eqn:E.
  - apply String.eqb_eq in E. subst x. rewrite String.eqb_refl. cbn. destruct (mem r L); reflexivity.
  - cbn. rewrite String.eqb_sym, E. reflexivity.
Qed.

Lemma rows_of_sorted : forall r s, StronglySorted flt s -> StronglySorted flt (rows_of r s).
Proof. intros r s S. apply sorted_filter, S. Qed.

Lemma ix_build_ag : forall s, StronglySorted flt s -> ix_ag (ix_build s) s.
Proof.
  intros s Ss r. unfold ix_build. rewrite (fold_set_get (fun x => rows_of x s)).
  destruct (mem r (fact_rels s)) eqn:E.
  - split; [apply rows_of_sorted, Ss | apply rows_of_iff].
  - unfold rfacts, rm_get. rewrite RMapF.empty_o. split; [constructor |]. intros f. split; [intros [] |].
    intros [Hf Hr]. exfalso. assert (H : mem r (fact_rels s) = true).
    { apply mem_iff, fact_rels_In. exists f. auto. }
    congruence.
Qed.

Lemma apply_delta_in : forall a b c z, StronglySorted flt a -> StronglySorted flt c ->
  In z (apply_delta a b c) <-> In z b \/ (In z a /\ ~ In z c).
Proof.
  intros a b c z Sa Sc. unfold apply_delta. rewrite (proj1 (merge_spec _ _)), (fresh_iff _ _ _ Sa Sc). reflexivity.
Qed.

Lemma apply_delta_sorted : forall a b c, StronglySorted flt a -> StronglySorted flt b -> StronglySorted flt (apply_delta a b c).
Proof. intros a b c Sa Sb. unfold apply_delta. apply merge_sorted; [exact Sb | apply fresh_sorted, Sa]. Qed.

Lemma ix_upd_ag : forall m s adds dels, ix_ag m s -> StronglySorted flt s -> StronglySorted flt adds -> StronglySorted flt dels ->
  ix_ag (ix_upd m adds dels) (apply_delta s adds dels).
Proof.
  intros m s adds dels Hm Ss Sa Sd r. unfold ix_upd.
  rewrite (fold_set_get (fun x => apply_delta (rfacts m x) (rows_of x adds) (rows_of x dels))).
  destruct (Hm r) as [Sr Ir].
  assert (Hin : forall f, In f (apply_delta s adds dels) /\ fst f = r <->
             In f (rows_of r adds) \/ (In f (rfacts m r) /\ ~ In f (rows_of r dels))).
  { intros f. rewrite (apply_delta_in _ _ _ _ Ss Sd), !rows_of_iff, Ir. tauto. }
  destruct (mem r (fact_rels (adds ++ dels))) eqn:E.
  - split; [apply apply_delta_sorted; [exact Sr | apply rows_of_sorted, Sa] |].
    intros f. rewrite (apply_delta_in _ _ _ _ Sr (rows_of_sorted r dels Sd)), Hin. reflexivity.
  - split; [exact Sr |]. intros f. rewrite Hin.
    assert (Nr : forall g, In g (adds ++ dels) -> fst g <> r).
    { intros g Hg Hr. assert (H : mem r (fact_rels (adds ++ dels)) = true).
      { apply mem_iff, fact_rels_In. exists g. auto. }
      congruence. }
    rewrite !rows_of_iff. split; [intros H; right; split; [exact H |]; intros [Hd Hr]; apply (Nr f); [apply in_or_app; right; exact Hd | exact Hr] |].
    intros [[Ha Hr] | [H _]]; [exfalso; apply (Nr f); [apply in_or_app; left; exact Ha | exact Hr] | exact H].
Qed.

(** ** Keys, checked from the delta *)

Definition key : Type := (rel * list nat)%type.

Definition key_dec : forall a b : key, {a = b} + {a <> b}.
Proof.
  intros [r1 k1] [r2 k2]. destruct (string_dec r1 r2) as [<-|E].
  - destruct (list_eq_dec Nat.eq_dec k1 k2) as [<-|E]; [left; reflexivity |].
    right. intros H. inversion H. contradiction.
  - right. intros H. inversion H. contradiction.
Defined.

Definition kmem (k : key) (l : list key) : bool := existsb (fun k' => if key_dec k k' then true else false) l.

Lemma kmem_iff : forall k l, kmem k l = true <-> In k l.
Proof.
  intros k l. unfold kmem. rewrite existsb_exists. split.
  - intros [k' [H E]]. destruct (key_dec k k'); [subst; exact H | discriminate].
  - intros H. exists k. split; [exact H |]. destruct (key_dec k k); congruence.
Qed.

Lemma kmem_filter : forall (p : key -> bool) k l, In k l -> kmem k (filter p l) = p k.
Proof.
  intros p k l H. destruct (p k) eqn:E.
  - apply kmem_iff, filter_In. auto.
  - destruct (kmem k (filter p l)) eqn:M; [| reflexivity].
    apply kmem_iff, filter_In in M. destruct M; congruence.
Qed.

(** Key [ks] of [r] on a state [N] that has the facts of a state [old] the
    key held on, and the facts [A]: only pairs with a fact of [A] are
    compared. *)
Definition key_inc (A N : db) (r : rel) (ks : list nat) : bool :=
  forallb (fun a => forallb (fun b => implb (proj_eqb (project ks a) (project ks b)) (vals_eqb a b)) (rows N r)) (rows A r).

Lemma key_inc_iff : forall old new A r ks, key_check old r ks = true ->
  (forall f, In f new -> In f old \/ In f A) -> (forall f, In f A -> In f new) ->
  (key_inc A new r ks = true <-> key_check new r ks = true).
Proof.
  intros old new A r ks Ho Hn HA. rewrite key_check_correct in Ho |- *. unfold key_inc, key_holds, in_db in *.
  rewrite forallb_forall. split.
  - intros H vs1 vs2 H1 H2 Hp.
    destruct (Hn _ H1) as [O1|A1]; [destruct (Hn _ H2) as [O2|A2] |].
    + apply Ho; assumption.
    + apply in_rows in A2. specialize (H vs2 A2). rewrite forallb_forall in H. apply in_rows in H1. specialize (H vs1 H1).
      assert (E : proj_eqb (project ks vs2) (project ks vs1) = true) by (apply proj_eqb_iff; auto).
      rewrite E in H. simpl in H. apply vals_eqb_iff in H. auto.
    + apply in_rows in A1. specialize (H vs1 A1). rewrite forallb_forall in H. apply in_rows in H2. specialize (H vs2 H2).
      assert (E : proj_eqb (project ks vs1) (project ks vs2) = true) by (apply proj_eqb_iff; auto).
      rewrite E in H. simpl in H. apply vals_eqb_iff in H. auto.
  - intros H a Ha. apply forallb_forall. intros b Hb. apply in_rows in Ha. apply in_rows in Hb.
    destruct (proj_eqb (project ks a) (project ks b)) eqn:E; [| reflexivity]. simpl.
    apply vals_eqb_iff. apply proj_eqb_iff in E. apply H; auto.
Qed.

Lemma rows_rows_of : forall d r, rows (rows_of r d) r = rows d r.
Proof.
  intros d r. unfold rows, rows_of. f_equal. induction d as [|[r' vs] d IH]; [reflexivity |]. cbn [filter fst].
  destruct (String.eqb r' r) eqn:E; cbn [filter fst]; [rewrite E; f_equal; exact IH | exact IH].
Qed.

(** ** The carried state *)

Record cst : Type := mk_cst {
  cs_ist : ist;
  cs_viewers : list rel;           (* the viewer relations to keep both ways *)
  cs_vs : option (list view);      (* [None]: none kept (an unsorted state) *)
  cs_keys : list key;              (* the keys to check *)
  cs_kok : list key                (* those known to hold on the state *)
}.

Definition cst_db (c : cst) : db := ist_db (cs_ist c).
Definition cst_prog (c : cst) : prog := ist_prog (cs_ist c).
Definition cst_fuel (c : cst) : nat := ist_fuel (cs_ist c).
Definition cst_rows (c : cst) (r : rel) : db := ist_rows (cs_ist c) r.
Definition cst_carried (c : cst) : bool := ist_carried (cs_ist c).

Definition cst_ok (c : cst) : Prop :=
  ist_ok (cs_ist c) /\
  match cs_vs c with
  | Some vs => StronglySorted flt (cst_db c) /\ forall vw, In vw vs -> vok vw (cst_db c)
  | None => True
  end.

(** What the carried state knows of keys is right. *)
Definition kinv (c : cst) : Prop :=
  forall k, In k (cs_kok c) -> In k (cs_keys c) /\ key_check (cst_db c) (fst k) (snd k) = true.

Definition views_of (vs : list rel) (s : db) : option (list view) :=
  if sorted_b s then Some (map (fun v => view_build v s) vs) else None.

Lemma views_of_ok : forall vs s, match views_of vs s with
  | Some l => StronglySorted flt s /\ forall vw, In vw l -> vok vw s
  | None => True end.
Proof.
  intros vs s. unfold views_of. destruct (sorted_b s) eqn:E; [| exact I].
  split; [apply sorted_b_sorted, E |]. intros vw Hin. apply in_map_iff in Hin as [v [<- _]].
  apply view_build_ok.
Qed.

Definition keys_of (keys : list key) (s : db) : list key := filter (fun k => key_check s (fst k) (snd k)) keys.

Lemma keys_of_inv : forall keys s k, In k (keys_of keys s) -> In k keys /\ key_check s (fst k) (snd k) = true.
Proof. intros keys s k H. apply filter_In in H. exact H. Qed.

Definition cst_new_with (ids : bool) (fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) : cst :=
  mk_cst (ist_new_with ids fuel p s) viewers (views_of viewers s) keys (keys_of keys s).

Definition cst_new_config (ids : bool) (budget fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) : cst :=
  mk_cst (ist_new_config ids budget fuel p s) viewers (views_of viewers s) keys (keys_of keys s).

Definition cst_new (fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) : cst :=
  cst_new_with true fuel p viewers keys s.

(** One committed step. *)
Record cstep : Type := mk_step {
  sp_old : cst;
  sp_new : cst;
  sp_adds : db;   (* the facts the state gained *)
  sp_dels : db    (* the facts it lost *)
}.

Definition step_ok (sp : cstep) : Prop :=
  cst_ok (sp_old sp) /\ cst_ok (sp_new sp) /\
  sp_adds sp = fresh (cst_db (sp_new sp)) (cst_db (sp_old sp)) /\
  sp_dels sp = fresh (cst_db (sp_old sp)) (cst_db (sp_new sp)) /\
  (forall k, In k (cs_kok (sp_old sp)) -> kmem k (cs_kok (sp_new sp)) = key_check (cst_db (sp_new sp)) (fst k) (snd k)).

(** Any new state [s]: everything is computed from the two states. *)
Definition cst_set (c : cst) (s : db) : cstep :=
  let old := cst_db c in
  mk_step c (mk_cst (ist_with (cs_ist c) s) (cs_viewers c) (views_of (cs_viewers c) s) (cs_keys c) (keys_of (cs_keys c) s))
    (fresh s old) (fresh old s).

Definition tick_views (c : cst) (i' : ist) (adds dels : db) : option (list view) :=
  match cs_vs c with
  | Some vs => Some (map (fun vw => vw_update vw adds dels) vs)
  | None => views_of (cs_viewers c) (ist_db i')
  end.

(** First-column key checks read only the buckets that added rows can
    conflict with. Other keys keep the general checker. *)
Lemma efirst_in : forall e k f,
  (match e with Some v => entry_ok v | None => True end) ->
  In f (efirst e k) <-> In f (ientry_facts e) /\ first_key f = k.
Proof.
  intros [[[fs] [ix|]]|] k f H; cbn [efirst ientry_facts fst rows_force]; try tauto.
  - apply H.
  - rewrite filter_In. split; intros [I E]; split; try exact I.
    + apply value_eqb_eq, E.
    + subst k. unfold value_eqb. destruct (value_eq_dec (first_key f) (first_key f)); congruence.
  - simpl. tauto.
Qed.

Definition ist_first (i : ist) (r : rel) (a : list value) : db :=
  match ist_c i with
  | CId T M _ _ _ =>
      if mem r (ip_hs (ist_plan i)) then [] else efirst (ifind T M r) (first_key (r,a))
  | CIx m (rs, by_key) =>
      if mem r rs then mget by_key (first_key (r,a))
      else filter (fun f => value_eqb (first_key f) (first_key (r,a))) (rfacts m r)
  | _ => filter (fun f => value_eqb (first_key f) (first_key (r,a))) (ist_rows i r)
  end.

Lemma ist_first_in : forall i r a b, ist_ok i ->
  In (r,b) (ist_first i r a) <-> In (r,b) (ist_rows i r) /\ first_key (r,b) = first_key (r,a).
Proof.
  intros i r a b O. unfold ist_first. destruct (ist_c i) as [|ps Po|T M ch Po K|m [rs by_key]] eqn:E.
  4: { pose proof O as [_ [_ [_ C]]]. unfold carry_ok in C. rewrite E in C.
       destruct C as [_ [A B]]. unfold ist_rows. rewrite E. destruct (mem r rs) eqn:R.
       - apply mem_iff in R. specialize (B (r,b) (first_key (r,a)) R).
         change (In (r,b) (mget by_key (first_key (r,a))) <-> In (r,b) (ist_db i) /\ first_key (r,b) = first_key (r,a)) in B.
         rewrite B, (proj2 (A r)). cbn. tauto.
       - rewrite filter_In, value_eqb_iff. reflexivity. }
  1,2: rewrite filter_In; split; intros [I H]; split; try exact I;
    [apply value_eqb_eq, H | rewrite H; unfold value_eqb; destruct (value_eq_dec _ _); congruence].
  unfold ist_rows. rewrite E. destruct (mem r (ip_hs (ist_plan i))); [simpl; tauto |].
  rewrite (proj1 (norm_spec _)). apply efirst_in.
  destruct O as [_ [_ [_ O]]]. unfold carry_ok in O. rewrite E in O.
  destruct O as [_ [ps [Pg [G [_ [_ [_ [_ [_ [A _]]]]]]]]]].
  assert (S : source_ok T M).
  { apply (source_ok_ag T M (ps_map ps) A). exact (proj1 (proj2 (proj1 (proj2 (proj2 G))))). }
  destruct (ifind T M r) as [v|] eqn:V; [apply (S _ _ V) | exact I].
Qed.

Definition key_inc_first (adds : db) (i : ist) (r : rel) (ks : list nat) : bool :=
  forallb (fun a => forallb (fun b => implb (proj_eqb (project ks a) (project ks b)) (vals_eqb a b))
    (rows (ist_first i r a) r)) (rows adds r).

Lemma first_project : forall ks r a b, project (0::ks) a = project (0::ks) b ->
  first_key (r,a) = first_key (r,b).
Proof. intros ks r [|a ar] [|b br] E; try reflexivity; simpl in E; injection E as E; try discriminate; subst; reflexivity. Qed.

Theorem key_inc_first_eq : forall adds i r ks, ist_ok i ->
  key_inc_first adds i r (0::ks) = key_inc adds (ist_rows i r) r (0::ks).
Proof.
  intros adds i r ks O. apply eq_iff_eq_true.
  unfold key_inc_first, key_inc. rewrite !forallb_forall. split; intros H a A; specialize (H a A);
    rewrite forallb_forall in H |- *; intros b B.
  - destruct (proj_eqb (project (0::ks) a) (project (0::ks) b)) eqn:P; [| reflexivity].
    assert (F : first_key (r,b) = first_key (r,a)) by (symmetry; apply (first_project ks); apply proj_eqb_iff, P).
    assert (I : In b (rows (ist_first i r a) r)).
    { apply in_rows, ist_first_in; [exact O |]. split; [apply in_rows, B | exact F]. }
    specialize (H b I). rewrite P in H. exact H.
  - apply in_rows in B. apply (ist_first_in i r a b O) in B as [B _]. apply H, in_rows, B.
Qed.

Definition key_inc_x (adds : db) (i' : ist) (r : rel) (ks : list nat) : bool :=
  match rows adds r with
  | [] => true
  | _ => match ks with
         | 0 :: _ => key_inc_first adds i' r ks
         | _ => key_inc adds (ist_rows i' r) r ks
         end
  end.

Lemma key_inc_x_eq : forall adds i' r ks, ist_ok i' ->
  key_inc_x adds i' r ks = key_inc adds (ist_rows i' r) r ks.
Proof.
  intros adds i' r ks O. unfold key_inc_x. destruct (rows adds r) eqn:E.
  - unfold key_inc. rewrite E. reflexivity.
  - destruct ks as [|k ks]; [reflexivity |]. destruct k; [apply key_inc_first_eq, O | reflexivity].
Qed.

(** The keys still known to hold after a tick that added [adds]. *)
Definition tick_kok (c : cst) (i' : ist) (adds : db) : list key :=
  filter (fun k => key_inc_x adds i' (fst k) (snd k)) (cs_kok c).

(** One reaction ([IncrState.ist_tick]), as a step, and the outputs. *)
Definition cst_tick (c : cst) (inputs : db) : option (cstep * db) :=
  match ist_tick (cs_ist c) inputs with
  | Some (i', adds, dels, outs) =>
      Some (mk_step c (mk_cst i' (cs_viewers c) (tick_views c i' adds dels) (cs_keys c) (tick_kok c i' adds)) adds dels, outs)
  | None => None
  end.

Theorem cst_new_with_spec : forall ids fuel p vs keys s,
  cst_ok (cst_new_with ids fuel p vs keys s) /\ kinv (cst_new_with ids fuel p vs keys s) /\ cst_db (cst_new_with ids fuel p vs keys s) = s /\
  cst_prog (cst_new_with ids fuel p vs keys s) = p /\ cst_fuel (cst_new_with ids fuel p vs keys s) = fuel.
Proof.
  intros ids fuel p vs keys s. destruct (ist_new_with_spec ids fuel p s) as [O [P [F [D _]]]].
  unfold cst_ok, kinv, cst_db, cst_prog, cst_fuel, cst_new_with. cbn [cs_ist cs_vs cs_kok cs_keys]. rewrite D.
  split; [split; [exact O | apply views_of_ok] |]. split; [apply keys_of_inv |]. auto.
Qed.

Theorem cst_new_config_spec : forall ids budget fuel p vs keys s,
  cst_ok (cst_new_config ids budget fuel p vs keys s) /\ kinv (cst_new_config ids budget fuel p vs keys s) /\
  cst_db (cst_new_config ids budget fuel p vs keys s) = s /\ cst_prog (cst_new_config ids budget fuel p vs keys s) = p /\
  cst_fuel (cst_new_config ids budget fuel p vs keys s) = fuel.
Proof.
  intros ids budget fuel p vs keys s. destruct (ist_new_config_spec ids budget fuel p s) as [O [P [F D]]].
  unfold cst_ok, kinv, cst_db, cst_prog, cst_fuel, cst_new_config. cbn [cs_ist cs_vs cs_kok cs_keys]. rewrite D.
  split; [split; [exact O | apply views_of_ok] |]. split; [apply keys_of_inv |]. auto.
Qed.

Theorem cst_set_spec : forall c s, cst_ok c -> kinv c ->
  step_ok (cst_set c s) /\ kinv (sp_new (cst_set c s)) /\ sp_old (cst_set c s) = c /\ cst_db (sp_new (cst_set c s)) = s /\
  cst_prog (sp_new (cst_set c s)) = cst_prog c /\ cst_fuel (sp_new (cst_set c s)) = cst_fuel c.
Proof.
  intros c s Hc Hk. destruct (ist_with_spec (cs_ist c) s (proj1 Hc)) as [O [P [F D]]].
  unfold step_ok, kinv, cst_set, cst_ok, cst_db, cst_prog, cst_fuel. cbn [sp_old sp_new sp_adds sp_dels cs_ist cs_vs cs_kok cs_keys].
  rewrite D, P, F. split; [| split; [apply keys_of_inv | auto]].
  split; [exact Hc |]. split; [split; [exact O | apply views_of_ok] |]. split; [reflexivity |]. split; [reflexivity |].
  intros k Hin. unfold keys_of. apply kmem_filter. apply (Hk k Hin).
Qed.

Theorem cst_tick_spec : forall c inputs, cst_ok c -> kinv c ->
  match cst_tick c inputs with
  | Some (sp, outs) =>
      tick (cst_fuel c) (cst_prog c) (cst_db c) inputs = Some (cst_db (sp_new sp), outs) /\
      step_ok sp /\ kinv (sp_new sp) /\ sp_old sp = c /\
      cst_prog (sp_new sp) = cst_prog c /\ cst_fuel (sp_new sp) = cst_fuel c
  | None => tick (cst_fuel c) (cst_prog c) (cst_db c) inputs = None
  end.
Proof.
  intros c inputs Hc Hk. pose proof (ist_tick_spec (cs_ist c) inputs (proj1 Hc)) as H.
  unfold cst_tick, cst_fuel, cst_prog in *.
  destruct (ist_tick (cs_ist c) inputs) as [[[[i' adds] dels] outs]|]; [| exact H].
  destruct H as [Ht [O [P [F [Ha Hd]]]]].
  (* each key known to hold before: checked on the new state from the facts added *)
  assert (Hkey : forall k, In k (cs_kok c) ->
             key_inc adds (ist_rows i' (fst k)) (fst k) (snd k) = key_check (ist_db i') (fst k) (snd k)).
  { intros k Hin. rewrite ist_rows_spec by exact O. unfold key_inc. rewrite rows_rows_of. fold (key_inc adds (ist_db i') (fst k) (snd k)).
    apply eq_iff_eq_true. apply (key_inc_iff (ist_db (cs_ist c))).
    - apply (Hk k Hin).
    - intros f Hf. destruct (in_dec fact_eq_dec f (ist_db (cs_ist c))) as [Hi|Hi]; [left; exact Hi |].
      right. rewrite Ha. apply fresh_complete; assumption.
    - intros f Hf. rewrite Ha in Hf. eapply fresh_incl. exact Hf. }
  cbn [sp_new sp_old cs_ist]. split; [exact Ht |]. split; [| split; [| auto]].
  - unfold step_ok, cst_ok, cst_db. cbn [sp_new sp_old sp_adds sp_dels cs_ist cs_vs cs_kok].
    split; [exact Hc |]. split; [| split; [exact Ha | split; [exact Hd |]]].
    + split; [exact O |].
      unfold tick_views. destruct Hc as [_ Hv]. destruct (cs_vs c) as [vs|]; [| apply views_of_ok].
      destruct Hv as [So Hv]. pose proof (tick_sorted' _ _ _ _ _ _ Ht) as Sn.
      split; [exact Sn |]. intros vw' Hin. apply in_map_iff in Hin as [vw [<- Hin]].
      rewrite Ha, Hd. apply vw_update_ok; auto.
    + intros k Hin. unfold tick_kok. rewrite kmem_filter by exact Hin. rewrite key_inc_x_eq by exact O. apply Hkey, Hin.
  - unfold kinv, cst_db. cbn [sp_new cs_ist cs_kok cs_keys]. intros k Hin.
    unfold tick_kok in Hin. apply filter_In in Hin as [Hin Hi]. rewrite key_inc_x_eq in Hi by exact O. split; [apply (Hk k Hin) |].
    rewrite <- (Hkey k Hin). exact Hi.
Qed.

(** Every carried state these functions build satisfies the invariant. *)
Inductive cst_built : cst -> Prop :=
| cb_new : forall ids fuel p vs keys s, cst_built (cst_new_with ids fuel p vs keys s)
| cb_config : forall ids budget fuel p vs keys s, cst_built (cst_new_config ids budget fuel p vs keys s)
| cb_set : forall c s, cst_built c -> cst_built (sp_new (cst_set c s))
| cb_tick : forall c inputs sp outs, cst_built c -> cst_tick c inputs = Some (sp, outs) -> cst_built (sp_new sp).

Theorem cst_built_ok : forall c, cst_built c -> cst_ok c /\ kinv c.
Proof.
  induction 1 as [ids fuel p vs keys s | ids budget fuel p vs keys s | c s _ [IH IK] | c inputs sp outs _ [IH IK] Ht].
  - split; apply cst_new_with_spec.
  - split; apply cst_new_config_spec.
  - destruct (cst_set_spec c s IH IK) as [[_ [N _]] [K _]]. auto.
  - pose proof (cst_tick_spec c inputs IH IK) as H. rewrite Ht in H. destruct H as [_ [[_ [N _]] [K _]]]. auto.
Qed.

(** And every step they build is right. *)
Theorem step_built_ok : forall c s inputs sp outs, cst_built c ->
  step_ok (cst_set c s) /\ (cst_tick c inputs = Some (sp, outs) -> step_ok sp).
Proof.
  intros c s inputs sp outs Hb. destruct (cst_built_ok c Hb) as [Hc Hk]. split; [apply cst_set_spec; assumption |].
  intros Ht. pose proof (cst_tick_spec c inputs Hc Hk) as H. rewrite Ht in H. apply H.
Qed.

(** A key on a step's new state: from what is known of the old one. *)
Definition key_step (sp : cstep) (r : rel) (ks : list nat) : bool :=
  if kmem (r, ks) (cs_kok (sp_old sp)) then kmem (r, ks) (cs_kok (sp_new sp)) else key_check (cst_db (sp_new sp)) r ks.

Theorem key_step_correct : forall sp r ks, step_ok sp -> key_step sp r ks = key_check (cst_db (sp_new sp)) r ks.
Proof.
  intros sp r ks [_ [_ [_ [_ Hk]]]]. unfold key_step.
  destruct (kmem (r, ks) (cs_kok (sp_old sp))) eqn:E; [| reflexivity].
  apply kmem_iff in E. apply (Hk (r, ks) E).
Qed.

Lemma cst_rows_spec : forall c r, cst_ok c -> cst_rows c r = rows_of r (cst_db c).
Proof. intros c r Hc. apply ist_rows_spec, Hc. Qed.

(** An answers check against a state relation [o], from [o]'s facts. *)
Definition answers_rows (c : cst) (d1 : db) (r : rel) (kr : list nat) (o : rel) (ko : list nat) : bool :=
  answers_check d1 (cst_rows c o) r kr o ko.

Theorem answers_rows_correct : forall c d1 r kr o ko, cst_ok c ->
  answers_rows c d1 r kr o ko = answers_check d1 (cst_db c) r kr o ko.
Proof.
  intros c d1 r kr o ko Hc. unfold answers_rows, answers_check. rewrite cst_rows_spec by exact Hc.
  rewrite rows_rows_of. reflexivity.
Qed.

(** ** Every connection's messages for a step *)

(** A relation's messages for facts that left and facts that came. *)
Definition dtexts (r : rel) (dels adds : db) : list string :=
  map (fun f => encode (del_name r) (snd f)) dels ++ map (fun f => encode (add_name r) (snd f)) adds.

Lemma rows_fresh_sorted : forall r a b, StronglySorted flt a -> StronglySorted flt (rows_of r (fresh a b)).
Proof. intros r a b S. apply sorted_filter, fresh_sorted, S. Qed.

Lemma removed_fresh : forall r old new, StronglySorted flt old -> StronglySorted flt new ->
  removed r old new = rows_of r (fresh old new).
Proof.
  intros r old new So Sn. apply fsorted_unique; [apply removed_sorted, So | apply rows_fresh_sorted, So |].
  intros f. rewrite removed_iff, rows_of_iff, fresh_iff by assumption. tauto.
Qed.

Lemma added_fresh : forall r old new, StronglySorted flt old -> StronglySorted flt new ->
  added r old new = rows_of r (fresh new old).
Proof.
  intros r old new So Sn. apply fsorted_unique; [apply added_sorted, Sn | apply rows_fresh_sorted, Sn |].
  intros f. rewrite added_iff, rows_of_iff, fresh_iff by assumption. tauto.
Qed.

(** An open relation's messages, from the delta. *)
Lemma sync_delta : forall r old new, StronglySorted flt old -> StronglySorted flt new ->
  sync_texts r old new = dtexts r (rows_of r (fresh old new)) (rows_of r (fresh new old)).
Proof. intros r old new So Sn. unfold sync_texts, dtexts. rewrite removed_fresh, added_fresh by assumption. reflexivity. Qed.

Lemma view_rows_iff : forall i xs L f, In f (view_rows i xs L) <-> In f L /\ sees_in xs i (snd f) = true.
Proof. intros. unfold view_rows. apply filter_In. Qed.

Lemma vok_scoped : forall w s r v i c, vok w s -> vw_rel w = v ->
  view_rows i (mget (vw_fwd w) (VInt c)) (rows_of r s) = scoped r v i c s.
Proof.
  intros w s r v i c H <-. apply scoped_view. intros x. rewrite scope_vals_iff. apply H.
Qed.

Definition vlookup (v : rel) (vs : list view) : option view := find (fun w => String.eqb (vw_rel w) v) vs.

Lemma vlookup_spec : forall v vs w, vlookup v vs = Some w -> In w vs /\ vw_rel w = v.
Proof.
  intros v vs w H. apply find_some in H as [Hin E]. apply String.eqb_eq in E. auto.
Qed.

(** The connections of the viewer facts of [v] in [L]. *)
Definition conns_of (v : rel) (L : db) : list Z :=
  flat_map (fun f => match vfact_of v f with Some (c, _) => [c] | None => [] end) L.

Lemma conns_of_iff : forall v L c, In c (conns_of v L) <-> exists x, In (v, [VInt c; x]) L.
Proof.
  intros v L c. unfold conns_of. rewrite in_flat_map. split.
  - intros [f [Hf Hc]]. destruct (vfact_of v f) as [[c' x]|] eqn:E; [| contradiction].
    destruct Hc as [<- | []]. apply vfact_of_iff in E. subst f. exists x. exact Hf.
  - intros [x Hx]. exists (v, [VInt c; x]). split; [exact Hx |].
    simpl. rewrite String.eqb_refl. left. reflexivity.
Qed.

(** The connections that see some fact of [L] (by its column [i]). *)
Definition seers (w : view) (i : nat) (L : db) : list Z :=
  flat_map (fun f => match nth_error (snd f) i with Some x => mget (vw_rev w) x | None => [] end) L.

Lemma seers_in : forall w i L f x c, In f L -> nth_error (snd f) i = Some x -> In c (mget (vw_rev w) x) ->
  In c (seers w i L).
Proof.
  intros w i L f x c Hf Hx Hc. unfold seers. apply in_flat_map. exists f. rewrite Hx. auto.
Qed.

(** Facts routed by their column [i]: each value's facts, so that a
    connection only reads the facts of the values it sees ([route]), not
    every fact ([view_rows]): with many changes at once (every lobby's timer
    running out in the same second), each connection reads its own slice. *)
Definition rindex_step (i : nat) (m : VMap.t (list fact)) (f : fact) : VMap.t (list fact) :=
  match nth_error (snd f) i with Some x => madd x f m | None => m end.

Definition rindex (i : nat) (L : db) : VMap.t (list fact) := fold_left (rindex_step i) L (VMap.empty _).

Definition route (m : VMap.t (list fact)) (xs : list value) : db := norm (flat_map (mget m) xs).

Lemma rindex_gen : forall i L m x f,
  In f (mget (fold_left (rindex_step i) L m) x) <-> In f (mget m x) \/ (In f L /\ nth_error (snd f) i = Some x).
Proof.
  intros i L. induction L as [|g L IH]; intros m x f; simpl; [tauto |].
  rewrite IH. unfold rindex_step. destruct (nth_error (snd g) i) as [y|] eqn:E.
  - rewrite madd_in. split.
    + intros [[H | [-> ->]] | H]; [left; exact H | right; split; [left; reflexivity | exact E] | right; tauto].
    + intros [H | [[-> | H] Hx]]; [left; left; exact H | | right; tauto].
      rewrite E in Hx. injection Hx as ->. left. right. auto.
  - split.
    + intros [H | H]; [left; exact H | right; tauto].
    + intros [H | [[-> | H] Hx]]; [left; exact H | congruence | right; tauto].
Qed.

Lemma route_spec : forall i L xs, StronglySorted flt L -> route (rindex i L) xs = view_rows i xs L.
Proof.
  intros i L xs S. apply fsorted_unique; [apply norm_spec | apply sorted_filter, S |].
  intros f. unfold route. rewrite (proj1 (norm_spec _)), in_flat_map, view_rows_iff. unfold sees_in. split.
  - intros [x [Hx Hf]]. unfold rindex in Hf. rewrite rindex_gen, mget_empty in Hf.
    destruct Hf as [[] | [Hf E]]. rewrite E. split; [exact Hf | apply value_in_iff, Hx].
  - intros [Hf Hs]. destruct (nth_error (snd f) i) as [x|] eqn:E; [| discriminate].
    exists x. split; [apply value_in_iff, Hs |]. unfold rindex. rewrite rindex_gen. right. auto.
Qed.

(** A connection whose view changed: its view's diff. *)
(* With few changed connections (a player joining), each one filters the
   relation's facts directly ([view_rows]); building [rindex] for the whole
   relation, old and new, costs more than a few filters. *)
Definition full_entries (o n : cst) (wo wn : view) (r : rel) (i : nat) (ch : list Z) : list (Z * list string) :=
  match ch with
  | [] => []
  | _ :: _ =>
      let ro := cst_rows o r in
      let rn := cst_rows n r in
      if Nat.leb (length ch) 4 then
        map (fun c => (c, sync_texts r (view_rows i (mget (vw_fwd wo) (VInt c)) ro)
                                       (view_rows i (mget (vw_fwd wn) (VInt c)) rn))) ch
      else
        let mo := rindex i ro in
        let mn := rindex i rn in
        map (fun c => (c, sync_texts r (route mo (mget (vw_fwd wo) (VInt c))) (route mn (mget (vw_fwd wn) (VInt c))))) ch
  end.

(** A connection whose view did not change: the changed facts it sees. *)
Definition part_entries (wn : view) (r : rel) (i : nat) (dd da : db) (cs : list Z) : list (Z * list string) :=
  match cs with
  | [] => []
  | _ :: _ =>
      let md := rindex i dd in
      let ma := rindex i da in
      map (fun c => let xs := mget (vw_fwd wn) (VInt c) in (c, dtexts r (route md xs) (route ma xs))) cs
  end.

(** The same, by the definition of a view. *)
Definition part_entries_v (wn : view) (r : rel) (i : nat) (dd da : db) (cs : list Z) : list (Z * list string) :=
  map (fun c => let xs := mget (vw_fwd wn) (VInt c) in (c, dtexts r (view_rows i xs dd) (view_rows i xs da))) cs.

Lemma part_entries_eq : forall wn r i dd da cs, StronglySorted flt dd -> StronglySorted flt da ->
  part_entries wn r i dd da cs = part_entries_v wn r i dd da cs.
Proof.
  intros wn r i dd da cs Sd Sa. unfold part_entries, part_entries_v. destruct cs as [|c0 cs]; [reflexivity |].
  apply map_ext. intros c. rewrite !route_spec by assumption. reflexivity.
Qed.

(** One scoped relation's messages, for each connection sent any. *)
Definition scoped_entries (o n : cst) (vo vn : list view) (dels adds : db) (cs : list Z) (s : scoped_share)
    : list (Z * list string) :=
  let '(r, v, i) := s in
  match vlookup v vo, vlookup v vn with
  | Some wo, Some wn =>
      let dd := rows_of r dels in
      let da := rows_of r adds in
      let chs := zset_add (conns_of v dels ++ conns_of v adds) ZSet.empty in
      full_entries o n wo wn r i (ZSet.elements chs)
      ++ part_entries wn r i dd da (filter (fun c => negb (ZSet.mem c chs)) (zset (seers wn i (dd ++ da))))
  | _, _ => map (fun c => (c, scoped_def [s] (cst_db o) (cst_db n) c)) (zset cs)
  end.

(** Every connection's messages for a step: the open relations' messages
    (for every connection), and further messages for some connections.
    Connection [c] is sent the first, then each [ts] of the [(c, ts)] in the
    second, in order ([msgs_for]). [cs]: the connections, needed only when
    a state is not sorted (not the case for states [tick] makes). *)
Definition share_step (opens : list rel) (scs : list scoped_share) (cs : list Z) (sp : cstep)
    : list string * list (Z * list string) :=
  match cs_vs (sp_old sp), cs_vs (sp_new sp) with
  | Some vo, Some vn =>
      (flat_map (fun r => dtexts r (rows_of r (sp_dels sp)) (rows_of r (sp_adds sp))) opens,
       flat_map (scoped_entries (sp_old sp) (sp_new sp) vo vn (sp_dels sp) (sp_adds sp) cs) scs)
  | _, _ => ([], share_all opens scs (cst_db (sp_old sp)) (cst_db (sp_new sp)) (zset cs))
  end.

Definition msgs_for (c : Z) (per : list (Z * list string)) : list string :=
  flat_map snd (filter (fun e => Z.eqb (fst e) c) per).

Lemma msgs_for_app : forall c a b, msgs_for c (a ++ b) = msgs_for c a ++ msgs_for c b.
Proof. intros. unfold msgs_for. rewrite filter_app, flat_map_app. reflexivity. Qed.

Lemma msgs_for_flat_map : forall {A} c (g : A -> list (Z * list string)) l,
  msgs_for c (flat_map g l) = flat_map (fun x => msgs_for c (g x)) l.
Proof.
  intros A c g l. induction l as [|x l IH]; [reflexivity |].
  simpl. rewrite msgs_for_app, IH. reflexivity.
Qed.

Lemma msgs_for_out : forall c (g : Z -> Z * list string) L, (forall x, fst (g x) = x) -> ~ In c L ->
  msgs_for c (map g L) = [].
Proof.
  intros c g L Hg. induction L as [|a L IH]; intros Hn; [reflexivity |].
  unfold msgs_for in *. simpl. rewrite Hg. destruct (Z.eqb a c) eqn:E.
  - apply Z.eqb_eq in E. subst. exfalso. apply Hn. left. reflexivity.
  - apply IH. intros C. apply Hn. right. exact C.
Qed.

Lemma msgs_for_in : forall c (g : Z -> Z * list string) L, (forall x, fst (g x) = x) -> NoDup L -> In c L ->
  msgs_for c (map g L) = snd (g c).
Proof.
  intros c g L Hg. induction L as [|a L IH]; intros Hd Hin; [destruct Hin |].
  inversion Hd as [|a' L' Ha HdL]; subst. unfold msgs_for in *. simpl. rewrite Hg. destruct (Z.eqb a c) eqn:E.
  - apply Z.eqb_eq in E. subst a. cbn [flat_map]. fold (msgs_for c (map g L)).
    rewrite (msgs_for_out c g L Hg Ha). apply app_nil_r.
  - apply IH; [exact HdL |]. destruct Hin as [<- | H]; [rewrite Z.eqb_refl in E; discriminate | exact H].
Qed.

Lemma full_entries_eq : forall o n wo wn r i ch,
  cst_ok o -> cst_ok n -> StronglySorted flt (cst_db o) -> StronglySorted flt (cst_db n) ->
  full_entries o n wo wn r i ch =
  map (fun c => (c, sync_texts r (view_rows i (mget (vw_fwd wo) (VInt c)) (cst_rows o r))
                                 (view_rows i (mget (vw_fwd wn) (VInt c)) (cst_rows n r)))) ch.
Proof.
  intros o n wo wn r i ch Ho Hn So Sn. destruct ch as [|c0 ch]; [reflexivity |]. unfold full_entries. cbv zeta.
  destruct (Nat.leb (length (c0 :: ch)) 4); [reflexivity |].
  apply map_ext. intros c. rewrite !route_spec; [reflexivity | |];
    rewrite cst_rows_spec by assumption; apply sorted_filter; assumption.
Qed.

Lemma scoped_entries_ok : forall o n vo vn cs s c,
  cst_ok o -> cst_ok n -> cs_vs o = Some vo -> cs_vs n = Some vn -> In c cs ->
  msgs_for c (scoped_entries o n vo vn (fresh (cst_db o) (cst_db n)) (fresh (cst_db n) (cst_db o)) cs s)
  = scoped_def [s] (cst_db o) (cst_db n) c.
Proof.
  intros o n vo vn cs [[r v] i] c Ho Hn Eo En Hc.
  pose proof Ho as Ho'. pose proof Hn as Hn'.
  destruct Ho as [Io Ho]. rewrite Eo in Ho. destruct Ho as [So Vo].
  destruct Hn as [In' Hn]. rewrite En in Hn. destruct Hn as [Sn Vn].
  unfold scoped_entries.
  destruct (vlookup v vo) as [wo|] eqn:Lo; [destruct (vlookup v vn) as [wn|] eqn:Ln |];
    try (rewrite msgs_for_in; [reflexivity | intros; reflexivity | apply zset_nd | apply zset_in, Hc]).
  apply vlookup_spec in Lo as [Iwo Rwo]. apply vlookup_spec in Ln as [Iwn Rwn].
  pose proof (Vo wo Iwo) as Wo. pose proof (Vn wn Iwn) as Wn.
  set (old := cst_db o) in *. set (new := cst_db n) in *.
  set (chs := zset_add (conns_of v (fresh old new) ++ conns_of v (fresh new old)) ZSet.empty).
  unfold scoped_def. cbn [flat_map]. rewrite app_nil_r.
  rewrite msgs_for_app, full_entries_eq by assumption.
  rewrite part_entries_eq by (apply rows_fresh_sorted; assumption).
  rewrite !cst_rows_spec by assumption. fold old new.
  destruct (in_dec Z.eq_dec c (ZSet.elements chs)) as [Hch|Hch].
  - (* its view changed: the diff of its whole view *)
    rewrite msgs_for_in by first [intros; reflexivity | apply zset_nodup | exact Hch].
    unfold part_entries_v. rewrite msgs_for_out.
    + rewrite app_nil_r. cbn [snd].
      rewrite (vok_scoped wo old r v i c Wo Rwo), (vok_scoped wn new r v i c Wn Rwn). reflexivity.
    + intros; reflexivity.
    + rewrite filter_In. intros [_ C]. apply negb_true_iff in C.
      apply zset_elements, ZSet.mem_spec in Hch. congruence.
  - (* its view did not change: the changed facts it sees *)
    rewrite msgs_for_out by first [intros; reflexivity | exact Hch]. cbn [app].
    assert (Hsame : forall x, In (v, [VInt c; x]) old <-> In (v, [VInt c; x]) new).
    { intros x. assert (Nx : ~ In (v, [VInt c; x]) (fresh old new) /\ ~ In (v, [VInt c; x]) (fresh new old)).
      { split; intros C; apply Hch, zset_elements, zset_add_spec; right; apply in_or_app;
          [left | right]; apply conns_of_iff; exists x; exact C. }
      rewrite !fresh_iff in Nx by assumption.
      destruct (in_dec fact_eq_dec (v, [VInt c; x]) old); destruct (in_dec fact_eq_dec (v, [VInt c; x]) new); tauto. }
    set (xn := mget (vw_fwd wn) (VInt c)).
    assert (Hxo : forall x, In x xn <-> In x (scope_vals v c old)).
    { intros x. rewrite scope_vals_iff, Hsame. unfold xn. rewrite <- Rwn. apply Wn. }
    assert (A : scoped r v i c old = view_rows i xn (rows_of r old)) by (symmetry; apply scoped_view, Hxo).
    assert (B : scoped r v i c new = view_rows i xn (rows_of r new)) by (symmetry; apply vok_scoped; assumption).
    assert (P : sync_texts r (scoped r v i c old) (scoped r v i c new)
                = dtexts r (view_rows i xn (rows_of r (fresh old new))) (view_rows i xn (rows_of r (fresh new old)))).
    { rewrite A, B. unfold sync_texts, dtexts. f_equal; f_equal.
      - apply fsorted_unique; [apply removed_sorted, sorted_filter, sorted_filter, So
                              | apply sorted_filter, rows_fresh_sorted, So |].
        intros f. rewrite removed_iff, !view_rows_iff, !rows_of_iff, fresh_iff by assumption. tauto.
      - apply fsorted_unique; [apply added_sorted, sorted_filter, sorted_filter, Sn
                              | apply sorted_filter, rows_fresh_sorted, Sn |].
        intros f. rewrite added_iff, !view_rows_iff, !rows_of_iff, fresh_iff by assumption. tauto. }
    rewrite P.
    set (L := filter (fun c0 => negb (ZSet.mem c0 chs)) (zset (seers wn i (rows_of r (fresh old new) ++ rows_of r (fresh new old))))).
    destruct (in_dec Z.eq_dec c L) as [HL|HL].
    + unfold part_entries_v. rewrite msgs_for_in; [reflexivity | intros; reflexivity | apply NoDup_filter, zset_nd | exact HL].
    + unfold part_entries_v. rewrite msgs_for_out by first [intros; reflexivity | exact HL].
      assert (E : forall dd, (forall f, In f dd -> In f (rows_of r (fresh old new) ++ rows_of r (fresh new old))) ->
                             view_rows i xn dd = []).
      { intros dd Hdd. destruct (view_rows i xn dd) as [|f rest] eqn:Ev; [reflexivity |]. exfalso.
        assert (Hf : In f (view_rows i xn dd)) by (rewrite Ev; left; reflexivity).
        apply view_rows_iff in Hf as [Hf Hs]. unfold sees_in in Hs.
        destruct (nth_error (snd f) i) as [x|] eqn:Ex; [| discriminate].
        apply value_in_iff in Hs. unfold xn in Hs.
        apply HL. unfold L. apply filter_In. split.
        - apply zset_in. eapply seers_in; [apply Hdd, Hf | exact Ex |].
          apply (proj2 (Wn c x)). rewrite Rwn. apply (proj1 (Wn c x)) in Hs. rewrite Rwn in Hs. exact Hs.
        - apply negb_true_iff. destruct (ZSet.mem c chs) eqn:M; [| reflexivity].
          exfalso. apply Hch, zset_elements, ZSet.mem_spec, M. }
      unfold dtexts. rewrite (E (rows_of r (fresh old new))), (E (rows_of r (fresh new old))); [reflexivity | |];
        intros f Hf; apply in_or_app; auto.
Qed.

Theorem share_step_correct : forall opens scs cs sp c, step_ok sp -> In c cs ->
  share_def opens scs (cst_db (sp_old sp)) (cst_db (sp_new sp)) c
  = fst (share_step opens scs cs sp) ++ msgs_for c (snd (share_step opens scs cs sp)).
Proof.
  intros opens scs cs sp c [Ho [Hn [Ha [Hd _]]]] Hc. unfold share_step.
  destruct (cs_vs (sp_old sp)) as [vo|] eqn:Eo; [destruct (cs_vs (sp_new sp)) as [vn|] eqn:En |].
  - cbn [fst snd]. unfold share_def. f_equal.
    + pose proof Ho as Ho'. pose proof Hn as Hn'.
      destruct Ho' as [_ Ho']. rewrite Eo in Ho'. destruct Hn' as [_ Hn']. rewrite En in Hn'.
      unfold open_texts. apply flat_map_ext. intros r. rewrite Ha, Hd. apply sync_delta; tauto.
    + rewrite msgs_for_flat_map. unfold scoped_def. apply flat_map_ext. intros s.
      rewrite Ha, Hd, scoped_entries_ok by assumption. unfold scoped_def. cbn [flat_map]. symmetry. apply app_nil_r.
  - cbn [fst snd app]. rewrite share_all_correct.
    rewrite msgs_for_in; [reflexivity | intros; reflexivity | apply zset_nd | apply zset_in, Hc].
  - cbn [fst snd app]. rewrite share_all_correct.
    rewrite msgs_for_in; [reflexivity | intros; reflexivity | apply zset_nd | apply zset_in, Hc].
Qed.

(** ** A connection's first copy of a shared relation *)

(** [sc]: the viewer and column of a scoped relation. *)
Definition snap_step (c : cst) (r : rel) (sc : option (rel * nat)) (conn : Z) : list string :=
  match sc with
  | None => snapshot_texts r (cst_rows c r)
  | Some (v, i) =>
      match option_map (vlookup v) (cs_vs c) with
      | Some (Some w) => snapshot_texts r (view_rows i (mget (vw_fwd w) (VInt conn)) (cst_rows c r))
      | _ => snapshot_texts r (scoped r v i conn (cst_db c))
      end
  end.

Lemma rows_of_idem : forall r d, rows_of r (rows_of r d) = rows_of r d.
Proof.
  intros r d. unfold rows_of. induction d as [|[r' vs] d IH]; [reflexivity |]. cbn [filter fst].
  destruct (String.eqb r' r) eqn:E; cbn [filter fst]; [rewrite E; f_equal; exact IH | exact IH].
Qed.

Theorem snap_step_correct : forall c r sc conn, cst_ok c ->
  snap_step c r sc conn
  = snapshot_texts r (match sc with None => cst_db c | Some (v, i) => scoped r v i conn (cst_db c) end).
Proof.
  intros c r sc conn Hc. unfold snap_step. destruct sc as [[v i]|].
  - destruct (cs_vs c) as [vs|] eqn:E; [| reflexivity]. cbn [option_map].
    destruct (vlookup v vs) as [w|] eqn:L; [| reflexivity].
    apply vlookup_spec in L as [Iw Rw]. pose proof Hc as Hc'. destruct Hc' as [Hi Hv]. rewrite E in Hv.
    rewrite cst_rows_spec by exact Hc.
    rewrite (vok_scoped w (cst_db c) r v i conn (proj2 Hv w Iw) Rw). reflexivity.
  - rewrite cst_rows_spec by exact Hc. unfold snapshot_texts. rewrite rows_of_idem. reflexivity.
Qed.
