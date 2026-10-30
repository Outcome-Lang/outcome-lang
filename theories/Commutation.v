(** * Disjoint local ticks commute on state.

    Locality alone does not say what a tick writes: a local rule may update
    every partition on every tick, even without inputs. The frame hypotheses
    below say that each tick preserves globals and all partitions outside
    its write set, both before and after the other tick. A distributed
    scheduler must establish those hypotheses, not just [tick_local].

    This is state commutation. It does not reorder the externally observed
    output log or assert that network messages are delivered exactly once. *)
From Stdlib Require Import List.
From OC Require Import Types Rules Safety Termination Partition.

Definition writes_only (sp : pspec) (W : value -> bool) (s s' : db) : Prop :=
  forall f, (match part_of sp f with Some q => W q = false | None => True end) ->
    (In f s' <-> In f s).

Lemma disjoint_frame : forall sp A B s s',
  (forall q, A q = true -> B q = false) ->
  writes_only sp B s s' ->
  forall f, kept sp (fun q => A q = true) f -> (In f s <-> In f s').
Proof.
  intros sp A B s s' HD HW f HK. symmetry. apply HW.
  unfold kept in HK. destruct (part_of sp f); auto.
Qed.

Theorem local_ticks_commute : forall sp A B fuel p ia ib s sa sb sab sba oa ob oab oba,
  wf_prog p = true ->
  tick_local sp p ia = true -> tick_local sp p ib = true ->
  state_only (decls p) s -> state_only (decls p) sa -> state_only (decls p) sb ->
  (forall q, A q = true -> B q = false) ->
  tick fuel p s ia = Some (sa, oa) ->
  tick fuel p s ib = Some (sb, ob) ->
  tick fuel p sa ib = Some (sab, oab) ->
  tick fuel p sb ia = Some (sba, oba) ->
  writes_only sp A s sa -> writes_only sp B s sb ->
  writes_only sp B sa sab -> writes_only sp A sb sba ->
  sab = sba.
Proof.
  intros sp A B fuel p ia ib s sa sb sab sba oa ob oab oba
    WF LA LB HS HA HB HD TA TB TAB TBA FA FB FAB FBA.
  assert (HDA : forall q, B q = true -> A q = false).
  { intros q Hb. destruct (A q) eqn:Qa; [rewrite (HD q Qa) in Hb; discriminate|reflexivity]. }
  destruct (tick_part sp (fun q => A q = true) fuel p ia s sb sa oa sba oba WF LA HS HB
    (disjoint_frame sp A B s sb HD FB) TA TBA) as [PA _].
  destruct (tick_part sp (fun q => B q = true) fuel p ib s sa sb ob sab oab WF LB HS HA
    (disjoint_frame sp B A s sa HDA FA) TB TAB) as [PB _].
  apply fsorted_unique.
  - eapply tick_state_sorted; exact TAB.
  - eapply tick_state_sorted; exact TBA.
  - intros f.
    destruct (part_of sp f) as [q|] eqn:Q.
    + destruct (A q) eqn:AQ.
      * assert (KB : B q = false) by (apply HD; exact AQ).
        rewrite (FAB f ltac:(rewrite Q; exact KB)).
        apply PA. unfold kept. rewrite Q. exact AQ.
      * destruct (B q) eqn:BQ.
        -- rewrite (FBA f ltac:(rewrite Q; exact AQ)).
           symmetry. apply PB. unfold kept. rewrite Q. exact BQ.
        -- rewrite (FAB f ltac:(rewrite Q; exact BQ)),
             (FBA f ltac:(rewrite Q; exact AQ)),
             (FA f ltac:(rewrite Q; exact AQ)),
             (FB f ltac:(rewrite Q; exact BQ)). reflexivity.
    + rewrite (FAB f ltac:(rewrite Q; exact I)),
        (FBA f ltac:(rewrite Q; exact I)),
        (FA f ltac:(rewrite Q; exact I)),
        (FB f ltac:(rewrite Q; exact I)). reflexivity.
Qed.
