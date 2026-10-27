(** * Every connection's messages after a tick, computed once for all

    After each committed tick the server sends every synced WebSocket
    connection the changes of the shared relations it sees ([Replica.v]):
    each open relation whole, each scoped relation restricted to the
    connection's view. [share_def] is that definition, connection by
    connection; it reads the whole state per connection and relation, which
    is quadratic when every connection has its own slice.

    [share_all] computes the same messages for every connection with work
    shared between them: each scoped relation diffed once ([rel_prep]), each
    scope relation's facts read once, each connection's scope values found
    once per scope relation it needs ([conn_scope]), and the diff routed to
    it ([conn_sync]). A scoped relation whose diff is empty while its scope
    relation's facts are unchanged sends nothing to anyone and is skipped.
    [conn_sync_correct] holds on sorted states only, so on states that
    [sorted_b] does not accept the definition is used as is.

    [share_all_correct]: for all inputs, sorted or not, [share_all] gives
    each connection exactly [share_def]'s messages, in the same order. *)

From Stdlib Require Import ZArith String List Bool.
From OC Require Import Types Rules Safety Replica Parallel.
Import ListNotations.
Open Scope list_scope.

(** A scoped share: the relation, its scope relation, and the column the
    scope relation's values select on. *)
Definition scoped_share : Type := rel * rel * nat.

Definition open_texts (opens : list rel) (old new : db) : list string :=
  flat_map (fun r => sync_texts r old new) opens.

Definition scoped_def (scs : list scoped_share) (old new : db) (c : Z) : list string :=
  flat_map (fun s => let '(r, v, i) := s in sync_texts r (scoped r v i c old) (scoped r v i c new)) scs.

(** The definition: what connection [c] is sent, the open relations first,
    then the scoped ones, each in the given order. *)
Definition share_def (opens : list rel) (scs : list scoped_share) (old new : db) (c : Z) : list string :=
  open_texts opens old new ++ scoped_def scs old new c.

(** ** The computation *)

Fixpoint opt_map {A B} (f : A -> option B) (l : list A) : list B :=
  match l with
  | [] => []
  | x :: l' => match f x with Some y => y :: opt_map f l' | None => opt_map f l' end
  end.

Definition lookup {A} (k : rel) (l : list (rel * A)) : option A :=
  match find (fun p => String.eqb (fst p) k) l with
  | Some (_, x) => Some x
  | None => None
  end.

(** Once per tick and scope relation [v]: its facts before and after, and
    whether they are the same. *)
Definition view_info (old new : db) (v : rel) : rel * (db * db * bool) :=
  let vo := rows_of v old in
  let vn := rows_of v new in
  (v, (vo, vn, db_eqb vo vn)).

(** Once per tick and scoped relation: its diff, or nothing when no
    connection can be sent anything. *)
Definition share_prep (vrows : list (rel * (db * db * bool))) (old new : db) (s : scoped_share)
    : option (rel * rel * nat * (db * db * db * db)) :=
  let '(r, v, i) := s in
  let prep := rel_prep r old new in
  match prep with
  | (_, _, [], []) =>
      match lookup v vrows with
      | Some (_, _, true) => None
      | _ => Some (r, v, i, prep)
      end
  | _ => Some (r, v, i, prep)
  end.

Definition prep_view (p : rel * rel * nat * (db * db * db * db)) : rel :=
  let '(_, v, _, _) := p in v.

(** Per connection: its scope values for each scope relation some diff
    needs, then each diff routed to it. The second branch of the [lookup]
    is never taken (every needed scope relation is in [used]); it keeps the
    result right without that argument. *)
Definition conn_texts (old new : db) (used : list (rel * (db * db * bool)))
    (preps : list (rel * rel * nat * (db * db * db * db))) (c : Z) : list string :=
  let scopes := map (fun e => let '(v, (vo, vn, _)) := e in (v, conn_scope v c vo vn)) used in
  flat_map (fun p => let '(r, v, i, prep) := p in
              match lookup v scopes with
              | Some sc => conn_sync r i sc prep
              | None => conn_sync r i (conn_scope v c (rows_of v old) (rows_of v new)) prep
              end) preps.

(** The shared computation, on sorted states, for at least one scoped
    relation; [texts] are the open relations' messages, the same for all. *)
Definition share_fast (scs : list scoped_share) (old new : db) (texts : list string) (cs : list Z)
    : list (Z * list string) :=
  let views := nodup string_dec (map (fun s => let '(_, v, _) := s in v) scs) in
  let vrows := map (view_info old new) views in
  let preps := opt_map (share_prep vrows old new) scs in
  match preps with
  | [] => map (fun c => (c, texts)) cs
  | _ =>
      let used := filter (fun e => existsb (fun p => String.eqb (prep_view p) (fst e)) preps) vrows in
      map (fun c => (c, texts ++ conn_texts old new used preps c)) cs
  end.

Definition share_all (opens : list rel) (scs : list scoped_share) (old new : db) (cs : list Z)
    : list (Z * list string) :=
  let texts := open_texts opens old new in
  match scs with
  | [] => map (fun c => (c, texts)) cs
  | _ =>
      if sorted_b old && sorted_b new then share_fast scs old new texts cs
      else map (fun c => (c, texts ++ scoped_def scs old new c)) cs
  end.

(** ** Correctness *)

Lemma lookup_in : forall {A} k (l : list (rel * A)) x, lookup k l = Some x -> In (k, x) l.
Proof.
  intros A k l x H. unfold lookup in H.
  destruct (find (fun p => String.eqb (fst p) k) l) as [[k' y]|] eqn:E; [| discriminate].
  inversion H; subst y. apply find_some in E as [Hin Hk]. simpl in Hk.
  apply String.eqb_eq in Hk. subst k'. exact Hin.
Qed.

Lemma flat_map_opt_map : forall {A B C} (f : A -> option B) (g : B -> list C) (h : A -> list C) l,
  (forall x, match f x with Some y => g y = h x | None => h x = [] end) ->
  flat_map g (opt_map f l) = flat_map h l.
Proof.
  intros A B C f g h l H. induction l as [|x l IH]; [reflexivity |].
  simpl. specialize (H x). destruct (f x) as [y|]; simpl.
  - rewrite H, IH. reflexivity.
  - rewrite H, IH. reflexivity.
Qed.

Lemma same_vals_refl : forall xs, same_vals xs xs = true.
Proof.
  intros xs. unfold same_vals. rewrite andb_diag. apply forallb_forall.
  intros x Hx. apply value_in_iff, Hx.
Qed.

(** What a scoped relation sends a connection, from the shared work. *)
Definition direct (old new : db) (c : Z) (p : rel * rel * nat * (db * db * db * db)) : list string :=
  let '(r, v, i, prep) := p in conn_sync r i (conn_scope v c (rows_of v old) (rows_of v new)) prep.

Lemma conn_texts_direct : forall old new used preps c,
  (forall e, In e used -> e = view_info old new (fst e)) ->
  conn_texts old new used preps c = flat_map (direct old new c) preps.
Proof.
  intros old new used preps c Hu. unfold conn_texts. apply flat_map_ext.
  intros [[[r v] i] prep]. simpl.
  destruct (lookup v _) as [sc|] eqn:E; [| reflexivity].
  apply lookup_in, in_map_iff in E as [[v' [[vo vn] b]] [Ee He]].
  pose proof (Hu _ He) as Hv. unfold view_info in Hv. simpl in Hv. inversion Hv; subst.
  inversion Ee; subst. reflexivity.
Qed.

Lemma share_prep_direct : forall old new c vrows scs,
  sorted_b old = true -> sorted_b new = true ->
  (forall e, In e vrows -> e = view_info old new (fst e)) ->
  flat_map (direct old new c) (opt_map (share_prep vrows old new) scs) = scoped_def scs old new c.
Proof.
  intros old new c vrows scs So Sn Hv. unfold scoped_def. apply flat_map_opt_map.
  intros [[r v] i].
  assert (Hd : direct old new c (r, v, i, rel_prep r old new)
               = sync_texts r (scoped r v i c old) (scoped r v i c new))
    by (apply conn_sync_correct; assumption).
  unfold share_prep. cbv beta iota zeta.
  destruct (rel_prep r old new) as [[[ro rn] rem] add] eqn:E.
  destruct rem as [|f rem]; [destruct add as [|g add] |]; try exact Hd.
  destruct (lookup v vrows) as [[[vo vn] [|]]|] eqn:L; try exact Hd.
  apply lookup_in, Hv in L. unfold view_info in L. simpl in L. inversion L as [[Ho Hn Hb]].
  symmetry in Hb. apply db_eqb_eq in Hb.
  rewrite <- Hd. simpl. rewrite Hb. unfold conn_scope. rewrite same_vals_refl. reflexivity.
Qed.

Lemma share_fast_ok : forall scs old new texts cs,
  sorted_b old = true -> sorted_b new = true ->
  share_fast scs old new texts cs = map (fun c => (c, texts ++ scoped_def scs old new c)) cs.
Proof.
  intros scs old new texts cs So Sn. unfold share_fast. cbv zeta.
  remember (map (view_info old new) (nodup string_dec (map (fun s => let '(_, v, _) := s in v) scs))) as vrows eqn:Ev.
  assert (Hv : forall e, In e vrows -> e = view_info old new (fst e)).
  { intros e He. rewrite Ev in He. apply in_map_iff in He as [v [<- _]]. reflexivity. }
  pose proof (fun c => share_prep_direct old new c vrows scs So Sn Hv) as Hp.
  remember (opt_map (share_prep vrows old new) scs) as preps eqn:Ep.
  destruct preps as [|p ps]; apply map_ext; intros c.
  - rewrite <- (Hp c). simpl. rewrite app_nil_r. reflexivity.
  - rewrite conn_texts_direct, Hp; [reflexivity |].
    intros e He. apply filter_In in He. apply Hv. tauto.
Qed.

(** The shared computation gives every connection exactly the messages of
    the definition, in the same order, whatever the states. *)
Theorem share_all_correct : forall opens scs old new cs,
  share_all opens scs old new cs = map (fun c => (c, share_def opens scs old new c)) cs.
Proof.
  intros opens scs old new cs. unfold share_all, share_def. cbv zeta.
  destruct scs as [|s scs]; cbv beta iota.
  - apply map_ext. intros c. unfold scoped_def. simpl. rewrite app_nil_r. reflexivity.
  - destruct (sorted_b old) eqn:So, (sorted_b new) eqn:Sn; simpl andb; cbv beta iota;
      try reflexivity.
    apply share_fast_ok; assumption.
Qed.
