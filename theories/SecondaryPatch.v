(** * Secondary indexes kept across sparse writes

    A write used to drop the secondary index of the relation it changed; a
    relation written between reads never kept one long enough to repay
    building it. Here a retained table follows the write instead: each
    deleted or added row edits the one bucket of its indexed value, and the
    table's row list becomes the relation's old list with the tick's delta
    applied ([apply_rows]: it walks the list only up to the last changed
    row and shares the rest). That list then replaces the relation's list
    in the carried map, so the next read finds the table's rows physically.

    Nothing here is assumed of the cache: a table carries the proof of its
    buckets and whether its rows are sorted, and [spatch_entry] checks that
    the table is of the relation's rows before the tick. What the carried
    state needs is only that the replaced list has the relation's facts
    ([spatch_ok], from the tick's [SparseIndex.map_delta]), sorted. *)
From Stdlib Require Import List String Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan ReadPlan IvmTick IdMap SecondaryIndex SparseIndex.
Import ListNotations.
Open Scope list_scope.

(** ** Rows, one change at a time *)

Definition rows_del (f : fact) (X : db) : db := fresh X [f].
Definition rows_add (f : fact) (X : db) : db := fst (merge [f] X).

Local Lemma sorted1 : forall f : fact, StronglySorted flt [f].
Proof. intros f. repeat constructor. Qed.

Lemma rows_del_sorted : forall f X, StronglySorted flt X -> StronglySorted flt (rows_del f X).
Proof. intros f X S. apply fresh_sorted, S. Qed.

Lemma rows_add_sorted : forall f X, StronglySorted flt X -> StronglySorted flt (rows_add f X).
Proof. intros f X S. apply merge_sorted; [apply sorted1 | exact S]. Qed.

Lemma rows_del_in : forall f X g, StronglySorted flt X -> (In g (rows_del f X) <-> In g X /\ g <> f).
Proof.
  intros f X g S. unfold rows_del. rewrite (fresh_iff X [f] g S (sorted1 f)). cbn [In]. split.
  - intros [I N]. split; [exact I |]. intros E. apply N. left. symmetry. exact E.
  - intros [I N]. split; [exact I |]. intros [E | []]. apply N. symmetry. exact E.
Qed.

Lemma rows_add_in : forall f X g, In g (rows_add f X) <-> g = f \/ In g X.
Proof.
  intros f X g. unfold rows_add. rewrite (proj1 (merge_spec [f] X)). cbn [In]. split.
  - intros [[E | []] | I]; [left; symmetry; exact E | right; exact I].
  - intros [E | I]; [left; left; symmetry; exact E | right; exact I].
Qed.

Lemma filter_del : forall (q : fact -> bool) f X, StronglySorted flt X ->
  filter q (rows_del f X) = rows_del f (filter q X).
Proof.
  intros q f X S. apply fsorted_unique; [apply sorted_filter, rows_del_sorted, S | apply rows_del_sorted, sorted_filter, S |].
  intros g. rewrite filter_In, (rows_del_in f X g S), (rows_del_in f _ g (sorted_filter q X S)), filter_In. tauto.
Qed.

Lemma filter_del_out : forall (q : fact -> bool) f X, StronglySorted flt X -> q f = false ->
  filter q (rows_del f X) = filter q X.
Proof.
  intros q f X S Q. apply fsorted_unique; [apply sorted_filter, rows_del_sorted, S | apply sorted_filter, S |].
  intros g. rewrite !filter_In, (rows_del_in f X g S). split; [tauto |].
  intros [I P]. split; [split; [exact I |] | exact P]. intros E. subst g. rewrite Q in P. discriminate.
Qed.

Lemma filter_add : forall (q : fact -> bool) f X, StronglySorted flt X -> q f = true ->
  filter q (rows_add f X) = rows_add f (filter q X).
Proof.
  intros q f X S Q. apply fsorted_unique; [apply sorted_filter, rows_add_sorted, S | apply rows_add_sorted, sorted_filter, S |].
  intros g. rewrite filter_In, !rows_add_in, filter_In. split.
  - intros [[E | I] P]; [left; exact E | right; split; assumption].
  - intros [E | [I P]]; [subst g; split; [left; reflexivity | exact Q] | split; [right; exact I | exact P]].
Qed.

Lemma filter_add_out : forall (q : fact -> bool) f X, StronglySorted flt X -> q f = false ->
  filter q (rows_add f X) = filter q X.
Proof.
  intros q f X S Q. apply fsorted_unique; [apply sorted_filter, rows_add_sorted, S | apply sorted_filter, S |].
  intros g. rewrite !filter_In, rows_add_in. split.
  - intros [[E | I] P]; [subst g; rewrite Q in P; discriminate | split; assumption].
  - intros [I P]. split; [right; exact I | exact P].
Qed.

(** How a change moves the length, read off the one bucket it touches. *)
Lemma split_length : forall (q : fact -> bool) (X : db),
  List.length (filter q X) + List.length (filter (fun f => negb (q f)) X) = List.length X.
Proof.
  intros q. induction X as [|x X IH]; [reflexivity |]. cbn [filter]. destruct (q x); cbn [negb List.length]; lia.
Qed.

Lemma change_length : forall (q : fact -> bool) (X X' : db),
  filter (fun f => negb (q f)) X' = filter (fun f => negb (q f)) X ->
  List.length X' + List.length (filter q X) = List.length X + List.length (filter q X').
Proof.
  intros q X X' E. pose proof (split_length q X). pose proof (split_length q X'). rewrite E in *. lia.
Qed.

(** ** Buckets, one change at a time *)

Definition bvalid (column : nat) (B : secondary_map) (X : db) : Prop :=
  forall v, secondary_get B v = filter (fun f => guard_lookup column v (snd f)) X.

Definition bucket_set (v : value) (b : db) (B : secondary_map) : secondary_map :=
  match b with [] => VMap.remove v B | _ => VMap.add v b B end.

Lemma bucket_set_same : forall v b B, secondary_get (bucket_set v b B) v = b.
Proof.
  intros v b B. unfold bucket_set, secondary_get. destruct b as [|x b].
  - rewrite VMapF.remove_eq_o by reflexivity. reflexivity.
  - rewrite VMapF.add_eq_o by reflexivity. reflexivity.
Qed.

Lemma bucket_set_other : forall v b B w, w <> v -> secondary_get (bucket_set v b B) w = secondary_get B w.
Proof.
  intros v b B w N. unfold bucket_set, secondary_get. destruct b as [|x b].
  - rewrite VMapF.remove_neq_o; [reflexivity |]. intros E. apply N. symmetry. exact E.
  - rewrite VMapF.add_neq_o; [reflexivity |]. intros E. apply N. symmetry. exact E.
Qed.

Lemma guard_at : forall column (f : fact) v w, nth_error (snd f) column = Some v ->
  guard_lookup column w (snd f) = value_eqb w v.
Proof. intros column f v w E. rewrite guard_lookup_eq, E. reflexivity. Qed.

Local Lemma value_eqb_same : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Local Lemma value_eqb_diff : forall w v, w <> v -> value_eqb w v = false.
Proof. intros w v N. unfold value_eqb. destruct (value_eq_dec w v); congruence. Qed.

(** One row leaves or joins: the buckets and the row count after it. A row
    without the indexed column cannot be placed: [None]. *)
Definition patch_step (add : bool) (column : nat) (st : secondary_map * nat) (f : fact)
  : option (secondary_map * nat) :=
  match nth_error (snd f) column with
  | Some v =>
      let b := secondary_get (fst st) v in
      let b' := if add then rows_add f b else rows_del f b in
      Some (bucket_set v b' (fst st), snd st + List.length b' - List.length b)
  | None => None
  end.

Definition rows_step (add : bool) (X : db) (f : fact) : db := if add then rows_add f X else rows_del f X.

Lemma rows_step_sorted : forall add X f, StronglySorted flt X -> StronglySorted flt (rows_step add X f).
Proof. intros [|] X f S; [apply rows_add_sorted, S | apply rows_del_sorted, S]. Qed.

Lemma patch_step_ok : forall add column st f st' X,
  bvalid column (fst st) X -> StronglySorted flt X ->
  patch_step add column st f = Some st' ->
  bvalid column (fst st') (rows_step add X f) /\
  (snd st = List.length X -> snd st' = List.length (rows_step add X f)).
Proof.
  intros add column [B size] f st' X V S E. unfold patch_step in E. cbn [fst snd] in *.
  destruct (nth_error (snd f) column) as [v|] eqn:Ev; [| discriminate]. injection E as <-. cbn [fst snd].
  set (q := fun w (g : fact) => guard_lookup column w (snd g)).
  assert (Qv : q v f = true) by (unfold q; rewrite (guard_at column f v v Ev); apply value_eqb_same).
  assert (Qw : forall w, w <> v -> q w f = false)
    by (intros w N; unfold q; rewrite (guard_at column f v w Ev); apply value_eqb_diff, N).
  assert (Hb : (if add then rows_add f (secondary_get B v) else rows_del f (secondary_get B v)) =
               filter (q v) (rows_step add X f)).
  { rewrite (V v). fold (q v). destruct add; cbn [rows_step]; symmetry;
      [apply filter_add; assumption | apply filter_del; assumption]. }
  split.
  - intros w. destruct (value_eq_dec w v) as [-> | N].
    + rewrite bucket_set_same. exact Hb.
    + rewrite (bucket_set_other v _ B w N), (V w). fold (q w). symmetry.
      destruct add; cbn [rows_step]; [apply filter_add_out | apply filter_del_out]; first [exact S | exact (Qw w N)].
  - intros Z. rewrite Hb, (V v), Z. fold (q v).
    assert (L : List.length (rows_step add X f) + List.length (filter (q v) X) =
                List.length X + List.length (filter (q v) (rows_step add X f))).
    { apply change_length. destruct add; cbn [rows_step]; [apply filter_add_out | apply filter_del_out];
        try exact S; rewrite Qv; reflexivity. }
    unfold q in L |- *. cbv beta in L |- *.
    match goal with |- _ + _ - ?c = _ =>
      replace c with (List.length (filter (fun g : fact => guard_lookup column v (snd g)) X)) by reflexivity end.
    lia.
Qed.

Fixpoint patch_steps (add : bool) (column : nat) (fs : db) (st : secondary_map * nat)
  : option (secondary_map * nat) :=
  match fs with
  | [] => Some st
  | f :: rest =>
      match patch_step add column st f with
      | Some st' => patch_steps add column rest st'
      | None => None
      end
  end.

Lemma rows_steps_sorted : forall add fs X, StronglySorted flt X -> StronglySorted flt (fold_left (rows_step add) fs X).
Proof.
  intros add. induction fs as [|f fs IH]; intros X S; [exact S |]. cbn [fold_left]. apply IH, rows_step_sorted, S.
Qed.

Lemma patch_steps_ok : forall add column fs st st' X,
  bvalid column (fst st) X -> StronglySorted flt X ->
  patch_steps add column fs st = Some st' ->
  bvalid column (fst st') (fold_left (rows_step add) fs X) /\
  (snd st = List.length X -> snd st' = List.length (fold_left (rows_step add) fs X)).
Proof.
  intros add column. induction fs as [|f fs IH]; intros st st' X V S E.
  - injection E as <-. split; auto.
  - cbn [patch_steps] in E. destruct (patch_step add column st f) as [st1|] eqn:E1; [| discriminate].
    destruct (patch_step_ok add column st f st1 X V S E1) as [V1 Z1]. cbn [fold_left].
    destruct (IH st1 st' _ V1 (rows_step_sorted add X f S) E) as [V2 Z2]. split; auto.
Qed.

Lemma rows_dels_in : forall fs X g, StronglySorted flt X ->
  (In g (fold_left (rows_step false) fs X) <-> In g X /\ ~ In g fs).
Proof.
  induction fs as [|f fs IH]; intros X g S; cbn [fold_left In]; [tauto |].
  rewrite (IH _ g (rows_step_sorted false X f S)). cbn [rows_step]. rewrite (rows_del_in f X g S). split.
  - intros [[I N] N2]. split; [exact I |]. intros [E | I2]; [apply N; symmetry; exact E | exact (N2 I2)].
  - intros [I N]. split; [split; [exact I |] |]; intros E; apply N; [left; symmetry; exact E | right; exact E].
Qed.

Lemma rows_adds_in : forall fs X g, In g (fold_left (rows_step true) fs X) <-> In g fs \/ In g X.
Proof.
  induction fs as [|f fs IH]; intros X g; cbn [fold_left In]; [tauto |].
  rewrite IH. cbn [rows_step]. rewrite rows_add_in. split.
  - intros [I | [E | I]]; [left; right; exact I | left; left; symmetry; exact E | right; exact I].
  - intros [[E | I] | I]; [right; left; symmetry; exact E | left; exact I | right; right; exact I].
Qed.

(** ** The whole delta *)

(** The rows after a tick's delta (as [IncrState.apply_delta]). *)
Definition apply_rows (X adds dels : db) : db := fst (merge adds (fresh X dels)).

Lemma apply_rows_sorted : forall X adds dels, StronglySorted flt X -> StronglySorted flt adds ->
  StronglySorted flt (apply_rows X adds dels).
Proof. intros X adds dels SX Sa. apply merge_sorted; [exact Sa | apply fresh_sorted, SX]. Qed.

Lemma apply_rows_in : forall X adds dels g, StronglySorted flt X -> StronglySorted flt dels ->
  (In g (apply_rows X adds dels) <-> In g adds \/ (In g X /\ ~ In g dels)).
Proof.
  intros X adds dels g SX Sd. unfold apply_rows.
  rewrite (proj1 (merge_spec adds (fresh X dels))), (fresh_iff X dels g SX Sd). reflexivity.
Qed.

Lemma steps_apply : forall X adds dels, StronglySorted flt X -> StronglySorted flt adds -> StronglySorted flt dels ->
  fold_left (rows_step true) adds (fold_left (rows_step false) dels X) = apply_rows X adds dels.
Proof.
  intros X adds dels SX Sa Sd. apply fsorted_unique.
  - apply rows_steps_sorted, rows_steps_sorted, SX.
  - apply apply_rows_sorted; assumption.
  - intros g. rewrite rows_adds_in, (rows_dels_in dels X g SX), (apply_rows_in X adds dels g SX Sd). reflexivity.
Qed.

Definition patch_all (column : nat) (adds dels : db) (st : secondary_map * nat) : option (secondary_map * nat) :=
  match patch_steps false column dels st with
  | Some st1 => patch_steps true column adds st1
  | None => None
  end.

Lemma patch_all_ok : forall column adds dels st st' X,
  bvalid column (fst st) X -> StronglySorted flt X -> StronglySorted flt adds -> StronglySorted flt dels ->
  patch_all column adds dels st = Some st' ->
  bvalid column (fst st') (apply_rows X adds dels) /\
  (snd st = List.length X -> snd st' = List.length (apply_rows X adds dels)).
Proof.
  intros column adds dels st st' X V SX Sa Sd E. unfold patch_all in E.
  destruct (patch_steps false column dels st) as [st1|] eqn:E1; [| discriminate].
  destruct (patch_steps_ok false column dels st st1 X V SX E1) as [V1 Z1].
  destruct (patch_steps_ok true column adds st1 st' _ V1 (rows_steps_sorted false dels X SX) E) as [V2 Z2].
  rewrite (steps_apply X adds dels SX Sa Sd) in V2, Z2. split; auto.
Qed.

(** *** A table after the delta *)

Definition patch_ready (t : secondary_table) (adds dels : db) : bool :=
  secondary_sorted t && sorted_b adds && sorted_b dels.

Lemma patch_ready_ok : forall t adds dels, patch_ready t adds dels = true ->
  StronglySorted flt (secondary_rows t) /\ StronglySorted flt adds /\ StronglySorted flt dels.
Proof.
  intros t adds dels H. unfold patch_ready in H. apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [Ht Ha].
  split; [apply (secondary_sorted_ok t Ht) |]. split; apply sorted_b_sorted; assumption.
Qed.

Lemma table_patch_correct : forall t size adds dels st', patch_ready t adds dels = true ->
  patch_all (secondary_column t) adds dels (secondary_buckets t, size) = Some st' ->
  forall v, secondary_get (fst st') v =
    filter (fun f => guard_lookup (secondary_column t) v (snd f)) (apply_rows (secondary_rows t) adds dels).
Proof.
  intros t size adds dels st' Hok E. destruct (patch_ready_ok t adds dels Hok) as [St [Sa Sd]].
  exact (proj1 (patch_all_ok (secondary_column t) adds dels (secondary_buckets t, size) st' (secondary_rows t)
    (secondary_correct t) St Sa Sd E)).
Qed.

Lemma table_patch_sorted : forall t adds dels, patch_ready t adds dels = true ->
  StronglySorted flt (apply_rows (secondary_rows t) adds dels).
Proof.
  intros t adds dels Hok. destruct (patch_ready_ok t adds dels Hok) as [St [Sa _]]. apply apply_rows_sorted; assumption.
Qed.

Definition table_patch_with (t : secondary_table) (size : nat) (adds dels : db)
    (Hok : patch_ready t adds dels = true) (o : option (secondary_map * nat))
  : patch_all (secondary_column t) adds dels (secondary_buckets t, size) = o -> option (secondary_table * nat) :=
  match o with
  | Some st' => fun E =>
      Some (mk_secondary_table (secondary_column t) (apply_rows (secondary_rows t) adds dels) (fst st') true
              (table_patch_correct t size adds dels st' Hok E)
              (fun _ => table_patch_sorted t adds dels Hok), snd st')
  | None => fun _ => None
  end.

(** The table of the rows after [adds] and [dels] (sorted lists of the
    relation's own facts), and its row count; [None] when it cannot follow. *)
Definition table_patch (t : secondary_table) (size : nat) (adds dels : db) : option (secondary_table * nat) :=
  match bool_dec (patch_ready t adds dels) true with
  | left Hok => table_patch_with t size adds dels Hok _ eq_refl
  | right _ => None
  end.

Lemma table_patch_with_spec : forall t size adds dels Hok o E t' size',
  table_patch_with t size adds dels Hok o E = Some (t', size') ->
  secondary_column t' = secondary_column t /\
  secondary_rows t' = apply_rows (secondary_rows t) adds dels /\
  (size = List.length (secondary_rows t) -> size' = List.length (secondary_rows t')).
Proof.
  intros t size adds dels Hok o E t' size' H. destruct o as [st'|]; [| discriminate].
  cbn [table_patch_with] in H. injection H as <- <-. cbn [secondary_column secondary_rows].
  split; [reflexivity |]. split; [reflexivity |].
  destruct (patch_ready_ok t adds dels Hok) as [St [Sa Sd]].
  exact (proj2 (patch_all_ok (secondary_column t) adds dels (secondary_buckets t, size) st' (secondary_rows t)
    (secondary_correct t) St Sa Sd E)).
Qed.

Theorem table_patch_spec : forall t size adds dels t' size', table_patch t size adds dels = Some (t', size') ->
  secondary_column t' = secondary_column t /\
  secondary_rows t' = apply_rows (secondary_rows t) adds dels /\
  StronglySorted flt (secondary_rows t) /\ StronglySorted flt adds /\ StronglySorted flt dels /\
  (size = List.length (secondary_rows t) -> size' = List.length (secondary_rows t')).
Proof.
  intros t size adds dels t' size' H. unfold table_patch in H.
  destruct (bool_dec (patch_ready t adds dels) true) as [Hok|]; [| discriminate].
  destruct (table_patch_with_spec _ _ _ _ _ _ _ _ _ H) as [A [B C]].
  destruct (patch_ready_ok t adds dels Hok) as [St [Sa Sd]]. auto 10.
Qed.

(** ** The cache and the carried map after a tick's delta *)

(** A relation's rows replaced by a list of the same facts (its index kept). *)
Definition iset_rows (i : nat) (L : db) (M : imap) : imap :=
  match NMap.find i M with Some en => NMap.add i (ready_rows L, snd en) M | None => M end.
Definition rset_rows (r : rel) (L : db) (m : rmap) : rmap :=
  match RMap.find (VStr r) m with Some en => RMap.add (VStr r) (ready_rows L, snd en) m | None => m end.

(** One entry after the delta. An untouched relation keeps its entry. A
    table follows a small delta when it is of the relation's rows before the
    tick, and its rows become the relation's; a waiting entry keeps waiting
    on the new rows. Anything else is dropped (and found again by reads). *)
Definition spatch_entry (nh : list rel) (oldT : itab) (oldM : imap) (T : itab) (adds dels : db)
    (st : imap * secondary_cache) (e : secondary_entry) : imap * secondary_cache :=
  let (M, acc) := st in
  let r := se_relation e in
  let ra := rel_rows r adds in
  let rd := rel_rows r dels in
  match ra, rd with
  | [], [] => (M, e :: acc)
  | _, _ =>
      if small_delta 64 ra rd then
        match se_table e with
        | Some t =>
            if mem r nh && secondary_same (ientry_facts (ifind oldT oldM r)) (secondary_rows t) then
              match table_patch t (se_size e) ra rd, tid T r with
              | Some (t', size'), Some i =>
                  (iset_rows i (secondary_rows t') M,
                   mk_secondary_entry r (se_column e) (secondary_rows t') 0 size' (Some t') None 0
                     (match se_order e with Some _ => Nat.min (2 * se_oneed e) 1048576 | None => se_oneed e end) :: acc)
              | _, _ => (M, acc)
              end
            else (M, acc)
        | None =>
            match se_wait e with
            | 0 => (M, acc)
            | S _ => (M, mk_secondary_entry r (se_column e) (ientry_facts (ifind T M r)) (se_wait e) 0 None None 0 (se_oneed e) :: acc)
            end
        end
      else (M, acc)
  end.

Definition spatch (nh : list rel) (budget : nat) (oldT : itab) (oldM : imap) (T : itab) (adds dels : db)
    (M : imap) (cache : secondary_cache) : imap * secondary_cache :=
  match adds, dels, cache with
  | [], [], _ | _, _, [] => (M, cache)
  | _, _, _ =>
      let (M', acc) := fold_left (spatch_entry nh oldT oldM T adds dels) cache (M, []) in
      (M', secondary_fit budget (rev acc))
  end.

(** *** The carried state after replacing rows *)

Lemma kix_ok_equiv : forall (fs fs' : db) ix, (forall f, In f fs' <-> In f fs) -> kix_ok fs ix -> kix_ok fs' ix.
Proof.
  intros fs fs' ix H [K1 K2]. split.
  - intros k f. rewrite K1, H. reflexivity.
  - intros cs t E k f. rewrite (K2 cs t E k f), H. reflexivity.
Qed.

(** A map with the same facts, right indexes, and sorted where the other is. *)
Definition rm_like (m m' : rmap) : Prop :=
  rm_wf m' /\ (forall k f, In f (rm_get m' k) <-> In f (rm_get m k)) /\
  (forall k, StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get m' k)).

Lemma rm_like_refl : forall m, rm_wf m -> rm_like m m.
Proof. intros m W. split; [exact W |]. split; [intros; reflexivity | auto]. Qed.

Lemma rm_like_trans : forall a b c, rm_like a b -> rm_like b c -> rm_like a c.
Proof.
  intros a b c [_ [F1 S1]] [W2 [F2 S2]]. split; [exact W2 |].
  split; [intros k f; rewrite F2; apply F1 | intros k H; apply S2, S1, H].
Qed.

Lemma rset_rows_like : forall r L m, rm_wf m -> (forall f, In f L <-> In f (rm_get m (VStr r))) ->
  StronglySorted flt L -> rm_like m (rset_rows r L m).
Proof.
  intros r L m W H S. unfold rset_rows. destruct (RMap.find (VStr r) m) as [[fs ix]|] eqn:E; [| apply rm_like_refl, W].
  assert (Hfs : forall f, In f L <-> In f fs) by (intros f; rewrite H; unfold rm_get; rewrite E; reflexivity).
  cbn [snd]. split; [| split].
  - intros k fs' ki K. rewrite RMapF.add_o in K. destruct (RMap.E.eq_dec (VStr r) k).
    + injection K as <- ->. cbn [ready_rows rows_force]. apply (kix_ok_equiv fs L ki Hfs). exact (W _ _ _ E).
    + exact (W _ _ _ K).
  - intros k f. unfold rm_get. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k) as [<-|N]; [| reflexivity].
    rewrite E. cbn [fst ready_rows rows_force]. apply Hfs.
  - intros k Hs. unfold rm_get in *. rewrite RMapF.add_o. destruct (RMap.E.eq_dec (VStr r) k) as [<-|N]; [| exact Hs].
    cbn [fst ready_rows rows_force]. exact S.
Qed.

Lemma iset_rows_ag : forall T M m r i L, tab_ok T -> iag T M m -> tid T r = Some i ->
  iag T (iset_rows i L M) (rset_rows r L m).
Proof.
  intros T M m r i L HT H E. unfold iset_rows, rset_rows. pose proof H as [H1 _]. rewrite (H1 r i E).
  destruct (RMap.find (VStr r) m) as [en|]; [| exact H]. apply (iset_id_ag T M m r i); assumption.
Qed.

Lemma iset_rows_bnd : forall T M i L, ibnd T M -> ibnd T (iset_rows i L M).
Proof.
  intros T M i L H. unfold iset_rows. destruct (NMap.find i M) as [en|] eqn:E; [| exact H].
  intros j e' F. rewrite NMapF.add_o in F. destruct (NMap.E.eq_dec i j) as [<-|N]; [exact (H _ _ E) | exact (H _ _ F)].
Qed.

(** What one entry leaves the carried map. *)
Definition spatch_inv (T : itab) (m0 : rmap) (M : imap) : Prop :=
  exists m, iag T M m /\ ibnd T M /\ rm_like m0 m.

Lemma spatch_entry_inv : forall nh oldT oldM T adds dels m0 M acc e,
  tab_ok T -> map_delta nh oldT oldM m0 adds dels -> spatch_inv T m0 M ->
  spatch_inv T m0 (fst (spatch_entry nh oldT oldM T adds dels (M, acc) e)).
Proof.
  intros nh oldT oldM T adds dels m0 M acc e HT D I. unfold spatch_entry. cbv zeta.
  set (r := se_relation e). set (ra := rel_rows r adds). set (rd := rel_rows r dels).
  assert (G : forall X : imap * secondary_cache,
    spatch_inv T m0 (fst X) ->
    spatch_inv T m0 (fst (match ra, rd with [], [] => (M, e :: acc) | _, _ => X end))).
  { intros X HX. destruct ra, rd; try exact HX; exact I. }
  apply G. clear G.
  destruct (small_delta 64 ra rd); [| exact I].
  destruct (se_table e) as [t|]; [| destruct (se_wait e); exact I].
  destruct (mem r nh && secondary_same (ientry_facts (ifind oldT oldM r)) (secondary_rows t)) eqn:B; [| exact I].
  apply andb_true_iff in B as [Bn Bs]. apply mem_In in Bn. apply secondary_same_eq in Bs.
  destruct (table_patch t (se_size e) ra rd) as [[t' size']|] eqn:P; [| exact I].
  destruct (tid T r) as [i|] eqn:Ei; [| exact I]. cbn [fst].
  destruct (table_patch_spec _ _ _ _ _ _ P) as [_ [Er [St [Sa [Sd _]]]]].
  destruct I as [m [A [Bd Lk]]]. exists (rset_rows r (secondary_rows t') m).
  split; [apply iset_rows_ag; assumption |]. split; [apply iset_rows_bnd, Bd |].
  apply (rm_like_trans m0 m); [exact Lk |]. destruct Lk as [W [F _]].
  apply rset_rows_like; [exact W | | rewrite Er; apply apply_rows_sorted; assumption].
  intros f. rewrite Er, (apply_rows_in _ ra rd f St Sd), F, (D r Bn f), Bs. reflexivity.
Qed.

Lemma spatch_fold_inv : forall nh oldT oldM T adds dels m0 cache M acc,
  tab_ok T -> map_delta nh oldT oldM m0 adds dels -> spatch_inv T m0 M ->
  spatch_inv T m0 (fst (fold_left (spatch_entry nh oldT oldM T adds dels) cache (M, acc))).
Proof.
  intros nh oldT oldM T adds dels m0. induction cache as [|e cache IH]; intros M acc HT D I; [exact I |].
  cbn [fold_left]. pose proof (spatch_entry_inv nh oldT oldM T adds dels m0 M acc e HT D I) as I1.
  destruct (spatch_entry nh oldT oldM T adds dels (M, acc) e) as [M1 acc1]. apply IH; assumption.
Qed.

Local Lemma let_fst : forall {A B C} (X : A * B) (g : B -> C), fst (let (a, b) := X in (a, g b)) = fst X.
Proof. intros A B C [a b] g. reflexivity. Qed.

Local Lemma let_snd : forall {A B C} (X : A * B) (g : B -> C), snd (let (a, b) := X in (a, g b)) = g (snd X).
Proof. intros A B C [a b] g. reflexivity. Qed.

Lemma spatch_inv_all : forall nh budget oldT oldM T adds dels m0 M cache,
  tab_ok T -> map_delta nh oldT oldM m0 adds dels -> spatch_inv T m0 M ->
  spatch_inv T m0 (fst (spatch nh budget oldT oldM T adds dels M cache)).
Proof.
  intros nh budget oldT oldM T adds dels m0 M cache HT D I. unfold spatch.
  destruct adds, dels, cache; try exact I; rewrite let_fst;
    exact (spatch_fold_inv nh oldT oldM T _ _ m0 _ M [] HT D I).
Qed.

(** A [pstate] with a like map stands for the same state ([SparseIndex.repair_ps_ok]'s argument). *)
Lemma like_ps_ok : forall fuel p ps s P m', rm_like (ps_map ps) m' ->
  pst_ok fuel p ps s -> keyed (ps_map ps) ->
  (match P with Some m => cinv p m ps | None => True end) ->
  pst_ok fuel p (mk_pst m' (ps_dirty ps)) s /\ keyed m' /\
  (match P with Some m => cinv p m (mk_pst m' (ps_dirty ps)) | None => True end).
Proof.
  intros fuel p ps s P m' [W [F S]] Hp Hk Hc. cbn [ps_map ps_dirty].
  assert (A : forall Q d, agree_on Q m' d <-> agree_on Q (ps_map ps) d).
  { intros Q d. unfold agree_on. setoid_rewrite F. reflexivity. }
  split.
  - destruct Hp as [Ss [Wp Hp]]. unfold pst_ok. cbn [ps_map ps_dirty].
    split; [exact Ss |]. split; [exact W |]. destruct (ps_dirty ps) as [ch|]; [| apply A, Hp].
    destruct Hp as [Sep [As [Hs [dq [dp [Run [Sd [Hd [Ad Same]]]]]]]]].
    split; [exact Sep |]. split; [apply A, As |]. split; [exact Hs |].
    exists dq, dp. split; [exact Run |]. split; [exact Sd |]. split; [exact Hd |].
    split; [apply A, Ad | exact Same].
  - split; [intros r f H; rewrite F in H; apply Hk, H |].
    destruct P as [m|]; [| exact I]. unfold cinv in Hc |- *. cbn [ps_map ps_dirty].
    split; [exact W |]. split; [intros r f H; rewrite F in H; apply Hk, H |].
    destruct Hc as [_ [_ Hc]]. destruct (ps_dirty ps) as [ch|]; [| exact I].
    destruct Hc as [Wm [Km [Cons [Hch [Agree [Nil [Hs1 Hs2]]]]]]].
    split; [exact Wm |]. split; [exact Km |]. split; [exact Cons |]. split; [exact Hch |].
    split; [intros x Hx Hn f; rewrite F; exact (Agree x Hx Hn f) |].
    split; [exact Nil |]. split; [exact Hs1 |]. intros x Hx. apply S, Hs2, Hx.
Qed.

(** The carried map after the patch still stands for the tick's next state. *)
Theorem spatch_ok : forall nh budget oldT oldM T adds dels M cache fuel p ps s P,
  tab_ok T -> iag T M (ps_map ps) -> ibnd T M ->
  pst_ok fuel p ps s -> keyed (ps_map ps) -> (match P with Some m => cinv p m ps | None => True end) ->
  map_delta nh oldT oldM (ps_map ps) adds dels ->
  exists m', iag T (fst (spatch nh budget oldT oldM T adds dels M cache)) m' /\
    ibnd T (fst (spatch nh budget oldT oldM T adds dels M cache)) /\
    pst_ok fuel p (mk_pst m' (ps_dirty ps)) s /\ keyed m' /\
    (match P with Some m => cinv p m (mk_pst m' (ps_dirty ps)) | None => True end).
Proof.
  intros nh budget oldT oldM T adds dels M cache fuel p ps s P HT A B Hp Hk Hc D.
  assert (I : spatch_inv T (ps_map ps) M).
  { exists (ps_map ps). split; [exact A |]. split; [exact B | apply rm_like_refl, (proj1 (proj2 Hp))]. }
  destruct (spatch_inv_all nh budget oldT oldM T adds dels (ps_map ps) M cache HT D I) as [m' [A' [B' L]]].
  exists m'. split; [exact A' |]. split; [exact B' |]. exact (like_ps_ok fuel p ps s P m' L Hp Hk Hc).
Qed.

(** *** The cache stays accounted and within its budget *)

Lemma spatch_entry_accounted : forall nh oldT oldM T adds dels M acc e,
  secondary_accounted e -> Forall secondary_accounted acc ->
  Forall secondary_accounted (snd (spatch_entry nh oldT oldM T adds dels (M, acc) e)) /\
  List.length (snd (spatch_entry nh oldT oldM T adds dels (M, acc) e)) <= S (List.length acc).
Proof.
  intros nh oldT oldM T adds dels M acc e He Ha. unfold spatch_entry. cbv zeta.
  set (r := se_relation e). set (ra := rel_rows r adds). set (rd := rel_rows r dels).
  assert (K : Forall secondary_accounted (e :: acc) /\ List.length (e :: acc) <= S (List.length acc))
    by (split; [constructor; assumption | cbn [List.length]; lia]).
  assert (N : Forall secondary_accounted acc /\ List.length acc <= S (List.length acc)) by (split; [exact Ha | lia]).
  assert (G : forall X : imap * secondary_cache,
    (Forall secondary_accounted (snd X) /\ List.length (snd X) <= S (List.length acc)) ->
    Forall secondary_accounted (snd (match ra, rd with [], [] => (M, e :: acc) | _, _ => X end)) /\
    List.length (snd (match ra, rd with [], [] => (M, e :: acc) | _, _ => X end)) <= S (List.length acc)).
  { intros X HX. destruct ra, rd; try exact HX; exact K. }
  apply G. clear G.
  destruct (small_delta 64 ra rd); [| exact N].
  destruct (se_table e) as [t|] eqn:Et.
  - destruct (mem r nh && secondary_same (ientry_facts (ifind oldT oldM r)) (secondary_rows t)); [| exact N].
    destruct (table_patch t (se_size e) ra rd) as [[t' size']|] eqn:P; [| exact N].
    destruct (tid T r) as [i|]; [| exact N]. cbn [snd].
    destruct (table_patch_spec _ _ _ _ _ _ P) as [_ [_ [_ [_ [_ Z]]]]].
    split; [| cbn [List.length]; lia]. constructor; [| exact Ha].
    unfold secondary_accounted. cbn [se_size se_table]. apply Z.
    unfold secondary_accounted in He. rewrite Et in He. exact He.
  - destruct (se_wait e); [exact N |]. cbn [snd]. split; [| cbn [List.length]; lia].
    constructor; [reflexivity | exact Ha].
Qed.

Lemma spatch_fold_accounted : forall nh oldT oldM T adds dels cache M acc,
  Forall secondary_accounted cache -> Forall secondary_accounted acc ->
  Forall secondary_accounted (snd (fold_left (spatch_entry nh oldT oldM T adds dels) cache (M, acc))) /\
  List.length (snd (fold_left (spatch_entry nh oldT oldM T adds dels) cache (M, acc))) <= List.length cache + List.length acc.
Proof.
  intros nh oldT oldM T adds dels. induction cache as [|e cache IH]; intros M acc Hc Ha; [split; [exact Ha | cbn; lia] |].
  inversion Hc as [|? ? He Hr]; subst. cbn [fold_left].
  destruct (spatch_entry_accounted nh oldT oldM T adds dels M acc e He Ha) as [A L].
  revert A L. destruct (spatch_entry nh oldT oldM T adds dels (M, acc) e) as [M1 acc1]. cbn [snd]. intros A L.
  destruct (IH M1 acc1 Hr A) as [A2 L2]. split; [exact A2 |]. cbn [List.length]. eapply Nat.le_trans; [exact L2 | lia].
Qed.

Lemma spatch_fit_bounded : forall nh budget oldT oldM T adds dels M cache,
  secondary_bounded budget cache ->
  secondary_bounded budget
    (secondary_fit budget (rev (snd (fold_left (spatch_entry nh oldT oldM T adds dels) cache (M, []))))).
Proof.
  intros nh budget oldT oldM T adds dels M cache H.
  destruct (spatch_fold_accounted nh oldT oldM T adds dels cache M [] (proj1 H) (Forall_nil _)) as [A L].
  match type of L with List.length ?x <= _ => set (acc := x) in * end.
  destruct (secondary_fit_bound (rev acc) budget) as [L1 U]. split; [| split; [| exact U]].
  - apply secondary_fit_accounted. apply Forall_rev, A.
  - rewrite length_rev in L1. destruct H as [_ [H8 _]]. cbn [List.length] in L. lia.
Qed.

Theorem spatch_bounded : forall nh budget oldT oldM T adds dels M cache,
  secondary_bounded budget cache ->
  secondary_bounded budget (snd (spatch nh budget oldT oldM T adds dels M cache)).
Proof.
  intros nh budget oldT oldM T adds dels M cache H. unfold spatch.
  destruct adds, dels, cache; try exact H; rewrite let_snd; apply spatch_fit_bounded; exact H.
Qed.

Print Assumptions spatch_ok.
Print Assumptions spatch_bounded.
Print Assumptions table_patch_spec.
