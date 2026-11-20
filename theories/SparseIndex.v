(** * Persistent table roots after sparse writes

    Only paths to changed keys are copied. Empty buckets retain their
    search-tree position; an unseen key or an unsupported representation
    rebuilds the index. The resulting root supplies an on-demand, canonical
    row list; a sparse tick never needs to construct that list. Empty buckets
    contain no deleted facts but can retain their search-tree positions.
    The tick supplies the existing sparse delta.
    No physical equality, hashes, or mutable process-wide cache is trusted. *)
From Stdlib Require Import String List Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety TreeRows Incr IncrProof Plan IvmTick IdMap.
Import ListNotations.

Local Lemma value_eqb_refl : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.
Local Lemma fact_eqb_refl : forall f, fact_eqb f f = true.
Proof. intros f. unfold fact_eqb. destruct (fact_eq_dec f f); congruence. Qed.
Local Lemma fact_eqb_eq : forall f g, fact_eqb f g = true -> f = g.
Proof. intros f g. unfold fact_eqb. destruct (fact_eq_dec f g); congruence. Qed.

Fixpoint tree_edit (k : value) (edit : db -> db) (t : ixt) : option ixt :=
  match t with
  | IxLeaf => None
  | IxNode l key fs r =>
      match value_cmp k key with
      | Eq => Some (IxNode l key (edit fs) r)
      | Lt => option_map (fun l' => IxNode l' key fs r) (tree_edit k edit l)
      | Gt => option_map (fun r' => IxNode l key fs r') (tree_edit k edit r)
      end
  end.

Lemma tree_edit_find : forall t k edit t', tree_edit k edit t = Some t' ->
  forall q, ixt_find q t' = if value_eqb q k then edit (ixt_find q t) else ixt_find q t.
Proof.
  induction t as [|l IHl key fs r IHr]; intros k edit t' H q; [discriminate |].
  cbn [tree_edit] in H. destruct (value_cmp k key) eqn:E.
  - apply value_cmp_eq in E. subst key. injection H as <-.
    cbn [ixt_find]. destruct (value_cmp q k) eqn:Q;
      destruct (value_eqb q k) eqn:B; try reflexivity.
    + apply value_cmp_eq in Q. subst q. rewrite value_eqb_refl in B. discriminate.
    + apply value_eqb_eq in B. subst q. rewrite value_cmp_refl in Q. discriminate.
    + apply value_eqb_eq in B. subst q. rewrite value_cmp_refl in Q. discriminate.
  - destruct (tree_edit k edit l) as [l'|] eqn:L; [| discriminate]. injection H as <-.
    cbn [ixt_find]. destruct (value_eqb q k) eqn:B.
    + apply value_eqb_eq in B. subst q. rewrite E, (IHl _ _ _ L), value_eqb_refl. reflexivity.
    + destruct (value_cmp q key); try reflexivity. rewrite (IHl _ _ _ L), B. reflexivity.
  - destruct (tree_edit k edit r) as [r'|] eqn:R; [| discriminate]. injection H as <-.
    cbn [ixt_find]. destruct (value_eqb q k) eqn:B.
    + apply value_eqb_eq in B. subst q. rewrite E, (IHr _ _ _ R), value_eqb_refl. reflexivity.
    + destruct (value_cmp q key); try reflexivity. rewrite (IHr _ _ _ R), B. reflexivity.
Qed.

Definition bucket_edit (add : bool) (f : fact) (fs : db) : db :=
  if add then norm (f :: fs) else filter (fun g => negb (fact_eqb f g)) fs.

Lemma bucket_edit_in : forall add f fs g,
  In g (bucket_edit add f fs) <->
  if add then g = f \/ In g fs else In g fs /\ g <> f.
Proof.
  intros [] f fs g; unfold bucket_edit.
  - rewrite (proj1 (norm_spec _)). cbn. intuition congruence.
  - rewrite filter_In, Bool.negb_true_iff. split.
    + intros [H E]. split; [exact H |]. intros ->. rewrite fact_eqb_refl in E. discriminate.
    + intros [H E]. split; [exact H |]. destruct (fact_eqb f g) eqn:B; [| reflexivity].
      apply fact_eqb_eq in B. congruence.
Qed.

Definition tree_for (fs : db) (t : ixt) : Prop :=
  forall k f, In f (ixt_find k t) <-> In f fs /\ first_key f = k.

Lemma tree_edit_for : forall fs t add f t', tree_for fs t ->
  tree_edit (first_key f) (bucket_edit add f) t = Some t' ->
  tree_for (bucket_edit add f fs) t'.
Proof.
  intros fs t add f t' H E k g. unfold tree_for in H. rewrite (tree_edit_find _ _ _ _ E).
  destruct (value_eqb k (first_key f)) eqn:B.
  - apply value_eqb_eq in B. subst k. destruct add; rewrite !bucket_edit_in, H;
    simpl; intuition congruence.
  - destruct add; rewrite bucket_edit_in, H; simpl;
      assert (k <> first_key f) by (intros ->; rewrite value_eqb_refl in B; discriminate);
      intuition congruence.
Qed.

Fixpoint tree_edits (add : bool) (fs : db) (t : ixt) : option ixt :=
  match fs with
  | [] => Some t
  | f :: rest => match tree_edit (first_key f) (bucket_edit add f) t with
                | Some t' => tree_edits add rest t' | None => None end
  end.

Lemma tree_edits_for : forall edits add fs t t', tree_for fs t ->
  tree_edits add edits t = Some t' -> forall k f,
  In f (ixt_find k t') <->
  (if add then In f edits \/ In f fs else In f fs /\ ~ In f edits) /\ first_key f = k.
Proof.
  induction edits as [|e es IH]; intros add fs t t' H E k f.
  - injection E as <-. unfold tree_for in H. rewrite H. destruct add; simpl; tauto.
  - cbn [tree_edits] in E. destruct (tree_edit _ _ t) as [u|] eqn:U; [| discriminate].
    rewrite (IH add (bucket_edit add e fs) u t' (tree_edit_for _ _ _ _ _ H U) E).
    destruct add; rewrite bucket_edit_in; simpl; intuition congruence.
Qed.

(** Bound repair work for bulk replacements without traversing the table. *)
Fixpoint small_delta (fuel : nat) (adds dels : db) : bool :=
  match adds, dels with
  | [], [] => true
  | f :: rest, _ => match fuel with O => false | S n => small_delta n rest dels end
  | [], f :: rest => match fuel with O => false | S n => small_delta n [] rest end
  end.

(** Production already has the state delta. Avoid rediscovering it by
    scanning the old and new tables; the carried invariant supplies [D]. *)
Definition patch_index (fresh : drows) (ix : kindex) (adds dels : db) : kindex :=
  if small_delta 64 adds dels then
  match ix with
  | IxTree t [] =>
      match tree_edits false dels t with
      | Some t1 => match tree_edits true adds t1 with
                   | Some t2 => IxTree t2 [] | None => build_kindex first_key fresh end
      | None => build_kindex first_key fresh end
  | _ => build_kindex first_key fresh end
  else build_kindex first_key fresh.

Theorem patch_index_ok : forall old (fresh : drows) ix adds dels, kix_ok old ix ->
  (forall f, In f fresh <-> In f adds \/ (In f old /\ ~ In f dels)) ->
  kix_ok fresh (patch_index fresh ix adds dels).
Proof.
  intros old fresh ix adds dels H D. unfold patch_index.
  destruct (small_delta 64 adds dels); [| apply kix_ok_build].
  destruct ix as [t [|kr rest]|runs|base cols]; try apply kix_ok_build.
  destruct (tree_edits false dels t) as [t1|] eqn:E1; [| apply kix_ok_build].
  destruct (tree_edits true adds t1) as [t2|] eqn:E2; [| apply kix_ok_build].
  destruct H as [H _]. cbn [kix_find runs_find] in H. setoid_rewrite app_nil_r in H.
  pose proof (tree_edits_for _ false old t t1 H E1) as H1.
  assert (X : forall f, existsb (fact_eqb f) dels = false <-> ~ In f dels).
  { intros f. rewrite <- not_true_iff_false, existsb_exists. split.
    - intros N I. apply N. exists f. split; [exact I | apply fact_eqb_refl].
    - intros N [g [I E]]. apply fact_eqb_eq in E. subst g. contradiction. }
  assert (T1 : tree_for (filter (fun f => negb (existsb (fact_eqb f) dels)) old) t1).
  { intros k f. rewrite H1, filter_In, negb_true_iff, X. tauto. }
  pose proof (tree_edits_for _ true _ t1 t2 T1 E2) as H2.
  split; [| intros cs j E; discriminate]. intros k f. cbn [kix_find runs_find]. rewrite app_nil_r, H2.
  rewrite filter_In, negb_true_iff, X, D. tauto.
Qed.

Definition entry_ok (e : rentry) : Prop :=
  match snd e with Some ix => kix_ok (fst e) ix | None => True end.
Definition source_ok (T : itab) (M : imap) : Prop :=
  forall r e, ifind T M r = Some e -> entry_ok e.

Definition entry_delta (old : option rentry) (e : rentry) (adds dels : db) : Prop :=
  forall f, In f (fst e) <-> In f adds \/ (In f (ientry_facts old) /\ ~ In f dels).

Definition repair_entry (eager : bool) (old : option rentry) (e : rentry) (adds dels : db) : rentry :=
  match e with
  | (_, Some _) => e
  | (fs, None) =>
      let ix := match old with
                | Some (_, Some ix) => patch_index fs ix adds dels
                | _ => build_kindex first_key fs end in
      (if eager then ready_rows fs else Rows (index_rows ix), Some ix)
  end.

Lemma repair_entry_spec : forall eager old e adds dels, (match old with Some v => entry_ok v | None => True end) ->
  entry_delta old e adds dels -> entry_ok e ->
  entry_ok (repair_entry eager old e adds dels) /\
  (forall f, In f (fst (repair_entry eager old e adds dels)) <-> In f (fst e)) /\
  (StronglySorted flt (fst e) -> StronglySorted flt (fst (repair_entry eager old e adds dels))).
Proof.
  intros eager old [fs [ix|]] adds dels Ho D He.
  { split; [exact He |]. split; [intros f; reflexivity | auto]. }
  cbn [repair_entry].
  set (ix := match old with Some (_, Some ix) => patch_index fs ix adds dels | _ => build_kindex first_key fs end).
  assert (Hix : kix_ok fs ix).
  { unfold ix. destruct old as [[before [j|]]|]; try apply kix_ok_build.
    apply (patch_index_ok before); [exact Ho | exact D]. }
  destruct eager.
  { cbn [entry_ok fst snd ready_rows rows_force]. split; [exact Hix |].
    split; [intros f; reflexivity | auto]. }
  pose proof (index_rows_in fs ix Hix) as I.
  cbn [entry_ok fst snd rows_force]. split.
  - destruct Hix as [H1 H2]. split.
    + intros k f. rewrite H1, I. reflexivity.
    + intros cs j E k f. rewrite (H2 cs j E k f), I. reflexivity.
  - split; [exact I | intros _; apply norm_spec].
Qed.

Definition rel_rows (r : rel) (fs : db) := filter (fun f => String.eqb (fst f) r) fs.
Definition map_delta (rs : list rel) (oldT : itab) (oldM : imap) (m : rmap) (adds dels : db) : Prop :=
  forall r, In r rs -> forall f,
  In f (rm_get m (VStr r)) <-> In f (rel_rows r adds) \/
    (In f (ientry_facts (ifind oldT oldM r)) /\ ~ In f (rel_rows r dels)).

Definition needs_index_repair (r : rel) (e : rentry) (adds dels : db) : bool :=
  match e with
  | (_, None) => existsb (fun f => String.eqb (fst f) r) adds ||
                      existsb (fun f => String.eqb (fst f) r) dels
  | _ => false end.

(** The relations whose compiled rules scan without a first key. A strict
    list kept alongside the root for them shares its unchanged tail, but
    merging a write into it walks the list up to the last changed row, on
    every write tick; [IncrState.ist_tick] keeps none and lists rows from the
    root when they are read ([IncrState.strict_rows], #235). This is a
    performance choice only: either representation is proved below. *)
Definition prule_scans (r : rel) (pr : prule) : bool :=
  match pr_copy pr with
  | Some (x, _) => String.eqb r x
  | None => existsb (fun st => match st with
      | PScan x KNone _ | PNot x KNone _ => String.eqb r x
      | _ => false end) (pr_plan pr)
  end.

Definition scan_rows (cp : cplan) (r : rel) : bool :=
  existsb (fun spr => existsb (prule_scans r) (snd spr)) (cp_strata cp) ||
  existsb (fun cn =>
    existsb (prule_scans r) (cn_gens cn ++ cn_cands cn) ||
    match np_mode (cn_np cn) with KScan => String.eqb r (np_rel (cn_np cn)) | _ => false end)
    (cp_next cp).

Section Repair.
Variable eager : rel -> bool.

Definition repair_one (oldT : itab) (oldM : imap) (adds dels : db) (T : itab) (r : rel) (M : imap) : imap :=
  match tid T r with
  | Some i => match NMap.find i M with
              | Some e => if needs_index_repair r e adds dels then
                  NMap.add i (repair_entry (eager r) (ifind oldT oldM r) e (rel_rows r adds) (rel_rows r dels)) M else M
              | None => M end
  | None => M
  end.

Definition repair_rone (oldT : itab) (oldM : imap) (adds dels : db) (r : rel) (m : rmap) : rmap :=
  match RMap.find (VStr r) m with
  | Some e => if needs_index_repair r e adds dels then
      RMap.add (VStr r) (repair_entry (eager r) (ifind oldT oldM r) e (rel_rows r adds) (rel_rows r dels)) m else m
  | None => m end.

Lemma repair_rone_spec : forall oldT oldM adds dels r m, source_ok oldT oldM -> rm_wf m ->
  map_delta [r] oldT oldM m adds dels ->
  rm_wf (repair_rone oldT oldM adds dels r m) /\
  (forall k f, In f (rm_get (repair_rone oldT oldM adds dels r m) k) <-> In f (rm_get m k)) /\
  (forall k, StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get (repair_rone oldT oldM adds dels r m) k)).
Proof.
  intros oldT oldM adds dels r m Ho H D. unfold repair_rone.
  destruct (RMap.find (VStr r) m) as [e|] eqn:E; [| split; [exact H | split; auto; intros; reflexivity]].
  destruct (needs_index_repair r e adds dels); [| split; [exact H | split; auto; intros; reflexivity]].
  assert (He : entry_ok e).
  { destruct e as [fs [ix|]]; [apply (H _ _ _ E) | exact I]. }
  assert (Old : match ifind oldT oldM r with Some v => entry_ok v | None => True end).
  { destruct (ifind oldT oldM r) as [v|] eqn:V; [apply (Ho _ _ V) | exact I]. }
  specialize (D r (or_introl eq_refl)). unfold rm_get in D. rewrite E in D.
  destruct (repair_entry_spec (eager r) _ _ _ _ Old D He) as [Hr [F S]].
  split.
  - intros k fs ix K. rewrite RMapF.add_o in K. destruct (RMap.E.eq_dec (VStr r) k).
    + injection K as K. rewrite K in Hr. exact Hr.
    + exact (H _ _ _ K).
  - split.
    + intros k f. unfold rm_get. rewrite RMapF.add_o.
      destruct (RMap.E.eq_dec (VStr r) k) as [<-|N]; [rewrite E; exact (F f) | reflexivity].
    + intros k. unfold rm_get. rewrite RMapF.add_o.
      destruct (RMap.E.eq_dec (VStr r) k) as [<-|N]; [rewrite E; exact S | auto].
Qed.

Lemma repair_one_ag : forall oldT oldM adds dels T r M m, tab_ok T -> iag T M m ->
  iag T (repair_one oldT oldM adds dels T r M) (repair_rone oldT oldM adds dels r m).
Proof.
  intros oldT oldM adds dels T r M m HT H. unfold repair_one, repair_rone.
  pose proof H as [H1 H2]. destruct (tid T r) as [i|] eqn:E.
  - rewrite (H1 r i E). destruct (RMap.find (VStr r) m) as [e|]; [| exact H].
    destruct (needs_index_repair r e adds dels); [| exact H].
    apply (iset_id_ag T M m r i); assumption.
  - rewrite (H2 r E). exact H.
Qed.

Lemma repair_one_bnd : forall oldT oldM adds dels T r M, ibnd T M -> ibnd T (repair_one oldT oldM adds dels T r M).
Proof.
  intros oldT oldM adds dels T r M H. unfold repair_one. destruct (tid T r); [| exact H].
  destruct (NMap.find n M) as [e|] eqn:E; [| exact H].
  destruct (needs_index_repair r e adds dels); [| exact H].
  intros i e' F. rewrite NMapF.add_o in F. destruct (NMap.E.eq_dec n i) as [<-|N].
  - exact (H _ _ E).
  - exact (H _ _ F).
Qed.

Fixpoint repair_maps (rs : list rel) (oldT : itab) (oldM : imap) (adds dels : db) (T : itab) (M : imap) : imap :=
  match rs with [] => M | r :: rest => repair_maps rest oldT oldM adds dels T (repair_one oldT oldM adds dels T r M) end.
Fixpoint repair_rmaps (rs : list rel) (oldT : itab) (oldM : imap) (adds dels : db) (m : rmap) : rmap :=
  match rs with [] => m | r :: rest => repair_rmaps rest oldT oldM adds dels (repair_rone oldT oldM adds dels r m) end.

Theorem repair_maps_ag : forall rs oldT oldM adds dels T M m, tab_ok T -> iag T M m -> ibnd T M ->
  iag T (repair_maps rs oldT oldM adds dels T M) (repair_rmaps rs oldT oldM adds dels m) /\ ibnd T (repair_maps rs oldT oldM adds dels T M).
Proof.
  induction rs as [|r rs IH]; intros oldT oldM adds dels T M m HT H B; [auto |].
  cbn [repair_maps repair_rmaps]. apply IH; [exact HT | apply repair_one_ag; assumption | apply repair_one_bnd, B].
Qed.

Theorem repair_rmaps_spec : forall rs oldT oldM adds dels m, source_ok oldT oldM -> rm_wf m ->
  map_delta rs oldT oldM m adds dels ->
  rm_wf (repair_rmaps rs oldT oldM adds dels m) /\
  (forall k f, In f (rm_get (repair_rmaps rs oldT oldM adds dels m) k) <-> In f (rm_get m k)) /\
  (forall k, StronglySorted flt (rm_get m k) -> StronglySorted flt (rm_get (repair_rmaps rs oldT oldM adds dels m) k)).
Proof.
  induction rs as [|r rs IH]; intros oldT oldM adds dels m Ho H D.
  { split; [exact H |]. split; [intros k f; reflexivity | auto]. }
  cbn [repair_rmaps].
  assert (D1 : map_delta [r] oldT oldM m adds dels) by
    (intros r' [<-|[]] f; apply D; left; reflexivity).
  destruct (repair_rone_spec _ _ _ _ _ _ Ho H D1) as [W1 [F1 S1]].
  assert (D2 : map_delta rs oldT oldM (repair_rone oldT oldM adds dels r m) adds dels).
  { intros r' Hr f. rewrite F1. apply D; right; exact Hr. }
  destruct (IH oldT oldM adds dels (repair_rone oldT oldM adds dels r m) Ho W1 D2) as [W [F S]].
  split; [exact W |]. split; [intros k f; rewrite F; apply F1 | intros k Hs; apply S, S1, Hs].
Qed.

Lemma source_ok_ag : forall T M m, iag T M m -> rm_wf m -> source_ok T M.
Proof.
  intros T M m A W r [fs [ix|]] E; [| exact I]. rewrite (ifind_ag _ _ _ _ A) in E. exact (W _ _ _ E).
Qed.

(** Replacing entries with roots and equivalent row views preserves the
    carried semantic witness, including its sorted derived relations. *)
Definition repair_ps rs oldT oldM adds dels ps := mk_pst (repair_rmaps rs oldT oldM adds dels (ps_map ps)) (ps_dirty ps).

Theorem repair_ps_ok : forall rs oldT oldM adds dels fuel p ps s P,
  source_ok oldT oldM -> pst_ok fuel p ps s -> keyed (ps_map ps) ->
  (match P with Some m => cinv p m ps | None => True end) ->
  map_delta rs oldT oldM (ps_map ps) adds dels ->
  pst_ok fuel p (repair_ps rs oldT oldM adds dels ps) s /\ keyed (ps_map (repair_ps rs oldT oldM adds dels ps)) /\
  (match P with Some m => cinv p m (repair_ps rs oldT oldM adds dels ps) | None => True end).
Proof.
  intros rs oldT oldM adds dels fuel p ps s P Ho Hp Hk Hc D.
  destruct (repair_rmaps_spec rs oldT oldM adds dels (ps_map ps) Ho (proj1 (proj2 Hp)) D) as [W [F S]].
  unfold repair_ps; cbn [ps_map ps_dirty].
  assert (A : forall Q d, agree_on Q (repair_rmaps rs oldT oldM adds dels (ps_map ps)) d <-> agree_on Q (ps_map ps) d).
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

End Repair.

Print Assumptions repair_ps_ok.

Lemma pst_next_rows : forall fuel p ps s r, pst_ok fuel p ps s -> In r (ip_nh (iplan_of p)) ->
  forall f, In f (rm_get (ps_map ps) (VStr r)) <-> In f s /\ fst f = r.
Proof.
  intros fuel p ps s r [_ [_ H]] Hr f. destruct (ps_dirty ps) as [ch|].
  - destruct H as [Sep [A _]]. apply A. intros C. exact (strata_sep_nh _ _ _ Sep C Hr).
  - apply H. exact I.
Qed.

Theorem carried_map_delta : forall fuel p before after s s' T M adds dels,
  pst_ok fuel p before s -> pst_ok fuel p after s' -> iag T M (ps_map before) ->
  adds = Rules.fresh s' s -> dels = Rules.fresh s s' ->
  map_delta (ip_nh (iplan_of p)) T M (ps_map after) adds dels.
Proof.
  intros fuel p before after s s' T M adds dels B A Ag -> -> r Hr f.
  rewrite (pst_next_rows _ _ _ _ _ A Hr).
  rewrite (ifind_ag _ _ _ _ Ag).
  change (ientry_facts (RMap.find (VStr r) (ps_map before))) with (rm_get (ps_map before) (VStr r)).
  rewrite (pst_next_rows _ _ _ _ _ B Hr).
  unfold rel_rows. rewrite !filter_In, !String.eqb_eq.
  rewrite (fresh_iff _ _ _ (proj1 A) (proj1 B)), (fresh_iff _ _ _ (proj1 B) (proj1 A)).
  destruct (in_dec fact_eq_dec f s); destruct (in_dec fact_eq_dec f s'); tauto.
Qed.

Print Assumptions patch_index_ok.
Print Assumptions carried_map_delta.

(** The whole state is a view of the current table roots. It captures no
    previous state or delta chain, and is materialized only for a snapshot. *)
Definition id_state_rows (rs : list rel) (T : itab) (M : imap) : db :=
  norm (flat_map (fun r => ientry_facts (ifind T M r)) rs).

(** Bind snapshot inputs before allocating its closure, so the closure
    cannot accidentally capture the previous [ist] through a projection. *)
Definition snapshot_rows (rs : list rel) (T : itab) (M : imap) : drows :=
  Rows (id_state_rows rs T M).

Theorem id_state_rows_spec : forall fuel p ps s ch T M,
  pst_ok fuel p ps s -> ps_dirty ps = Some ch -> iag T M (ps_map ps) ->
  id_state_rows (ip_nh (iplan_of p)) T M = s.
Proof.
  intros fuel p ps s ch T M H Hd A.
  pose proof H as [Ss [_ Hc]]. rewrite Hd in Hc. destruct Hc as [_ [_ [Hnh _]]].
  apply fsorted_unique; [apply norm_spec | exact Ss |]. intros f.
  unfold id_state_rows. rewrite (proj1 (norm_spec _)), in_flat_map. split.
  - intros [r [Hr Hf]]. unfold ientry_facts in Hf. rewrite (ifind_ag _ _ _ _ A) in Hf.
    change (In f (rm_get (ps_map ps) (VStr r))) in Hf.
    apply (pst_next_rows _ _ _ _ _ H Hr) in Hf. tauto.
  - intros Hf. exists (fst f). split; [apply Hnh, Hf |].
    unfold ientry_facts. rewrite (ifind_ag _ _ _ _ A).
    change (In f (rm_get (ps_map ps) (VStr (fst f)))).
    apply (pst_next_rows _ _ _ _ _ H (Hnh f Hf)). auto.
Qed.

Print Assumptions id_state_rows_spec.
