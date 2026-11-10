(** * Materializing immutable table roots only when rows are requested

    A search-ordered tree is listed in one traversal after checking its key
    order. For other trees, enumerate keys and read through the index, so an
    unreachable bucket is never exposed. Indexed reads do not call this. *)
From Stdlib Require Import List String Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety.
Import ListNotations.

Fixpoint tree_keys (t : ixt) : list value :=
  match t with IxLeaf => [] | IxNode l k _ r => k :: tree_keys l ++ tree_keys r end.

Fixpoint index_keys (ix : kindex) : list value :=
  match ix with
  | IxTree t rest => tree_keys t ++ map fst rest
  | IxRuns runs => map fst runs
  | IxCols base _ => index_keys base
  end.

Lemma tree_find_key : forall t k f, In f (ixt_find k t) -> In k (tree_keys t).
Proof.
  induction t as [|l IHl key fs r IHr]; intros k f H; [destruct H |].
  cbn [ixt_find] in H. cbn [tree_keys]. destruct (value_cmp k key) eqn:E.
  - apply value_cmp_eq in E. left. symmetry. exact E.
  - right. apply in_or_app. left. eapply IHl; exact H.
  - right. apply in_or_app. right. eapply IHr; exact H.
Qed.

Lemma runs_find_key : forall runs k f, In f (runs_find k runs) -> In k (map fst runs).
Proof.
  intros runs k f H. apply runs_find_spec in H as [fs [H _]].
  apply in_map_iff. exists (k, fs). auto.
Qed.

Lemma index_find_key : forall ix k f, In f (kix_find k ix) -> In k (index_keys ix).
Proof.
  induction ix as [t rest|runs|base IH more]; intros k f H; cbn [kix_find index_keys] in *.
  - apply in_app_or in H as [H|H]; apply in_or_app.
    + left. eapply tree_find_key; exact H.
    + right. eapply runs_find_key; exact H.
  - eapply runs_find_key; exact H.
  - eapply IH; exact H.
Qed.

Fixpoint tree_runs (t : ixt) (tail : list (value * db)) : list (value * db) :=
  match t with
  | IxLeaf => tail
  | IxNode l k fs r => tree_runs l ((k, fs) :: tree_runs r tail)
  end.

Lemma tree_runs_eq : forall t tail, tree_runs t tail = inorder t ++ tail.
Proof.
  induction t as [|l IHl k fs r IHr]; intros tail; [reflexivity |].
  cbn [tree_runs inorder]. rewrite IHl, IHr, <- app_assoc. reflexivity.
Qed.

Lemma flat_runs_find : forall rs f,
  In f (flat_map (@snd value db) rs) <-> exists k, In f (runs_find k rs).
Proof.
  intros rs f. rewrite in_flat_map. split.
  - intros [[k fs] [H F]]. exists k. apply runs_find_spec. exists fs. auto.
  - intros [k H]. apply runs_find_spec in H as [fs [H F]]. exists (k,fs). auto.
Qed.

Lemma flat_tree_find : forall t f, StronglySorted klt (inorder t) ->
  In f (flat_map (@snd value db) (inorder t)) <-> exists k, In f (ixt_find k t).
Proof.
  intros t f S. rewrite in_flat_map. split.
  - intros [[k fs] [H F]]. exists k. apply (ixt_find_spec t k f S). exists fs. auto.
  - intros [k H]. apply (ixt_find_spec t k f S) in H as [fs [H F]]. exists (k,fs). auto.
Qed.

Fixpoint index_listing (ix : kindex) : db :=
  match ix with
  | IxTree t rest =>
      let runs := tree_runs t [] in
      if keys_sorted runs then flat_map (@snd value db) runs ++ flat_map (@snd value db) rest
      else flat_map (fun k => kix_find k ix) (index_keys ix)
  | IxRuns runs => flat_map (@snd value db) runs
  | IxCols base _ => index_listing base
  end.

Lemma index_listing_spec : forall ix f,
  In f (index_listing ix) <-> exists k, In f (kix_find k ix).
Proof.
  induction ix as [t rest|runs|base IH more]; intros f; cbn [index_listing].
  - rewrite tree_runs_eq, app_nil_r. destruct (keys_sorted (inorder t)) eqn:S.
    + apply keys_sorted_ok in S. rewrite in_app_iff, (flat_tree_find t f S), flat_runs_find.
      cbn [kix_find]. setoid_rewrite in_app_iff. firstorder.
    + rewrite in_flat_map. split.
      * intros [k [_ H]]. exists k. exact H.
      * intros [k H]. exists k. split; [eapply index_find_key; exact H | exact H].
  - apply flat_runs_find.
  - apply IH.
Qed.

Definition index_rows (ix : kindex) : db := norm (index_listing ix).

Theorem index_rows_in : forall fs ix, kix_ok fs ix -> forall f,
  In f (index_rows ix) <-> In f fs.
Proof.
  intros fs ix [H _] f. unfold index_rows.
  rewrite (proj1 (norm_spec _)), index_listing_spec. split.
  - intros [k I]. apply H in I. tauto.
  - intros I. exists (first_key f). apply H. auto.
Qed.

Print Assumptions index_rows_in.
