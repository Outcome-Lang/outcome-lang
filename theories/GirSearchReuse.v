(** Reusing binary-search observations across changes to other columns.
    This is the actual GIR search, including failure and fuel exhaustion;
    no sortedness assumption is needed. The native adapter's stamps and
    immutable snapshots must establish the equal ordered-column premise. *)
From Stdlib Require Import List.
From OC Require Import Gir.
Import ListNotations.

Theorem gbs_observations : forall fuel below below' old current lo hi,
  map below old = map below' current ->
  gbs fuel below old lo hi = gbs fuel below' current lo hi.
Proof.
  induction fuel as [|fuel IH]; intros below below' old current lo hi H;
    [reflexivity|].
  cbn [gbs]. destruct (Nat.ltb lo hi); [|reflexivity].
  set (m := Nat.div2 (lo + hi)).
  pose proof (f_equal (fun xs => nth_error xs m) H) as Hnth.
  cbn beta in Hnth.
  rewrite !nth_error_map in Hnth.
  destruct (nth_error old m) as [x|];
    destruct (nth_error current m) as [y|]; cbn in Hnth;
    try discriminate; [|reflexivity].
  injection Hnth as E. rewrite E.
  destruct (below' y); apply IH; exact H.
Qed.

Definition pack_nonempty_rows (rows : list (gv * list gv)) : list gv :=
  map (fun r => GT (fst r :: snd r)) rows.

Lemma first_column_observations : forall upper key old current,
  map fst old = map fst current ->
  map (first_below upper key) (pack_nonempty_rows old) =
  map (first_below upper key) (pack_nonempty_rows current).
Proof.
  intros upper key old current H. unfold pack_nonempty_rows.
  transitivity (map (fun k => first_below upper key (GT [k])) (map fst old)).
  - rewrite !map_map. reflexivity.
  - rewrite H. rewrite !map_map. reflexivity.
Qed.

Theorem gbs_first_columns : forall fuel upper key old current lo hi,
  map fst old = map fst current ->
  gbs fuel (first_below upper key) (pack_nonempty_rows old) lo hi =
  gbs fuel (first_below upper key) (pack_nonempty_rows current) lo hi.
Proof.
  intros. apply gbs_observations. apply first_column_observations. assumption.
Qed.

Print Assumptions gbs_observations.
Print Assumptions gbs_first_columns.
