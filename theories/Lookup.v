(** * Lookup: on a sorted table, the search finds exactly the rows with the key

    [Gir.lookup_rows] is what the lookup's code computes on any table. On
    one sorted by its first column as far as the key can tell ([lookup_ok]:
    the rows below the key first, then those with it, then the others), it
    is the rows whose first column is the key, in their order. *)
From Stdlib Require Import List Bool Arith Lia.
From OC Require Import Types Order Expr Gir.
Import ListNotations.

(** [p] holds of a prefix of the rows, and of no other row. *)
Fixpoint parted (p : gv -> bool) (t : list gv) : bool :=
  match t with
  | [] => true
  | x :: r => if p x then parted p r else forallb (fun y => negb (p y)) r
  end.

Definition lookup_ok (k : gv) (t : list gv) : bool :=
  parted (first_below false k) t && parted (first_below true k) t.

Definition count (p : gv -> bool) (t : list gv) : nat := List.length (filter p t).

Lemma count_le : forall p t, (count p t <= List.length t)%nat.
Proof. intros p t. unfold count. induction t as [|x t IH]; cbn; [lia |]. destruct (p x); cbn; lia. Qed.

Lemma parted_nth : forall p t, parted p t = true ->
  forall i x, nth_error t i = Some x -> (p x = true <-> (i < count p t)%nat).
Proof.
  intros p. unfold count. induction t as [|y t IH]; intros H i x E; [destruct i; discriminate |].
  cbn [parted] in H. cbn [filter]. destruct (p y) eqn:Py.
  - destruct i as [|i]; cbn [nth_error] in E; cbn [List.length].
    + injection E as <-. rewrite Py. split; [lia | reflexivity].
    + rewrite (IH H i x E). lia.
  - rewrite forallb_forall in H.
    assert (F : filter p t = []).
    { clear IH E i x. induction t as [|z t IHt]; [reflexivity |]. cbn [filter].
      pose proof (H z (or_introl eq_refl)) as Z. apply negb_true_iff in Z. rewrite Z.
      apply IHt. intros w Hw. apply H. right. exact Hw. }
    rewrite F. cbn [List.length]. split; [| lia]. intros Px. exfalso.
    destruct i as [|i]; cbn [nth_error] in E.
    + injection E as <-. congruence.
    + apply nth_error_In in E. apply H in E. apply negb_true_iff in E. congruence.
Qed.

Lemma below_mono : forall k x, first_below false k x = true -> first_below true k x = true.
Proof.
  intros k x. unfold first_below. destruct x as [| | | | [|x0 l] | | | | | |]; try discriminate; [reflexivity |].
  destruct (dec x0), (dec k); try discriminate. destruct (value_cmp _ _); intros H; congruence.
Qed.

(** The rows with the key are those between the two counts. *)
Theorem lookup_window : forall k t, lookup_ok k t = true ->
  let a := count (first_below false k) t in let b := count (first_below true k) t in
  (a <= b)%nat /\ filter (key_is k) t = firstn (b - a) (skipn a t).
Proof.
  intros k t H. unfold lookup_ok in H. apply andb_true_iff in H as [H1 H2]. cbn zeta. unfold count.
  induction t as [|x t IH]; [split; [cbn; lia | reflexivity] |].
  cbn [parted] in H1, H2. cbn [filter]. unfold key_is at 1.
  destruct (first_below false k x) eqn:E1.
  - rewrite (below_mono _ _ E1) in *. cbn [andb negb List.length skipn]. destruct (IH H1 H2) as [L E].
    split; [lia |]. exact E.
  - assert (F1 : filter (first_below false k) t = []).
    { clear - H1. rewrite forallb_forall in H1. induction t as [|z t IHt]; [reflexivity |]. cbn [filter].
      pose proof (H1 z (or_introl eq_refl)) as Z. apply negb_true_iff in Z. rewrite Z.
      apply IHt. intros w Hw. apply H1. right. exact Hw. }
    assert (P1 : parted (first_below false k) t = true).
    { clear - H1. induction t as [|z t IHt]; [reflexivity |]. cbn [parted forallb] in *.
      apply andb_true_iff in H1 as [Hz Ht]. apply negb_true_iff in Hz. rewrite Hz. exact Ht. }
    rewrite F1. cbn [List.length skipn]. destruct (first_below true k x) eqn:E2; cbn [andb negb].
    + destruct (IH P1 H2) as [_ E]. rewrite F1 in E. cbn [List.length skipn] in E. rewrite !Nat.sub_0_r in *.
      split; [cbn; lia |]. cbn [List.length firstn]. rewrite E. reflexivity.
    + assert (P2 : parted (first_below true k) t = true).
      { clear - H2. induction t as [|z t IHt]; [reflexivity |]. cbn [parted forallb] in *.
        apply andb_true_iff in H2 as [Hz Ht]. apply negb_true_iff in Hz. rewrite Hz. exact Ht. }
      assert (F2 : filter (first_below true k) t = []).
      { clear - H2. rewrite forallb_forall in H2. induction t as [|z t IHt]; [reflexivity |]. cbn [filter].
        pose proof (H2 z (or_introl eq_refl)) as Z. apply negb_true_iff in Z. rewrite Z.
        apply IHt. intros w Hw. apply H2. right. exact Hw. }
      destruct (IH P1 P2) as [_ E]. rewrite F1, F2 in E. rewrite F2. cbn in *. split; [lia | exact E].
Qed.

(** ** The searches, on any table *)

Lemma row_sat_some : forall p t i, row_sat p t i = true -> i < length t.
Proof. intros p t i H. unfold row_sat in H. destruct (nth_error t i) eqn:E; [| discriminate]. apply nth_error_Some. congruence. Qed.

Lemma div2_le : forall n, 2 * Nat.div2 n <= n <= 2 * Nat.div2 n + 1.
Proof. intros n. pose proof (Nat.div2_odd n) as H. destruct (Nat.odd n); cbn [Nat.b2n] in H; lia. Qed.

Lemma lk_halve_bounds : forall sat f n lo, n <= f ->
  let r := lk_halve f sat lo n in
  snd r <= 1 /\ (snd r = 0 -> n = 0) /\ lo <= fst r /\ fst r + snd r <= lo + n /\ (fst r = lo \/ sat (fst r) = true).
Proof.
  intros sat. induction f as [|f IH]; intros n lo H; cbn zeta; cbn [lk_halve].
  - cbn [fst snd]. assert (n = 0) by lia. subst n. intuition lia.
  - pose proof (div2_le n) as D. destruct (Nat.eqb_spec (Nat.div2 n) 0) as [Z|NZ]; [cbn [fst snd]; intuition lia |].
    destruct (sat (lo + Nat.div2 n)) eqn:S.
    + destruct (IH (n - Nat.div2 n) (lo + Nat.div2 n) ltac:(lia)) as [A [B [C [D1 D2]]]].
      repeat split; try lia. right. destruct D2 as [->|D2]; assumption.
    + destruct (IH (n - Nat.div2 n) lo ltac:(lia)) as [A [B [C [D1 D2]]]]. repeat split; try lia. exact D2.
Qed.

Lemma lk_search_bounds : forall sat f lo hi, lo <= hi -> lo <= lk_search f sat lo hi <= hi.
Proof.
  intros sat. induction f as [|f IH]; intros lo hi H; cbn [lk_search]; [lia |].
  destruct (Nat.ltb_spec lo hi) as [L|L]; [| lia]. pose proof (div2_le (lo + hi)) as D.
  destruct (sat _); [pose proof (IH (S (Nat.div2 (lo + hi))) hi ltac:(lia)) | pose proof (IH lo (Nat.div2 (lo + hi)) ltac:(lia))]; lia.
Qed.

Lemma lk_first_bounds : forall sat len, lk_first sat len <= len.
Proof.
  intros sat len. destruct (lk_halve_bounds sat len len 0 (le_n _)) as [A [B [C [D _]]]]. unfold lk_first. cbn zeta.
  destruct (Nat.eqb_spec (snd (lk_halve len sat 0 len)) 0); [lia |]. destruct (sat _); lia.
Qed.

Lemma lk_run_bounds : forall p t d a c, a + S c <= length t ->
  let r := lk_run d (row_sat p t) (length t) a c in 1 <= r /\ a + r <= length t.
Proof.
  intros p t. induction d as [|d IH]; intros a c H; cbn zeta; cbn [lk_run];
    (destruct (row_sat p t (a + S c)) eqn:S; [| lia]); apply row_sat_some in S.
  - destruct (lk_halve_bounds (row_sat p t) (length t - (a + Datatypes.S c)) (length t - (a + Datatypes.S c)) (a + Datatypes.S c) (le_n _))
      as [A [B [C [D _]]]]. lia.
  - apply IH. lia.
Qed.

Lemma lookup_first_le : forall k t, lookup_first k t <= length t.
Proof.
  intros k t. unfold lookup_first. cbn zeta.
  destruct k; try apply lk_first_bounds. apply lk_search_bounds. lia.
Qed.

Lemma lookup_count_le : forall k t, lookup_first k t + lookup_count k t <= length t.
Proof.
  intros k t. pose proof (lookup_first_le k t). unfold lookup_count. cbn zeta.
  destruct (row_sat (key_is k) t (lookup_first k t)) eqn:S; [| lia]. apply row_sat_some in S.
  apply lk_run_bounds. lia.
Qed.

(** ** On a sorted table *)

Section Sorted.
  Variables (k : gv) (t : list gv).
  Hypothesis Hok : lookup_ok k t = true.
  Let a := count (first_below false k) t.
  Let b := count (first_below true k) t.
  Let lt := row_sat (first_below false k) t.
  Let eq := row_sat (key_is k) t.

  Lemma lt_is : forall i, i < length t -> (lt i = true <-> i < a).
  Proof.
    intros i Hi. unfold lt, row_sat. destruct (nth_error t i) as [x|] eqn:E; [| apply nth_error_None in E; lia].
    unfold lookup_ok in Hok. apply andb_true_iff in Hok as [H _]. exact (parted_nth _ t H i x E).
  Qed.

  Lemma eq_is : forall i, i < length t -> (eq i = true <-> a <= i < b).
  Proof.
    intros i Hi. unfold eq, row_sat. destruct (nth_error t i) as [x|] eqn:E; [| apply nth_error_None in E; lia].
    unfold lookup_ok in Hok. apply andb_true_iff in Hok as [H1 H2].
    pose proof (parted_nth _ t H1 i x E) as A. pose proof (parted_nth _ t H2 i x E) as B. fold a in A. fold b in B.
    unfold key_is. destruct (first_below true k x), (first_below false k x); cbn [andb negb]; split; intros Q;
      try discriminate; destruct A as [A1 A2], B as [B1 B2];
      try (assert (~ i < a) by (intros Z; apply A2 in Z; discriminate); specialize (B1 eq_refl); lia);
      try (specialize (A1 eq_refl); lia); try reflexivity;
      try (assert (Z : i < b) by lia; apply B2 in Z; discriminate).
  Qed.

  Lemma ab_len : a <= b <= length t.
  Proof. split; [exact (proj1 (lookup_window k t Hok)) | apply count_le]. Qed.

  (** Halving over rows that stop passing at [e]: the last that passes. *)
  Lemma halve_last : forall sat e f n lo, (forall i, lo <= i < lo + n -> (sat i = true <-> i < e)) ->
    n <= f -> lo < e <= lo + n -> fst (lk_halve f sat lo n) = e - 1.
  Proof.
    intros sat e. induction f as [|f IH]; intros n lo H Hf He; cbn [lk_halve]; [cbn [fst]; lia |].
    pose proof (div2_le n) as D. destruct (Nat.eqb_spec (Nat.div2 n) 0) as [Z|NZ]; [cbn [fst]; lia |].
    destruct (sat (lo + Nat.div2 n)) eqn:S.
    - apply H in S; [| lia]. apply IH; try lia. intros i Hi. apply H. lia.
    - assert (~ lo + Nat.div2 n < e) by (intros Z; apply H in Z; [congruence | lia]).
      apply IH; try lia. intros i Hi. apply H. lia.
  Qed.

  Lemma first_is_a : lk_first lt (length t) = a.
  Proof.
    pose proof ab_len as AB. unfold lk_first. cbn zeta.
    destruct (lk_halve_bounds lt (length t) (length t) 0 (le_n _)) as [A [B [C [D E]]]].
    destruct (Nat.eq_dec a 0) as [Z|NZ].
    - assert (F : forall i, lt i = false).
      { intros i. destruct (lt i) eqn:S; [| reflexivity]. pose proof (row_sat_some _ _ _ S) as L. apply (lt_is i L) in S. lia. }
      rewrite !F in *. destruct E as [E|E]; [| discriminate]. rewrite E, Z. destruct (Nat.eqb _ 0); reflexivity.
    - assert (R : fst (lk_halve (length t) lt 0 (length t)) = a - 1) by (apply halve_last; [intros i Hi; apply lt_is; lia | lia | lia]).
      destruct (Nat.eqb_spec (snd (lk_halve (length t) lt 0 (length t))) 0) as [Q|Q]; [apply B in Q; lia |].
      rewrite R. rewrite (proj2 (lt_is (a - 1) ltac:(lia)) ltac:(lia)). lia.
  Qed.

  Lemma search_is_a : forall f lo hi, hi - lo <= f -> lo <= a <= hi -> hi <= length t -> lk_search f lt lo hi = a.
  Proof.
    induction f as [|f IH]; intros lo hi Hf Ha Hh; cbn [lk_search]; [lia |].
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| lia]. pose proof (div2_le (lo + hi)) as D.
    destruct (lt (Nat.div2 (lo + hi))) eqn:S.
    - apply lt_is in S; [| lia]. apply IH; lia.
    - assert (~ Nat.div2 (lo + hi) < a) by (intros Z; apply lt_is in Z; [congruence | lia]). apply IH; lia.
  Qed.

  Lemma run_is : forall d c, a + c < b -> lk_run d eq (length t) a c = b - a.
  Proof.
    pose proof ab_len as AB. induction d as [|d IH]; intros c H; cbn [lk_run]; destruct (eq (a + S c)) eqn:E;
      try (pose proof (row_sat_some _ _ _ E) as L; apply (eq_is _ L) in E);
      try (assert (~ a + S c < b) by (intros Z; assert (L : a + S c < length t) by lia;
             rewrite (proj2 (eq_is _ L) ltac:(lia)) in E; discriminate); lia).
    - rewrite (halve_last eq b); [lia | | lia | lia]. intros i Hi. rewrite eq_is by lia. lia.
    - apply IH. lia.
  Qed.

  Theorem lookup_rows_filter : lookup_rows k t = filter (key_is k) t.
  Proof.
    pose proof ab_len as AB. unfold lookup_rows.
    assert (F : lookup_first k t = a).
    { unfold lookup_first. fold lt. cbn zeta. rewrite first_is_a, (search_is_a (length t) 0 (length t)) by lia. destruct k; reflexivity. }
    rewrite F. rewrite (proj2 (lookup_window k t Hok)). fold a b. f_equal. unfold lookup_count. cbn zeta. rewrite F. fold eq.
    destruct (eq a) eqn:E.
    - pose proof (row_sat_some _ _ _ E) as L. apply (eq_is _ L) in E. apply run_is. lia.
    - destruct (Nat.lt_ge_cases a b) as [L|L]; [| lia]. rewrite (proj2 (eq_is a ltac:(lia)) ltac:(lia)) in E. discriminate.
  Qed.
End Sorted.

Print Assumptions lookup_rows_filter.
