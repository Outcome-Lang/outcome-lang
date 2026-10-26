(** * TickLimit: what a sandboxed server checks, and the bound it enforces.

    A sandboxed server limits the inputs of a tick and the size of its state
    ([within]); [tick_cost] then bounds every tick's cost, and [sandbox_tick]
    says that running [CostTick.tick_b] with that bound as its budget gives
    exactly [tick]'s result: a tick never runs out.

    The bound is computed exactly, over binary naturals ([tick_costN],
    extracted to Zarith integers): with machine integers, a polynomial in a
    large quota could overflow. [tick_costN_eq] shows it is [tick_cost]. *)

From Stdlib Require Import ZArith NArith String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination Counts Cost Bound TickBound
  CostEval CostBody CostRule CostTick.
Import ListNotations.

(** ** The checks *)

Definition within (d : db) (N A S L : nat) : bool :=
  Nat.leb (length d) N && Nat.leb (amax d) A && Nat.leb (dsize d) S && Nat.leb (nmax d) L.

Lemma within_spec : forall d N A S L, within d N A S L = true ->
  length d <= N /\ amax d <= A /\ dsize d <= S /\ nmax d <= L.
Proof.
  intros d N A S L H. unfold within in H. repeat rewrite andb_true_iff in H.
  destruct H as [[[H1 H2] H3] H4]. apply Nat.leb_le in H1, H2, H3, H4. auto.
Qed.

(** A tick on inputs and a state within the limits, run with the bound as its
    budget, finishes with exactly [tick]'s result. *)
Theorem sandbox_tick : forall fuel p st inp Nin Nst A S L W,
  wf_prog p = true -> StronglySorted flt st ->
  within inp Nin A S L = true -> within st Nst A S L = true ->
  tick_cost p (Nin + Nst) A S L = Some W ->
  exists b', tick_b fuel p st inp W = ROk (tick fuel p st inp) b'.
Proof.
  intros fuel p st inp Nin Nst A S L W Hwf Hst Hi Hs Hc.
  destruct (within_spec _ _ _ _ _ Hi) as [L1 [A1 [S1 N1]]].
  destruct (within_spec _ _ _ _ _ Hs) as [L2 [A2 [S2 N2]]].
  destruct (tick_b_le fuel p st inp (Nin + Nst) A S L W Hwf Hst ltac:(lia) A1 A2 S1 S2 N1 N2 Hc)
    as [c [Hcost Hle]].
  exists (W - c). rewrite Hcost. unfold run.
  replace (Nat.leb c W) with true by (symmetry; apply Nat.leb_le; exact Hle). reflexivity.
Qed.

(** ** The state after a tick, from what it gained and lost

    A server knows how many facts its state has and gets each tick's new
    state as the facts it gained ([fresh new old]) and lost ([fresh old
    new]), so it checks the quota from those alone: [step_length] keeps the
    count, and [within_next] says the new state is within the limits when the
    old one was, the count is, and every fact gained is. *)

Lemma fresh_nodup : forall a b, NoDup a -> NoDup (fresh a b).
Proof.
  induction a as [|x a IHa]; intros b Ha; [constructor |].
  inversion Ha as [|x' a' Hx Ha']; subst.
  induction b as [|y b IHb]; [exact Ha |].
  change (fresh (x :: a) (y :: b)) with
    (match fact_cmp x y with
     | Lt => x :: fresh a (y :: b) | Eq => fresh a b | Gt => fresh (x :: a) b end).
  destruct (fact_cmp x y).
  - apply IHa. exact Ha'.
  - constructor; [| apply IHa; exact Ha']. intros H. apply Hx. eapply fresh_incl. exact H.
  - exact IHb.
Qed.

Definition memb (b : db) (f : fact) : bool := if in_dec fact_eq_dec f b then true else false.

Lemma filter_split_length : forall (q : fact -> bool) l,
  length l = length (filter q l) + length (filter (fun x => negb (q x)) l).
Proof. intros q l. induction l as [|x l IH]; simpl; [reflexivity |]. destruct (q x); simpl; lia. Qed.

Lemma same_length : forall a b : db, NoDup a -> NoDup b -> (forall f, In f a <-> In f b) -> length a = length b.
Proof.
  intros a b Ha Hb H. apply Nat.le_antisymm; apply NoDup_incl_length; auto; intros f Hf; apply H; exact Hf.
Qed.

Lemma fresh_length : forall a b, StronglySorted flt a -> StronglySorted flt b ->
  length (fresh a b) = length (filter (fun x => negb (memb b x)) a).
Proof.
  intros a b Sa Sb. apply same_length.
  - apply fresh_nodup, sorted_nodup, Sa.
  - apply NoDup_filter, sorted_nodup, Sa.
  - intros f. rewrite filter_In. unfold memb. split.
    + intros Hf. split; [eapply fresh_incl; exact Hf |].
      destruct (in_dec fact_eq_dec f b) as [Hb|Hb]; [| reflexivity].
      exfalso. exact (fresh_sound a b f Sa Sb Hf Hb).
    + intros [Hf Hn]. destruct (in_dec fact_eq_dec f b) as [Hb|Hb]; [discriminate |].
      apply fresh_complete; assumption.
Qed.

Theorem step_length : forall old new, StronglySorted flt old -> StronglySorted flt new ->
  length new = length old + length (fresh new old) - length (fresh old new).
Proof.
  intros old new So Sn.
  rewrite (fresh_length new old Sn So), (fresh_length old new So Sn).
  assert (E : length (filter (memb new) old) = length (filter (memb old) new)).
  { apply same_length; [apply NoDup_filter, sorted_nodup, So | apply NoDup_filter, sorted_nodup, Sn |].
    intros f. rewrite !filter_In. unfold memb.
    destruct (in_dec fact_eq_dec f new), (in_dec fact_eq_dec f old); intuition congruence. }
  pose proof (filter_split_length (memb new) old). pose proof (filter_split_length (memb old) new). lia.
Qed.

(** The limits on single facts. *)
Definition fits (d : db) (A S L : nat) : bool := Nat.leb (amax d) A && Nat.leb (dsize d) S && Nat.leb (nmax d) L.

Theorem within_next : forall old new N A S L, StronglySorted flt old -> StronglySorted flt new ->
  within old N A S L = true -> fits (fresh new old) A S L = true -> length new <= N ->
  within new N A S L = true.
Proof.
  intros old new N A S L So Sn Hw Hf Hn.
  destruct (within_spec _ _ _ _ _ Hw) as [_ [A1 [S1 L1]]].
  unfold fits in Hf. repeat rewrite andb_true_iff in Hf. destruct Hf as [[A2 S2] L2].
  apply Nat.leb_le in A2, S2, L2.
  assert (Hin : forall f, In f new -> In f old \/ In f (fresh new old)).
  { intros f Hf. destruct (in_dec fact_eq_dec f old) as [Ho|Ho]; [left; exact Ho | right].
    apply fresh_complete; assumption. }
  unfold within. repeat rewrite andb_true_iff. repeat split; apply Nat.leb_le.
  - exact Hn.
  - apply amax_le. intros f Hf. destruct (Hin f Hf) as [H|H]; pose proof (amax_in _ _ H); lia.
  - apply dsize_le. intros f v Hf Hv. destruct (Hin f Hf) as [H|H]; pose proof (dsize_in _ _ v H Hv); lia.
  - apply nmax_le. intros f Hf. destruct (Hin f Hf) as [H|H]; pose proof (nmax_in _ _ H); lia.
Qed.

(** ** The bound, exactly *)

Local Open Scope N_scope.

Fixpoint bevalN (sg : nat -> N) (p : bexp) : N :=
  match p with
  | BC k => N.of_nat k
  | BV i => sg i
  | BAdd p q => bevalN sg p + bevalN sg q
  | BMul p q => bevalN sg p * bevalN sg q
  | BMax p q => N.max (bevalN sg p) (bevalN sg q)
  end.

Lemma bevalN_eq : forall p sgN sg, (forall i, sgN i = N.of_nat (sg i)) ->
  bevalN sgN p = N.of_nat (beval sg p).
Proof.
  induction p; intros sgN sg H; simpl; auto; rewrite (IHp1 sgN sg H), (IHp2 sgN sg H);
    [rewrite Nat2N.inj_add | rewrite Nat2N.inj_mul | rewrite Nat2N.inj_max]; reflexivity.
Qed.

Definition sg2N (S n : N) : nat -> N := fun i => if Nat.eqb i 0 then S else n.

Lemma sg2N_eq : forall S n i, sg2N (N.of_nat S) (N.of_nat n) i = N.of_nat (sg2 S n i).
Proof. intros. unfold sg2N, sg2. destruct (Nat.eqb i 0); reflexivity. Qed.

Lemma bevalN_sg2 : forall p S n, bevalN (sg2N (N.of_nat S) (N.of_nat n)) p = N.of_nat (beval (sg2 S n) p).
Proof. intros. apply bevalN_eq. apply sg2N_eq. Qed.

Definition sumN (l : list N) : N := fold_right N.add 0 l.

Lemma sumN_eq : forall A (f : A -> nat) (g : A -> N) l, (forall a, g a = N.of_nat (f a)) ->
  sumN (map g l) = N.of_nat (list_sum (map f l)).
Proof.
  induction l as [|a l IH]; intros H; simpl; [reflexivity |].
  rewrite IH, H by exact H. rewrite Nat2N.inj_add. reflexivity.
Qed.

Definition gcountN (rs : list rule) (nB : N) : N :=
  sumN (map (fun r => nB ^ N.of_nat (npos (body r))) (filter generative rs)).

Lemma gcountN_eq : forall rs n, gcountN rs (N.of_nat n) = N.of_nat (gcount rs n).
Proof. intros. unfold gcountN, gcount. apply sumN_eq. intros r. rewrite Nat2N.inj_pow. reflexivity. Qed.

Definition ucountN (rs : list rule) (nB aB : N) : N :=
  nB + gcountN rs nB +
  sumN (map (fun r => (aB * nB + N.of_nat (hmax rs) * gcountN rs nB + N.of_nat (length (consts rs)))
                      ^ N.of_nat (length (head_args r)))
            (filter (fun r => negb (generative r)) rs)).

Lemma ucountN_eq : forall rs n a, ucountN rs (N.of_nat n) (N.of_nat a) = N.of_nat (ucount rs n a).
Proof.
  intros. unfold ucountN, ucount. rewrite gcountN_eq.
  rewrite (sumN_eq _ (fun r => ((a * n + hmax rs * gcount rs n + length (consts rs)) ^ length (head_args r))%nat)).
  - lia.
  - intros r. rewrite Nat2N.inj_pow. f_equal. lia.
Qed.

Definition usizeN (rs : list rule) (H : bexp) (S n : N) : N :=
  N.max S (N.max (bevalN (sg2N S n) H) (N.of_nat (vmax (consts rs)))).

Lemma usizeN_eq : forall rs H S n, usizeN rs H (N.of_nat S) (N.of_nat n) = N.of_nat (usize rs H S n).
Proof. intros. unfold usizeN, usize. rewrite bevalN_sg2, !Nat2N.inj_max. reflexivity. Qed.

Definition ncountN (rs : list rule) (n : N) : N := sumN (map (fun r => n ^ N.of_nat (npos (body r))) rs).

Lemma ncountN_eq : forall rs n, ncountN rs (N.of_nat n) = N.of_nat (ncount rs n).
Proof. intros. unfold ncountN, ncount. apply sumN_eq. intros r. rewrite Nat2N.inj_pow. reflexivity. Qed.

Definition fboundN (L A sz : N) : N := L + (1 + A * (1 + sz)).

Lemma fboundN_eq : forall L A sz, fboundN (N.of_nat L) (N.of_nat A) (N.of_nat sz) = N.of_nat (fbound L A sz).
Proof. intros. unfold fboundN, fbound. lia. Qed.

Definition rsumN (sg : nat -> N) (cs : list bexp) : N := sumN (map (bevalN sg) cs).

Definition round_costN (rs : list rule) (cs : list bexp) (L A sz Nn : N) : N :=
  rsumN (sg2N sz Nn) cs + ncountN rs Nn +
  ncountN rs Nn * (1 + (ncountN rs Nn + Nn) * (1 + fboundN L A sz)) + (ncountN rs Nn + Nn + Nn).

Lemma round_costN_eq : forall rs cs L A sz n,
  round_costN rs cs (N.of_nat L) (N.of_nat A) (N.of_nat sz) (N.of_nat n) = N.of_nat (round_cost rs cs L A sz n).
Proof.
  intros. unfold round_costN, round_cost, rsumN, rsum.
  rewrite (sumN_eq _ (beval (sg2 sz n))) by (intro c; apply bevalN_sg2).
  rewrite ncountN_eq, fboundN_eq. lia.
Qed.

Fixpoint scostN (ss : list (list rule)) (n a sz L : N) : option N :=
  match ss with
  | [] => Some 0
  | s :: ss' =>
      match rules_cost s, gsize s with
      | Some cs, Some H =>
          let U := ucountN s n a in
          let Su := usizeN s H sz n in
          let R := round_costN s cs (N.max L (N.of_nat (hname s))) (N.max a (N.of_nat (hmax s))) Su U in
          match scostN ss' U (N.max a (N.of_nat (hmax s))) Su (N.max L (N.of_nat (hname s))) with
          | Some t => Some (N.of_nat (ro_cost s) + (U + 1) * R + t)
          | None => None
          end
      | _, _ => None
      end
  end.

Lemma scostN_eq : forall ss n a sz L,
  scostN ss (N.of_nat n) (N.of_nat a) (N.of_nat sz) (N.of_nat L) = option_map N.of_nat (scost ss n a sz L).
Proof.
  induction ss as [|s ss IH]; intros; cbn [scostN scost]; [reflexivity |].
  destruct (rules_cost s) as [cs|]; [| reflexivity]. destruct (gsize s) as [H|]; [| reflexivity].
  rewrite ucountN_eq, usizeN_eq, <- !Nat2N.inj_max, round_costN_eq, IH.
  destruct (scost ss _ _ _ _); [| reflexivity]. cbn [option_map]. f_equal. lia.
Qed.

Fixpoint sboundN (ss : list (list rule)) (n a S : N) : option (N * N * N) :=
  match ss with
  | [] => Some (n, a, S)
  | s :: ss' =>
      match gsize s with
      | None => None
      | Some H => sboundN ss' (ucountN s n a) (N.max a (N.of_nat (hmax s))) (usizeN s H S n)
      end
  end.

Lemma sboundN_eq : forall ss n a S,
  sboundN ss (N.of_nat n) (N.of_nat a) (N.of_nat S) =
  option_map (fun t => let '(x, y, z) := t in (N.of_nat x, N.of_nat y, N.of_nat z)) (sbound ss n a S).
Proof.
  induction ss as [|s ss IH]; intros; cbn [sboundN sbound]; [reflexivity |].
  destruct (gsize s) as [H|]; [| reflexivity].
  rewrite ucountN_eq, usizeN_eq, <- Nat2N.inj_max. apply IH.
Qed.

Fixpoint snamesN (ss : list (list rule)) (L : N) : N :=
  match ss with [] => L | s :: ss' => snamesN ss' (N.max L (N.of_nat (hname s))) end.

Definition tick_costN (p : prog) (Nn A S L : N) : option N :=
  match scostN (strata p) Nn A S L, sboundN (strata p) Nn A S, rules_cost (next_rules p), nsize (next_rules p) with
  | Some T, Some (n, a, s), Some cs, Some Hn =>
      let X := ncountN (next_rules p) n in
      Some (Nn * (1 + Nn * (1 + fboundN L A S)) + T + n * (N.of_nat (role_cost (decls p)) + 1) +
            (rsumN (sg2N s n) cs + ncountN (next_rules p) n) +
            X * (1 + X * (1 + fboundN (N.of_nat (hname (next_rules p))) (N.of_nat (hmax (next_rules p)))
                                      (bevalN (sg2N s n) Hn))))
  | _, _, _, _ => None
  end.

(** The exact bound is the bound. *)
Theorem tick_costN_eq : forall p Nn A S L,
  tick_costN p (N.of_nat Nn) (N.of_nat A) (N.of_nat S) (N.of_nat L) = option_map N.of_nat (tick_cost p Nn A S L).
Proof.
  intros. unfold tick_costN, tick_cost. rewrite scostN_eq, sboundN_eq.
  destruct (scost (strata p) Nn A S L) as [T|]; [| reflexivity].
  destruct (sbound (strata p) Nn A S) as [[[n a] s]|]; [| reflexivity].
  destruct (rules_cost (next_rules p)) as [cs|]; [| reflexivity].
  destruct (nsize (next_rules p)) as [Hn|]; [| reflexivity].
  cbn [option_map]. f_equal. unfold rsumN.
  rewrite (sumN_eq _ (beval (sg2 s n))) by (intro c; apply bevalN_sg2).
  rewrite ncountN_eq, bevalN_sg2, !fboundN_eq. unfold rsum. lia.
Qed.
