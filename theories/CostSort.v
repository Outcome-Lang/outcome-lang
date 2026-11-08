(** * CostSort: what the standard library's merge sort costs

    A cost function for [Sorting.Mergesort]'s [sort] (one step per call and
    per element taken, plus each comparison's own cost), and its bound: with
    comparisons costing at most [C], sorting [n] elements costs at most
    [(C + 1) * (4 * K * n + 2 * K + 1)] for [K = log2 n + 2].

    The argument is the binary counter's: the stack holds a list of length
    [2^i] at level [i], so it has at most [log2 n + 1] levels, and an element
    that is merged moves up a level; a potential (each element weighted by
    how many levels it may still rise) pays for the merges. *)

From Stdlib Require Import List Arith Lia Orders Sorting.Mergesort Permutation.
Import ListNotations.

Module SortCost (X : Orders.TotalLeBool').
  Module S := Sort X.

  Section Cost.
  Variable c : X.t -> X.t -> nat.

  Fixpoint merge_cost (l1 l2 : list X.t) : nat :=
    let fix aux (l2 : list X.t) : nat :=
      match l1, l2 with
      | [], _ => 1
      | _, [] => 1
      | a1 :: l1', a2 :: l2' => 1 + c a1 a2 + (if X.leb a1 a2 then merge_cost l1' l2 else aux l2')
      end
    in aux l2.

  Fixpoint mlts_cost (stack : list (option (list X.t))) (l : list X.t) : nat :=
    match stack with
    | [] => 1
    | None :: _ => 1
    | Some l' :: stack' => 1 + merge_cost l' l + mlts_cost stack' (S.merge l' l)
    end.

  Fixpoint mstack_cost (stack : list (option (list X.t))) : nat :=
    match stack with
    | [] => 1
    | None :: stack' => 1 + mstack_cost stack'
    | Some l :: stack' => 1 + mstack_cost stack' + merge_cost l (S.merge_stack stack')
    end.

  Fixpoint iter_cost (stack : list (option (list X.t))) (l : list X.t) : nat :=
    match l with
    | [] => mstack_cost stack
    | a :: l' => mlts_cost stack [a] + iter_cost (S.merge_list_to_stack stack [a]) l'
    end.

  Definition sort_cost (l : list X.t) : nat := iter_cost [] l.

  (** Comparisons among the elements of [P] cost at most [C]. *)
  Variable P : X.t -> Prop.
  Variable C : nat.
  Hypothesis HC : forall x y, P x -> P y -> c x y <= C.

  Definition allP (l : list X.t) : Prop := forall x, In x l -> P x.

  Lemma merge_cost_cons : forall a1 l1 a2 l2, merge_cost (a1 :: l1) (a2 :: l2) =
    1 + c a1 a2 + (if X.leb a1 a2 then merge_cost l1 (a2 :: l2) else merge_cost (a1 :: l1) l2).
  Proof. reflexivity. Qed.

  Lemma merge_cost_le : forall l1 l2, allP l1 -> allP l2 ->
    merge_cost l1 l2 <= (length l1 + length l2 + 1) * (C + 1).
  Proof.
    induction l1 as [|a1 l1 IH1]; intros l2 H1 H2; [destruct l2; simpl; lia |].
    induction l2 as [|a2 l2 IH2]; [simpl; lia |].
    rewrite merge_cost_cons.
    assert (Hc : c a1 a2 <= C) by (apply HC; [apply H1 | apply H2]; left; reflexivity).
    destruct (X.leb a1 a2).
    - assert (IH := IH1 (a2 :: l2) (fun x Hx => H1 x (or_intror Hx)) H2). cbn [length] in *. nia.
    - assert (IH := IH2 (fun x Hx => H2 x (or_intror Hx))). cbn [length] in *. nia.
  Qed.

  Lemma merge_length : forall l1 l2, length (S.merge l1 l2) = length l1 + length l2.
  Proof. intros. rewrite <- (Permutation_length (S.Permuted_merge l1 l2)). apply length_app. Qed.

  Lemma merge_allP : forall l1 l2, allP l1 -> allP l2 -> allP (S.merge l1 l2).
  Proof.
    intros l1 l2 H1 H2 x Hx. apply (Permutation_in _ (Permutation_sym (S.Permuted_merge l1 l2))) in Hx.
    apply in_app_or in Hx as [Hx | Hx]; auto.
  Qed.

  Definition stackP (s : list (option (list X.t))) : Prop :=
    forall l, In (Some l) s -> allP l.

  Lemma stackP_tail : forall o s, stackP (o :: s) -> stackP s.
  Proof. intros o s H l Hl. apply H. right. exact Hl. Qed.

  Lemma mlts_stackP : forall s l, stackP s -> allP l -> stackP (S.merge_list_to_stack s l).
  Proof.
    induction s as [|[l'|] s IH]; intros l Hs Hl; cbn [S.merge_list_to_stack].
    - intros l0 [E | []]. injection E as <-. exact Hl.
    - intros l0 [E | H]; [discriminate |].
      exact (IH (S.merge l' l) (stackP_tail _ _ Hs) (merge_allP _ _ (Hs l' (or_introl eq_refl)) Hl) l0 H).
    - intros l0 [E | H]; [injection E as <-; exact Hl | apply (stackP_tail None s Hs); exact H].
  Qed.

  (** The weight of a stack at levels [k], [k + 1], ...: each element counts
      the levels it may still rise, below [K]. *)
  Variable K : nat.

  Fixpoint pot (k : nat) (s : list (option (list X.t))) : nat :=
    match s with
    | [] => 0
    | None :: s' => pot (S k) s'
    | Some l :: s' => length l * (K - k) + pot (S k) s'
    end.

  Lemma mlts_len_ge : forall s l, length s <= length (S.merge_list_to_stack s l).
  Proof.
    induction s as [|[l'|] s IH]; intros l; cbn [S.merge_list_to_stack length]; [lia | | lia].
    specialize (IH (S.merge l' l)). lia.
  Qed.

  (** Amortized, a carry pays two units per level. *)
  Lemma mlts_cost_amort : forall s k l, stackP s -> allP l ->
    k + length (S.merge_list_to_stack s l) <= K ->
    mlts_cost s l + (C + 1) * pot k (S.merge_list_to_stack s l) <=
    (C + 1) * (pot k s + length l * (K - k) + 2 * (K - k)).
  Proof.
    induction s as [|[l'|] s IH]; intros k l Hs Hl HK; cbn [S.merge_list_to_stack mlts_cost pot] in *.
    - cbn [length] in HK. assert (E : K - k = S (K - S k)) by lia. rewrite E. nia.
    - assert (Hl' : allP l') by (apply Hs; left; reflexivity).
      pose proof (merge_cost_le l' l Hl' Hl) as Hm.
      pose proof (IH (S k) (S.merge l' l) (stackP_tail _ _ Hs) (merge_allP _ _ Hl' Hl) ltac:(cbn [length] in HK; lia)) as H.
      rewrite merge_length in H. cbn [length] in HK.
      assert (E : K - k = S (K - S k)) by lia. rewrite E. nia.
    - cbn [length] in HK. assert (E : K - k = S (K - S k)) by lia. rewrite E. nia.
  Qed.

  Lemma mstack_cost_le : forall s n, stackP s -> (forall l, In (Some l) s -> length l <= n) ->
    length (S.merge_stack s) <= n ->
    mstack_cost s <= (C + 1) * (length s * (n + 2) + 1).
  Proof.
    induction s as [|[l|] s IH]; intros n Hs Hn Hm; cbn [mstack_cost S.merge_stack length] in *; [lia | |].
    - assert (Hl : allP l) by (apply Hs; left; reflexivity).
      assert (Hst : allP (S.merge_stack s)).
      { intros x Hx. apply (Permutation_in _ (Permutation_sym (S.Permuted_merge_stack s))) in Hx.
        clear -Hs Hx. induction s as [|[l0|] s IHs]; cbn [S.flatten_stack] in Hx; [contradiction | |].
        - apply in_app_or in Hx as [Hx | Hx]; [apply (Hs l0); [right; left; reflexivity | exact Hx] |].
          apply IHs; [intros l1 [E | H]; apply Hs; [left | right; right]; auto | exact Hx].
        - apply IHs; [intros l1 [E | H]; apply Hs; [left | right; right]; auto; discriminate | exact Hx]. }
      pose proof (merge_cost_le l (S.merge_stack s) Hl Hst) as Hc.
      rewrite merge_length in Hm.
      assert (IHs : mstack_cost s <= (C + 1) * (length s * (n + 2) + 1)).
      { apply IH; [eapply stackP_tail; eauto | intros l0 H; apply Hn; right; exact H | lia]. }
      nia.
    - assert (IHs : mstack_cost s <= (C + 1) * (length s * (n + 2) + 1)).
      { apply IH; [eapply stackP_tail; eauto | intros l0 H; apply Hn; right; exact H | exact Hm]. }
      nia.
  Qed.

  (** *** The stack's shape *)

  (** Level [k + i] holds nothing or exactly [2^(k + i)] elements, and the
      last level holds some. *)
  Fixpoint pows (k : nat) (s : list (option (list X.t))) : Prop :=
    match s with
    | [] => True
    | None :: s' => s' <> [] /\ pows (S k) s'
    | Some l :: s' => length l = 2 ^ k /\ pows (S k) s'
    end.

  Fixpoint ssize (s : list (option (list X.t))) : nat :=
    match s with [] => 0 | None :: s' => ssize s' | Some l :: s' => length l + ssize s' end.

  Lemma mlts_pows : forall s k l, pows k s -> length l = 2 ^ k ->
    pows k (S.merge_list_to_stack s l) /\ ssize (S.merge_list_to_stack s l) = ssize s + length l.
  Proof.
    induction s as [|[l'|] s IH]; intros k l Hp Hl; cbn [S.merge_list_to_stack pows ssize] in *.
    - split; [split; auto | lia].
    - destruct Hp as [Hl' Hp].
      destruct (IH (S k) (S.merge l' l) Hp ltac:(rewrite merge_length; cbn; lia)) as [P1 P2].
      rewrite merge_length in P2. split; [split; [| exact P1] | lia].
      destruct s as [|o s]; cbn [S.merge_list_to_stack]; [discriminate |]. destruct o; discriminate.
    - destruct Hp as [_ Hp]. split; [split; auto | lia].
  Qed.

  Lemma pows_size : forall s k, pows k s -> s <> [] -> 2 ^ (k + length s - 1) <= ssize s.
  Proof.
    induction s as [|o s IH]; intros k Hp Hne; [contradiction |].
    destruct o as [l|]; cbn [pows ssize length] in *.
    - destruct Hp as [Hl Hp]. destruct s as [|o' s'].
      + cbn [length ssize]. replace (k + 1 - 1) with k by lia. lia.
      + specialize (IH (S k) Hp ltac:(discriminate)). cbn [length] in *.
        replace (k + S (S (length s')) - 1) with (S k + S (length s') - 1) by lia. lia.
    - destruct Hp as [Hne' Hp]. specialize (IH (S k) Hp Hne').
      replace (k + S (length s) - 1) with (S k + length s - 1) by (destruct s; [contradiction | cbn; lia]). exact IH.
  Qed.

  Lemma stack_len_log : forall s, pows 0 s -> 0 < ssize s -> length s <= Nat.log2 (ssize s) + 1.
  Proof.
    intros s Hp Hn. destruct s as [|o s]; [cbn; lia |].
    pose proof (pows_size (o :: s) 0 Hp ltac:(discriminate)) as H.
    assert (length (o :: s) - 1 <= Nat.log2 (ssize (o :: s))) by (apply Nat.log2_le_pow2; [exact Hn | exact H]).
    lia.
  Qed.

  Lemma pows_bound : forall s, pows 0 s -> forall l, In (Some l) s -> length l <= ssize s.
  Proof.
    intros s _. induction s as [|[l0|] s IH]; intros l Hin; cbn [ssize]; [contradiction | |].
    - destruct Hin as [E | H]; [injection E as <-; lia | specialize (IH l H); lia].
    - destruct Hin as [E | H]; [discriminate | apply IH, H].
  Qed.

  Lemma merge_stack_length : forall s, length (S.merge_stack s) = ssize s.
  Proof.
    intros s. rewrite <- (Permutation_length (S.Permuted_merge_stack s)).
    induction s as [|[l|] s IH]; cbn [S.flatten_stack ssize]; [reflexivity | rewrite length_app; lia | exact IH].
  Qed.

  Lemma iter_cost_amort : forall l s, stackP s -> allP l -> pows 0 s ->
    Nat.log2 (ssize s + length l) + 2 <= K ->
    iter_cost s l <= (C + 1) * (pot 0 s + 3 * K * length l) + (C + 1) * (K * (ssize s + length l + 2) + 1).
  Proof.
    induction l as [|a l IH]; intros s Hs Hl Hp HK; cbn [iter_cost length].
    - assert (Ls : length s <= K).
      { destruct (ssize s) eqn:E.
        + destruct s as [|o s']; [cbn; lia |].
          pose proof (pows_size (o :: s') 0 Hp ltac:(discriminate)) as H. rewrite E in H.
          replace (0 + length (o :: s') - 1) with (length s') in H by (cbn; lia).
          pose proof (Nat.pow_nonzero 2 (length s')). lia.
        + pose proof (stack_len_log s Hp ltac:(lia)). rewrite Nat.add_0_r in HK. rewrite E in *. lia. }
      pose proof (mstack_cost_le s (ssize s) Hs (pows_bound s Hp) ltac:(rewrite merge_stack_length; lia)).
      nia.
    - cbn [length] in HK. assert (Ha : allP [a]) by (intros x [<- | []]; apply Hl; left; reflexivity).
      destruct (mlts_pows s 0 [a] Hp eq_refl) as [Hp' Hsz]. cbn [length] in Hsz.
      assert (Lm : length (S.merge_list_to_stack s [a]) <= Nat.log2 (ssize s + 1) + 1)
        by (pose proof (stack_len_log _ Hp' ltac:(lia)); rewrite Hsz in *; lia).
      assert (Lg : Nat.log2 (ssize s + 1) <= Nat.log2 (ssize s + S (length l))) by (apply Nat.log2_le_mono; lia).
      pose proof (mlts_cost_amort s 0 [a] Hs Ha ltac:(lia)) as Hm. cbn [length] in Hm.
      pose proof (IH (S.merge_list_to_stack s [a]) (mlts_stackP s [a] Hs Ha) (fun x Hx => Hl x (or_intror Hx)) Hp'
                    ltac:(rewrite Hsz; replace (ssize s + 1 + length l) with (ssize s + S (length l)) by lia; exact HK)) as Hi.
      rewrite Hsz in Hi. replace (ssize s + 1 + length l) with (ssize s + S (length l)) in Hi by lia.
      replace (K - 0) with K in Hm by lia.
      nia.
  Qed.

  End Cost.

  (** Sorting [n] elements whose comparisons cost at most [C]. *)
  Theorem sort_cost_le : forall c (P : X.t -> Prop) C l, (forall x y, P x -> P y -> c x y <= C) -> (forall x, In x l -> P x) ->
    sort_cost c l <= (C + 1) * (4 * (Nat.log2 (length l) + 2) * length l + 2 * (Nat.log2 (length l) + 2) + 1).
  Proof.
    intros c P C l HC Hl. unfold sort_cost.
    pose proof (iter_cost_amort c P C HC (Nat.log2 (length l) + 2) l [] ltac:(intros l0 [])
                  Hl I ltac:(cbn; lia)) as H.
    cbn [pot ssize] in H. nia.
  Qed.
End SortCost.
