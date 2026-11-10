(** * CostBase: what comparing values and facts, and walking sorted lists of
    facts, costs

    The cost model of the evaluator that runs (docs/language.md, Tick bounds). Costs
    are functions next to the code they describe, following its recursion
    step by step and calling the real functions for intermediate results;
    they exist only in proofs. A unit is a constant amount of work: one step
    of a recursion, or one character or machine word of a comparison.

    Comparing two values costs at most the smaller one's size ([vsize]):
    [value_cmp] and [value_eq_dec] walk both together and stop at the first
    difference; integers compare by machine words, strings byte by byte. *)

From Stdlib Require Import String List Arith Lia Sorting.Sorted Orders Permutation.
From OC Require Import Types Order Expr Rules Safety Bound CostSort.
Import ListNotations.

(** ** Values and facts *)

Definition vcmp_c (a b : value) : nat := Nat.min (vsize a) (vsize b).

Definition scmp_c (s t : string) : nat := 1 + Nat.min (String.length s) (String.length t).

Fixpoint vals_c (a b : list value) : nat :=
  match a, b with
  | x :: a', y :: b' => 1 + vcmp_c x y + vals_c a' b'
  | _, _ => 1
  end.

(** [fact_cmp], [fact_eqb]: the names, then the values. *)
Definition fcmp_c (f g : fact) : nat := scmp_c (fst f) (fst g) + vals_c (snd f) (snd g).

Definition vlsize (vs : list value) : nat := 1 + list_sum (map (fun v => 1 + vsize v) vs).

Definition fsize (f : fact) : nat := 1 + String.length (fst f) + vlsize (snd f).

Lemma lsum_cons : forall x l, list_sum (x :: l) = x + list_sum l.
Proof. reflexivity. Qed.

Lemma vl_in : forall v vs, In v vs -> vsize v <= vlsize vs.
Proof.
  intros v vs H. unfold vlsize. induction vs as [|w vs IH]; [destruct H |]. cbn [map]. rewrite lsum_cons.
  destruct H as [<- | H]; [lia | specialize (IH H); lia].
Qed.

Lemma vl_le : forall vs z, vlsize vs <= z -> forall v, In v vs -> vsize v <= z.
Proof. intros vs z H v Hv. pose proof (vl_in v vs Hv). lia. Qed.

Lemma vlsize_app1 : forall vs v, vlsize (vs ++ [v]) = vlsize vs + 1 + vsize v.
Proof. intros vs v. unfold vlsize. rewrite map_app, list_sum_app. simpl. lia. Qed.


Lemma vals_c_le : forall a b, vals_c a b <= vlsize a /\ vals_c a b <= vlsize b.
Proof.
  unfold vlsize. induction a as [|x a IH]; intros [|y b]; cbn [vals_c map];
    rewrite ?lsum_cons; cbn [list_sum]; try (split; lia).
  destruct (IH b) as [H1 H2]. unfold vcmp_c. split; lia.
Qed.

Lemma fcmp_c_le : forall f g, fcmp_c f g <= fsize f /\ fcmp_c f g <= fsize g.
Proof.
  intros [r a] [s b]. unfold fcmp_c, fsize, scmp_c. cbn [fst snd].
  destruct (vals_c_le a b). split; lia.
Qed.

Lemma fcmp_c_le1 : forall f g F, fsize f <= F -> fcmp_c f g <= F.
Proof. intros f g F H. pose proof (fcmp_c_le f g). lia. Qed.

Lemma fcmp_c_le2 : forall f g F, fsize g <= F -> fcmp_c f g <= F.
Proof. intros f g F H. pose proof (fcmp_c_le f g). lia. Qed.

(** Every fact of [d] is at most [F]. *)
Definition fbd (F : nat) (d : db) : Prop := forall f, In f d -> fsize f <= F.

Lemma fbd_cons : forall F f d, fbd F (f :: d) -> fsize f <= F /\ fbd F d.
Proof. intros F f d H. split; [apply H; left; reflexivity | intros g Hg; apply H; right; exact Hg]. Qed.

Lemma fbd_app : forall F a b, fbd F a -> fbd F b -> fbd F (a ++ b).
Proof. intros F a b Ha Hb f Hf. apply in_app_or in Hf as [Hf | Hf]; auto. Qed.

Lemma fbd_incl : forall F a b, fbd F b -> incl a b -> fbd F a.
Proof. intros F a b Hb Hi f Hf. apply Hb, Hi, Hf. Qed.

(** ** Merging *)

Fixpoint merge_c (a : db) : db -> nat :=
  match a with
  | [] => fun _ => 1
  | x :: a' =>
      fix merge_cb (b : db) : nat :=
        match b with
        | [] => 1
        | y :: b' =>
            1 + fcmp_c x y +
            match fact_cmp x y with
            | Lt => merge_c a' b
            | Eq => merge_c a' b'
            | Gt => merge_cb b'
            end
        end
  end.

Lemma merge_c_cons : forall x a y b, merge_c (x :: a) (y :: b) =
  1 + fcmp_c x y + match fact_cmp x y with Lt => merge_c a (y :: b) | Eq => merge_c a b | Gt => merge_c (x :: a) b end.
Proof. reflexivity. Qed.

Lemma merge_c_le : forall F a b, fbd F a -> fbd F b -> merge_c a b <= (length a + length b + 1) * (F + 1).
Proof.
  intros F. induction a as [|x a IHa]; intros b Ha Hb; [destruct b; simpl; lia |].
  induction b as [|y b IHb]; [simpl; lia |].
  rewrite merge_c_cons. destruct (fbd_cons _ _ _ Ha) as [Fx Ha']. destruct (fbd_cons _ _ _ Hb) as [Fy Hb'].
  pose proof (fcmp_c_le1 x y F Fx). cbn [length].
  destruct (fact_cmp x y).
  - pose proof (IHa b Ha' Hb'). nia.
  - pose proof (IHa (y :: b) Ha' Hb). cbn [length] in *. nia.
  - pose proof (IHb Hb'). cbn [length] in *. nia.
Qed.

Fixpoint fresh_c (a : db) : db -> nat :=
  match a with
  | [] => fun _ => 1
  | x :: a' =>
      fix fresh_cb (b : db) : nat :=
        match b with
        | [] => 1
        | y :: b' =>
            1 + fcmp_c x y +
            match fact_cmp x y with
            | Lt => fresh_c a' b
            | Eq => fresh_c a' b'
            | Gt => fresh_cb b'
            end
        end
  end.

Lemma fresh_c_cons : forall x a y b, fresh_c (x :: a) (y :: b) =
  1 + fcmp_c x y + match fact_cmp x y with Lt => fresh_c a (y :: b) | Eq => fresh_c a b | Gt => fresh_c (x :: a) b end.
Proof. reflexivity. Qed.

Lemma fresh_c_le : forall F a b, fbd F a -> fbd F b -> fresh_c a b <= (length a + length b + 1) * (F + 1).
Proof.
  intros F. induction a as [|x a IHa]; intros b Ha Hb; [destruct b; simpl; lia |].
  induction b as [|y b IHb]; [simpl; lia |].
  rewrite fresh_c_cons. destruct (fbd_cons _ _ _ Ha) as [Fx Ha']. destruct (fbd_cons _ _ _ Hb) as [Fy Hb'].
  pose proof (fcmp_c_le1 x y F Fx). cbn [length].
  destruct (fact_cmp x y).
  - pose proof (IHa b Ha' Hb'). nia.
  - pose proof (IHa (y :: b) Ha' Hb). cbn [length] in *. nia.
  - pose proof (IHb Hb'). cbn [length] in *. nia.
Qed.

(** ** Sorted lists *)

Fixpoint sorted_c (l : db) : nat :=
  match l with
  | x :: ((y :: _) as t) => 1 + fcmp_c x y + match fact_cmp x y with Lt => sorted_c t | _ => 0 end
  | _ => 1
  end.

Lemma sorted_c_le : forall F l, fbd F l -> sorted_c l <= (length l + 1) * (F + 1).
Proof.
  intros F. induction l as [|x l IH]; intros H; [simpl; lia |].
  destruct l as [|y l]; [simpl; lia |].
  destruct (fbd_cons _ _ _ H) as [Fx H']. pose proof (fcmp_c_le1 x y F Fx).
  change (sorted_c (x :: y :: l)) with (1 + fcmp_c x y + match fact_cmp x y with Lt => sorted_c (y :: l) | _ => 0 end).
  specialize (IH H'). cbn [length] in *. destruct (fact_cmp x y); nia.
Qed.

Fixpoint dedup_c (l : db) : nat :=
  match l with
  | x :: ((y :: _) as t) => 1 + fcmp_c x y + dedup_c t
  | _ => 1
  end.

Lemma dedup_c_le : forall F l, fbd F l -> dedup_c l <= (length l + 1) * (F + 1).
Proof.
  intros F. induction l as [|x l IH]; intros H; [simpl; lia |].
  destruct l as [|y l]; [simpl; lia |].
  destruct (fbd_cons _ _ _ H) as [Fx H']. pose proof (fcmp_c_le1 x y F Fx).
  change (dedup_c (x :: y :: l)) with (1 + fcmp_c x y + dedup_c (y :: l)).
  specialize (IH H'). cbn [length] in *. nia.
Qed.

Module FSC := SortCost FactOrder.

Lemma fsort_eq : forall l, FSC.S.sort l = FactSort.sort l.
Proof. reflexivity. Qed.

(** [norm]: a check, then (when the list is not sorted) a merge sort and a
    pass dropping duplicates. *)
Definition norm_c (fs : db) : nat :=
  sorted_c fs + if sorted_b fs then 0 else FSC.sort_cost fcmp_c fs + dedup_c (FactSort.sort fs).

Definition logk (n : nat) : nat := Nat.log2 n + 2.

Lemma norm_c_le : forall F fs, fbd F fs -> norm_c fs <= 6 * (F + 1) * logk (length fs) * (length fs + 1).
Proof.
  intros F fs H. unfold norm_c, logk. pose proof (sorted_c_le F fs H).
  destruct (sorted_b fs); [nia |].
  pose proof (FSC.sort_cost_le fcmp_c (fun f => fsize f <= F) F fs (fun x y Hx _ => fcmp_c_le1 x y F Hx) H) as Hs.
  assert (Hp : Permutation fs (FactSort.sort fs)) by apply FactSort.Permuted_sort.
  assert (Hd : fbd F (FactSort.sort fs)) by (intros f Hf; apply H; eapply Permutation_in; [symmetry; exact Hp | exact Hf]).
  pose proof (dedup_c_le F _ Hd) as Hdd. rewrite <- (Permutation_length Hp) in Hdd.
  nia.
Qed.

Lemma norm_length : forall fs, length (norm fs) <= length fs.
Proof.
  intros fs. apply NoDup_incl_length; [apply sorted_nodup, norm_spec |].
  intros f Hf. apply norm_spec, Hf.
Qed.

Lemma norm_fbd : forall F fs, fbd F fs -> fbd F (norm fs).
Proof. intros F fs H f Hf. apply H, norm_spec, Hf. Qed.

Lemma merge_fbd : forall F a b, fbd F a -> fbd F b -> fbd F (fst (merge a b)).
Proof. intros F a b Ha Hb f Hf. apply (proj1 (merge_spec a b)) in Hf as [Hf | Hf]; auto. Qed.

Lemma fresh_fbd : forall F a b, fbd F a -> fbd F (fresh a b).
Proof. intros F a b Ha f Hf. apply Ha. eapply fresh_incl. exact Hf. Qed.

Lemma merge_length_le : forall a b, length (fst (merge a b)) <= length a + length b.
Proof.
  induction a as [|x a IHa]; intros b; [rewrite merge_nil_l; simpl; lia |].
  induction b as [|y b IHb]; [rewrite merge_cons_nil; simpl; lia |].
  rewrite merge_cons_cons. destruct (fact_cmp x y).
  - specialize (IHa b). destruct (merge a b). simpl in *. lia.
  - specialize (IHa (y :: b)). destruct (merge a (y :: b)). simpl in *. lia.
  - destruct (merge (x :: a) b). simpl in *. lia.
Qed.

Lemma fresh_length_le : forall a b, length (fresh a b) <= length a.
Proof.
  induction a as [|x a IHa]; intros b; [simpl; lia |].
  induction b as [|y b IHb]; [simpl; lia |].
  change (fresh (x :: a) (y :: b)) with
    (match fact_cmp x y with Lt => x :: fresh a (y :: b) | Eq => fresh a b | Gt => fresh (x :: a) b end).
  destruct (fact_cmp x y).
  - specialize (IHa b). cbn [length]. lia.
  - specialize (IHa (y :: b)). cbn [length]. lia.
  - exact IHb.
Qed.

Fixpoint facts_eqb_c (a b : list fact) : nat :=
  match a, b with
  | x :: a', y :: b' => 1 + fcmp_c x y + match fact_cmp x y with Eq => facts_eqb_c a' b' | _ => 0 end
  | _, _ => 1
  end.

Lemma facts_eqb_c_le : forall F a b, fbd F a -> facts_eqb_c a b <= (length a + 1) * (F + 1).
Proof.
  intros F. induction a as [|x a IH]; intros [|y b] H; cbn [facts_eqb_c length]; try lia.
  destruct (fbd_cons _ _ _ H) as [Fx H']. pose proof (fcmp_c_le1 x y F Fx).
  specialize (IH b H'). destruct (fact_cmp x y); nia.
Qed.

(** ** Walking by relation *)

(** [filter_rel p q]: a name comparison per fact, [p] when the name
    changes, [q] when the fact's relation passes. *)
Fixpoint filter_rel_go_c (pc : rel -> nat) (qc : fact -> nat) (p : rel -> bool) (last : rel) (b : bool) (d : db) : nat :=
  match d with
  | [] => 1
  | f :: d' =>
      let b' := if String.eqb (fst f) last then b else p (fst f) in
      1 + scmp_c (fst f) last + (if String.eqb (fst f) last then 0 else pc (fst f)) + (if b' then qc f else 0) +
      filter_rel_go_c pc qc p (fst f) b' d'
  end.

Definition filter_rel_c (pc : rel -> nat) (qc : fact -> nat) (p : rel -> bool) (d : db) : nat :=
  match d with
  | [] => 1
  | f :: _ => 1 + pc (fst f) + filter_rel_go_c pc qc p (fst f) (p (fst f)) d
  end.

Lemma filter_rel_c_le : forall pc qc p F P Q d, fbd F d -> (forall f, In f d -> pc (fst f) <= P) ->
  (forall f, In f d -> qc f <= Q) -> filter_rel_c pc qc p d <= (length d + 1) * (F + P + Q + 2).
Proof.
  intros pc qc p F P Q d Hd HP HQ. unfold filter_rel_c.
  assert (G : forall d' last b, fbd F d' -> (forall f, In f d' -> pc (fst f) <= P) -> (forall f, In f d' -> qc f <= Q) ->
            filter_rel_go_c pc qc p last b d' <= length d' * (F + P + Q + 2) + 1).
  { induction d' as [|f d' IH]; intros last b H1 H2 H3; cbn [filter_rel_go_c length]; [lia |].
    destruct (fbd_cons _ _ _ H1) as [Ff H1'].
    assert (Sf : scmp_c (fst f) last <= F) by (unfold scmp_c, fsize in *; lia).
    pose proof (H2 f (or_introl eq_refl)). pose proof (H3 f (or_introl eq_refl)).
    pose proof (IH (fst f) (if String.eqb (fst f) last then b else p (fst f)) H1'
                  (fun g Hg => H2 g (or_intror Hg)) (fun g Hg => H3 g (or_intror Hg))).
    assert (Hq : (if (if String.eqb (fst f) last then b else p (fst f)) then qc f else 0) <= Q)
      by (destruct (if String.eqb (fst f) last then b else p (fst f)); lia).
    assert (Hp : (if String.eqb (fst f) last then 0 else pc (fst f)) <= P) by (destruct (String.eqb (fst f) last); lia).
    lia. }
  destruct d as [|f d']; [lia |].
  pose proof (HP f (or_introl eq_refl)). pose proof (G (f :: d') (fst f) (p (fst f)) Hd HP HQ). nia.
Qed.

(** [key_runs]: the key of each fact, and a comparison with the next run's. *)
Fixpoint key_runs_c (kc : fact -> nat) (key : fact -> value) (d : db) : nat :=
  match d with
  | [] => 1
  | f :: d' =>
      1 + key_runs_c kc key d' + kc f +
      match key_runs key d' with (k, _) :: _ => vcmp_c (key f) k | [] => 0 end
  end.

Lemma key_runs_c_le : forall kc key K V d, (forall f, In f d -> kc f <= K) ->
  (forall f, In f d -> vsize (key f) <= V) -> key_runs_c kc key d <= (length d + 1) * (K + V + 1).
Proof.
  intros kc key K V. induction d as [|f d IH]; intros HK HV; cbn [key_runs_c length]; [lia |].
  pose proof (HK f (or_introl eq_refl)). pose proof (HV f (or_introl eq_refl)).
  pose proof (IH (fun g Hg => HK g (or_intror Hg)) (fun g Hg => HV g (or_intror Hg))).
  destruct (key_runs key d) as [|[k fs] rs]; unfold vcmp_c; nia.
Qed.
