(** * Aggregates kept up to date: the counting core

    [Elab.expand_aggregates] writes [count()], [sum(e)], [min(e)] and
    [max(e)] as a collect rule [A(gs.., collect(t)) :- P(ps), rest.] (one
    tuple per body solution) and a rule folding each group's list. That
    meaning is the specification here: nothing in this file changes what a
    program computes.

    For a collect rule whose body is one positive atom followed by
    negations, guards and bindings ([ashape]), every fact of [P] gives at
    most one solution, hence at most one (group, value) pair ([pair_at]).
    A group store ([gmap]) keeps, for every pair, how many facts give it
    ([gcount_of]), and per group the set of values present with the
    summaries a fold needs (how many, their sum, how many are not
    integers). A change of the database is applied by removing the pairs
    of the facts that may have lost or changed theirs and adding the pairs
    of the facts that may have gained or changed theirs ([patch_groups],
    [patch_groups_ok]): only those facts are evaluated, so a one-row change
    costs a few map operations whatever the size of the relation.

    [render_a] lists the collect rule's facts from a store, and is exactly
    the rule's output on the database the store counts ([render_a_iff]). *)

From Stdlib Require Import List String Bool ZArith Lia Permutation Sorting.Sorted SetoidList Orders.
From OC Require Import Types Order Expr Rules Safety.
Import ListNotations.
Open Scope list_scope.

(** ** The shape: one positive atom, then negations, guards and bindings *)

Record ashape := mk_ashape {
  sh_rel : rel;
  sh_pats : list pat;
  sh_rest : list literal;
  sh_args : list expr;       (* the group columns *)
  sh_val : expr              (* the collected value *)
}.

(** Whether an atom is matched by some fact: the database's answer, or one
    computed through an index ([AggTick]). *)
Definition oracle : Type := env -> rel -> list pat -> bool.

Definition db_oracle (D : db) : oracle := fun E r ps => existsb (matches E r ps) D.

Definition rest_lit_ok (l : literal) : bool :=
  match l with LNeg _ _ | LGuard _ | LBind _ _ => true | _ => false end.

Fixpoint rest_eval (o : oracle) (ls : list literal) (E : env) : option env :=
  match ls with
  | [] => Some E
  | LNeg r ps :: ls' => if o E r ps then None else rest_eval o ls' E
  | LBind x e :: ls' => match eval E e with Some v => rest_eval o ls' ((x, v) :: E) | None => None end
  | LGuard e :: ls' => match eval E e with Some (VBool true) => rest_eval o ls' E | _ => None end
  | _ :: _ => None
  end.

Definition opt_list {A : Type} (o : option A) : list A := match o with Some x => [x] | None => [] end.

Lemma rest_eval_body : forall D ls E, forallb rest_lit_ok ls = true ->
  eval_body D ls E = opt_list (rest_eval (db_oracle D) ls E).
Proof.
  intros D ls. induction ls as [|l ls IH]; intros E H; [reflexivity |].
  cbn [forallb] in H. apply andb_true_iff in H as [Hl H].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [rest_lit_ok] in Hl; try discriminate;
    cbn [eval_body rest_eval]; unfold db_oracle.
  - destruct (existsb (matches E r ps) D); [reflexivity | apply IH, H].
  - destruct (eval E e); [apply IH, H | reflexivity].
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH, H | reflexivity].
Qed.

(** Two oracles that agree on the negated atoms evaluate the rest alike. *)
Lemma rest_eval_ext : forall o1 o2 ls E,
  (forall E' r ps, In (LNeg r ps) ls -> o1 E' r ps = o2 E' r ps) ->
  rest_eval o1 ls E = rest_eval o2 ls E.
Proof.
  intros o1 o2 ls. induction ls as [|l ls IH]; intros E H; [reflexivity |].
  assert (H' : forall E' r ps, In (LNeg r ps) ls -> o1 E' r ps = o2 E' r ps) by (intros; apply H; right; assumption).
  destruct l as [r ps | r ps | x e | e | x e]; cbn [rest_eval]; try reflexivity.
  - rewrite (H E r ps (or_introl eq_refl)). destruct (o2 E r ps); [reflexivity | apply IH, H'].
  - destruct (eval E e); [apply IH, H' | reflexivity].
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH, H' | reflexivity].
Qed.

(** The pair one fact gives: its group key and value. *)
Definition pair_at (o : oracle) (sh : ashape) (f : fact) : option (list value * value) :=
  if String.eqb (fst f) (sh_rel sh) then
    match match_pats [] (sh_pats sh) (snd f) with
    | Some E0 =>
        match rest_eval o (sh_rest sh) E0 with
        | Some E =>
            match eval_exprs E (sh_args sh), eval E (sh_val sh) with
            | Some k, Some v => Some (k, v)
            | _, _ => None
            end
        | None => None
        end
    | None => None
    end
  else None.

Definition shape_of (r : rule) : option ashape :=
  match ragg r, body r with
  | Some e, LPos x ps :: rest => if forallb rest_lit_ok rest then Some (mk_ashape x ps rest (head_args r) e) else None
  | _, _ => None
  end.

Lemma shape_of_spec : forall r sh, shape_of r = Some sh ->
  ragg r = Some (sh_val sh) /\ body r = LPos (sh_rel sh) (sh_pats sh) :: sh_rest sh /\
  head_args r = sh_args sh /\ forallb rest_lit_ok (sh_rest sh) = true.
Proof.
  intros r sh H. unfold shape_of in H.
  destruct (ragg r) as [e|] eqn:Ea; [| discriminate].
  destruct (body r) as [|[x ps | | | |] rest] eqn:Eb; try discriminate.
  destruct (forallb rest_lit_ok rest) eqn:Er; [| discriminate].
  injection H as <-. cbn. auto.
Qed.

Lemma pair_at_some : forall o sh (f : fact) k v, pair_at o sh f = Some (k, v) <->
  fst f = sh_rel sh /\ exists E0 E, match_pats [] (sh_pats sh) (snd f) = Some E0 /\
    rest_eval o (sh_rest sh) E0 = Some E /\ eval_exprs E (sh_args sh) = Some k /\ eval E (sh_val sh) = Some v.
Proof.
  intros o sh f k v. unfold pair_at. split.
  - intros H. destruct (String.eqb (fst f) (sh_rel sh)) eqn:Er; [| discriminate].
    destruct (match_pats [] (sh_pats sh) (snd f)) as [E0|] eqn:Em; [| discriminate].
    destruct (rest_eval o (sh_rest sh) E0) as [E1|] eqn:Ee; [| discriminate].
    destruct (eval_exprs E1 (sh_args sh)) as [k'|] eqn:Ek; [| discriminate].
    destruct (eval E1 (sh_val sh)) as [v'|] eqn:Ev; [| discriminate].
    injection H as <- <-. split; [apply String.eqb_eq, Er |]. exists E0, E1. auto.
  - intros [Hr [E0 [E [Hm [He [Hk Hv]]]]]]. rewrite (proj2 (String.eqb_eq _ _) Hr), Hm, He, Hk, Hv. reflexivity.
Qed.

(** A collect rule of this shape pairs exactly what its facts give. *)
Lemma agg_pairs_shape : forall D r sh k v, shape_of r = Some sh ->
  (In (k, v) (agg_pairs D r (sh_val sh)) <-> exists f, In f D /\ pair_at (db_oracle D) sh f = Some (k, v)).
Proof.
  intros D r sh k v Hs. destruct (shape_of_spec r sh Hs) as [_ [Hb [Ha Hr]]].
  rewrite in_agg_pairs, Hb, Ha. cbn [eval_body]. split.
  - intros [E [HE [Hk Hv]]]. apply in_flat_map in HE as [f [Hf HE]]. exists f. split; [exact Hf |].
    cbv beta in HE.
    destruct (String.eqb (fst f) (sh_rel sh)) eqn:Er; [| destruct HE].
    destruct (match_pats [] (sh_pats sh) (snd f)) as [E0|] eqn:Em; [| destruct HE].
    rewrite (rest_eval_body D _ E0 Hr) in HE.
    destruct (rest_eval (db_oracle D) (sh_rest sh) E0) as [E1|] eqn:Ee; [| destruct HE].
    destruct HE as [HE | []]. subst E1.
    apply pair_at_some. split; [apply String.eqb_eq, Er |]. exists E0, E. auto.
  - intros [f [Hf Hp]]. apply pair_at_some in Hp as [Hr0 [E0 [E1 [Em [Ee [Ek Ev]]]]]].
    exists E1. split; [| split; [exact Ek | exact Ev]].
    apply in_flat_map. exists f. split; [exact Hf |].
    assert (G : forall g : fact, fst g = sh_rel sh -> match_pats [] (sh_pats sh) (snd g) = Some E0 ->
       In E1 (if String.eqb (fst g) (sh_rel sh) then
                match match_pats [] (sh_pats sh) (snd g) with Some E' => eval_body D (sh_rest sh) E' | None => [] end
              else [])).
    { intros g Hg Hmg. rewrite (proj2 (String.eqb_eq _ _) Hg), Hmg, (rest_eval_body D _ E0 Hr), Ee. left. reflexivity. }
    exact (G f Hr0 Em).
Qed.

Lemma pair_at_rel : forall o sh f k v, pair_at o sh f = Some (k, v) -> fst f = sh_rel sh.
Proof.
  intros o sh f k v H. unfold pair_at in H. destruct (String.eqb (fst f) (sh_rel sh)) eqn:E; [| discriminate].
  apply String.eqb_eq, E.
Qed.

(** ** Counting the facts that give a pair *)

Definition kv_is (k : list value) (v : value) (p : option (list value * value)) : bool :=
  match p with Some (k', v') => vals_eqb k' k && value_eqb v' v | None => false end.

Lemma kv_is_iff : forall k v p, kv_is k v p = true <-> p = Some (k, v).
Proof.
  intros k v [[k' v']|]; cbn; [| split; discriminate].
  rewrite andb_true_iff, vals_eqb_iff. split.
  - intros [-> H]. apply value_eqb_eq in H. subst. reflexivity.
  - intros E. injection E as -> ->. split; [reflexivity |]. unfold value_eqb.
    destruct (value_eq_dec v v); congruence.
Qed.

Definition ccount (o : oracle) (sh : ashape) (L : list fact) (k : list value) (v : value) : nat :=
  length (filter (fun f => kv_is k v (pair_at o sh f)) L).

Lemma ccount_app : forall o sh L1 L2 k v, ccount o sh (L1 ++ L2) k v = ccount o sh L1 k v + ccount o sh L2 k v.
Proof. intros. unfold ccount. rewrite filter_app, length_app. reflexivity. Qed.

Lemma filter_perm : forall {A : Type} (p : A -> bool) l1 l2, Permutation l1 l2 -> Permutation (filter p l1) (filter p l2).
Proof.
  intros A p l1 l2 H. induction H as [| x l1 l2 _ IH | x y l | l1 l2 l3 _ IH1 _ IH2]; cbn [filter].
  - constructor.
  - destruct (p x); [constructor; exact IH | exact IH].
  - destruct (p x), (p y); first [apply perm_swap | apply perm_skip, Permutation_refl | apply Permutation_refl].
  - exact (perm_trans IH1 IH2).
Qed.

Lemma ccount_perm : forall o sh L1 L2 k v, Permutation L1 L2 -> ccount o sh L1 k v = ccount o sh L2 k v.
Proof. intros. unfold ccount. apply Permutation_length, filter_perm. assumption. Qed.

Lemma ccount_ext : forall o1 o2 sh L k v, (forall f, In f L -> pair_at o1 sh f = pair_at o2 sh f) ->
  ccount o1 sh L k v = ccount o2 sh L k v.
Proof.
  intros o1 o2 sh L k v H. unfold ccount. f_equal. apply filter_ext_in. intros f Hf. rewrite (H f Hf). reflexivity.
Qed.

Lemma ccount_pos : forall o sh L k v, 0 < ccount o sh L k v <-> exists f, In f L /\ pair_at o sh f = Some (k, v).
Proof.
  intros o sh L k v. unfold ccount. split.
  - intros H. destruct (filter (fun f => kv_is k v (pair_at o sh f)) L) as [|f l] eqn:E; [cbn in H; lia |].
    assert (Hf : In f (filter (fun f => kv_is k v (pair_at o sh f)) L)) by (rewrite E; left; reflexivity).
    apply filter_In in Hf as [Hf Hk]. exists f. split; [exact Hf | apply kv_is_iff, Hk].
  - intros [f [Hf Hp]]. assert (Hin : In f (filter (fun f => kv_is k v (pair_at o sh f)) L)).
    { apply filter_In. split; [exact Hf | apply kv_is_iff, Hp]. }
    destruct (filter _ L); [destruct Hin | cbn; lia].
Qed.

Lemma filter_filter_local : forall {A : Type} (p q : A -> bool) l, filter p (filter q l) = filter (fun x => q x && p x) l.
Proof.
  intros A p q l. induction l as [|x l IH]; [reflexivity |]. cbn [filter].
  destruct (q x); cbn [andb filter]; [destruct (p x); [f_equal |]; exact IH | exact IH].
Qed.

(** Facts of other relations give nothing. *)
Lemma ccount_rel : forall o sh L k v,
  ccount o sh L k v = ccount o sh (filter (fun f : fact => String.eqb (fst f) (sh_rel sh)) L) k v.
Proof.
  intros o sh L k v. unfold ccount. rewrite filter_filter_local.
  f_equal. apply filter_ext. intros f. cbv beta. destruct (pair_at o sh f) as [[k0 v0]|] eqn:Ep.
  - rewrite (proj2 (String.eqb_eq _ _) (pair_at_rel o sh f k0 v0 Ep)). reflexivity.
  - destruct (String.eqb (fst f) (sh_rel sh)); reflexivity.
Qed.

Lemma value_eqb_refl_local : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Lemma value_eqb_neq_local : forall v w, v <> w -> value_eqb v w = false.
Proof. intros v w N. unfold value_eqb. destruct (value_eq_dec v w); congruence. Qed.

(** ** Group stores *)

(** The integer a fold reads from a collected value: the value, or its
    first part when the value is a tuple of the value and the body's
    variables. *)
Definition fval (proj : bool) (v : value) : option Z :=
  match (if proj then match v with VPair a _ => Some a | _ => None end else Some v) with
  | Some (VInt z) => Some z
  | _ => None
  end.

Definition zval (proj : bool) (v : value) : Z := match fval proj v with Some z => z | None => 0%Z end.
Definition isbad (proj : bool) (v : value) : bool := match fval proj v with Some _ => false | None => true end.

Record grp := mk_grp {
  g_set : ValueSet.t;        (* the values some fact gives *)
  g_more : VMap.t nat;       (* a value given by c + 1 facts, c >= 1: c *)
  g_n : nat;                 (* how many values *)
  g_sum : Z;                 (* the sum of their integers *)
  g_bad : nat;               (* how many have no integer *)
  g_fact : option fact       (* the group's collect fact, once listed ([render_c]) *)
}.

Definition g_empty : grp := mk_grp ValueSet.empty (VMap.empty nat) 0 0%Z 0 None.

Definition gcount (g : grp) (v : value) : nat :=
  if ValueSet.mem v (g_set g) then S (match VMap.find v (g_more g) with Some c => c | None => 0 end) else 0.

Definition sumz (l : list Z) : Z := fold_right Z.add 0%Z l.

Definition g_wf (proj : bool) (g : grp) : Prop :=
  (forall v c, VMap.find v (g_more g) = Some c -> ValueSet.In v (g_set g) /\ 0 < c) /\
  g_n g = length (ValueSet.elements (g_set g)) /\
  g_bad g = length (filter (isbad proj) (ValueSet.elements (g_set g))) /\
  g_sum g = sumz (map (zval proj) (ValueSet.elements (g_set g))).

Definition ginc (proj : bool) (g : grp) (v : value) : grp :=
  if ValueSet.mem v (g_set g) then
    mk_grp (g_set g) (VMap.add v (S (match VMap.find v (g_more g) with Some c => c | None => 0 end)) (g_more g))
      (g_n g) (g_sum g) (g_bad g) (g_fact g)
  else
    mk_grp (ValueSet.add v (g_set g)) (g_more g) (S (g_n g)) (g_sum g + zval proj v)%Z
      (if isbad proj v then S (g_bad g) else g_bad g) None.

Definition gdec (proj : bool) (g : grp) (v : value) : grp :=
  match VMap.find v (g_more g) with
  | Some (S (S c)) => mk_grp (g_set g) (VMap.add v (S c) (g_more g)) (g_n g) (g_sum g) (g_bad g) (g_fact g)
  | Some _ => mk_grp (g_set g) (VMap.remove v (g_more g)) (g_n g) (g_sum g) (g_bad g) (g_fact g)
  | None =>
      if ValueSet.mem v (g_set g) then
        mk_grp (ValueSet.remove v (g_set g)) (g_more g) (pred (g_n g)) (g_sum g - zval proj v)%Z
          (if isbad proj v then pred (g_bad g) else g_bad g) None
      else g
  end.

(** *** The elements of a value set *)

Lemma vs_elements_in : forall s x, In x (ValueSet.elements s) <-> ValueSet.In x s.
Proof.
  intros s x. rewrite <- ValueSet.elements_spec1, InA_alt. split.
  - intros H. exists x. split; [reflexivity | exact H].
  - intros [y [E H]]. unfold ValueOT.eq in E. subst y. exact H.
Qed.

Lemma vs_elements_nodup : forall s, NoDup (ValueSet.elements s).
Proof.
  intros s. pose proof (ValueSet.elements_spec2w s) as H. induction H as [|x l Hx _ IH]; constructor; [| exact IH].
  intros Hin. apply Hx. apply InA_alt. exists x. split; [reflexivity | exact Hin].
Qed.

Lemma vs_elements_sorted : forall s, StronglySorted vlt (ValueSet.elements s).
Proof.
  intros s. apply Sorted_StronglySorted; [intros a b c; apply value_cmp_trans |].
  exact (ValueSet.elements_spec2 s).
Qed.

Lemma vs_mem_iff : forall v s, ValueSet.mem v s = true <-> ValueSet.In v s.
Proof. intros v s. apply ValueSet.mem_spec. Qed.

Lemma vs_mem_empty : forall v, ValueSet.mem v ValueSet.empty = false.
Proof.
  intros v. destruct (ValueSet.mem v ValueSet.empty) eqn:M; [| reflexivity].
  apply vs_mem_iff in M. destruct (ValueSet.empty_spec M).
Qed.

Lemma vs_mem_add_other : forall v w s, v <> w -> ValueSet.mem w (ValueSet.add v s) = ValueSet.mem w s.
Proof.
  intros v w s N. apply Bool.eq_iff_eq_true. rewrite !vs_mem_iff, ValueSet.add_spec. unfold ValueOT.eq.
  split; [intros [E | H]; [congruence | exact H] | intros H; right; exact H].
Qed.

Lemma vs_mem_remove_other : forall v w s, v <> w -> ValueSet.mem w (ValueSet.remove v s) = ValueSet.mem w s.
Proof.
  intros v w s N. apply Bool.eq_iff_eq_true. rewrite !vs_mem_iff, ValueSet.remove_spec. unfold ValueOT.eq.
  split; [intros [H _]; exact H | intros H; split; [exact H | congruence]].
Qed.

Lemma vs_mem_add_same : forall v s, ValueSet.mem v (ValueSet.add v s) = true.
Proof. intros v s. apply vs_mem_iff, ValueSet.add_spec. left. reflexivity. Qed.

Lemma vs_mem_remove_same : forall v s, ValueSet.mem v (ValueSet.remove v s) = false.
Proof.
  intros v s. destruct (ValueSet.mem v (ValueSet.remove v s)) eqn:E; [| reflexivity].
  apply vs_mem_iff, ValueSet.remove_spec in E as [_ N]. exfalso. apply N. reflexivity.
Qed.

Lemma vs_add_perm : forall v s, ~ ValueSet.In v s ->
  Permutation (ValueSet.elements (ValueSet.add v s)) (v :: ValueSet.elements s).
Proof.
  intros v s Hn. apply NoDup_Permutation; [apply vs_elements_nodup | |].
  - constructor; [rewrite vs_elements_in; exact Hn | apply vs_elements_nodup].
  - intros x. cbn [In]. rewrite !vs_elements_in, ValueSet.add_spec. unfold ValueOT.eq.
    split; intros [H | H]; auto.
Qed.

Lemma vs_remove_perm : forall v s, ValueSet.In v s ->
  Permutation (ValueSet.elements s) (v :: ValueSet.elements (ValueSet.remove v s)).
Proof.
  intros v s Hv. apply NoDup_Permutation; [apply vs_elements_nodup | |].
  - constructor; [rewrite vs_elements_in, ValueSet.remove_spec; intros [_ N]; apply N; reflexivity | apply vs_elements_nodup].
  - intros x. cbn [In]. rewrite !vs_elements_in, ValueSet.remove_spec. unfold ValueOT.eq. split.
    + intros H. destruct (value_eq_dec v x) as [E | N]; [left; exact E | right; split; [exact H | congruence]].
    + intros [<- | [H _]]; [exact Hv | exact H].
Qed.

Lemma sumz_perm : forall l1 l2, Permutation l1 l2 -> sumz l1 = sumz l2.
Proof. intros l1 l2 H. unfold sumz. induction H as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; cbn [fold_right]; lia. Qed.

Lemma summaries_perm : forall proj l1 l2, Permutation l1 l2 ->
  length l1 = length l2 /\ length (filter (isbad proj) l1) = length (filter (isbad proj) l2) /\
  sumz (map (zval proj) l1) = sumz (map (zval proj) l2).
Proof.
  intros proj l1 l2 H. split; [apply Permutation_length, H |].
  split; [apply Permutation_length, filter_perm, H | apply sumz_perm, Permutation_map, H].
Qed.

(** *** One fact more or less *)

Lemma vs_elements_empty : ValueSet.elements ValueSet.empty = [].
Proof.
  destruct (ValueSet.elements ValueSet.empty) as [|x l] eqn:H; [reflexivity |].
  exfalso. assert (Hx : In x (ValueSet.elements ValueSet.empty)) by (rewrite H; left; reflexivity).
  apply vs_elements_in in Hx. exact (ValueSet.empty_spec Hx).
Qed.

Lemma g_empty_wf : forall proj, g_wf proj g_empty.
Proof.
  intros proj. unfold g_wf, g_empty. cbn [g_more g_set g_n g_bad g_sum].
  rewrite vs_elements_empty. split; [| repeat split].
  intros v c Hc. rewrite VMapF.empty_o in Hc. discriminate.
Qed.

Lemma gcount_pos : forall g v, 0 < gcount g v <-> ValueSet.In v (g_set g).
Proof.
  intros g v. unfold gcount. destruct (ValueSet.mem v (g_set g)) eqn:E.
  - split; [intros _; apply vs_mem_iff, E | lia].
  - split; [lia | intros H; apply vs_mem_iff in H; congruence].
Qed.

Lemma gcount_inc : forall proj g v w, g_wf proj g ->
  gcount (ginc proj g v) w = gcount g w + (if value_eqb v w then 1 else 0).
Proof.
  intros proj g v w [Hm _]. unfold ginc.
  destruct (ValueSet.mem v (g_set g)) eqn:Ev; unfold gcount; cbn [g_set g_more].
  - destruct (value_eq_dec v w) as [<- | N].
    + rewrite Ev, VMapF.add_eq_o by reflexivity. rewrite (value_eqb_refl_local v). lia.
    + rewrite VMapF.add_neq_o by exact N. rewrite (value_eqb_neq_local v w N). lia.
  - destruct (value_eq_dec v w) as [<- | N].
    + rewrite vs_mem_add_same, Ev, (value_eqb_refl_local v).
      destruct (VMap.find v (g_more g)) as [c|] eqn:F; [| lia].
      exfalso. destruct (Hm v c F) as [Hin _]. apply vs_mem_iff in Hin. congruence.
    + rewrite (vs_mem_add_other v w _ N), (value_eqb_neq_local v w N). lia.
Qed.

Lemma gcount_dec : forall proj g v w, g_wf proj g ->
  gcount (gdec proj g v) w = gcount g w - (if value_eqb v w then 1 else 0).
Proof.
  intros proj g v w [Hm _]. unfold gdec.
  destruct (VMap.find v (g_more g)) as [c|] eqn:F.
  - destruct (Hm v c F) as [Hin Hc]. apply vs_mem_iff in Hin.
    destruct c as [|[|c]]; [lia | |]; unfold gcount; cbn [g_set g_more].
    + destruct (value_eq_dec v w) as [<- | N].
      * rewrite Hin, VMapF.remove_eq_o by reflexivity. rewrite F, (value_eqb_refl_local v). lia.
      * rewrite VMapF.remove_neq_o by exact N. rewrite (value_eqb_neq_local v w N). lia.
    + destruct (value_eq_dec v w) as [<- | N].
      * rewrite Hin, VMapF.add_eq_o by reflexivity. rewrite F, (value_eqb_refl_local v). lia.
      * rewrite VMapF.add_neq_o by exact N. rewrite (value_eqb_neq_local v w N). lia.
  - destruct (ValueSet.mem v (g_set g)) eqn:Ev.
    + unfold gcount; cbn [g_set g_more]. destruct (value_eq_dec v w) as [<- | N].
      * rewrite vs_mem_remove_same, Ev, F, (value_eqb_refl_local v). lia.
      * rewrite (vs_mem_remove_other v w _ N), (value_eqb_neq_local v w N). lia.
    + destruct (value_eq_dec v w) as [<- | N].
      * unfold gcount. rewrite Ev, (value_eqb_refl_local v). reflexivity.
      * rewrite (value_eqb_neq_local v w N). lia.
Qed.

Lemma ginc_wf : forall proj g v, g_wf proj g -> g_wf proj (ginc proj g v) /\ ValueSet.In v (g_set (ginc proj g v)).
Proof.
  intros proj g v W. pose proof W as [Hm [Hn [Hb Hs]]]. unfold ginc, g_wf.
  destruct (ValueSet.mem v (g_set g)) eqn:Ev; cbn [g_set g_more g_n g_bad g_sum g_fact].
  - split; [| apply vs_mem_iff, Ev]. split; [| split; [exact Hn | split; assumption]].
    intros w c Hc. rewrite VMapF.add_o in Hc. destruct (VMap.E.eq_dec v w) as [E | N].
    + change (v = w) in E. subst w. injection Hc as <-. split; [apply vs_mem_iff, Ev | lia].
    + exact (Hm w c Hc).
  - assert (Hv : ~ ValueSet.In v (g_set g)) by (intros H; apply vs_mem_iff in H; congruence).
    pose proof (vs_add_perm v _ Hv) as P. destruct (summaries_perm proj _ _ P) as [P1 [P2 P3]].
    split; [| apply ValueSet.add_spec; left; reflexivity].
    split; [| split; [| split]].
    + intros w c Hc. destruct (Hm w c Hc) as [Hw Hc0]. split; [apply ValueSet.add_spec; right; exact Hw | exact Hc0].
    + rewrite (Permutation_length P). cbn [length]. rewrite Hn. reflexivity.
    + rewrite P2. cbn [filter]. destruct (isbad proj v); cbn [length]; rewrite Hb; reflexivity.
    + rewrite P3. cbn [map]. unfold sumz at 1. cbn [fold_right]. fold (sumz (map (zval proj) (ValueSet.elements (g_set g)))).
      rewrite Hs. lia.
Qed.

Lemma gdec_wf : forall proj g v, g_wf proj g -> g_wf proj (gdec proj g v).
Proof.
  intros proj g v W. pose proof W as [Hm [Hn [Hb Hs]]]. unfold gdec, g_wf.
  destruct (VMap.find v (g_more g)) as [c|] eqn:F.
  - destruct (Hm v c F) as [Hin Hc]. destruct c as [|[|c]]; [lia | |]; cbn [g_set g_more g_n g_bad g_sum g_fact].
    + split; [| split; [exact Hn | split; assumption]].
      intros w c' Hc'. rewrite VMapF.remove_o in Hc'. destruct (VMap.E.eq_dec v w); [discriminate | exact (Hm w c' Hc')].
    + split; [| split; [exact Hn | split; assumption]].
      intros w c' Hc'. rewrite VMapF.add_o in Hc'. destruct (VMap.E.eq_dec v w) as [E | N].
      * change (v = w) in E. subst w. injection Hc' as <-. split; [exact Hin | lia].
      * exact (Hm w c' Hc').
  - destruct (ValueSet.mem v (g_set g)) eqn:Ev; [| exact W]. cbn [g_set g_more g_n g_bad g_sum g_fact].
    apply vs_mem_iff in Ev.
    pose proof (vs_remove_perm v _ Ev) as P. destruct (summaries_perm proj _ _ P) as [P1 [P2 P3]].
    split; [| split; [| split]].
    + intros w c Hc. destruct (Hm w c Hc) as [Hw Hc0]. split; [| exact Hc0].
      apply ValueSet.remove_spec. split; [exact Hw |]. unfold ValueOT.eq. intros E. subst w. congruence.
    + rewrite Hn, (Permutation_length P). reflexivity.
    + rewrite Hb, P2. cbn [filter]. destruct (isbad proj v); cbn [length]; reflexivity.
    + rewrite Hs, P3. cbn [map]. unfold sumz at 1. cbn [fold_right]. fold (sumz (map (zval proj) (ValueSet.elements (ValueSet.remove v (g_set g))))). lia.
Qed.

(** *** Groups by key *)

Definition gmap := VMap.t grp.

Definition gfind (G : gmap) (k : list value) : grp :=
  match VMap.find (list_to_value k) G with Some g => g | None => g_empty end.

Definition gcount_of (G : gmap) (k : list value) (v : value) : nat := gcount (gfind G k) v.

Definition minc (proj : bool) (G : gmap) (k : list value) (v : value) : gmap :=
  VMap.add (list_to_value k) (ginc proj (gfind G k) v) G.

Definition mdec (proj : bool) (G : gmap) (k : list value) (v : value) : gmap :=
  match VMap.find (list_to_value k) G with
  | Some g =>
      let g' := gdec proj g v in
      if ValueSet.is_empty (g_set g') then VMap.remove (list_to_value k) G else VMap.add (list_to_value k) g' G
  | None => G
  end.

(** Every group is well formed and has a value; its key is a list. *)
Definition gmap_wf (proj : bool) (G : gmap) : Prop :=
  forall kv g, VMap.find kv G = Some g ->
    g_wf proj g /\ (exists v, ValueSet.In v (g_set g)) /\ kv = list_to_value (elems kv).

Lemma elems_list_to_value : forall k, elems (list_to_value k) = k.
Proof. induction k as [|x k IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma gmap_empty_wf : forall proj, gmap_wf proj (VMap.empty grp).
Proof. intros proj kv g H. rewrite VMapF.empty_o in H. discriminate. Qed.

Lemma gfind_wf : forall proj G k, gmap_wf proj G -> g_wf proj (gfind G k).
Proof.
  intros proj G k W. unfold gfind.
  destruct (VMap.find (list_to_value k) G) as [g|] eqn:E; [exact (proj1 (W _ _ E)) | apply g_empty_wf].
Qed.

Lemma gfind_add : forall G k k' g, gfind (VMap.add (list_to_value k) g G) k' = if vals_eqb k k' then g else gfind G k'.
Proof.
  intros G k k' g. unfold gfind. rewrite VMapF.add_o.
  destruct (VMap.E.eq_dec (list_to_value k) (list_to_value k')) as [E | N]; destruct (vals_eqb k k') eqn:B.
  - reflexivity.
  - change (list_to_value k = list_to_value k') in E. apply list_to_value_inj in E. subst k'.
    rewrite (proj2 (vals_eqb_iff k k) eq_refl) in B. discriminate.
  - apply vals_eqb_iff in B. subst k'. exfalso. apply N. reflexivity.
  - reflexivity.
Qed.

Lemma gfind_remove : forall G k k', gfind (VMap.remove (list_to_value k) G) k' = if vals_eqb k k' then g_empty else gfind G k'.
Proof.
  intros G k k'. unfold gfind. rewrite VMapF.remove_o.
  destruct (VMap.E.eq_dec (list_to_value k) (list_to_value k')) as [E | N]; destruct (vals_eqb k k') eqn:B.
  - reflexivity.
  - change (list_to_value k = list_to_value k') in E. apply list_to_value_inj in E. subst k'.
    rewrite (proj2 (vals_eqb_iff k k) eq_refl) in B. discriminate.
  - apply vals_eqb_iff in B. subst k'. exfalso. apply N. reflexivity.
  - reflexivity.
Qed.

Lemma gcount_empty : forall v, gcount g_empty v = 0.
Proof. intros v. unfold gcount. cbn [g_set g_empty]. rewrite vs_mem_empty. reflexivity. Qed.

Definition kv_hit (k : list value) (v : value) (k' : list value) (v' : value) : nat :=
  if vals_eqb k k' && value_eqb v v' then 1 else 0.

Lemma minc_count : forall proj G k v k' v', gmap_wf proj G ->
  gcount_of (minc proj G k v) k' v' = gcount_of G k' v' + kv_hit k v k' v'.
Proof.
  intros proj G k v k' v' W. unfold gcount_of, minc, kv_hit. rewrite gfind_add.
  destruct (vals_eqb k k') eqn:B; cbn [andb].
  - apply vals_eqb_iff in B. subst k'. apply gcount_inc, gfind_wf, W.
  - lia.
Qed.

Lemma mdec_count : forall proj G k v k' v', gmap_wf proj G ->
  gcount_of (mdec proj G k v) k' v' = gcount_of G k' v' - kv_hit k v k' v'.
Proof.
  intros proj G k v k' v' W. unfold gcount_of, mdec, kv_hit.
  destruct (VMap.find (list_to_value k) G) as [g|] eqn:F.
  - assert (Hg : gfind G k = g) by (unfold gfind; rewrite F; reflexivity).
    assert (Wg : g_wf proj g) by exact (proj1 (W _ _ F)).
    destruct (ValueSet.is_empty (g_set (gdec proj g v))) eqn:Em.
    + rewrite gfind_remove. destruct (vals_eqb k k') eqn:B; cbn [andb]; [| lia].
      apply vals_eqb_iff in B. subst k'. rewrite Hg, gcount_empty.
      rewrite <- (gcount_dec proj g v v' Wg).
      apply ValueSet.is_empty_spec in Em.
      unfold gcount. destruct (ValueSet.mem v' (g_set (gdec proj g v))) eqn:M2; [| reflexivity].
      apply vs_mem_iff in M2. exfalso. exact (Em _ M2).
    + rewrite gfind_add. destruct (vals_eqb k k') eqn:B; cbn [andb]; [| lia].
      apply vals_eqb_iff in B. subst k'. rewrite Hg. apply gcount_dec, Wg.
  - assert (Hg : gfind G k = g_empty) by (unfold gfind; rewrite F; reflexivity).
    destruct (vals_eqb k k') eqn:B; cbn [andb]; [| lia].
    apply vals_eqb_iff in B. subst k'. rewrite Hg, gcount_empty. reflexivity.
Qed.

Lemma minc_wf : forall proj G k v, gmap_wf proj G -> gmap_wf proj (minc proj G k v).
Proof.
  intros proj G k v W kv g H. unfold minc in H. rewrite VMapF.add_o in H.
  destruct (VMap.E.eq_dec (list_to_value k) kv) as [E | N].
  - change (list_to_value k = kv) in E. subst kv. injection H as <-.
    destruct (ginc_wf proj (gfind G k) v (gfind_wf proj G k W)) as [Wg Hv].
    split; [exact Wg |]. split; [exists v; exact Hv |]. rewrite elems_list_to_value. reflexivity.
  - exact (W kv g H).
Qed.

Lemma mdec_wf : forall proj G k v, gmap_wf proj G -> gmap_wf proj (mdec proj G k v).
Proof.
  intros proj G k v W kv g H. unfold mdec in H.
  destruct (VMap.find (list_to_value k) G) as [g0|] eqn:F; [| exact (W kv g H)].
  destruct (ValueSet.is_empty (g_set (gdec proj g0 v))) eqn:Em.
  - rewrite VMapF.remove_o in H. destruct (VMap.E.eq_dec (list_to_value k) kv); [discriminate | exact (W kv g H)].
  - rewrite VMapF.add_o in H. destruct (VMap.E.eq_dec (list_to_value k) kv) as [E | N]; [| exact (W kv g H)].
    change (list_to_value k = kv) in E. subst kv. injection H as <-.
    split; [apply gdec_wf, (proj1 (W _ _ F)) |]. split; [| rewrite elems_list_to_value; reflexivity].
    destruct (ValueSet.elements (g_set (gdec proj g0 v))) as [|x l] eqn:El.
    + exfalso. assert (Hemp : ValueSet.Empty (g_set (gdec proj g0 v))).
      { intros x Hx. apply vs_elements_in in Hx. rewrite El in Hx. destruct Hx. }
      apply ValueSet.is_empty_spec in Hemp. congruence.
    + exists x. apply vs_elements_in. rewrite El. left. reflexivity.
Qed.

(** *** Many facts *)

Definition agstep (o : oracle) (sh : ashape) (proj : bool) (add : bool) (G : gmap) (f : fact) : gmap :=
  match pair_at o sh f with
  | Some (k, v) => if add then minc proj G k v else mdec proj G k v
  | None => G
  end.

Definition gadd (o : oracle) (sh : ashape) (proj : bool) (G : gmap) (L : list fact) : gmap :=
  fold_left (agstep o sh proj true) L G.

Definition gsub (o : oracle) (sh : ashape) (proj : bool) (G : gmap) (L : list fact) : gmap :=
  fold_left (agstep o sh proj false) L G.

Lemma ccount_cons : forall o sh f L k v,
  ccount o sh (f :: L) k v = (if kv_is k v (pair_at o sh f) then 1 else 0) + ccount o sh L k v.
Proof. intros. unfold ccount. cbn [filter]. destruct (kv_is k v (pair_at o sh f)); reflexivity. Qed.

Lemma kv_is_hit : forall k0 v0 k v, kv_is k v (Some (k0, v0)) = vals_eqb k0 k && value_eqb v0 v.
Proof. reflexivity. Qed.

Lemma gadd_count : forall o sh proj L G, gmap_wf proj G ->
  gmap_wf proj (gadd o sh proj G L) /\
  forall k v, gcount_of (gadd o sh proj G L) k v = gcount_of G k v + ccount o sh L k v.
Proof.
  intros o sh proj L. induction L as [|f L IH]; intros G W.
  - split; [exact W | intros k v; unfold ccount; cbn; lia].
  - unfold gadd. cbn [fold_left]. fold (gadd o sh proj (agstep o sh proj true G f) L).
    assert (W1 : gmap_wf proj (agstep o sh proj true G f)).
    { unfold agstep. destruct (pair_at o sh f) as [[k v]|]; [apply minc_wf, W | exact W]. }
    destruct (IH _ W1) as [W2 H2]. split; [exact W2 |]. intros k v. rewrite H2, ccount_cons.
    unfold agstep. destruct (pair_at o sh f) as [[k0 v0]|] eqn:Ep.
    + rewrite (minc_count proj G k0 v0 k v W), kv_is_hit. unfold kv_hit. lia.
    + cbn [kv_is]. lia.
Qed.

Lemma gsub_count : forall o sh proj L G, gmap_wf proj G ->
  (forall k v, ccount o sh L k v <= gcount_of G k v) ->
  gmap_wf proj (gsub o sh proj G L) /\
  forall k v, gcount_of (gsub o sh proj G L) k v = gcount_of G k v - ccount o sh L k v.
Proof.
  intros o sh proj L. induction L as [|f L IH]; intros G W Hle.
  - split; [exact W | intros k v; unfold ccount; cbn; lia].
  - unfold gsub. cbn [fold_left]. fold (gsub o sh proj (agstep o sh proj false G f) L).
    assert (W1 : gmap_wf proj (agstep o sh proj false G f)).
    { unfold agstep. destruct (pair_at o sh f) as [[k v]|]; [apply mdec_wf, W | exact W]. }
    assert (C1 : forall k v, gcount_of (agstep o sh proj false G f) k v =
                             gcount_of G k v - (if kv_is k v (pair_at o sh f) then 1 else 0)).
    { intros k v. unfold agstep. destruct (pair_at o sh f) as [[k0 v0]|] eqn:Ep.
      - rewrite (mdec_count proj G k0 v0 k v W), kv_is_hit. reflexivity.
      - cbn [kv_is]. lia. }
    assert (Hle1 : forall k v, ccount o sh L k v <= gcount_of (agstep o sh proj false G f) k v).
    { intros k v. rewrite C1. specialize (Hle k v). rewrite ccount_cons in Hle. lia. }
    destruct (IH _ W1 Hle1) as [W2 H2]. split; [exact W2 |]. intros k v.
    rewrite H2, C1. specialize (Hle k v). rewrite ccount_cons in Hle |- *. lia.
Qed.

(** ** A change, by the facts it may touch

    [L1] and [L2] are a relation's facts before and after; [C1] and [C2]
    are the facts whose pairs may differ (with the facts that left or
    came), [U] the rest, whose pairs are the same before and after. *)
Theorem patch_groups_ok : forall o1 o2 sh proj G L1 L2 C1 C2 U,
  gmap_wf proj G -> (forall k v, gcount_of G k v = ccount o1 sh L1 k v) ->
  Permutation L1 (C1 ++ U) -> Permutation L2 (C2 ++ U) ->
  (forall f, In f U -> pair_at o1 sh f = pair_at o2 sh f) ->
  gmap_wf proj (gadd o2 sh proj (gsub o1 sh proj G C1) C2) /\
  forall k v, gcount_of (gadd o2 sh proj (gsub o1 sh proj G C1) C2) k v = ccount o2 sh L2 k v.
Proof.
  intros o1 o2 sh proj G L1 L2 C1 C2 U W HG P1 P2 HU.
  assert (Hle : forall k v, ccount o1 sh C1 k v <= gcount_of G k v).
  { intros k v. rewrite HG, (ccount_perm o1 sh _ _ k v P1), ccount_app. lia. }
  destruct (gsub_count o1 sh proj C1 G W Hle) as [W1 H1].
  destruct (gadd_count o2 sh proj C2 _ W1) as [W2 H2].
  split; [exact W2 |]. intros k v. rewrite H2, H1, HG.
  rewrite (ccount_perm o1 sh _ _ k v P1), (ccount_perm o2 sh _ _ k v P2), !ccount_app.
  rewrite (ccount_ext o1 o2 sh U k v HU). lia.
Qed.

(** A store counted from scratch. *)
Lemma build_groups_ok : forall o sh proj L,
  gmap_wf proj (gadd o sh proj (VMap.empty grp) L) /\
  forall k v, gcount_of (gadd o sh proj (VMap.empty grp) L) k v = ccount o sh L k v.
Proof.
  intros o sh proj L. destruct (gadd_count o sh proj L (VMap.empty grp) (gmap_empty_wf proj)) as [W H].
  split; [exact W |]. intros k v. rewrite H. unfold gcount_of, gfind. rewrite VMapF.empty_o, gcount_empty. reflexivity.
Qed.

(** ** The collect rule's facts from a store *)

Lemma eval_exprs_length_local : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E. induction es as [|e es IH]; intros vs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (eval E e); [| discriminate]. destruct (eval_exprs E es) as [vs1|] eqn:Hs; [| discriminate].
    injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Definition render_a (A : rel) (G : gmap) : db :=
  map (fun kg : value * grp => (A, elems (fst kg) ++ [list_to_value (ValueSet.elements (g_set (snd kg)))]))
    (VMap.elements G).

Lemma vmap_in_elements : forall {e : Type} (m : VMap.t e) k x, In (k, x) (VMap.elements m) <-> VMap.find k m = Some x.
Proof.
  intros e m k x. rewrite <- VMapF.find_mapsto_iff, VMapF.elements_mapsto_iff, InA_alt. split.
  - intros H. exists (k, x). split; [split; reflexivity | exact H].
  - intros [[k' x'] [[E1 E2] H]]. cbn in E1, E2. change (k = k') in E1. subst. exact H.
Qed.

Lemma agg_key_iff : forall D r sh proj G k v, shape_of r = Some sh -> gmap_wf proj G ->
  (forall k v, gcount_of G k v = ccount (db_oracle D) sh D k v) ->
  (In (k, v) (agg_pairs D r (sh_val sh)) <-> ValueSet.In v (g_set (gfind G k))).
Proof.
  intros D r sh proj G k v Hs W HG.
  rewrite (agg_pairs_shape D r sh k v Hs), <- gcount_pos. fold (gcount_of G k v). rewrite HG, ccount_pos. reflexivity.
Qed.

(** The store's facts are the collect rule's output on the database it counts. *)
Theorem render_a_iff : forall D r sh proj G f, shape_of r = Some sh -> gmap_wf proj G ->
  (forall k v, gcount_of G k v = ccount (db_oracle D) sh D k v) ->
  (In f (render_a (head r) G) <-> In f (apply_agg D r (sh_val sh))).
Proof.
  intros D r sh proj G f Hs W HG. rewrite in_apply_agg. unfold render_a. rewrite in_map_iff.
  assert (Grp : forall k g, VMap.find (list_to_value k) G = Some g ->
     ValueSet.elements (g_set g) = group (agg_pairs D r (sh_val sh)) k).
  { intros k g F. apply sorted_unique; [apply vs_elements_sorted | unfold group; apply canon_sorted |].
    intros w. rewrite vs_elements_in, in_group, (agg_key_iff D r sh proj G k w Hs W HG). unfold gfind. rewrite F. reflexivity. }
  split.
  - intros [[kv g] [Ef Hin]]. cbn [fst snd] in Ef. apply vmap_in_elements in Hin.
    destruct (W kv g Hin) as [_ [[v Hv] Ekv]].
    rewrite Ekv in Hin. exists (elems kv). split.
    + apply in_map_iff. exists (elems kv, v). split; [reflexivity |].
      apply (agg_key_iff D r sh proj G _ v Hs W HG). unfold gfind. rewrite Hin. exact Hv.
    + rewrite <- Ef, (Grp _ g Hin). reflexivity.
  - intros [k [Hk Ef]]. apply in_map_iff in Hk as [[k1 v] [Ek Hkv]]. cbn [fst] in Ek. subst k1.
    apply (agg_key_iff D r sh proj G k v Hs W HG) in Hkv. unfold gfind in Hkv.
    destruct (VMap.find (list_to_value k) G) as [g|] eqn:F.
    + exists (list_to_value k, g). cbn [fst snd]. split.
      * rewrite elems_list_to_value, Ef, (Grp k g F). reflexivity.
      * apply vmap_in_elements, F.
    + cbn [g_empty g_set] in Hkv. destruct (ValueSet.empty_spec Hkv).
Qed.

(** Every group key a store holds has the group columns' length. *)
Lemma gmap_key_length : forall D sh proj G kv g, gmap_wf proj G ->
  (forall k v, gcount_of G k v = ccount (db_oracle D) sh D k v) ->
  VMap.find kv G = Some g -> length (elems kv) = length (sh_args sh).
Proof.
  intros D sh proj G kv g W HG F. destruct (W kv g F) as [_ [[v Hv] Ekv]].
  assert (Hc : 0 < gcount_of G (elems kv) v).
  { unfold gcount_of, gfind. rewrite <- Ekv, F. apply gcount_pos, Hv. }
  rewrite HG in Hc. apply ccount_pos in Hc as [f [_ Hp]].
  apply pair_at_some in Hp as [_ [E0 [E [_ [_ [Hk _]]]]]].
  exact (eval_exprs_length_local E _ _ Hk).
Qed.

(** ** The folds [Elab.expand_aggregates] writes, read off a group

    [count()] folds [%a + 1] from 0, [sum(e)] folds [%a + %x.0] (or
    [%a + %x]) from 0, and [min]/[max] fold a pair (seen one yet, the best
    so far) and take its second part. Each is recognised by its shape
    ([recognize_fold]) and computed from the group's summaries
    ([fold_res]); [fold_eval] shows that is what evaluating the fold over
    the group's sorted list of values gives. *)

Inductive fkind : Type :=
| FCount (init step : Z)
| FSum (init : Z) (proj : bool)
| FMin (proj : bool)
| FMax (proj : bool).

Definition fk_proj (fk : fkind) : bool :=
  match fk with FCount _ _ => false | FSum _ p | FMin p | FMax p => p end.

Definition fv_expr (proj : bool) (x : string) : expr := if proj then EFst (EVar x) else EVar x.

Definition fold_res (fk : fkind) (g : grp) : option Z :=
  match fk with
  | FCount i c => Some (i + c * Z.of_nat (g_n g))%Z
  | FSum i p => if Nat.eqb (g_bad g) 0 then Some (i + g_sum g)%Z else None
  | FMin p => if Nat.eqb (g_bad g) 0 then match ValueSet.min_elt (g_set g) with Some x => fval p x | None => None end else None
  | FMax p => if Nat.eqb (g_bad g) 0 then match ValueSet.max_elt (g_set g) with Some x => fval p x | None => None end else None
  end.

(** *** Folds over a list value *)

Fixpoint foldv (E : env) (x a : string) (b : expr) (vi : value) (v : value) : option value :=
  match v with
  | VNil => Some vi
  | VCons h t => match foldv E x a b vi t with Some va => eval ((x, h) :: (a, va) :: E) b | None => None end
  | _ => None
  end.

Lemma eval_fold : forall E l i x a b,
  eval E (EFold l i x a b) = match eval E l, eval E i with Some vl, Some vi => foldv E x a b vi vl | _, _ => None end.
Proof.
  intros E l i x a b. cbn [eval]. destruct (eval E l) as [vl|]; [| reflexivity]. destruct (eval E i) as [vi|]; [| reflexivity].
  induction vl; try reflexivity. cbn [foldv]. rewrite <- IHvl2. reflexivity.
Qed.

Lemma lookup_two : forall (E : env) x a (h va : value), x <> a ->
  lookup ((x, h) :: (a, va) :: E) x = Some h /\ lookup ((x, h) :: (a, va) :: E) a = Some va.
Proof.
  intros E x a h va N. cbn [lookup]. rewrite String.eqb_refl. split; [reflexivity |].
  destruct (String.eqb a x) eqn:E1; [apply String.eqb_eq in E1; congruence |]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma eval_fv : forall E p x h, lookup E x = Some h ->
  match eval E (fv_expr p x) with Some (VInt z) => Some z | _ => None end = fval p h.
Proof.
  intros E p x h H. unfold fv_expr, fval. destruct p; cbn [eval]; rewrite H; [| reflexivity].
  destruct h; reflexivity.
Qed.

Lemma fv_good : forall p h z, fval p h = Some z -> forall E x, lookup E x = Some h -> eval E (fv_expr p x) = Some (VInt z).
Proof.
  intros p h z Hf E x Hx. unfold fv_expr. unfold fval in Hf. destruct p; cbn [eval]; rewrite Hx.
  - destruct h as [| | | | a b | | | |]; try discriminate. destruct a; try discriminate. injection Hf as ->. reflexivity.
  - destruct h; try discriminate. injection Hf as ->. reflexivity.
Qed.

Lemma fv_bad_int : forall p h, fval p h = None -> forall E x, lookup E x = Some h ->
  forall w, eval E (fv_expr p x) <> Some (VInt w).
Proof.
  intros p h Hf E x Hx w He. pose proof (eval_fv E p x h Hx) as G. rewrite He, Hf in G. discriminate.
Qed.

Lemma foldv_count : forall E x a i c t l, x <> a ->
  foldv E x a (EBin OAdd (EVar a) (EConst (VInt c) t)) (VInt i) (list_to_value l) =
  Some (VInt (i + c * Z.of_nat (length l)))%Z.
Proof.
  intros E x a i c t l N. induction l as [|h l IH]; cbn [list_to_value foldv].
  - cbn [length]. f_equal. f_equal. lia.
  - rewrite IH. cbn [eval]. destruct (lookup_two E x a h (VInt (i + c * Z.of_nat (length l)))%Z N) as [_ Ha].
    rewrite Ha. cbn [eval_binop length]. f_equal. f_equal. lia.
Qed.

Lemma foldv_sum : forall E x a i p l, x <> a ->
  foldv E x a (EBin OAdd (EVar a) (fv_expr p x)) (VInt i) (list_to_value l) =
  if Nat.eqb (length (filter (isbad p) l)) 0 then Some (VInt (i + sumz (map (zval p) l)))%Z else None.
Proof.
  intros E x a i p l N. induction l as [|h l IH]; cbn [list_to_value foldv].
  - cbn. f_equal. f_equal. lia.
  - rewrite IH. destruct (Nat.eqb (length (filter (isbad p) l)) 0) eqn:Hl.
    + cbn [eval]. destruct (lookup_two E x a h (VInt (i + sumz (map (zval p) l)))%Z N) as [Hx Ha]. rewrite Ha.
      cbn [filter map].
      destruct (fval p h) as [z|] eqn:Hf.
      * assert (Bh : isbad p h = false) by (unfold isbad; rewrite Hf; reflexivity).
        assert (Zh : zval p h = z) by (unfold zval; rewrite Hf; reflexivity).
        rewrite Bh, Hl, Zh, (fv_good p h z Hf _ x Hx). cbn [eval_binop]. unfold sumz. cbn [fold_right].
        f_equal. f_equal. lia.
      * assert (Bh : isbad p h = true) by (unfold isbad; rewrite Hf; reflexivity).
        rewrite Bh. cbn [length Nat.eqb].
        destruct (eval ((x, h) :: (a, VInt (i + sumz (map (zval p) l))%Z) :: E) (fv_expr p x)) as [w|] eqn:Ew;
          [| reflexivity].
        destruct w; try reflexivity. exfalso. exact (fv_bad_int p h Hf _ x Hx _ Ew).
    + cbn [filter]. destruct (isbad p h); cbn [length]; [reflexivity |]. rewrite Hl. reflexivity.
Qed.

(** The minimum and maximum of a list of integers, as the folds compute them. *)
Fixpoint zext (mx : bool) (l : list Z) : Z :=
  match l with
  | [] => 0%Z
  | [z] => z
  | z :: l' => if mx then Z.max z (zext mx l') else Z.min z (zext mx l')
  end.

Lemma zext_cons2 : forall mx z w l,
  zext mx (z :: w :: l) = if mx then Z.max z (zext mx (w :: l)) else Z.min z (zext mx (w :: l)).
Proof. reflexivity. Qed.

Definition mm_body (mx : bool) (p : bool) (x a : string) (bt : ty) : expr :=
  EPair (EConst (VBool true) bt)
        (EIf (EBin OOr (EUn ONot (EFst (EVar a)))
                       (if mx then EBin OLt (ESnd (EVar a)) (fv_expr p x) else EBin OLt (fv_expr p x) (ESnd (EVar a))))
             (fv_expr p x) (ESnd (EVar a))).

Lemma mm_step : forall mx p E x a bt h s b, x <> a ->
  eval ((x, h) :: (a, VPair (VBool s) (VInt b)) :: E) (mm_body mx p x a bt) =
  match fval p h with
  | Some z => Some (VPair (VBool true) (VInt (if s then (if mx then Z.max z b else Z.min z b) else z)))
  | None => None
  end.
Proof.
  intros mx p E x a bt h s b N. destruct (lookup_two E x a h (VPair (VBool s) (VInt b)) N) as [Hx Ha].
  unfold mm_body. destruct (fval p h) as [z|] eqn:Hf.
  - pose proof (fv_good p h z Hf _ x Hx) as Hv.
    destruct mx; cbn [eval]; rewrite Ha, Hv; simpl; destruct s; simpl.
    + destruct (Z.ltb_spec b z); simpl; f_equal; f_equal; f_equal; lia.
    + reflexivity.
    + destruct (Z.ltb_spec z b); simpl; f_equal; f_equal; f_equal; lia.
    + reflexivity.
  - destruct (eval ((x, h) :: (a, VPair (VBool s) (VInt b)) :: E) (fv_expr p x)) as [w|] eqn:Ew.
    + destruct w; try (exfalso; exact (fv_bad_int p h Hf _ x Hx _ Ew));
        destruct mx; cbn [eval]; rewrite Ha, Ew; simpl; reflexivity.
    + destruct mx; cbn [eval]; rewrite Ha, Ew; simpl; reflexivity.
Qed.

Lemma foldv_mm : forall mx p E x a z0 bt l, x <> a ->
  foldv E x a (mm_body mx p x a bt) (VPair (VBool false) (VInt z0)) (list_to_value l) =
  if Nat.eqb (length (filter (isbad p) l)) 0 then
    Some (match l with
          | [] => VPair (VBool false) (VInt z0)
          | _ :: _ => VPair (VBool true) (VInt (zext mx (map (zval p) l)))
          end)
  else None.
Proof.
  intros mx p E x a z0 bt l N. induction l as [|h l IH]; [reflexivity |].
  cbn [list_to_value foldv]. rewrite IH. clear IH.
  destruct (Nat.eqb (length (filter (isbad p) l)) 0) eqn:Hl.
  - assert (Hs : exists s bb, (match l with
                               | [] => VPair (VBool false) (VInt z0)
                               | _ :: _ => VPair (VBool true) (VInt (zext mx (map (zval p) l)))
                               end) = VPair (VBool s) (VInt bb) /\
                  (if s then (l <> [] /\ bb = zext mx (map (zval p) l)) else l = [])).
    { destruct l as [|v l]; [exists false, z0; split; reflexivity |].
      exists true, (zext mx (map (zval p) (v :: l))). split; [reflexivity |]. split; [discriminate | reflexivity]. }
    destruct Hs as [s [bb [Es Hs]]]. rewrite Es, mm_step by exact N.
    cbn [filter map].
    destruct (fval p h) as [z|] eqn:Hf.
    2: { assert (Bh : isbad p h = true) by (unfold isbad; rewrite Hf; reflexivity). rewrite Bh. reflexivity. }
    assert (Bh : isbad p h = false) by (unfold isbad; rewrite Hf; reflexivity).
    assert (Zh : zval p h = z) by (unfold zval; rewrite Hf; reflexivity).
    rewrite Bh, Hl, Zh.
    destruct s.
    + destruct Hs as [Hn ->]. destruct l as [|v l]; [contradiction |]. cbn [map]. rewrite zext_cons2. destruct mx; reflexivity.
    + subst l. reflexivity.
  - cbn [filter]. destruct (isbad p h); cbn [length]; [reflexivity |]. rewrite Hl. reflexivity.
Qed.

(** The extreme of a list is the extreme element's integer. *)
Lemma zext_in : forall mx l, l <> [] -> In (zext mx l) l.
Proof.
  intros mx l. induction l as [|z l IH]; intros H; [contradiction |].
  destruct l as [|w l]; [left; reflexivity |]. rewrite zext_cons2.
  assert (Hin : In (zext mx (w :: l)) (w :: l)) by (apply IH; discriminate).
  destruct mx; [destruct (Z.max_spec z (zext true (w :: l))) as [[_ E] | [_ E]] |
                destruct (Z.min_spec z (zext false (w :: l))) as [[_ E] | [_ E]]];
    rewrite E; [right; exact Hin | left; reflexivity | left; reflexivity | right; exact Hin].
Qed.

Lemma zext_bound : forall (mx : bool) (l : list Z) (y : Z), In y l -> if mx then (y <= zext mx l)%Z else (zext mx l <= y)%Z.
Proof.
  intros mx l. induction l as [|z l IH]; intros y H; [destruct H |].
  destruct l as [|w l].
  - destruct H as [<- | []]. cbn. destruct mx; lia.
  - rewrite zext_cons2. destruct H as [<- | H].
    + destruct mx; lia.
    + specialize (IH y H). destruct mx; lia.
Qed.

Lemma zext_unique : forall (mx : bool) (l : list Z) (z : Z), In z l -> (forall y, In y l -> if mx then (y <= z)%Z else (z <= y)%Z) -> zext mx l = z.
Proof.
  intros mx l z Hz Hb. assert (Hn : l <> []) by (intros E; subst; destruct Hz).
  pose proof (zext_in mx l Hn) as Hi. pose proof (zext_bound mx l z Hz) as B1. pose proof (Hb _ Hi) as B2.
  destruct mx; lia.
Qed.

(** A collected value's integer does not decrease along the value order. *)
Lemma fval_mono : forall p x y zx zy, fval p x = Some zx -> fval p y = Some zy -> value_cmp x y <> Gt -> (zx <= zy)%Z.
Proof.
  intros p x y zx zy Hx Hy H. unfold fval in Hx, Hy. destruct p.
  - destruct x as [| | | | x1 x2 | | | |]; try discriminate. destruct x1; try discriminate. injection Hx as ->.
    destruct y as [| | | | y1 y2 | | | |]; try discriminate. destruct y1; try discriminate. injection Hy as ->.
    cbn [value_cmp] in H. destruct (Z.compare_spec zx zy); [lia | lia |]. exfalso. apply H. reflexivity.
  - destruct x; try discriminate. injection Hx as ->. destruct y; try discriminate. injection Hy as ->.
    cbn [value_cmp] in H. destruct (Z.compare_spec zx zy); [lia | lia | contradiction].
Qed.

Lemma all_good : forall (p : bool) (l : list value), Nat.eqb (length (filter (isbad p) l)) 0 = true -> forall v, In v l -> exists z, fval p v = Some z.
Proof.
  intros p l H v Hv. apply Nat.eqb_eq, length_zero_iff_nil in H.
  destruct (fval p v) as [z|] eqn:E; [exists z; reflexivity |].
  exfalso. assert (Hin : In v (filter (isbad p) l)) by (apply filter_In; split; [exact Hv | unfold isbad; rewrite E; reflexivity]).
  rewrite H in Hin. destruct Hin.
Qed.

Lemma extreme_elt : forall (mx p : bool) (s : ValueSet.t) (x : value), (forall v, ValueSet.In v s -> exists z, fval p v = Some z) ->
  (if mx then ValueSet.max_elt s else ValueSet.min_elt s) = Some x ->
  zext mx (map (zval p) (ValueSet.elements s)) = zval p x /\ exists z, fval p x = Some z.
Proof.
  intros mx p s x Hg He.
  assert (Hx : ValueSet.In x s) by (destruct mx; [apply ValueSet.max_elt_spec1 | apply ValueSet.min_elt_spec1]; exact He).
  destruct (Hg x Hx) as [zx Ezx]. split; [| exists zx; exact Ezx].
  apply zext_unique.
  - apply in_map_iff. exists x. split; [reflexivity | apply vs_elements_in, Hx].
  - intros y Hy. apply in_map_iff in Hy as [w [<- Hw]]. apply vs_elements_in in Hw.
    destruct (Hg w Hw) as [zw Ezw]. unfold zval. rewrite Ezx, Ezw.
    destruct mx.
    + apply (fval_mono p w x zw zx Ezw Ezx). intros G.
      apply (ValueSet.max_elt_spec2 He Hw). unfold ValueOT.lt, vlt. rewrite value_cmp_antisym, G. reflexivity.
    + apply (fval_mono p x w zx zw Ezx Ezw). intros G.
      apply (ValueSet.min_elt_spec2 He Hw). unfold ValueOT.lt, vlt. rewrite value_cmp_antisym, G. reflexivity.
Qed.

(** *** Recognising the folds *)

Definition a_unop_eq_dec : forall a b : unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition a_binop_eq_dec : forall a b : binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition a_expr_eq_dec : forall a b : expr, {a = b} + {a <> b}.
Proof.
  decide equality; first [apply value_eq_dec | apply ty_eq_dec | apply string_dec
                          | apply a_unop_eq_dec | apply a_binop_eq_dec].
Defined.

Definition expr_eqb (a b : expr) : bool := if a_expr_eq_dec a b then true else false.

Lemma expr_eqb_eq : forall a b, expr_eqb a b = true -> a = b.
Proof. intros a b. unfold expr_eqb. destruct (a_expr_eq_dec a b); congruence. Qed.

Definition recognize_fold (xs : string) (fe : expr) : option fkind :=
  match fe with
  | EFold (EVar l) (EConst (VInt i) _) x a b =>
      if String.eqb l xs && negb (String.eqb x a) then
        match b with
        | EBin OAdd (EVar a') (EConst (VInt c) _) => if String.eqb a' a then Some (FCount i c) else None
        | _ =>
            if expr_eqb b (EBin OAdd (EVar a) (fv_expr true x)) then Some (FSum i true)
            else if expr_eqb b (EBin OAdd (EVar a) (fv_expr false x)) then Some (FSum i false)
            else None
        end
      else None
  | ESnd (EFold (EVar l) (EPair (EConst (VBool false) _) (EConst (VInt _) _)) x a b) =>
      if String.eqb l xs && negb (String.eqb x a) then
        match b with
        | EPair (EConst (VBool true) bt) _ =>
            if expr_eqb b (mm_body false false x a bt) then Some (FMin false)
            else if expr_eqb b (mm_body false true x a bt) then Some (FMin true)
            else if expr_eqb b (mm_body true false x a bt) then Some (FMax false)
            else if expr_eqb b (mm_body true true x a bt) then Some (FMax true)
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Lemma recognize_fold_inv : forall xs fe fk, recognize_fold xs fe = Some fk ->
  (exists i c t1 t2 x a, fe = EFold (EVar xs) (EConst (VInt i) t1) x a (EBin OAdd (EVar a) (EConst (VInt c) t2)) /\
     x <> a /\ fk = FCount i c) \/
  (exists i t1 x a p, fe = EFold (EVar xs) (EConst (VInt i) t1) x a (EBin OAdd (EVar a) (fv_expr p x)) /\
     x <> a /\ fk = FSum i p) \/
  (exists mx p z0 t1 t2 bt x a,
     fe = ESnd (EFold (EVar xs) (EPair (EConst (VBool false) t1) (EConst (VInt z0) t2)) x a (mm_body mx p x a bt)) /\
     x <> a /\ fk = (if mx then FMax p else FMin p)).
Proof.
  intros xs fe fk H. unfold recognize_fold in H.
  repeat match type of H with
  | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
  end;
  repeat match goal with
  | E : (_ && _) = true |- _ => apply andb_true_iff in E as [? ?]
  | E : negb _ = true |- _ => apply negb_true_iff in E
  | E : String.eqb _ _ = true |- _ => apply String.eqb_eq in E; subst
  | E : String.eqb _ _ = false |- _ => apply String.eqb_neq in E
  | E : expr_eqb _ _ = true |- _ => apply expr_eqb_eq in E; rewrite E; clear E
  | E : Some _ = Some _ |- _ => injection E as <-
  end;
  first [ left; do 6 eexists; split; [reflexivity | split; [assumption | reflexivity]]
        | right; left; do 5 eexists; split; [reflexivity | split; [assumption | reflexivity]]
        | right; right; do 8 eexists; split; [reflexivity | split; [assumption | reflexivity]] ].
Qed.

Lemma eval_snd_fold : forall E l i x a b,
  eval E (ESnd (EFold l i x a b)) = match eval E (EFold l i x a b) with Some (VPair _ v) => Some v | _ => None end.
Proof. reflexivity. Qed.

(** A recognised fold over a group's sorted values is computed from its
    summaries. *)
Theorem fold_eval : forall xs fe fk E g, recognize_fold xs fe = Some fk -> g_wf (fk_proj fk) g ->
  (exists v, ValueSet.In v (g_set g)) ->
  lookup E xs = Some (list_to_value (ValueSet.elements (g_set g))) ->
  eval E fe = option_map VInt (fold_res fk g).
Proof.
  intros xs fe fk E g Hr W [v0 Hv0] Hl. pose proof W as [_ [Hn [Hb Hs]]].
  destruct (recognize_fold_inv xs fe fk Hr) as
    [[i [c [t1 [t2 [x [a [-> [N ->]]]]]]]] | [[i [t1 [x [a [p [-> [N ->]]]]]]] | [mx [p [z0 [t1 [t2 [bt [x [a [-> [N ->]]]]]]]]]]]].
  - rewrite eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_count by exact N.
    cbn [fold_res option_map]. rewrite Hn. reflexivity.
  - rewrite eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_sum by exact N. cbn [fk_proj] in Hb, Hs.
    cbn [fold_res]. rewrite <- Hb, <- Hs. destruct (Nat.eqb (g_bad g) 0); reflexivity.
  - rewrite eval_snd_fold, eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_mm by exact N.
    assert (Fk : fk_proj (if mx then FMax p else FMin p) = p) by (destruct mx; reflexivity). rewrite Fk in Hb.
    assert (Ne : ValueSet.elements (g_set g) <> []).
    { intros E0. apply vs_elements_in in Hv0. rewrite E0 in Hv0. destruct Hv0. }
    assert (Fr : fold_res (if mx then FMax p else FMin p) g =
                 if Nat.eqb (g_bad g) 0 then
                   match (if mx then ValueSet.max_elt (g_set g) else ValueSet.min_elt (g_set g)) with
                   | Some x0 => fval p x0 | None => None end
                 else None) by (destruct mx; reflexivity).
    rewrite Fr, <- Hb. destruct (Nat.eqb (g_bad g) 0) eqn:Hz; [| reflexivity].
    assert (Hg : forall v, ValueSet.In v (g_set g) -> exists z, fval p v = Some z).
    { intros v Hv. apply (all_good p (ValueSet.elements (g_set g))); [rewrite <- Hb; exact Hz | apply vs_elements_in, Hv]. }
    destruct (if mx then ValueSet.max_elt (g_set g) else ValueSet.min_elt (g_set g)) as [xm|] eqn:Em.
    + destruct (extreme_elt mx p (g_set g) xm Hg Em) as [Ez [zx Ezx]].
      destruct (ValueSet.elements (g_set g)) as [|e1 el] eqn:El; [contradiction |].
      cbn [option_map]. rewrite Ez. unfold zval. rewrite Ezx. reflexivity.
    + exfalso. assert (Emp : ValueSet.Empty (g_set g)) by (destruct mx; [apply ValueSet.max_elt_spec3 | apply ValueSet.min_elt_spec3]; exact Em).
      exact (Emp _ Hv0).
Qed.

(** ** The fold rule, from a store

    [h(gs.., fold(%xs ...)) :- A(gs.., %xs).], and for a [count()] or
    [sum(...)] with no group columns also [h(0) :- not A(_).]: their output
    on a database whose [A] facts are a store's ([render_a]) is read off the
    store's summaries ([render_f], [frule_iff], [zrule_iff]). *)

Definition split_last {A : Type} (l : list A) : option (list A * A) :=
  match rev l with x :: r => Some (rev r, x) | [] => None end.

Lemma split_last_spec : forall {A : Type} (l : list A) a x, split_last l = Some (a, x) -> l = a ++ [x].
Proof.
  intros A l a x H. unfold split_last in H. destruct (rev l) as [|y r] eqn:E; [discriminate |].
  injection H as <- <-. rewrite <- (rev_involutive l), E. reflexivity.
Qed.

Definition recog_frule (A : rel) (n : nat) (r : rule) : option (rel * fkind) :=
  match ragg r, body r with
  | None, [LPos x ps] =>
      if String.eqb x A then
        match pvars ps, split_last (head_args r) with
        | Some names, Some (hs, fe) =>
            match split_last names with
            | Some (gs, xs) =>
                if distinct names && Nat.eqb (length gs) n then
                  match evars hs with
                  | Some gs' =>
                      if list_eq_dec string_dec gs' gs then
                        match recognize_fold xs fe with Some fk => Some (head r, fk) | None => None end
                      else None
                  | None => None
                  end
                else None
            | None => None
            end
        | _, _ => None
        end
      else None
  | _, _ => None
  end.

Lemma recog_frule_spec : forall A n r h fk, recog_frule A n r = Some (h, fk) ->
  exists gs xs fe, ragg r = None /\ body r = [LPos A (map PVar (gs ++ [xs]))] /\
    head_args r = map EVar gs ++ [fe] /\ distinct (gs ++ [xs]) = true /\ length gs = n /\
    recognize_fold xs fe = Some fk /\ h = head r.
Proof.
  intros A n r h fk H. unfold recog_frule in H.
  destruct (ragg r) eqn:Ea; [discriminate |].
  destruct (body r) as [|[x ps | | | |] [|]] eqn:Eb; try discriminate.
  destruct (String.eqb x A) eqn:Ex; [| discriminate]. apply String.eqb_eq in Ex. subst x.
  destruct (pvars ps) as [names|] eqn:Ep; [| discriminate].
  destruct (split_last (head_args r)) as [[hs fe]|] eqn:Eh; [| discriminate].
  destruct (split_last names) as [[gs xs]|] eqn:En; [| discriminate].
  destruct (distinct names && Nat.eqb (length gs) n) eqn:Ed; [| discriminate].
  apply andb_true_iff in Ed as [Ed El]. apply Nat.eqb_eq in El.
  destruct (evars hs) as [gs'|] eqn:Ev; [| discriminate].
  destruct (list_eq_dec string_dec gs' gs) as [<- |]; [| discriminate].
  destruct (recognize_fold xs fe) as [fk'|] eqn:Ef; [| discriminate]. injection H as <- <-.
  apply split_last_spec in Eh. apply split_last_spec in En. subst names.
  exists gs', xs, fe. rewrite (pvars_map _ _ Ep). split; [reflexivity |]. split; [reflexivity |].
  split; [rewrite Eh, (evars_map _ _ Ev); reflexivity |]. auto.
Qed.

Lemma distinct_nodup : forall xs, distinct xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intros H; [constructor |]. cbn [distinct] in H.
  apply andb_true_iff in H as [Hn H]. constructor; [| apply IH, H].
  intros Hin. apply negb_true_iff in Hn. assert (existsb (String.eqb x) xs = true) by (apply existsb_exists; exists x; split; [exact Hin | apply String.eqb_refl]).
  congruence.
Qed.

Lemma mp_vars : forall names vs E0, NoDup names -> length names = length vs ->
  (forall x, In x names -> lookup E0 x = None) ->
  exists E, match_pats E0 (map PVar names) vs = Some E /\
    (forall x v, lookup E0 x = Some v -> lookup E x = Some v) /\ eval_exprs E (map EVar names) = Some vs.
Proof.
  induction names as [|x names IH]; intros vs E0 Nd Hl Hf.
  - destruct vs; [| discriminate]. exists E0. split; [reflexivity |]. split; [auto | reflexivity].
  - destruct vs as [|v vs]; [discriminate |]. cbn [length] in Hl. injection Hl as Hl.
    inversion Nd as [|x0 l0 Hx Nd0]; subst x0 l0.
    cbn [map match_pats]. rewrite (Hf x (or_introl eq_refl)).
    assert (Hf' : forall y, In y names -> lookup ((x, v) :: E0) y = None).
    { intros y Hy. cbn [lookup]. destruct (String.eqb y x) eqn:E; [apply String.eqb_eq in E; subst; contradiction |].
      apply Hf. right. exact Hy. }
    destruct (IH vs ((x, v) :: E0) Nd0 Hl Hf') as [E [Hm [Hext He]]].
    exists E. split; [exact Hm |]. split.
    + intros y w Hy. apply Hext. cbn [lookup]. destruct (String.eqb y x) eqn:Eyx; [| exact Hy].
      apply String.eqb_eq in Eyx. subst y. rewrite (Hf x (or_introl eq_refl)) in Hy. discriminate.
    + cbn [map eval_exprs eval]. rewrite He. rewrite (Hext x v); [reflexivity |]. cbn [lookup]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma eval_exprs_app : forall E es1 es2, eval_exprs E (es1 ++ es2) =
  match eval_exprs E es1, eval_exprs E es2 with Some a, Some b => Some (a ++ b) | _, _ => None end.
Proof.
  intros E es1 es2. induction es1 as [|e es1 IH]; cbn [app eval_exprs].
  - destruct (eval_exprs E es2); reflexivity.
  - rewrite IH. destruct (eval E e); [| reflexivity]. destruct (eval_exprs E es1); [| reflexivity].
    destruct (eval_exprs E es2); reflexivity.
Qed.

Definition render_f (h : rel) (fk : fkind) (G : gmap) : db :=
  flat_map (fun kg : value * grp =>
    match fold_res fk (snd kg) with Some z => [(h, elems (fst kg) ++ [VInt z])] | None => [] end) (VMap.elements G).

(** The [A] facts of [d] are those of the store [G]. *)
Definition a_facts (A : rel) (G : gmap) (d : db) : Prop :=
  forall g, In g d /\ fst g = A <-> In g (render_a A G).

Theorem frule_iff : forall A n r h fk G d, recog_frule A n r = Some (h, fk) -> gmap_wf (fk_proj fk) G ->
  (forall kv g, VMap.find kv G = Some g -> length (elems kv) = n) -> a_facts A G d ->
  forall f, In f (apply_rule d r) <-> In f (render_f h fk G).
Proof.
  intros A n r h fk G d Hr W Hlen Ha f.
  destruct (recog_frule_spec A n r h fk Hr) as [gs [xs [fe [Eag [Eb [Eh [Ed [El [Ef ->]]]]]]]]].
  rewrite (plain_rule_iff d r f Eag), Eb, Eh. cbn [eval_body]. unfold render_f. rewrite in_flat_map.
  assert (Nd : NoDup (gs ++ [xs])) by (apply distinct_nodup, Ed).
  (* the environment one store fact gives *)
  assert (Env : forall kv g, VMap.find kv G = Some g ->
    exists E, match_pats [] (map PVar (gs ++ [xs])) (elems kv ++ [list_to_value (ValueSet.elements (g_set g))]) = Some E /\
      eval_exprs E (map EVar gs) = Some (elems kv) /\ lookup E xs = Some (list_to_value (ValueSet.elements (g_set g)))).
  { intros kv g F. destruct (mp_vars (gs ++ [xs]) (elems kv ++ [list_to_value (ValueSet.elements (g_set g))]) [] Nd)
      as [E [Hm [_ He]]]; [rewrite !length_app, (Hlen kv g F), El; reflexivity | intros; reflexivity |].
    exists E. split; [exact Hm |]. rewrite map_app, eval_exprs_app in He.
    destruct (eval_exprs E (map EVar gs)) as [k1|] eqn:E1; [| discriminate].
    cbn [map eval_exprs eval] in He. destruct (lookup E xs) as [l1|] eqn:E2; [| discriminate].
    injection He as He. apply app_inj_tail in He as [-> ->]. split; reflexivity. }
  split.
  - intros [E [HE Hf]]. apply in_flat_map in HE as [g0 [Hg0 HE]].
    match type of HE with context [String.eqb ?a ?b] => destruct (String.eqb a b) eqn:Er end; [| destruct HE].
    apply String.eqb_eq in Er.
    destruct (match_pats [] (map PVar (gs ++ [xs])) (snd g0)) as [E1|] eqn:Em; [| destruct HE].
    destruct HE as [<- | []].
    assert (Hin : In g0 (render_a A G)) by (apply Ha; split; [exact Hg0 | exact Er]).
    unfold render_a in Hin. apply in_map_iff in Hin as [[kv g] [Eg Hkg]]. cbn [fst snd] in Eg.
    apply vmap_in_elements in Hkg. subst g0. cbn [snd] in Em.
    destruct (Env kv g Hkg) as [E2 [Hm2 [Hk2 Hx2]]]. rewrite Hm2 in Em. injection Em as <-.
    destruct (W kv g Hkg) as [Wg [Hne _]].
    exists (kv, g). split; [apply vmap_in_elements, Hkg |]. cbn [fst snd].
    rewrite eval_exprs_app, Hk2 in Hf. cbn [eval_exprs] in Hf. rewrite (fold_eval xs fe fk E2 g Ef Wg Hne Hx2) in Hf.
    destruct (fold_res fk g) as [z|]; cbn [option_map] in Hf; [| destruct Hf]. exact Hf.
  - intros [[kv g] [Hkg Hf]]. cbn [fst snd] in Hf. apply vmap_in_elements in Hkg.
    destruct (W kv g Hkg) as [Wg [Hne _]]. destruct (Env kv g Hkg) as [E2 [Hm2 [Hk2 Hx2]]].
    exists E2. split.
    + apply in_flat_map. exists (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))]). split.
      * refine (proj1 (proj2 (Ha (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))])) _)).
        unfold render_a. apply in_map_iff. exists (kv, g). split; [reflexivity |]. apply vmap_in_elements, Hkg.
      * assert (G0 : forall g0 : fact, g0 = (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))]) ->
          In E2 (if String.eqb (fst g0) A then
                   match match_pats [] (map PVar (gs ++ [xs])) (snd g0) with Some E' => [E'] | None => [] end
                 else [])).
        { intros g0 ->. cbn [fst snd]. rewrite String.eqb_refl, Hm2. left. reflexivity. }
        apply G0. reflexivity.
    + rewrite eval_exprs_app, Hk2. cbn [eval_exprs]. rewrite (fold_eval xs fe fk E2 g Ef Wg Hne Hx2).
      destruct (fold_res fk g) as [z|]; [| destruct Hf]. exact Hf.
Qed.

Definition recog_zero (A : rel) (r : rule) : option value :=
  match ragg r with
  | Some _ => None
  | None =>
      match body r with
      | [LNeg x [PWild]] =>
          match head_args r with
          | [EConst c _] => if String.eqb x A then Some c else None
          | _ => None
          end
      | _ => None
      end
  end.

Definition zero_out (h : rel) (c : value) (G : gmap) : db :=
  match VMap.elements G with [] => [(h, [c])] | _ => [] end.

Theorem zrule_iff : forall A r c G d, recog_zero A r = Some c ->
  (forall kv g, VMap.find kv G = Some g -> length (elems kv) = 0) -> a_facts A G d ->
  forall f, In f (apply_rule d r) <-> In f (zero_out (head r) c G).
Proof.
  intros A r c G d Hz Hlen Ha f. unfold recog_zero in Hz.
  destruct (ragg r) eqn:Eag; [discriminate |].
  destruct (body r) as [|l ls] eqn:Eb; [discriminate |].
  destruct l as [| x ps | | |]; try discriminate.
  destruct ps as [|p ps]; [discriminate |]. destruct p; try discriminate.
  destruct ps; [| discriminate]. destruct ls; [| discriminate].
  destruct (head_args r) as [|e es] eqn:Eh; [discriminate |].
  destruct e as [| c0 t | | | | | | | | | | | | |]; try discriminate. destruct es; [| discriminate].
  destruct (String.eqb x A) eqn:Ex; [| discriminate]. apply String.eqb_eq in Ex. subst x. injection Hz as <-.
  rewrite (plain_rule_iff d r f Eag), Eb, Eh. cbn [eval_body eval_exprs eval].
  assert (Hex : existsb (matches [] A [PWild]) d = negb (match VMap.elements G with [] => true | _ => false end)).
  { apply Bool.eq_iff_eq_true. rewrite existsb_exists. split.
    - intros [g0 [Hg0 Hm]]. unfold matches in Hm. apply andb_true_iff in Hm as [Hr Hm]. apply String.eqb_eq in Hr.
      assert (Hin : In g0 (render_a A G)) by (apply Ha; split; assumption).
      unfold render_a in Hin. destruct (VMap.elements G); [destruct Hin | reflexivity].
    - intros Hne. destruct (VMap.elements G) as [|[kv g] els] eqn:Els; [discriminate |].
      assert (Hkg : VMap.find kv G = Some g) by (apply vmap_in_elements; rewrite Els; left; reflexivity).
      exists (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))]). split.
      + refine (proj1 (proj2 (Ha (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))])) _)).
        unfold render_a. rewrite Els. left. reflexivity.
      + unfold matches. cbn [fst snd]. rewrite String.eqb_refl. cbn [andb].
        destruct (elems kv) as [|e0 l0] eqn:Ek; [reflexivity |].
        pose proof (Hlen kv g Hkg) as L. rewrite Ek in L. discriminate. }
  rewrite Hex. unfold zero_out. destruct (VMap.elements G); cbn [negb]; split.
  - intros [E [[<- | []] Hf]]. exact Hf.
  - intros Hf. exists []. split; [left; reflexivity | exact Hf].
  - intros [E [[] _]].
  - intros [].
Qed.

(** ** A tick's delta, applied to a store

    The state goes from [s] to [s'] with the facts [adds] added and [dels]
    removed. A fact of [P] may change its pair only if it came, left, or is
    matched by some negated atom at a changed fact ([crit]): those are
    the candidates. The facts of [P] the negated atoms' changes may touch
    are found through an index ([L], [AggTick]); every other fact keeps its
    pair ([unaffected]). *)

Definition negs (ls : list literal) : list (rel * list pat) :=
  flat_map (fun l => match l with LNeg r ps => [(r, ps)] | _ => [] end) ls.

Lemma in_negs : forall ls r ps, In (r, ps) (negs ls) <-> In (LNeg r ps) ls.
Proof.
  intros ls r ps. unfold negs. rewrite in_flat_map. split.
  - intros [l [Hl H]]. destruct l as [| r0 ps0 | | |]; try (destruct H; fail). destruct H as [E | []]. injection E as -> ->. exact Hl.
  - intros H. exists (LNeg r ps). split; [exact H | left; reflexivity].
Qed.

(** Bindings in the rest name no variable of the positive atom. *)
Definition lets_fresh (ps : list pat) (ls : list literal) : bool :=
  forallb (fun l => match l with LBind x _ => negb (existsb (String.eqb x) (pat_vars ps)) | _ => true end) ls.

Definition hits (Ef : env) (dl : db) (nn : rel * list pat) : bool :=
  existsb (fun g : fact => String.eqb (fst g) (fst nn) &&
             match match_pats Ef (snd nn) (snd g) with Some _ => true | None => false end) dl.

Definition crit (sh : ashape) (dl : db) (f : fact) : bool :=
  match match_pats [] (sh_pats sh) (snd f) with
  | Some Ef => existsb (hits Ef dl) (negs (sh_rest sh))
  | None => false
  end.

Definition fin (f : fact) (l : db) : bool := existsb (fact_eqb f) l.

Lemma fin_iff : forall f l, fin f l = true <-> In f l.
Proof.
  intros f l. unfold fin. rewrite existsb_exists. split.
  - intros [g [Hg E]]. unfold fact_eqb in E. destruct (fact_eq_dec f g); [subst; exact Hg | discriminate].
  - intros H. exists f. split; [exact H |]. unfold fact_eqb. destruct (fact_eq_dec f f); congruence.
Qed.

Definition rrows (r : rel) (l : db) : db := filter (fun f : fact => String.eqb (fst f) r) l.

Lemma rrows_in : forall r l f, In f (rrows r l) <-> In f l /\ fst f = r.
Proof. intros r l f. unfold rrows. rewrite filter_In, String.eqb_eq. reflexivity. Qed.

(** *** Matching against a larger environment *)

Lemma match_pats_weaken : forall ps vs E1 E2 E2',
  match_pats E2 ps vs = Some E2' -> (forall y v, lookup E1 y = Some v -> lookup E2 y = Some v) ->
  exists E1', match_pats E1 ps vs = Some E1' /\ (forall y v, lookup E1' y = Some v -> lookup E2' y = Some v).
Proof.
  induction ps as [|p ps IH]; intros vs E1 E2 E2' H Hx.
  - destruct vs; [| discriminate]. injection H as <-. exists E1. split; [reflexivity | exact Hx].
  - destruct vs as [|v vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn [match_pats] in H |- *.
    + destruct (lookup E2 x) as [v2|] eqn:L2.
      * destruct (value_eqb v2 v) eqn:Ev; [| discriminate]. apply value_eqb_eq in Ev. subst v2.
        destruct (lookup E1 x) as [v1|] eqn:L1.
        -- rewrite (Hx x v1 L1) in L2. injection L2 as ->. rewrite value_eqb_refl_local. exact (IH vs E1 E2 E2' H Hx).
        -- apply (IH vs ((x, v) :: E1) E2 E2' H). intros y w Hy. cbn [lookup] in Hy.
           destruct (String.eqb y x) eqn:Ey; [apply String.eqb_eq in Ey; subst y; injection Hy as <-; exact L2 | exact (Hx y w Hy)].
      * destruct (lookup E1 x) as [v1|] eqn:L1; [rewrite (Hx x v1 L1) in L2; discriminate |].
        apply (IH vs ((x, v) :: E1) ((x, v) :: E2) E2' H). intros y w Hy. cbn [lookup] in Hy |- *.
        destruct (String.eqb y x); [exact Hy | exact (Hx y w Hy)].
    + exact (IH vs E1 E2 E2' H Hx).
    + destruct (value_eqb c v); [exact (IH vs E1 E2 E2' H Hx) | discriminate].
Qed.

Lemma match_pats_dom : forall ps vs E0 E y v, match_pats E0 ps vs = Some E -> lookup E y = Some v ->
  lookup E0 y = Some v \/ In y (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros vs E0 E y v H Hy.
  - destruct vs; [| discriminate]. injection H as <-. left. exact Hy.
  - destruct vs as [|w vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn [match_pats pat_vars] in H |- *.
    + destruct (lookup E0 x) as [w0|].
      * destruct (value_eqb w0 w); [| discriminate]. destruct (IH vs E0 E y v H Hy) as [L | L]; [left; exact L | right; right; exact L].
      * destruct (IH vs ((x, w) :: E0) E y v H Hy) as [L | L]; [| right; right; exact L].
        cbn [lookup] in L. destruct (String.eqb y x) eqn:Ey; [apply String.eqb_eq in Ey; right; left; symmetry; exact Ey | left; exact L].
    + exact (IH vs E0 E y v H Hy).
    + destruct (value_eqb c w); [exact (IH vs E0 E y v H Hy) | discriminate].
Qed.

(** A fact no changed fact can reach through a negated atom keeps its pair. *)
Lemma rest_same : forall sh (s s' dl : db) Ef ls E,
  (forall g, ~ In g dl -> (In g s <-> In g s')) ->
  (forall y v, lookup Ef y = Some v -> In y (pat_vars (sh_pats sh))) ->
  (forall y v, lookup Ef y = Some v -> lookup E y = Some v) ->
  (forall r ps, In (LNeg r ps) ls -> In (r, ps) (negs (sh_rest sh))) ->
  lets_fresh (sh_pats sh) ls = true ->
  existsb (hits Ef dl) (negs (sh_rest sh)) = false ->
  rest_eval (db_oracle s) ls E = rest_eval (db_oracle s') ls E.
Proof.
  intros sh s s' dl Ef ls. induction ls as [|l ls IH]; intros E Hd Hdom Hx Hn Hf Hc; [reflexivity |].
  cbn [lets_fresh forallb] in Hf. apply andb_true_iff in Hf as [Hl Hf].
  assert (Hn' : forall r ps, In (LNeg r ps) ls -> In (r, ps) (negs (sh_rest sh))) by (intros; apply Hn; right; assumption).
  destruct l as [r ps | r ps | x e | e | x e]; cbn [rest_eval]; try reflexivity.
  - unfold db_oracle.
    assert (Hrp : In (r, ps) (negs (sh_rest sh))) by (apply Hn; left; reflexivity).
    assert (Hno : forall g, In g dl -> matches E r ps g = false).
    { intros g Hg. destruct (matches E r ps g) eqn:M; [| reflexivity]. exfalso.
      unfold matches in M. apply andb_true_iff in M as [Mr Mm].
      destruct (match_pats E ps (snd g)) as [E2|] eqn:Me; [| discriminate].
      destruct (match_pats_weaken ps (snd g) Ef E E2 Me Hx) as [E1 [Hm1 _]].
      assert (Hh : hits Ef dl (r, ps) = true).
      { unfold hits. apply existsb_exists. exists g. split; [exact Hg |]. cbn [fst snd]. rewrite Mr, Hm1. reflexivity. }
      assert (existsb (hits Ef dl) (negs (sh_rest sh)) = true) by (apply existsb_exists; exists (r, ps); split; assumption).
      congruence. }
    assert (Heq : existsb (matches E r ps) s = existsb (matches E r ps) s').
    { apply Bool.eq_iff_eq_true. rewrite !existsb_exists. split; intros [g [Hg Hm]]; exists g; split; try exact Hm.
      - destruct (in_dec fact_eq_dec g dl) as [Hi | Hi]; [rewrite (Hno g Hi) in Hm; discriminate | apply (Hd g Hi), Hg].
      - destruct (in_dec fact_eq_dec g dl) as [Hi | Hi]; [rewrite (Hno g Hi) in Hm; discriminate | apply (Hd g Hi), Hg]. }
    rewrite Heq. destruct (existsb (matches E r ps) s'); [reflexivity |]. apply IH; assumption.
  - destruct (eval E e) as [v|]; [| reflexivity]. apply IH; try assumption.
    intros y w Hy. cbn [lookup]. destruct (String.eqb y x) eqn:Ey; [| exact (Hx y w Hy)].
    apply String.eqb_eq in Ey. subst y. exfalso. apply negb_true_iff in Hl.
    assert (existsb (String.eqb x) (pat_vars (sh_pats sh)) = true) by
      (apply existsb_exists; exists x; split; [exact (Hdom x w Hy) | apply String.eqb_refl]).
    congruence.
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH; assumption | reflexivity].
Qed.

Lemma lets_fresh_tail : forall ps ls, lets_fresh ps ls = true -> forall l, In l ls -> lets_fresh ps [l] = true.
Proof.
  intros ps ls H l Hl. unfold lets_fresh in *. rewrite forallb_forall in H. cbn [forallb]. rewrite (H l Hl). reflexivity.
Qed.

Lemma unaffected : forall sh (s s' dl : db) f,
  (forall g, ~ In g dl -> (In g s <-> In g s')) ->
  lets_fresh (sh_pats sh) (sh_rest sh) = true -> crit sh dl f = false ->
  pair_at (db_oracle s) sh f = pair_at (db_oracle s') sh f.
Proof.
  intros sh s s' dl f Hd Hf Hc. unfold pair_at.
  destruct (String.eqb (fst f) (sh_rel sh)); [| reflexivity].
  unfold crit in Hc. destruct (match_pats [] (sh_pats sh) (snd f)) as [Ef|] eqn:Em; [| reflexivity].
  rewrite (rest_same sh s s' dl Ef (sh_rest sh) Ef Hd).
  - reflexivity.
  - intros y v Hy. destruct (match_pats_dom _ _ _ _ y v Em Hy) as [L | L]; [discriminate | exact L].
  - auto.
  - intros r ps H. apply in_negs, H.
  - exact Hf.
  - exact Hc.
Qed.

(** *** The candidates, and the patch *)

Definition cands_old (sh : ashape) (adds dels L : db) : db :=
  norm (rrows (sh_rel sh) dels ++ filter (fun f => crit sh (dels ++ adds) f && negb (fin f adds)) L).

Definition cands_new (sh : ashape) (adds dels L : db) : db :=
  norm (rrows (sh_rel sh) adds ++ filter (crit sh (dels ++ adds)) L).

Definition patch_db (o1 o2 : oracle) (sh : ashape) (proj : bool) (G : gmap) (adds dels L : db) : gmap :=
  gadd o2 sh proj (gsub o1 sh proj G (cands_old sh adds dels L)) (cands_new sh adds dels L).

Lemma ss_nodup : forall l, StronglySorted flt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros S; [constructor |]. inversion S as [|y l0 S0 F]; subst.
  constructor; [| apply IH, S0]. intros Hin. rewrite Forall_forall in F. exact (flt_irrefl x (F x Hin)).
Qed.

Lemma gstep_ext : forall o1 o2 sh proj add L G, (forall f, pair_at o1 sh f = pair_at o2 sh f) ->
  fold_left (agstep o1 sh proj add) L G = fold_left (agstep o2 sh proj add) L G.
Proof.
  intros o1 o2 sh proj add L. induction L as [|f L IH]; intros G H; [reflexivity |]. cbn [fold_left].
  replace (agstep o1 sh proj add G f) with (agstep o2 sh proj add G f) by (unfold agstep; rewrite (H f); reflexivity).
  apply IH, H.
Qed.

Lemma pair_at_oracle : forall o1 o2 sh f,
  (forall E r ps, In (r, ps) (negs (sh_rest sh)) -> o1 E r ps = o2 E r ps) ->
  pair_at o1 sh f = pair_at o2 sh f.
Proof.
  intros o1 o2 sh f H. unfold pair_at. destruct (String.eqb (fst f) (sh_rel sh)); [| reflexivity].
  destruct (match_pats [] (sh_pats sh) (snd f)) as [E0|]; [| reflexivity].
  rewrite (rest_eval_ext o1 o2 (sh_rest sh) E0); [reflexivity |]. intros E' r ps Hl. apply H, in_negs, Hl.
Qed.

Lemma filter_nodup : forall {A : Type} (p : A -> bool) l, NoDup l -> NoDup (filter p l).
Proof.
  intros A p l H. induction H as [|x l Hx _ IH]; cbn [filter]; [constructor |].
  destruct (p x); [constructor; [rewrite filter_In; intros [Hin _]; contradiction | exact IH] | exact IH].
Qed.

Theorem patch_db_ok : forall o1 o2 sh proj G s s' adds dels L,
  StronglySorted flt s -> StronglySorted flt s' ->
  adds = fresh s' s -> dels = fresh s s' ->
  lets_fresh (sh_pats sh) (sh_rest sh) = true ->
  (forall E r ps, In (r, ps) (negs (sh_rest sh)) -> o1 E r ps = db_oracle s E r ps) ->
  (forall E r ps, In (r, ps) (negs (sh_rest sh)) -> o2 E r ps = db_oracle s' E r ps) ->
  (forall f, In f L -> In f s' /\ fst f = sh_rel sh) ->
  (forall f, In f s' -> fst f = sh_rel sh -> crit sh (dels ++ adds) f = true -> In f L) ->
  gmap_wf proj G -> (forall k v, gcount_of G k v = ccount (db_oracle s) sh s k v) ->
  gmap_wf proj (patch_db o1 o2 sh proj G adds dels L) /\
  forall k v, gcount_of (patch_db o1 o2 sh proj G adds dels L) k v = ccount (db_oracle s') sh s' k v.
Proof.
  intros o1 o2 sh proj G s s' adds dels L Ss Ss' Ea Ed Hf H1 H2 Ls Lc W HG.
  assert (Ia : forall f, In f adds <-> In f s' /\ ~ In f s) by (intros f; subst adds; apply fresh_iff; assumption).
  assert (Id : forall f, In f dels <-> In f s /\ ~ In f s') by (intros f; subst dels; apply fresh_iff; assumption).
  set (P := sh_rel sh) in *. set (dl := dels ++ adds).
  set (Co := cands_old sh adds dels L). set (Cn := cands_new sh adds dels L).
  set (Ps := rrows P s). set (Ps' := rrows P s').
  set (U := filter (fun f => negb (fin f Co)) Ps).
  assert (ICo : forall f, In f Co <-> (In f dels /\ fst f = P) \/ (In f L /\ crit sh dl f = true /\ ~ In f adds)).
  { intros f. unfold Co, cands_old. rewrite (proj1 (norm_spec _)), in_app_iff, rrows_in, filter_In, andb_true_iff,
      negb_true_iff. fold dl. split.
    - intros [H | [H [Hc Hn]]]; [left; exact H | right; split; [exact H | split; [exact Hc |]]].
      intros Ha. apply fin_iff in Ha. congruence.
    - intros [H | [H [Hc Hn]]]; [left; exact H | right; split; [exact H | split; [exact Hc |]]].
      destruct (fin f adds) eqn:E; [apply fin_iff in E; contradiction | reflexivity]. }
  assert (ICn : forall f, In f Cn <-> (In f adds /\ fst f = P) \/ (In f L /\ crit sh dl f = true)).
  { intros f. unfold Cn, cands_new. rewrite (proj1 (norm_spec _)), in_app_iff, rrows_in, filter_In. fold dl. tauto. }
  assert (NCo : NoDup Co) by (apply ss_nodup, norm_spec).
  assert (NCn : NoDup Cn) by (apply ss_nodup, norm_spec).
  assert (NPs : NoDup Ps) by (apply filter_nodup, ss_nodup, Ss).
  assert (NPs' : NoDup Ps') by (apply filter_nodup, ss_nodup, Ss').
  assert (IU : forall f, In f U <-> In f Ps /\ ~ In f Co).
  { intros f. unfold U. rewrite filter_In, negb_true_iff. split.
    - intros [H E]. split; [exact H | intros C; apply fin_iff in C; congruence].
    - intros [H C]. split; [exact H |]. destruct (fin f Co) eqn:E; [apply fin_iff in E; contradiction | reflexivity]. }
  assert (NU : NoDup U) by (apply filter_nodup, NPs).
  (* a fact of the old relation that is not a candidate is in the new state, and not critical *)
  assert (Keep : forall f, In f U -> In f s' /\ crit sh dl f = false).
  { intros f Hu. apply IU in Hu as [Hp Hc]. unfold Ps in Hp. apply rrows_in in Hp as [Hs Hr].
    assert (Hs' : In f s') by (destruct (in_dec fact_eq_dec f s') as [H | H]; [exact H | exfalso; apply Hc, ICo; left; split; [apply Id; split; assumption | exact Hr]]).
    split; [exact Hs' |]. destruct (crit sh dl f) eqn:C; [| reflexivity]. exfalso. apply Hc, ICo. right.
    split; [apply Lc; assumption |]. split; [exact C |]. intros Ha. apply Ia in Ha as [_ N]. contradiction. }
  assert (P1 : Permutation Ps (Co ++ U)).
  { apply NoDup_Permutation; [exact NPs | apply NoDup_app; [exact NCo | exact NU |] |].
    - intros f H1' H2'. apply IU in H2' as [_ C]. contradiction.
    - intros f. rewrite in_app_iff, IU. split.
      + intros H. destruct (in_dec fact_eq_dec f Co); [left; assumption | right; split; assumption].
      + intros [H | [H _]]; [| exact H]. apply ICo in H as [[Hd Hr] | [Hl [_ Hn]]]; unfold Ps; apply rrows_in.
        * split; [apply Id, Hd | exact Hr].
        * destruct (Ls f Hl) as [Hs' Hr]. split; [| exact Hr].
          destruct (in_dec fact_eq_dec f s) as [Hs | Hs]; [exact Hs | exfalso; apply Hn, Ia; split; assumption]. }
  assert (P2 : Permutation Ps' (Cn ++ U)).
  { apply NoDup_Permutation; [exact NPs' | apply NoDup_app; [exact NCn | exact NU |] |].
    - intros f H1' H2'. pose proof (Keep f H2') as [_ Cf]. apply IU in H2' as [Hp Hc]. unfold Ps in Hp. apply rrows_in in Hp as [Hs Hr].
      apply ICn in H1' as [[Ha _] | [Hl Cr]].
      + apply Ia in Ha as [_ N]. contradiction.
      + congruence.
    - intros f. rewrite in_app_iff, IU, ICn. unfold Ps, Ps'. rewrite !rrows_in. split.
      + intros [Hs' Hr]. destruct (in_dec fact_eq_dec f s) as [Hs | Hs].
        * destruct (crit sh dl f) eqn:C.
          -- left. right. split; [apply Lc; assumption | first [exact C | reflexivity]].
          -- right. split; [split; assumption |]. intros Hc. apply ICo in Hc as [[Hd _] | [_ [Cr _]]].
             ++ apply Id in Hd as [_ N]. contradiction.
             ++ congruence.
        * left. left. split; [apply Ia; split; assumption | exact Hr].
      + intros [[[Ha Hr] | [Hl _]] | [[Hs Hr] Hc]].
        * split; [apply Ia, Ha | exact Hr].
        * apply Ls, Hl.
        * split; [| exact Hr]. destruct (in_dec fact_eq_dec f s') as [H | H]; [exact H |].
          exfalso. apply Hc, ICo. left. split; [apply Id; split; assumption | exact Hr]. }
  assert (HU : forall f, In f U -> pair_at (db_oracle s) sh f = pair_at (db_oracle s') sh f).
  { intros f Hu. destruct (Keep f Hu) as [_ C]. apply (unaffected sh s s' dl f); [| exact Hf | exact C].
    intros g Hg. split; intros H.
    - destruct (in_dec fact_eq_dec g s') as [H' | H']; [exact H' |]. exfalso. apply Hg. apply in_app_iff. left. apply Id. split; assumption.
    - destruct (in_dec fact_eq_dec g s) as [H' | H']; [exact H' |]. exfalso. apply Hg. apply in_app_iff. right. apply Ia. split; assumption. }
  assert (E1 : forall f, pair_at o1 sh f = pair_at (db_oracle s) sh f) by (intros f; apply pair_at_oracle, H1).
  assert (E2 : forall f, pair_at o2 sh f = pair_at (db_oracle s') sh f) by (intros f; apply pair_at_oracle, H2).
  assert (HG' : forall k v, gcount_of G k v = ccount (db_oracle s) sh Ps k v) by (intros k v; rewrite HG; apply ccount_rel).
  destruct (patch_groups_ok (db_oracle s) (db_oracle s') sh proj G Ps Ps' Co Cn U W HG' P1 P2 HU) as [W' H'].
  unfold patch_db. fold Co Cn. unfold gadd, gsub.
  rewrite (gstep_ext o1 (db_oracle s) sh proj false Co G E1), (gstep_ext o2 (db_oracle s') sh proj true Cn _ E2).
  fold (gsub (db_oracle s) sh proj G Co). fold (gadd (db_oracle s') sh proj (gsub (db_oracle s) sh proj G Co) Cn).
  split; [exact W' |]. intros k v. rewrite H'. symmetry. apply ccount_rel.
Qed.

(** ** Listing a store, reusing each unchanged group's fact

    [render_a] builds every group's list of values. A group remembers the
    fact it was last listed as ([g_fact]), forgotten whenever its values
    change ([ginc], [gdec]); [render_c] reuses it, so listing a store after
    a small change builds only the changed groups' lists, and the unchanged
    groups' facts are the very same values as before (the comparison with
    the previous tick's facts sees them as equal at once). *)

Definition afacts_ok (A : rel) (G : gmap) : Prop :=
  forall kv g f, VMap.find kv G = Some g -> g_fact g = Some f ->
    f = (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))]).

Definition render_c (A : rel) (G : gmap) : db :=
  map (fun kg : value * grp =>
         match g_fact (snd kg) with
         | Some f => f
         | None => (A, elems (fst kg) ++ [list_to_value (ValueSet.elements (g_set (snd kg)))])
         end) (VMap.elements G).

Lemma render_c_eq : forall A G, afacts_ok A G -> render_c A G = render_a A G.
Proof.
  intros A G H. unfold render_c, render_a. apply map_ext_in. intros [kv g] Hin. cbn [fst snd].
  apply vmap_in_elements in Hin. destruct (g_fact g) as [f|] eqn:E; [exact (H kv g f Hin E) | reflexivity].
Qed.

Lemma ginc_fact : forall proj g v,
  g_fact (ginc proj g v) = None \/ (g_fact (ginc proj g v) = g_fact g /\ g_set (ginc proj g v) = g_set g).
Proof. intros proj g v. unfold ginc. destruct (ValueSet.mem v (g_set g)); cbn; auto. Qed.

Lemma gdec_fact : forall proj g v,
  g_fact (gdec proj g v) = None \/ (g_fact (gdec proj g v) = g_fact g /\ g_set (gdec proj g v) = g_set g).
Proof.
  intros proj g v. unfold gdec. destruct (VMap.find v (g_more g)) as [[|[|c]]|]; cbn; auto.
  destruct (ValueSet.mem v (g_set g)); cbn; auto.
Qed.

Lemma afacts_empty : forall A, afacts_ok A (VMap.empty grp).
Proof. intros A kv g f H. rewrite VMapF.empty_o in H. discriminate. Qed.

Lemma minc_afacts : forall A proj G k v, afacts_ok A G -> afacts_ok A (minc proj G k v).
Proof.
  intros A proj G k v H kv g f F Ef. unfold minc in F. rewrite VMapF.add_o in F.
  destruct (VMap.E.eq_dec (list_to_value k) kv) as [E | N]; [| exact (H kv g f F Ef)].
  change (list_to_value k = kv) in E. subst kv. injection F as <-.
  destruct (ginc_fact proj (gfind G k) v) as [E0 | [E0 E1]]; rewrite E0 in Ef; [discriminate |].
  rewrite E1. unfold gfind in Ef |- *. destruct (VMap.find (list_to_value k) G) as [g0|] eqn:F0; [| discriminate].
  exact (H _ g0 f F0 Ef).
Qed.

Lemma mdec_afacts : forall A proj G k v, afacts_ok A G -> afacts_ok A (mdec proj G k v).
Proof.
  intros A proj G k v H kv g f F Ef. unfold mdec in F.
  destruct (VMap.find (list_to_value k) G) as [g0|] eqn:F0; [| exact (H kv g f F Ef)].
  destruct (ValueSet.is_empty (g_set (gdec proj g0 v))).
  - rewrite VMapF.remove_o in F. destruct (VMap.E.eq_dec (list_to_value k) kv); [discriminate | exact (H kv g f F Ef)].
  - rewrite VMapF.add_o in F. destruct (VMap.E.eq_dec (list_to_value k) kv) as [E | N]; [| exact (H kv g f F Ef)].
    change (list_to_value k = kv) in E. subst kv. injection F as <-.
    destruct (gdec_fact proj g0 v) as [E0 | [E0 E1]]; rewrite E0 in Ef; [discriminate |].
    rewrite E1. exact (H _ g0 f F0 Ef).
Qed.

Lemma gsteps_afacts : forall A o sh proj add L G, afacts_ok A G -> afacts_ok A (fold_left (agstep o sh proj add) L G).
Proof.
  intros A o sh proj add L. induction L as [|f L IH]; intros G H; [exact H |]. cbn [fold_left]. apply IH.
  unfold agstep. destruct (pair_at o sh f) as [[k v]|]; [| exact H].
  destruct add; [apply minc_afacts, H | apply mdec_afacts, H].
Qed.

Lemma patch_db_afacts : forall A o1 o2 sh proj G adds dels L, afacts_ok A G ->
  afacts_ok A (patch_db o1 o2 sh proj G adds dels L).
Proof. intros. unfold patch_db, gadd, gsub. apply gsteps_afacts, gsteps_afacts. assumption. Qed.

(** Every group's fact, listed now. *)
Definition gset_fact (g : grp) (f : fact) : grp := mk_grp (g_set g) (g_more g) (g_n g) (g_sum g) (g_bad g) (Some f).

Definition grefresh (A : rel) (G : gmap) : gmap :=
  VMap.mapi (fun kv g => match g_fact g with
                         | Some _ => g
                         | None => gset_fact g (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))])
                         end) G.

Lemma grefresh_find : forall A G kv, VMap.find kv (grefresh A G) =
  option_map (fun g => match g_fact g with
                       | Some _ => g
                       | None => gset_fact g (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g))])
                       end) (VMap.find kv G).
Proof.
  intros A G kv. unfold grefresh. apply VMapF.mapi_o. intros x y e E. change (x = y) in E. subst. reflexivity.
Qed.

Lemma grefresh_ok : forall A proj G, gmap_wf proj G -> afacts_ok A G ->
  gmap_wf proj (grefresh A G) /\ afacts_ok A (grefresh A G) /\
  forall k v, gcount_of (grefresh A G) k v = gcount_of G k v.
Proof.
  intros A proj G W H.
  assert (Same : forall kv g, VMap.find kv (grefresh A G) = Some g ->
            exists g0, VMap.find kv G = Some g0 /\ g_set g = g_set g0 /\ g_more g = g_more g0 /\
              g_n g = g_n g0 /\ g_sum g = g_sum g0 /\ g_bad g = g_bad g0 /\
              (g_fact g0 = None -> g_fact g = Some (A, elems kv ++ [list_to_value (ValueSet.elements (g_set g0))])) /\
              (forall f, g_fact g0 = Some f -> g_fact g = Some f)).
  { intros kv g F. rewrite grefresh_find in F. destruct (VMap.find kv G) as [g0|] eqn:F0; [| discriminate].
    cbn [option_map] in F. injection F as <-. exists g0. split; [reflexivity |].
    destruct (g_fact g0) as [f0|] eqn:Ef; cbn; repeat split; try reflexivity; intros; congruence. }
  split; [| split].
  - intros kv g F. destruct (Same kv g F) as [g0 [F0 [E1 [E2 [E3 [E4 [E5 _]]]]]]].
    destruct (W kv g0 F0) as [Wg [Hv Ek]]. split; [| split; [rewrite E1; exact Hv | exact Ek]].
    destruct Wg as [Wm [Wn [Wb Ws]]]. unfold g_wf. rewrite E1, E2, E3, E4, E5. exact (conj Wm (conj Wn (conj Wb Ws))).
  - intros kv g f F Ef. destruct (Same kv g F) as [g0 [F0 [E1 [_ [_ [_ [_ [Hnone Hsome]]]]]]]].
    rewrite E1. destruct (g_fact g0) as [f0|] eqn:E0.
    + rewrite (Hsome f0 eq_refl) in Ef. injection Ef as <-. exact (H kv g0 f0 F0 E0).
    + rewrite (Hnone eq_refl) in Ef. injection Ef as <-. reflexivity.
  - intros k v. unfold gcount_of, gfind. rewrite grefresh_find.
    destruct (VMap.find (list_to_value k) G) as [g0|]; [| reflexivity]. cbn [option_map].
    destruct (g_fact g0); reflexivity.
Qed.
