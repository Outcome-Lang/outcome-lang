(** * Aggregate stores for gend: the semantics (step 4 of the compiled
    incremental maintenance design, docs/archive/research/wasm_backend.md)

    [Elab.expand_aggregates] writes [h(gs.., count())] (and [sum], [min],
    [max]) as a collect stratum [A(gs.., collect(t)) :- P(ps), rest.] and a
    fold stratum [h(gs.., fold xs ...) :- A(gs.., xs).] (with, for a
    [count()] or [sum(...)] of no group columns, [h(0) :- not A(_).]). When
    [P] and the relations [rest] negates are state relations, [h]'s facts
    are a function of the state alone ([hfacts]).

    [strip1 a p] is [p] without those two strata. Its tick, given [h]'s
    facts among its inputs, is [p]'s tick ([tick_strip1]): the strata
    before the fold stratum do not read [h], no stratum but the fold
    stratum reads [A], and the fold stratum computes exactly [hfacts]. So a
    generator that keeps [h]'s facts in a carried table and passes them in
    as inputs (GirDeltaAgg) needs no code for either stratum. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof AggMaint GirSkip.
Import ListNotations.

(** ** An aggregate kept in a store *)

(** The collect rule and the fold stratum; the rest is read off them. *)
Record sagg := mk_sagg {
  sa_rA : rule;              (* the collect rule; its head is [A] *)
  sa_hs : list rule          (* the fold stratum *)
}.

Definition sa_A (a : sagg) : rel := head (sa_rA a).

(** The fold stratum: the fold rule, and for a count or sum of no group
    columns the zero rule ([AggTick.recog_fstratum]). *)
Definition recog_fst (A : rel) (n : nat) (rs : list rule) : option (rel * fkind * option value) :=
  match rs with
  | [rF] => match recog_frule A n rF with Some (h, fk) => Some (h, fk, None) | None => None end
  | [rF; rZ] =>
      match recog_frule A n rF, recog_zero A rZ with
      | Some (h, fk), Some c => if String.eqb (head rZ) h && Nat.eqb n 0 then Some (h, fk, Some c) else None
      | _, _ => None
      end
  | _ => None
  end.

Definition dummy_sh : ashape := mk_ashape EmptyString [] [] [] (EVar EmptyString).
Definition sa_sh (a : sagg) : ashape := match shape_of (sa_rA a) with Some sh => sh | None => dummy_sh end.
(** The number of group columns. *)
Definition sa_nk (a : sagg) : nat := length (head_args (sa_rA a)).
Definition sa_rec (a : sagg) : option (rel * fkind * option value) := recog_fst (sa_A a) (sa_nk a) (sa_hs a).
Definition sa_h (a : sagg) : rel := match sa_rec a with Some (h, _, _) => h | None => EmptyString end.
Definition sa_fk (a : sagg) : fkind := match sa_rec a with Some (_, fk, _) => fk | None => FCount 0 0 end.
Definition sa_zero (a : sagg) : option value := match sa_rec a with Some (_, _, z) => z | None => None end.
(** The relations the collect rule reads. *)
Definition sa_src (a : sagg) : list rel := body_rels (body (sa_rA a)).

Definition defines (X : list rel) (rs : list rule) : bool := existsb (fun r => mem (head r) X) rs.
Definition reads (x : rel) (rs : list rule) : bool := existsb (fun r => mem x (body_rels (body r))) rs.

(** *** Equality of rules *)

Definition pat_eq_dec : forall a b : pat, {a = b} + {a <> b}.
Proof. decide equality; first [apply value_eq_dec | apply string_dec]. Defined.

Definition lit_eq_dec : forall a b : literal, {a = b} + {a <> b}.
Proof. decide equality; first [apply a_expr_eq_dec | apply string_dec | apply (list_eq_dec pat_eq_dec)]. Defined.

Definition when_eq_dec : forall a b : when, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition rule_eq_dec : forall a b : rule, {a = b} + {a <> b}.
Proof.
  intros [h1 a1 w1 b1 g1] [h2 a2 w2 b2 g2].
  destruct (string_dec h1 h2); [| right; congruence].
  destruct (list_eq_dec a_expr_eq_dec a1 a2); [| right; congruence].
  destruct (when_eq_dec w1 w2); [| right; congruence].
  destruct (list_eq_dec lit_eq_dec b1 b2); [| right; congruence].
  destruct g1 as [x1|], g2 as [x2|]; [| right; congruence | right; congruence | left; congruence].
  destruct (a_expr_eq_dec x1 x2); [left; congruence | right; congruence].
Defined.

Definition rules_eqb (a b : list rule) : bool := if list_eq_dec rule_eq_dec a b then true else false.

Lemma rules_eqb_eq : forall a b, rules_eqb a b = true -> a = b.
Proof. intros a b. unfold rules_eqb. destruct (list_eq_dec rule_eq_dec a b); congruence. Qed.

(** *** The strata around it

    Phase 0: before the collect stratum; 1: between it and the fold
    stratum; 2: after. No stratum defines a relation the collect rule reads;
    none but the fold stratum reads [A]; none before the fold stratum reads
    [h]. *)
Fixpoint sa_scan (a : sagg) (ph : nat) (ss : list (list rule)) : bool :=
  match ss with
  | [] => Nat.eqb ph 2
  | rs :: ss' =>
      negb (defines (sa_src a) rs) &&
      if defines [sa_A a; sa_h a] rs then
        match ph with
        | 0 => rules_eqb rs [sa_rA a] && sa_scan a 1 ss'
        | 1 => rules_eqb rs (sa_hs a) && sa_scan a 2 ss'
        | _ => false
        end
      else negb (reads (sa_A a) rs) && (Nat.eqb ph 2 || negb (reads (sa_h a) rs)) && sa_scan a ph ss'
  end.

Definition derived_in (D : list reldecl) (x : rel) : bool :=
  match find_decl D x with Some dcl => match rrole dcl with Derived => true | _ => false end | None => false end.

(** What [tick_strip1] needs. *)
Definition sa_static1 (p : prog) (a : sagg) : bool :=
  sa_scan a 0 (strata p) && negb (String.eqb (sa_A a) (sa_h a)) &&
  derived_in (decls p) (sa_A a) && derived_in (decls p) (sa_h a) &&
  negb (reads (sa_A a) (next_rules p)) &&
  negb (mem (sa_A a) (sa_src a)) &&
  forallb (fun r => String.eqb (head r) (sa_h a) && forallb (fun x => String.eqb x (sa_A a)) (body_rels (body r))) (sa_hs a) &&
  match sa_hs a with [] => false | _ => true end.

(** ** Without the two strata *)

Definition keep_s (a : sagg) (rs : list rule) : bool := negb (defines [sa_A a; sa_h a] rs).

Definition strip1 (a : sagg) (p : prog) : prog := mkProg (decls p) (filter (keep_s a) (strata p)) (next_rules p).

(** [A]'s facts and [h]'s, from the state. *)
Definition afacts (a : sagg) (s : db) : db := norm (rule_out s (sa_rA a)).
Definition hfacts (a : sagg) (s : db) : db := norm (flat_map (rule_out (afacts a s)) (sa_hs a)).

Definition facts_on (x : rel) (d e : db) : Prop := forall vs, In (x, vs) d <-> In (x, vs) e.
Definition none_of (x : rel) (d : db) : Prop := forall vs, ~ In (x, vs) d.

(** ** The run, stratum by stratum *)

Definition sinv (a : sagg) (s : db) (ph : nat) (d d' : db) : Prop :=
  StronglySorted flt d /\ StronglySorted flt d' /\
  same_on (fun x => x <> sa_A a /\ x <> sa_h a) d d' /\
  facts_on (sa_h a) d' (hfacts a s) /\ none_of (sa_A a) d' /\
  same_on (fun x => In x (sa_src a)) d s /\
  (if Nat.eqb ph 0 then none_of (sa_A a) d else facts_on (sa_A a) d (afacts a s)) /\
  (if Nat.ltb ph 2 then none_of (sa_h a) d else facts_on (sa_h a) d (hfacts a s)).

Lemma defines_in : forall X rs x, In x (heads rs) -> In x X -> defines X rs = true.
Proof.
  intros X rs x Hx HX. unfold heads in Hx. apply in_map_iff in Hx as [r [<- Hr]].
  apply existsb_exists. exists r. split; [exact Hr | apply mem_iff, HX].
Qed.

Lemma defines_false : forall X rs x, defines X rs = false -> In x X -> ~ In x (heads rs).
Proof. intros X rs x H HX Hx. rewrite (defines_in X rs x Hx HX) in H. discriminate. Qed.

Lemma reads_false : forall x rs r, reads x rs = false -> In r rs -> ~ In x (body_rels (body r)).
Proof.
  intros x rs r H Hr Hx. assert (reads x rs = true) by (apply existsb_exists; exists r; split; [exact Hr | apply mem_iff, Hx]).
  congruence.
Qed.

(** One round of a stratum that reads none of its heads. *)
Lemma saturate_once : forall fuel rs d, 0 < fuel -> reads_own rs = false ->
  saturate fuel rs d = Some (fst (apply_all d rs d)).
Proof.
  intros fuel rs d Hf Hr. rewrite saturate_eq. destruct fuel as [|n]; [lia |]. cbn [saturate_ref].
  destruct (apply_all d rs d) as [d' ch]. rewrite Hr. reflexivity.
Qed.

Lemma reads_own_false : forall rs, (forall r x, In r rs -> In x (body_rels (body r)) -> ~ In x (heads rs)) -> reads_own rs = false.
Proof.
  intros rs H. unfold reads_own. apply not_true_iff_false. intros E.
  apply existsb_exists in E as [r [Hr E]]. apply existsb_exists in E as [l [Hl E]].
  destruct l as [x ps | x ps | | |]; try discriminate; apply mem_iff in E;
    apply (H r x Hr); [eapply body_rels_lit; left; exact Hl | | eapply body_rels_lit; right; exact Hl |]; exact E.
Qed.

Lemma apply_all_once : forall d rs f, StronglySorted flt d ->
  In f (fst (apply_all d rs d)) <-> In f d \/ In f (flat_map (apply_rule d) rs).
Proof. intros d rs f Sd. exact (proj1 (apply_all_spec d rs d) f). Qed.

Lemma head_in_heads : forall d rs f, In f (flat_map (apply_rule d) rs) -> In (fst f) (heads rs).
Proof.
  intros d rs f H. apply in_flat_map in H as [r [Hr Hf]]. rewrite (apply_rule_head _ _ _ Hf). apply in_heads, Hr.
Qed.

Lemma rule_out_same : forall d1 d2 r, same_on (rule_rels r) d1 d2 ->
  forall f, In f (rule_out d1 r) <-> In f (rule_out d2 r).
Proof. intros d1 d2 r H f. rewrite !rule_out_iff. apply apply_rule_same, H. Qed.

Lemma run_strip1 : forall fuel a s ss ph d d' D', 0 < fuel ->
  sa_A a <> sa_h a -> ~ In (sa_A a) (sa_src a) -> (sa_hs a <> []) ->
  (forall r, In r (sa_hs a) -> head r = sa_h a /\ forall x, In x (body_rels (body r)) -> x = sa_A a) ->
  sa_scan a ph ss = true -> sinv a s ph d d' ->
  run_strata fuel (filter (keep_s a) ss) d' = Some D' ->
  exists D, run_strata fuel ss d = Some D /\ sinv a s 2 D D'.
Proof.
  intros fuel a s ss. induction ss as [|rs ss IH]; intros ph d d' D' Hfu Nah NAsrc Hne Hhs Hsc Hi Hr.
  - cbn [sa_scan] in Hsc. apply PeanoNat.Nat.eqb_eq in Hsc. subst ph.
    cbn [filter run_strata] in Hr. injection Hr as <-. exists d. split; [reflexivity | exact Hi].
  - cbn [sa_scan] in Hsc. apply andb_true_iff in Hsc as [Hsrc Hsc]. apply negb_true_iff in Hsrc.
    destruct Hi as [Sd [Sd' [Hsm [Hhd' [HAd' [Hsr [HA Hh]]]]]]].
    unfold keep_s in Hr. cbn [filter] in Hr.
    destruct (defines [sa_A a; sa_h a] rs) eqn:Edef; cbn [negb] in Hr.
    + destruct ph as [|[|ph]]; [| | discriminate]; cbn [Nat.eqb Nat.ltb Nat.leb] in HA, Hh.
      * (* the collect stratum *)
        apply andb_true_iff in Hsc as [Hrs Hsc]. apply rules_eqb_eq in Hrs. subst rs.
        set (rA := sa_rA a) in *.
        assert (Ro : reads_own [rA] = false).
        { apply reads_own_false. intros r x [<- | []] Hx Hh'. cbn [heads map] in Hh'. destruct Hh' as [Hh' | []].
          apply NAsrc. unfold sa_src, sa_A. fold rA. rewrite Hh'. exact Hx. }
        set (d1 := fst (apply_all d [rA] d)).
        assert (Id1 : forall f, In f d1 <-> In f d \/ In f (apply_rule d rA)).
        { intros f. unfold d1. rewrite (apply_all_once d [rA] f Sd). cbn [flat_map]. rewrite app_nil_r. tauto. }
        assert (Sd1 : StronglySorted flt d1) by exact (proj1 (proj2 (proj2 (apply_all_spec d [rA] d))) Sd).
        assert (HAo : forall f, In f (apply_rule d rA) -> fst f = sa_A a) by (intros f Hf; exact (apply_rule_head _ _ _ Hf)).
        assert (Hi1 : sinv a s 1 d1 d').
        { split; [exact Sd1 |]. split; [exact Sd' |].
          split.
          { intros x vs [Hx1 Hx2]. rewrite Id1, <- (Hsm x vs (conj Hx1 Hx2)). split; [| tauto].
            intros [H | H]; [exact H | apply HAo in H; cbn in H; congruence]. }
          split; [exact Hhd' |]. split; [exact HAd' |].
          split.
          { intros x vs Hx. rewrite Id1, <- (Hsr x vs Hx). split; [| tauto].
            intros [H | H]; [exact H | apply HAo in H; cbn in H; subst x; contradiction]. }
          split.
          { cbn [Nat.eqb]. intros vs. rewrite Id1. unfold afacts. fold rA. rewrite (proj1 (norm_spec _)).
            rewrite (rule_out_same s d rA), rule_out_iff.
            - split; [intros [H | H]; [exfalso; exact (HA vs H) | exact H] | intros H; right; exact H].
            - intros x vs' Hx. symmetry. apply Hsr. exact Hx. }
          { cbn [Nat.ltb Nat.leb]. intros vs Hin. apply Id1 in Hin as [H | H]; [exact (Hh vs H) |].
            apply HAo in H. cbn in H. congruence. } }
        destruct (IH 1 d1 d' D' Hfu Nah NAsrc Hne Hhs Hsc Hi1 Hr) as [D [HD Hinv]].
        exists D. split; [| exact Hinv]. cbn [run_strata]. rewrite (saturate_once fuel [rA] d Hfu Ro). exact HD.
      * (* the fold stratum *)
        apply andb_true_iff in Hsc as [Hrs Hsc]. apply rules_eqb_eq in Hrs. subst rs.
        set (hs := sa_hs a) in *.
        assert (Ro : reads_own hs = false).
        { apply reads_own_false. intros r x Hr0 Hx Hh'. destruct (Hhs r Hr0) as [_ Hb]. rewrite (Hb x Hx) in Hh'.
          unfold heads in Hh'. apply in_map_iff in Hh' as [r' [Er' Hr']]. destruct (Hhs r' Hr') as [E _]. congruence. }
        set (d1 := fst (apply_all d hs d)).
        assert (Id1 : forall f, In f d1 <-> In f d \/ In f (flat_map (apply_rule d) hs)).
        { intros f. unfold d1. exact (apply_all_once d hs f Sd). }
        assert (Sd1 : StronglySorted flt d1) by exact (proj1 (proj2 (proj2 (apply_all_spec d hs d))) Sd).
        assert (Hho : forall f, In f (flat_map (apply_rule d) hs) -> fst f = sa_h a).
        { intros f Hf. apply in_flat_map in Hf as [r [Hr0 Hf]]. rewrite (apply_rule_head _ _ _ Hf). exact (proj1 (Hhs r Hr0)). }
        assert (Hi2 : sinv a s 2 d1 d').
        { split; [exact Sd1 |]. split; [exact Sd' |].
          split.
          { intros x vs [Hx1 Hx2]. rewrite Id1, <- (Hsm x vs (conj Hx1 Hx2)). split; [| tauto].
            intros [H | H]; [exact H | apply Hho in H; cbn in H; congruence]. }
          split; [exact Hhd' |]. split; [exact HAd' |].
          split.
          { intros x vs Hx. rewrite Id1, <- (Hsr x vs Hx). split; [| tauto].
            intros [H | H]; [exact H | exfalso].
            exact (defines_false _ _ x Hsrc Hx (head_in_heads _ _ _ H)). }
          split.
          { cbn [Nat.eqb]. intros vs. rewrite Id1. split.
            - intros [H | H]; [exact (proj1 (HA vs) H) | apply Hho in H; cbn in H; congruence].
            - intros H. left. exact (proj2 (HA vs) H). }
          { cbn [Nat.ltb Nat.leb]. intros vs. rewrite Id1. unfold hfacts. rewrite (proj1 (norm_spec _)), !in_flat_map.
            assert (Hd : forall r, In r hs -> forall f, In f (apply_rule d r) <-> In f (rule_out (afacts a s) r)).
            { intros r Hr0 f. rewrite rule_out_iff. apply apply_rule_same. intros x vs' Hx. destruct (Hhs r Hr0) as [_ Hb].
              rewrite (Hb x Hx). exact (HA vs'). }
            split.
            - intros [H | [r [Hr0 H]]]; [exfalso; exact (Hh vs H) |]. exists r. split; [exact Hr0 | apply Hd; assumption].
            - intros [r [Hr0 H]]. right. exists r. split; [exact Hr0 | apply Hd; assumption]. } }
        destruct (IH 2 d1 d' D' Hfu Nah NAsrc Hne Hhs Hsc Hi2 Hr) as [D [HD Hinv]].
        exists D. split; [| exact Hinv]. cbn [run_strata]. rewrite (saturate_once fuel hs d Hfu Ro). exact HD.
    + (* another stratum: both runs *)
      cbn [run_strata] in Hr |- *.
      destruct (saturate fuel rs d') as [d1'|] eqn:Hs'; [| discriminate].
      apply andb_true_iff in Hsc as [Hsc1 Hsc]. apply andb_true_iff in Hsc1 as [HnA Hnh]. apply negb_true_iff in HnA.
      assert (Hfr : same_on (rs_rels rs) d d').
      { intros x vs Hx. unfold rs_rels in Hx. apply in_app_iff in Hx as [Hx | Hx].
        - apply in_flat_map in Hx as [r [Hr0 Hx]].
          assert (NA : x <> sa_A a) by (intros ->; exact (reads_false _ _ _ HnA Hr0 Hx)).
          destruct (String.string_dec x (sa_h a)) as [-> | Nh].
          + destruct (Nat.eqb ph 2) eqn:E2.
            * apply PeanoNat.Nat.eqb_eq in E2. subst ph. cbn [Nat.ltb Nat.leb] in Hh. rewrite (Hh vs), (Hhd' vs). tauto.
            * cbn [orb] in Hnh. apply negb_true_iff in Hnh. exfalso. exact (reads_false _ _ _ Hnh Hr0 Hx).
          + exact (Hsm x vs (conj NA Nh)).
        - apply Hsm. split; intros ->; [apply (defines_false _ _ _ Edef (or_introl eq_refl) Hx)
                                      | apply (defines_false _ _ _ Edef (or_intror (or_introl eq_refl)) Hx)]. }
      pose proof (saturate_ref_frame fuel rs d d' Sd Sd' Hfr) as Fr. rewrite <- !saturate_eq in Fr. rewrite Hs' in Fr.
      destruct (saturate fuel rs d) as [d1|] eqn:Hs; [| destruct Fr].
      assert (Sd1 : StronglySorted flt d1) by exact (saturate_sorted' _ _ _ _ Sd Hs).
      assert (Sd1' : StronglySorted flt d1') by exact (saturate_sorted' _ _ _ _ Sd' Hs').
      assert (Oth : forall x, ~ In x (heads rs) -> same_on (fun y => y = x) d d1 /\ same_on (fun y => y = x) d' d1').
      { intros x Hx. split; [exact (saturate_other _ _ _ _ Hs x Hx) | exact (saturate_other _ _ _ _ Hs' x Hx)]. }
      assert (NhA : ~ In (sa_A a) (heads rs)) by exact (defines_false _ _ _ Edef (or_introl eq_refl)).
      assert (Nhh : ~ In (sa_h a) (heads rs)) by exact (defines_false _ _ _ Edef (or_intror (or_introl eq_refl))).
      destruct (Oth _ NhA) as [OA OA']. destruct (Oth _ Nhh) as [Oh Oh'].
      assert (Hi1 : sinv a s ph d1 d1').
      { split; [exact Sd1 |]. split; [exact Sd1' |].
        split.
        { intros x vs Hx. destruct (in_dec String.string_dec x (heads rs)) as [Hin | Hin].
          - apply Fr. unfold rs_rels. apply in_app_iff. right. exact Hin.
          - destruct (Oth x Hin) as [O1 O2]. rewrite <- (O1 x vs eq_refl), <- (O2 x vs eq_refl). apply Hsm, Hx. }
        split; [intros vs; rewrite <- (Oh' _ vs eq_refl); apply Hhd' |].
        split; [intros vs H; rewrite <- (OA' _ vs eq_refl) in H; exact (HAd' vs H) |].
        split.
        { intros x vs Hx. assert (Nx : ~ In x (heads rs)) by exact (defines_false _ _ _ Hsrc Hx).
          rewrite <- (proj1 (Oth x Nx) x vs eq_refl). apply Hsr, Hx. }
        split.
        { destruct (Nat.eqb ph 0); intros vs; rewrite <- (OA _ vs eq_refl); [apply HA | apply HA]. }
        { destruct (Nat.ltb ph 2); intros vs; rewrite <- (Oh _ vs eq_refl); [apply Hh | apply Hh]. } }
      destruct (IH ph d1 d1' D' Hfu Nah NAsrc Hne Hhs Hsc Hi1 Hr) as [D [HD Hinv]].
      exists D. split; [exact HD | exact Hinv].
Qed.

(** ** The tick *)

Lemma in_add : forall x fs d, In x (add_facts fs d) <-> In x fs \/ In x d.
Proof.
  intros x fs d. split; [apply in_add_facts |]. intros [H | H]; [apply add_facts_in, H | apply add_facts_keep, H].
Qed.

Lemma tick_inputs_ext : forall fuel p s i1 i2, (forall f, In f i1 <-> In f i2) -> tick fuel p s i1 = tick fuel p s i2.
Proof.
  intros fuel p s i1 i2 H. rewrite !tick_eq. unfold add_facts.
  replace (norm i1) with (norm i2); [reflexivity |].
  apply fsorted_unique; [apply norm_spec | apply norm_spec |]. intros f. rewrite !(proj1 (norm_spec _)). symmetry. apply H.
Qed.

Lemma hfacts_rel : forall a s f, (forall r, In r (sa_hs a) -> head r = sa_h a) -> In f (hfacts a s) -> fst f = sa_h a.
Proof.
  intros a s f H Hf. unfold hfacts in Hf. rewrite (proj1 (norm_spec _)) in Hf. apply in_flat_map in Hf as [r [Hr Hf]].
  rewrite rule_out_iff in Hf. rewrite (apply_rule_head _ _ _ Hf). apply H, Hr.
Qed.

Lemma derived_not_output : forall D x vs, derived_in D x = true -> has_role D Output (x, vs) = false.
Proof.
  intros D x vs H. unfold derived_in in H. unfold has_role. cbn [fst].
  destruct (find_decl D x) as [dcl|]; [| reflexivity]. destruct (rrole dcl); try discriminate. reflexivity.
Qed.

Lemma static1_parts : forall p a, sa_static1 p a = true ->
  sa_scan a 0 (strata p) = true /\ sa_A a <> sa_h a /\ derived_in (decls p) (sa_A a) = true /\
  derived_in (decls p) (sa_h a) = true /\ reads (sa_A a) (next_rules p) = false /\ ~ In (sa_A a) (sa_src a) /\
  (forall r, In r (sa_hs a) -> head r = sa_h a /\ forall x, In x (body_rels (body r)) -> x = sa_A a) /\ sa_hs a <> [].
Proof.
  intros p a H. unfold sa_static1 in H.
  apply andb_true_iff in H as [H H8]. apply andb_true_iff in H as [H H7]. apply andb_true_iff in H as [H H6].
  apply andb_true_iff in H as [H H5]. apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3].
  apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H2, H5, H6.
  split; [exact H1 |]. split; [intros E; rewrite E, String.eqb_refl in H2; discriminate |].
  split; [exact H3 |]. split; [exact H4 |]. split; [exact H5 |].
  split; [intros Hin; apply mem_iff in Hin; congruence |].
  split.
  - intros r Hr. rewrite forallb_forall in H7. specialize (H7 r Hr). apply andb_true_iff in H7 as [E1 E2].
    split; [apply String.eqb_eq, E1 |]. intros x Hx. rewrite forallb_forall in E2. apply String.eqb_eq, E2, Hx.
  - intros E. rewrite E in H8. discriminate.
Qed.

Theorem tick_strip1 : forall fuel p a s inputs s' outs,
  sa_static1 p a = true -> 0 < fuel -> StronglySorted flt s ->
  (forall f, In f s -> fst f <> sa_A a /\ fst f <> sa_h a) ->
  (forall f, In f inputs -> fst f <> sa_A a /\ fst f <> sa_h a /\ ~ In (fst f) (sa_src a)) ->
  tick fuel (strip1 a p) s (inputs ++ hfacts a s) = Some (s', outs) ->
  tick fuel p s inputs = Some (s', outs).
Proof.
  intros fuel p a s inputs s' outs Hst Hfu Ss Hs Hin Ht.
  destruct (static1_parts p a Hst) as [Hsc [Nah [DA [Dh [NrA [NAsrc [Hhs Hne]]]]]]].
  rewrite tick_eq in Ht |- *. cbn [strip1 strata decls next_rules] in Ht.
  set (d0 := add_facts inputs s) in *. set (d0' := add_facts (inputs ++ hfacts a s) s) in *.
  destruct (run_strata fuel (filter (keep_s a) (strata p)) d0') as [D'|] eqn:HD'; [| discriminate].
  injection Ht as <- <-.
  assert (Hrel : forall f, In f (hfacts a s) -> fst f = sa_h a) by (intros f; apply hfacts_rel; intros r Hr; exact (proj1 (Hhs r Hr))).
  assert (I0 : sinv a s 0 d0 d0').
  { split; [apply add_facts_sorted, Ss |]. split; [apply add_facts_sorted, Ss |].
    split.
    { intros x vs [Hx1 Hx2]. unfold d0, d0'. rewrite !in_add, in_app_iff. split; [tauto |].
      intros [[H | H] | H]; [left; exact H | apply Hrel in H; cbn in H; congruence | right; exact H]. }
    split.
    { intros vs. unfold d0'. rewrite in_add, in_app_iff. split; [| intros H; left; right; exact H].
      intros [[H | H] | H]; [exfalso; exact (proj1 (proj2 (Hin _ H)) eq_refl) | exact H | exfalso; exact (proj2 (Hs _ H) eq_refl)]. }
    split.
    { intros vs H. unfold d0' in H. rewrite in_add, in_app_iff in H.
      destruct H as [[H | H] | H]; [exact (proj1 (Hin _ H) eq_refl) | apply Hrel in H; cbn in H; congruence | exact (proj1 (Hs _ H) eq_refl)]. }
    split.
    { intros x vs Hx. unfold d0. rewrite in_add. split; [| tauto].
      intros [H | H]; [exfalso; exact (proj2 (proj2 (Hin _ H)) Hx) | exact H]. }
    split.
    { cbn [Nat.eqb]. intros vs H. unfold d0 in H. rewrite in_add in H.
      destruct H as [H | H]; [exact (proj1 (Hin _ H) eq_refl) | exact (proj1 (Hs _ H) eq_refl)]. }
    { cbn [Nat.ltb Nat.leb]. intros vs H. unfold d0 in H. rewrite in_add in H.
      destruct H as [H | H]; [exact (proj1 (proj2 (Hin _ H)) eq_refl) | exact (proj2 (Hs _ H) eq_refl)]. } }
  destruct (run_strip1 fuel a s (strata p) 0 d0 d0' D' Hfu Nah NAsrc Hne Hhs Hsc I0 HD') as [D [HD Hi]].
  rewrite HD. destruct Hi as [SD [SD' [Hsm [Hhd' [HAd' [_ [HA Hh]]]]]]]. cbn [Nat.eqb Nat.ltb Nat.leb] in HA, Hh.
  assert (Same : same_on (fun x => x <> sa_A a) D D').
  { intros x vs Hx. destruct (String.string_dec x (sa_h a)) as [-> | Nh]; [rewrite (Hh vs), (Hhd' vs); tauto |].
    apply Hsm. split; assumption. }
  cbv zeta. f_equal. f_equal.
  - apply fsorted_unique.
    + apply (proj1 (proj2 (proj2 (apply_all_spec _ _ _)))). constructor.
    + apply (proj1 (proj2 (proj2 (apply_all_spec _ _ _)))). constructor.
    + intros f. rewrite !(proj1 (apply_all_spec _ _ _)), !in_flat_map. cbn [In].
      assert (E : forall r, In r (next_rules p) -> forall f, In f (apply_rule D r) <-> In f (apply_rule D' r)).
      { intros r Hr f0. apply apply_rule_same. intros x vs Hx. apply Same. intros ->.
        exact (reads_false _ _ _ NrA Hr Hx). }
      split; intros [[] | [r [Hr Hf]]]; right; exists r; split; try exact Hr; apply (E r Hr); exact Hf.
  - unfold outputs. rewrite !filter_rel_eq1. apply fsorted_unique; [apply GirProof.ss_filter, SD | apply GirProof.ss_filter, SD' |].
    intros [x vs]. rewrite !filter_In. cbn [fst].
    destruct (String.string_dec x (sa_A a)) as [-> | NA].
    + rewrite (derived_not_output _ _ [] DA). split; intros [_ E]; discriminate.
    + rewrite (Same x vs NA). tauto.
Qed.

(** ** Several aggregates *)

Fixpoint strip (l : list sagg) (p : prog) : prog :=
  match l with [] => p | a :: l' => strip1 a (strip l' p) end.

Definition hfacts_all (l : list sagg) (s : db) : db := flat_map (fun a => hfacts a s) l.

(** Each aggregate is checked on the program without the ones after it;
    no fold head of those is a relation it reads or defines. *)
Fixpoint saggs_ok (p : prog) (l : list sagg) : bool :=
  match l with
  | [] => true
  | a :: l' => sa_static1 (strip l' p) a &&
               forallb (fun b => negb (mem (sa_h b) (sa_A a :: sa_h a :: sa_src a))) l' && saggs_ok p l'
  end.

Lemma strip_decls : forall l p, decls (strip l p) = decls p.
Proof. induction l as [|a l IH]; intros p; [reflexivity | cbn [strip strip1 decls]; apply IH]. Qed.

Lemma strip_next : forall l p, next_rules (strip l p) = next_rules p.
Proof. induction l as [|a l IH]; intros p; [reflexivity | cbn [strip strip1 next_rules]; apply IH]. Qed.

Lemma saggs_heads : forall p l b, saggs_ok p l = true -> In b l -> forall r, In r (sa_hs b) -> head r = sa_h b.
Proof.
  intros p l. induction l as [|c l IHl]; intros b Hl Hbl; [destruct Hbl |].
  cbn [saggs_ok] in Hl. apply andb_true_iff in Hl as [Hl Hl']. apply andb_true_iff in Hl as [Hc _].
  destruct Hbl as [<- | Hbl]; [| exact (IHl b Hl' Hbl)].
  intros r Hr. destruct (static1_parts _ _ Hc) as [_ [_ [_ [_ [_ [_ [H _]]]]]]]. exact (proj1 (H r Hr)).
Qed.

Theorem tick_strip : forall l fuel p s inputs s' outs,
  saggs_ok p l = true -> 0 < fuel -> StronglySorted flt s ->
  (forall f a, In f s -> In a l -> fst f <> sa_A a /\ fst f <> sa_h a) ->
  (forall f a, In f inputs -> In a l -> fst f <> sa_A a /\ fst f <> sa_h a /\ ~ In (fst f) (sa_src a)) ->
  tick fuel (strip l p) s (inputs ++ hfacts_all l s) = Some (s', outs) ->
  tick fuel p s inputs = Some (s', outs).
Proof.
  induction l as [|a l IH]; intros fuel p s inputs s' outs Hok Hfu Ss Hs Hin Ht.
  - cbn [strip hfacts_all flat_map] in Ht. rewrite app_nil_r in Ht. exact Ht.
  - pose proof Hok as Hok0. cbn [saggs_ok] in Hok. apply andb_true_iff in Hok as [Hok Hl]. apply andb_true_iff in Hok as [Ha Hb].
    rewrite forallb_forall in Hb.
    apply (IH fuel p s inputs s' outs Hl Hfu Ss); [intros f b Hf Hbl; exact (Hs f b Hf (or_intror Hbl)) | intros f b Hf Hbl; exact (Hin f b Hf (or_intror Hbl)) |].
    apply (tick_strip1 fuel (strip l p) a s (inputs ++ hfacts_all l s) s' outs Ha Hfu Ss).
    + intros f Hf. exact (Hs f a Hf (or_introl eq_refl)).
    + intros f Hf. apply in_app_iff in Hf as [Hf | Hf]; [exact (Hin f a Hf (or_introl eq_refl)) |].
      unfold hfacts_all in Hf. apply in_flat_map in Hf as [b [Hbl Hf]].
      rewrite (hfacts_rel b s f (saggs_heads p (a :: l) b Hok0 (or_intror Hbl)) Hf). specialize (Hb b Hbl). apply negb_true_iff in Hb.
      cbn [mem existsb] in Hb. apply orb_false_iff in Hb as [B1 Hb]. apply orb_false_iff in Hb as [B2 B3].
      split; [intros E; rewrite E, String.eqb_refl in B1; discriminate |].
      split; [intros E; rewrite E, String.eqb_refl in B2; discriminate |].
      intros Hi. assert (Hm : mem (sa_h b) (sa_src a) = true) by (apply mem_iff, Hi). unfold mem in Hm. congruence.
    + rewrite <- Ht. apply tick_inputs_ext. intros f. cbn [hfacts_all flat_map]. fold (hfacts_all l s). rewrite !in_app_iff. tauto.
Qed.

(** ** The collect rule's pairs, fact by fact

    Each fact of [P] gives at most one (group, value) pair
    ([AggMaint.pair_at]). When every pattern of the positive atom is a
    variable or a constant and every variable is a part of the collected
    tuple ([inj_ok], which [Elab.expand_aggregates]' tuples of all body
    variables satisfy), two facts never give the same value ([pair_inj]),
    so a group's values are as many as the facts that give them. *)

Fixpoint ecov (e : expr) : list string :=
  match e with EVar x => [x] | EPair a b => ecov a ++ ecov b | _ => [] end.

Lemma ecov_det : forall e E1 E2 w z, eval E1 e = Some w -> eval E2 e = Some w -> In z (ecov e) -> lookup E1 z = lookup E2 z.
Proof.
  induction e; intros E1 E2 w z H1 H2 Hx; cbn [ecov] in Hx; try solve [destruct Hx].
  - destruct Hx as [<- | []]. cbn [eval] in H1, H2. congruence.
  - cbn [eval] in H1, H2.
    destruct (eval E1 e1) as [a1|] eqn:A1; [| discriminate]. destruct (eval E1 e2) as [b1|] eqn:B1; [| discriminate].
    destruct (eval E2 e1) as [a2|] eqn:A2; [| discriminate]. destruct (eval E2 e2) as [b2|] eqn:B2; [| discriminate].
    injection H1 as <-. injection H2 as E1' E2'. subst a2 b2.
    apply in_app_iff in Hx as [Hx | Hx]; [exact (IHe1 E1 E2 a1 z A1 A2 Hx) | exact (IHe2 E1 E2 b1 z B1 B2 Hx)].
Qed.

Definition pat_ok (p : pat) : bool := match p with PWild => false | _ => true end.

Definition inj_ok (sh : ashape) : bool :=
  forallb pat_ok (sh_pats sh) &&
  forallb (fun x => existsb (String.eqb x) (ecov (sh_val sh))) (pat_vars (sh_pats sh)) &&
  lets_fresh (sh_pats sh) (sh_rest sh).

Definition pval (E : env) (p : pat) : option value :=
  match p with PVar x => lookup E x | PConst c => Some c | PWild => None end.

Lemma match_pats_keep : forall ps vs E E' y v, match_pats E ps vs = Some E' -> lookup E y = Some v -> lookup E' y = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' y v H Hy.
  - destruct vs; [| discriminate]. injection H as <-. exact Hy.
  - destruct vs as [|w vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn [match_pats] in H.
    + destruct (lookup E x) as [w0|] eqn:L.
      * destruct (value_eqb w0 w); [exact (IH vs E E' y v H Hy) | discriminate].
      * apply (IH vs ((x, w) :: E) E' y v H). cbn [lookup].
        destruct (String.eqb y x) eqn:Ey; [| exact Hy]. apply String.eqb_eq in Ey. subst y.
        rewrite L in Hy. discriminate.
    + exact (IH vs E E' y v H Hy).
    + destruct (value_eqb c w); [exact (IH vs E E' y v H Hy) | discriminate].
Qed.

Lemma match_vals : forall ps vs E0 E, forallb pat_ok ps = true -> match_pats E0 ps vs = Some E ->
  map (pval E) ps = map Some vs.
Proof.
  induction ps as [|p ps IH]; intros vs E0 E Hok H.
  - destruct vs; [reflexivity | discriminate].
  - destruct vs as [|w vs]; [destruct p; discriminate |]. cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hp Hok].
    destruct p as [x | | c]; cbn [match_pats] in H; [| discriminate |].
    + cbn [map pval]. destruct (lookup E0 x) as [w0|] eqn:L.
      * destruct (value_eqb w0 w) eqn:Ew; [| discriminate]. apply value_eqb_eq in Ew. subst w0.
        rewrite (match_pats_keep ps vs E0 E x w H L). f_equal. exact (IH vs E0 E Hok H).
      * assert (L' : lookup ((x, w) :: E0) x = Some w) by (cbn [lookup]; rewrite String.eqb_refl; reflexivity).
        rewrite (match_pats_keep ps vs _ E x w H L'). f_equal. exact (IH vs _ E Hok H).
    + destruct (value_eqb c w) eqn:Ew; [| discriminate]. apply value_eqb_eq in Ew. subst c.
      cbn [map pval]. f_equal. exact (IH vs E0 E Hok H).
Qed.

Lemma rest_keep : forall o ls E0 E ps x, rest_eval o ls E0 = Some E -> lets_fresh ps ls = true -> In x (pat_vars ps) ->
  lookup E x = lookup E0 x.
Proof.
  intros o ls. induction ls as [|l ls IH]; intros E0 E ps x H Hf Hx; cbn [rest_eval] in H.
  - injection H as <-. reflexivity.
  - unfold lets_fresh in Hf. cbn [forallb] in Hf. apply andb_true_iff in Hf as [Hl Hf]. fold (lets_fresh ps ls) in Hf.
    destruct l as [r ps' | r ps' | y e | e | y e]; try discriminate.
    + destruct (o E0 r ps'); [discriminate | exact (IH E0 E ps x H Hf Hx)].
    + destruct (eval E0 e) as [v|]; [| discriminate]. rewrite (IH _ E ps x H Hf Hx). cbn [lookup].
      destruct (String.eqb x y) eqn:Exy; [| reflexivity]. apply String.eqb_eq in Exy. subst y.
      apply negb_true_iff in Hl. assert (existsb (String.eqb x) (pat_vars ps) = true) by (apply existsb_exists; exists x; split; [exact Hx | apply String.eqb_refl]).
      congruence.
    + destruct (eval E0 e) as [[]|]; try discriminate. destruct b; [exact (IH E0 E ps x H Hf Hx) | discriminate].
Qed.

Lemma map_some_inj : forall {A} (a b : list A), map Some a = map Some b -> a = b.
Proof.
  intros A a. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity |].
  injection H as -> E. f_equal. apply IH, E.
Qed.

Theorem pair_inj : forall o1 o2 sh f1 f2 k1 k2 v, inj_ok sh = true ->
  pair_at o1 sh f1 = Some (k1, v) -> pair_at o2 sh f2 = Some (k2, v) -> f1 = f2.
Proof.
  intros o1 o2 sh f1 f2 k1 k2 v Hok H1 H2. unfold inj_ok in Hok.
  apply andb_true_iff in Hok as [Hok Hlf]. apply andb_true_iff in Hok as [Hpo Hcov].
  apply pair_at_some in H1 as [R1 [E01 [E1 [M1 [Re1 [_ V1]]]]]].
  apply pair_at_some in H2 as [R2 [E02 [E2 [M2 [Re2 [_ V2]]]]]].
  destruct f1 as [r1 a1], f2 as [r2 a2]. cbn [fst snd] in *. subst r1 r2. f_equal.
  apply map_some_inj. rewrite <- (match_vals _ _ _ _ Hpo M1), <- (match_vals _ _ _ _ Hpo M2).
  apply map_ext_in. intros p Hp. destruct p as [x | | c]; [| reflexivity | reflexivity]. cbn [pval].
  assert (Hx : In x (pat_vars (sh_pats sh))).
  { clear -Hp. induction (sh_pats sh) as [|q qs IH]; [destruct Hp |]. destruct Hp as [-> | Hp]; [left; reflexivity |].
    destruct q; cbn [pat_vars]; [right |  |]; apply IH, Hp. }
  rewrite <- (rest_keep _ _ _ _ _ x Re1 Hlf Hx), <- (rest_keep _ _ _ _ _ x Re2 Hlf Hx).
  rewrite forallb_forall in Hcov. specialize (Hcov x Hx). apply existsb_exists in Hcov as [y [Hy Ey]].
  apply String.eqb_eq in Ey. subst y. exact (ecov_det _ _ _ _ x V1 V2 Hy).
Qed.

(** *** Pairs of a list of facts, counted by group *)

Definition prs (o : oracle) (sh : ashape) (L : list fact) : list (list value * value) :=
  flat_map (fun f => opt_list (pair_at o sh f)) L.

Lemma in_prs : forall o sh L kv, In kv (prs o sh L) <-> exists f, In f L /\ pair_at o sh f = Some kv.
Proof.
  intros o sh L kv. unfold prs. rewrite in_flat_map. split.
  - intros [f [Hf H]]. exists f. split; [exact Hf |]. destruct (pair_at o sh f); [destruct H as [<- | []]; reflexivity | destruct H].
  - intros [f [Hf H]]. exists f. split; [exact Hf |]. rewrite H. left. reflexivity.
Qed.

Lemma prs_app : forall o sh L1 L2, prs o sh (L1 ++ L2) = prs o sh L1 ++ prs o sh L2.
Proof. intros. unfold prs. apply flat_map_app. Qed.

Lemma prs_perm : forall o sh L1 L2, Permutation L1 L2 -> Permutation (prs o sh L1) (prs o sh L2).
Proof. intros o sh L1 L2 H. unfold prs. apply Permutation_flat_map, H. Qed.

Lemma prs_ext : forall o1 o2 sh L, (forall f, In f L -> pair_at o1 sh f = pair_at o2 sh f) -> prs o1 sh L = prs o2 sh L.
Proof. intros o1 o2 sh L H. unfold prs. apply flat_map_ext_in. intros f Hf. rewrite (H f Hf). reflexivity. Qed.

Lemma prs_vals_nodup : forall o sh L, inj_ok sh = true -> NoDup L -> NoDup (map snd (prs o sh L)).
Proof.
  intros o sh L Hok N. induction N as [|f L Hf N IH]; [constructor |].
  cbn [prs flat_map]. fold (prs o sh L). destruct (pair_at o sh f) as [[k v]|] eqn:E; [| exact IH].
  cbn [opt_list app map]. constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin as [[k' v'] [Ev Hin]]. cbn [snd] in Ev. subst v'.
  apply in_prs in Hin as [f' [Hf' E']]. apply Hf. rewrite (pair_inj o o sh f f' k k' v Hok E E'). exact Hf'.
Qed.

Definition kin (k : list value) (kv : list value * value) : bool := vals_eqb (fst kv) k.
Definition cnt (k : list value) (L : list (list value * value)) : nat := length (filter (kin k) L).
Definition smz (zv : value -> Z) (k : list value) (L : list (list value * value)) : Z :=
  sumz (map (fun kv => zv (snd kv)) (filter (kin k) L)).

Lemma cnt_app : forall k L1 L2, cnt k (L1 ++ L2) = cnt k L1 + cnt k L2.
Proof. intros. unfold cnt. rewrite filter_app, length_app. reflexivity. Qed.

Lemma smz_app : forall zv k L1 L2, smz zv k (L1 ++ L2) = (smz zv k L1 + smz zv k L2)%Z.
Proof.
  intros. unfold smz. rewrite filter_app, map_app. unfold sumz. rewrite fold_right_app.
  generalize (map (fun kv => zv (snd kv)) (filter (kin k) L2)). intros l2.
  induction (map (fun kv => zv (snd kv)) (filter (kin k) L1)) as [|x l IH]; cbn [fold_right]; [lia |]. rewrite IH. lia.
Qed.

Lemma cnt_perm : forall k L1 L2, Permutation L1 L2 -> cnt k L1 = cnt k L2.
Proof. intros k L1 L2 H. unfold cnt. apply Permutation_length, filter_perm, H. Qed.

Lemma smz_perm : forall zv k L1 L2, Permutation L1 L2 -> smz zv k L1 = smz zv k L2.
Proof. intros zv k L1 L2 H. unfold smz. apply sumz_perm, Permutation_map, filter_perm, H. Qed.

Lemma cnt_pos : forall k L, 0 < cnt k L <-> exists v, In (k, v) L.
Proof.
  intros k L. unfold cnt. split.
  - intros H. destruct (filter (kin k) L) as [|[k' v] l] eqn:E; [cbn in H; lia |].
    assert (Hin : In (k', v) (filter (kin k) L)) by (rewrite E; left; reflexivity).
    apply filter_In in Hin as [Hin Hk]. unfold kin in Hk. cbn [fst] in Hk. apply vals_eqb_iff in Hk. subst k'.
    exists v. exact Hin.
  - intros [v Hv]. assert (Hin : In (k, v) (filter (kin k) L)) by (apply filter_In; split; [exact Hv | apply vals_eqb_iff; reflexivity]).
    destruct (filter (kin k) L); [destruct Hin | cbn; lia].
Qed.

Lemma smz_zero : forall zv k L, cnt k L = 0 -> smz zv k L = 0%Z.
Proof.
  intros zv k L H. unfold cnt in H. unfold smz. apply length_zero_iff_nil in H. rewrite H. reflexivity.
Qed.

(** ** A change of the state, fact by fact

    [Co]: the facts of [P] that left, and those a negated atom reaches at a
    changed fact ([AggMaint.crit]); [Cn]: the facts of [P] that came, and
    the reached ones that stayed. Every other fact of [P] keeps its pair. *)


(** [X]: facts of [P] in [s], every one a negated atom may reach at a
    changed fact among them (more is allowed). *)
Theorem prs_patch : forall sh s s' adds dels X Co Cn,
  StronglySorted flt s -> StronglySorted flt s' -> adds = fresh s' s -> dels = fresh s s' ->
  lets_fresh (sh_pats sh) (sh_rest sh) = true ->
  NoDup Co -> NoDup Cn ->
  (forall f, In f X -> In f s /\ fst f = sh_rel sh) ->
  (forall f, In f s -> fst f = sh_rel sh -> crit sh (dels ++ adds) f = true -> In f X) ->
  (forall f, In f Co <-> fst f = sh_rel sh /\ (In f dels \/ In f X)) ->
  (forall f, In f Cn <-> fst f = sh_rel sh /\ (In f adds \/ (In f X /\ ~ In f dels))) ->
  exists U, Permutation (prs (db_oracle s) sh s) (prs (db_oracle s) sh Co ++ prs (db_oracle s) sh U) /\
            Permutation (prs (db_oracle s') sh s') (prs (db_oracle s') sh Cn ++ prs (db_oracle s) sh U).
Proof.
  intros sh s s' adds dels X Co Cn Ss Ss' Ea Ed Hlf NCo NCn HXs HXc ICo ICn.
  assert (Ia : forall f, In f adds <-> In f s' /\ ~ In f s) by (intros f; subst adds; apply fresh_iff; assumption).
  assert (Id : forall f, In f dels <-> In f s /\ ~ In f s') by (intros f; subst dels; apply fresh_iff; assumption).
  set (dl := dels ++ adds) in *. set (P := sh_rel sh) in *.
  set (Ps := rrows P s). set (Ps' := rrows P s').
  set (U := filter (fun f => negb (fin f Co)) Ps).
  assert (Rel : forall o L, prs o sh L = prs o sh (rrows P L)).
  { intros o L. unfold prs, rrows. induction L as [|f L IH]; [reflexivity |]. cbn [flat_map filter].
    destruct (String.eqb (fst f) P) eqn:E; cbn [flat_map]; rewrite IH; [reflexivity |].
    destruct (pair_at o sh f) as [kv|] eqn:Ep; [| reflexivity].
    exfalso. destruct kv as [k v]. apply pair_at_rel in Ep. fold P in Ep. rewrite Ep, String.eqb_refl in E. discriminate. }
  assert (NPs : NoDup Ps) by (apply filter_nodup, ss_nodup, Ss).
  assert (NPs' : NoDup Ps') by (apply filter_nodup, ss_nodup, Ss').
  assert (IU : forall f, In f U <-> In f Ps /\ ~ In f Co).
  { intros f. unfold U. rewrite filter_In, negb_true_iff. split.
    - intros [H E]. split; [exact H | intros C; apply fin_iff in C; congruence].
    - intros [H C]. split; [exact H |]. destruct (fin f Co) eqn:E; [apply fin_iff in E; contradiction | reflexivity]. }
  assert (NU : NoDup U) by (apply filter_nodup, NPs).
  assert (Keep : forall f, In f U -> In f s' /\ crit sh dl f = false).
  { intros f Hu. apply IU in Hu as [Hp Hc]. unfold Ps in Hp. apply rrows_in in Hp as [Hs Hr].
    assert (Hs' : In f s').
    { destruct (in_dec fact_eq_dec f s') as [H | H]; [exact H |]. exfalso. apply Hc, ICo. split; [exact Hr |].
      left. apply Id. split; assumption. }
    split; [exact Hs' |]. destruct (crit sh dl f) eqn:C; [| reflexivity]. exfalso. apply Hc, ICo.
    split; [exact Hr |]. right. exact (HXc f Hs Hr C). }
  exists U. split.
  - rewrite (Rel _ s). fold Ps. rewrite <- prs_app. apply prs_perm.
    apply NoDup_Permutation; [exact NPs | apply NoDup_app; [exact NCo | exact NU |] |].
    + intros f H1 H2. apply IU in H2 as [_ C]. contradiction.
    + intros f. rewrite in_app_iff, IU. split.
      * intros H. destruct (in_dec fact_eq_dec f Co); [left; assumption | right; split; assumption].
      * intros [H | [H _]]; [| exact H]. apply ICo in H as [Hr [Hd | Hx]]; unfold Ps; apply rrows_in.
        -- split; [apply Id, Hd | exact Hr].
        -- exact (HXs f Hx).
  - rewrite (Rel _ s'). fold Ps'.
    rewrite (prs_ext (db_oracle s) (db_oracle s') sh U).
    2: { intros f Hu. destruct (Keep f Hu) as [_ C]. apply (unaffected sh s s' dl f); [| exact Hlf | exact C].
         intros g Hg. split; intros H.
         - destruct (in_dec fact_eq_dec g s') as [H' | H']; [exact H' |]. exfalso. apply Hg. apply in_app_iff. left. apply Id. split; assumption.
         - destruct (in_dec fact_eq_dec g s) as [H' | H']; [exact H' |]. exfalso. apply Hg. apply in_app_iff. right. apply Ia. split; assumption. }
    rewrite <- prs_app. apply prs_perm.
    apply NoDup_Permutation; [exact NPs' | apply NoDup_app; [exact NCn | exact NU |] |].
    + intros f H1 H2. apply IU in H2 as [Hp Hc]. unfold Ps in Hp. apply rrows_in in Hp as [Hs Hr].
      apply ICn in H1 as [_ [Ha | [Hx _]]].
      * apply Ia in Ha as [_ N]. contradiction.
      * apply Hc, ICo. split; [exact Hr | right; exact Hx].
    + intros f. rewrite in_app_iff, IU, ICn. unfold Ps, Ps'. rewrite !rrows_in. split.
      * intros [Hs' Hr]. destruct (in_dec fact_eq_dec f s) as [Hs | Hs].
        -- destruct (in_dec fact_eq_dec f X) as [Hx | Hx].
           ++ left. split; [exact Hr |]. right. split; [exact Hx |]. intros Hd. apply Id in Hd as [_ N]. contradiction.
           ++ right. split; [split; assumption |]. intros Hc. apply ICo in Hc as [_ [Hd | Hx']].
              ** apply Id in Hd as [_ N]. contradiction.
              ** contradiction.
        -- left. split; [exact Hr |]. left. apply Ia. split; assumption.
      * intros [[Hr [Ha | [Hx Hnd]]] | [[Hs Hr] Hc]].
        -- split; [apply Ia, Ha | exact Hr].
        -- split; [| exact Hr]. destruct (HXs f Hx) as [Hs _]. destruct (in_dec fact_eq_dec f s') as [H | H]; [exact H |].
           exfalso. apply Hnd, Id. split; assumption.
        -- split; [| exact Hr]. destruct (in_dec fact_eq_dec f s') as [H | H]; [exact H |].
           exfalso. apply Hc, ICo. split; [exact Hr |]. left. apply Id. split; assumption.
Qed.

(** In counts and sums per group: the new state's are the old ones, less
    the candidates' old pairs, plus their new ones. *)
Corollary cnt_patch : forall sh s s' adds dels X Co Cn,
  StronglySorted flt s -> StronglySorted flt s' -> adds = fresh s' s -> dels = fresh s s' ->
  lets_fresh (sh_pats sh) (sh_rest sh) = true ->
  NoDup Co -> NoDup Cn ->
  (forall f, In f X -> In f s /\ fst f = sh_rel sh) ->
  (forall f, In f s -> fst f = sh_rel sh -> crit sh (dels ++ adds) f = true -> In f X) ->
  (forall f, In f Co <-> fst f = sh_rel sh /\ (In f dels \/ In f X)) ->
  (forall f, In f Cn <-> fst f = sh_rel sh /\ (In f adds \/ (In f X /\ ~ In f dels))) ->
  forall zv k,
    (Z.of_nat (cnt k (prs (db_oracle s') sh s')) =
       Z.of_nat (cnt k (prs (db_oracle s) sh s)) - Z.of_nat (cnt k (prs (db_oracle s) sh Co)) + Z.of_nat (cnt k (prs (db_oracle s') sh Cn)))%Z /\
    smz zv k (prs (db_oracle s') sh s') =
       (smz zv k (prs (db_oracle s) sh s) - smz zv k (prs (db_oracle s) sh Co) + smz zv k (prs (db_oracle s') sh Cn))%Z.
Proof.
  intros sh s s' adds dels X Co Cn Ss Ss' Ea Ed Hlf NCo NCn HXs HXc ICo ICn zv k.
  destruct (prs_patch sh s s' adds dels X Co Cn Ss Ss' Ea Ed Hlf NCo NCn HXs HXc ICo ICn) as [U [P1 P2]].
  rewrite (cnt_perm k _ _ P1), (cnt_perm k _ _ P2), (smz_perm zv k _ _ P1), (smz_perm zv k _ _ P2), !cnt_app, !smz_app.
  split; lia.
Qed.

(** ** The fold stratum's facts, from the pairs

    A group's list in [A]'s fact is its values, sorted
    ([Rules.group]); with [inj_ok] they are as many as the facts giving
    the group ([group_perm]). The fold rule reads off that list a count,
    a sum ([fold_list]), and the zero rule gives its constant when no fact
    gives a pair. So [h]'s facts are a function of the counts and sums per
    group ([hfacts_cnt]). *)

Definition fold_list (fk : fkind) (l : list value) : option Z :=
  match fk with
  | FCount i c => Some (i + c * Z.of_nat (length l))%Z
  | FSum i p => if Nat.eqb (length (filter (isbad p) l)) 0 then Some (i + sumz (map (zval p) l))%Z else None
  | FMin p => if Nat.eqb (length (filter (isbad p) l)) 0 then match l with [] => None | _ => Some (zext false (map (zval p) l)) end else None
  | FMax p => if Nat.eqb (length (filter (isbad p) l)) 0 then match l with [] => None | _ => Some (zext true (map (zval p) l)) end else None
  end.

Lemma eval_fold_list : forall xs fe fk E l, recognize_fold xs fe = Some fk -> l <> [] ->
  lookup E xs = Some (list_to_value l) -> eval E fe = option_map VInt (fold_list fk l).
Proof.
  intros xs fe fk E l Hr Hn Hl.
  destruct (recognize_fold_inv xs fe fk Hr) as
    [[i [c [t1 [t2 [x [a [-> [N ->]]]]]]]] | [[i [t1 [x [a [p [-> [N ->]]]]]]] | [mx [p [z0 [t1 [t2 [bt [x [a [-> [N ->]]]]]]]]]]]].
  - rewrite eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_count by exact N. reflexivity.
  - rewrite eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_sum by exact N. cbn [fold_list].
    destruct (Nat.eqb _ 0); reflexivity.
  - rewrite eval_snd_fold, eval_fold. cbn [eval]. rewrite Hl. rewrite foldv_mm by exact N.
    destruct l as [|v l]; [contradiction |].
    destruct mx; cbn [fold_list]; destruct (Nat.eqb _ 0); reflexivity.
Qed.

Lemma list_to_value_inj : forall l1 l2, list_to_value l1 = list_to_value l2 -> l1 = l2.
Proof. intros l1 l2 H. rewrite <- (elems_list_to_value l1), <- (elems_list_to_value l2), H. reflexivity. Qed.

Theorem frule_list : forall A n r h fk d, recog_frule A n r = Some (h, fk) ->
  (forall g, In g d -> fst g = A -> exists k l, snd g = k ++ [list_to_value l] /\ length k = n /\ l <> []) ->
  forall f, In f (apply_rule d r) <->
    exists k l z, In (A, k ++ [list_to_value l]) d /\ length k = n /\ fold_list fk l = Some z /\ f = (h, k ++ [VInt z]).
Proof.
  intros A n r h fk d Hr Hd f.
  destruct (recog_frule_spec A n r h fk Hr) as [gs [xs [fe [Eag [Eb [Eh [Ed [El [Ef ->]]]]]]]]].
  rewrite (plain_rule_iff d r f Eag), Eb, Eh. cbn [eval_body].
  assert (Nd : NoDup (gs ++ [xs])) by (apply distinct_nodup, Ed).
  assert (Env : forall k l, length k = n ->
    exists E, match_pats [] (map PVar (gs ++ [xs])) (k ++ [list_to_value l]) = Some E /\
      eval_exprs E (map EVar gs) = Some k /\ lookup E xs = Some (list_to_value l)).
  { intros k l Lk. destruct (mp_vars (gs ++ [xs]) (k ++ [list_to_value l]) [] Nd) as [E [Hm [_ He]]];
      [rewrite !length_app, Lk, El; reflexivity | intros; reflexivity |].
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
    destruct (Hd g0 Hg0 Er) as [k [l [Eg [Lk Ln]]]].
    assert (Em2 : match_pats [] (map PVar (gs ++ [xs])) (k ++ [list_to_value l]) = Some E1) by (rewrite <- Eg; exact Em).
    destruct (Env k l Lk) as [E2 [Hm2 [Hk2 Hx2]]]. rewrite Hm2 in Em2. injection Em2 as <-.
    rewrite eval_exprs_app, Hk2 in Hf. cbn [eval_exprs] in Hf. rewrite (eval_fold_list xs fe fk E2 l Ef Ln Hx2) in Hf.
    destruct (fold_list fk l) as [z|] eqn:Hz; cbn [option_map] in Hf; [| destruct Hf].
    destruct Hf as [<- | []]. exists k, l, z. split; [| split; [exact Lk | split; [exact Hz | reflexivity]]].
    destruct g0 as [x0 a0]. cbn [fst snd] in Er, Eg. subst. exact Hg0.
  - intros [k [l [z [Hin [Lk [Hz ->]]]]]].
    destruct (Hd _ Hin eq_refl) as [k' [l' [Eg [_ Ln]]]]. cbn [snd] in Eg.
    apply app_inj_tail in Eg as [<- El']. apply list_to_value_inj in El'. subst l'.
    destruct (Env k l Lk) as [E2 [Hm2 [Hk2 Hx2]]].
    exists E2. split.
    + apply in_flat_map. exists (A, k ++ [list_to_value l]). split; [exact Hin |]. cbn [fst snd].
      rewrite String.eqb_refl, Hm2. left. reflexivity.
    + rewrite eval_exprs_app, Hk2. cbn [eval_exprs]. rewrite (eval_fold_list xs fe fk E2 l Ef Ln Hx2), Hz. left. reflexivity.
Qed.

Theorem zrule_list : forall A r c d, recog_zero A r = Some c ->
  (forall g, In g d -> fst g = A -> length (snd g) = 1) ->
  forall f, In f (apply_rule d r) <-> (forall g, In g d -> fst g <> A) /\ f = (head r, [c]).
Proof.
  intros A r c d Hz Hlen f. unfold recog_zero in Hz.
  destruct (ragg r) eqn:Eag; [discriminate |].
  destruct (body r) as [|l ls] eqn:Eb; [discriminate |].
  destruct l as [| x ps | | |]; try discriminate.
  destruct ps as [|p ps]; [discriminate |]. destruct p; try discriminate.
  destruct ps; [| discriminate]. destruct ls; [| discriminate].
  destruct (head_args r) as [|e es] eqn:Eh; [discriminate |].
  destruct e as [| c0 t | | | | | | | | | | | | |]; try discriminate. destruct es; [| discriminate].
  destruct (String.eqb x A) eqn:Ex; [| discriminate]. apply String.eqb_eq in Ex. subst x. injection Hz as <-.
  rewrite (plain_rule_iff d r f Eag), Eb, Eh. cbn [eval_body eval_exprs eval].
  assert (Hex : existsb (matches [] A [PWild]) d = true <-> exists g, In g d /\ fst g = A).
  { rewrite existsb_exists. split.
    - intros [g0 [Hg0 Hm]]. unfold matches in Hm. apply andb_true_iff in Hm as [Hr _]. apply String.eqb_eq in Hr.
      exists g0. split; assumption.
    - intros [g0 [Hg0 Hr]]. exists g0. split; [exact Hg0 |]. unfold matches. rewrite Hr, String.eqb_refl. cbn [andb].
      pose proof (Hlen g0 Hg0 Hr) as L. destruct (snd g0) as [|v [|]]; try discriminate. reflexivity. }
  destruct (existsb (matches [] A [PWild]) d) eqn:E; split.
  - intros [E0 [[] _]].
  - intros [Hno _]. destruct (proj1 Hex eq_refl) as [g0 [Hg0 Hr]]. exfalso. exact (Hno g0 Hg0 Hr).
  - intros [E0 [[<- | []] Hf]]. cbn in Hf. destruct Hf as [<- | []]. split; [| reflexivity].
    intros g Hg Hr. assert (false = true) by (apply Hex; exists g; split; assumption). discriminate.
  - intros [_ ->]. exists []. split; [left; reflexivity | left; reflexivity].
Qed.

(** *** The group lists *)

Definition PR (a : sagg) (s : db) : list (list value * value) := prs (db_oracle s) (sa_sh a) s.

Lemma nodup_map_filter : forall {A B} (f : A -> B) (p : A -> bool) l, NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  intros A B f p l H. induction l as [|x l IH]; [constructor |]. cbn [map] in H. inversion H as [|y l' Hy H']; subst.
  cbn [filter]. destruct (p x); [| exact (IH H')]. cbn [map]. constructor; [| exact (IH H')].
  intros Hin. apply Hy. apply in_map_iff in Hin as [z [<- Hz]]. apply filter_In in Hz as [Hz _]. apply in_map, Hz.
Qed.

Lemma vlt_nodup : forall l, StronglySorted vlt l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros S; constructor; inversion S as [|x' l' S' F]; subst; [| exact (IH S')].
  intros Hx. rewrite Forall_forall in F. specialize (F x Hx). unfold vlt in F. rewrite value_cmp_refl in F. discriminate.
Qed.

Lemma group_perm : forall a s k, shape_of (sa_rA a) = Some (sa_sh a) -> inj_ok (sa_sh a) = true -> NoDup s ->
  Permutation (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k) (map snd (filter (kin k) (PR a s))).
Proof.
  intros a s k Hs Hi Nd. apply NoDup_Permutation.
  - apply vlt_nodup. unfold group. apply canon_sorted.
  - apply nodup_map_filter. apply prs_vals_nodup; assumption.
  - intros v. rewrite in_group, (agg_pairs_shape s (sa_rA a) (sa_sh a) k v Hs). rewrite in_map_iff. split.
    + intros [f [Hf Hp]]. exists (k, v). split; [reflexivity |]. apply filter_In. split; [apply in_prs; exists f; split; assumption |].
      unfold kin. apply vals_eqb_iff. reflexivity.
    + intros [[k' v'] [Ev Hin]]. cbn [snd] in Ev. subst v'. apply filter_In in Hin as [Hin Hk]. unfold kin in Hk.
      cbn [fst] in Hk. apply vals_eqb_iff in Hk. subst k'. apply in_prs in Hin. exact Hin.
Qed.

Lemma cnt_group : forall a s k, shape_of (sa_rA a) = Some (sa_sh a) -> inj_ok (sa_sh a) = true -> NoDup s ->
  length (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k) = cnt k (PR a s).
Proof. intros a s k Hs Hi Nd. rewrite (Permutation_length (group_perm a s k Hs Hi Nd)). unfold cnt. apply length_map. Qed.

Lemma smz_group : forall a s k zf, shape_of (sa_rA a) = Some (sa_sh a) -> inj_ok (sa_sh a) = true -> NoDup s ->
  sumz (map zf (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)) = smz zf k (PR a s).
Proof.
  intros a s k zf Hs Hi Nd. rewrite (sumz_perm _ _ (Permutation_map zf (group_perm a s k Hs Hi Nd))).
  unfold smz. rewrite map_map. reflexivity.
Qed.

Lemma bad_group : forall a s k p, shape_of (sa_rA a) = Some (sa_sh a) -> inj_ok (sa_sh a) = true -> NoDup s ->
  (forall kv, In kv (PR a s) -> isbad p (snd kv) = false) ->
  length (filter (isbad p) (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)) = 0.
Proof.
  intros a s k p Hs Hi Nd Hg. apply length_zero_iff_nil. destruct (filter _ _) as [|v l] eqn:E; [reflexivity |].
  assert (Hin : In v (filter (isbad p) (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k))) by (rewrite E; left; reflexivity).
  apply filter_In in Hin as [Hin Hb]. apply (Permutation_in _ (group_perm a s k Hs Hi Nd)) in Hin.
  apply in_map_iff in Hin as [kv [<- Hin]]. apply filter_In in Hin as [Hin _]. rewrite (Hg kv Hin) in Hb. discriminate.
Qed.

(** *** [h]'s facts *)

Definition sa_ok (a : sagg) : bool :=
  match shape_of (sa_rA a) with Some _ => true | None => false end &&
  match sa_rec a with Some _ => true | None => false end && inj_ok (sa_sh a).

Lemma sa_ok_spec : forall a, sa_ok a = true ->
  shape_of (sa_rA a) = Some (sa_sh a) /\ recog_fst (sa_A a) (sa_nk a) (sa_hs a) = Some (sa_h a, sa_fk a, sa_zero a) /\
  inj_ok (sa_sh a) = true.
Proof.
  intros a H. unfold sa_ok in H. apply andb_true_iff in H as [H Hi]. apply andb_true_iff in H as [Hs Hr].
  split; [| split; [| exact Hi]].
  - unfold sa_sh. destruct (shape_of (sa_rA a)); [reflexivity | discriminate].
  - unfold sa_h, sa_fk, sa_zero. unfold sa_rec in *. destruct (recog_fst (sa_A a) (sa_nk a) (sa_hs a)) as [[[h fk] z]|]; [reflexivity | discriminate].
Qed.

Lemma afacts_in : forall a s g, shape_of (sa_rA a) = Some (sa_sh a) ->
  In g (afacts a s) <-> exists k, In k (map fst (PR a s)) /\
     g = (sa_A a, k ++ [list_to_value (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)]).
Proof.
  intros a s g Hs. destruct (shape_of_spec _ _ Hs) as [Eag _].
  unfold afacts. rewrite (proj1 (norm_spec _)), rule_out_iff. unfold apply_rule. rewrite Eag, in_apply_agg.
  fold (sa_A a). split; intros [k [Hk ->]]; exists k; split; try reflexivity; apply in_map_iff in Hk as [[k' v] [Ek Hin]];
    cbn [fst] in Ek; subst k'; apply in_map_iff; exists (k, v); split; try reflexivity.
  - apply in_prs. apply (agg_pairs_shape s (sa_rA a) (sa_sh a) k v Hs). exact Hin.
  - apply (agg_pairs_shape s (sa_rA a) (sa_sh a) k v Hs). apply in_prs. exact Hin.
Qed.

Lemma PR_key_length : forall a s k v, shape_of (sa_rA a) = Some (sa_sh a) -> In (k, v) (PR a s) -> length k = sa_nk a.
Proof.
  intros a s k v Hs Hin. apply in_prs in Hin as [f [_ Hp]]. apply pair_at_some in Hp as [_ [E0 [E [_ [_ [Hk _]]]]]].
  destruct (shape_of_spec _ _ Hs) as [_ [_ [Ha _]]]. unfold sa_nk. rewrite Ha. exact (eval_exprs_length_local _ _ _ Hk).
Qed.

Theorem hfacts_iff : forall a s f, sa_ok a = true ->
  In f (hfacts a s) <->
  (exists k l z, In (sa_A a, k ++ [list_to_value l]) (afacts a s) /\ length k = sa_nk a /\ fold_list (sa_fk a) l = Some z /\ f = (sa_h a, k ++ [VInt z])) \/
  (exists c, sa_zero a = Some c /\ (forall g, In g (afacts a s) -> fst g <> sa_A a) /\ f = (sa_h a, [c])).
Proof.
  intros a s f Hok. destruct (sa_ok_spec a Hok) as [Hs [Hr _]].
  assert (Haf : forall g, In g (afacts a s) -> fst g = sa_A a -> exists k l, snd g = k ++ [list_to_value l] /\ length k = sa_nk a /\ l <> []).
  { intros g Hg _. apply (afacts_in a s g Hs) in Hg as [k [Hk ->]]. apply in_map_iff in Hk as [[k' v] [Ek Hin]]. cbn [fst] in Ek. subst k'.
    exists k, (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k). split; [reflexivity |]. split; [exact (PR_key_length a s k v Hs Hin) |].
    intros E. assert (Hv : In v (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)).
    { apply in_group. apply (agg_pairs_shape s (sa_rA a) (sa_sh a) k v Hs). apply in_prs. exact Hin. }
    rewrite E in Hv. destruct Hv. }
  unfold hfacts. rewrite (proj1 (norm_spec _)), in_flat_map. unfold recog_fst in Hr.
  destruct (sa_hs a) as [|rF [|rZ [|]]]; try discriminate.
  - destruct (recog_frule (sa_A a) (sa_nk a) rF) as [[h fk]|] eqn:Ef; [| discriminate]. injection Hr as Eh Efk Ez.
    split.
    + intros [r [[<- | []] Hf]]. rewrite rule_out_iff in Hf. left. rewrite <- Eh, <- Efk. exact (proj1 (frule_list _ _ _ _ _ _ Ef Haf f) Hf).
    + intros [Hf | [c [Hc _]]]; [| rewrite <- Ez in Hc; discriminate].
      exists rF. split; [left; reflexivity |]. rewrite rule_out_iff. apply (frule_list _ _ _ _ _ _ Ef Haf f). rewrite Eh, Efk. exact Hf.
  - destruct (recog_frule (sa_A a) (sa_nk a) rF) as [[h fk]|] eqn:Ef; [| discriminate].
    destruct (recog_zero (sa_A a) rZ) as [c|] eqn:Ez; [| discriminate].
    destruct (String.eqb (head rZ) h && Nat.eqb (sa_nk a) 0) eqn:Ec; [| discriminate].
    apply andb_true_iff in Ec as [Ehz En]. apply String.eqb_eq in Ehz. apply PeanoNat.Nat.eqb_eq in En.
    injection Hr as Eh Efk Ec. rewrite <- Eh, <- Efk, <- Ec.
    assert (Hlen : forall g, In g (afacts a s) -> fst g = sa_A a -> length (snd g) = 1).
    { intros g Hg Hgr. destruct (Haf g Hg Hgr) as [k [l [-> [Lk _]]]]. rewrite En in Lk. destruct k; [reflexivity | discriminate]. }
    split.
    + intros [r [[<- | [<- | []]] Hf]]; rewrite rule_out_iff in Hf.
      * left. exact (proj1 (frule_list _ _ _ _ _ _ Ef Haf f) Hf).
      * right. apply (zrule_list _ _ _ _ Ez Hlen f) in Hf as [Hno ->]. exists c. split; [reflexivity |]. split; [exact Hno |].
        rewrite Ehz. reflexivity.
    + intros [Hf | [c' [Hc [Hno ->]]]].
      * exists rF. split; [left; reflexivity |]. rewrite rule_out_iff. apply (frule_list _ _ _ _ _ _ Ef Haf f). exact Hf.
      * injection Hc as <-. exists rZ. split; [right; left; reflexivity |]. rewrite rule_out_iff.
        apply (zrule_list _ _ _ _ Ez Hlen). split; [exact Hno | rewrite Ehz; reflexivity].
Qed.

(** *** In counts and sums *)

Definition zv_of (fk : fkind) (v : value) : Z := match fk with FSum _ p => zval p v | _ => 0%Z end.
Definition res_of (fk : fkind) (n z : Z) : Z := match fk with FCount i c => (i + c * n)%Z | FSum i _ => (i + z)%Z | _ => 0%Z end.
Definition sum_kind (fk : fkind) : bool := match fk with FCount _ _ | FSum _ _ => true | _ => false end.
(** No collected value a sum reads lacks its integer. *)
Definition gok (a : sagg) (s : db) : Prop :=
  forall kv, In kv (PR a s) -> match sa_fk a with FSum _ p => isbad p (snd kv) = false | _ => True end.

Lemma PR_nil : forall a s, (forall kv, ~ In kv (PR a s)) -> PR a s = [].
Proof. intros a s H. destruct (PR a s) as [|kv l]; [reflexivity | exfalso; apply (H kv); left; reflexivity]. Qed.

Theorem hfacts_cnt : forall a s f, sa_ok a = true -> sum_kind (sa_fk a) = true -> StronglySorted flt s -> gok a s ->
  In f (hfacts a s) <->
  (exists k, length k = sa_nk a /\ 0 < cnt k (PR a s) /\
     f = (sa_h a, k ++ [VInt (res_of (sa_fk a) (Z.of_nat (cnt k (PR a s))) (smz (zv_of (sa_fk a)) k (PR a s)))])) \/
  (exists c, sa_zero a = Some c /\ PR a s = [] /\ f = (sa_h a, [c])).
Proof.
  intros a s f Hok Hk Ss Hg. destruct (sa_ok_spec a Hok) as [Hs [_ Hi]].
  assert (Nd : NoDup s) by exact (ss_nodup s Ss).
  rewrite (hfacts_iff a s f Hok).
  assert (Fl : forall k, fold_list (sa_fk a) (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k) =
                         Some (res_of (sa_fk a) (Z.of_nat (cnt k (PR a s))) (smz (zv_of (sa_fk a)) k (PR a s)))).
  { intros k. unfold gok in Hg. destruct (sa_fk a) as [i c | i p | p | p] eqn:Efk; try discriminate; cbn [fold_list res_of zv_of].
    - rewrite (cnt_group a s k Hs Hi Nd). reflexivity.
    - rewrite (bad_group a s k p Hs Hi Nd); [| intros kv Hkv; exact (Hg kv Hkv)]. cbn [Nat.eqb].
      rewrite (smz_group a s k (zval p) Hs Hi Nd). reflexivity. }
  split.
  - intros [[k [l [z [Hin [Lk [Hz ->]]]]]] | [c [Hc [Hno ->]]]].
    + left. apply (afacts_in a s _ Hs) in Hin as [k' [Hk' Eg]]. injection Eg as Eg.
      apply app_inj_tail in Eg as [<- El]. apply list_to_value_inj in El. subst l.
      exists k. split; [exact Lk |]. split.
      * apply in_map_iff in Hk' as [[k0 v] [Ek Hin]]. cbn [fst] in Ek. subst k0. apply cnt_pos. exists v. exact Hin.
      * rewrite Fl in Hz. injection Hz as <-. reflexivity.
    + right. exists c. split; [exact Hc |]. split; [| reflexivity]. apply PR_nil. intros [k v] Hin.
      apply (Hno (sa_A a, k ++ [list_to_value (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k)])); [| reflexivity].
      apply (afacts_in a s _ Hs). exists k. split; [apply in_map_iff; exists (k, v); split; [reflexivity | exact Hin] | reflexivity].
  - intros [[k [Lk [Hc ->]]] | [c [Hc [Hnil ->]]]].
    + left. exists k, (group (agg_pairs s (sa_rA a) (sh_val (sa_sh a))) k), (res_of (sa_fk a) (Z.of_nat (cnt k (PR a s))) (smz (zv_of (sa_fk a)) k (PR a s))).
      split; [| split; [exact Lk | split; [apply Fl | reflexivity]]].
      apply (afacts_in a s _ Hs). exists k. split; [| reflexivity]. apply cnt_pos in Hc as [v Hv]. apply in_map_iff. exists (k, v). split; [reflexivity | exact Hv].
    + right. exists c. split; [exact Hc |]. split; [| reflexivity]. intros g Hg' Hgr.
      apply (afacts_in a s _ Hs) in Hg' as [k [Hk' _]]. rewrite Hnil in Hk'. destruct Hk'.
Qed.

(** ** The facts a negated atom may reach at a changed fact

    For [not N(.., x0, ..)] with [x0] the first column of [P]'s atom (at
    position [cN] of [N]'s), a changed fact [g] of [N] can only reach the
    facts of [P] whose first column is [g]'s at [cN]. [xrule P N lenN cN m]
    finds them: [P(v1..vm) :- N(_, .., v1, .., _), P(v1, .., vm)], scanning
    the changed facts and looking [P] up by its first column. *)

Fixpoint tld (n : nat) : string := match n with O => EmptyString | S n' => String (Ascii.Ascii false true true true true true true false) (tld n') end.
Definition vnames (m : nat) : list string := map (fun j => tld (S j)) (seq 0 m).
Definition wpats (len c : nat) (x : string) : list pat := repeat PWild c ++ PVar x :: repeat PWild (len - S c).

Definition xrule (P N : rel) (lenN cN m : nat) : rule :=
  mkRule P (map EVar (vnames m)) Now [LPos N (wpats lenN cN (tld 1)); LPos P (map PVar (vnames m))].

Lemma wild_only : forall c E vs, match_pats E (repeat PWild c) vs = if Nat.eqb (length vs) c then Some E else None.
Proof.
  induction c as [|c IH]; intros E vs; destruct vs as [|v vs]; try reflexivity. cbn [repeat match_pats length]. apply IH.
Qed.

Lemma wpats_match : forall len c x E vs, c < len -> lookup E x = None ->
  match_pats E (wpats len c x) vs = if Nat.eqb (length vs) len then
                                      match nth_error vs c with Some w => Some ((x, w) :: E) | None => None end
                                    else None.
Proof.
  intros len c. revert len. induction c as [|c IH]; intros len x E vs Hc Hx; unfold wpats in *.
  - cbn [repeat app]. destruct vs as [|w vs]; [destruct len as [|len]; [lia | reflexivity] |].
    cbn [match_pats nth_error length]. rewrite Hx, wild_only.
    destruct (Nat.eqb (length vs) (len - 1)) eqn:E1; destruct (Nat.eqb (S (length vs)) len) eqn:E2; try reflexivity;
      apply PeanoNat.Nat.eqb_eq in E1 || apply PeanoNat.Nat.eqb_eq in E2;
      [apply PeanoNat.Nat.eqb_neq in E2 | apply PeanoNat.Nat.eqb_neq in E1]; lia.
  - destruct vs as [|v vs]; [destruct len as [|len]; [lia | reflexivity] |].
    cbn [repeat app match_pats length nth_error]. destruct len as [|len]; [lia |].
    replace (S len - S (S c)) with (len - S c) by lia. rewrite (IH len x E vs ltac:(lia) Hx). cbn [Nat.eqb]. reflexivity.
Qed.

Lemma match_len : forall ps vs E E', match_pats E ps vs = Some E' -> length vs = length ps.
Proof.
  induction ps as [|p ps IH]; intros vs E E' H; destruct vs as [|v vs]; cbn in H; try discriminate; [reflexivity |].
  cbn [length]. f_equal. destruct p as [x | | c].
  - destruct (lookup E x); [destruct (value_eqb v0 v); [exact (IH vs E E' H) | discriminate] | exact (IH vs _ E' H)].
  - exact (IH vs E E' H).
  - destruct (value_eqb c v); [exact (IH vs E E' H) | discriminate].
Qed.

Lemma eval_vars : forall E xs vs, map (fun x => lookup E x) xs = map Some vs -> eval_exprs E (map EVar xs) = Some vs.
Proof.
  intros E xs. induction xs as [|x xs IH]; intros [|v vs] H; cbn in H; try discriminate; [reflexivity |].
  injection H as Hx H. cbn [map eval_exprs eval]. rewrite Hx, (IH vs H). reflexivity.
Qed.

Lemma tld_inj : forall a b, tld a = tld b -> a = b.
Proof.
  induction a as [|a IH]; intros [|b] H; cbn in H; try discriminate; [reflexivity |]. injection H as H. f_equal. apply IH, H.
Qed.

Lemma vnames_nodup : forall m, NoDup (vnames m).
Proof.
  intros m. unfold vnames. apply FinFun.Injective_map_NoDup; [| apply seq_NoDup].
  intros a b H. injection H as H. apply tld_inj, H.
Qed.

Lemma vnames_hd : forall m, 0 < m -> exists rest, vnames m = tld 1 :: rest /\ ~ In (tld 1) rest.
Proof.
  intros m Hm. destruct m as [|m]; [lia |]. unfold vnames. cbn [seq map].
  exists (map (fun j => tld (S j)) (seq 1 m)). split; [reflexivity |].
  intros Hin. apply in_map_iff in Hin as [j [Ej Hj]]. apply tld_inj in Ej. apply in_seq in Hj. lia.
Qed.

(** The rule's facts: facts of [P] whose first column some fact of [N] has at [cN]. *)
Lemma xrule_iff : forall P N lenN cN m d f, cN < lenN -> 0 < m ->
  In f (apply_rule d (xrule P N lenN cN m)) <->
  In f d /\ fst f = P /\ length (snd f) = m /\
  exists g w, In g d /\ fst g = N /\ length (snd g) = lenN /\ nth_error (snd g) cN = Some w /\ nth_error (snd f) 0 = Some w.
Proof.
  intros P N lenN cN m d f Hc Hm.
  destruct (vnames_hd m Hm) as [rest [Ev Nr]].
  assert (Nd : NoDup (vnames m)) by apply vnames_nodup.
  assert (Lv : length (vnames m) = m) by (unfold vnames; rewrite length_map, length_seq; reflexivity).
  rewrite (plain_rule_iff d (xrule P N lenN cN m) f eq_refl). cbn [body xrule head head_args mkRule]. cbn [eval_body]. split.
  - intros [E [HE Hf]]. apply in_flat_map in HE as [g [Hg HE]].
    destruct (String.eqb (fst g) N) eqn:Eg; [| destruct HE]. apply String.eqb_eq in Eg.
    rewrite (wpats_match lenN cN (tld 1) [] (snd g) Hc eq_refl) in HE.
    destruct (Nat.eqb (length (snd g)) lenN) eqn:El; [| destruct HE]. apply PeanoNat.Nat.eqb_eq in El.
    destruct (nth_error (snd g) cN) as [w|] eqn:Ew; [| destruct HE].
    apply in_flat_map in HE as [f' [Hf' HE]].
    destruct (String.eqb (fst f') P) eqn:Ef; [| destruct HE]. apply String.eqb_eq in Ef.
    destruct (match_pats [(tld 1, w)] (map PVar (vnames m)) (snd f')) as [E'|] eqn:Em; [| destruct HE].
    destruct HE as [<- | []].
    assert (Hv : map (pval E') (map PVar (vnames m)) = map Some (snd f')).
    { assert (Hpo : forallb pat_ok (map PVar (vnames m)) = true) by (apply forallb_forall; intros p Hp; apply in_map_iff in Hp as [y [<- _]]; reflexivity).
      exact (match_vals _ _ _ _ Hpo Em). }
    rewrite map_map in Hv. cbn [pval] in Hv.
    rewrite (eval_vars E' (vnames m) (snd f') Hv) in Hf. destruct Hf as [<- | []].
    assert (Hf0 : nth_error (snd f') 0 = Some w).
    { rewrite Ev in Em. cbn [map match_pats] in Em. destruct (snd f') as [|v vs]; [discriminate |].
      cbn [lookup String.eqb] in Em. rewrite String.eqb_refl in Em. destruct (value_eqb w v) eqn:Ewv; [| discriminate].
      apply value_eqb_eq in Ewv. subst v. reflexivity. }
    split; [destruct f' as [x0 a0]; cbn in Ef |- *; subst x0; exact Hf' |]. split; [reflexivity |].
    split; [cbn [snd]; rewrite (match_len _ _ _ _ Em), length_map, Lv; reflexivity |].
    exists g, w. split; [exact Hg |]. split; [exact Eg |]. split; [exact El |]. split; [exact Ew | exact Hf0].
  - intros [Hf [Ef [Lf [g [w [Hg [Eg [El [Ew Hf0]]]]]]]]].
    destruct g as [gx ga]. destruct f as [fx fa]. cbn [fst snd] in *. subst gx fx.
    destruct fa as [|v vs]; [cbn in Lf; lia |]. cbn in Hf0. injection Hf0 as ->.
    destruct (mp_vars rest vs [(tld 1, w)]) as [E' [Hmp [Hext He]]].
    + rewrite Ev in Nd. inversion Nd; assumption.
    + rewrite Ev in Lv. cbn in Lv, Lf. lia.
    + intros y Hy. cbn [lookup]. destruct (String.eqb y (tld 1)) eqn:Ey; [apply String.eqb_eq in Ey; subst y; contradiction | reflexivity].
    + exists E'. split.
      * apply in_flat_map. exists (N, ga). split; [exact Hg |]. cbn [fst snd]. rewrite String.eqb_refl.
        rewrite (wpats_match lenN cN (tld 1) [] ga Hc eq_refl), (proj2 (PeanoNat.Nat.eqb_eq _ _) El), Ew.
        apply in_flat_map. exists (P, w :: vs). split; [exact Hf |]. cbn [fst snd]. rewrite String.eqb_refl, Ev.
        cbn [map match_pats lookup]. rewrite String.eqb_refl, value_eqb_refl_local. rewrite Hmp. left. reflexivity.
      * rewrite Ev. cbn [map eval_exprs eval]. rewrite (Hext (tld 1) w ltac:(cbn [lookup]; rewrite String.eqb_refl; reflexivity)), He.
        left. reflexivity.
Qed.

(** The first place of [x] in a negated atom's patterns. *)
Fixpoint link (x : string) (ps : list pat) : option nat :=
  match ps with
  | [] => None
  | PVar y :: ps' => if String.eqb y x then Some 0 else option_map S (link x ps')
  | _ :: ps' => option_map S (link x ps')
  end.

Lemma link_nth : forall x ps c, link x ps = Some c -> nth_error ps c = Some (PVar x) /\ c < length ps.
Proof.
  intros x ps. induction ps as [|p ps IH]; intros c H; cbn in H; [discriminate |].
  destruct p as [y | | v].
  - destruct (String.eqb y x) eqn:E.
    + injection H as <-. apply String.eqb_eq in E. subst. split; [reflexivity | cbn; lia].
    + destruct (link x ps) as [c'|] eqn:L; cbn in H; [| discriminate]. injection H as <-.
      destruct (IH c' eq_refl) as [A B]. split; [exact A | cbn; lia].
  - destruct (link x ps) as [c'|] eqn:L; cbn in H; [| discriminate]. injection H as <-.
    destruct (IH c' eq_refl) as [A B]. split; [exact A | cbn; lia].
  - destruct (link x ps) as [c'|] eqn:L; cbn in H; [| discriminate]. injection H as <-.
    destruct (IH c' eq_refl) as [A B]. split; [exact A | cbn; lia].
Qed.

Lemma nth_match : forall ps vs E E' i x w, match_pats E ps vs = Some E' -> nth_error ps i = Some (PVar x) ->
  lookup E x = Some w -> nth_error vs i = Some w.
Proof.
  induction ps as [|p ps IH]; intros vs E E' i x w H Hi Hx; [destruct i; discriminate |].
  destruct vs as [|v vs]; [destruct p; discriminate |].
  destruct i as [|i].
  - cbn in Hi. injection Hi as ->. cbn [match_pats] in H. rewrite Hx in H.
    destruct (value_eqb w v) eqn:E1; [| discriminate]. apply value_eqb_eq in E1. subst. reflexivity.
  - cbn in Hi |- *. destruct p as [y | | c]; cbn [match_pats] in H.
    + destruct (lookup E y) as [u|] eqn:Ly.
      * destruct (value_eqb u v); [exact (IH vs E E' i x w H Hi Hx) | discriminate].
      * apply (IH vs ((y, v) :: E) E' i x w H Hi). cbn [lookup]. destruct (String.eqb x y) eqn:Exy; [| exact Hx].
        apply String.eqb_eq in Exy. subst. rewrite Ly in Hx. discriminate.
    + exact (IH vs E E' i x w H Hi Hx).
    + destruct (value_eqb c v); [exact (IH vs E E' i x w H Hi Hx) | discriminate].
Qed.

(** A fact a negated atom reaches at a changed fact: some changed fact of
    that atom's relation has, at the atom's place of [x0], the fact's first
    column. *)
Theorem crit_link : forall sh dl f x0 ps', sh_pats sh = PVar x0 :: ps' -> crit sh dl f = true ->
  exists N psN, In (N, psN) (negs (sh_rest sh)) /\
    forall c, link x0 psN = Some c ->
    exists g w, In g dl /\ fst g = N /\ length (snd g) = length psN /\ nth_error (snd g) c = Some w /\ nth_error (snd f) 0 = Some w.
Proof.
  intros sh dl f x0 ps' Hp Hc. unfold crit in Hc. rewrite Hp in Hc.
  destruct (snd f) as [|v0 vs] eqn:Ef; [cbn in Hc; discriminate |].
  cbn [match_pats lookup] in Hc. destruct (match_pats [(x0, v0)] ps' vs) as [Ef0|] eqn:Em; [| discriminate].
  assert (Hx0 : lookup Ef0 x0 = Some v0) by (apply (match_pats_keep ps' vs [(x0, v0)] Ef0 x0 v0 Em); cbn; rewrite String.eqb_refl; reflexivity).
  apply existsb_exists in Hc as [[N psN] [Hn Hh]]. exists N, psN. split; [exact Hn |]. intros c Hl.
  unfold hits in Hh. apply existsb_exists in Hh as [g [Hg Hm]]. cbn [fst snd] in Hm.
  apply andb_true_iff in Hm as [Hgr Hm]. apply String.eqb_eq in Hgr.
  destruct (match_pats Ef0 psN (snd g)) as [E2|] eqn:Em2; [| discriminate].
  destruct (link_nth x0 psN c Hl) as [Hnth _].
  exists g, v0. split; [exact Hg |]. split; [exact Hgr |]. split; [exact (match_len _ _ _ _ Em2) |].
  split; [exact (nth_match psN (snd g) Ef0 E2 c x0 v0 Em2 Hnth Hx0) | reflexivity].
Qed.
