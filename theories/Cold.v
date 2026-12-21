(** * Stored state: ticks on the facts in memory.

    A host that stores the state need not hold all of it. A program says
    which state relations may stay in the store, and by which columns their
    facts are found ([stored.]: by the key; [stored by c.]): a spec [sp] of
    relations and locators. The host keeps a cache: some facts of those
    relations, and a set [L] of loaded locator values (relation, columns,
    values), meaning every stored fact with those values is in the cache.
    The other stored facts are cold: in the store only.

    A tick runs on the cache alone. Afterwards the host looks at what the
    tick could have read ([demands]): for each literal over a stored
    relation, the locator values its rule's earlier literals bind, in every
    solution of those literals; and for each fact that stops a carry-over
    rule ([not R#deleted(k)]), the locator it names. If every demanded
    locator was loaded, the tick was right. Otherwise the host loads the
    missing ones and runs the tick again.

    [cold_ok p sp] is the compile-time check that makes this work: every
    literal over a stored relation has all the columns of one of its
    locators bound when it is reached (a constant, or a variable the
    literals before it bind), so no rule scans a stored relation; the one
    exception is the relation's carry-over rule ([Keep.keep_vars]), whose
    [not] literals must name a locator of the fact and read relations that
    are not stored; and every stored relation has such a rule.

    Main results:
    - [cold_tick]: if every demand of the tick on the cache is loaded, that
      tick makes the outputs of the tick on the whole state, and the whole
      next state is its next state together with the cold facts, untouched.
    - [cold_store]: so applying the cached tick's change to the store gives
      the whole next state.
    - [cold_tick_inv], [cold_inv_fetch], [cold_inv_evict]: the cache stays
      a cache through ticks, loading a locator and dropping facts.

    TRUSTED (the host): that a fetch returns exactly the stored facts with
    a locator value, that the store is written before anything is sent, and
    that dropping a fact from the cache unmarks all of its locators. *)

From Stdlib Require Import String List Bool Arith Lia.
From OC Require Import Types Order Expr Rules Safety Semantics Keep Partition.
Import ListNotations.

(** ** Specs, locators and demands *)

(** A stored relation and one locator of it: column indexes. *)
Definition cspec := list (rel * list nat).

Definition stored (sp : cspec) (R : rel) : bool := existsb (fun e => String.eqb (fst e) R) sp.

Definition locs (sp : cspec) (R : rel) : list (list nat) :=
  map snd (filter (fun e => String.eqb (fst e) R) sp).

(** The locator value of a fact, and of an atom's patterns in an environment. *)
Definition floc (cs : list nat) (vs : list value) : list value := map (fun c => nth c vs VUnit) cs.

Definition pval (s : env) (p : pat) : value :=
  match p with
  | PVar x => match lookup s x with Some v => v | None => VUnit end
  | PWild => VUnit
  | PConst c => c
  end.

Definition ploc (s : env) (cs : list nat) (ps : list pat) : list value :=
  map (fun c => pval s (nth c ps PWild)) cs.

Definition pat_bound (G : ctx) (p : pat) : bool :=
  match p with
  | PVar x => match lookup G x with Some _ => true | None => false end
  | PWild => false
  | PConst _ => true
  end.

Definition loc_bound (G : ctx) (ps : list pat) (cs : list nat) : bool :=
  forallb (fun c => pat_bound G (nth c ps PWild)) cs.

(** The locator an atom is found by: the first whose columns are all bound. *)
Definition pick (sp : cspec) (G : ctx) (R : rel) (ps : list pat) : option (list nat) :=
  find (loc_bound G ps) (locs sp R).

(** The literals over stored relations, each with the literals before it. *)
Fixpoint lit_sites (sp : cspec) (pre : list literal) (ls : list literal)
  : list (list literal * rel * list pat) :=
  match ls with
  | [] => []
  | l :: ls' =>
      (match l with
       | LPos R ps | LNeg R ps => if stored sp R then [(pre, R, ps)] else []
       | _ => []
       end) ++ lit_sites sp (pre ++ [l]) ls'
  end.

Definition site_okb (D : list reldecl) (sp : cspec) (site : list literal * rel * list pat) : bool :=
  match site with
  | (pre, R, ps) =>
      match check_body D [] pre with
      | Some G => match pick sp G R ps with Some _ => true | None => false end
      | None => false
      end
  end.

Definition sites_okb (D : list reldecl) (sp : cspec) (r : rule) : bool :=
  forallb (site_okb D sp) (lit_sites sp [] (body r)).

Definition dem := (rel * list nat * list value)%type.

Definition site_dems (D : list reldecl) (sp : cspec) (d : db)
  (site : list literal * rel * list pat) : list dem :=
  match site with
  | (pre, R, ps) =>
      match check_body D [] pre with
      | Some G =>
          match pick sp G R ps with
          | Some cs => map (fun E => (R, cs, ploc E cs ps)) (eval_body d pre [])
          | None => []
          end
      | None => []
      end
  end.

(** The carry-over rule: where a [not] literal names each column of a locator. *)
Fixpoint index_of (x : string) (qs : list pat) : option nat :=
  match qs with
  | [] => None
  | PVar y :: qs' => if String.eqb y x then Some 0 else option_map S (index_of x qs')
  | _ :: qs' => option_map S (index_of x qs')
  end.

Fixpoint kidx (xs : list string) (qs : list pat) (cs : list nat) : option (list nat) :=
  match cs with
  | [] => Some []
  | c :: cs' =>
      match nth_error xs c with
      | Some x =>
          match index_of x qs, kidx xs qs cs' with
          | Some i, Some js => Some (i :: js)
          | _, _ => None
          end
      | None => None
      end
  end.

Fixpoint kpick_go (xs : list string) (qs : list pat) (ls : list (list nat))
  : option (list nat * list nat) :=
  match ls with
  | [] => None
  | cs :: ls' =>
      match kidx xs qs cs with
      | Some js => Some (cs, js)
      | None => kpick_go xs qs ls'
      end
  end.

Definition kpick (sp : cspec) (R : rel) (xs : list string) (qs : list pat) :=
  kpick_go xs qs (locs sp R).

Definition neg_okb (sp : cspec) (R : rel) (xs : list string) (l : literal) : bool :=
  match l with
  | LNeg N qs => negb (stored sp N) && match kpick sp R xs qs with Some _ => true | None => false end
  | _ => false
  end.

(** The carry-over rule of a stored relation. *)
Definition keeps (sp : cspec) (r : rule) : bool :=
  stored sp (head r) &&
  match keep_vars r with
  | Some xs => forallb (neg_okb sp (head r) xs) (tl (body r))
  | None => false
  end.

Definition neg_dems (sp : cspec) (R : rel) (xs : list string) (d : db) (l : literal) : list dem :=
  match l with
  | LNeg N qs =>
      match kpick sp R xs qs with
      | Some (cs, js) =>
          flat_map (fun f => if String.eqb (fst f) N
                             then [(R, cs, map (fun i => nth i (snd f) VUnit) js)] else []) d
      | None => []
      end
  | _ => []
  end.

Definition rule_dems (D : list reldecl) (sp : cspec) (d : db) (r : rule) : list dem :=
  if keeps sp r then
    match keep_vars r with
    | Some xs => flat_map (neg_dems sp (head r) xs d) (tl (body r))
    | None => []
    end
  else flat_map (site_dems D sp d) (lit_sites sp [] (body r)).

(** What a tick with final database [d] could have read of the stored relations. *)
Definition demands (p : prog) (sp : cspec) (d : db) : list dem :=
  flat_map (rule_dems (decls p) sp d) (concat (strata p) ++ next_rules p).

Definition cstate (D : list reldecl) (R : rel) : bool :=
  match find_decl D R with
  | Some d => role_eqb (rrole d) State
  | None => false
  end.

Definition cold_ok (p : prog) (sp : cspec) : bool :=
  forallb (fun e => cstate (decls p) (fst e)
                    && existsb (fun r => String.eqb (head r) (fst e) && keeps sp r) (next_rules p)) sp
  && forallb (fun r => negb (stored sp (head r)) && sites_okb (decls p) sp r) (concat (strata p))
  && forallb (fun r => keeps sp r || sites_okb (decls p) sp r) (next_rules p).

(** ** Small facts *)

Lemma stored_in : forall sp R, stored sp R = true -> exists cs, In (R, cs) sp.
Proof.
  unfold stored. intros sp R H. apply existsb_exists in H as [[R' cs] [Hin He]].
  simpl in He. apply String.eqb_eq in He. subst R'. exists cs. exact Hin.
Qed.

Lemma locs_in : forall sp R cs, In cs (locs sp R) -> In (R, cs) sp.
Proof.
  unfold locs. intros sp R cs H. apply in_map_iff in H as [[R' cs'] [He Hin]].
  simpl in He. subst cs'. apply filter_In in Hin as [Hin He]. simpl in He.
  apply String.eqb_eq in He. subst R'. exact Hin.
Qed.

Lemma pick_spec : forall sp G R ps cs, pick sp G R ps = Some cs ->
  In (R, cs) sp /\ loc_bound G ps cs = true.
Proof.
  unfold pick. intros sp G R ps cs H. apply find_some in H as [Hin Hb].
  split; [apply locs_in; exact Hin | exact Hb].
Qed.

Lemma loc_bound_nw : forall G ps cs c, loc_bound G ps cs = true -> In c cs -> nth c ps PWild <> PWild.
Proof.
  unfold loc_bound. intros G ps cs c H Hc. rewrite forallb_forall in H. specialize (H c Hc).
  intros He. rewrite He in H. discriminate.
Qed.

Lemma Forall2_nth_p : forall {A B} (P : A -> B -> Prop) l1 l2 d1 d2 c,
  Forall2 P l1 l2 -> c < length l1 -> P (nth c l1 d1) (nth c l2 d2).
Proof.
  intros A B P l1 l2 d1 d2 c H. revert c.
  induction H as [|a b l1 l2 Hab _ IH]; intros c Hc; simpl in *; [lia |].
  destruct c; [exact Hab | apply IH; lia].
Qed.

Lemma Forall2_nth_error_l : forall {A B} (P : A -> B -> Prop) l1 l2 i a,
  Forall2 P l1 l2 -> nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ P a b.
Proof.
  intros A B P l1 l2 i a H. revert i.
  induction H as [|a0 b0 l1 l2 Hab _ IH]; intros i Hi; destruct i; simpl in *; try discriminate.
  - injection Hi as <-. exists b0. split; [reflexivity | exact Hab].
  - apply IH. exact Hi.
Qed.

Lemma nth_error_nth_d : forall {A} (l : list A) i a d, nth_error l i = Some a -> nth i l d = a.
Proof.
  induction l as [|x l IH]; intros i a d H; destruct i; simpl in *; try discriminate.
  - injection H as <-. reflexivity.
  - apply IH. exact H.
Qed.

(** An atom that matches a fact names the fact's locator. *)
Lemma ploc_match : forall s cs ps vs,
  Forall2 (pmatch s) ps vs -> (forall c, In c cs -> nth c ps PWild <> PWild) ->
  ploc s cs ps = floc cs vs.
Proof.
  intros s cs ps vs Hm Hnw. unfold ploc, floc. apply map_ext_in. intros c Hc.
  specialize (Hnw c Hc).
  destruct (Nat.lt_ge_cases c (length ps)) as [Hlt | Hge].
  - pose proof (Forall2_nth_p (pmatch s) ps vs PWild VUnit c Hm Hlt) as Hp.
    destruct (nth c ps PWild) as [x| |v0]; simpl in *.
    + rewrite Hp. reflexivity.
    + congruence.
    + exact Hp.
  - rewrite (nth_overflow ps PWild Hge) in Hnw. congruence.
Qed.

Lemma ploc_agree : forall G E s cs ps,
  agree G E s -> loc_bound G ps cs = true -> ploc E cs ps = ploc s cs ps.
Proof.
  intros G E s cs ps HA Hb. unfold ploc. apply map_ext_in. intros c Hc.
  unfold loc_bound in Hb. rewrite forallb_forall in Hb. specialize (Hb c Hc).
  destruct (nth c ps PWild) as [x| |v0]; simpl in *; try reflexivity.
  destruct (lookup G x) as [t|] eqn:Hx; [| discriminate].
  rewrite (HA x t Hx). reflexivity.
Qed.

Lemma lit_sites_in : forall sp pre ls pre0 l post R ps,
  ls = pre ++ l :: post -> (l = LPos R ps \/ l = LNeg R ps) -> stored sp R = true ->
  In (pre0 ++ pre, R, ps) (lit_sites sp pre0 ls).
Proof.
  intros sp pre. induction pre as [|a pre IH]; intros ls pre0 l post R ps Hls Hl Hst; subst ls; simpl.
  - apply in_or_app. left. rewrite app_nil_r.
    destruct Hl as [-> | ->]; rewrite Hst; left; reflexivity.
  - apply in_or_app. right.
    replace (pre0 ++ a :: pre) with ((pre0 ++ [a]) ++ pre) by (rewrite <- app_assoc; reflexivity).
    apply (IH (pre ++ l :: post) (pre0 ++ [a]) l post R ps eq_refl Hl Hst).
Qed.

Lemma keep_shape : forall r xs, keep_vars r = Some xs ->
  ragg r = None /\ body r = LPos (head r) (map PVar xs) :: tl (body r) /\
  head_args r = map EVar xs /\ NoDup xs.
Proof.
  unfold keep_vars. intros r xs H.
  destruct (ragg r) eqn:Hagg; [discriminate |].
  destruct (body r) as [|l negs] eqn:Hb; [discriminate |].
  destruct l as [R ps| | | |]; try discriminate.
  destruct (String.eqb R (head r)) eqn:HR; [| discriminate]. apply String.eqb_eq in HR. subst R.
  destruct (all_pvars ps) as [xs1|] eqn:Hps; [| discriminate].
  destruct (all_evars (head_args r)) as [ys|] eqn:Hes; [| discriminate].
  destruct (strs_eqb xs1 ys && nodupb xs1 && forallb is_neg negs) eqn:Hok; [| discriminate].
  injection H as <-.
  apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hxy Hnd].
  apply strs_eqb_eq in Hxy. subst ys. apply nodupb_spec in Hnd.
  apply all_pvars_spec in Hps. apply all_evars_spec in Hes. subst ps.
  simpl. repeat split; assumption.
Qed.

Lemma pmatch_vars_inv : forall (xs : list string) (vs : list value) (s : env),
  Forall2 (pmatch s) (map PVar xs) vs -> Forall2 (fun x v => lookup s x = Some v) xs vs.
Proof.
  induction xs as [|x xs IH]; intros vs s H; simpl in H.
  - inversion H. constructor.
  - inversion H as [| p v ps vs' Hp Hrest]; subst. constructor; [exact Hp | apply IH; exact Hrest].
Qed.

Lemma index_of_spec : forall x qs i, index_of x qs = Some i -> nth_error qs i = Some (PVar x).
Proof.
  intros x qs. induction qs as [|q qs IH]; intros i H; simpl in H; [discriminate |].
  assert (Hrest : option_map S (index_of x qs) = Some i -> nth_error (q :: qs) i = Some (PVar x)).
  { intros Hr. destruct (index_of x qs) as [j|]; [| discriminate]. simpl in Hr. injection Hr as <-.
    simpl. apply IH. reflexivity. }
  destruct q as [y| |c]; try (apply Hrest; exact H).
  destruct (String.eqb y x) eqn:Hy; [| apply Hrest; exact H].
  apply String.eqb_eq in Hy. subst y. injection H as <-. reflexivity.
Qed.

Lemma kidx_spec : forall xs qs cs js, kidx xs qs cs = Some js ->
  Forall2 (fun c i => exists x, nth_error xs c = Some x /\ nth_error qs i = Some (PVar x)) cs js.
Proof.
  intros xs qs cs. induction cs as [|c cs IH]; intros js H; simpl in H.
  - injection H as <-. constructor.
  - destruct (nth_error xs c) as [x|] eqn:Hx; [| discriminate].
    destruct (index_of x qs) as [i|] eqn:Hi; [| discriminate].
    destruct (kidx xs qs cs) as [js'|] eqn:Hk; [| discriminate].
    injection H as <-. constructor; [| apply IH; reflexivity].
    exists x. split; [exact Hx | apply index_of_spec; exact Hi].
Qed.

Lemma kpick_spec : forall sp R xs qs cs js, kpick sp R xs qs = Some (cs, js) ->
  In (R, cs) sp /\ kidx xs qs cs = Some js.
Proof.
  unfold kpick. intros sp R xs qs cs js.
  assert (Hgo : forall ls, kpick_go xs qs ls = Some (cs, js) -> In cs ls /\ kidx xs qs cs = Some js).
  { induction ls as [|c0 ls IH]; simpl; intros H; [discriminate |].
    destruct (kidx xs qs c0) as [js0|] eqn:Hk.
    - injection H as <- <-. split; [left; reflexivity | exact Hk].
    - destruct (IH H) as [Hin Hk']. split; [right; exact Hin | exact Hk']. }
  intros H. destruct (Hgo _ H) as [Hin Hk]. split; [apply locs_in; exact Hin | exact Hk].
Qed.

Lemma cstate_not_output : forall D f, cstate D (fst f) = true -> has_role D Output f = false.
Proof.
  unfold cstate, has_role. intros D f H.
  destruct (find_decl D (fst f)) as [d|]; [| reflexivity].
  destruct (rrole d); simpl in *; congruence.
Qed.

Lemma cold_ok_parts : forall p sp, cold_ok p sp = true ->
  (forall R cs, In (R, cs) sp -> cstate (decls p) R = true /\
     exists r, In r (next_rules p) /\ head r = R /\ keeps sp r = true) /\
  (forall r, In r (concat (strata p)) ->
     stored sp (head r) = false /\ sites_okb (decls p) sp r = true) /\
  (forall r, In r (next_rules p) -> keeps sp r = true \/ sites_okb (decls p) sp r = true).
Proof.
  unfold cold_ok. intros p sp H.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  rewrite forallb_forall in H1. rewrite forallb_forall in H2. rewrite forallb_forall in H3.
  split; [| split].
  - intros R cs HR. specialize (H1 (R, cs) HR). simpl in H1.
    apply andb_true_iff in H1 as [Hs He]. split; [exact Hs |].
    apply existsb_exists in He as [r [Hr He]]. apply andb_true_iff in He as [Hh Hk].
    apply String.eqb_eq in Hh. exists r. repeat split; assumption.
  - intros r Hr. specialize (H2 r Hr). apply andb_true_iff in H2 as [Hh Hs].
    apply negb_true_iff in Hh. split; assumption.
  - intros r Hr. apply orb_true_iff. apply H3. exact Hr.
Qed.

(** A rule's consequences only depend on which environments solve its body. *)
Lemma cons_body_iff : forall (P Q : fset) r,
  (forall s, Forall (holds Q s) (body r) <-> Forall (holds P s) (body r)) ->
  forall f, consequence Q r f <-> consequence P r f.
Proof.
  intros P Q r H f. unfold consequence. destruct (ragg r) as [e|].
  - assert (Hg : forall k v, agg_group Q r e k v <-> agg_group P r e k v).
    { intros k v. unfold agg_group.
      split; intros [s [Hb Hrest]]; exists s; (split; [apply (H s); exact Hb | exact Hrest]). }
    unfold agg_consequence. split.
    + intros [k [l [[v Hv] [Hs [Hmem Hf]]]]]. exists k, l.
      split; [exists v; apply (proj1 (Hg k v)); exact Hv |]. split; [exact Hs |]. split; [| exact Hf].
      intros w. split; intros Hw.
      * apply (proj1 (Hg k w)). apply (proj1 (Hmem w)). exact Hw.
      * apply (proj2 (Hmem w)). apply (proj2 (Hg k w)). exact Hw.
    + intros [k [l [[v Hv] [Hs [Hmem Hf]]]]]. exists k, l.
      split; [exists v; apply (proj2 (Hg k v)); exact Hv |]. split; [exact Hs |]. split; [| exact Hf].
      intros w. split; intros Hw.
      * apply (proj2 (Hg k w)). apply (proj1 (Hmem w)). exact Hw.
      * apply (proj2 (Hmem w)). apply (proj1 (Hg k w)). exact Hw.
  - unfold plain_consequence.
    split; intros [s [vs [Hall Hrest]]]; exists s, vs; (split; [apply (H s); exact Hall | exact Hrest]).
Qed.

Lemma pre_transfer : forall (P P0 : fset) r,
  (forall x ps vs, In (LPos x ps) (body r) -> P (x, vs) -> P0 (x, vs)) ->
  (forall x ps vs, In (LNeg x ps) (body r) -> P0 (x, vs) -> P (x, vs)) ->
  forall s pre post, body r = pre ++ post -> Forall (holds P s) pre -> Forall (holds P0 s) pre.
Proof.
  intros P P0 r Hpos Hneg s pre post Hb. apply body_transfer.
  - intros x ps vs Hl. apply (Hpos x ps vs). rewrite Hb. apply in_or_app. left. exact Hl.
  - intros x ps vs Hl. apply (Hneg x ps vs). rewrite Hb. apply in_or_app. left. exact Hl.
Qed.

Lemma sm_framed : forall ss (B M : fset), strata_model ss B M ->
  forall f, M f -> B f \/ In (fst f) (flat_map heads ss).
Proof.
  intros ss B M H. induction H as [B M HS | s ss B N1 M Hl Hm IH]; intros f Hf.
  - left. apply (proj2 (HS f)). exact Hf.
  - destruct (IH f Hf) as [H1 | H1]; [| right; simpl; apply in_or_app; right; exact H1].
    destruct Hl as [_ [_ [HF _]]]. destruct (HF f H1) as [Hb | Hh]; [left; exact Hb |].
    right. simpl. apply in_or_app. left. exact Hh.
Qed.

Lemma strat_later : forall here later s r x ps,
  forallb (strat_ok_rule here later) s = true -> In r s ->
  In (LPos x ps) (body r) \/ In (LNeg x ps) (body r) -> ~ In x later.
Proof.
  intros here later s r x ps H Hr Hl Hx. rewrite forallb_forall in H. specialize (H r Hr).
  unfold strat_ok_rule in H. rewrite forallb_forall in H. apply (proj2 (mem_In _ _)) in Hx.
  destruct Hl as [Hl | Hl]; specialize (H _ Hl); simpl in H; apply andb_true_iff in H as [H _];
    rewrite Hx in H; discriminate.
Qed.

(** ** Ticks on a cache *)

Section Cold.

Variable sp : cspec.
(** The loaded locators. *)
Variable L : rel -> list nat -> list value -> bool.

(** A fact no loaded locator covers. *)
Definition cold (f : fact) : Prop :=
  stored sp (fst f) = true /\ forall cs, In (fst f, cs) sp -> L (fst f) cs (floc cs (snd f)) = false.

(** Every literal of [r] over a stored relation is reached, in solutions
    over [P] of the literals before it, with a loaded locator. *)
Definition site_ok (P : fset) (r : rule) : Prop :=
  forall pre l post R ps, body r = pre ++ l :: post -> (l = LPos R ps \/ l = LNeg R ps) ->
    stored sp R = true ->
    exists cs, In (R, cs) sp /\ (forall c, In c cs -> nth c ps PWild <> PWild) /\
               forall s, Forall (holds P s) pre -> L R cs (ploc s cs ps) = true.

Lemma site_ok_pre : forall (P P0 : fset) r,
  (forall s pre post, body r = pre ++ post -> Forall (holds P s) pre -> Forall (holds P0 s) pre) ->
  site_ok P0 r -> site_ok P r.
Proof.
  intros P P0 r Ht Hs pre l post R ps Hb Hl Hst.
  destruct (Hs pre l post R ps Hb Hl Hst) as [cs [Hin [Hnw Hd]]].
  exists cs. split; [exact Hin | split; [exact Hnw |]].
  intros s Hpre. apply Hd. apply (Ht s pre (l :: post) Hb Hpre).
Qed.

(** The facts left out of the cache. *)
Variable C : fset.
Hypothesis C_cold : forall f, C f -> cold f.

Lemma cold_no_match : forall (P : fset) r pre l post R ps s vs,
  site_ok P r -> body r = pre ++ l :: post -> (l = LPos R ps \/ l = LNeg R ps) ->
  Forall (holds P s) pre -> C (R, vs) -> Forall2 (pmatch s) ps vs -> False.
Proof.
  intros P r pre l post R ps s vs Hsite Hb Hl Hpre Hc Hm.
  destruct (C_cold _ Hc) as [Hst Hall]. simpl in Hst, Hall.
  destruct (Hsite pre l post R ps Hb Hl Hst) as [cs [Hin [Hnw Hd]]].
  specialize (Hd s Hpre). rewrite (ploc_match s cs ps vs Hm Hnw) in Hd.
  rewrite (Hall cs Hin) in Hd. discriminate.
Qed.

(** The body of a rule has the same solutions over the cache [P] and over
    the whole [Q]: no literal is ever matched by a fact left out. *)
Lemma body_cold_go : forall (P Q : fset) r s,
  sub P Q -> (forall f, Q f -> P f \/ C f) -> site_ok P r ->
  forall post pre, body r = pre ++ post -> Forall (holds P s) pre ->
  (Forall (holds Q s) post <-> Forall (holds P s) post).
Proof.
  intros P Q r s Hsub Hor Hsite. induction post as [|l post IH]; intros pre Hb Hpre.
  - split; intros _; constructor.
  - assert (Hl : holds Q s l <-> holds P s l).
    { destruct l as [x ps|x ps|x e|e|x e]; simpl; try (split; intros H; exact H).
      - split.
        + intros [vs [Hq Hm]]. destruct (Hor _ Hq) as [Hp | Hc]; [exists vs; split; assumption |].
          exfalso. apply (cold_no_match P r pre (LPos x ps) post x ps s vs Hsite Hb (or_introl eq_refl) Hpre Hc Hm).
        + intros [vs [Hp Hm]]. exists vs. split; [apply Hsub; exact Hp | exact Hm].
      - split.
        + intros Hn [vs [Hp Hm]]. apply Hn. exists vs. split; [apply Hsub; exact Hp | exact Hm].
        + intros Hn [vs [Hq Hm]]. destruct (Hor _ Hq) as [Hp | Hc]; [apply Hn; exists vs; split; assumption |].
          apply (cold_no_match P r pre (LNeg x ps) post x ps s vs Hsite Hb (or_intror eq_refl) Hpre Hc Hm). }
    assert (Hb' : body r = (pre ++ [l]) ++ post) by (rewrite <- app_assoc; exact Hb).
    assert (Hpre' : holds P s l -> Forall (holds P s) (pre ++ [l])).
    { intros Hh. apply Forall_app. split; [exact Hpre | constructor; [exact Hh | constructor]]. }
    split; intros Hall; inversion Hall as [|? ? Hh Ht]; subst.
    + pose proof (proj1 Hl Hh) as Hh'. constructor; [exact Hh' |].
      apply (proj1 (IH (pre ++ [l]) Hb' (Hpre' Hh'))). exact Ht.
    + constructor; [apply (proj2 Hl); exact Hh |].
      apply (proj2 (IH (pre ++ [l]) Hb' (Hpre' Hh))). exact Ht.
Qed.

Lemma cons_cold : forall (P Q : fset) r,
  sub P Q -> (forall f, Q f -> P f \/ C f) -> site_ok P r ->
  forall f, consequence Q r f <-> consequence P r f.
Proof.
  intros P Q r Hsub Hor Hsite. apply cons_body_iff. intros s.
  apply (body_cold_go P Q r s Hsub Hor Hsite (body r) [] eq_refl). constructor.
Qed.

(** One stratum. *)
Lemma lm_cold : forall rs (B' B M' M : fset),
  neg_frozen rs ->
  (forall r, In r rs -> stored sp (head r) = false) ->
  (forall r, In r rs -> site_ok M' r) ->
  sub B' B -> (forall f, B f -> B' f \/ C f) -> sub C B ->
  least_model rs B' M' -> least_model rs B M ->
  sub M' M /\ (forall f, M f -> M' f \/ C f).
Proof.
  intros rs B' B M' M Hfz Hh Hsite HsB Hor HCB [HB' [HC' [HF' Hmin']]] [HB [HCl [HF Hmin]]].
  assert (H1 : forall f, M f -> M' f \/ C f).
  { set (N := fun f : fact => M' f \/ C f).
    assert (Hsub : sub M N).
    { apply Hmin.
      - intros f Hf. destruct (Hor f Hf) as [H | H]; [left; apply HB'; exact H | right; exact H].
      - intros r f Hr Hc. left. apply (HC' r f Hr).
        apply (proj1 (cons_cold M' N r (fun g Hg => or_introl Hg) (fun g Hg => Hg) (Hsite r Hr) f)).
        exact Hc.
      - intros f [Hf | Hf].
        + destruct (HF' f Hf) as [Hb | Hhd]; [left; apply HsB; exact Hb | right; exact Hhd].
        + left. apply HCB. exact Hf. }
    exact Hsub. }
  split; [| exact H1].
  set (X := fun f : fact => M' f /\ M f).
  assert (HX : sub M' X).
  { apply Hmin'.
    - intros f Hf. split; [apply HB'; exact Hf | apply HB; apply HsB; exact Hf].
    - intros r f Hr Hc.
      assert (Hfr : forall x ps vs,
                (In (LNeg x ps) (body r) \/ (ragg r <> None /\ In (LPos x ps) (body r))) ->
                M' (x, vs) -> X (x, vs)).
      { intros x ps vs Hl Hm. assert (Hb : B' (x, vs)).
        { destruct (HF' _ Hm) as [Hb | Hhd]; [exact Hb |]. exfalso. simpl in Hhd.
          exact (Hfz r x ps Hr Hl Hhd). }
        split; [exact Hm | apply HB; apply HsB; exact Hb]. }
      assert (HorX : forall g, M g -> X g \/ C g).
      { intros g Hg. destruct (H1 g Hg) as [H | H]; [left; split; assumption | right; exact H]. }
      assert (HsiteX : site_ok X r).
      { apply (site_ok_pre X M' r); [| apply Hsite; exact Hr].
        apply pre_transfer.
        - intros x ps vs _ Hx. exact (proj1 Hx).
        - intros x ps vs Hl Hm. apply (Hfr x ps vs); [left; exact Hl | exact Hm]. }
      split.
      + apply (HC' r f Hr). eapply consequence_transfer; [ | | | exact Hc].
        * intros x ps vs _ Hx. exact (proj1 Hx).
        * intros x ps vs Hl Hm. apply (Hfr x ps vs); [left; exact Hl | exact Hm].
        * intros Ha x ps vs Hl. split; [intros Hx; exact (proj1 Hx) | intros Hm].
          destruct Hl as [Hl | Hl].
          -- apply (Hfr x ps vs); [right; split; assumption | exact Hm].
          -- apply (Hfr x ps vs); [left; exact Hl | exact Hm].
      + apply (HCl r f Hr).
        apply (proj2 (cons_cold X M r (fun g Hg => proj2 Hg) HorX HsiteX f)). exact Hc.
    - intros f Hf. apply HF'. exact (proj1 Hf). }
  intros f Hf. exact (proj2 (HX f Hf)).
Qed.

(** The strata. *)
Lemma sm_cold : forall ss (B' M' : fset), strata_model ss B' M' -> forall (B M : fset),
  strata_model ss B M ->
  Forall neg_frozen ss -> strat_ok ss = true ->
  (forall r, In r (concat ss) -> stored sp (head r) = false) ->
  (forall r, In r (concat ss) -> site_ok M' r) ->
  sub B' B -> (forall f, B f -> B' f \/ C f) -> sub C B ->
  sub M' M /\ (forall f, M f -> M' f \/ C f).
Proof.
  intros ss B' M' H.
  induction H as [B' M' HS | s ss B' N1' M' Hl Hm IH];
    intros B M H2 Hfz Hso Hh Hsite HsB Hor HCB; inversion H2; subst.
  - match goal with Hs2 : same B M |- _ =>
      split;
      [ intros f Hf; apply (proj1 (Hs2 f)); apply HsB; apply (proj2 (HS f)); exact Hf
      | intros f Hf; apply (proj2 (Hs2 f)) in Hf; destruct (Hor f Hf) as [Hb | Hc];
        [left; apply (proj1 (HS f)); exact Hb | right; exact Hc] ]
    end.
  - inversion Hfz as [|? ? Hfz1 Hfz']; subst. simpl in Hso. apply andb_true_iff in Hso as [Hso1 Hso'].
    match goal with Hl2 : least_model s B ?N1, Hm2 : strata_model ss ?N1 M |- _ =>
      assert (Hst1 : sub N1' N1 /\ (forall f, N1 f -> N1' f \/ C f));
      [ apply (lm_cold s B' B N1' N1 Hfz1); [ | | exact HsB | exact Hor | exact HCB | exact Hl | exact Hl2]
      | destruct Hst1 as [Hs1 Ho1]; apply (IH N1 M Hm2 Hfz' Hso'); [ | | exact Hs1 | exact Ho1 | ] ]
    end.
    + intros r Hr. apply Hh. simpl. apply in_or_app. left. exact Hr.
    + intros r Hr. apply (site_ok_pre N1' M' r); [| apply Hsite; simpl; apply in_or_app; left; exact Hr].
      apply pre_transfer.
      * intros x ps vs _ Hx. apply (strata_model_sub _ _ _ Hm). exact Hx.
      * intros x ps vs Hlit Hx. destruct (sm_framed _ _ _ Hm _ Hx) as [Hn | Hlater]; [exact Hn |].
        exfalso. simpl in Hlater.
        exact (strat_later _ _ s r x ps Hso1 Hr (or_intror Hlit) Hlater).
    + intros r Hr. apply Hh. simpl. apply in_or_app. right. exact Hr.
    + intros r Hr. apply Hsite. simpl. apply in_or_app. right. exact Hr.
    + match goal with Hl2 : least_model s B _ |- _ =>
        intros f Hf; destruct Hl2 as [HBN _]; apply HBN; apply HCB; exact Hf
      end.
Qed.

(** The carry-over rule of a stored relation: it carries every cold fact
    of its relation, and otherwise does over the whole what it does over
    the cache. [d] is the cached tick's final database. *)
Lemma keep_cold : forall D (M1 M2 : fset) d r,
  keeps sp r = true -> check_rule D r = true ->
  (forall R cs v, In (R, cs, v) (rule_dems D sp d r) -> L R cs v = true) ->
  same M2 (in_db d) ->
  sub M2 M1 -> (forall f, M1 f -> M2 f \/ C f) -> sub C M1 ->
  (forall f, C f -> exists ts, cols D (fst f) = Some ts /\ check_values (snd f) ts = true) ->
  forall f, consequence M1 r f <-> consequence M2 r f \/ (C f /\ fst f = head r).
Proof.
  intros D M1 M2 d r Hk Hc Hdem Hsame Hsub Hor HCM Hty f.
  pose proof Hk as Hk0. unfold keeps in Hk. apply andb_true_iff in Hk as [Hst Hk].
  destruct (keep_vars r) as [xs|] eqn:Hkv; [| discriminate].
  destruct (keep_shape r xs Hkv) as [Hagg [Hb [Ha Hnd]]].
  rewrite forallb_forall in Hk.
  unfold rule_dems in Hdem. rewrite Hk0, Hkv in Hdem.
  (* an instance of the rule: the fact it reads, and its [not] literals *)
  assert (Hinst : forall (P : fset) s vs,
            Forall (holds P s) (body r) -> eval_exprs s (head_args r) = Some vs ->
            P (head r, vs) /\ Forall2 (fun x v => lookup s x = Some v) xs vs /\
            Forall (holds P s) (tl (body r))).
  { intros P s vs Hall Hvs. rewrite Hb in Hall. inversion Hall as [|? ? Hh Ht]; subst.
    simpl in Hh. destruct Hh as [ws [Hw Hm]]. apply pmatch_vars_inv in Hm.
    rewrite Ha, (eval_exprs_vars xs ws s Hm) in Hvs. injection Hvs as <-.
    repeat split; assumption. }
  assert (Hmk : forall (P : fset) s vs,
            P (head r, vs) -> Forall2 (fun x v => lookup s x = Some v) xs vs ->
            Forall (holds P s) (tl (body r)) -> consequence P r (head r, vs)).
  { intros P s vs Hp Hlk Hnegs. unfold consequence. rewrite Hagg. exists s, vs.
    split; [| split; [rewrite Ha; apply eval_exprs_vars; exact Hlk | reflexivity]].
    rewrite Hb. constructor; [| exact Hnegs]. simpl. exists vs. split; [exact Hp |].
    apply pmatch_vars. exact Hlk. }
  (* the [not] literals read relations that are not stored *)
  assert (Hneg : forall l, In l (tl (body r)) -> exists N qs cs js,
            l = LNeg N qs /\ stored sp N = false /\ kpick sp (head r) xs qs = Some (cs, js)).
  { intros l Hl. specialize (Hk l Hl). destruct l as [x ps|N qs|x e|e|x e]; simpl in Hk; try discriminate.
    apply andb_true_iff in Hk as [Hn Hp]. apply negb_true_iff in Hn.
    destruct (kpick sp (head r) xs qs) as [[cs js]|] eqn:Hkp; [| discriminate].
    exists N, qs, cs, js. repeat split; assumption. }
  assert (Hnc : forall N ws, stored sp N = false -> M1 (N, ws) -> M2 (N, ws)).
  { intros N ws HN Hm. destruct (Hor _ Hm) as [H | H]; [exact H |].
    destruct (C_cold _ H) as [Hs _]. simpl in Hs. congruence. }
  split.
  - intros Hcons. unfold consequence in Hcons. rewrite Hagg in Hcons.
    destruct Hcons as [s [vs [Hall [Hvs Hf]]]]. subst f.
    destruct (Hinst M1 s vs Hall Hvs) as [Hp [Hlk Hnegs]].
    destruct (Hor _ Hp) as [Hp2 | Hpc]; [left | right; split; [exact Hpc | reflexivity]].
    apply (Hmk M2 s vs Hp2 Hlk). rewrite Forall_forall in *. intros l Hl.
    destruct (Hneg l Hl) as [N [qs [cs [js [-> _]]]]]. specialize (Hnegs _ Hl). simpl in *.
    intros [ws [Hw Hm]]. apply Hnegs. exists ws. split; [apply Hsub; exact Hw | exact Hm].
  - intros [Hcons | [Hcf Hfh]].
    + unfold consequence in Hcons. rewrite Hagg in Hcons.
      destruct Hcons as [s [vs [Hall [Hvs Hf]]]]. subst f.
      destruct (Hinst M2 s vs Hall Hvs) as [Hp [Hlk Hnegs]].
      apply (Hmk M1 s vs (Hsub _ Hp) Hlk). rewrite Forall_forall in *. intros l Hl.
      destruct (Hneg l Hl) as [N [qs [cs [js [-> [HN _]]]]]]. specialize (Hnegs _ Hl). simpl in *.
      intros [ws [Hw Hm]]. apply Hnegs. exists ws. split; [apply (Hnc N ws HN Hw) | exact Hm].
    + destruct f as [x vs]. simpl in Hfh. subst x.
      destruct (Hty _ Hcf) as [ts [Hts Hv]]. simpl in Hts, Hv.
      assert (Hlen : length xs = length vs).
      { unfold check_rule in Hc. rewrite Hb in Hc. simpl in Hc. rewrite Hts in Hc.
        destruct (check_pats [] (map PVar xs) ts) as [G1|] eqn:Hcp;
          [| destruct (find_decl D (head r)); discriminate].
        apply check_pats_length in Hcp. apply check_values_length in Hv.
        rewrite length_map in Hcp. lia. }
      pose proof (lookup_combine xs vs Hnd Hlen) as Hlk.
      apply (Hmk M1 (combine xs vs) vs (HCM _ Hcf) Hlk). rewrite Forall_forall. intros l Hl.
      destruct (Hneg l Hl) as [N [qs [cs [js [-> [HN Hkp]]]]]]. simpl.
      intros [ws [Hw Hm]]. apply (Hnc N ws HN) in Hw. apply (proj1 (Hsame _)) in Hw. unfold in_db in Hw.
      destruct (kpick_spec sp (head r) xs qs cs js Hkp) as [Hsp Hkx].
      destruct (C_cold _ Hcf) as [_ Hall]. simpl in Hall.
      assert (Hd : L (head r) cs (map (fun i => nth i ws VUnit) js) = true).
      { apply Hdem. apply in_flat_map. exists (LNeg N qs). split; [exact Hl |].
        unfold neg_dems. rewrite Hkp. apply in_flat_map. exists (N, ws). split; [exact Hw |].
        simpl. rewrite String.eqb_refl. left. reflexivity. }
      assert (Heq : map (fun i => nth i ws VUnit) js = floc cs vs).
      { unfold floc. pose proof (kidx_spec xs qs cs js Hkx) as HF. clear - HF Hm Hlk.
        induction HF as [|c i cs js [x [Hxc Hqi]] _ IH]; simpl; [reflexivity |]. f_equal; [| exact IH].
        destruct (Forall2_nth_error_l _ _ _ _ _ Hm Hqi) as [w [Hwi Hpw]]. simpl in Hpw.
        destruct (Forall2_nth_error_l _ _ _ _ _ Hlk Hxc) as [v [Hvc Hpv]].
        rewrite (nth_error_nth_d ws i w VUnit Hwi), (nth_error_nth_d vs c v VUnit Hvc). congruence. }
      rewrite Heq, (Hall cs Hsp) in Hd. discriminate.
Qed.

End Cold.

(** ** What the computed demands give *)

Lemma sites_site_ok : forall D sp L d r,
  sites_okb D sp r = true ->
  (forall R cs v, In (R, cs, v) (flat_map (site_dems D sp d) (lit_sites sp [] (body r))) -> L R cs v = true) ->
  site_ok sp L (in_db d) r.
Proof.
  intros D sp L d r Hok Hdem pre l post R ps Hb Hl Hst.
  pose proof (lit_sites_in sp pre (body r) [] l post R ps Hb Hl Hst) as Hin. simpl in Hin.
  unfold sites_okb in Hok. rewrite forallb_forall in Hok. pose proof (Hok _ Hin) as Hs.
  unfold site_okb in Hs. cbv beta iota in Hs.
  destruct (check_body D [] pre) as [G|] eqn:Hcb; [| discriminate].
  destruct (pick sp G R ps) as [cs|] eqn:Hpk; [| discriminate].
  destruct (pick_spec sp G R ps cs Hpk) as [Hsp Hbd].
  exists cs. split; [exact Hsp | split].
  - intros c Hc. apply (loc_bound_nw G ps cs c Hbd Hc).
  - intros s Hpre.
    destruct (eval_body_complete pre D [] G [] d s Hcb dom_eq_nil (agree_nil [] s) Hpre) as [E [HE HA]].
    rewrite <- (ploc_agree G E s cs ps HA Hbd).
    apply Hdem. apply in_flat_map. exists (pre, R, ps). split; [exact Hin |].
    unfold site_dems. cbv beta iota. rewrite Hcb, Hpk. apply in_map_iff. exists E. split; [reflexivity | exact HE].
Qed.

Lemma site_ok_same : forall sp L (P P0 : fset) r, same P P0 -> site_ok sp L P0 r -> site_ok sp L P r.
Proof.
  intros sp L P P0 r HS. apply site_ok_pre. intros s pre post _. apply body_transfer.
  - intros x ps vs _ Hx. apply (proj1 (HS _)). exact Hx.
  - intros x ps vs _ Hx. apply (proj2 (HS _)). exact Hx.
Qed.

(** ** The theorems *)

Theorem cold_tick : forall fuel fuel2 p sp L st st2 inp st' out d2 st2' out2,
  wf_prog p = true -> cold_ok p sp = true -> db_ok (decls p) st ->
  (forall f, In f st2 -> In f st) ->
  (forall f, In f st -> ~ In f st2 -> cold sp L f) ->
  tick fuel p st inp = Some (st', out) ->
  tick_d fuel2 p st2 inp = Some (d2, (st2', out2)) ->
  (forall R cs v, In (R, cs, v) (demands p sp d2) -> L R cs v = true) ->
  same (in_db out) (in_db out2) /\
  (forall f, In f st' <-> In f st2' \/ (In f st /\ ~ In f st2)).
Proof.
  intros fuel fuel2 p sp L st st2 inp st' out d2 st2' out2 Hwf Hok Hst Hsub Hcold Ht1 Ht2 Hdem.
  destruct (cold_ok_parts p sp Hok) as [Hsp [Hstr Hnext]].
  destruct (tick_d_run _ _ _ _ _ _ _ Ht2) as [Hrun2 [_ Ht2']].
  destruct (tick_correct fuel p st inp st' out Hwf Ht1) as [M1 [Hm1 [Ho1 Hs1]]].
  destruct (tick_correct fuel2 p st2 inp st2' out2 Hwf Ht2') as [M2 [Hm2 [Ho2 Hs2]]].
  assert (Hd2 : strata_model (strata p) (fun f => In f inp \/ In f st2) (in_db d2)).
  { eapply strata_model_base; [| eapply run_strata_model; [apply (wf_strata_ok p Hwf) | exact Hrun2]].
    intros f. unfold in_db. split.
    - intros Hf. apply in_add_facts in Hf. exact Hf.
    - intros [Hf | Hf]; [apply add_facts_in | apply add_facts_keep]; exact Hf. }
  pose proof (strata_model_unique _ _ _ _ Hm2 Hd2) as Hsame.
  set (C := fun f : fact => In f st /\ ~ In f st2).
  assert (HC : forall f, C f -> cold sp L f) by (intros f [H1 H2]; apply Hcold; assumption).
  assert (Hall : forall r, In r (concat (strata p) ++ next_rules p) ->
            forall R cs v, In (R, cs, v) (rule_dems (decls p) sp d2 r) -> L R cs v = true).
  { intros r Hr R cs v Hin. apply Hdem. unfold demands. apply in_flat_map. exists r. split; assumption. }
  assert (Hsite : forall r, In r (concat (strata p) ++ next_rules p) -> keeps sp r = false ->
            sites_okb (decls p) sp r = true -> site_ok sp L M2 r).
  { intros r Hr Hkf Hsok. apply (site_ok_same sp L M2 (in_db d2) r Hsame).
    apply (sites_site_ok (decls p) sp L d2 r Hsok). intros R cs v Hin.
    apply (Hall r Hr). unfold rule_dems. rewrite Hkf. exact Hin. }
  assert (Hmodels : sub M2 M1 /\ (forall f, M1 f -> M2 f \/ C f)).
  { apply (sm_cold sp L C HC (strata p) _ M2 Hm2 _ M1 Hm1).
    - eapply Forall_impl; [| apply (wf_strata_ok p Hwf)]. intros s [_ Hn]. exact Hn.
    - unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf. apply Hwf.
    - intros r Hr. apply Hstr. exact Hr.
    - intros r Hr. destruct (Hstr r Hr) as [Hh Hsok].
      apply Hsite; [apply in_or_app; left; exact Hr | | exact Hsok].
      unfold keeps. rewrite Hh. reflexivity.
    - intros f [Hf | Hf]; [left; exact Hf | right; apply Hsub; exact Hf].
    - intros f [Hf | Hf]; [left; left; exact Hf |].
      destruct (in_dec fact_eq_dec f st2) as [Hi | Hn]; [left; right; exact Hi | right; split; assumption].
    - intros f [Hf _]. right. exact Hf. }
  destruct Hmodels as [HM21 HM12].
  assert (HCM : sub C M1).
  { intros f [Hf _]. apply (strata_model_sub _ _ _ Hm1). right. exact Hf. }
  assert (Hty : forall f, C f -> exists ts, cols (decls p) (fst f) = Some ts /\ check_values (snd f) ts = true).
  { intros f [Hf _]. apply Hst. exact Hf. }
  (* each next rule, over the whole and over the cache *)
  assert (Hrule : forall r f, In r (next_rules p) ->
            (consequence M1 r f <-> consequence M2 r f \/ (keeps sp r = true /\ C f /\ fst f = head r))).
  { intros r f Hr. destruct (keeps sp r) eqn:Hk.
    - pose proof (keep_cold sp L C HC (decls p) M1 M2 d2 r Hk (next_checked p r Hwf Hr)
                    (Hall r (in_or_app _ _ _ (or_intror Hr))) Hsame HM21 HM12 HCM Hty f) as Hkc.
      split.
      + intros Hc. destruct (proj1 Hkc Hc) as [H | [H1 H2]]; [left; exact H | right; split; [reflexivity | split; assumption]].
      + intros [H | [_ [H1 H2]]]; apply (proj2 Hkc); [left; exact H | right; split; assumption].
    - destruct (Hnext r Hr) as [Hk' | Hsok]; [congruence |].
      pose proof (cons_cold sp L C HC M2 M1 r HM21 HM12
                    (Hsite r (in_or_app _ _ _ (or_intror Hr)) Hk Hsok) f) as Hcc.
      split.
      + intros Hc. left. apply (proj1 Hcc). exact Hc.
      + intros [H | [H _]]; [apply (proj2 Hcc); exact H | discriminate]. }
  split.
  - (* the outputs *)
    intros f. unfold in_db. split; intros Hf.
    + apply Ho1 in Hf as [Hf Hro]. apply Ho2. split; [| exact Hro].
      destruct (HM12 f Hf) as [H | H]; [exact H |]. exfalso.
      destruct (HC f H) as [Hsf _]. destruct (stored_in sp _ Hsf) as [cs Hin].
      destruct (Hsp _ _ Hin) as [Hcs _]. rewrite (cstate_not_output _ f Hcs) in Hro. discriminate.
    + apply Ho2 in Hf as [Hf Hro]. apply Ho1. split; [apply HM21; exact Hf | exact Hro].
  - (* the next state *)
    intros f. split.
    + intros Hf. apply Hs1 in Hf as [r [Hr Hc]].
      destruct (proj1 (Hrule r f Hr) Hc) as [H | [_ [H _]]]; [left; apply Hs2; exists r; split; assumption | right; exact H].
    + intros [Hf | Hf].
      * apply Hs2 in Hf as [r [Hr Hc]]. apply Hs1. exists r. split; [exact Hr |].
        apply (proj2 (Hrule r f Hr)). left. exact Hc.
      * destruct (HC f Hf) as [Hsf _]. destruct (stored_in sp _ Hsf) as [cs Hin].
        destruct (Hsp _ _ Hin) as [_ [r [Hr [Hh Hk]]]].
        apply Hs1. exists r. split; [exact Hr |].
        apply (proj2 (Hrule r f Hr)). right. split; [exact Hk | split; [exact Hf | symmetry; exact Hh]].
Qed.

(** The cache, against the whole state. *)
Definition cold_inv (sp : cspec) (L : rel -> list nat -> list value -> bool) (st m : db) : Prop :=
  (forall f, In f m -> In f st) /\ (forall f, In f st -> ~ In f m -> cold sp L f).

Theorem cold_tick_inv : forall fuel fuel2 p sp L st st2 inp st' out d2 st2' out2,
  wf_prog p = true -> cold_ok p sp = true -> db_ok (decls p) st ->
  cold_inv sp L st st2 ->
  tick fuel p st inp = Some (st', out) ->
  tick_d fuel2 p st2 inp = Some (d2, (st2', out2)) ->
  (forall R cs v, In (R, cs, v) (demands p sp d2) -> L R cs v = true) ->
  cold_inv sp L st' st2'.
Proof.
  intros fuel fuel2 p sp L st st2 inp st' out d2 st2' out2 Hwf Hok Hst [Hsub Hcold] Ht1 Ht2 Hdem.
  destruct (cold_tick fuel fuel2 p sp L st st2 inp st' out d2 st2' out2 Hwf Hok Hst Hsub Hcold Ht1 Ht2 Hdem)
    as [_ Hn].
  split.
  - intros f Hf. apply (proj2 (Hn f)). left. exact Hf.
  - intros f Hf Hnf. destruct (proj1 (Hn f) Hf) as [H | [H1 H2]]; [contradiction | apply Hcold; assumption].
Qed.

(** Taking out of the store what the cached tick dropped, and putting in
    what it made, gives the next state of the whole. *)
Theorem cold_store : forall fuel fuel2 p sp L st st2 inp st' out d2 st2' out2,
  wf_prog p = true -> cold_ok p sp = true -> db_ok (decls p) st ->
  cold_inv sp L st st2 ->
  tick fuel p st inp = Some (st', out) ->
  tick_d fuel2 p st2 inp = Some (d2, (st2', out2)) ->
  (forall R cs v, In (R, cs, v) (demands p sp d2) -> L R cs v = true) ->
  forall f, In f st' <-> (In f st /\ ~ (In f st2 /\ ~ In f st2')) \/ In f st2'.
Proof.
  intros fuel fuel2 p sp L st st2 inp st' out d2 st2' out2 Hwf Hok Hst [Hsub Hcold] Ht1 Ht2 Hdem f.
  destruct (cold_tick fuel fuel2 p sp L st st2 inp st' out d2 st2' out2 Hwf Hok Hst Hsub Hcold Ht1 Ht2 Hdem)
    as [_ Hn].
  split.
  - intros Hf. destruct (proj1 (Hn f) Hf) as [H | [H1 H2]]; [right; exact H | left].
    split; [exact H1 | intros [H _]; contradiction].
  - intros [[H1 H2] | H]; [| apply (proj2 (Hn f)); left; exact H].
    apply (proj2 (Hn f)).
    destruct (in_dec fact_eq_dec f st2) as [Hi | Hni]; [| right; split; assumption].
    destruct (in_dec fact_eq_dec f st2') as [Hi' | Hni']; [left; exact Hi' |].
    exfalso. apply H2. split; assumption.
Qed.

(** Loading a locator: every stored fact with that value joins the cache. *)
Theorem cold_inv_fetch : forall sp (L L' : rel -> list nat -> list value -> bool) st m m' R cs v,
  cold_inv sp L st m ->
  (forall f, In f m' <-> In f m \/ (In f st /\ fst f = R /\ floc cs (snd f) = v)) ->
  (forall R' cs' v', L' R' cs' v' = true -> L R' cs' v' = true \/ (R' = R /\ cs' = cs /\ v' = v)) ->
  cold_inv sp L' st m'.
Proof.
  intros sp L L' st m m' R cs v [Hsub Hcold] Hm' HL'. split.
  - intros f Hf. destruct (proj1 (Hm' f) Hf) as [H | [H _]]; [apply Hsub; exact H | exact H].
  - intros f Hf Hnf.
    assert (Hnm : ~ In f m) by (intros H; apply Hnf; apply (proj2 (Hm' f)); left; exact H).
    destruct (Hcold f Hf Hnm) as [Hs Hall]. split; [exact Hs |].
    intros cs' Hin. destruct (L' (fst f) cs' (floc cs' (snd f))) eqn:He; [| reflexivity].
    destruct (HL' _ _ _ He) as [H | [H1 [H2 H3]]].
    + rewrite (Hall cs' Hin) in H. discriminate.
    + exfalso. apply Hnf. apply (proj2 (Hm' f)). right. subst cs'. repeat split; assumption.
Qed.

(** Dropping facts from the cache, with every locator that covered them. *)
Theorem cold_inv_evict : forall sp (L L' : rel -> list nat -> list value -> bool) st m m',
  cold_inv sp L st m ->
  (forall f, In f m' -> In f m) ->
  (forall R cs v, L' R cs v = true -> L R cs v = true) ->
  (forall f, In f m -> ~ In f m' -> cold sp L' f) ->
  cold_inv sp L' st m'.
Proof.
  intros sp L L' st m m' [Hsub Hcold] Hm' HL' Hev. split.
  - intros f Hf. apply Hsub. apply Hm'. exact Hf.
  - intros f Hf Hnf. destruct (in_dec fact_eq_dec f m) as [Hi | Hni]; [apply Hev; assumption |].
    destruct (Hcold f Hf Hni) as [Hs Hall]. split; [exact Hs |].
    intros cs Hin. destruct (L' (fst f) cs (floc cs (snd f))) eqn:He; [| reflexivity].
    pose proof (HL' _ _ _ He) as H1. rewrite (Hall cs Hin) in H1. discriminate.
Qed.
