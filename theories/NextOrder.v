(** * The literal order of compiled next rules

    A next rule that keeps no facts ([Incr.np_gens], and a keep rule's
    candidate rules [Incr.cand_rules]) is compiled once per program and
    evaluated on every tick that changes what it reads. Compiled in body
    order, [next purchase(o, c, s, a) :- purchase(o, c, s, _), revised(o, a)]
    scans every purchase and probes the request's one [revised] row for each;
    read [revised] first, it looks the one purchase up by its first key.

    [ord_rule] picks such an order: greedily, the cheapest literal that can
    run next ([ord_score]: a ready filter, then a first-key lookup of an
    indexed relation, then a scan of a relation that is not state, then a
    scan of state), and keeps it only when it scans fewer state relations
    without a key ([ord_scans]) and the declarations type both orders
    ([check_rule]). The order is a performance choice only: on any relation
    map that is well formed ([rm_wf]) and has each relation's facts under its
    name ([keyed]), a rule and its reordered form give the same facts
    ([ord_rule_iff]), because the meaning of a typed rule does not depend on
    the order of its body ([Semantics.apply_rule_iff], [consequence_body]).
    Outputs that are normalized are therefore equal lists ([ord_out_norm]). *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted Sorting.Permutation SetoidList.
From OC Require Import Types Order Expr Rules Safety Semantics Incr IncrProof Plan IvmTick.
Import ListNotations.

(** ** Choosing an order *)

(** The variables an expression reads, apart from those it binds itself. *)
Fixpoint ord_reads (bd : list string) (e : expr) : list string :=
  match e with
  | EVar x => if mem x bd then [] else [x]
  | EConst _ _ | ENil _ => []
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => ord_reads bd a
  | EBin _ a b | EPair a b | ECons a b => ord_reads bd a ++ ord_reads bd b
  | ECase a x l y r => ord_reads bd a ++ ord_reads (x :: bd) l ++ ord_reads (y :: bd) r
  | EIf c a b => ord_reads bd c ++ ord_reads bd a ++ ord_reads bd b
  | ELet x a b => ord_reads bd a ++ ord_reads (x :: bd) b
  | EFold l i x acc b => ord_reads bd l ++ ord_reads bd i ++ ord_reads (x :: acc :: bd) b
  end.

Definition ord_ready (xs B : list string) : bool := forallb (fun x => mem x B) xs.

Definition ord_state (D : list reldecl) (r : rel) : bool :=
  match find_decl D r with Some d => match rrole d with State => true | _ => false end | None => false end.

(** What running a literal next costs, roughly, with the variables [B]
    bound ([None]: it cannot run yet). [ixr]: the relations with a first-key
    index in the map the rules read. *)
Definition ord_score (D : list reldecl) (ixr : list rel) (B : list string) (l : literal) : option nat :=
  match l with
  | LPos r ps => Some (if first_bound B ps && mem r ixr then 1 else if ord_state D r then 3 else 2)
  | LNeg _ ps => if ord_ready (pat_vars ps) B then Some 0 else None
  | LGuard e | LBind _ e => if ord_ready (ord_reads [] e) B then Some 0 else None
  | LIn _ e => if ord_ready (ord_reads [] e) B then Some 2 else None
  end.

Definition ord_binds (B : list string) (l : literal) : list string :=
  match l with
  | LPos _ ps => pat_vars ps ++ B
  | LBind x _ | LIn x _ => x :: B
  | _ => B
  end.

(** The position of the first literal of least score. *)
Fixpoint ord_best (D : list reldecl) (ixr : list rel) (B : list string) (i : nat) (ls : list literal)
    (acc : option (nat * nat)) : option (nat * nat) :=
  match ls with
  | [] => acc
  | l :: ls' =>
      let acc' := match ord_score D ixr B l, acc with
                  | Some s, Some (_, s0) => if Nat.ltb s s0 then Some (i, s) else acc
                  | Some s, None => Some (i, s)
                  | None, _ => acc
                  end in
      ord_best D ixr B (S i) ls' acc'
  end.

Fixpoint remove_at {A} (i : nat) (l : list A) : list A :=
  match i, l with
  | _, [] => []
  | O, _ :: t => t
  | S j, h :: t => h :: remove_at j t
  end.

Fixpoint ord_go (fuel : nat) (D : list reldecl) (ixr : list rel) (B : list string) (ls : list literal) : list literal :=
  match fuel with
  | O => ls
  | S n =>
      match ord_best D ixr B 0 ls None with
      | Some (i, _) =>
          match nth_error ls i with
          | Some l => l :: ord_go n D ixr (ord_binds B l) (remove_at i ls)
          | None => ls
          end
      | None => ls
      end
  end.

Definition ord_body (D : list reldecl) (ixr : list rel) (ls : list literal) : list literal :=
  ord_go (length ls) D ixr [] ls.

(** The state relations a body scans without a first key. *)
Fixpoint ord_scans (D : list reldecl) (ixr : list rel) (B : list string) (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | l :: ls' =>
      match l with
      | LPos r ps => if ord_state D r && negb (first_bound B ps && mem r ixr) then 1 else 0
      | _ => 0
      end + ord_scans D ixr (ord_binds B l) ls'
  end.

Definition ord_with (r : rule) (bs : list literal) : rule := mkRuleA (head r) (head_args r) (rwhen r) bs (ragg r).

(** The rule with its body reordered, when that scans less state and both
    orders type. *)
Definition ord_rule (D : list reldecl) (ixr : list rel) (r : rule) : rule :=
  let bs := ord_body D ixr (body r) in
  if Nat.ltb (ord_scans D ixr [] bs) (ord_scans D ixr [] (body r)) && check_rule D r && check_rule D (ord_with r bs)
  then ord_with r bs else r.

(** ** The order is a permutation *)

Lemma remove_at_perm : forall {A} i (l : list A) x, nth_error l i = Some x -> Permutation l (x :: remove_at i l).
Proof.
  intros A. induction i as [|i IH]; intros [|h t] x H; cbn in H; try discriminate.
  - injection H as ->. reflexivity.
  - cbn [remove_at]. apply IH in H. eapply perm_trans; [apply perm_skip, H |]. apply perm_swap.
Qed.

Lemma ord_go_perm : forall fuel D ixr B ls, Permutation ls (ord_go fuel D ixr B ls).
Proof.
  induction fuel as [|n IH]; intros D ixr B ls; cbn [ord_go]; [reflexivity |].
  destruct (ord_best D ixr B 0 ls None) as [[i s]|]; [| reflexivity].
  destruct (nth_error ls i) as [l|] eqn:E; [| reflexivity].
  eapply perm_trans; [apply (remove_at_perm i ls l E) |]. apply perm_skip, IH.
Qed.

Lemma ord_body_perm : forall D ixr ls, Permutation ls (ord_body D ixr ls).
Proof. intros. apply ord_go_perm. Qed.

(** ** The meaning of a rule does not depend on its body's order *)

Lemma forall_perm : forall {A} (P : A -> Prop) l l', Permutation l l' -> (Forall P l <-> Forall P l').
Proof.
  intros A P l l' H. rewrite !Forall_forall. split; intros F x Hx; apply F.
  - apply (Permutation_in x (Permutation_sym H) Hx).
  - apply (Permutation_in x H Hx).
Qed.

Lemma consequence_body : forall P r bs, Permutation (body r) bs ->
  forall f, consequence P r f <-> consequence P (ord_with r bs) f.
Proof.
  intros P r bs Hp f. unfold consequence, ord_with. cbn [ragg head head_args body].
  assert (Hb : forall s, Forall (holds P s) (body r) <-> Forall (holds P s) bs) by (intros s; apply forall_perm, Hp).
  destruct (ragg r) as [e|].
  - assert (G : forall k v, agg_group P r e k v <-> agg_group P (mkRuleA (head r) (head_args r) (rwhen r) bs (Some e)) e k v).
    { intros k v. unfold agg_group. cbn [body head_args]. split; intros [s [H1 H2]]; exists s; (split; [apply Hb, H1 | exact H2]). }
    unfold agg_consequence. cbn [head]. split.
    + intros [k [l [[v Hv] [Hs [Hl Hf]]]]]. exists k, l. split; [exists v; apply G, Hv |].
      split; [exact Hs |]. split; [intros w; rewrite Hl; apply G | exact Hf].
    + intros [k [l [[v Hv] [Hs [Hl Hf]]]]]. exists k, l. split; [exists v; apply G, Hv |].
      split; [exact Hs |]. split; [intros w; rewrite Hl; symmetry; apply G | exact Hf].
  - unfold plain_consequence. cbn [body head head_args].
    split; intros [s [vs [H1 H2]]]; exists s, vs; (split; [apply Hb, H1 | exact H2]).
Qed.

(** ** A map as a database *)

(** The relations a map has entries for. *)
Definition map_rels (m : rmap) : list rel :=
  flat_map (fun kv : value * rentry => match fst kv with VStr r => [r] | _ => [] end) (RMap.elements m).

Lemma findA_some : forall {B} (f : value -> bool) (l : list (value * B)) e,
  findA f l = Some e -> exists k, In (k, e) l /\ f k = true.
Proof.
  intros B f. induction l as [|[k b] l IH]; intros e H; cbn in H; [discriminate |].
  destruct (f k) eqn:E.
  - injection H as <-. exists k. split; [left; reflexivity | exact E].
  - destruct (IH e H) as [k' [I F]]. exists k'. split; [right; exact I | exact F].
Qed.

Lemma map_rels_in : forall m r e, RMap.find (VStr r) m = Some e -> In r (map_rels m).
Proof.
  intros m r e H. rewrite RMapF.elements_o in H. apply findA_some in H as [k [I F]].
  unfold RMapF.eqb in F. destruct (RMap.E.eq_dec (VStr r) k) as [Q|]; [| discriminate].
  unfold RMap.E.eq, RelKeyOTF.eq in Q. subst k.
  unfold map_rels. apply in_flat_map. exists (VStr r, e). split; [exact I | left; reflexivity].
Qed.

Lemma rm_ok_self : forall m, rm_wf m -> keyed m -> rm_ok m (db_of m (map_rels m)).
Proof.
  intros m W K. apply agree_rm_ok; [exact W |]. intros r f _. rewrite db_of_in. split.
  - intros H. split; [| apply (K r f H)]. exists r. split; [| exact H].
    unfold rm_get in H. destruct (RMap.find (VStr r) m) as [e|] eqn:E; [| destruct H].
    exact (map_rels_in m r e E).
  - intros [[x [_ H]] Hr]. pose proof (K x f H) as Hx. rewrite <- Hr, Hx. exact H.
Qed.

(** ** Reordered rules compute the same facts *)

Theorem ord_rule_iff : forall D ixr r m f, rm_wf m -> keyed m ->
  In f (flat_out m (ord_rule D ixr r)) <-> In f (flat_out m r).
Proof.
  intros D ixr r m f W K. unfold ord_rule. cbv zeta.
  destruct (Nat.ltb _ _ && check_rule D r && check_rule D (ord_with r (ord_body D ixr (body r)))) eqn:E; [| reflexivity].
  apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [_ C1].
  assert (Hm : rm_ok m (db_of m (map_rels m))) by (apply rm_ok_self; assumption).
  rewrite !(flat_out_iff m _ _ f Hm), !rule_out_iff.
  rewrite (apply_rule_iff D _ _ f C2), (apply_rule_iff D _ _ f C1).
  symmetry. apply consequence_body, ord_body_perm.
Qed.

Theorem ord_out_norm : forall D ixr m rs, rm_wf m -> keyed m ->
  norm (flat_map (plan_out m) (map (fun r => compile_rule (ord_rule D ixr r)) rs)) =
  norm (flat_map (plan_out m) (map compile_rule rs)).
Proof.
  intros D ixr m rs W K. apply fsorted_unique; [apply norm_spec | apply norm_spec |].
  intros f. rewrite !(proj1 (norm_spec _)), !flat_map_map, !in_flat_map. split.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite plan_out_eq in Hf |- *. apply (ord_rule_iff D ixr r m f W K), Hf.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite plan_out_eq in Hf |- *. apply (ord_rule_iff D ixr r m f W K), Hf.
Qed.

Print Assumptions ord_out_norm.

(** * The literal order of compiled stratum rules

    A view or output rule (a nonrecursive stratum's, run on relation ids by
    [IdMap.istratum]) is compiled once per program and evaluated whenever
    its stratum is dirty. Written big relation first,
    [bought(r, o, n) :- purchase(o, c, p), product(p, n), customer(c, _), lookup(r, c)]
    scans every purchase for each request; with the request read first,
    [customer] is looked up by its key and [purchase] by its bound customer
    column (through a secondary index, [SecondaryIndex], as a relation the
    next rules define).

    [sord_rule] picks such an order greedily ([sord_score]: a ready filter,
    a first-key lookup of an indexed relation, a scan of an input, a lookup
    of a next-rule relation by some bound column, any other scan), and keeps
    it only when fewer of its positive literals read a relation slowly
    ([sord_slow]: neither an input, nor through a first-key index, nor a
    next-rule relation with a bound column), every relation the new order
    looks up by first key is indexed ([ix_rels] within [ixr]: a first-key
    lookup without an index scans), and both orders type. As for next
    rules, the order is a performance choice only: on a well-formed keyed
    map the reordered rule gives the same facts ([sord_rule_iff]), proved
    for any permutation of a typed rule's body ([perm_rule_iff]). *)

Definition ord_input (D : list reldecl) (r : rel) : bool :=
  match find_decl D r with Some d => match rrole d with Input => true | _ => false end | None => false end.

(** Some pattern of the atom is known before it is matched. *)
Definition any_bound (B : list string) (ps : list pat) : bool :=
  existsb (fun p => match p with PVar x => mem x B | PConst _ => true | PWild => false end) ps.

(** [nh]: the relations next rules define (secondary indexes serve those);
    [ixr]: the relations with a first-key index when the rule runs. *)
Definition sord_score (D : list reldecl) (nh ixr : list rel) (B : list string) (l : literal) : option nat :=
  match l with
  | LPos r ps => Some (if first_bound B ps && mem r ixr then 1
                       else if ord_input D r then 2
                       else if mem r nh && any_bound B ps then 3 else 4)
  | _ => ord_score D ixr B l
  end.

(** [ord_best] and [ord_go] for any score. *)
Fixpoint sbest (sc : list string -> literal -> option nat) (B : list string) (i : nat) (ls : list literal)
    (acc : option (nat * nat)) : option (nat * nat) :=
  match ls with
  | [] => acc
  | l :: ls' =>
      let acc' := match sc B l, acc with
                  | Some s, Some (_, s0) => if Nat.ltb s s0 then Some (i, s) else acc
                  | Some s, None => Some (i, s)
                  | None, _ => acc
                  end in
      sbest sc B (S i) ls' acc'
  end.

Fixpoint sgo (sc : list string -> literal -> option nat) (fuel : nat) (B : list string) (ls : list literal) : list literal :=
  match fuel with
  | O => ls
  | S n =>
      match sbest sc B 0 ls None with
      | Some (i, _) =>
          match nth_error ls i with
          | Some l => l :: sgo sc n (ord_binds B l) (remove_at i ls)
          | None => ls
          end
      | None => ls
      end
  end.

(** The positive literals a body reads slowly. *)
Fixpoint sord_slow (D : list reldecl) (nh ixr : list rel) (B : list string) (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | l :: ls' =>
      match l with
      | LPos r ps =>
          if (first_bound B ps && mem r ixr) || ord_input D r || (mem r nh && any_bound B ps) then 0 else 1
      | _ => 0
      end + sord_slow D nh ixr (ord_binds B l) ls'
  end.

Definition sord_body (D : list reldecl) (nh ixr : list rel) (ls : list literal) : list literal :=
  sgo (sord_score D nh ixr) (length ls) [] ls.

Definition sord_rule (D : list reldecl) (nh ixr : list rel) (r : rule) : rule :=
  let bs := sord_body D nh ixr (body r) in
  if Nat.ltb (sord_slow D nh ixr [] bs) (sord_slow D nh ixr [] (body r))
     && forallb (fun x => mem x ixr) (ix_rels [] bs)
     && check_rule D r && check_rule D (ord_with r bs)
  then ord_with r bs else r.

Lemma sgo_perm : forall sc fuel B ls, Permutation ls (sgo sc fuel B ls).
Proof.
  intros sc. induction fuel as [|n IH]; intros B ls; cbn [sgo]; [reflexivity |].
  destruct (sbest sc B 0 ls None) as [[i s]|]; [| reflexivity].
  destruct (nth_error ls i) as [l|] eqn:E; [| reflexivity].
  eapply perm_trans; [apply (remove_at_perm i ls l E) |]. apply perm_skip, IH.
Qed.

(** Any typed reordering of a typed rule's body gives the same facts. *)
Lemma perm_rule_iff : forall D r bs m f, rm_wf m -> keyed m -> Permutation (body r) bs ->
  check_rule D r = true -> check_rule D (ord_with r bs) = true ->
  (In f (flat_out m (ord_with r bs)) <-> In f (flat_out m r)).
Proof.
  intros D r bs m f W K Hp C1 C2.
  assert (Hm : rm_ok m (db_of m (map_rels m))) by (apply rm_ok_self; assumption).
  rewrite !(flat_out_iff m _ _ f Hm), !rule_out_iff.
  rewrite (apply_rule_iff D _ _ f C2), (apply_rule_iff D _ _ f C1).
  symmetry. apply consequence_body, Hp.
Qed.

Theorem sord_rule_iff : forall D nh ixr r m f, rm_wf m -> keyed m ->
  In f (flat_out m (sord_rule D nh ixr r)) <-> In f (flat_out m r).
Proof.
  intros D nh ixr r m f W K. unfold sord_rule. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [| reflexivity].
  apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [_ C1].
  apply (perm_rule_iff D); [exact W | exact K | unfold sord_body; apply sgo_perm | exact C1 | exact C2].
Qed.

Theorem sord_out_norm : forall D nh ixr m rs, rm_wf m -> keyed m ->
  norm (flat_map (plan_out m) (map (fun r => compile_rule (sord_rule D nh ixr r)) rs)) =
  norm (flat_map (plan_out m) (map compile_rule rs)).
Proof.
  intros D nh ixr m rs W K. apply fsorted_unique; [apply norm_spec | apply norm_spec |].
  intros f. rewrite !(proj1 (norm_spec _)), !flat_map_map, !in_flat_map. split.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite plan_out_eq in Hf |- *. apply (sord_rule_iff D nh ixr r m f W K), Hf.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite plan_out_eq in Hf |- *. apply (sord_rule_iff D nh ixr r m f W K), Hf.
Qed.

Print Assumptions sord_out_norm.

(** ** What a reordered rule keeps

    Its head, the relations its body reads, and its facts over any
    database: for the set-level arguments of code that runs the reordered
    rules beside other evaluators ([AggTick]). *)

Lemma sord_rule_cases : forall D nh ixr r, sord_rule D nh ixr r = r \/
  exists bs, sord_rule D nh ixr r = ord_with r bs /\ Permutation (body r) bs /\
             check_rule D r = true /\ check_rule D (ord_with r bs) = true.
Proof.
  intros D nh ixr r. unfold sord_rule. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [| left; reflexivity].
  right. apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [_ C1].
  exists (sord_body D nh ixr (body r)). split; [reflexivity |].
  split; [unfold sord_body; apply sgo_perm |]. split; assumption.
Qed.

Lemma body_rels_iff : forall ls x, In x (body_rels ls) <->
  exists l, In l ls /\ match l with LPos y _ | LNeg y _ => y = x | _ => False end.
Proof.
  induction ls as [|l ls IH]; intros x.
  - cbn [body_rels In]. split; [intros [] | intros [l [[] _]]].
  - destruct l as [y ps | y ps | z e | e | z e]; cbn [body_rels In]; rewrite ?IH.
    + split.
      * intros [E | [l [Hl Hx]]]; [exists (LPos y ps); split; [left; reflexivity | exact E] | exists l; split; [right; exact Hl | exact Hx]].
      * intros [l [[<- | Hl] Hx]]; [left; exact Hx | right; exists l; split; [exact Hl | exact Hx]].
    + split.
      * intros [E | [l [Hl Hx]]]; [exists (LNeg y ps); split; [left; reflexivity | exact E] | exists l; split; [right; exact Hl | exact Hx]].
      * intros [l [[<- | Hl] Hx]]; [left; exact Hx | right; exists l; split; [exact Hl | exact Hx]].
    + split; [intros [l [Hl Hx]]; exists l; split; [right; exact Hl | exact Hx] |].
      intros [l [[<- | Hl] Hx]]; [exfalso; exact Hx | exists l; split; [exact Hl | exact Hx]].
    + split; [intros [l [Hl Hx]]; exists l; split; [right; exact Hl | exact Hx] |].
      intros [l [[<- | Hl] Hx]]; [exfalso; exact Hx | exists l; split; [exact Hl | exact Hx]].
    + split; [intros [l [Hl Hx]]; exists l; split; [right; exact Hl | exact Hx] |].
      intros [l [[<- | Hl] Hx]]; [exfalso; exact Hx | exists l; split; [exact Hl | exact Hx]].
Qed.

Lemma body_rels_perm : forall l l', Permutation l l' -> forall x, In x (body_rels l) <-> In x (body_rels l').
Proof.
  intros l l' P x. rewrite !body_rels_iff. split; intros [y [Hy Hx]]; exists y; (split; [| exact Hx]).
  - exact (Permutation_in y P Hy).
  - exact (Permutation_in y (Permutation_sym P) Hy).
Qed.

Lemma sord_rule_parts : forall D nh ixr r,
  head (sord_rule D nh ixr r) = head r /\
  (forall x, In x (body_rels (body (sord_rule D nh ixr r))) <-> In x (body_rels (body r))) /\
  (forall d f, In f (apply_rule d (sord_rule D nh ixr r)) <-> In f (apply_rule d r)).
Proof.
  intros D nh ixr r. destruct (sord_rule_cases D nh ixr r) as [-> | [bs [-> [P [C1 C2]]]]].
  - split; [reflexivity |]. split; intros; reflexivity.
  - split; [reflexivity |]. split.
    + intros x. cbn [body ord_with]. symmetry. apply body_rels_perm, P.
    + intros d f. rewrite (apply_rule_iff D _ _ f C2), (apply_rule_iff D _ _ f C1). symmetry. apply consequence_body, P.
Qed.
