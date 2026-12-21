(** * The body order of rules that read cold relations

    [Cold.cold_ok] takes a rule body in the order it stands: a literal over
    a cold relation must have one of the relation's locators given by a
    constant or by the literals before it ([Cold.site_okb]). As written,
    [shelf_size(rid, n) :- doc(_, shelf, _, _), shelving(rid, shelf)] reads
    doc before anything names a shelf, and the same two conditions the other
    way round pass. The order of a rule's conditions says nothing in the
    language, so the compiler picks it.

    [cold_rule] puts a body in such an order: again and again the first
    literal, in the order written, that can run with what is bound so far
    ([cold_score]: a filter or a negation whose variables are bound, a
    literal over a cold relation with a locator bound, any other positive
    literal). A rule is changed only when the order written fails
    [Cold.sites_okb], the new one passes it, and the declarations type both
    ([cold_rule_same]: a rule that passes as written is left as it is).

    The order changes no result. [cold_rule] keeps each rule's head,
    permutes its body and keeps the facts it derives from any database
    ([cold_perm_rw]), because the meaning of a typed rule does not depend
    on the order of its body ([Semantics.apply_rule_iff],
    [NextOrder.consequence_body]); so the reordered program's tick is the
    program's ([tick_cold_order], by [GirOrder.tick_map_rules]). [Cold]'s
    theorems are then used on the reordered program, which is the one that
    runs. *)

From Stdlib Require Import String List Bool Arith Sorting.Sorted Sorting.Permutation.
From OC Require Import Types Order Expr Rules Safety Semantics NextOrder GirOrder Cold.
Import ListNotations.

(** A pattern that is a constant or a variable among [B]. *)
Definition cold_bound (B : list string) (p : pat) : bool :=
  match p with
  | PVar x => mem x B
  | PConst _ => true
  | PWild => false
  end.

(** With [B] bound, the facts of [R] an atom reads can be found: [R] is not
    cold, or the atom gives every column of one of its locators. *)
Definition cold_found (sp : cspec) (B : list string) (R : rel) (ps : list pat) : bool :=
  negb (stored sp R)
  || existsb (forallb (fun c => cold_bound B (nth c ps PWild))) (locs sp R).

(** Whether a literal can run next ([None]: not yet). Every literal that
    can scores the same, so [NextOrder.sgo] takes the first that can, and
    literals keep the order written wherever that order works. *)
Definition cold_score (sp : cspec) (B : list string) (l : literal) : option nat :=
  match l with
  | LPos R ps => if cold_found sp B R ps then Some 0 else None
  | LNeg R ps => if ord_ready (pat_vars ps) B && cold_found sp B R ps then Some 0 else None
  | LGuard e | LBind _ e | LIn _ e => if ord_ready (ord_reads [] e) B then Some 0 else None
  end.

Definition cold_body (sp : cspec) (ls : list literal) : list literal :=
  sgo (cold_score sp) (length ls) [] ls.

(** The rule with its body reordered, when the order written reads all of
    a cold relation, the new one does not, and both orders type. *)
Definition cold_rule (D : list reldecl) (sp : cspec) (r : rule) : rule :=
  let bs := cold_body sp (body r) in
  if negb (sites_okb D sp r) && sites_okb D sp (ord_with r bs)
     && check_rule D r && check_rule D (ord_with r bs)
  then ord_with r bs else r.

Definition cold_order (p : prog) (sp : cspec) : prog := map_rules (cold_rule (decls p) sp) p.

(** ** What the order keeps *)

Lemma cold_rule_cases : forall D sp r, cold_rule D sp r = r \/
  exists bs, cold_rule D sp r = ord_with r bs /\ Permutation (body r) bs /\
             sites_okb D sp (ord_with r bs) = true /\
             check_rule D r = true /\ check_rule D (ord_with r bs) = true.
Proof.
  intros D sp r. unfold cold_rule. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [| left; reflexivity].
  right. apply andb_true_iff in E as [E C2]. apply andb_true_iff in E as [E C1].
  apply andb_true_iff in E as [_ S].
  exists (cold_body sp (body r)). split; [reflexivity |].
  split; [unfold cold_body; apply sgo_perm |]. split; [exact S |]. split; assumption.
Qed.

(** A rule that passes as written stays as written. *)
Lemma cold_rule_same : forall D sp r, sites_okb D sp r = true -> cold_rule D sp r = r.
Proof. intros D sp r H. unfold cold_rule. cbv zeta. rewrite H. reflexivity. Qed.

(** A rule the order changes passes afterwards. *)
Lemma cold_rule_sites : forall D sp r, cold_rule D sp r <> r -> sites_okb D sp (cold_rule D sp r) = true.
Proof.
  intros D sp r N. destruct (cold_rule_cases D sp r) as [E | [bs [E [_ [S _]]]]].
  - contradiction.
  - rewrite E. exact S.
Qed.

Lemma cold_perm_rw : forall D sp, perm_rw (cold_rule D sp).
Proof.
  intros D sp r. destruct (cold_rule_cases D sp r) as [E | [bs [E [P [_ [C1 C2]]]]]]; rewrite E.
  - split; [reflexivity |]. split; [apply Permutation_refl | intros d x; reflexivity].
  - split; [reflexivity |]. split; [exact P |].
    intros d f. rewrite (apply_rule_iff D _ _ f C2), (apply_rule_iff D _ _ f C1).
    symmetry. apply consequence_body, P.
Qed.

(** The headline: the reordered program's tick is the program's. *)
Theorem tick_cold_order : forall fuel p sp s i, StronglySorted flt s ->
  tick fuel (cold_order p sp) s i = tick fuel p s i.
Proof.
  intros fuel p sp s i Ss. unfold cold_order. apply tick_map_rules; [apply cold_perm_rw | exact Ss].
Qed.

Lemma decls_cold_order : forall p sp, decls (cold_order p sp) = decls p.
Proof. reflexivity. Qed.
