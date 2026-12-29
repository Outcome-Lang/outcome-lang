(** * Properties: invariants a program states, proved for every run.

    A program states properties of its relations:

      always cell(x, y, z, k) => y >= 1 && k <= 8.
      always ws_send(rid, c, m) => player(c, _) || joined(rid, c, _).

    [always R(xs) => phi] says every [R] fact satisfies [phi]: a condition on
    its columns, combined with [&&] and [||] with facts that must exist in the
    same tick (the facts that tick actually computed). A program cannot state
    properties of its inputs (there is no [assume]: the parser rejects it).
    What is known about inputs is what the platform proves of the facts it
    makes from events ([Platform.inputs_inv], with [no_input_props]), and the
    run-level results are [Platform.reach_ev_props] and
    [Platform.reach_ev_outputs].

    [props_ok] is an executable checker. It proves each property one rule at a
    time: from what the rule's body says (its conditions, the patterns it
    matches, and the properties of the facts it reads) it shows the head fact
    satisfies the property. The reasoning is a small decision procedure for
    booleans, equalities and linear integer arithmetic, so a property either
    gets a proof or a specific case the checker could not rule out.

    Main results:
    - [rule_props_sound]: a rule the checker accepts keeps its head's
      properties.
    - [tick_props]: if the state and inputs satisfy the properties, so do
      every fact of the tick (including the outputs) and the next state, with
      the tick's facts pinned to what [run_strata] computes.
    - [reach_props], [reach_outputs]: the same for runs whose inputs are any
      well-typed sets that satisfy the properties ([reach]). This is the
      generic form; the runs the platform drives are
      [Platform.reach_ev], whose inputs come from events. *)

From Stdlib Require Import ZArith String List Bool Lia Arith Setoid.
From OC Require Import Types Order Expr Rules Safety Semantics.
Import ListNotations.

(** ** Properties and what they mean *)

(** The right-hand side of a property: conditions on the columns and facts
    that must exist, under [&&] and [||]. There is no negation of facts, so a
    property that holds stays true when more facts are added. *)
Inductive pf : Type :=
| PfGuard (e : expr)
| PfAtom (r : rel) (ps : list pat)
| PfAnd (a b : pf)
| PfOr (a b : pf).

(** [R(x1, ..., xn) => body]: [pvars] names the columns. *)
Record prop : Type := mkProp { pvars : list string; pbody : pf }.

Definition props := list (rel * prop).

Fixpoint pf_holds (P : fset) (E : env) (f : pf) : Prop :=
  match f with
  | PfGuard e => eval E e = Some (VBool true)
  | PfAtom r ps => exists vs, P (r, vs) /\ Forall2 (pmatch E) ps vs
  | PfAnd a b => pf_holds P E a /\ pf_holds P E b
  | PfOr a b => pf_holds P E a \/ pf_holds P E b
  end.

Definition prop_holds (P : fset) (pr : prop) (vs : list value) : Prop :=
  pf_holds P (combine (pvars pr) vs) (pbody pr).

(** Every property of [f]'s relation holds of [f], with the facts it mentions
    looked up in [P]. *)
Definition inv_fact (I : props) (P : fset) (f : fact) : Prop :=
  forall pr, In (fst f, pr) I -> prop_holds P pr (snd f).

Lemma pf_holds_mono : forall P Q E f, sub P Q -> pf_holds P E f -> pf_holds Q E f.
Proof.
  intros P Q E f HPQ. induction f as [e | r ps | a IHa b IHb | a IHa b IHb]; simpl; auto.
  - intros [vs [Hv Hm]]. exists vs. auto.
  - intros [Ha Hb]. auto.
  - intros [Ha | Hb]; auto.
Qed.

Lemma inv_fact_mono : forall I P Q f, sub P Q -> inv_fact I P f -> inv_fact I Q f.
Proof. unfold inv_fact, prop_holds. intros I P Q f HPQ H pr Hin. eapply pf_holds_mono; eauto. Qed.

(** Properties without facts on the right do not depend on the database. *)
Fixpoint pf_pure (f : pf) : bool :=
  match f with
  | PfGuard _ => true
  | PfAtom _ _ => false
  | PfAnd a b | PfOr a b => pf_pure a && pf_pure b
  end.

Lemma pf_pure_indep : forall P Q E f, pf_pure f = true -> pf_holds P E f -> pf_holds Q E f.
Proof.
  intros P Q E f. induction f as [e | r ps | a IHa b IHb | a IHa b IHb]; simpl; intros Hp H;
    try discriminate; auto; apply andb_true_iff in Hp as [Hpa Hpb].
  - destruct H; auto.
  - destruct H; auto.
Qed.

(** ** Symbolic terms

    The checker reasons about the values in a rule through terms over
    "atoms": the rule's variables ([AV]), column [i] of the [j]-th fact the
    body reads ([AF]), and column [i] of the head fact ([AH]). A valuation
    gives every atom a value; terms evaluate exactly as expressions do. *)

Inductive atom : Type :=
| AV (x : string)
| AF (j i : nat)
| AH (i : nat)
| AW (x : string)   (* a variable of a second rule, when two are compared (Static.v) *)
| AE (k : nat).     (* whether the [k]-th fact asked about exists (Static.v) *)

(** [TPr a b] is the pair of two values. [TE x e a] is an expression the
    checker does not see into (a fold, a [match], a list): [e] evaluated with
    [x] bound to [a]'s value, which holds the values of [e]'s free variables
    ([opaque]). It is a term like any other: two [TE]s with one [x] and [e] and
    equal arguments are equal ([canon], [cong]), and one whose argument is a
    constant is computed ([fold_te]). *)
Inductive tm : Type :=
| TA (a : atom)
| TC (v : value)
| TUn (o : unop) (a : tm)
| TBin (o : binop) (a b : tm)
| TIf (c a b : tm)
| TPr (a b : tm)
| TE (x : string) (e : expr) (a : tm).

Definition unop_eq_dec : forall a b : unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition binop_eq_dec : forall a b : binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition pexpr_eq_dec : forall a b : expr, {a = b} + {a <> b}.
Proof.
  decide equality; first [apply value_eq_dec | apply ty_eq_dec | apply string_dec
                          | apply unop_eq_dec | apply binop_eq_dec].
Defined.

Definition atom_eq_dec : forall a b : atom, {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, Nat.eq_dec. Defined.

Definition tm_eq_dec : forall a b : tm, {a = b} + {a <> b}.
Proof. decide equality; auto using atom_eq_dec, value_eq_dec, unop_eq_dec, binop_eq_dec, pexpr_eq_dec, string_dec. Defined.

Definition tm_eqb (a b : tm) : bool := if tm_eq_dec a b then true else false.

Lemma tm_eqb_eq : forall a b, tm_eqb a b = true -> a = b.
Proof. unfold tm_eqb. intros a b. destruct (tm_eq_dec a b); congruence. Qed.

Definition valuation := atom -> value.

Fixpoint tsem (V : valuation) (t : tm) : option value :=
  match t with
  | TA a => Some (V a)
  | TC v => Some v
  | TUn o a => match tsem V a with Some va => eval_unop o va | None => None end
  | TBin o a b =>
      match tsem V a, tsem V b with
      | Some va, Some vb => eval_binop o va vb
      | _, _ => None
      end
  | TIf c a b =>
      match tsem V c with
      | Some (VBool true) => tsem V a
      | Some (VBool false) => tsem V b
      | _ => None
      end
  | TPr a b =>
      match tsem V a, tsem V b with
      | Some va, Some vb => Some (VPair va vb)
      | _, _ => None
      end
  | TE x e a => match tsem V a with Some va => eval [(x, va)] e | None => None end
  end.

Lemma tsem_bin : forall V o a b r, tsem V (TBin o a b) = Some r ->
  exists va vb, tsem V a = Some va /\ tsem V b = Some vb /\ eval_binop o va vb = Some r.
Proof.
  intros V o a b r H. simpl in H.
  destruct (tsem V a) as [va|]; destruct (tsem V b) as [vb|]; try discriminate. eauto.
Qed.

Lemma tsem_un : forall V o a r, tsem V (TUn o a) = Some r ->
  exists va, tsem V a = Some va /\ eval_unop o va = Some r.
Proof. intros V o a r H. simpl in H. destruct (tsem V a) as [va|]; try discriminate. eauto. Qed.

(** *** From expressions to terms

    [m] says which term each variable stands for. Constants, variables,
    operations, [if], [let] and pairs are taken apart; any other expression
    (a fold, a [match], a list), or one whose parts cannot be translated,
    becomes an opaque term ([opaque]). *)

Definition tmap := string -> option tm.

(** **** Expressions the checker does not see into

    [tx_fv B e]: the variables [e] reads that [B] does not bind.
    [opaque bl m e] is [TE tx_var e' a]: [a] the tuple of the terms [e]'s free
    variables stand for, and [e'] [e] under [let]s that take their values back
    out of [tx_var]. A term goes in the tuple only if it surely has a value
    when [e] is evaluated: an atom or a constant, or the term of a variable a
    [let] around [e] binds ([bl]: the [let] was evaluated first). *)

Fixpoint tx_fv (B : list string) (e : expr) : list string :=
  match e with
  | EVar x => if existsb (String.eqb x) B then [] else [x]
  | EConst _ _ | ENil _ => []
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => tx_fv B a
  | EBin _ a b | EPair a b | ECons a b => tx_fv B a ++ tx_fv B b
  | ECase a x l y r => tx_fv B a ++ tx_fv (x :: B) l ++ tx_fv (y :: B) r
  | EIf c a b => tx_fv B c ++ tx_fv B a ++ tx_fv B b
  | ELet x a b => tx_fv B a ++ tx_fv (x :: B) b
  | EFold l i x acc b => tx_fv B l ++ tx_fv B i ++ tx_fv (x :: acc :: B) b
  end.

Definition tx_var : string := "%t".

Fixpoint tx_tuple (ts : list tm) : tm :=
  match ts with [] => TC (VBool true) | t :: ts' => TPr t (tx_tuple ts') end.

Fixpoint tx_lets (ys : list string) (e : expr) : expr :=
  match ys with
  | [] => e
  | y :: ys' => ELet y (EFst (EVar tx_var)) (ELet tx_var (ESnd (EVar tx_var)) (tx_lets ys' e))
  end.

(** **** One expression, however its variables are named

    An inlined function reads the same in a rule and in a property but for
    names: the compiler binds a parameter as [%.f.x], the translation of
    properties as [x] after a temporary. [anorm] renames every bound variable
    by its depth ([cn k]) and drops a [let] that only renames a variable, so
    the two are one expression ([anorm_eval]: it evaluates the same). *)

Fixpoint bticks (k : nat) : string := match k with O => EmptyString | S k => String.append "'" (bticks k) end.
Definition cn (k : nat) : string := String.append "%b" (bticks k).

Lemma bticks_inj : forall i j, bticks i = bticks j -> i = j.
Proof. induction i; destruct j; simpl; intros H; try discriminate; auto. injection H as H. f_equal. auto. Qed.

Lemma cn_inj : forall i j, cn i = cn j -> i = j.
Proof. unfold cn. intros i j H. simpl in H. injection H as H. apply bticks_inj, H. Qed.

Definition rn (ren : list (string * string)) (x : string) : string :=
  match lookup ren x with Some y => y | None => x end.

Definition var_of (a : expr) : option string := match a with EVar y => Some y | _ => None end.

Fixpoint anorm (k : nat) (ren : list (string * string)) (e : expr) : expr :=
  match e with
  | EVar x => EVar (rn ren x)
  | EConst v t => EConst v t
  | EUn o a => EUn o (anorm k ren a)
  | EBin o a b => EBin o (anorm k ren a) (anorm k ren b)
  | EPair a b => EPair (anorm k ren a) (anorm k ren b)
  | EFst a => EFst (anorm k ren a)
  | ESnd a => ESnd (anorm k ren a)
  | EInl t a => EInl t (anorm k ren a)
  | EInr t a => EInr t (anorm k ren a)
  | ECase a x l y r =>
      ECase (anorm k ren a) (cn k) (anorm (S k) ((x, cn k) :: ren) l) (cn k) (anorm (S k) ((y, cn k) :: ren) r)
  | EIf c a b => EIf (anorm k ren c) (anorm k ren a) (anorm k ren b)
  | ELet x a b =>
      match var_of a with
      | Some y => anorm k ((x, rn ren y) :: ren) b
      | None => ELet (cn k) (anorm k ren a) (anorm (S k) ((x, cn k) :: ren) b)
      end
  | ENil t => ENil t
  | ECons h tl => ECons (anorm k ren h) (anorm k ren tl)
  | EFold l i x acc b =>
      EFold (anorm k ren l) (anorm k ren i) (cn (S k)) (cn k) (anorm (S (S k)) ((x, cn (S k)) :: (acc, cn k) :: ren) b)
  end.

Definition tm_total (t : tm) : bool := match t with TA _ | TC _ => true | _ => false end.

Fixpoint tx_terms (bl : list string) (m : tmap) (ys : list string) : option (list tm) :=
  match ys with
  | [] => Some []
  | y :: ys' =>
      match m y, tx_terms bl m ys' with
      | Some t, Some ts => if tm_total t || existsb (String.eqb y) bl then Some (t :: ts) else None
      | _, _ => None
      end
  end.

Definition opaque (bl : list string) (m : tmap) (e : expr) : option tm :=
  let ys := nodup string_dec (tx_fv [] e) in
  if existsb (String.eqb tx_var) ys then None
  else match tx_terms bl m ys with
       | Some ts => Some (TE tx_var (anorm 0 [] (tx_lets ys e)) (tx_tuple ts))
       | None => None
       end.
Arguments opaque : simpl never.

Lemma lookup_cons_eq : forall {A} (E : list (string * A)) x a, lookup ((x, a) :: E) x = Some a.
Proof. intros A E x a. simpl. rewrite String.eqb_refl. reflexivity. Qed.

Lemma lookup_cons_ne : forall {A} (E : list (string * A)) x y a, y <> x -> lookup ((x, a) :: E) y = lookup E y.
Proof. intros A E x y a H. simpl. apply String.eqb_neq in H. rewrite H. reflexivity. Qed.

(* binding [x] in both environments keeps them agreeing on [x :: B] *)
Lemma tx_bind_same : forall B (E E' : env) x a,
  (forall y, In y B -> lookup E y = lookup E' y) ->
  forall y, In y (x :: B) -> lookup ((x, a) :: E) y = lookup ((x, a) :: E') y.
Proof.
  intros B E E' x a H y Hy. destruct (string_dec y x) as [-> | Hne].
  - rewrite !lookup_cons_eq. reflexivity.
  - rewrite !lookup_cons_ne by exact Hne. apply H. destruct Hy as [Hy | Hy]; [congruence | exact Hy].
Qed.

(* ... and keeps every value [E] gives a variable [P] allows *)
Lemma tx_bind_fv : forall (P : string -> Prop) (E E' : env) x a,
  (forall y w, P y -> y <> x -> lookup E y = Some w -> lookup E' y = Some w) ->
  forall y w, P y -> lookup ((x, a) :: E) y = Some w -> lookup ((x, a) :: E') y = Some w.
Proof.
  intros P E E' x a H y w Hy Hl. destruct (string_dec y x) as [-> | Hne].
  - rewrite lookup_cons_eq in *. exact Hl.
  - rewrite lookup_cons_ne in * by exact Hne. eapply H; eauto.
Qed.

Ltac sub_fv HF := let y := fresh "y" in let w := fresh "w" in let Hy := fresh "Hy" in
  intros y w Hy; apply HF; rewrite ?in_app_iff; tauto.

Ltac bind_fv HF :=
  match goal with |- forall y w, In y ?L -> _ =>
    apply (tx_bind_fv (fun z => In z L)); intros ?y0 ?w0 ?Hy ?Hne; cbv beta in *;
    apply HF; rewrite ?in_app_iff; tauto
  end.

(* two binders: the element and the accumulator of a fold *)
Ltac bind2_fv HF :=
  match goal with |- forall y w, In y ?L -> _ =>
    apply (tx_bind_fv (fun z => In z L)); intros ?y0 ?w0 ?Hy ?Hne; cbv beta in *;
    match goal with |- lookup ((?a, _) :: _) ?y1 = _ -> _ =>
      destruct (string_dec y1 a) as [-> | ?Hne2];
      [rewrite !lookup_cons_eq; auto
      | rewrite !lookup_cons_ne by assumption; apply HF; rewrite ?in_app_iff; tauto]
    end
  end.

(** Evaluation that succeeds reads only free variables that are bound: an
    environment that gives each of them the same value evaluates the same. *)
Lemma eval_fv_mono : forall e B E E' v,
  eval E e = Some v ->
  (forall y, In y B -> lookup E y = lookup E' y) ->
  (forall y w, In y (tx_fv B e) -> lookup E y = Some w -> lookup E' y = Some w) ->
  eval E' e = Some v.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros B E E' v He HB HF; cbn [eval tx_fv] in *.
  - (* EVar *)
    destruct (existsb (String.eqb x) B) eqn:Hb.
    + apply existsb_exists in Hb as [z [Hz Hzx]]. apply String.eqb_eq in Hzx. subst z.
      rewrite <- (HB x Hz). exact He.
    + apply (HF x v); [| exact He]. rewrite ?Hb. simpl. left. reflexivity.
  - (* EConst *) exact He.
  - (* EUn *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate].
    rewrite (IHa B E E' va Ha HB HF). exact He.
  - (* EBin *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate].
    destruct (eval E b) as [vb|] eqn:Hb; [| discriminate].
    rewrite (IHa B E E' va Ha HB ltac:(sub_fv HF)), (IHb B E E' vb Hb HB ltac:(sub_fv HF)). exact He.
  - (* EPair *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate].
    destruct (eval E b) as [vb|] eqn:Hb; [| discriminate].
    rewrite (IHa B E E' va Ha HB ltac:(sub_fv HF)), (IHb B E E' vb Hb HB ltac:(sub_fv HF)). exact He.
  - (* EFst *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate]. rewrite (IHa B E E' va Ha HB HF). exact He.
  - (* ESnd *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate]. rewrite (IHa B E E' va Ha HB HF). exact He.
  - (* EInl *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate]. rewrite (IHa B E E' va Ha HB HF). exact He.
  - (* EInr *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate]. rewrite (IHa B E E' va Ha HB HF). exact He.
  - (* ECase *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate].
    rewrite (IHa B E E' va Ha HB ltac:(sub_fv HF)).
    destruct va; try discriminate.
    + eapply (IHl (x :: B)); [exact He | apply tx_bind_same, HB | bind_fv HF].
    + eapply (IHr (y :: B)); [exact He | apply tx_bind_same, HB | bind_fv HF].
  - (* EIf *)
    destruct (eval E c) as [vc|] eqn:Hc; [| discriminate].
    rewrite (IHc B E E' vc Hc HB ltac:(sub_fv HF)).
    destruct vc as [| [|] | | | | | | |]; try discriminate.
    + eapply (IHa B); [exact He | exact HB | sub_fv HF].
    + eapply (IHb B); [exact He | exact HB | sub_fv HF].
  - (* ELet *)
    destruct (eval E a) as [va|] eqn:Ha; [| discriminate].
    rewrite (IHa B E E' va Ha HB ltac:(sub_fv HF)).
    eapply (IHb (x :: B)); [exact He | apply tx_bind_same, HB | bind_fv HF].
  - (* ENil *) exact He.
  - (* ECons *)
    destruct (eval E h) as [vh|] eqn:Hh; [| discriminate].
    destruct (eval E tl) as [vt|] eqn:Ht; [| discriminate].
    rewrite (IHh B E E' vh Hh HB ltac:(sub_fv HF)), (IHtl B E E' vt Ht HB ltac:(sub_fv HF)). exact He.
  - (* EFold *)
    destruct (eval E l) as [vl|] eqn:Hl; [| discriminate].
    destruct (eval E i) as [vi|] eqn:Hi; [| discriminate].
    rewrite (IHl B E E' vl Hl HB ltac:(sub_fv HF)), (IHi B E E' vi Hi HB ltac:(sub_fv HF)).
    clear Hl Hi. revert v He.
    induction vl as [| | | | | | | | hd IHhd tl IHtl]; intros v He; simpl in *; try exact He; try discriminate.
    match goal with H : match ?g with Some _ => _ | None => None end = Some _ |- _ =>
      destruct g as [va|] eqn:Hg; [| discriminate] end.
    rewrite (IHtl va eq_refl).
    eapply (IHb (x :: acc :: B)); [exact He | apply tx_bind_same, tx_bind_same, HB | bind2_fv HF].
Qed.

Lemma tm_total_def : forall V t, tm_total t = true -> exists w, tsem V t = Some w.
Proof. intros V t H. destruct t; try discriminate; simpl; eauto. Qed.

Lemma tx_tuple_def : forall V bl m ys ts, tx_terms bl m ys = Some ts ->
  (forall y t, In y bl -> m y = Some t -> exists w, tsem V t = Some w) ->
  exists vt, tsem V (tx_tuple ts) = Some vt.
Proof.
  intros V bl m ys. induction ys as [|y ys IH]; intros ts H Hbl; simpl in H.
  - injection H as <-. simpl. eauto.
  - destruct (m y) as [t|] eqn:Hmy; [| discriminate]. destruct (tx_terms bl m ys) as [ts'|] eqn:Hts; [| discriminate].
    destruct (tm_total t || existsb (String.eqb y) bl) eqn:Ht; [| discriminate]. injection H as <-.
    assert (Hw : exists w, tsem V t = Some w).
    { apply orb_true_iff in Ht as [Ht | Ht]; [exact (tm_total_def V t Ht) |].
      apply existsb_exists in Ht as [z [Hz Hzy]]. apply String.eqb_eq in Hzy. subst z.
      exact (Hbl y t Hz Hmy). }
    destruct Hw as [w Hw]. destruct (IH ts' eq_refl Hbl) as [vt Hvt].
    exists (VPair w vt). simpl. rewrite Hw, Hvt. reflexivity.
Qed.

Lemma tx_lets_eval : forall V bl m e ys ts vt E0,
  tx_terms bl m ys = Some ts -> ~ In tx_var ys -> tsem V (tx_tuple ts) = Some vt ->
  exists Ef,
    eval ((tx_var, vt) :: E0) (tx_lets ys e) = eval Ef e /\
    (forall y, In y ys -> exists t, m y = Some t /\ lookup Ef y = tsem V t) /\
    (forall y, ~ In y ys -> y <> tx_var -> lookup Ef y = lookup E0 y).
Proof.
  intros V bl m e ys. induction ys as [|y ys IH]; intros ts vt E0 Hts Hni Hvt; simpl in Hts.
  - injection Hts as <-. exists ((tx_var, vt) :: E0). split; [reflexivity | split].
    + intros y [].
    + intros y _ Hne. apply lookup_cons_ne, Hne.
  - destruct (m y) as [t|] eqn:Hmy; [| discriminate].
    destruct (tx_terms bl m ys) as [ts'|] eqn:Hts'; [| discriminate].
    destruct (tm_total t || existsb (String.eqb y) bl) eqn:Ht; [| discriminate]. injection Hts as <-.
    simpl in Hvt. destruct (tsem V t) as [w|] eqn:Hw; [| discriminate].
    destruct (tsem V (tx_tuple ts')) as [vt'|] eqn:Hvt'; [| discriminate]. injection Hvt as <-.
    assert (Hyx : y <> tx_var) by (intros ->; apply Hni; left; reflexivity).
    assert (Hni' : ~ In tx_var ys) by (intros H; apply Hni; right; exact H).
    destruct (IH ts' vt' ((y, w) :: (tx_var, VPair w vt') :: E0) eq_refl Hni' Hvt') as [Ef [Hev [Hin Hout]]].
    exists Ef. split; [| split].
    + rewrite <- Hev. cbn [tx_lets eval]. rewrite lookup_cons_eq. cbn [eval].
      rewrite (lookup_cons_ne _ y tx_var) by (intros E; apply Hyx; symmetry; exact E).
      rewrite lookup_cons_eq. reflexivity.
    + intros y0 Hy0. destruct (in_dec string_dec y0 ys) as [Hin0 | Hnin0]; [apply Hin, Hin0 |].
      destruct Hy0 as [<- | Hy0]; [| contradiction].
      exists t. split; [exact Hmy |]. rewrite (Hout y Hnin0 Hyx), lookup_cons_eq. symmetry. exact Hw.
    + intros y0 Hy0 Hne. rewrite (Hout y0 (fun H => Hy0 (or_intror H)) Hne).
      rewrite lookup_cons_ne by (intros ->; apply Hy0; left; reflexivity).
      apply lookup_cons_ne, Hne.
Qed.

(* the variables [e] reads that [B] does not bind are those it reads, less [B] *)
Lemma tx_fv_spec : forall e B z, In z (tx_fv B e) <-> In z (tx_fv [] e) /\ ~ In z B.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros B z; cbn [tx_fv]; rewrite ?in_app_iff.
  - destruct (existsb (String.eqb x) B) eqn:Hb; simpl.
    + apply existsb_exists in Hb as [w [Hw Hwx]]. apply String.eqb_eq in Hwx. subst w.
      split; [intros [] | intros [[-> | []] Hn]; contradiction].
    + assert (Hn : ~ In x B) by (intros H; assert (existsb (String.eqb x) B = true)
        by (apply existsb_exists; exists x; split; [exact H | apply String.eqb_refl]); congruence).
      split; [intros [<- | []]; split; [left; reflexivity | exact Hn] | intros [H _]; exact H].
  - simpl. tauto.
  - apply IHa.
  - rewrite (IHa B), (IHb B). tauto.
  - rewrite (IHa B), (IHb B). tauto.
  - apply IHa.
  - apply IHa.
  - apply IHa.
  - apply IHa.
  - rewrite (IHa B), (IHl (x :: B)), (IHr (y :: B)), (IHl [x]), (IHr [y]). simpl. tauto.
  - rewrite (IHc B), (IHa B), (IHb B). tauto.
  - rewrite (IHa B), (IHb (x :: B)), (IHb [x]). simpl. tauto.
  - simpl. tauto.
  - rewrite (IHh B), (IHtl B). tauto.
  - rewrite (IHl B), (IHi B), (IHb (x :: acc :: B)), (IHb [x; acc]). simpl. tauto.
Qed.

Lemma tx_lets_fv : forall ys e z, In z (tx_fv [] (tx_lets ys e)) -> z = tx_var \/ (In z (tx_fv [] e) /\ ~ In z ys).
Proof.
  induction ys as [|y ys IH]; intros e z H.
  - right. split; [exact H | intros []].
  - cbn [tx_lets] in H.
    change (tx_fv [] (ELet y (EFst (EVar tx_var)) (ELet tx_var (ESnd (EVar tx_var)) (tx_lets ys e))))
      with (tx_fv [] (EFst (EVar tx_var)) ++ tx_fv [y] (ELet tx_var (ESnd (EVar tx_var)) (tx_lets ys e))) in H.
    rewrite in_app_iff in H. destruct H as [H | H].
    + simpl in H. destruct H as [<- | []]. left. reflexivity.
    + rewrite tx_fv_spec in H. destruct H as [H Hy].
      change (tx_fv [] (ELet tx_var (ESnd (EVar tx_var)) (tx_lets ys e)))
        with (tx_fv [] (ESnd (EVar tx_var)) ++ tx_fv [tx_var] (tx_lets ys e)) in H.
      rewrite in_app_iff in H. destruct H as [H | H].
      * simpl in H. destruct H as [<- | []]. left. reflexivity.
      * rewrite tx_fv_spec in H. destruct H as [H Hn].
        destruct (IH e z H) as [-> | [H1 H2]]; [left; reflexivity |].
        right. simpl in Hy, Hn |- *. tauto.
Qed.

(* the variables [e] may read, at a binder's depth: bound ones and free ones *)
Definition aq (B : list string) (e : expr) (y : string) : Prop := In y B \/ In y (tx_fv B e).

(* a part's premises from the whole's ([H1], [H2]) *)
Ltac aq_sub H1 H2 :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy; first [apply H1 | apply H2]; unfold aq in *; cbn [tx_fv] in *; rewrite ?in_app_iff in *; tauto.

Lemma rn_cons_eq : forall ren x a, rn ((x, a) :: ren) x = a.
Proof. intros ren x a. unfold rn. simpl. rewrite String.eqb_refl. reflexivity. Qed.

Lemma rn_cons_ne : forall ren x y a, y <> x -> rn ((x, a) :: ren) y = rn ren y.
Proof. intros ren x y a H. unfold rn. simpl. apply String.eqb_neq in H. rewrite H. reflexivity. Qed.

(* under one more binder [x], named [cn k], the two environments still agree *)
Lemma anorm_bind1 : forall (P P' : string -> Prop) x k ren (E E' : env) v,
  (forall y, P' y -> y <> x -> P y) ->
  (forall y, P y -> exists w, lookup E y = Some w /\ lookup E' (rn ren y) = Some w) ->
  (forall y, P y -> forall k', k <= k' -> rn ren y <> cn k') ->
  (forall y, P' y -> exists w, lookup ((x, v) :: E) y = Some w /\
                               lookup ((cn k, v) :: E') (rn ((x, cn k) :: ren) y) = Some w) /\
  (forall y, P' y -> forall k', S k <= k' -> rn ((x, cn k) :: ren) y <> cn k').
Proof.
  intros P P' x k ren E E' v HP H1 H2. split; intros y Hy.
  - destruct (string_dec y x) as [-> | Hne].
    + exists v. rewrite rn_cons_eq, !lookup_cons_eq. split; reflexivity.
    + destruct (H1 y (HP y Hy Hne)) as [w [Hw Hw']]. exists w.
      rewrite (lookup_cons_ne E x y v Hne), (rn_cons_ne ren x y (cn k) Hne).
      rewrite (lookup_cons_ne E' (cn k) (rn ren y) v (H2 y (HP y Hy Hne) k (le_n k))).
      split; assumption.
  - intros k' Hk. destruct (string_dec y x) as [-> | Hne].
    + rewrite rn_cons_eq. intros E1. apply cn_inj in E1. lia.
    + rewrite (rn_cons_ne ren x y (cn k) Hne). apply (H2 y (HP y Hy Hne) k'). lia.
Qed.


(** Renaming bound variables by depth, and dropping a [let] that only renames
    a variable, keeps what an expression evaluates to, when each variable it
    may read has a value, the same in both environments. *)
Lemma anorm_eval : forall e B k ren (E E' : env),
  (forall y, aq B e y -> exists w, lookup E y = Some w /\ lookup E' (rn ren y) = Some w) ->
  (forall y, aq B e y -> forall k', k <= k' -> rn ren y <> cn k') ->
  eval E' (anorm k ren e) = eval E e.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros B k ren E E' H1 H2; cbn [anorm eval].
  - (* EVar *)
    assert (Hx : aq B (EVar x) x).
    { unfold aq. cbn [tx_fv]. destruct (existsb (String.eqb x) B) eqn:Hb.
      - left. apply existsb_exists in Hb as [w [Hw Hwx]]. apply String.eqb_eq in Hwx. subst w. exact Hw.
      - right. left. reflexivity. }
    destruct (H1 x Hx) as [w [Hw Hw']]. rewrite Hw, Hw'. reflexivity.
  - reflexivity.
  - rewrite (IHa B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E'), (IHb B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E'), (IHb B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E') by aq_sub H1 H2. reflexivity.
  - rewrite (IHa B k ren E E') by aq_sub H1 H2. reflexivity.
  - (* ECase *)
    rewrite (IHa B k ren E E') by aq_sub H1 H2.
    destruct (eval E a) as [[| | | | | va | va | |]|]; try reflexivity.
    + destruct (anorm_bind1 (aq B (ECase a x l y r)) (aq (x :: B) l) x k ren E E' va)
        as [G1 G2]; [| exact H1 | exact H2 |].
      { intros z Hz Hne. unfold aq in *. cbn [tx_fv In] in *. rewrite ?in_app_iff. destruct Hz as [[-> | Hz] | Hz]; tauto. }
      apply (IHl (x :: B) (S k)); [exact G1 | exact G2].
    + destruct (anorm_bind1 (aq B (ECase a x l y r)) (aq (y :: B) r) y k ren E E' va)
        as [G1 G2]; [| exact H1 | exact H2 |].
      { intros z Hz Hne. unfold aq in *. cbn [tx_fv In] in *. rewrite ?in_app_iff. destruct Hz as [[-> | Hz] | Hz]; tauto. }
      apply (IHr (y :: B) (S k)); [exact G1 | exact G2].
  - (* EIf *)
    rewrite (IHc B k ren E E') by aq_sub H1 H2.
    destruct (eval E c) as [[| [|] | | | | | | |]|]; try reflexivity.
    + apply (IHa B); aq_sub H1 H2.
    + apply (IHb B); aq_sub H1 H2.
  - (* ELet *)
    destruct (var_of a) as [y0|] eqn:Hv.
    + (* a variable: the binder is that variable's name *)
      assert (Ha : a = EVar y0) by (destruct a; try discriminate; injection Hv as <-; reflexivity). subst a.
      cbn [anorm eval var_of].
      assert (Hy0 : aq B (ELet x (EVar y0) b) y0).
      { unfold aq. cbn [tx_fv]. rewrite in_app_iff. destruct (existsb (String.eqb y0) B) eqn:Hb.
        - left. apply existsb_exists in Hb as [w [Hw Hwx]]. apply String.eqb_eq in Hwx. subst w. exact Hw.
        - right. left. left. reflexivity. }
      destruct (H1 y0 Hy0) as [w0 [Hw0 Hw0']]. rewrite Hw0.
      apply (IHb (x :: B) k ((x, rn ren y0) :: ren) ((x, w0) :: E) E').
      * intros z Hz. destruct (string_dec z x) as [-> | Hne].
        -- exists w0. rewrite rn_cons_eq, lookup_cons_eq. split; [reflexivity | exact Hw0'].
        -- assert (Hq : aq B (ELet x (EVar y0) b) z).
           { unfold aq in *. cbn [tx_fv In] in *. rewrite ?in_app_iff. destruct Hz as [[-> | Hz] | Hz]; tauto. }
           destruct (H1 z Hq) as [w [Hw Hw']]. exists w.
           rewrite (lookup_cons_ne E x z w0 Hne), (rn_cons_ne ren x z (rn ren y0) Hne). split; assumption.
      * intros z Hz k' Hk. destruct (string_dec z x) as [-> | Hne].
        -- rewrite rn_cons_eq. apply (H2 y0 Hy0 k' Hk).
        -- assert (Hq : aq B (ELet x (EVar y0) b) z).
           { unfold aq in *. cbn [tx_fv In] in *. rewrite ?in_app_iff. destruct Hz as [[-> | Hz] | Hz]; tauto. }
           rewrite (rn_cons_ne ren x z (rn ren y0) Hne). apply (H2 z Hq k' Hk).
    + (* any other expression: a new binder, named [cn k] *)
      cbn [anorm eval].
      rewrite (IHa B k ren E E') by aq_sub H1 H2.
      destruct (eval E a) as [va|]; [| reflexivity].
      destruct (anorm_bind1 (aq B (ELet x a b)) (aq (x :: B) b) x k ren E E' va) as [G1 G2];
        [ intros z Hz Hne; unfold aq in *; cbn [tx_fv In] in *; rewrite ?in_app_iff; destruct Hz as [[-> | Hz] | Hz]; tauto
        | exact H1 | exact H2 | ].
      exact (IHb (x :: B) (S k) _ _ _ G1 G2).
  - reflexivity.
  - rewrite (IHh B k ren E E'), (IHtl B k ren E E') by aq_sub H1 H2. reflexivity.
  - (* EFold *)
    rewrite (IHl B k ren E E'), (IHi B k ren E E') by aq_sub H1 H2.
    destruct (eval E l) as [vl|]; [| reflexivity]. destruct (eval E i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | hd IHhd tl IHtl]; try reflexivity.
    cbn -[eval anorm cn rn lookup]. rewrite IHtl.
    match goal with |- match ?g with Some _ => _ | None => None end = _ => destruct g as [va|] end; [| reflexivity].
    (* the accumulator first ([cn k]), then the element ([cn (S k)]) *)
    destruct (anorm_bind1 (aq B (EFold l i x acc b)) (fun z => aq (x :: acc :: B) b z /\ z <> x) acc k ren E E' va)
      as [G1 G2]; [| exact H1 | exact H2 |].
    { intros z [Hz Hzx] Hne. unfold aq in *. cbn [tx_fv In] in *. rewrite ?in_app_iff. destruct Hz as [[-> | [-> | Hz]] | Hz]; tauto. }
    destruct (anorm_bind1 (fun z => aq (x :: acc :: B) b z /\ z <> x) (aq (x :: acc :: B) b) x (S k)
                ((acc, cn k) :: ren) ((acc, va) :: E) ((cn k, va) :: E') hd) as [G3 G4]; [| exact G1 | exact G2 |].
    { intros z Hz Hne. split; assumption. }
    exact (IHb (x :: acc :: B) (S (S k)) _ _ _ G3 G4).
Qed.

Lemma cn_not_tx : forall k, cn k <> tx_var.
Proof. intros k H. unfold cn, tx_var in H. simpl in H. injection H as H. discriminate. Qed.

(* an opaque term's expression: [tx_lets] makes it read nothing but [tx_var] *)
Lemma anorm_lets : forall ys e vt, (forall z, In z (tx_fv [] e) -> In z ys) ->
  eval [(tx_var, vt)] (anorm 0 [] (tx_lets ys e)) = eval [(tx_var, vt)] (tx_lets ys e).
Proof.
  intros ys e vt Hys. apply (anorm_eval (tx_lets ys e) [] 0 []).
  - intros y [[] | Hy]. destruct (tx_lets_fv ys e y Hy) as [-> | [H1 H2]]; [| exfalso; exact (H2 (Hys y H1))].
    exists vt. split; reflexivity.
  - intros y [[] | Hy] k' _. destruct (tx_lets_fv ys e y Hy) as [-> | [H1 H2]]; [| exfalso; exact (H2 (Hys y H1))].
    unfold rn. simpl. intros E. symmetry in E. exact (cn_not_tx k' E).
Qed.

(** [m] and [V] give each variable bound in [E] its value. *)
Definition agrees (m : tmap) (E : env) (V : valuation) : Prop :=
  forall x v t, lookup E x = Some v -> m x = Some t -> tsem V t = Some v.

Lemma opaque_sound : forall bl m e E V t v,
  agrees m E V -> (forall y, In y bl -> exists w, lookup E y = Some w) ->
  opaque bl m e = Some t -> eval E e = Some v -> tsem V t = Some v.
Proof.
  intros bl m e E V t v HA Hbl Ho He. unfold opaque in Ho. cbv zeta in Ho.
  destruct (existsb (String.eqb tx_var) (nodup string_dec (tx_fv [] e))) eqn:Hx; [discriminate |].
  destruct (tx_terms bl m (nodup string_dec (tx_fv [] e))) as [ts|] eqn:Hts; [| discriminate].
  injection Ho as <-.
  assert (Hni : ~ In tx_var (nodup string_dec (tx_fv [] e))).
  { intros H. assert (Hc : existsb (String.eqb tx_var) (nodup string_dec (tx_fv [] e)) = true)
      by (apply existsb_exists; exists tx_var; split; [exact H | apply String.eqb_refl]).
    congruence. }
  destruct (tx_tuple_def V bl m _ ts Hts) as [vt Hvt].
  { intros y u Hy Hm. destruct (Hbl y Hy) as [w Hw]. exists w. eapply HA; eauto. }
  destruct (tx_lets_eval V bl m e _ ts vt [] Hts Hni Hvt) as [Ef [Hev [Hin _]]].
  cbn [tsem]. rewrite Hvt, anorm_lets by (intros z Hz; apply nodup_In, Hz). rewrite Hev.
  apply (eval_fv_mono e [] E Ef v He); [intros y [] |].
  intros y w Hy Hl.
  assert (Hy' : In y (nodup string_dec (tx_fv [] e))) by (apply nodup_In; exact Hy).
  destruct (Hin y Hy') as [t0 [Hm Hl']]. rewrite Hl'. eapply HA; eauto.
Qed.

(* and the converse: an opaque term's value is its expression's, when each
   variable's term has exactly the variable's value *)
Lemma opaque_complete : forall bl m e E V t v,
  (forall x u, m x = Some u -> lookup E x = tsem V u) ->
  opaque bl m e = Some t -> tsem V t = Some v -> eval E e = Some v.
Proof.
  intros bl m e E V t v HC Ho Hv. unfold opaque in Ho. cbv zeta in Ho.
  destruct (existsb (String.eqb tx_var) (nodup string_dec (tx_fv [] e))) eqn:Hx; [discriminate |].
  destruct (tx_terms bl m (nodup string_dec (tx_fv [] e))) as [ts|] eqn:Hts; [| discriminate].
  injection Ho as <-.
  assert (Hni : ~ In tx_var (nodup string_dec (tx_fv [] e))).
  { intros H. assert (Hc : existsb (String.eqb tx_var) (nodup string_dec (tx_fv [] e)) = true)
      by (apply existsb_exists; exists tx_var; split; [exact H | apply String.eqb_refl]).
    congruence. }
  cbn [tsem] in Hv. destruct (tsem V (tx_tuple ts)) as [vt|] eqn:Hvt; [| discriminate].
  destruct (tx_lets_eval V bl m e _ ts vt [] Hts Hni Hvt) as [Ef [Hev [Hin _]]].
  rewrite anorm_lets in Hv by (intros z Hz; apply nodup_In, Hz). rewrite Hev in Hv.
  apply (eval_fv_mono e [] Ef E v Hv); [intros y [] |].
  intros y w Hy Hl.
  assert (Hy' : In y (nodup string_dec (tx_fv [] e))) by (apply nodup_In; exact Hy).
  destruct (Hin y Hy') as [t0 [Hm Hl']]. rewrite (HC y t0 Hm), <- Hl'. exact Hl.
Qed.

Fixpoint trs (bl : list string) (m : tmap) (e : expr) : option tm :=
  match e with
  | EVar x => m x
  | EConst v _ => Some (TC v)
  | EUn o a => match trs bl m a with Some ta => Some (TUn o ta) | None => opaque bl m e end
  | EBin o a b =>
      match trs bl m a, trs bl m b with
      | Some ta, Some tb => Some (TBin o ta tb)
      | _, _ => opaque bl m e
      end
  | EPair a b =>
      match trs bl m a, trs bl m b with
      | Some ta, Some tb => Some (TPr ta tb)
      | _, _ => opaque bl m e
      end
  | EIf c a b =>
      match trs bl m c, trs bl m a, trs bl m b with
      | Some tc, Some ta, Some tb => Some (TIf tc ta tb)
      | _, _, _ => opaque bl m e
      end
  | ELet x a b =>
      match trs bl m a with
      | Some ta =>
          match trs (x :: bl) (fun y => if String.eqb y x then Some ta else m y) b with
          | Some tb => Some tb
          | None => opaque bl m e
          end
      | None => opaque bl m e
      end
  | _ => opaque bl m e
  end.

(** The translation: no [let] around the expression yet. *)
Definition tr (m : tmap) (e : expr) : option tm := trs [] m e.

Theorem trs_sound : forall e bl m E V t v,
  agrees m E V -> (forall y, In y bl -> exists w, lookup E y = Some w) ->
  trs bl m e = Some t -> eval E e = Some v -> tsem V t = Some v.
Proof.
  induction e as [x | c ty | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa
                 | ty a IHa | ty a IHa | a IHa x l IHl y r IHr | c IHc a IHa b IHb
                 | x a IHa b IHb | ty | h IHh tl IHtl | l IHl i IHi x acc b IHb];
    intros bl m E V t v HA Hbl Ht He; simpl in Ht;
    try (eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]).
  - (* EVar *) eapply HA; eauto.
  - (* EConst *) simpl in He. inversion Ht; inversion He; subst. reflexivity.
  - (* EUn *)
    destruct (trs bl m a) as [ta|] eqn:Hta; [| eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]].
    inversion Ht; subst. simpl in *.
    destruct (eval E a) as [va|] eqn:Hea; try discriminate.
    rewrite (IHa bl m E V ta va HA Hbl Hta Hea). exact He.
  - (* EBin *)
    destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]).
    inversion Ht; subst. simpl in *.
    destruct (eval E a) as [va|] eqn:Hea; try discriminate.
    destruct (eval E b) as [vb|] eqn:Heb; try discriminate.
    rewrite (IHa bl m E V ta va HA Hbl Hta Hea), (IHb bl m E V tb vb HA Hbl Htb Heb). exact He.
  - (* EPair *)
    destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]).
    inversion Ht; subst. simpl in *.
    destruct (eval E a) as [va|] eqn:Hea; try discriminate.
    destruct (eval E b) as [vb|] eqn:Heb; try discriminate.
    rewrite (IHa bl m E V ta va HA Hbl Hta Hea), (IHb bl m E V tb vb HA Hbl Htb Heb). exact He.
  - (* EIf *)
    destruct (trs bl m c) as [tc|] eqn:Htc; destruct (trs bl m a) as [ta|] eqn:Hta; destruct (trs bl m b) as [tb|] eqn:Htb;
      try (eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]).
    inversion Ht; subst. simpl in *.
    destruct (eval E c) as [vc|] eqn:Hec; try discriminate.
    rewrite (IHc bl m E V tc vc HA Hbl Htc Hec).
    destruct vc as [| [|] | | | | | | |]; try discriminate; eauto.
  - (* ELet *)
    destruct (trs bl m a) as [ta|] eqn:Hta; [| eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]].
    destruct (trs (x :: bl) (fun y => if String.eqb y x then Some ta else m y) b) as [tb|] eqn:Htb;
      [| eapply opaque_sound; [exact HA | exact Hbl | exact Ht | exact He]].
    inversion Ht; subst. simpl in He.
    destruct (eval E a) as [va|] eqn:Hea; try discriminate.
    eapply IHb; [| | exact Htb | exact He].
    + intros y w u Hy Hm. simpl in Hy. destruct (String.eqb y x).
      * inversion Hy; inversion Hm; subst. eapply IHa; eauto.
      * eapply HA; eauto.
    + intros y [<- | Hy]; simpl.
      * rewrite String.eqb_refl. eauto.
      * destruct (String.eqb y x); eauto.
Qed.

Theorem tr_sound : forall e m E V t v,
  agrees m E V -> tr m e = Some t -> eval E e = Some v -> tsem V t = Some v.
Proof. intros e m E V t v HA Ht He. eapply (trs_sound e []); [exact HA | intros y [] | exact Ht | exact He]. Qed.

(** ** Facts about values, and formulas over them *)

(** [LTrue t]: [t] evaluates to [true]; [LFalse t]: to [false]. *)
Inductive lit : Type := LTrue (t : tm) | LFalse (t : tm).

Definition lit_holds (V : valuation) (l : lit) : Prop :=
  match l with
  | LTrue t => tsem V t = Some (VBool true)
  | LFalse t => tsem V t = Some (VBool false)
  end.

Inductive hf : Type :=
| HT
| HF
| HL (l : lit)
| HA (a b : hf)
| HO (a b : hf).

Fixpoint hf_holds (V : valuation) (h : hf) : Prop :=
  match h with
  | HT => True
  | HF => False
  | HL l => lit_holds V l
  | HA a b => hf_holds V a /\ hf_holds V b
  | HO a b => hf_holds V a \/ hf_holds V b
  end.

(** A condition as something known. A conjunction is split, and a [let]
    looked through, so the parts the checker can translate are kept even
    when another part (a fold, say) is opaque to it. *)
Definition guard_lit (m : tmap) (e : expr) : hf :=
  match tr m e with Some t => HL (LTrue t) | None => HT end.

Fixpoint guard_hf (m : tmap) (e : expr) : hf :=
  match e with
  | EBin OAnd a b => HA (guard_hf m a) (guard_hf m b)
  | ELet x a b =>
      match tr m a with
      | Some ta => guard_hf (fun y => if String.eqb y x then Some ta else m y) b
      | None => guard_lit m e
      end
  | _ => guard_lit m e
  end.

Lemma guard_lit_sound : forall e m E V, agrees m E V -> eval E e = Some (VBool true) ->
  hf_holds V (guard_lit m e).
Proof.
  intros e m E V HA He. unfold guard_lit.
  destruct (tr m e) as [t|] eqn:Ht; simpl; [eapply tr_sound; eauto | exact I].
Qed.

Lemma guard_hf_sound : forall e m E V, agrees m E V -> eval E e = Some (VBool true) ->
  hf_holds V (guard_hf m e).
Proof.
  induction e; intros m E V HA He; try (cbn [guard_hf]; eapply guard_lit_sound; eassumption).
  - (* EBin *)
    destruct o; try (cbn [guard_hf]; eapply guard_lit_sound; eassumption).
    simpl. simpl in He.
    destruct (eval E e1) as [va|] eqn:Hea; try discriminate.
    destruct (eval E e2) as [vb|] eqn:Heb; try discriminate.
    destruct va as [| [|] | | | | | | |]; destruct vb as [| [|] | | | | | | |]; simpl in He; try discriminate.
    split; [eapply IHe1 | eapply IHe2]; eauto.
  - (* ELet *)
    simpl. destruct (tr m e1) as [ta|] eqn:Hta; [| eapply guard_lit_sound; eassumption].
    simpl in He. destruct (eval E e1) as [va|] eqn:Hea; try discriminate.
    eapply IHe2; [| exact He].
    intros y w u Hy Hm. simpl in Hy. destruct (String.eqb y x).
    + inversion Hy; inversion Hm; subst. eapply tr_sound; eauto.
    + eapply HA; eauto.
Qed.

(** Types of atoms, for knowing which terms are integers. *)
Definition aenv := atom -> option ty.

Definition vtyped (G : aenv) (V : valuation) : Prop :=
  forall a t, G a = Some t -> check_value (V a) t = true.

Definition is_int (G : aenv) (t : tm) : bool :=
  match t with
  | TA a => match G a with Some TInt => true | _ => false end
  | TC (VInt _) => true
  | TBin (OAdd | OSub | OMul | ODiv | OMod | OByte | OFind) _ _ => true
  | TUn (ONeg | OStrLen | OCharLen | OParseInt) _ => true
  | _ => false
  end.

Lemma is_int_ok : forall G V t v,
  vtyped G V -> is_int G t = true -> tsem V t = Some v -> exists z, v = VInt z.
Proof.
  intros G V t v HV Hi Ht. destruct t as [a | c | o a | o a b | c a b | pa pb | px pe pa]; simpl in Hi.
  - destruct (G a) as [[]|] eqn:Ha; try discriminate.
    simpl in Ht. inversion Ht; subst. apply canon_int. apply HV. exact Ha.
  - destruct c; try discriminate. simpl in Ht. inversion Ht; eauto.
  - apply tsem_un in Ht as [va [_ Hv]].
    destruct o; try discriminate; destruct va; simpl in Hv; inversion Hv; eauto.
  - apply tsem_bin in Ht as [va [vb [_ [_ Hv]]]].
    destruct o; try discriminate; destruct va, vb; simpl in Hv;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; simpl in H; try discriminate H end;
      inversion Hv; eauto.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.

Definition is_str (G : aenv) (t : tm) : bool :=
  match t with
  | TA a => match G a with Some TStr => true | _ => false end
  | TC (VStr _) => true
  | TBin (OConcat | OHmac | OPwHash | OSlice | ORepeat | OSliceChars) _ _ => true
  | TUn (OShow | OEscape | OJoin | OLower | OUpper | OSha256 | OFromByte) _ => true
  | _ => false
  end.

Lemma is_str_ok : forall G V t v,
  vtyped G V -> is_str G t = true -> tsem V t = Some v -> exists s, v = VStr s.
Proof.
  intros G V t v HV Hs Ht. destruct t as [a | c | o a | o a b | c a b | pa pb | px pe pa]; simpl in Hs.
  - destruct (G a) as [[]|] eqn:Ha; try discriminate.
    simpl in Ht. inversion Ht; subst. apply canon_str. apply HV. exact Ha.
  - destruct c; try discriminate. simpl in Ht. inversion Ht; eauto.
  - apply tsem_un in Ht as [va [_ Hv]].
    destruct o; try discriminate; destruct va; simpl in Hv;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; simpl in H; try discriminate H end;
      inversion Hv; eauto.
  - apply tsem_bin in Ht as [va [vb [_ [_ Hv]]]].
    destruct o; try discriminate; destruct va, vb; simpl in Hv;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; simpl in H; try discriminate H end;
      inversion Hv; eauto.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.

(** One step of breaking a fact apart: [&&], [||], [!], [if], and an integer
    [!=] (which becomes [<] or [>]). *)
Definition expand (G : aenv) (l : lit) : option hf :=
  match l with
  | LTrue (TBin OAnd a b) => Some (HA (HL (LTrue a)) (HL (LTrue b)))
  | LFalse (TBin OAnd a b) => Some (HO (HL (LFalse a)) (HL (LFalse b)))
  | LTrue (TBin OOr a b) => Some (HO (HL (LTrue a)) (HL (LTrue b)))
  | LFalse (TBin OOr a b) => Some (HA (HL (LFalse a)) (HL (LFalse b)))
  | LTrue (TUn ONot a) => Some (HL (LFalse a))
  | LFalse (TUn ONot a) => Some (HL (LTrue a))
  | LTrue (TIf c a b) =>
      Some (HO (HA (HL (LTrue c)) (HL (LTrue a))) (HA (HL (LFalse c)) (HL (LTrue b))))
  | LFalse (TIf c a b) =>
      Some (HO (HA (HL (LTrue c)) (HL (LFalse a))) (HA (HL (LFalse c)) (HL (LFalse b))))
  | LFalse (TBin OEq a b) =>
      if is_int G a && is_int G b
      then Some (HO (HL (LTrue (TBin OLt a b))) (HL (LTrue (TBin OLt b a))))
      else None
  | _ => None
  end.

Lemma expand_sound : forall G V l h,
  vtyped G V -> lit_holds V l -> expand G l = Some h -> hf_holds V h.
Proof.
  intros G V l h HV Hl He.
  destruct l as [t|t]; destruct t as [a | c | o a | o a b | c a b | pa pb | px pe pa]; simpl in He; try discriminate.
  - (* LTrue (TUn _ _) *)
    destruct o; try discriminate. inversion He; subst. simpl in *.
    destruct (tsem V a) as [[]|]; try discriminate. destruct b; simpl in Hl; inversion Hl; auto.
  - (* LTrue (TBin _ _ _) *)
    simpl in Hl. destruct (tsem V a) as [va|] eqn:Ha; destruct (tsem V b) as [vb|] eqn:Hb;
      try discriminate.
    destruct o; try discriminate; inversion He; subst; simpl;
      destruct va; try discriminate; destruct vb; try discriminate;
      simpl in Hl; injection Hl as Hl'.
    + apply andb_true_iff in Hl' as [H1 H2]. subst. split; assumption.
    + apply orb_true_iff in Hl' as [H1 | H1]; subst; [left | right]; assumption.
  - (* LTrue (TIf _ _ _) *)
    inversion He; subst. simpl in *.
    destruct (tsem V c) as [[| [|] | | | | | | |]|]; try discriminate; auto.
  - (* LFalse (TUn _ _) *)
    destruct o; try discriminate. inversion He; subst. simpl in *.
    destruct (tsem V a) as [[]|]; try discriminate. destruct b; simpl in Hl; inversion Hl; auto.
  - (* LFalse (TBin _ _ _) *)
    simpl in Hl. destruct (tsem V a) as [va|] eqn:Ha; destruct (tsem V b) as [vb|] eqn:Hb;
      try discriminate.
    destruct o; try discriminate.
    + (* OEq *)
      destruct (is_int G a && is_int G b) eqn:Hi; try discriminate.
      apply andb_true_iff in Hi as [Hia Hib].
      destruct (is_int_ok G V a va HV Hia Ha) as [x ->].
      destruct (is_int_ok G V b vb HV Hib Hb) as [y ->].
      inversion He; subst. simpl. rewrite Ha, Hb. simpl.
      simpl in Hl. injection Hl as Hne.
      assert (x <> y) by (intros ->; rewrite value_eqb_refl in Hne; discriminate).
      destruct (Z.lt_total x y) as [Hxy | [Hxy | Hxy]]; [left | contradiction | right];
        f_equal; f_equal; apply Z.ltb_lt; lia.
    + inversion He; subst. simpl.
      destruct va; try discriminate; destruct vb; try discriminate.
      simpl in Hl. injection Hl as Hl'. apply andb_false_iff in Hl' as [H1 | H1]; subst;
        [left | right]; assumption.
    + inversion He; subst. simpl.
      destruct va; try discriminate; destruct vb; try discriminate.
      simpl in Hl. injection Hl as Hl'. apply orb_false_iff in Hl' as [H1 H2]. subst.
      split; assumption.
  - (* LFalse (TIf _ _ _) *)
    inversion He; subst. simpl in *.
    destruct (tsem V c) as [[| [|] | | | | | | |]|]; try discriminate; auto.
Qed.

(** A value chosen by [if] inside a comparison or an operation: the two
    cases, [x == (if c then a else b)] as [c && x == a] or [!c && x == b]. *)
Definition lit_of (pos : bool) (t : tm) : lit := if pos then LTrue t else LFalse t.

Definition if_split (pos : bool) (mk : tm -> tm) (c a b : tm) : hf :=
  HO (HA (HL (LTrue c)) (HL (lit_of pos (mk a)))) (HA (HL (LFalse c)) (HL (lit_of pos (mk b)))).

(** Locate the leftmost [TIf] inside a strict [TUn]/[TBin] context, so sums
    and nested combinations of [if] expressions split completely. *)
Fixpoint find_if (t : tm) : option ((tm -> tm) * tm * tm * tm) :=
  match t with
  | TIf c a b => Some (fun z => z, c, a, b)
  | TUn o x =>
      match find_if x with
      | Some (mk, c, a, b) => Some (fun z => TUn o (mk z), c, a, b)
      | None => None
      end
  | TBin o x y =>
      match find_if x with
      | Some (mk, c, a, b) => Some (fun z => TBin o (mk z) y, c, a, b)
      | None =>
          match find_if y with
          | Some (mk, c, a, b) => Some (fun z => TBin o x (mk z), c, a, b)
          | None => None
          end
      end
  | _ => None
  end.

Definition expand_if (l : lit) : option hf :=
  let '(pos, t) := match l with LTrue t => (true, t) | LFalse t => (false, t) end in
  match t with
  | TUn _ _ | TBin _ _ _ =>
      match find_if t with
      | Some (mk, c, a, b) => Some (if_split pos mk c a b)
      | None => None
      end
  | _ => None
  end.

Lemma find_if_sound : forall V t mk c a b,
  find_if t = Some (mk, c, a, b) ->
  mk (TIf c a b) = t /\
  (forall z1 z2, tsem V z1 = tsem V z2 -> tsem V (mk z1) = tsem V (mk z2)) /\
  (forall z w, tsem V (mk z) = Some w -> exists u, tsem V z = Some u).
Proof.
  intros V t. induction t as [x | v | o x IHx | o x IHx y IHy | c' _ a' _ b' _ | pa _ pb _ | px pe pa _];
    intros mk c a b H; cbn [find_if] in H; try discriminate.
  - destruct (find_if x) as [[[[mk' c'] a'] b']|] eqn:E; [| discriminate].
    injection H as <- <- <- <-.
    destruct (IHx mk' c' a' b' eq_refl) as [Heq [Hcong Hstrict]].
    repeat split.
    + rewrite Heq. reflexivity.
    + intros z1 z2 Ez. cbn [tsem]. rewrite (Hcong z1 z2 Ez). reflexivity.
    + intros z w Hw. apply tsem_un in Hw as [vu [Hu _]]. exact (Hstrict z vu Hu).
  - destruct (find_if x) as [[[[mk' c'] a'] b']|] eqn:Ex.
    + injection H as <- <- <- <-.
      destruct (IHx mk' c' a' b' eq_refl) as [Heq [Hcong Hstrict]].
      repeat split.
      * rewrite Heq. reflexivity.
      * intros z1 z2 Ez. cbn [tsem]. rewrite (Hcong z1 z2 Ez). reflexivity.
      * intros z w Hw. apply tsem_bin in Hw as [vu [_ [Hu _]]]. exact (Hstrict z vu Hu).
    + destruct (find_if y) as [[[[mk' c'] a'] b']|] eqn:Ey; [| discriminate].
      injection H as <- <- <- <-.
      destruct (IHy mk' c' a' b' eq_refl) as [Heq [Hcong Hstrict]].
      repeat split.
      * rewrite Heq. reflexivity.
      * intros z1 z2 Ez. cbn [tsem]. rewrite (Hcong z1 z2 Ez). reflexivity.
      * intros z w Hw. apply tsem_bin in Hw as [_ [vu [_ [Hu _]]]]. exact (Hstrict z vu Hu).
  - injection H as <- <- <- <-.
    repeat split; [intros z1 z2 E; exact E | intros z w Hw; eauto].
Qed.

Lemma if_split_sound : forall V pos mk c a b,
  (forall z1 z2, tsem V z1 = tsem V z2 -> tsem V (mk z1) = tsem V (mk z2)) ->
  (forall z w, tsem V (mk z) = Some w -> exists u, tsem V z = Some u) ->
  lit_holds V (lit_of pos (mk (TIf c a b))) -> hf_holds V (if_split pos mk c a b).
Proof.
  intros V pos mk c a b Hcong Hstrict Hl.
  assert (Hd : exists w, tsem V (mk (TIf c a b)) = Some w) by (destruct pos; simpl in Hl; eauto).
  destruct Hd as [w Hw]. destruct (Hstrict _ _ Hw) as [u Hu]. simpl in Hu.
  unfold if_split. simpl.
  destruct (tsem V c) as [[| [|] | | | | | | |]|] eqn:Hc; try discriminate.
  - left. split; [reflexivity |].
    assert (E : tsem V (mk a) = tsem V (mk (TIf c a b))) by (apply Hcong; simpl; rewrite Hc; reflexivity).
    destruct pos; simpl in *; rewrite E; exact Hl.
  - right. split; [reflexivity |].
    assert (E : tsem V (mk b) = tsem V (mk (TIf c a b))) by (apply Hcong; simpl; rewrite Hc; reflexivity).
    destruct pos; simpl in *; rewrite E; exact Hl.
Qed.

Lemma expand_if_sound : forall V l h, lit_holds V l -> expand_if l = Some h -> hf_holds V h.
Proof.
  intros V l h Hl He.
  assert (Hpos : exists pos t, l = lit_of pos t) by (destruct l as [t|t]; [exists true | exists false]; eauto).
  destruct Hpos as [pos [t ->]].
  assert (Ht : expand_if (lit_of pos t) =
    match t with
    | TUn _ _ | TBin _ _ _ =>
        match find_if t with
        | Some (mk, c, a, b) => Some (if_split pos mk c a b)
        | None => None
        end
    | _ => None
    end) by (destruct pos; reflexivity).
  rewrite Ht in He. clear Ht.
  destruct t as [ | | o x | o x y | | | ]; try discriminate;
  destruct (find_if _) as [[[[mk c] a] b]|] eqn:Hf; try discriminate;
  injection He as <-;
  destruct (find_if_sound V _ mk c a b Hf) as [Heq [Hcong Hstrict]];
  apply (if_split_sound V pos mk c a b Hcong Hstrict); rewrite Heq; exact Hl.
Qed.

Definition expand_any (G : aenv) (l : lit) : option hf :=
  match expand G l with Some h => Some h | None => expand_if l end.

Lemma expand_any_sound : forall G V l h,
  vtyped G V -> lit_holds V l -> expand_any G l = Some h -> hf_holds V h.
Proof.
  unfold expand_any. intros G V l h HV Hl He.
  destruct (expand G l) as [h'|] eqn:E.
  - injection He as <-. eapply expand_sound; eauto.
  - eapply expand_if_sound; eauto.
Qed.

(** ** The decision procedure *)

(** *** Equalities

    Terms known to be equal are grouped into classes; every term of a class
    has the same value. A class holding two different constants, or a known
    difference inside one class, is a contradiction. *)

Definition cls_ok (V : valuation) (c : list tm) : Prop :=
  exists v, forall t, In t c -> tsem V t = Some v.

Fixpoint extract (t : tm) (cls : list (list tm)) : list tm * list (list tm) :=
  match cls with
  | [] => ([t], [])
  | c :: cls' =>
      if existsb (tm_eqb t) c then (c, cls')
      else let (c', rest) := extract t cls' in (c', c :: rest)
  end.

Lemma extract_ok : forall V t cls v, tsem V t = Some v -> Forall (cls_ok V) cls ->
  let (c, rest) := extract t cls in
  (forall u, In u c -> tsem V u = Some v) /\ Forall (cls_ok V) rest.
Proof.
  intros V t cls v Ht. induction cls as [|c cls IH]; simpl; intros Hok.
  - split; [intros u [<- | []]; exact Ht | constructor].
  - inversion Hok as [|c' cls' [w Hw] Hok']; subst.
    destruct (existsb (tm_eqb t) c) eqn:He.
    + apply existsb_exists in He as [u [Hu Hut]]. apply tm_eqb_eq in Hut. subst u.
      rewrite (Hw t Hu) in Ht. inversion Ht; subst. split; auto.
    + destruct (extract t cls) as [c' rest]. destruct (IH Hok') as [H1 H2].
      split; auto. constructor; [exists w; exact Hw | exact H2].
Qed.

(* a constant first, when a class has one: it is then the class's representative ([rep]) *)
Definition tc_first (c : list tm) : bool := match c with TC _ :: _ => true | _ => false end.

Definition add_eq (p : tm * tm) (cls : list (list tm)) : list (list tm) :=
  let (ca, rest) := extract (fst p) cls in
  let (cb, rest') := extract (snd p) rest in
  (if tc_first cb && negb (tc_first ca) then cb ++ ca else ca ++ cb) :: rest'.

Lemma add_eq_ok : forall V a b v cls,
  tsem V a = Some v -> tsem V b = Some v -> Forall (cls_ok V) cls ->
  Forall (cls_ok V) (add_eq (a, b) cls).
Proof.
  intros V a b v cls Ha Hb Hok. unfold add_eq. simpl.
  pose proof (extract_ok V a cls v Ha Hok) as Hx.
  destruct (extract a cls) as [ca rest]. destruct Hx as [Hca Hrest].
  pose proof (extract_ok V b rest v Hb Hrest) as Hy.
  destruct (extract b rest) as [cb rest']. destruct Hy as [Hcb Hrest'].
  constructor; auto. exists v. intros u Hu.
  destruct (tc_first cb && negb (tc_first ca)); apply in_app_or in Hu as [Hu | Hu]; auto.
Qed.

(** What the facts say about equality: [a == b] is true, and every fact
    [t] (true or false) equates [t] with that constant. *)
Definition eq_pairs (lits : list lit) : list (tm * tm) :=
  flat_map (fun l =>
    match l with
    | LTrue (TBin OEq a b) => [(a, b); (TBin OEq a b, TC (VBool true))]
    | LTrue t => [(t, TC (VBool true))]
    | LFalse t => [(t, TC (VBool false))]
    end) lits.

Definition pair_ok (V : valuation) (p : tm * tm) : Prop :=
  exists v, tsem V (fst p) = Some v /\ tsem V (snd p) = Some v.

Lemma eq_pairs_ok : forall V lits, Forall (lit_holds V) lits -> Forall (pair_ok V) (eq_pairs lits).
Proof.
  intros V lits H. apply Forall_forall. intros p Hp. unfold eq_pairs in Hp.
  apply in_flat_map in Hp as [l [Hl Hp]]. rewrite Forall_forall in H. specialize (H l Hl).
  destruct l as [t|t]; simpl in H.
  - destruct t as [a | c | o a | o a b | c a b | pa pb | px pe pa];
      try (destruct Hp as [<- | []]; eexists; split; [exact H | reflexivity]).
    destruct o; try (destruct Hp as [<- | []]; eexists; split; [exact H | reflexivity]).
    destruct Hp as [<- | [<- | []]].
    + apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]]. simpl in Hv. injection Hv as Hv'.
      apply value_eqb_eq in Hv'. subst. exists vb. auto.
    + eexists; split; [exact H | reflexivity].
  - destruct Hp as [<- | []]. eexists; split; [exact H | reflexivity].
Qed.

Definition classes (lits : list lit) : list (list tm) :=
  fold_right add_eq [] (eq_pairs lits).

Lemma classes_ok : forall V lits, Forall (lit_holds V) lits -> Forall (cls_ok V) (classes lits).
Proof.
  intros V lits H. unfold classes. pose proof (eq_pairs_ok V lits H) as Hp.
  induction (eq_pairs lits) as [|[a b] ps IH]; simpl; [constructor |].
  inversion Hp as [|p' ps' [v [Ha Hb]] Hps]; subst. simpl in Ha, Hb.
  eapply add_eq_ok; eauto.
Qed.

Definition consts (c : list tm) : list value :=
  flat_map (fun t => match t with TC v => [v] | _ => [] end) c.

(** Constructor shape disjointness: two terms in the same equivalence class
    cannot evaluate to values with incompatible outer constructors (e.g.
    [VInl _] vs [VInr _], [VNil] vs [VCons _ _], or distinct nested sum tags
    representing enum/union/option/result cases). *)
Inductive cshape : Type :=
| CSAny
| CSAtom (tag : nat)
| CSInl (s : cshape)
| CSInr (s : cshape).

Fixpoint val_cshape (v : value) : cshape :=
  match v with
  | VUnit => CSAtom 0
  | VBool _ => CSAtom 1
  | VInt _ => CSAtom 2
  | VStr _ => CSAtom 3
  | VPair _ _ => CSAtom 4
  | VNil => CSAtom 5
  | VCons _ _ => CSAtom 6
  | VInl a => CSInl (val_cshape a)
  | VInr b => CSInr (val_cshape b)
  end.

Fixpoint expr_cshape (e : expr) : cshape :=
  match e with
  | EConst v _ => val_cshape v
  | EPair _ _ => CSAtom 4
  | ENil _ => CSAtom 5
  | ECons _ _ => CSAtom 6
  | EInl _ a => CSInl (expr_cshape a)
  | EInr _ b => CSInr (expr_cshape b)
  | ELet _ _ b => expr_cshape b
  | _ => CSAny
  end.

Definition tm_cshape (t : tm) : cshape :=
  match t with
  | TC v => val_cshape v
  | TPr _ _ => CSAtom 4
  | TE _ e _ => expr_cshape e
  | _ => CSAny
  end.

Fixpoint cshape_compat (s1 s2 : cshape) : bool :=
  match s1, s2 with
  | CSAny, _ | _, CSAny => true
  | CSAtom a, CSAtom b => Nat.eqb a b
  | CSInl x, CSInl y | CSInr x, CSInr y => cshape_compat x y
  | _, _ => false
  end.

Lemma cshape_compat_refl : forall s, cshape_compat s s = true.
Proof.
  induction s as [| n | s IH | s IH]; simpl; [reflexivity | apply Nat.eqb_refl | exact IH | exact IH].
Qed.

Lemma cshape_compat_val : forall v s1 s2,
  cshape_compat s1 (val_cshape v) = true ->
  cshape_compat s2 (val_cshape v) = true ->
  cshape_compat s1 s2 = true.
Proof.
  induction v as [| b | z | s | a _ b _ | a IHa | b IHb | | h _ t _]; intros s1 s2 H1 H2;
    destruct s1 as [| n1 | x1 | x1]; destruct s2 as [| n2 | x2 | x2]; simpl in *; try reflexivity; try discriminate.
  all: try (apply Nat.eqb_eq in H1; apply Nat.eqb_eq in H2; subst; apply Nat.eqb_refl).
  - apply IHa; assumption.
  - apply IHb; assumption.
Qed.

Lemma expr_cshape_ok : forall e E v,
  eval E e = Some v -> cshape_compat (expr_cshape e) (val_cshape v) = true.
Proof.
  induction e as [x | v0 t0 | o a _ | o a _ b _ | a _ b _ | a _ | a _
                  | tr a IH | tl a IH | a _ x l _ y r _ | c _ a _ b _
                  | x a _ b IHb | t0 | h _ tl _ | l _ i _ x acc b _];
    intros E v He; simpl; try reflexivity.
  - simpl in He. injection He as <-. apply cshape_compat_refl.
  - simpl in He. destruct (eval E a); [| discriminate]. destruct (eval E b); [| discriminate].
    injection He as <-. reflexivity.
  - simpl in He. destruct (eval E a) as [va|] eqn:Ea; [| discriminate].
    injection He as <-. simpl. eapply IH; eauto.
  - simpl in He. destruct (eval E a) as [va|] eqn:Ea; [| discriminate].
    injection He as <-. simpl. eapply IH; eauto.
  - simpl in He. destruct (eval E a) as [va|] eqn:Ea; [| discriminate].
    eapply IHb; eauto.
  - simpl in He. injection He as <-. reflexivity.
  - simpl in He. destruct (eval E h); [| discriminate]. destruct (eval E tl); [| discriminate].
    injection He as <-. reflexivity.
Qed.

Lemma tm_cshape_ok : forall V t v,
  tsem V t = Some v -> cshape_compat (tm_cshape t) (val_cshape v) = true.
Proof.
  intros V t v Ht. destruct t as [a | v0 | o a | o a b | c a b | a b | x e a]; simpl; try reflexivity.
  - simpl in Ht. injection Ht as <-. apply cshape_compat_refl.
  - simpl in Ht. destruct (tsem V a); [| discriminate]. destruct (tsem V b); [| discriminate].
    injection Ht as <-. reflexivity.
  - simpl in Ht. destruct (tsem V a) as [va|]; [| discriminate].
    eapply expr_cshape_ok; eauto.
Qed.

Definition cshapes (c : list tm) : list cshape :=
  flat_map (fun t => match tm_cshape t with CSAny => [] | s => [s] end) c.

Definition cshape_list_clash (ss : list cshape) : bool :=
  existsb (fun s1 => existsb (fun s2 => negb (cshape_compat s1 s2)) ss) ss.

Lemma char_count_le_len : forall s, (char_count s <= String.length s)%nat.
Proof.
  induction s as [|c r IH]; unfold char_count in *; simpl; [lia |].
  destruct (cont c); simpl; lia.
Qed.

Lemma digits_str_len : forall ds acc,
  String.length (fold_left (fun a d => String (digit_char d) a) ds acc) = (length ds + String.length acc)%nat.
Proof.
  induction ds as [|d ds IH]; intros acc; simpl; [reflexivity |].
  rewrite IH. simpl. lia.
Qed.

Lemma digits_str_char_count : forall ds acc,
  char_count (fold_left (fun a d => String (digit_char d) a) ds acc) = (length ds + char_count acc)%nat.
Proof.
  induction ds as [|d ds IH]; intros acc; simpl; [reflexivity |].
  rewrite IH. unfold char_count. cbn [list_ascii_of_string char_count_l].
  assert (Hc : cont (digit_char d) = false).
  { unfold digit_char. do 10 (destruct d as [|d]; [reflexivity |]). reflexivity. }
  rewrite Hc. lia.
Qed.

Lemma pos_digits_nonnil : forall p, pos_digits p <> [].
Proof.
  intros p H. destruct (pos_digits_ok p) as [C _]. rewrite H in C. inversion C.
Qed.

Lemma show_int_nonempty : forall z,
  (1 <= String.length (show_int z))%nat /\ (1 <= char_count (show_int z))%nat.
Proof.
  intro z. rewrite show_int_eq. destruct z as [|p|p]; cbn [show_int_ref].
  - unfold char_count; simpl; lia.
  - unfold digits_str. rewrite digits_str_len, digits_str_char_count.
    pose proof (pos_digits_nonnil p). destruct (pos_digits p); [contradiction | simpl; lia].
  - unfold digits_str. cbn [String.length]. unfold char_count.
    cbn [list_ascii_of_string char_count_l]. simpl. lia.
Qed.

Lemma string_append_len : forall a b, String.length (a ++ b)%string = (String.length a + String.length b)%nat.
Proof. induction a as [|c a IH]; intro b; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Definition is_show_tm (t : tm) : bool := match t with TUn OShow _ => true | _ => false end.
Definition is_empty_str_tm (t : tm) : bool := match t with TC (VStr EmptyString) => true | _ => false end.

(** Two different constants, two incompatible constructor shapes, or [show(n) == ""] in one class. *)
Definition cls_clash (c : list tm) : bool :=
  (match consts c with
   | [] => false
   | v :: vs => existsb (fun w => negb (value_eqb v w)) vs
   end) || cshape_list_clash (cshapes c)
   || (existsb is_show_tm c && existsb is_empty_str_tm c).

Lemma cls_clash_sound : forall V c, cls_ok V c -> cls_clash c = true -> False.
Proof.
  intros V c [v Hv] Hc. unfold cls_clash in Hc.
  apply orb_true_iff in Hc as [Hc | Hc].
  - apply orb_true_iff in Hc as [Hc | Hc].
    + assert (Hk : forall w, In w (consts c) -> w = v).
      { intros w Hw. unfold consts in Hw. apply in_flat_map in Hw as [t [Ht Hw]].
        destruct t; try contradiction. destruct Hw as [<- | []].
        specialize (Hv _ Ht). simpl in Hv. inversion Hv; auto. }
      destruct (consts c) as [|w ws] eqn:Hcs; try discriminate.
      apply existsb_exists in Hc as [u [Hu Hne]].
      rewrite (Hk w (or_introl eq_refl)), (Hk u (or_intror Hu)) in Hne.
      rewrite value_eqb_refl in Hne. discriminate.
    + assert (Hs : forall s, In s (cshapes c) -> cshape_compat s (val_cshape v) = true).
      { intros s Hin. unfold cshapes in Hin. apply in_flat_map in Hin as [t [Ht Hs']].
        pose proof (tm_cshape_ok V t v (Hv t Ht)) as Hok.
        destruct (tm_cshape t); try contradiction; destruct Hs' as [<- | []]; exact Hok. }
      unfold cshape_list_clash in Hc.
      apply existsb_exists in Hc as [s1 [H1 Hc]].
      apply existsb_exists in Hc as [s2 [H2 Hne]].
      pose proof (cshape_compat_val v s1 s2 (Hs s1 H1) (Hs s2 H2)) as Hcomp.
      rewrite Hcomp in Hne. discriminate.
  - apply andb_true_iff in Hc as [Hsh Hemp].
    apply existsb_exists in Hsh as [t1 [Ht1 Hsh]].
    apply existsb_exists in Hemp as [t2 [Ht2 Hemp]].
    destruct t1 as [| | o a | | | |]; try discriminate; destruct o; try discriminate.
    destruct t2 as [| w | | | | |]; try discriminate; destruct w; try discriminate; destruct s; try discriminate.
    pose proof (Hv _ Ht1) as H1. pose proof (Hv _ Ht2) as H2.
    simpl in H2. injection H2 as <-.
    apply tsem_un in H1 as [va [_ H1]]. destruct va; simpl in H1; try discriminate.
    injection H1 as H1. pose proof (show_int_nonempty z) as [Hl _].
    rewrite H1 in Hl. simpl in Hl. lia.
Qed.

Definition same_cls (cls : list (list tm)) (a b : tm) : bool :=
  tm_eqb a b || existsb (fun c => existsb (tm_eqb a) c && existsb (tm_eqb b) c) cls.

(** A known difference between two terms of one class. *)
Definition diseq_clash (cls : list (list tm)) (lits : list lit) : bool :=
  existsb (fun l =>
    match l with
    | LFalse (TBin OEq a b) => same_cls cls a b
    | _ => false
    end) lits.

Lemma diseq_clash_gen : forall V cls lits, Forall (cls_ok V) cls ->
  Forall (lit_holds V) lits -> diseq_clash cls lits = true -> False.
Proof.
  intros V cls lits Hcls H Hc.
  apply existsb_exists in Hc as [l [Hl Hc]]. rewrite Forall_forall in H. specialize (H l Hl).
  destruct l as [t|t]; try discriminate.
  destruct t as [a0 | c | o a | o a b | c a b | pa pb | px pe pa]; try discriminate. destruct o; try discriminate.
  apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]]. simpl in Hv. injection Hv as Hne.
  assert (Hab : va = vb).
  { unfold same_cls in Hc. apply orb_true_iff in Hc as [Hc | Hc].
    - apply tm_eqb_eq in Hc. subst. congruence.
    - apply existsb_exists in Hc as [c [Hin Hc]]. apply andb_true_iff in Hc as [Hac Hbc].
      apply existsb_exists in Hac as [a' [Ha' Hea]]. apply tm_eqb_eq in Hea. subst a'.
      apply existsb_exists in Hbc as [b' [Hb' Heb]]. apply tm_eqb_eq in Heb. subst b'.
      rewrite Forall_forall in Hcls. destruct (Hcls c Hin) as [w Hw].
      rewrite (Hw a Ha') in Ha. rewrite (Hw b Hb') in Hb. congruence. }
  subst. rewrite value_eqb_refl in Hne. discriminate.
Qed.

Lemma diseq_clash_sound : forall V lits,
  Forall (lit_holds V) lits -> diseq_clash (classes lits) lits = true -> False.
Proof.
  intros V lits H Hc. eapply diseq_clash_gen; [exact (classes_ok V lits H) | exact H | exact Hc].
Qed.

Lemma same_cls_sound : forall V cls a b va vb, Forall (cls_ok V) cls -> same_cls cls a b = true ->
  tsem V a = Some va -> tsem V b = Some vb -> va = vb.
Proof.
  intros V cls a b va vb Hcls Hc Ha Hb. unfold same_cls in Hc. apply orb_true_iff in Hc as [Hc | Hc].
  - apply tm_eqb_eq in Hc. subst. congruence.
  - apply existsb_exists in Hc as [c [Hin Hc]]. apply andb_true_iff in Hc as [Hac Hbc].
    apply existsb_exists in Hac as [a' [Ha' Hea]]. apply tm_eqb_eq in Hea. subst a'.
    apply existsb_exists in Hbc as [b' [Hb' Heb]]. apply tm_eqb_eq in Heb. subst b'.
    rewrite Forall_forall in Hcls. destruct (Hcls c Hin) as [w Hw].
    rewrite (Hw a Ha') in Ha. rewrite (Hw b Hb') in Hb. congruence.
Qed.

(** *** Congruence closure

    The classes of the literals' equations, with every term a literal's
    value needs ([subterms]: not an if's branches, which may have none) in a
    class too, and two classes merged whenever one member of each is one
    operation on arguments of one class: [f(a)] and [f(b)] with [a] and [b]
    equal. Then a known difference inside a class, or two constants in one,
    is a contradiction ([theory_cc_sound]). *)

Fixpoint subterms (t : tm) : list tm :=
  t :: match t with
       | TA _ | TC _ => []
       | TUn _ a => subterms a
       | TBin _ a b => subterms a ++ subterms b
       | TIf c _ _ => subterms c
       | TPr a b => subterms a ++ subterms b
       | TE _ _ a => subterms a
       end.

Definition lit_tm (l : lit) : tm := match l with LTrue t | LFalse t => t end.

Definition with_subterms (cls : list (list tm)) (ts : list tm) : list (list tm) :=
  fold_left (fun acc t => if existsb (fun c => existsb (tm_eqb t) c) acc then acc else [t] :: acc) ts cls.

Definition cong (cls : list (list tm)) (u w : tm) : bool :=
  match u, w with
  | TUn o a, TUn o' b => (if unop_eq_dec o o' then true else false) && same_cls cls a b
  | TBin o a1 a2, TBin o' b1 b2 =>
      (if binop_eq_dec o o' then true else false) && same_cls cls a1 b1 && same_cls cls a2 b2
  | TPr a1 a2, TPr b1 b2 => same_cls cls a1 b1 && same_cls cls a2 b2
  | TE x e a, TE x' e' b =>
      String.eqb x x' && (if pexpr_eq_dec e e' then true else false) && same_cls cls a b
  | _, _ => false
  end.

Definition cls_cong (cls : list (list tm)) (c1 c2 : list tm) : bool := existsb (fun u => existsb (cong cls u) c2) c1.

Fixpoint pick (p : list tm -> bool) (cls : list (list tm)) : option (list tm * list (list tm)) :=
  match cls with
  | [] => None
  | c :: rest => if p c then Some (c, rest) else option_map (fun r => (fst r, c :: snd r)) (pick p rest)
  end.

Fixpoint merge_one (all cls : list (list tm)) : option (list (list tm)) :=
  match cls with
  | [] => None
  | c :: rest =>
      match pick (cls_cong all c) rest with
      | Some (c2, rest') => Some ((c ++ c2) :: rest')
      | None => option_map (cons c) (merge_one all rest)
      end
  end.

Fixpoint close (n : nat) (cls : list (list tm)) : list (list tm) :=
  match n with
  | O => cls
  | S n' => match merge_one cls cls with Some cls' => close n' cls' | None => cls end
  end.

Definition cc_classes (lits : list lit) : list (list tm) :=
  let cls := with_subterms (classes lits) (flat_map (fun l => subterms (lit_tm l)) lits) in close (length cls) cls.

Definition theory_cc (lits : list lit) : bool :=
  let cls := cc_classes lits in existsb cls_clash cls || diseq_clash cls lits.

Lemma subterms_def : forall V t v, tsem V t = Some v -> forall u, In u (subterms t) -> exists w, tsem V u = Some w.
Proof.
  intros V t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb | pa IHpa pb IHpb | px pe pa IHpa]; intros v Ht u Hu;
    simpl in Hu; destruct Hu as [<- | Hu]; eauto; try contradiction.
  - apply tsem_un in Ht as [va [Ha _]]. eauto.
  - apply tsem_bin in Ht as [va [vb [Ha [Hb _]]]]. apply in_app_or in Hu as [Hu | Hu]; eauto.
  - simpl in Ht. destruct (tsem V c) as [vc|] eqn:Hc; [| discriminate]. eauto.
  - simpl in Ht. destruct (tsem V pa) as [va|] eqn:Ha; destruct (tsem V pb) as [vb|] eqn:Hb; try discriminate.
    apply in_app_or in Hu as [Hu | Hu]; eauto.
  - simpl in Ht. destruct (tsem V pa) as [va|] eqn:Ha; [| discriminate]. eauto.
Qed.

Lemma with_subterms_ok : forall V ts cls, Forall (cls_ok V) cls -> (forall t, In t ts -> exists w, tsem V t = Some w) ->
  Forall (cls_ok V) (with_subterms cls ts).
Proof.
  intros V ts. unfold with_subterms. induction ts as [|t ts IH]; intros cls Hcls Hts; simpl; [exact Hcls |].
  apply IH; [| intros u Hu; apply Hts; right; exact Hu].
  destruct (existsb _ cls); [exact Hcls |]. constructor; [| exact Hcls].
  destruct (Hts t (or_introl eq_refl)) as [w Hw]. exists w. intros u [<- | []]. exact Hw.
Qed.

Lemma cong_sound : forall V cls u w x y, Forall (cls_ok V) cls -> cong cls u w = true ->
  tsem V u = Some x -> tsem V w = Some y -> x = y.
Proof.
  intros V cls u w x y Hcls Hc Hu Hw.
  destruct u as [| | o a | o a1 a2 | | a1 a2 | ux ue a]; destruct w as [| | o' b | o' b1 b2 | | b1 b2 | wx we b];
    simpl in Hc; try discriminate.
  - destruct (unop_eq_dec o o') as [<- |]; [| discriminate]. simpl in Hc.
    apply tsem_un in Hu as [va [Ha Hx]]. apply tsem_un in Hw as [vb [Hb Hy]].
    rewrite (same_cls_sound V cls a b va vb Hcls Hc Ha Hb) in Hx. congruence.
  - destruct (binop_eq_dec o o') as [<- |]; [| discriminate]. simpl in Hc.
    apply andb_true_iff in Hc as [H1 H2].
    apply tsem_bin in Hu as [va1 [va2 [Ha1 [Ha2 Hx]]]]. apply tsem_bin in Hw as [vb1 [vb2 [Hb1 [Hb2 Hy]]]].
    rewrite (same_cls_sound V cls a1 b1 va1 vb1 Hcls H1 Ha1 Hb1), (same_cls_sound V cls a2 b2 va2 vb2 Hcls H2 Ha2 Hb2) in Hx.
    congruence.
  - apply andb_true_iff in Hc as [H1 H2]. simpl in Hu, Hw.
    destruct (tsem V a1) as [va1|] eqn:Ha1; destruct (tsem V a2) as [va2|] eqn:Ha2; try discriminate.
    destruct (tsem V b1) as [vb1|] eqn:Hb1; destruct (tsem V b2) as [vb2|] eqn:Hb2; try discriminate.
    rewrite (same_cls_sound V cls a1 b1 va1 vb1 Hcls H1 Ha1 Hb1), (same_cls_sound V cls a2 b2 va2 vb2 Hcls H2 Ha2 Hb2) in Hu.
    congruence.
  - apply andb_true_iff in Hc as [Hc H3]. apply andb_true_iff in Hc as [H1 H2].
    apply String.eqb_eq in H1. subst wx. destruct (pexpr_eq_dec ue we) as [<- |]; [| discriminate].
    simpl in Hu, Hw.
    destruct (tsem V a) as [va|] eqn:Ha; [| discriminate]. destruct (tsem V b) as [vb|] eqn:Hb; [| discriminate].
    rewrite (same_cls_sound V cls a b va vb Hcls H3 Ha Hb) in Hu. congruence.
Qed.

Lemma pick_ok : forall p cls c rest, pick p cls = Some (c, rest) ->
  p c = true /\ In c cls /\ (forall x, In x rest -> In x cls).
Proof.
  intros p cls. induction cls as [|c0 cls IH]; intros c rest H; simpl in H; [discriminate |].
  destruct (p c0) eqn:Hp.
  - injection H as <- <-. split; [exact Hp | split; [left; reflexivity | intros x Hx; right; exact Hx]].
  - destruct (pick p cls) as [[c1 r1]|] eqn:Hk; [| discriminate]. simpl in H. injection H as <- <-.
    destruct (IH _ _ eq_refl) as [H1 [H2 H3]]. split; [exact H1 | split; [right; exact H2 |]].
    intros x [<- | Hx]; [left; reflexivity | right; apply H3, Hx].
Qed.

Lemma merge_one_ok : forall V all cls cls', Forall (cls_ok V) all -> Forall (cls_ok V) cls ->
  merge_one all cls = Some cls' -> Forall (cls_ok V) cls'.
Proof.
  intros V all cls. induction cls as [|c rest IH]; intros cls' Hall Hcls H; simpl in H; [discriminate |].
  inversion Hcls as [|c' rest' Hc Hrest]; subst.
  destruct (pick (cls_cong all c) rest) as [[c2 rest']|] eqn:Hp.
  - injection H as <-. destruct (pick_ok _ _ _ _ Hp) as [Hcg [Hin Hsub]].
    rewrite Forall_forall in Hrest. constructor.
    + destruct Hc as [v Hv]. destruct (Hrest c2 Hin) as [v2 Hv2].
      unfold cls_cong in Hcg. apply existsb_exists in Hcg as [u [Hu Hcg]]. apply existsb_exists in Hcg as [w [Hw Hcw]].
      pose proof (cong_sound V all u w v v2 Hall Hcw (Hv u Hu) (Hv2 w Hw)) as E. subst v2.
      exists v. intros t Ht. apply in_app_or in Ht as [Ht | Ht]; [apply Hv, Ht | apply Hv2, Ht].
    + apply Forall_forall. intros x Hx. apply Hrest, Hsub, Hx.
  - destruct (merge_one all rest) as [r|] eqn:Hm; [| discriminate]. simpl in H. injection H as <-.
    constructor; [exact Hc | apply (IH r Hall Hrest eq_refl)].
Qed.

Lemma close_ok : forall V n cls, Forall (cls_ok V) cls -> Forall (cls_ok V) (close n cls).
Proof.
  intros V n. induction n as [|n IH]; intros cls H; simpl; [exact H |].
  destruct (merge_one cls cls) as [cls'|] eqn:Hm; [| exact H].
  apply IH. eapply merge_one_ok; eauto.
Qed.

Theorem theory_cc_sound : forall V lits, Forall (lit_holds V) lits -> theory_cc lits = true -> False.
Proof.
  intros V lits H Hc. unfold theory_cc, cc_classes in Hc.
  assert (Hok : Forall (cls_ok V) (close (length (with_subterms (classes lits) (flat_map (fun l => subterms (lit_tm l)) lits)))
                                  (with_subterms (classes lits) (flat_map (fun l => subterms (lit_tm l)) lits)))).
  { apply close_ok, with_subterms_ok; [apply classes_ok, H |].
    intros t Ht. apply in_flat_map in Ht as [l [Hl Ht]]. rewrite Forall_forall in H. specialize (H l Hl).
    destruct l as [u|u]; simpl in H, Ht; eapply subterms_def; eauto. }
  apply orb_true_iff in Hc as [Hc | Hc].
  - apply existsb_exists in Hc as [c [Hin Hcl]]. rewrite Forall_forall in Hok. eapply cls_clash_sound; eauto.
  - eapply diseq_clash_gen; eauto.
Qed.



(** *** Linear integer arithmetic

    An integer term is a linear combination of opaque terms (anything that is
    not [+], [-], [*] by a constant, or a constant). A constraint [p] says
    [0 <= p]. Fourier-Motzkin elimination adds nonnegative combinations of
    constraints; reaching [0 <= c] with [c < 0] is a contradiction. *)

Definition zof (v : value) : Z := match v with VInt z => z | _ => 0%Z end.

Definition wz (V : valuation) (t : tm) : Z :=
  match tsem V t with Some v => zof v | None => 0%Z end.

Definition poly := (list (tm * Z) * Z)%type.

Fixpoint psum (V : valuation) (ks : list (tm * Z)) : Z :=
  match ks with
  | [] => 0
  | (t, k) :: ks' => k * wz V t + psum V ks'
  end%Z.

Definition peval (V : valuation) (p : poly) : Z := (psum V (fst p) + snd p)%Z.

Definition padd (p q : poly) : poly := (fst p ++ fst q, (snd p + snd q)%Z).

Definition pscale (c : Z) (p : poly) : poly :=
  (map (fun tk => (fst tk, (c * snd tk)%Z)) (fst p), (c * snd p)%Z).

Definition pvar (t : tm) : poly := ([(t, 1%Z)], 0%Z).

Lemma psum_app : forall V a b, psum V (a ++ b) = (psum V a + psum V b)%Z.
Proof. intros V a b. induction a as [|[t k] a IH]; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma peval_add : forall V p q, peval V (padd p q) = (peval V p + peval V q)%Z.
Proof. unfold peval, padd. intros V p q. simpl. rewrite psum_app. lia. Qed.

Lemma peval_scale : forall V c p, peval V (pscale c p) = (c * peval V p)%Z.
Proof.
  unfold peval, pscale. intros V c [ks k]. simpl.
  induction ks as [|[t z] ks IH]; simpl in *; [lia | nia].
Qed.

Fixpoint lin (t : tm) : poly :=
  match t with
  | TC (VInt z) => ([], z)
  | TBin OAdd a b => padd (lin a) (lin b)
  | TBin OSub a b => padd (lin a) (pscale (-1) (lin b))
  | TBin OMul a b =>
      match lin a, lin b with
      | ([], c), q => pscale c q
      | p, ([], c) => pscale c p
      | _, _ => pvar t
      end
  | TUn ONeg a => pscale (-1) (lin a)
  | _ => pvar t
  end.

Lemma peval_pvar : forall V t v, tsem V t = Some v -> peval V (pvar t) = zof v.
Proof. intros V t v H. unfold peval, pvar. cbn [fst snd psum]. unfold wz. rewrite H. lia. Qed.

Lemma lin_ok : forall V t v, tsem V t = Some v -> peval V (lin t) = zof v.
Proof.
  intros V t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb | pa IHpa pb IHpb | px pe pa IHpa];
    intros v Ht.
  - apply peval_pvar; exact Ht.
  - destruct c; try (apply peval_pvar; exact Ht).
    simpl in Ht. injection Ht as <-. unfold peval. simpl. lia.
  - destruct o; try (apply peval_pvar; exact Ht).
    apply tsem_un in Ht as [va [Ha Hv]].
    destruct va; simpl in Hv; try discriminate. injection Hv as <-.
    cbn [lin]. rewrite peval_scale, (IHa _ Ha). unfold zof. lia.
  - destruct o; try (apply peval_pvar; exact Ht);
      pose proof Ht as Ht0; apply tsem_bin in Ht as [va [vb [Ha [Hb Hv]]]];
      destruct va; destruct vb; simpl in Hv; try discriminate; injection Hv as <-;
      specialize (IHa _ Ha); specialize (IHb _ Hb); cbn [lin].
    + rewrite peval_add, IHa, IHb. unfold zof. lia.
    + rewrite peval_add, peval_scale, IHa, IHb. unfold zof. lia.
    + destruct (lin a) as [[|ta ka] ca] eqn:La.
      * rewrite peval_scale, IHb. unfold peval in IHa. cbn [fst snd psum] in IHa, IHb. unfold zof in *. lia.
      * destruct (lin b) as [[|tb kb] cb] eqn:Lb.
        -- rewrite peval_scale, IHa. unfold peval in IHb. cbn [fst snd psum] in IHa, IHb. unfold zof in *. lia.
        -- apply peval_pvar; exact Ht0.
  - apply peval_pvar; exact Ht.
  - apply peval_pvar; exact Ht.
  - apply peval_pvar; exact Ht.
Qed.

(** Merging repeated terms and dropping zero coefficients. *)
Fixpoint ins (t : tm) (k : Z) (ks : list (tm * Z)) : list (tm * Z) :=
  match ks with
  | [] => [(t, k)]
  | (u, c) :: ks' => if tm_eqb t u then (u, (c + k)%Z) :: ks' else (u, c) :: ins t k ks'
  end.

Definition pnorm (p : poly) : poly :=
  (filter (fun tk => negb (Z.eqb (snd tk) 0))
     (fold_right (fun tk acc => ins (fst tk) (snd tk) acc) [] (fst p)), snd p).

Lemma psum_ins : forall V t k ks, psum V (ins t k ks) = (k * wz V t + psum V ks)%Z.
Proof.
  intros V t k ks. induction ks as [|[u c] ks IH]; simpl; [lia |].
  destruct (tm_eqb t u) eqn:E; simpl.
  - apply tm_eqb_eq in E. subst. lia.
  - rewrite IH. lia.
Qed.

Lemma peval_norm : forall V p, peval V (pnorm p) = peval V p.
Proof.
  unfold peval, pnorm. intros V [ks c]. simpl. f_equal.
  assert (Hf : forall l, psum V (filter (fun tk => negb (Z.eqb (snd tk) 0)) l) = psum V l).
  { induction l as [|[t k] l IH]; simpl; [reflexivity |].
    destruct (Z.eqb k 0) eqn:E; simpl; rewrite IH; [apply Z.eqb_eq in E; subst; lia | lia]. }
  rewrite Hf. induction ks as [|[t k] ks IH]; simpl; [reflexivity |].
  rewrite psum_ins, IH. reflexivity.
Qed.

Definition coef (t : tm) (p : poly) : Z :=
  fold_right (fun tk acc => if tm_eqb t (fst tk) then (snd tk + acc)%Z else acc) 0%Z (fst p).

Definition pholds (V : valuation) (p : poly) : Prop := (0 <= peval V p)%Z.

Definition combine_c (t : tm) (p q : poly) : poly :=
  pnorm (padd (pscale (- coef t q) p) (pscale (coef t p) q)).

(** Eliminates [t]: keeps constraints without it and adds every combination
    of one with a positive and one with a negative coefficient. *)
Definition fm_elim (t : tm) (cs : list poly) : list poly :=
  filter (fun p => Z.eqb (coef t p) 0) cs ++
  flat_map (fun p => map (fun q => combine_c t p q) (filter (fun q => Z.ltb (coef t q) 0) cs))
           (filter (fun p => Z.ltb 0 (coef t p)) cs).

Lemma fm_elim_sound : forall V t cs, Forall (pholds V) cs -> Forall (pholds V) (fm_elim t cs).
Proof.
  intros V t cs H. rewrite Forall_forall in H. apply Forall_forall. intros p Hp.
  unfold fm_elim in Hp. apply in_app_or in Hp as [Hp | Hp].
  - apply filter_In in Hp as [Hp _]. auto.
  - apply in_flat_map in Hp as [a [Ha Hp]]. apply in_map_iff in Hp as [b [<- Hb]].
    apply filter_In in Ha as [Ha Hca]. apply filter_In in Hb as [Hb Hcb].
    apply Z.ltb_lt in Hca. apply Z.ltb_lt in Hcb.
    unfold pholds, combine_c. rewrite peval_norm, peval_add, !peval_scale.
    pose proof (H a Ha) as H1. pose proof (H b Hb) as H2. unfold pholds in H1, H2. nia.
Qed.

(** A constraint with no terms left and a negative constant. *)
Definition p_absurd (p : poly) : bool :=
  match fst (pnorm p) with [] => Z.ltb (snd p) 0 | _ => false end.

Lemma p_absurd_sound : forall V p, pholds V p -> p_absurd p = true -> False.
Proof.
  unfold p_absurd, pholds. intros V p H Ha. rewrite <- peval_norm in H.
  unfold peval in H. destruct (fst (pnorm p)) eqn:E; try discriminate.
  simpl in H. apply Z.ltb_lt in Ha. unfold pnorm in H. simpl in H. lia.
Qed.

Definition fm_limit : nat := 2000.

(** How many constraints eliminating [t] makes, counted before making them:
    a product of thousands of constraints is refused, not built. *)
Definition fm_size (t : tm) (cs : list poly) : nat :=
  List.length (filter (fun p => Z.eqb (coef t p) 0) cs) +
  List.length (filter (fun p => Z.ltb 0 (coef t p)) cs) *
  List.length (filter (fun q => Z.ltb (coef t q) 0) cs).

(** The variable whose elimination makes the fewest constraints. *)
Fixpoint fm_pick (cs : list poly) (vars : list tm) : option tm :=
  match vars with
  | [] => None
  | t :: vs =>
      match fm_pick cs vs with
      | Some u => if Nat.ltb (fm_size u cs) (fm_size t cs) then Some u else Some t
      | None => Some t
      end
  end.

Fixpoint terms_eqb (a b : list (tm * Z)) : bool :=
  match a, b with
  | [], [] => true
  | (t, k) :: a', (u, j) :: b' => tm_eqb t u && Z.eqb k j && terms_eqb a' b'
  | _, _ => false
  end.

Definition peqb (p q : poly) : bool := terms_eqb (fst p) (fst q) && Z.eqb (snd p) (snd q).

(** A constraint with no terms and a constant at least 0 says nothing. *)
Definition p_trivial (p : poly) : bool :=
  match fst p with [] => Z.leb 0 (snd p) | _ => false end.

(** Drops repeated and trivial constraints: what is left is a part of [cs]. *)
Fixpoint ptidy (cs : list poly) : list poly :=
  match cs with
  | [] => []
  | p :: cs' => let r := ptidy cs' in if p_trivial p || existsb (peqb p) r then r else p :: r
  end.

Lemma ptidy_incl : forall cs p, In p (ptidy cs) -> In p cs.
Proof.
  induction cs as [|q cs IH]; simpl; intros p H; [exact H |].
  destruct (p_trivial q || existsb (peqb q) (ptidy cs)).
  - right. apply IH, H.
  - destruct H as [<- | H]; [left; reflexivity | right; apply IH, H].
Qed.

Lemma Forall_incl_in : forall A (P : A -> Prop) (l m : list A),
  (forall x, In x m -> In x l) -> Forall P l -> Forall P m.
Proof.
  intros A P l m Hi H. rewrite Forall_forall in *. intros x Hx. apply H, Hi, Hx.
Qed.

(** Eliminates the cheapest variable first, at most [fuel] times. *)
Fixpoint fm_run (fuel : nat) (vars : list tm) (cs : list poly) : bool :=
  existsb p_absurd cs ||
  match fuel with
  | O => false
  | S f =>
      match fm_pick cs vars with
      | None => false
      | Some t =>
          if Nat.ltb fm_limit (fm_size t cs) then false
          else fm_run f (filter (fun u => negb (tm_eqb t u)) vars) (ptidy (fm_elim t cs))
      end
  end.

Lemma fm_run_sound : forall V fuel vars cs, Forall (pholds V) cs -> fm_run fuel vars cs = true -> False.
Proof.
  intros V fuel. induction fuel as [|f IH]; intros vars cs H Hr; simpl in Hr.
  - rewrite orb_false_r in Hr. apply existsb_exists in Hr as [p [Hp Ha]].
    rewrite Forall_forall in H. eapply p_absurd_sound; eauto.
  - apply orb_true_iff in Hr as [Hr | Hr].
    + apply existsb_exists in Hr as [p [Hp Ha]].
      rewrite Forall_forall in H. eapply p_absurd_sound; eauto.
    + destruct (fm_pick cs vars) as [t|]; [| discriminate].
      destruct (Nat.ltb fm_limit (fm_size t cs)); [discriminate |].
      eapply IH; [| exact Hr].
      eapply Forall_incl_in; [apply ptidy_incl | apply fm_elim_sound; exact H].
Qed.

(** The terms of a constraint, and whether it shares one with [ts]. *)
Definition pterms (p : poly) : list tm := map fst (fst p).

Definition ptouches (ts : list tm) (p : poly) : bool :=
  existsb (fun t => existsb (tm_eqb t) ts) (pterms p).

(** The terms reachable from [ts] through constraints that share a term. *)
Fixpoint pgrow (fuel : nat) (ts : list tm) (cs : list poly) : list tm :=
  match fuel with
  | O => ts
  | S f =>
      let ts' := ts ++ flat_map pterms (filter (ptouches ts) cs) in
      let ts' := filter (fun t => negb (existsb (tm_eqb t) ts)) ts' in
      match ts' with [] => ts | _ => pgrow f (ts ++ ts') cs end
  end.

(** Constraints in pgroups that share no terms: a contradiction among linear
    constraints is one within a group, and each group is solved on its own. *)
Fixpoint pgroups (fuel : nat) (cs : list poly) : list (list poly) :=
  match fuel, cs with
  | O, _ => [cs]
  | _, [] => []
  | S f, p :: cs' =>
      let ts := pgrow (List.length cs) (pterms p) cs in
      filter (ptouches ts) cs :: pgroups f (filter (fun q => negb (ptouches ts q)) cs')
  end.

Lemma pgroups_incl : forall fuel cs g p, In g (pgroups fuel cs) -> In p g -> In p cs.
Proof.
  induction fuel as [|f IH]; intros cs g p Hg Hp.
  - destruct Hg as [<- | []]. exact Hp.
  - destruct cs as [|q cs']; [destruct Hg |]. cbn [pgroups] in Hg.
    destruct Hg as [<- | Hg].
    + apply filter_In in Hp as [Hp _]. exact Hp.
    + right. specialize (IH _ g p Hg Hp). apply filter_In in IH as [IH _]. exact IH.
Qed.

(** Constraints from the facts: comparisons, and equalities between integer
    terms of one class. *)
Definition sub_p (a b : tm) (k : Z) : poly :=
  (* 0 <= b - a + k *)
  padd (lin b) (padd (pscale (-1) (lin a)) ([], k)).

Definition lit_cons (l : lit) : list poly :=
  match l with
  | LTrue (TBin OLe a b) => [sub_p a b 0]
  | LTrue (TBin OLt a b) => [sub_p a b (-1)]
  | LFalse (TBin OLe a b) => [sub_p b a (-1)]
  | LFalse (TBin OLt a b) => [sub_p b a 0]
  | _ => []
  end.

Definition cls_cons (G : aenv) (c : list tm) : list poly :=
  match c with
  | [] => []
  | t0 :: ts =>
      if existsb (is_int G) c
      then flat_map (fun t => [sub_p t0 t 0; sub_p t t0 0]) ts
      else []
  end.

Lemma sub_p_ok : forall V a b k va vb, tsem V a = Some va -> tsem V b = Some vb ->
  peval V (sub_p a b k) = (zof vb - zof va + k)%Z.
Proof.
  intros V a b k va vb Ha Hb. unfold sub_p.
  rewrite !peval_add, peval_scale, (lin_ok V a va Ha), (lin_ok V b vb Hb).
  unfold peval. cbn [fst snd psum]. lia.
Qed.

Lemma lit_cons_ok : forall V l, lit_holds V l -> Forall (pholds V) (lit_cons l).
Proof.
  intros V l H.
  destruct l as [t|t]; destruct t as [a0 | c | o a | o a b | c a b | pa pb | px pe pa]; try (simpl; constructor; fail).
  all: destruct o; try (simpl; constructor; fail).
  all: cbn [lit_holds] in H; apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]];
    destruct va; destruct vb; simpl in Hv; try discriminate; injection Hv as Hz;
    simpl; constructor; [| constructor]; unfold pholds;
    first [rewrite (sub_p_ok V a b _ _ _ Ha Hb) | rewrite (sub_p_ok V b a _ _ _ Hb Ha)];
    unfold zof.
  - apply Z.ltb_lt in Hz. lia.
  - apply Z.leb_le in Hz. lia.
  - apply Z.ltb_ge in Hz. lia.
  - apply Z.leb_gt in Hz. lia.
Qed.

Lemma cls_cons_ok : forall V G c, cls_ok V c -> Forall (pholds V) (cls_cons G c).
Proof.
  intros V G c [v Hv]. destruct c as [|t0 ts]; simpl; [constructor |].
  destruct (is_int G t0 || existsb (is_int G) ts); [| constructor].
  apply Forall_forall. intros p Hp. apply in_flat_map in Hp as [t [Ht Hp]].
  assert (H0 : tsem V t0 = Some v) by (apply Hv; left; reflexivity).
  assert (H1 : tsem V t = Some v) by (apply Hv; right; exact Ht).
  unfold pholds. destruct Hp as [<- | [<- | []]].
  - rewrite (sub_p_ok V t0 t 0 v v H0 H1). lia.
  - rewrite (sub_p_ok V t t0 0 v v H1 H0). lia.
Qed.

Fixpoint dedup (l : list tm) : list tm :=
  match l with
  | [] => []
  | t :: l' => let r := dedup l' in if existsb (tm_eqb t) r then r else t :: r
  end.

(** Both byte length and character length are natural numbers, and
    [length(s) <= len(s)]. This holds even for [wz]'s default on an undefined
    term, so adding these constraints requires no definedness assumption. *)
Definition length_cons (t : tm) : list poly :=
  match t with
  | TUn OStrLen _ => [pvar t]
  | TUn OCharLen s => [pvar t; sub_p t (TUn OStrLen s) 0]
  | _ => []
  end.

Lemma length_cons_ok : forall V t, Forall (pholds V) (length_cons t).
Proof.
  intros V t. destruct t; cbn [length_cons]; try apply Forall_nil.
  destruct o; cbn [length_cons]; try apply Forall_nil.
  - apply Forall_cons; [| apply Forall_nil].
    unfold pholds, peval, pvar; cbn [fst snd psum]; unfold wz; cbn [tsem];
      destruct (tsem V t) as [v|]; try destruct v; cbn [eval_unop zof]; lia.
  - apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]].
    + unfold pholds, peval, pvar; cbn [fst snd psum]; unfold wz; cbn [tsem];
        destruct (tsem V t) as [v|]; try destruct v; cbn [eval_unop zof]; lia.
    + unfold pholds, sub_p. rewrite !peval_add, peval_scale.
      unfold peval, lin, pvar; cbn [fst snd psum]; unfold wz; cbn [tsem];
        destruct (tsem V t) as [v|]; try destruct v; cbn [eval_unop zof]; try lia.
      pose proof (char_count_le_len s). lia.
Qed.

(** String-length constraints from defined subterms of satisfied literals and
    classes: [len(a ++ b) == len(a) + len(b)], [len(show(n)) >= 1],
    [length(show(n)) >= 1], and [s != "" => len(s) >= 1]. *)
Definition concat_len_cons (s a b : tm) : list poly :=
  let ls := TUn OStrLen s in
  let la := TUn OStrLen a in
  let lb := TUn OStrLen b in
  [ padd (pvar ls) (padd (pscale (-1) (pvar la)) (pscale (-1) (pvar lb)));
    padd (pvar la) (padd (pvar lb) (pscale (-1) (pvar ls))) ].

Definition show_len_cons (s : tm) : list poly :=
  [ ([(TUn OStrLen s, 1%Z)], (-1)%Z);
    ([(TUn OCharLen s, 1%Z)], (-1)%Z) ].

Definition def_tm_cons (u : tm) : list poly :=
  match u with
  | TBin OConcat a b => concat_len_cons u a b
  | TUn OShow _ => show_len_cons u
  | _ => []
  end.

Lemma concat_len_cons_ok : forall V s a b sa sb,
  tsem V s = Some (VStr (sa ++ sb)%string) ->
  tsem V a = Some (VStr sa) ->
  tsem V b = Some (VStr sb) ->
  Forall (pholds V) (concat_len_cons s a b).
Proof.
  intros V s a b sa sb Hs Ha Hb. unfold concat_len_cons.
  assert (Hls : wz V (TUn OStrLen s) = Z.of_nat (String.length (sa ++ sb)%string))
    by (unfold wz; cbn [tsem]; rewrite Hs; reflexivity).
  assert (Hla : wz V (TUn OStrLen a) = Z.of_nat (String.length sa))
    by (unfold wz; cbn [tsem]; rewrite Ha; reflexivity).
  assert (Hlb : wz V (TUn OStrLen b) = Z.of_nat (String.length sb))
    by (unfold wz; cbn [tsem]; rewrite Hb; reflexivity).
  pose proof (string_append_len sa sb) as Happ.
  constructor; [| constructor; [| constructor]];
    unfold pholds; rewrite !peval_add, !peval_scale;
    unfold peval, pvar; cbn [fst snd psum]; rewrite Hls, Hla, Hlb; lia.
Qed.

Lemma show_len_cons_ok : forall V s z,
  tsem V s = Some (VStr (show_int z)) ->
  Forall (pholds V) (show_len_cons s).
Proof.
  intros V s z Hs. unfold show_len_cons.
  pose proof (show_int_nonempty z) as [Hl Hc].
  constructor; [| constructor; [| constructor]];
    unfold pholds, peval; cbn [fst snd psum]; unfold wz; cbn [tsem]; rewrite Hs; cbn [eval_unop zof]; lia.
Qed.

Lemma def_tm_cons_ok : forall V u w, tsem V u = Some w -> Forall (pholds V) (def_tm_cons u).
Proof.
  intros V u w Hu. destruct u as [| | o a | o a b | | |]; cbn [def_tm_cons]; try apply Forall_nil.
  - destruct o; try apply Forall_nil.
    apply tsem_un in Hu as [va [Ha Hv]]. destruct va; cbn [eval_unop] in Hv; try discriminate.
    injection Hv as <-.
    apply (show_len_cons_ok V (TUn OShow a) z). cbn [tsem]. rewrite Ha. reflexivity.
  - destruct o; try apply Forall_nil.
    apply tsem_bin in Hu as [va [vb [Ha [Hb Hv]]]].
    destruct va; destruct vb; cbn [eval_binop] in Hv; try discriminate.
    injection Hv as <-.
    apply (concat_len_cons_ok V (TBin OConcat a b) a b s s0); [| exact Ha | exact Hb].
    cbn [tsem]. rewrite Ha, Hb. reflexivity.
Qed.

Definition cls_str_cons (c : list tm) : list poly :=
  flat_map (fun u =>
    match u with
    | TBin OConcat a b => flat_map (fun t => concat_len_cons t a b) c
    | TUn OShow _ => flat_map show_len_cons c
    | _ => []
    end) c.

Lemma cls_str_cons_ok : forall V c, cls_ok V c -> Forall (pholds V) (cls_str_cons c).
Proof.
  intros V c [v Hv]. unfold cls_str_cons.
  apply Forall_forall. intros p Hp.
  apply in_flat_map in Hp as [u [Hu Hp]].
  destruct u as [| | o a | o a b | | |]; try contradiction.
  - destruct o; try contradiction.
    apply in_flat_map in Hp as [t [Ht Hp]].
    pose proof (Hv (TUn OShow a) Hu) as Hu'. apply tsem_un in Hu' as [va [_ Hsh]].
    destruct va; cbn [eval_unop] in Hsh; try discriminate. injection Hsh as <-.
    pose proof (show_len_cons_ok V t z (Hv t Ht)) as Hk.
    rewrite Forall_forall in Hk. exact (Hk p Hp).
  - destruct o; try contradiction.
    apply in_flat_map in Hp as [t [Ht Hp]].
    pose proof (Hv (TBin OConcat a b) Hu) as Hu'. apply tsem_bin in Hu' as [va [vb [Ha [Hb Hcat]]]].
    destruct va; destruct vb; cbn [eval_binop] in Hcat; try discriminate. injection Hcat as <-.
    pose proof (concat_len_cons_ok V t a b s s0 (Hv t Ht) Ha Hb) as Hk.
    rewrite Forall_forall in Hk. exact (Hk p Hp).
Qed.

Definition lit_str_cons (G : aenv) (l : lit) : list poly :=
  match l with
  | LFalse (TBin OEq a b) =>
      if tm_eq_dec b (TC (VStr EmptyString)) then
        if is_str G a then [([(TUn OStrLen a, 1%Z)], (-1)%Z)] else []
      else if tm_eq_dec a (TC (VStr EmptyString)) then
        if is_str G b then [([(TUn OStrLen b, 1%Z)], (-1)%Z)] else []
      else []
  | _ => []
  end.

Lemma nonempty_str_len_ok : forall G V a va,
  vtyped G V -> is_str G a = true -> tsem V a = Some va -> va <> VStr EmptyString ->
  Forall (pholds V) [([(TUn OStrLen a, 1%Z)], (-1)%Z)].
Proof.
  intros G V a va HV Hsa Ha Hne.
  destruct (is_str_ok G V a va HV Hsa Ha) as [sa ->].
  apply Forall_cons; [| apply Forall_nil].
  unfold pholds, peval. cbn [fst snd psum]. unfold wz. cbn [tsem]. rewrite Ha. cbn [eval_unop zof].
  destruct sa; [congruence | cbn [String.length]; lia].
Qed.

Lemma lit_str_cons_ok : forall G V l, vtyped G V -> lit_holds V l -> Forall (pholds V) (lit_str_cons G l).
Proof.
  intros G V l HV Hl.
  destruct l as [t|t]; cbn [lit_str_cons]; try apply Forall_nil.
  destruct t as [| | | o a b | | |]; cbn [lit_str_cons]; try apply Forall_nil.
  destruct o; cbn [lit_str_cons]; try apply Forall_nil.
  cbn [lit_holds] in Hl. apply tsem_bin in Hl as [va [vb [Ha [Hb Hv]]]].
  simpl in Hv. injection Hv as Hne.
  assert (Hneq : va <> vb) by (intro E; subst; rewrite value_eqb_refl in Hne; discriminate).
  destruct (tm_eq_dec b (TC (VStr EmptyString))) as [-> | _].
  - destruct (is_str G a) eqn:Hsa; [| apply Forall_nil].
    simpl in Hb. injection Hb as <-. eapply nonempty_str_len_ok; eauto.
  - destruct (tm_eq_dec a (TC (VStr EmptyString))) as [-> | _]; [| apply Forall_nil].
    destruct (is_str G b) eqn:Hsb; [| apply Forall_nil].
    simpl in Ha. injection Ha as <-. eapply nonempty_str_len_ok; eauto.
Qed.

Definition with_lengths (cs : list poly) : list poly :=
  cs ++ flat_map (fun p => flat_map (fun tk => length_cons (fst tk)) (fst p)) cs.

Lemma with_lengths_ok : forall V cs,
  Forall (pholds V) cs -> Forall (pholds V) (with_lengths cs).
Proof.
  intros V cs H. unfold with_lengths. apply Forall_app. split; [exact H|].
  apply Forall_forall. intros p Hp.
  apply in_flat_map in Hp as [q [_ Hp]].
  apply in_flat_map in Hp as [tk [_ Hp]].
  pose proof (length_cons_ok V (fst tk)) as Hlen.
  rewrite Forall_forall in Hlen. exact (Hlen p Hp).
Qed.

Definition fm_vars (cs : list poly) : list tm := dedup (flat_map pterms cs).

Definition fm_solve (cs : list poly) : bool :=
  existsb p_absurd cs ||
  existsb (fun g => let g := ptidy g in fm_run (List.length (fm_vars g)) (fm_vars g) g)
          (pgroups (List.length cs) cs).

Lemma fm_solve_sound : forall V cs, Forall (pholds V) cs -> fm_solve cs = true -> False.
Proof.
  intros V cs H Hs. unfold fm_solve in Hs. apply orb_true_iff in Hs as [Hs | Hs].
  - apply existsb_exists in Hs as [p [Hp Ha]].
    rewrite Forall_forall in H. eapply p_absurd_sound; eauto.
  - apply existsb_exists in Hs as [g [Hg Hr]].
    eapply fm_run_sound; [| exact Hr].
    eapply Forall_incl_in; [apply ptidy_incl |].
    eapply Forall_incl_in; [| exact H]. intros p Hp. eapply pgroups_incl; eauto.
Qed.

(** *** Verified linear integer arithmetic certificates

    An untrusted solver (Simplex + Chvatal-Gomory cuts + branch-and-bound)
    produces a compact [lia_cert] checked in linear time by [lia_cert_ok]:
    - [LCFarkas ws]: positive combination of constraints in [cs] giving [0 <= c]
      with [c < 0].
    - [LCCut ws d next]: positive combination whose coefficients are all
      divisible by [d > 0]; dividing through and taking Euclidean floor of the
      constant yields a valid integer cut, prepended to [cs] before [next].
    - [LCSplit vidx bound l r]: integer branch-and-bound split on variable
      [t = vars[vidx]]: [t <= bound] checked by [l], [t >= bound + 1] by [r]. *)

Inductive lia_cert : Type :=
| LCFarkas (ws : list (nat * Z))
| LCCut (ws : list (nat * Z)) (d : Z) (next : lia_cert)
| LCSplit (vidx : nat) (bound : Z) (l r : lia_cert).

Fixpoint pcomb_go (ws : list (nat * Z)) (cs : list poly) (acc : poly) : option poly :=
  match ws with
  | [] => Some acc
  | (i, w) :: ws' =>
      if Z.ltb 0 w then
        match nth_error cs i with
        | Some q => pcomb_go ws' cs (padd acc (pscale w q))
        | None => None
        end
      else None
  end.

Definition pcomb (ws : list (nat * Z)) (cs : list poly) : option poly :=
  pcomb_go ws cs ([], 0%Z).

Lemma pcomb_go_sound : forall V ws cs acc p,
  Forall (pholds V) cs -> pholds V acc -> pcomb_go ws cs acc = Some p -> pholds V p.
Proof.
  intros V ws cs. induction ws as [|[i w] ws IH]; intros acc p Hcs Hacc Hp; simpl in Hp.
  - injection Hp as <-. exact Hacc.
  - destruct (Z.ltb 0 w) eqn:Hw; [| discriminate].
    apply Z.ltb_lt in Hw.
    destruct (nth_error cs i) as [q|] eqn:Hq; [| discriminate].
    apply nth_error_In in Hq.
    assert (Hqok : pholds V q) by (rewrite Forall_forall in Hcs; apply Hcs, Hq).
    eapply IH; [exact Hcs | | exact Hp].
    unfold pholds in *. rewrite peval_add, peval_scale. nia.
Qed.

Lemma pcomb_sound : forall V ws cs p,
  Forall (pholds V) cs -> pcomb ws cs = Some p -> pholds V p.
Proof.
  intros V ws cs p Hcs Hp. eapply pcomb_go_sound; [exact Hcs | | exact Hp].
  unfold pholds, peval. simpl. lia.
Qed.

Definition pdiv_cut (d : Z) (p : poly) : option poly :=
  let q := pnorm p in
  if Z.ltb 0 d && forallb (fun tk => Z.eqb (Z.modulo (snd tk) d) 0) (fst q) then
    Some (map (fun tk => (fst tk, Z.div (snd tk) d)) (fst q), Z.div (snd q) d)
  else None.

Lemma psum_div : forall V d ks,
  (0 < d)%Z ->
  forallb (fun tk => Z.eqb (Z.modulo (snd tk) d) 0) ks = true ->
  psum V ks = (d * psum V (map (fun tk => (fst tk, Z.div (snd tk) d)) ks))%Z.
Proof.
  intros V d ks Hd. induction ks as [|[t k] ks IH]; intros Hall; simpl in *; [lia |].
  apply andb_true_iff in Hall as [Hk Hrest]. apply Z.eqb_eq in Hk.
  pose proof (Z.div_mod k d ltac:(lia)) as Hdm. rewrite Hk in Hdm.
  rewrite (IH Hrest). nia.
Qed.

Lemma pdiv_cut_sound : forall V d p q,
  pholds V p -> pdiv_cut d p = Some q -> pholds V q.
Proof.
  intros V d p q Hp Hcut. unfold pdiv_cut in Hcut.
  remember (pnorm p) as qp eqn:Eqp.
  destruct (Z.ltb 0 d && forallb (fun tk => Z.eqb (Z.modulo (snd tk) d) 0) (fst qp)) eqn:Hok; [| discriminate].
  apply andb_true_iff in Hok as [Hd Hdiv]. apply Z.ltb_lt in Hd.
  injection Hcut as <-.
  unfold pholds in *. rewrite <- peval_norm, <- Eqp in Hp.
  unfold peval in *. cbn [fst snd] in *.
  rewrite (psum_div V d (fst qp) Hd Hdiv) in Hp.
  pose proof (Z.div_mod (snd qp) d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (snd qp) d Hd) as Hmb.
  nia.
Qed.

Fixpoint lia_cert_ok (vars : list tm) (cs : list poly) (cert : lia_cert) : bool :=
  match cert with
  | LCFarkas ws =>
      match pcomb ws cs with
      | Some p => p_absurd p
      | None => false
      end
  | LCCut ws d next =>
      match pcomb ws cs with
      | Some p =>
          match pdiv_cut d p with
          | Some cut => lia_cert_ok vars (cut :: cs) next
          | None => false
          end
      | None => false
      end
  | LCSplit vidx bound l r =>
      match nth_error vars vidx with
      | Some t =>
          let le_p : poly := ([(t, (-1)%Z)], bound) in
          let ge_p : poly := ([(t, 1%Z)], (- bound - 1)%Z) in
          lia_cert_ok vars (le_p :: cs) l && lia_cert_ok vars (ge_p :: cs) r
      | None => false
      end
  end.

Theorem lia_cert_ok_sound : forall cert vars V cs,
  Forall (pholds V) cs -> lia_cert_ok vars cs cert = true -> False.
Proof.
  induction cert as [ws | ws d next IH | vidx bound l IHl r IHr]; intros vars V cs Hcs Hok; simpl in Hok.
  - destruct (pcomb ws cs) as [p|] eqn:Hp; [| discriminate].
    eapply p_absurd_sound; [eapply pcomb_sound; eauto | exact Hok].
  - destruct (pcomb ws cs) as [p|] eqn:Hp; [| discriminate].
    destruct (pdiv_cut d p) as [cut|] eqn:Hcut; [| discriminate].
    eapply (IH vars V); [| exact Hok].
    constructor; [eapply pdiv_cut_sound; [eapply pcomb_sound; eauto | exact Hcut] | exact Hcs].
  - destruct (nth_error vars vidx) as [t|] eqn:Ht; [| discriminate].
    cbv zeta in Hok. apply andb_true_iff in Hok as [Hl Hr].
    destruct (Z_le_gt_dec (wz V t) bound) as [Hle | Hgt].
    + eapply (IHl vars V); [| exact Hl].
      constructor; [unfold pholds, peval; cbn [fst snd psum]; lia | exact Hcs].
    + eapply (IHr vars V); [| exact Hr].
      constructor; [unfold pholds, peval; cbn [fst snd psum]; lia | exact Hcs].
Qed.

Inductive lia_oracle_result : Type :=
| LiaUnsat (cert : lia_cert)
| LiaSat
| LiaUnknown.

(** Untrusted solver hook: overridden at extraction with the OCaml
    Simplex + Chvatal-Gomory cut + branch-and-bound solver. Any UNSAT claim is
    checked by [lia_cert_ok]; soundness holds for arbitrary oracle behavior. *)
Definition lia_oracle (_ : list tm) (_ : list poly) : lia_oracle_result := LiaUnknown.

Definition lia_polys (G : aenv) (cls : list (list tm)) (lits : list lit) : list poly :=
  with_lengths (map pnorm (flat_map lit_cons lits
                           ++ flat_map (lit_str_cons G) lits
                           ++ flat_map (fun l => flat_map def_tm_cons (subterms (lit_tm l))) lits
                           ++ flat_map (cls_cons G) cls
                           ++ flat_map cls_str_cons cls)).

Lemma lia_polys_ok : forall G V lits, vtyped G V ->
  Forall (lit_holds V) lits -> Forall (pholds V) (lia_polys G (classes lits) lits).
Proof.
  intros G V lits HV H. unfold lia_polys.
  apply with_lengths_ok.
  apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [q [<- Hq]].
  unfold pholds. rewrite peval_norm.
  repeat (apply in_app_or in Hq as [Hq | Hq]).
  - apply in_flat_map in Hq as [l [Hl Hq]]. rewrite Forall_forall in H.
    pose proof (lit_cons_ok V l (H l Hl)) as Hk. rewrite Forall_forall in Hk. apply Hk, Hq.
  - apply in_flat_map in Hq as [l [Hl Hq]]. rewrite Forall_forall in H.
    pose proof (lit_str_cons_ok G V l HV (H l Hl)) as Hk. rewrite Forall_forall in Hk. apply Hk, Hq.
  - apply in_flat_map in Hq as [l [Hl Hq]]. apply in_flat_map in Hq as [u [Hu Hq]].
    rewrite Forall_forall in H. specialize (H l Hl).
    assert (Hdef : exists w, tsem V u = Some w) by (destruct l as [t|t]; eapply subterms_def; eauto).
    destruct Hdef as [w Hw]. pose proof (def_tm_cons_ok V u w Hw) as Hk.
    rewrite Forall_forall in Hk. apply Hk, Hq.
  - apply in_flat_map in Hq as [c [Hc' Hq]]. pose proof (classes_ok V lits H) as Hcls.
    rewrite Forall_forall in Hcls. pose proof (cls_cons_ok V G c (Hcls c Hc')) as Hk.
    rewrite Forall_forall in Hk. apply Hk, Hq.
  - apply in_flat_map in Hq as [c [Hc' Hq]]. pose proof (classes_ok V lits H) as Hcls.
    rewrite Forall_forall in Hcls. pose proof (cls_str_cons_ok V c (Hcls c Hc')) as Hk.
    rewrite Forall_forall in Hk. apply Hk, Hq.
Qed.

Definition fm_contra (G : aenv) (cls : list (list tm)) (lits : list lit) : bool :=
  let cs := lia_polys G cls lits in
  let vars := fm_vars cs in
  match lia_oracle vars cs with
  | LiaUnsat cert => lia_cert_ok vars cs cert || fm_solve cs
  | LiaSat => false
  | LiaUnknown => fm_solve cs
  end.

Lemma fm_contra_sound : forall G V lits, vtyped G V ->
  Forall (lit_holds V) lits -> fm_contra G (classes lits) lits = true -> False.
Proof.
  intros G V lits HV H Hc. unfold fm_contra in Hc. cbv zeta in Hc.
  pose proof (lia_polys_ok G V lits HV H) as Hps.
  destruct (lia_oracle (fm_vars (lia_polys G (classes lits) lits)) (lia_polys G (classes lits) lits))
    as [cert | |].
  - apply orb_true_iff in Hc as [Hc | Hc].
    + eapply lia_cert_ok_sound; eauto.
    + eapply fm_solve_sound; eauto.
  - discriminate.
  - eapply fm_solve_sound; eauto.
Qed.

Definition theory0 (G : aenv) (lits : list lit) : bool :=
  let cls := classes lits in
  existsb cls_clash cls || diseq_clash cls lits || fm_contra G cls lits.

Theorem theory0_sound : forall G V lits, vtyped G V ->
  Forall (lit_holds V) lits -> theory0 G lits = true -> False.
Proof.
  intros G V lits HV H Ht. unfold theory0 in Ht.
  apply orb_true_iff in Ht as [Ht | Ht]; [apply orb_true_iff in Ht as [Ht | Ht] |].
  - apply existsb_exists in Ht as [c [Hc Hcl]].
    pose proof (classes_ok V lits H) as Hok. rewrite Forall_forall in Hok.
    eapply cls_clash_sound; eauto.
  - eapply diseq_clash_sound; eauto.
  - eapply fm_contra_sound; eauto.
Qed.

(** The constant a term equals, when its class has one (so [name == "Limbo"]
    lets [len(name)] be computed: [5]). *)
Definition is_tc (u : tm) : bool := match u with TC _ => true | _ => false end.

(** *** Congruence

    Equal arguments give equal results: every term is rewritten, inside out,
    to its class's constant if it has one, and otherwise to the class's first
    member. Afterwards [len(a)] and [len(b)] with [a == b] are the same term;
    and a constant stays a constant (with [len(s) == 1], [len(s') == 2] and
    [s == s'], both lengths become one term, equal to [1] and to [2]). *)

(* the class's first member: its constant, if it has one ([add_eq] puts it first) *)
Definition rep (cls : list (list tm)) (t : tm) : tm :=
  match find (fun c => existsb (tm_eqb t) c) cls with
  | Some (r :: _) => r
  | _ => t
  end.

Lemma rep_ok : forall V cls t v, Forall (cls_ok V) cls -> tsem V t = Some v ->
  tsem V (rep cls t) = Some v.
Proof.
  intros V cls t v Hok Ht. unfold rep.
  destruct (find (fun c => existsb (tm_eqb t) c) cls) as [[|r c]|] eqn:Hf; auto.
  apply find_some in Hf as [Hin He]. apply existsb_exists in He as [u [Hu Hut]].
  apply tm_eqb_eq in Hut. subst u. rewrite Forall_forall in Hok.
  destruct (Hok _ Hin) as [w Hw]. rewrite (Hw t Hu) in Ht. rewrite (Hw r (or_introl eq_refl)).
  exact Ht.
Qed.

Definition const_of (cls : list (list tm)) (t : tm) : tm :=
  match t with
  | TC _ => t
  | _ =>
      match find (fun c => existsb (tm_eqb t) c) cls with
      | Some c => match find is_tc c with Some k => k | None => t end
      | None => t
      end
  end.

Lemma const_of_ok : forall V cls t v, Forall (cls_ok V) cls -> tsem V t = Some v ->
  tsem V (const_of cls t) = Some v.
Proof.
  intros V cls t v Hok Ht. unfold const_of. destruct t; auto;
  (destruct (find _ cls) as [c|] eqn:Hf; auto;
   apply find_some in Hf as [Hin He]; apply existsb_exists in He as [u [Hu Hut]];
   apply tm_eqb_eq in Hut; subst u; rewrite Forall_forall in Hok;
   destruct (Hok _ Hin) as [w Hw];
   destruct (find is_tc c) as [k|] eqn:Hk; auto;
   apply find_some in Hk as [Hk _]; rewrite (Hw k Hk); rewrite (Hw _ Hu) in Ht; exact Ht).
Qed.

(** Operations on constants are computed; otherwise the term stays. *)
Definition fold_un (cls : list (list tm)) (o : unop) (a : tm) : tm :=
  match const_of cls a with
  | TC v => match eval_unop o v with Some w => TC w | None => TUn o a end
  | _ => TUn o a
  end.

Definition fold_bin_const (cls : list (list tm)) (o : binop) (a b : tm) : tm :=
  match const_of cls a, const_of cls b with
  | TC v, TC w => match eval_binop o v w with Some r => TC r | None => TBin o a b end
  | _, _ => TBin o a b
  end.

Lemma fold_un_ok : forall V cls o a r, Forall (cls_ok V) cls -> tsem V (TUn o a) = Some r ->
  tsem V (fold_un cls o a) = Some r.
Proof.
  intros V cls o a r Hok H. unfold fold_un.
  apply tsem_un in H as [va [Ha Hv]].
  pose proof (const_of_ok V cls a va Hok Ha) as Hc.
  destruct (const_of cls a) as [ | v | | | | | ] eqn:E; try (cbn [tsem]; rewrite Ha; exact Hv).
  simpl in Hc. injection Hc as ->. rewrite Hv. reflexivity.
Qed.

Lemma fold_bin_const_ok : forall V cls o a b r, Forall (cls_ok V) cls -> tsem V (TBin o a b) = Some r ->
  tsem V (fold_bin_const cls o a b) = Some r.
Proof.
  intros V cls o a b r Hok H. unfold fold_bin_const.
  apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]].
  pose proof (const_of_ok V cls a va Hok Ha) as Hca. pose proof (const_of_ok V cls b vb Hok Hb) as Hcb.
  destruct (const_of cls a) as [ | v | | | | | ] eqn:Ea; try (cbn [tsem]; rewrite Ha, Hb; exact Hv);
  destruct (const_of cls b) as [ | w | | | | | ] eqn:Eb; try (cbn [tsem]; rewrite Ha, Hb; exact Hv).
  simpl in Hca, Hcb. injection Hca as ->. injection Hcb as ->. rewrite Hv. reflexivity.
Qed.

(** Known remainders propagate through ring operations. This is deliberately
    partial: an unknown residue stays unknown, never an extra assumption. *)
Fixpoint mod_literal (t : tm) : tm :=
  match t with
  | TUn o a => fold_un [] o (mod_literal a)
  | TBin o a b => fold_bin_const [] o (mod_literal a) (mod_literal b)
  | _ => t
  end.

Lemma mod_literal_ok : forall V t v, tsem V t = Some v -> tsem V (mod_literal t) = Some v.
Proof.
  intros V t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb | a IHa b IHb | x e a IHa];
    intros v H; cbn [mod_literal]; try exact H.
  - apply fold_un_ok; [constructor |]. apply tsem_un in H as [va [Ha Hv]].
    cbn [tsem]. rewrite (IHa _ Ha). exact Hv.
  - apply fold_bin_const_ok; [constructor |]. apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]].
    cbn [tsem]. rewrite (IHa _ Ha), (IHb _ Hb). exact Hv.
Qed.

Definition mod_match (cls : list (list tm)) (m : Z) (t u : tm) : bool :=
  match u with
  | TBin OMod a b => tm_eqb (rep cls a) (rep cls t) &&
                     tm_eqb (mod_literal (const_of cls b)) (TC (VInt m))
  | _ => false
  end.

Lemma mod_match_ok : forall V cls m t z u v,
  Forall (cls_ok V) cls -> tsem V t = Some (VInt z) ->
  tsem V u = Some v -> mod_match cls m t u = true ->
  v = VInt (z mod m).
Proof.
  intros V cls m t z u v Hok Ht Hu Hmatch.
  destruct u as [a | c | o a | o a b | c a b | a b | x e a]; try discriminate.
  destruct o; try discriminate.
  apply andb_true_iff in Hmatch as [Hma Hmb].
  apply tm_eqb_eq in Hma. apply tm_eqb_eq in Hmb.
  apply tsem_bin in Hu as [va [vb [Ha [Hb Hv]]]].
  pose proof (rep_ok V cls _ _ Hok Ha) as Hra.
  pose proof (rep_ok V cls _ _ Hok Ht) as Hrt.
  rewrite Hma, Hrt in Hra. injection Hra as <-.
  pose proof (mod_literal_ok V _ _ (const_of_ok V cls _ _ Hok Hb)) as Hcb.
  rewrite Hmb in Hcb. cbn [tsem] in Hcb. injection Hcb as <-.
  cbn [eval_binop] in Hv. injection Hv as <-. reflexivity.
Qed.

Definition mod_lookup (cls : list (list tm)) (m : Z) (t : tm) : option Z :=
  match find (existsb (mod_match cls m t)) cls with
  | Some c => match find is_tc (map mod_literal c) with Some (TC (VInt r)) => Some r | _ => None end
  | None => None
  end.

Lemma mod_lookup_ok : forall V cls m t z r,
  Forall (cls_ok V) cls -> tsem V t = Some (VInt z) ->
  mod_lookup cls m t = Some r -> r = (z mod m)%Z.
Proof.
  intros V cls m t z r Hok Ht Hr. unfold mod_lookup in Hr.
  destruct (find _ cls) as [c|] eqn:Hc; try discriminate.
  apply find_some in Hc as [Hc He]. apply existsb_exists in He as [u [Hu Hmatch]].
  pose proof Hok as Hclasses. rewrite Forall_forall in Hclasses.
  destruct (Hclasses c Hc) as [v Hv].
  destruct (find is_tc (map mod_literal c)) as [k|] eqn:Hk; try discriminate.
  apply find_some in Hk as [Hk _].
  apply in_map_iff in Hk as [original [Hliteral Hk]].
  pose proof (mod_literal_ok V original v (Hv _ Hk)) as Hconst.
  rewrite Hliteral in Hconst.
  destruct k; try discriminate. destruct v0; try discriminate.
  injection Hr as <-. cbn [tsem] in Hconst.
  injection Hconst as <-.
  pose proof (mod_match_ok V cls m t z u (VInt z0) Hok Ht (Hv _ Hu) Hmatch) as Hmod.
  injection Hmod as ->. reflexivity.
Qed.

Definition mod_known (cls : list (list tm)) (m : Z) (t : tm) : option Z :=
  match const_of cls t with
  | TC (VInt z) => Some (z mod m)%Z
  | _ => mod_lookup cls m t
  end.

Lemma mod_known_ok : forall V cls m t z r,
  Forall (cls_ok V) cls -> tsem V t = Some (VInt z) ->
  mod_known cls m t = Some r -> r = (z mod m)%Z.
Proof.
  intros V cls m t z r Hok Ht Hr. unfold mod_known in Hr.
  pose proof (const_of_ok V cls t (VInt z) Hok Ht) as Hc.
  destruct (const_of cls t) as [a | v | o a | o a b | c a b | a b | x e a];
    try exact (mod_lookup_ok V cls m t z r Hok Ht Hr).
  destruct v; cbn [tsem] in Hc; try discriminate.
  injection Hc as ->. injection Hr as <-. reflexivity.
Qed.

Fixpoint mod_eval (cls : list (list tm)) (m : Z) (t : tm) : option Z :=
  match mod_known cls m t with
  | Some r => Some r
  | None =>
      match t with
      | TBin OAdd a b =>
          match mod_eval cls m a, mod_eval cls m b with
          | Some x, Some y => Some ((x + y) mod m)%Z | _, _ => None end
      | TBin OSub a b =>
          match mod_eval cls m a, mod_eval cls m b with
          | Some x, Some y => Some ((x - y) mod m)%Z | _, _ => None end
      | TBin OMul a b =>
          match mod_eval cls m a, mod_eval cls m b with
          | Some x, Some y => Some ((x * y) mod m)%Z | _, _ => None end
      | TUn ONeg a =>
          match mod_eval cls m a with
          | Some x => Some ((0 - x) mod m)%Z | None => None end
      | _ => None
      end
  end.

Lemma mod_eval_ok : forall V cls m t z r,
  m <> 0%Z -> Forall (cls_ok V) cls -> tsem V t = Some (VInt z) ->
  mod_eval cls m t = Some r -> r = (z mod m)%Z.
Proof.
  intros V cls m t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb | a IHa b IHb | x e a IHa];
    intros z r Hm Hok Ht Hr; cbn [mod_eval] in Hr;
    match type of Hr with context [mod_known _ _ ?t] =>
      destruct (mod_known cls m t) as [k|] eqn:Hk
    end; try (injection Hr as <-; eapply mod_known_ok; eauto); try discriminate.
  - destruct o; try discriminate. apply tsem_un in Ht as [va [Ha Hv]].
    destruct va; cbn [eval_unop] in Hv; try discriminate. injection Hv as <-.
    destruct (mod_eval cls m a) as [ra|] eqn:Hr1; try discriminate.
    injection Hr as <-. rewrite (IHa _ _ Hm Hok Ha eq_refl).
    pose proof (Zminus_mod 0 z0 m) as Hsub.
    rewrite Z.mod_0_l in Hsub by exact Hm. symmetry. exact Hsub.
  - destruct o; try discriminate;
      apply tsem_bin in Ht as [va [vb [Ha [Hb Hv]]]];
      destruct va; destruct vb; cbn [eval_binop] in Hv; try discriminate;
      injection Hv as <-;
      destruct (mod_eval cls m a) as [ra|] eqn:Hr1; try discriminate;
      destruct (mod_eval cls m b) as [rb|] eqn:Hr2; try discriminate;
      injection Hr as <-;
      rewrite (IHa _ _ Hm Hok Ha eq_refl), (IHb _ _ Hm Hok Hb eq_refl).
    + symmetry. apply Z.add_mod. exact Hm.
    + symmetry. apply Zminus_mod.
    + symmetry. apply Z.mul_mod. exact Hm.
Qed.

(** A head column can be equated to an arithmetic expression (for example
    [count.n = n + 2]). Inspect that expression when reducing its remainder,
    rather than stopping at the column chosen as the class representative. *)
Definition mod_arg (cls : list (list tm)) (t : tm) : tm :=
  match find (fun c => existsb (tm_eqb t) c) cls with
  | Some c =>
      match find (fun u => match u with
                           | TBin OAdd _ _ | TBin OSub _ _ | TBin OMul _ _ | TUn ONeg _ => true
                           | _ => false end) c with
      | Some u => u | None => t end
  | None => t
  end.

Lemma mod_arg_ok : forall V cls t v, Forall (cls_ok V) cls -> tsem V t = Some v ->
  tsem V (mod_arg cls t) = Some v.
Proof.
  intros V cls t v Hok Ht. unfold mod_arg.
  destruct (find _ cls) as [c|] eqn:Hc; auto.
  apply find_some in Hc as [Hc He]. apply existsb_exists in He as [u [Hu Hut]].
  apply tm_eqb_eq in Hut. subst u. rewrite Forall_forall in Hok.
  destruct (Hok _ Hc) as [w Hw].
  destruct (find _ c) as [u|] eqn:Hfind; auto.
  apply find_some in Hfind as [Hmember _]. rewrite (Hw _ Hmember).
  rewrite (Hw _ Hu) in Ht. exact Ht.
Qed.

Definition fold_bin (cls : list (list tm)) (o : binop) (a b : tm) : tm :=
  match o, const_of cls b with
  | OMod, TC (VInt m) =>
      if Z.eqb m 0 then fold_bin_const cls o a b else
      match mod_eval cls m (mod_arg cls a) with
      | Some r => TC (VInt r)
      | None => fold_bin_const cls o a b
      end
  | _, _ => fold_bin_const cls o a b
  end.

Lemma fold_bin_ok : forall V cls o a b r, Forall (cls_ok V) cls -> tsem V (TBin o a b) = Some r ->
  tsem V (fold_bin cls o a b) = Some r.
Proof.
  intros V cls o a b r Hok H. unfold fold_bin.
  destruct o; try (apply fold_bin_const_ok; assumption).
  pose proof H as H0. apply tsem_bin in H as [va [vb [Ha [Hb Hv]]]].
  pose proof (const_of_ok V cls b vb Hok Hb) as Hcb.
  destruct (const_of cls b); try (apply fold_bin_const_ok; assumption).
  destruct v; try (apply fold_bin_const_ok; assumption).
  destruct (Z.eqb z 0) eqn:Hz; [apply fold_bin_const_ok; assumption |].
  destruct (mod_eval cls z (mod_arg cls a)) as [k|] eqn:Hk; [|apply fold_bin_const_ok; assumption].
  cbn [tsem] in Hcb. injection Hcb as <-.
  destruct va; cbn [eval_binop] in Hv; try discriminate. injection Hv as <-.
  apply Z.eqb_neq in Hz.
  rewrite (mod_eval_ok V cls z _ z0 k Hz Hok (mod_arg_ok V cls a _ Hok Ha) Hk). reflexivity.
Qed.

(** A pair of constants is a constant, and an opaque term whose argument
    is a constant is computed: the evaluator, run on known values. *)
Definition fold_pr (cls : list (list tm)) (a b : tm) : tm :=
  match const_of cls a, const_of cls b with
  | TC v, TC w => TC (VPair v w)
  | _, _ => TPr a b
  end.

Definition fold_te (cls : list (list tm)) (x : string) (e : expr) (a : tm) : tm :=
  match const_of cls a with
  | TC v => match eval [(x, v)] e with Some w => TC w | None => TE x e a end
  | _ => TE x e a
  end.

Lemma fold_pr_ok : forall V cls a b r, Forall (cls_ok V) cls -> tsem V (TPr a b) = Some r ->
  tsem V (fold_pr cls a b) = Some r.
Proof.
  intros V cls a b r Hok H. unfold fold_pr. pose proof H as H0. simpl in H.
  destruct (tsem V a) as [va|] eqn:Ha; destruct (tsem V b) as [vb|] eqn:Hb; try discriminate.
  pose proof (const_of_ok V cls a va Hok Ha) as Hca. pose proof (const_of_ok V cls b vb Hok Hb) as Hcb.
  destruct (const_of cls a) as [ | v | | | | | ] eqn:Ea; try exact H0;
  destruct (const_of cls b) as [ | w | | | | | ] eqn:Eb; try exact H0.
  simpl in Hca, Hcb. injection Hca as ->. injection Hcb as ->. exact H.
Qed.

Lemma fold_te_ok : forall V cls x e a r, Forall (cls_ok V) cls -> tsem V (TE x e a) = Some r ->
  tsem V (fold_te cls x e a) = Some r.
Proof.
  intros V cls x e a r Hok H. unfold fold_te. pose proof H as H0. simpl in H.
  destruct (tsem V a) as [va|] eqn:Ha; [| discriminate].
  pose proof (const_of_ok V cls a va Hok Ha) as Hc.
  destruct (const_of cls a) as [ | v | | | | | ] eqn:E; try exact H0.
  simpl in Hc. injection Hc as ->. rewrite H. reflexivity.
Qed.

Fixpoint canon (cls : list (list tm)) (t : tm) : tm :=
  match t with
  | TA _ | TC _ => rep cls t
  | TUn o a => rep cls (fold_un cls o (canon cls a))
  | TBin o a b => rep cls (fold_bin cls o (canon cls a) (canon cls b))
  | TIf c a b => rep cls (TIf (canon cls c) (canon cls a) (canon cls b))
  | TPr a b => rep cls (fold_pr cls (canon cls a) (canon cls b))
  | TE x e a => rep cls (fold_te cls x e (canon cls a))
  end.

Lemma canon_ok : forall V cls t v, Forall (cls_ok V) cls -> tsem V t = Some v ->
  tsem V (canon cls t) = Some v.
Proof.
  intros V cls t. induction t as [a | c | o a IHa | o a IHa b IHb | c IHc a IHa b IHb | pa IHpa pb IHpb | px pe pa IHpa];
    intros v Hok Ht; simpl; apply rep_ok; auto.
  - apply fold_un_ok; [exact Hok |]. apply tsem_un in Ht as [va [Ha Hv]]. simpl. rewrite (IHa va Hok Ha). exact Hv.
  - apply fold_bin_ok; [exact Hok |]. apply tsem_bin in Ht as [va [vb [Ha [Hb Hv]]]]. simpl.
    rewrite (IHa va Hok Ha), (IHb vb Hok Hb). exact Hv.
  - simpl in Ht. simpl. destruct (tsem V c) as [vc|] eqn:Hc; try discriminate.
    rewrite (IHc vc Hok eq_refl).
    destruct vc as [| [|] | | | | | | |]; try discriminate; auto.
  - apply fold_pr_ok; [exact Hok |]. simpl in Ht |- *.
    destruct (tsem V pa) as [va|] eqn:Ha; destruct (tsem V pb) as [vb|] eqn:Hb; try discriminate.
    rewrite (IHpa va Hok eq_refl), (IHpb vb Hok eq_refl). exact Ht.
  - apply fold_te_ok; [exact Hok |]. simpl in Ht |- *.
    destruct (tsem V pa) as [va|] eqn:Ha; [| discriminate].
    rewrite (IHpa va Hok eq_refl). exact Ht.
Qed.

(* A literal's own term is in the class of [true] (or [false]), so it is
   not replaced by its class's representative, only its parts are: the
   literal keeps what it says. *)
Definition canon_top (cls : list (list tm)) (t : tm) : tm :=
  match t with
  | TUn o a => fold_un cls o (canon cls a)
  | TBin o a b => fold_bin cls o (canon cls a) (canon cls b)
  | TIf c a b => TIf (canon cls c) (canon cls a) (canon cls b)
  | TPr a b => fold_pr cls (canon cls a) (canon cls b)
  | TE x e a => fold_te cls x e (canon cls a)
  | _ => t
  end.

Lemma canon_top_ok : forall V cls t v, Forall (cls_ok V) cls -> tsem V t = Some v ->
  tsem V (canon_top cls t) = Some v.
Proof.
  intros V cls t v Hok Ht. destruct t as [a | c | o a | o a b | c a b | pa pb | px pe pa]; simpl; auto.
  - apply fold_un_ok; [exact Hok |]. apply tsem_un in Ht as [va [Ha Hv]]. simpl. rewrite (canon_ok V cls a va Hok Ha). exact Hv.
  - apply fold_bin_ok; [exact Hok |]. apply tsem_bin in Ht as [va [vb [Ha [Hb Hv]]]]. simpl.
    rewrite (canon_ok V cls a va Hok Ha), (canon_ok V cls b vb Hok Hb). exact Hv.
  - simpl in Ht. destruct (tsem V c) as [vc|] eqn:Hc; try discriminate.
    rewrite (canon_ok V cls c vc Hok Hc).
    destruct vc as [| [|] | | | | | | |]; try discriminate; apply canon_ok; auto.
  - apply fold_pr_ok; [exact Hok |]. simpl in Ht |- *.
    destruct (tsem V pa) as [va|] eqn:Ha; destruct (tsem V pb) as [vb|] eqn:Hb; try discriminate.
    rewrite (canon_ok V cls pa va Hok Ha), (canon_ok V cls pb vb Hok Hb). exact Ht.
  - apply fold_te_ok; [exact Hok |]. simpl in Ht |- *.
    destruct (tsem V pa) as [va|] eqn:Ha; [| discriminate].
    rewrite (canon_ok V cls pa va Hok Ha). exact Ht.
Qed.

Definition canon_lit (cls : list (list tm)) (l : lit) : lit :=
  match l with
  | LTrue t => LTrue (canon_top cls t)
  | LFalse t => LFalse (canon_top cls t)
  end.

Lemma canon_lit_ok : forall V cls l, Forall (cls_ok V) cls -> lit_holds V l ->
  lit_holds V (canon_lit cls l).
Proof. intros V cls [t|t] Hok H; simpl in *; apply canon_top_ok; auto. Qed.

Definition canon_lits (lits : list lit) : list lit := map (canon_lit (classes lits)) lits.

Definition theory (G : aenv) (lits : list lit) : bool :=
  theory0 G lits || theory0 G (canon_lits lits).

(* At the end of a case, also congruence closure: canonical terms keep only
   one equation of several ([base == int(raw)] and [show(base) == raw] with
   [raw == raw'] and [show(int(raw')) != raw'] need both). Only there: it
   costs more, and on every step of the search it would cost too much. *)
Definition is_app (t : tm) : bool := match t with TUn _ _ | TBin _ _ _ | TPr _ _ | TE _ _ _ => true | _ => false end.

(* only when an equation or a difference is about an operation's result:
   otherwise congruence adds nothing to what [theory] knows *)
Definition cc_worth (lits : list lit) : bool :=
  existsb (fun l => match l with
                    | LTrue (TBin OEq a b) | LFalse (TBin OEq a b) => is_app a || is_app b
                    | _ => false
                    end) lits.

Definition theory_full (G : aenv) (lits : list lit) : bool := theory G lits || (cc_worth lits && theory_cc lits).

Lemma canon_lits_ok : forall V lits, Forall (lit_holds V) lits -> Forall (lit_holds V) (canon_lits lits).
Proof.
  intros V lits H. pose proof (classes_ok V lits H) as Hok.
  apply Forall_forall. intros l Hl. unfold canon_lits in Hl. apply in_map_iff in Hl as [l' [<- Hl']].
  apply canon_lit_ok; [exact Hok |]. rewrite Forall_forall in H. auto.
Qed.

Theorem theory_sound : forall G V lits, vtyped G V ->
  Forall (lit_holds V) lits -> theory G lits = true -> False.
Proof.
  intros G V lits HV H Ht. unfold theory in Ht.
  apply orb_true_iff in Ht as [Ht | Ht].
  - eapply theory0_sound; eauto.
  - eapply (theory0_sound G V); [exact HV | apply canon_lits_ok, H | exact Ht].
Qed.

Theorem theory_full_sound : forall G V lits, vtyped G V ->
  Forall (lit_holds V) lits -> theory_full G lits = true -> False.
Proof.
  intros G V lits HV H Ht. unfold theory_full in Ht. apply orb_true_iff in Ht as [Ht | Ht].
  - eapply theory_sound; eauto.
  - apply andb_true_iff in Ht as [_ Ht]. eapply theory_cc_sound; eauto.
Qed.

(** *** Case splitting

    [refute] breaks the formulas into cases; each case must end in a
    contradiction. The result is [None] when every case does, or a case it
    could not rule out (for error messages).

    It splits as late and as little as it can: everything definite is taken
    in first; then, before choosing, each option of every disjunction that
    already contradicts what is known is dropped ([prune]); a disjunction
    left with one option is no choice at all; only when every disjunction
    still has two options does it branch. *)

Definition is_or (h : hf) : bool := match h with HO _ _ => true | _ => false end.
Definition is_hf (h : hf) : bool := match h with HF => true | _ => false end.
#[local] Arguments is_or : simpl never.
#[local] Arguments is_hf : simpl never.

(** The facts that can take part in a contradiction with [l]: those
    connected to it through shared atoms. [prune] only asks whether an
    option contradicts facts already known to be consistent, so a
    contradiction must involve the option; looking at its part of the facts
    is much cheaper (Fourier-Motzkin grows fast with the number of
    variables), and any part of what holds is sound to use. *)
Fixpoint tm_atoms (t : tm) : list atom :=
  match t with
  | TA a => [a]
  | TC _ => []
  | TUn _ a => tm_atoms a
  | TBin _ a b => tm_atoms a ++ tm_atoms b
  | TIf c a b => tm_atoms c ++ tm_atoms a ++ tm_atoms b
  | TPr a b => tm_atoms a ++ tm_atoms b
  | TE _ _ a => tm_atoms a
  end.

Definition lit_atoms (l : lit) : list atom := match l with LTrue t | LFalse t => tm_atoms t end.

Definition atom_in (a : atom) (xs : list atom) : bool :=
  existsb (fun b => if atom_eq_dec a b then true else false) xs.

Definition touches (xs : list atom) (l : lit) : bool := existsb (fun a => atom_in a xs) (lit_atoms l).

Fixpoint atom_reach (n : nat) (xs : list atom) (lits : list lit) : list atom :=
  match n with
  | O => xs
  | S n' =>
      let more := filter (fun a => negb (atom_in a xs)) (flat_map lit_atoms (filter (touches xs) lits)) in
      match more with
      | [] => xs
      | _ => atom_reach n' (xs ++ more) lits
      end
  end.

Definition near (l : lit) (lits : list lit) : list lit :=
  filter (touches (atom_reach (length lits) (lit_atoms l) lits)) lits.

Lemma near_sub : forall V l lits, Forall (lit_holds V) lits -> Forall (lit_holds V) (near l lits).
Proof.
  intros V l lits H. unfold near. rewrite Forall_forall in H |- *. intros x Hx.
  apply filter_In in Hx as [Hx _]. auto.
Qed.

(** Drops the options of a disjunction that contradict [lits]. *)
Fixpoint prune (G : aenv) (lits : list lit) (h : hf) : hf :=
  match h with
  | HO a b =>
      match prune G lits a, prune G lits b with
      | HF, b' => b'
      | a', HF => a'
      | a', b' => HO a' b'
      end
  | HL l => if theory G (l :: near l lits) then HF else HL l
  | _ => h
  end.

Lemma prune_sound : forall G V lits h, vtyped G V -> Forall (lit_holds V) lits ->
  hf_holds V h -> hf_holds V (prune G lits h).
Proof.
  intros G V lits h HV Hl. induction h as [| | l | a IHa b IHb | a IHa b IHb]; intros Hh; simpl; auto.
  - destruct (theory G (l :: near l lits)) eqn:E; [| exact Hh].
    exfalso. eapply theory_sound; [exact HV | constructor; [exact Hh | apply near_sub; exact Hl] | exact E].
  - simpl in Hh. destruct Hh as [Ha | Hb].
    + pose proof (IHa Ha) as H. destruct (prune G lits a); destruct (prune G lits b);
        simpl in *; auto; contradiction.
    + pose proof (IHb Hb) as H. destruct (prune G lits a); destruct (prune G lits b);
        simpl in *; auto; contradiction.
Qed.

#[local] Arguments prune : simpl never.

(** Marks a case [refute] returns because it ran out of fuel, not because
    the case is consistent: so messages can say the checker gave up. A
    string is never a boolean, so the checker never makes this literal
    itself. *)
Definition gave_up : lit := LTrue (TC (VStr "refute: out of fuel")).

(** When it must split, it splits the disjunction with the fewest options
    first: a choice that collapses at once costs little, and a wide one
    split early multiplies every later case. *)
Fixpoint width (h : hf) : nat := match h with HO a b => width a + width b | _ => 1 end.

Fixpoint pick_small (l : list hf) : list hf :=
  match l with
  | [] => []
  | x :: r =>
      match pick_small r with
      | y :: r' => if Nat.ltb (width y) (width x) then y :: x :: r' else x :: y :: r'
      | [] => [x]
      end
  end.

Lemma pick_small_in : forall l x, In x (pick_small l) <-> In x l.
Proof.
  induction l as [|a r IH]; intros x; simpl; [tauto |].
  destruct (pick_small r) as [|y r'] eqn:E.
  - assert (Hr : forall z, ~ In z r) by (intros z Hz; apply IH in Hz; exact Hz).
    simpl. split; [intros [<- | []]; auto | intros [<- | H]; [auto | exfalso; exact (Hr x H)]].
  - destruct (Nat.ltb (width y) (width a)); simpl; rewrite <- IH; simpl; tauto.
Qed.

(** *** Bounds a disjunction implies

    Whichever option of [x == 1 || x == 2 || x == 3] holds, [1 <= x] and
    [x <= 3] do. Taking such bounds in before splitting often refutes a case
    with no split at all: arithmetic over several such values (a sum of them,
    compared with a bound) would otherwise be split into every combination of
    their options, with Fourier-Motzkin run on each. *)

Definition bnd := (tm * option Z * option Z)%type.

Definition lo_ok (lo : option Z) (z : Z) : Prop := match lo with Some l => (l <= z)%Z | None => True end.
Definition hi_ok (hi : option Z) (z : Z) : Prop := match hi with Some h => (z <= h)%Z | None => True end.

Definition bnd_holds (V : valuation) (b : bnd) : Prop :=
  match b with (t, lo, hi) => exists z, tsem V t = Some (VInt z) /\ lo_ok lo z /\ hi_ok hi z end.

Definition const_int (t : tm) : option Z := match t with TC (VInt c) => Some c | _ => None end.

Lemma const_int_sound : forall V t c, const_int t = Some c -> tsem V t = Some (VInt c).
Proof.
  intros V t c H. destruct t as [| v | | | | |]; try discriminate.
  destruct v; try discriminate. injection H as <-. reflexivity.
Qed.

(** The bound a comparison with a constant gives the other side, if it holds
    ([pos]) or fails. *)
Definition right_bound (pos : bool) (o : binop) (a : tm) (c : Z) : option bnd :=
  match pos, o with
  | true, OEq => Some (a, Some c, Some c)
  | true, OLe => Some (a, None, Some c)
  | true, OLt => Some (a, None, Some (c - 1)%Z)
  | false, OLe => Some (a, Some (c + 1)%Z, None)
  | false, OLt => Some (a, Some c, None)
  | _, _ => None
  end.

Definition left_bound (pos : bool) (o : binop) (c : Z) (b : tm) : option bnd :=
  match pos, o with
  | true, OEq => Some (b, Some c, Some c)
  | true, OLe => Some (b, Some c, None)
  | true, OLt => Some (b, Some (c + 1)%Z, None)
  | false, OLe => Some (b, None, Some (c - 1)%Z)
  | false, OLt => Some (b, None, Some c)
  | _, _ => None
  end.

(** A term as another plus a constant: [z + 2] is [(z, 2)]. *)
Definition split_off (b : tm) : tm * Z :=
  match b with
  | TBin o x y =>
      match o, const_int y with
      | OAdd, Some c => (x, c)
      | OSub, Some c => (x, (- c)%Z)
      | _, _ => (b, 0%Z)
      end
  | _ => (b, 0%Z)
  end.

(** A comparison of two terms bounds their difference: [y == z + 2] gives
    [y - z] in [2, 2], so [y == z || y == z + 2] gives [0 <= y - z <= 2].
    Only when the terms are ints: [<] and [<=] compare only ints, and for
    [==], [G] must say a side is one. *)
Definition diff_bound (G : aenv) (pos : bool) (o : binop) (a b : tm) : option bnd :=
  let (b', c) := split_off b in
  if match o with OEq => is_int G a || is_int G b | OLe | OLt => true | _ => false end
  then right_bound pos o (TBin OSub a b') c
  else None.

Definition cmp_bound (G : aenv) (pos : bool) (o : binop) (a b : tm) : option bnd :=
  match const_int b with
  | Some c => right_bound pos o a c
  | None => match const_int a with Some c => left_bound pos o c b | None => diff_bound G pos o a b end
  end.

(* each case: the compared value is an int within the bound *)
Ltac bound_case Ha He :=
  first
    [ simpl in He; injection He as He; apply value_eqb_eq in He; subst;
      eexists; split; [exact Ha | unfold lo_ok, hi_ok; lia]
    | match goal with v : value |- _ => destruct v end; simpl in He; try discriminate;
      injection He as He; rewrite ?Z.ltb_lt, ?Z.leb_le, ?Z.ltb_ge, ?Z.leb_gt in He;
      eexists; split; [exact Ha | unfold lo_ok, hi_ok; lia] ].

Lemma right_bound_sound : forall V pos o a c va x,
  tsem V a = Some va -> eval_binop o va (VInt c) = Some (VBool pos) ->
  right_bound pos o a c = Some x -> bnd_holds V x.
Proof.
  intros V pos o a c va x Ha He Hx.
  destruct pos; destruct o; cbn [right_bound] in Hx; try discriminate; injection Hx as <-; cbn [bnd_holds];
    bound_case Ha He.
Qed.

Lemma left_bound_sound : forall V pos o b c vb x,
  tsem V b = Some vb -> eval_binop o (VInt c) vb = Some (VBool pos) ->
  left_bound pos o c b = Some x -> bnd_holds V x.
Proof.
  intros V pos o b c vb x Hb He Hx.
  destruct pos; destruct o; cbn [left_bound] in Hx; try discriminate; injection Hx as <-; cbn [bnd_holds];
    bound_case Hb He.
Qed.

Lemma split_off_ok : forall V b b' c z, split_off b = (b', c) -> tsem V b = Some (VInt z) ->
  exists z', tsem V b' = Some (VInt z') /\ z = (z' + c)%Z.
Proof.
  intros V b b' c z Hs Hb. unfold split_off in Hs.
  destruct b as [ | | | o x y | | | ];
    try (injection Hs as <- <-; exists z; split; [exact Hb | lia]).
  destruct o; destruct (const_int y) as [k|] eqn:Ey;
    try (injection Hs as <- <-; exists z; split; [exact Hb | lia]).
  - injection Hs as <- <-. apply tsem_bin in Hb as [vx [vy [Hx [Hy Hv]]]].
    rewrite (const_int_sound V y k Ey) in Hy. injection Hy as <-.
    destruct vx; simpl in Hv; try discriminate. injection Hv as Hv. exists z0. split; [exact Hx | lia].
  - injection Hs as <- <-. apply tsem_bin in Hb as [vx [vy [Hx [Hy Hv]]]].
    rewrite (const_int_sound V y k Ey) in Hy. injection Hy as <-.
    destruct vx; simpl in Hv; try discriminate. injection Hv as Hv. exists z0. split; [exact Hx | lia].
Qed.

Lemma value_eqb_int : forall x y, value_eqb (VInt x) (VInt y) = Z.eqb x y.
Proof.
  intros x y. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | E].
  - injection E as ->. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intros ->. apply E. reflexivity.
Qed.

Lemma diff_bound_sound : forall G V pos o a b x, vtyped G V ->
  tsem V (TBin o a b) = Some (VBool pos) -> diff_bound G pos o a b = Some x -> bnd_holds V x.
Proof.
  intros G V pos o a b x HV H Hx. apply tsem_bin in H as [va [vb [Ha [Hb He]]]]. unfold diff_bound in Hx.
  destruct (split_off b) as [b' c] eqn:Es.
  destruct o; cbn [right_bound] in Hx; try discriminate.
  - destruct va as [| | za | | | | | |]; try (simpl in He; discriminate).
    destruct vb as [| | zb | | | | | |]; try (simpl in He; discriminate).
    destruct (split_off_ok V b b' c zb Es Hb) as [zb' [Hb' Hz]]. subst zb.
    eapply (right_bound_sound V pos OLt (TBin OSub a b') c (VInt (za - zb'))); [cbn [tsem]; rewrite Ha, Hb'; reflexivity | | exact Hx].
    rewrite <- He. simpl. f_equal. f_equal. apply Bool.eq_iff_eq_true. rewrite !Z.ltb_lt. lia.
  - destruct va as [| | za | | | | | |]; try (simpl in He; discriminate).
    destruct vb as [| | zb | | | | | |]; try (simpl in He; discriminate).
    destruct (split_off_ok V b b' c zb Es Hb) as [zb' [Hb' Hz]]. subst zb.
    eapply (right_bound_sound V pos OLe (TBin OSub a b') c (VInt (za - zb'))); [cbn [tsem]; rewrite Ha, Hb'; reflexivity | | exact Hx].
    rewrite <- He. simpl. f_equal. f_equal. apply Bool.eq_iff_eq_true. rewrite !Z.leb_le. lia.
  - destruct (is_int G a || is_int G b) eqn:Ei; [| discriminate].
    destruct pos; cbn [right_bound] in Hx; [| discriminate].
    simpl in He. injection He as He. apply value_eqb_eq in He. subst vb.
    assert (Hz : exists za, va = VInt za).
    { apply orb_true_iff in Ei as [Ei | Ei]; [eapply is_int_ok; eauto | eapply is_int_ok; eauto]. }
    destruct Hz as [za ->].
    destruct (split_off_ok V b b' c za Es Hb) as [zb' [Hb' Hz]].
    eapply (right_bound_sound V true OEq (TBin OSub a b') c (VInt (za - zb'))); [cbn [tsem]; rewrite Ha, Hb'; reflexivity | | exact Hx].
    simpl. rewrite value_eqb_int. f_equal. f_equal. apply Z.eqb_eq. lia.
Qed.

Lemma cmp_bound_sound : forall G V pos o a b x, vtyped G V ->
  tsem V (TBin o a b) = Some (VBool pos) -> cmp_bound G pos o a b = Some x -> bnd_holds V x.
Proof.
  intros G V pos o a b x HV H Hx. pose proof H as H0. apply tsem_bin in H as [va [vb [Ha [Hb He]]]]. unfold cmp_bound in Hx.
  destruct (const_int b) as [c|] eqn:Eb.
  - rewrite (const_int_sound V b c Eb) in Hb. injection Hb as <-. exact (right_bound_sound V pos o a c va x Ha He Hx).
  - destruct (const_int a) as [c|] eqn:Ea.
    + rewrite (const_int_sound V a c Ea) in Ha. injection Ha as <-. exact (left_bound_sound V pos o b c vb x Hb He Hx).
    + exact (diff_bound_sound G V pos o a b x HV H0 Hx).
Qed.

Definition bmin (a b : option Z) : option Z := match a, b with Some x, Some y => Some (Z.min x y) | _, _ => None end.
Definition bmax (a b : option Z) : option Z := match a, b with Some x, Some y => Some (Z.max x y) | _, _ => None end.

Lemma bmin_l : forall a b z, lo_ok a z -> lo_ok (bmin a b) z.
Proof. intros [x|] [y|] z H; unfold lo_ok, bmin in *; auto; lia. Qed.
Lemma bmin_r : forall a b z, lo_ok b z -> lo_ok (bmin a b) z.
Proof. intros [x|] [y|] z H; unfold lo_ok, bmin in *; auto; lia. Qed.
Lemma bmax_l : forall a b z, hi_ok a z -> hi_ok (bmax a b) z.
Proof. intros [x|] [y|] z H; unfold hi_ok, bmax in *; auto; lia. Qed.
Lemma bmax_r : forall a b z, hi_ok b z -> hi_ok (bmax a b) z.
Proof. intros [x|] [y|] z H; unfold hi_ok, bmax in *; auto; lia. Qed.

Fixpoint bfind (t : tm) (bs : list bnd) : option bnd :=
  match bs with
  | [] => None
  | b :: r => match b with (u, _, _) => if tm_eqb t u then Some b else bfind t r end
  end.

Lemma bfind_in : forall t bs u lo hi, bfind t bs = Some (u, lo, hi) -> In (u, lo, hi) bs /\ u = t.
Proof.
  intros t. induction bs as [| [[u0 l0] h0] r IH]; intros u lo hi H; simpl in H; [discriminate |].
  destruct (tm_eqb t u0) eqn:E.
  - injection H as <- <- <-. apply tm_eqb_eq in E. subst. split; [left; reflexivity | reflexivity].
  - destruct (IH u lo hi H) as [Hin Hu]. split; [right; exact Hin | exact Hu].
Qed.

(** The bounds both sides of a disjunction give one term: the wider of each. *)
Definition bjoin (xs ys : list bnd) : list bnd :=
  flat_map
    (fun b => match b with
              | (t, l, h) => match bfind t ys with Some (_, l', h') => [(t, bmin l l', bmax h h')] | None => [] end
              end)
    xs.

Lemma bjoin_sound : forall V xs ys, Forall (bnd_holds V) xs \/ Forall (bnd_holds V) ys ->
  Forall (bnd_holds V) (bjoin xs ys).
Proof.
  intros V xs ys H. unfold bjoin. apply Forall_forall. intros b Hb.
  apply in_flat_map in Hb as [[[t l] h] [Hx Hb]].
  destruct (bfind t ys) as [[[u l'] h']|] eqn:Ef; [| destruct Hb].
  destruct Hb as [<- | []]. destruct (bfind_in t ys u l' h' Ef) as [Hy ->].
  destruct H as [H | H]; rewrite Forall_forall in H.
  - destruct (H _ Hx) as [z [Hz [Hl Hh]]]. exists z. split; [exact Hz | split; [apply bmin_l | apply bmax_l]; auto].
  - destruct (H _ Hy) as [z [Hz [Hl Hh]]]. exists z. split; [exact Hz | split; [apply bmin_r | apply bmax_r]; auto].
Qed.

(** The bounds a boolean term gives, when it is [pos]: through [||] (both
    sides' bounds, joined) and [&&] (each side's), down to comparisons. *)
Fixpoint tm_bound (G : aenv) (pos : bool) (t : tm) : list bnd :=
  match t with
  | TBin o a b =>
      match o with
      | OOr => if pos then bjoin (tm_bound G true a) (tm_bound G true b) else tm_bound G false a ++ tm_bound G false b
      | OAnd => if pos then tm_bound G true a ++ tm_bound G true b else bjoin (tm_bound G false a) (tm_bound G false b)
      | _ => match cmp_bound G pos o a b with Some x => [x] | None => [] end
      end
  | _ => []
  end.

Lemma tm_bound_sound : forall G V t pos, vtyped G V -> tsem V t = Some (VBool pos) -> Forall (bnd_holds V) (tm_bound G pos t).
Proof.
  intros G V t. induction t as [| | | o a IHa b IHb | | | ]; intros pos HV H; cbn [tm_bound]; try apply Forall_nil.
  destruct o.
  all: try (match goal with |- context [cmp_bound ?g ?p ?o ?x1 ?x2] =>
              destruct (cmp_bound g p o x1 x2) as [x|] eqn:E;
              [constructor; [eapply cmp_bound_sound; [exact HV | exact H | exact E] | apply Forall_nil] | apply Forall_nil] end).
  all: apply tsem_bin in H as [va [vb [Ha [Hb He]]]];
       destruct va as [| x | | | | | | |]; try discriminate; destruct vb as [| y | | | | | | |]; try discriminate;
       simpl in He; injection He as He.
  - (* && *) destruct pos.
    + apply andb_true_iff in He as [-> ->]. apply Forall_app. split; [apply IHa | apply IHb]; assumption.
    + apply bjoin_sound. destruct x; [destruct y; [discriminate | right; apply IHb; assumption] | left; apply IHa; assumption].
  - (* || *) destruct pos.
    + apply bjoin_sound. destruct x; [left; apply IHa; assumption | destruct y; [right; apply IHb; assumption | discriminate]].
    + apply orb_false_iff in He as [-> ->]. apply Forall_app. split; [apply IHa | apply IHb]; assumption.
Qed.

Definition lit_bound (G : aenv) (l : lit) : list bnd :=
  match l with LTrue t => tm_bound G true t | LFalse t => tm_bound G false t end.

Lemma lit_bound_sound : forall G V l, vtyped G V -> lit_holds V l -> Forall (bnd_holds V) (lit_bound G l).
Proof. intros G V [t|t] HV H; apply tm_bound_sound; assumption. Qed.

Fixpoint hull (G : aenv) (h : hf) : list bnd :=
  match h with
  | HL l => lit_bound G l
  | HA a b => hull G a ++ hull G b
  | HO a b => bjoin (hull G a) (hull G b)
  | _ => []
  end.

Lemma hull_sound : forall G V h, vtyped G V -> hf_holds V h -> Forall (bnd_holds V) (hull G h).
Proof.
  intros G V h HV. induction h as [| | l | a IHa b IHb | a IHa b IHb]; intros H; simpl in *; try apply Forall_nil.
  - apply lit_bound_sound; assumption.
  - destruct H as [Ha Hb]. apply Forall_app. auto.
  - apply bjoin_sound. destruct H as [Ha | Hb]; [left; apply IHa, Ha | right; apply IHb, Hb].
Qed.

Definition bnd_lits (b : bnd) : list lit :=
  match b with
  | (t, lo, hi) =>
      (match lo with Some l => [LTrue (TBin OLe (TC (VInt l)) t)] | None => [] end)
      ++ match hi with Some h => [LTrue (TBin OLe t (TC (VInt h)))] | None => [] end
  end.

Lemma bnd_lits_sound : forall V b, bnd_holds V b -> Forall (lit_holds V) (bnd_lits b).
Proof.
  intros V [[t lo] hi] [z [Hz [Hl Hh]]]. unfold bnd_lits. apply Forall_app. split.
  - destruct lo as [l|]; [| constructor]. constructor; [| constructor].
    cbn [lit_holds tsem]. rewrite Hz. simpl. unfold lo_ok in Hl. f_equal. f_equal. apply Z.leb_le. exact Hl.
  - destruct hi as [h|]; [| constructor]. constructor; [| constructor].
    cbn [lit_holds tsem]. rewrite Hz. simpl. unfold hi_ok in Hh. f_equal. f_equal. apply Z.leb_le. exact Hh.
Qed.

Definition lit_eqb (a b : lit) : bool :=
  match a, b with
  | LTrue x, LTrue y | LFalse x, LFalse y => tm_eqb x y
  | _, _ => false
  end.

(** The bounds the formulas left to split imply, not yet known. *)
Definition new_bounds (G : aenv) (lits : list lit) (todo : list hf) : list lit :=
  filter (fun l => negb (existsb (lit_eqb l) lits)) (flat_map bnd_lits (flat_map (hull G) todo)).

Lemma new_bounds_sound : forall G V lits todo, vtyped G V -> Forall (hf_holds V) todo ->
  Forall (lit_holds V) (new_bounds G lits todo).
Proof.
  intros G V lits todo HV H. unfold new_bounds. apply Forall_forall. intros l Hl.
  apply filter_In in Hl as [Hl _]. apply in_flat_map in Hl as [b [Hb Hl]].
  apply in_flat_map in Hb as [h [Hh Hb]]. rewrite Forall_forall in H.
  pose proof (hull_sound G V h HV (H h Hh)) as Hs. rewrite Forall_forall in Hs.
  pose proof (bnd_lits_sound V b (Hs b Hb)) as Hl'. rewrite Forall_forall in Hl'. exact (Hl' l Hl).
Qed.

Lemma new_bounds_ext : forall G G' lits todo, (forall a, G a = G' a) ->
  new_bounds G lits todo = new_bounds G' lits todo.
Proof.
  intros G G' lits todo HG.
  assert (Hi : forall t, is_int G t = is_int G' t) by (intros [a| | | | | |]; simpl; try rewrite HG; reflexivity).
  assert (Ht : forall t pos, tm_bound G pos t = tm_bound G' pos t).
  { induction t as [| | | o a IHa b IHb | | | ]; intros pos; cbn [tm_bound]; try reflexivity.
    destruct o; rewrite ?IHa, ?IHb; try reflexivity.
    all: unfold cmp_bound, diff_bound; rewrite ?Hi; reflexivity. }
  assert (Hh : forall h, hull G h = hull G' h).
  { induction h as [| | l | a IHa b IHb | a IHa b IHb]; simpl; try rewrite IHa, IHb; try reflexivity.
    destruct l; simpl; apply Ht. }
  unfold new_bounds. f_equal. f_equal.
  induction todo as [|h todo IH]; simpl; [reflexivity | rewrite Hh, IH; reflexivity].
Qed.

#[local] Arguments new_bounds : simpl never.

(** *** Independent parts

    Before it splits, the search looks at what is left as groups that share
    no atoms: the disjunctions connected (through atoms, also through the
    facts known) to the first one, and the rest. A contradiction of the
    first group does not need the rest, and the other way round, so each is
    searched on its own: the cases of independent groups add up instead of
    multiplying (the properties of facts a proof does not need, say). Each
    search has a part of what is known, which is always sound. *)
Fixpoint hf_atoms (h : hf) : list atom :=
  match h with
  | HL l => lit_atoms l
  | HA a b | HO a b => hf_atoms a ++ hf_atoms b
  | _ => []
  end.

Definition touches_h (xs : list atom) (h : hf) : bool := existsb (fun a => atom_in a xs) (hf_atoms h).

(** The atoms connected to [xs] through the facts and formulas. *)
Fixpoint comp_reach (n : nat) (xs : list atom) (lits : list lit) (hs : list hf) : list atom :=
  match n with
  | O => xs
  | S n' =>
      let more := filter (fun a => negb (atom_in a xs))
                    (flat_map lit_atoms (filter (touches xs) lits) ++ flat_map hf_atoms (filter (touches_h xs) hs)) in
      match more with
      | [] => xs
      | _ => comp_reach n' (xs ++ more) lits hs
      end
  end.

(** The first group (its facts and formulas) and the formulas of the rest,
    when there is a rest. *)
Definition split_comp (lits : list lit) (ps : list hf) : option (list lit * list hf * list hf) :=
  match ps with
  | h0 :: tl =>
      let xs := comp_reach (length lits + length ps) (hf_atoms h0) lits ps in
      match filter (fun h => negb (touches_h xs h)) tl with
      | [] => None
      | rt => Some (filter (touches xs) lits, h0 :: filter (touches_h xs) tl, rt)
      end
  | [] => None
  end.

Lemma split_comp_sub : forall V lits ps cl ct rt, split_comp lits ps = Some (cl, ct, rt) ->
  Forall (lit_holds V) lits -> Forall (hf_holds V) ps ->
  Forall (lit_holds V) cl /\ Forall (hf_holds V) ct /\ Forall (hf_holds V) rt.
Proof.
  intros V lits ps cl ct rt H Hl Hp. unfold split_comp in H.
  destruct ps as [| h0 tl]; [discriminate |].
  destruct (filter _ tl) as [| r rs] eqn:Er; [discriminate |].
  injection H as <- <- <-. inversion Hp as [| ? ? H0 Htl]; subst.
  rewrite Forall_forall in Hl, Htl. split; [| split].
  - apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _]. auto.
  - constructor; [exact H0 |]. apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _]. auto.
  - rewrite <- Er. apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _]. auto.
Qed.

#[local] Arguments split_comp : simpl never.

(** [fuel] bounds the depth of the search (so the recursion is structural)
    and [budget] its total number of steps, shared by both options of every
    split: the result carries what is left of it. Running out of either is
    giving up ([gave_up]), never a proof. *)
Fixpoint refute_go (fuel budget : nat) (G : aenv) (lits : list lit) (todo : list hf)
  : option (list lit) * nat :=
  match fuel, budget with
  | O, _ | _, O => (Some (gave_up :: lits), O)
  | S n, S k =>
      match todo with
      | [] => (if theory_full G lits then None else Some lits, k)
      | HT :: rest => refute_go n k G lits rest
      | HF :: _ => (None, k)
      | HL l :: rest =>
          match expand_any G l with
          | Some h => refute_go n k G lits (h :: rest)
          | None => refute_go n k G (l :: lits) rest
          end
      | HA a b :: rest => refute_go n k G lits (a :: b :: rest)
      | HO a b :: rest =>
          (* a disjunction waits until the plain hypotheses are in: all of them
             go to the front at once (one pass, not one rotation per item) *)
          if existsb (fun x => negb (is_or x)) rest
          then refute_go n k G lits (filter (fun x => negb (is_or x)) rest ++ filter is_or rest ++ [HO a b])
          else if theory G lits then (None, k)
          else
            match new_bounds G lits (HO a b :: rest) with
            | (_ :: _) as bs =>
                (* the bounds the disjunctions imply, before any split *)
                refute_go n k G (bs ++ lits) (HO a b :: rest)
            | [] =>
            let ps := map (prune G lits) (HO a b :: rest) in
            if existsb is_hf ps then (None, k)
            else if existsb (fun x => negb (is_or x)) ps
            then refute_go n k G lits (filter (fun x => negb (is_or x)) ps ++ filter is_or ps)
            else
              match split_comp lits ps with
              | Some (cl, ct, rt) =>
                  (* independent groups: each on its own *)
                  match refute_go n k G cl ct with
                  | (None, k') => (None, k')
                  | (Some w, k') =>
                      match refute_go n k' G lits rt with
                      | (None, k'') => (None, k'')
                      | (Some w2, k'') => (Some (w ++ w2), k'')
                      end
                  end
              | None =>
              match pick_small ps with
              | HO a' b' :: rest' =>
                  match refute_go n k G lits (a' :: rest') with
                  | (None, k') => refute_go n k' G lits (b' :: rest')
                  | (Some w, k') => (Some w, k')
                  end
              | _ => (Some lits, k)
              end
              end
            end
      end
  end.

(** A refutation derivation. The producer may search; the consumer follows only
    the supplied inference steps. In particular it does not explore a failed
    independent component or choose which disjunction to prove first. *)
Inductive refutation : Type :=
| RFTheory | RFFalse
| RFStep (p : refutation)
| RFDelay (p : refutation)
| RFBounds (p : refutation)
| RFPrune (p : refutation)
| RFSort (p : refutation)
| RFLeft (p : refutation)
| RFRight (p : refutation)
| RFSmall (p : refutation)
| RFSplit (a b : refutation)
| RFLia (use_canon : bool) (cert : lia_cert).

Fixpoint refutation_ok (G : aenv) (lits : list lit) (todo : list hf) (p : refutation) : bool :=
  match p with
  | RFTheory => theory_full G lits
  | RFFalse => existsb is_hf todo
  | RFStep q =>
      match todo with
      | HT :: rest => refutation_ok G lits rest q
      | HL l :: rest => match expand_any G l with
          | Some h => refutation_ok G lits (h :: rest) q
          | None => refutation_ok G (l :: lits) rest q end
      | HA a b :: rest => refutation_ok G lits (a :: b :: rest) q
      | _ => false end
  | RFDelay q => match todo with
      | HO a b :: rest => refutation_ok G lits
          (filter (fun x => negb (is_or x)) rest ++ filter is_or rest ++ [HO a b]) q
      | _ => false end
  | RFBounds q => refutation_ok G (new_bounds G lits todo ++ lits) todo q
  | RFPrune q => refutation_ok G lits (map (prune G lits) todo) q
  | RFSort q => refutation_ok G lits
      (filter (fun x => negb (is_or x)) todo ++ filter is_or todo) q
  | RFLeft q => match split_comp lits todo with
      | Some (cl, ct, _) => refutation_ok G cl ct q | None => false end
  | RFRight q => match split_comp lits todo with
      | Some (_, _, rt) => refutation_ok G lits rt q | None => false end
  | RFSmall q => refutation_ok G lits (pick_small todo) q
  | RFSplit a b => match todo with
      | HO x y :: rest => refutation_ok G lits (x :: rest) a && refutation_ok G lits (y :: rest) b
      | _ => false end
  | RFLia use_canon cert =>
      let ls := if use_canon then canon_lits lits else lits in
      let cs := lia_polys G (classes ls) ls in
      lia_cert_ok (fm_vars cs) cs cert
  end.

Theorem refutation_ok_sound : forall p G V lits todo,
  vtyped G V -> refutation_ok G lits todo p = true ->
  Forall (lit_holds V) lits -> Forall (hf_holds V) todo -> False.
Proof.
  induction p as [| |p IH|p IH|p IH|p IH|p IH|p IH|p IH|p IH|a IHa b IHb|uc cert];
    intros G V lits todo HV Hp Hl Ht; cbn [refutation_ok] in Hp.
  - eapply theory_full_sound; eauto.
  - apply existsb_exists in Hp as [x [Hx Hxfalse]].
    rewrite Forall_forall in Ht. specialize (Ht x Hx).
    destruct x; cbn [is_hf] in Hxfalse; try discriminate. exact Ht.
  - destruct todo as [|h rest]; [discriminate|].
    inversion Ht as [|? ? Hh Hr]; subst.
    destruct h as [| |l|x y|x y]; try discriminate.
    + eapply IH; eauto.
    + destruct (expand_any G l) as [h|] eqn:E.
      * eapply IH; eauto. constructor; auto. eapply expand_any_sound; eauto.
      * eapply IH; eauto.
    + cbn [hf_holds] in Hh. destruct Hh. eapply IH; eauto.
  - destruct todo as [|h rest]; [discriminate|].
    inversion Ht as [|? ? Hh Hr]; subst.
    destruct h; try discriminate. eapply IH; [exact HV|exact Hp|exact Hl|].
    rewrite Forall_forall in Hr. apply Forall_app. split;
      [|apply Forall_app; split; [|constructor; auto]];
      apply Forall_forall; intros x Hx; apply filter_In in Hx as [Hx _]; auto.
  - eapply IH; [exact HV|exact Hp| |exact Ht].
    apply Forall_app. split; [eapply new_bounds_sound; eauto|exact Hl].
  - eapply IH; [exact HV|exact Hp|exact Hl|].
    apply Forall_map. eapply Forall_impl; [|exact Ht].
    intros h Hh. eapply prune_sound; eauto.
  - eapply IH; [exact HV|exact Hp|exact Hl|].
    rewrite Forall_forall in Ht. apply Forall_app. split;
      apply Forall_forall; intros x Hx; apply filter_In in Hx as [Hx _]; auto.
  - destruct (split_comp lits todo) as [[[cl ct] rt]|] eqn:E; [|discriminate].
    destruct (split_comp_sub V _ _ _ _ _ E Hl Ht) as [Hcl [Hct Hrt]]. eapply IH; eauto.
  - destruct (split_comp lits todo) as [[[cl ct] rt]|] eqn:E; [|discriminate].
    destruct (split_comp_sub V _ _ _ _ _ E Hl Ht) as [Hcl [Hct Hrt]]. eapply IH; eauto.
  - eapply IH; [exact HV|exact Hp|exact Hl|].
    rewrite Forall_forall in Ht |- *. intros x Hx. apply Ht, pick_small_in, Hx.
  - destruct todo as [|h rest]; [discriminate|].
    inversion Ht as [|? ? Hh Hr]; subst. destruct h; try discriminate.
    apply andb_true_iff in Hp as [Ha Hb]. cbn [hf_holds] in Hh.
    destruct Hh; [eapply IHa|eapply IHb]; eauto.
  - cbv zeta in Hp. destruct uc.
    + eapply lia_cert_ok_sound; [apply lia_polys_ok; [exact HV | apply canon_lits_ok; exact Hl] | exact Hp].
    + eapply lia_cert_ok_sound; [apply lia_polys_ok; [exact HV | exact Hl] | exact Hp].
Qed.

(** Base-32768 wire encoding for [Z] inside [refutation_tokens] (every nat < 32768,
    safe even on 31-bit OCaml/JS/Wasm targets). *)
Fixpoint pos_limbs_go (fuel : nat) (n : Z) : list nat :=
  match fuel with
  | O => []
  | S f =>
      if Z.leb n 0 then []
      else Z.to_nat (Z.modulo n 32768) :: pos_limbs_go f (Z.div n 32768)
  end.

Definition z_tokens (z : Z) (tail : list nat) : list nat :=
  if Z.eqb z 0 then 0 :: tail
  else
    let '(tag, mag) := if Z.ltb 0 z then (1%nat, z) else (2%nat, (- z)%Z) in
    let limbs := pos_limbs_go 32 mag in
    tag :: List.length limbs :: limbs ++ tail.

Fixpoint read_limbs (k : nat) (xs : list nat) (mult acc : Z) : option (Z * list nat) :=
  match k, xs with
  | O, _ => Some (acc, xs)
  | S k', d :: rest =>
      if Nat.ltb d 32768 then
        read_limbs k' rest (mult * 32768)%Z (acc + Z.of_nat d * mult)%Z
      else None
  | S _, [] => None
  end.

Definition read_z (xs : list nat) : option (Z * list nat) :=
  match xs with
  | 0 :: rest => Some (0%Z, rest)
  | 1 :: k :: rest => read_limbs k rest 1%Z 0%Z
  | 2 :: k :: rest => option_map (fun zr => ((- fst zr)%Z, snd zr)) (read_limbs k rest 1%Z 0%Z)
  | _ => None
  end.

Fixpoint ws_tokens_body (ws : list (nat * Z)) (tail : list nat) : list nat :=
  match ws with
  | [] => tail
  | (i, w) :: rest => i :: z_tokens w (ws_tokens_body rest tail)
  end.

Definition ws_tokens (ws : list (nat * Z)) (tail : list nat) : list nat :=
  List.length ws :: ws_tokens_body ws tail.

Fixpoint read_ws_body (k : nat) (xs : list nat) : option (list (nat * Z) * list nat) :=
  match k with
  | O => Some ([], xs)
  | S k' =>
      match xs with
      | i :: rest =>
          match read_z rest with
          | Some (w, rest') =>
              option_map (fun wr => ((i, w) :: fst wr, snd wr)) (read_ws_body k' rest')
          | None => None
          end
      | [] => None
      end
  end.

Definition read_ws (xs : list nat) : option (list (nat * Z) * list nat) :=
  match xs with
  | k :: rest => read_ws_body k rest
  | [] => None
  end.

Fixpoint lia_cert_tokens (c : lia_cert) (tail : list nat) : list nat :=
  match c with
  | LCFarkas ws => 0 :: ws_tokens ws tail
  | LCCut ws d next => 1 :: ws_tokens ws (z_tokens d (lia_cert_tokens next tail))
  | LCSplit vidx bound l r =>
      2 :: vidx :: z_tokens bound (lia_cert_tokens l (lia_cert_tokens r tail))
  end.

Fixpoint read_lia_cert (fuel : nat) (xs : list nat) : option (lia_cert * list nat) :=
  match fuel, xs with
  | S n, 0 :: rest =>
      option_map (fun wr => (LCFarkas (fst wr), snd wr)) (read_ws rest)
  | S n, 1 :: rest =>
      match read_ws rest with
      | Some (ws, rest1) =>
          match read_z rest1 with
          | Some (d, rest2) =>
              option_map (fun nr => (LCCut ws d (fst nr), snd nr)) (read_lia_cert n rest2)
          | None => None
          end
      | None => None
      end
  | S n, 2 :: vidx :: rest =>
      match read_z rest with
      | Some (bound, rest1) =>
          match read_lia_cert n rest1 with
          | Some (l, rest2) =>
              option_map (fun rr => (LCSplit vidx bound l (fst rr), snd rr)) (read_lia_cert n rest2)
          | None => None
          end
      | None => None
      end
  | _, _ => None
  end.

(** Flat, typed wire form. Decoding is fuel-bounded and does not read runtime
    objects. An invalid tree never becomes a successful proof. *)
Fixpoint refutation_tokens (p : refutation) (tail : list nat) : list nat :=
  match p with
  | RFTheory => 0 :: tail | RFFalse => 1 :: tail
  | RFStep q => 2 :: refutation_tokens q tail | RFDelay q => 3 :: refutation_tokens q tail
  | RFBounds q => 4 :: refutation_tokens q tail | RFPrune q => 5 :: refutation_tokens q tail
  | RFSort q => 6 :: refutation_tokens q tail | RFLeft q => 7 :: refutation_tokens q tail
  | RFRight q => 8 :: refutation_tokens q tail | RFSmall q => 9 :: refutation_tokens q tail
  | RFSplit a b => 10 :: refutation_tokens a (refutation_tokens b tail)
  | RFLia uc cert => 11 :: (if uc then 1%nat else 0%nat) :: lia_cert_tokens cert tail
  end.

Fixpoint read_refutation (fuel : nat) (xs : list nat) : option (refutation * list nat) :=
  match fuel, xs with
  | S n, tag :: rest =>
      let unary f := option_map (fun pc => (f (fst pc), snd pc)) (read_refutation n rest) in
      match tag with
      | 0 => Some (RFTheory, rest) | 1 => Some (RFFalse, rest)
      | 2 => unary RFStep | 3 => unary RFDelay | 4 => unary RFBounds | 5 => unary RFPrune
      | 6 => unary RFSort | 7 => unary RFLeft | 8 => unary RFRight | 9 => unary RFSmall
      | 10 => match read_refutation n rest with
          | Some (a, rest') => option_map (fun pc => (RFSplit a (fst pc), snd pc)) (read_refutation n rest')
          | None => None end
      | 11 => match rest with
          | uc :: rest' =>
              match uc with
              | 0 => option_map (fun cr => (RFLia false (fst cr), snd cr)) (read_lia_cert n rest')
              | 1 => option_map (fun cr => (RFLia true (fst cr), snd cr)) (read_lia_cert n rest')
              | _ => None
              end
          | [] => None end
      | _ => None end
  | _, _ => None
  end.

(** Try to produce a verified [RFLia] leaf certificate directly from [lia_oracle]
    when linear arithmetic closes the branch; falls back to [RFTheory] otherwise. *)
Definition try_lia_refutation (G : aenv) (lits : list lit) : option refutation :=
  let check_one uc ls :=
    let cs := lia_polys G (classes ls) ls in
    let vars := fm_vars cs in
    match lia_oracle vars cs with
    | LiaUnsat cert =>
        if lia_cert_ok vars cs cert then
          let rf := RFLia uc cert in
          match read_refutation 4096 (refutation_tokens rf []) with
          | Some (rf', []) => if refutation_ok G lits [] rf' then Some rf' else None
          | _ => None
          end
        else None
    | _ => None
    end in
  match check_one false lits with
  | Some r => Some r
  | None => check_one true (canon_lits lits)
  end.

(** An untrusted producer, following the existing heuristics. Failed branches
    have no proof object and are absent from the final certificate. *)
Fixpoint produce_refutation (fuel budget : nat) (G : aenv) (lits : list lit) (todo : list hf)
  : option refutation * nat :=
  match fuel, budget with
  | O, _ | _, O => (None, O)
  | S n, S k =>
      let wrap f res := (option_map f (fst res), snd res) in
      match todo with
      | [] =>
          (match try_lia_refutation G lits with
           | Some r => Some r
           | None => if theory_full G lits then Some RFTheory else None
           end, k)
      | HT :: rest => wrap RFStep (produce_refutation n k G lits rest)
      | HF :: _ => (Some RFFalse, k)
      | HL l :: rest => wrap RFStep (match expand_any G l with
          | Some h => produce_refutation n k G lits (h :: rest)
          | None => produce_refutation n k G (l :: lits) rest end)
      | HA a b :: rest => wrap RFStep (produce_refutation n k G lits (a :: b :: rest))
      | HO a b :: rest =>
          if existsb (fun x => negb (is_or x)) rest then wrap RFDelay
            (produce_refutation n k G lits
              (filter (fun x => negb (is_or x)) rest ++ filter is_or rest ++ [HO a b]))
          else match try_lia_refutation G lits with
          | Some r => (Some r, k)
          | None =>
              if theory G lits then (Some RFTheory, k)
              else match new_bounds G lits (HO a b :: rest) with
              | (_ :: _) as bs => wrap RFBounds (produce_refutation n k G (bs ++ lits) (HO a b :: rest))
              | [] =>
                  let ps := map (prune G lits) (HO a b :: rest) in
                  if existsb is_hf ps then (Some (RFPrune RFFalse), k)
                  else if existsb (fun x => negb (is_or x)) ps then
                    wrap (fun p => RFPrune (RFSort p))
                      (produce_refutation n k G lits (filter (fun x => negb (is_or x)) ps ++ filter is_or ps))
                  else match split_comp lits ps with
                  | Some (cl, ct, rt) =>
                      match produce_refutation n k G cl ct with
                      | (Some p, k') => (Some (RFPrune (RFLeft p)), k')
                      | (None, k') => wrap (fun p => RFPrune (RFRight p)) (produce_refutation n k' G lits rt)
                      end
                  | None => match pick_small ps with
                      | HO x y :: rs => match produce_refutation n k G lits (x :: rs) with
                          | (None, k') => (None, k')
                          | (Some p, k') => wrap (fun q => RFPrune (RFSmall (RFSplit p q)))
                              (produce_refutation n k' G lits (y :: rs)) end
                      | _ => (None, k) end
                  end
              end
          end
      end
  end.

Inductive refutation_mode := RFSearch | RFRecord | RFCheck (certs : list refutation).

(** Runtime hooks choose evidence, never truth. [refute_sound] below treats
    every mode and every proposed certificate, without trusting these hooks.
    Ordinary compilation uses RFSearch and preserves the original algorithm. *)
Definition refutation_mode_for (_ : list lit) (_ : list hf) : refutation_mode := RFSearch.
Definition record_refutation (_ : list lit) (_ : list hf) (p : refutation) : refutation := p.

Definition refute (fuel : nat) (G : aenv) (lits : list lit) (todo : list hf) : option (list lit) :=
  match refutation_mode_for lits todo with
  | RFSearch => fst (refute_go fuel fuel G lits todo)
  | RFRecord => match fst (produce_refutation fuel fuel G lits todo) with
      | None => Some (gave_up :: lits)
      | Some p => if refutation_ok G lits todo (record_refutation lits todo p)
                  then None else Some (gave_up :: lits) end
  | RFCheck ps => if existsb (refutation_ok G lits todo) ps then None else Some (gave_up :: lits)
  end.

Lemma refute_go_sound : forall fuel budget G V lits todo, vtyped G V ->
  fst (refute_go fuel budget G lits todo) = None ->
  Forall (lit_holds V) lits -> Forall (hf_holds V) todo -> False.
Proof.
  induction fuel as [|n IH]; intros budget G V lits todo HV Hr Hl Ht;
    [cbn [refute_go] in Hr; discriminate |].
  destruct budget as [|k]; [cbn [refute_go] in Hr; discriminate |].
  cbn [refute_go] in Hr.
  destruct todo as [|h rest].
  - destruct (theory_full G lits) eqn:Hth; try discriminate. eapply theory_full_sound; eauto.
  - inversion Ht as [|h' rest' Hh Hrest]; subst.
    destruct h as [| | l | a b | a b]; simpl in Hh.
    + eapply IH; eauto.
    + exact Hh.
    + destruct (expand_any G l) as [h|] eqn:He.
      * eapply IH; eauto. constructor; auto. eapply expand_any_sound; eauto.
      * eapply IH; eauto.
    + destruct Hh. eapply IH; eauto.
    + destruct (existsb (fun x => negb (is_or x)) rest) eqn:Ed.
      * eapply IH; [exact HV | exact Hr | exact Hl |].
        rewrite Forall_forall in Hrest. apply Forall_app. split;
          [| apply Forall_app; split; [| constructor; auto]];
          apply Forall_forall; intros x Hx; apply filter_In in Hx as [Hx _]; auto.
      * destruct (theory G lits) eqn:Eth; [eapply theory_sound; eauto |].
        destruct (new_bounds G lits (HO a b :: rest)) as [| bl bs] eqn:Enb.
        2: { apply (IH k G V ((bl :: bs) ++ lits) (HO a b :: rest) HV Hr); [| exact Ht].
             apply Forall_app. split; [| exact Hl]. rewrite <- Enb. apply new_bounds_sound; [exact HV | exact Ht]. }
        assert (Hps : Forall (hf_holds V) (map (prune G lits) (HO a b :: rest))).
        { apply Forall_map. eapply Forall_impl; [| exact Ht]. intros h H. eapply prune_sound; eauto. }
        destruct (existsb is_hf (map (prune G lits) (HO a b :: rest))) eqn:Ef.
        -- apply existsb_exists in Ef as [x [Hx Hf]]. rewrite Forall_forall in Hps.
           pose proof (Hps x Hx) as Hxh. destruct x; unfold is_hf in Hf; try discriminate. exact Hxh.
        -- destruct (existsb (fun x => negb (is_or x)) (map (prune G lits) (HO a b :: rest))) eqn:Eu.
           ++ eapply IH; [exact HV | exact Hr | exact Hl |].
              rewrite Forall_forall in Hps. apply Forall_app. split;
                apply Forall_forall; intros x Hx; apply filter_In in Hx as [Hx _]; auto.
           ++ destruct (split_comp lits (map (prune G lits) (HO a b :: rest))) as [[[cl ct] rt]|] eqn:Esc.
              { destruct (split_comp_sub V _ _ _ _ _ Esc Hl Hps) as [Hcl [Hct Hrt]].
                destruct (refute_go n k G cl ct) as [[w|] k'] eqn:Ec.
                - apply (IH k' G V lits rt); auto. destruct (refute_go n k' G lits rt) as [[w2|] k''];
                    [discriminate | reflexivity].
                - apply (IH k G V cl ct); auto. rewrite Ec. reflexivity. }
              assert (Hps' : Forall (hf_holds V) (pick_small (map (prune G lits) (HO a b :: rest)))).
              { rewrite Forall_forall in Hps |- *. intros x Hx. apply Hps, pick_small_in, Hx. }
              remember (pick_small (map (prune G lits) (HO a b :: rest))) as ps eqn:Eps.
              destruct ps as [|p rest'']; [discriminate |].
              destruct p as [| | | | a' b']; try discriminate.
              inversion Hps' as [|p' r' Hp Hr'']; subst. simpl in Hp.
              destruct (refute_go n k G lits (a' :: rest'')) as [[w|] k'] eqn:Ha; [discriminate |].
              destruct Hp as [Hp | Hp].
              ** apply (IH k G V lits (a' :: rest'')); auto. rewrite Ha. reflexivity.
              ** apply (IH k' G V lits (b' :: rest'')); auto.
Qed.

Theorem refute_sound : forall fuel G V lits todo, vtyped G V ->
  refute fuel G lits todo = None ->
  Forall (lit_holds V) lits -> Forall (hf_holds V) todo -> False.
Proof.
  intros fuel G V lits todo HV Hr Hl Ht. unfold refute in Hr.
  destruct (refutation_mode_for lits todo).
  - eapply refute_go_sound; eauto.
  - destruct (fst (produce_refutation fuel fuel G lits todo)) as [p|]; [|discriminate].
    destruct (refutation_ok G lits todo (record_refutation lits todo p)) eqn:E; [|discriminate].
    eapply refutation_ok_sound; eauto.
  - destruct (existsb (refutation_ok G lits todo) certs) eqn:E; [|discriminate].
    apply existsb_exists in E as [p [Hp Hcheck]]. eapply refutation_ok_sound; eauto.
Qed.

(** ** Proving a property for one rule *)

(** The positive literals of a body: the facts a rule reads, numbered from 0. *)
Fixpoint insts (ls : list literal) : list (rel * list pat) :=
  match ls with
  | [] => []
  | LPos r ps :: ls' => (r, ps) :: insts ls'
  | _ :: ls' => insts ls'
  end.

Definition rule_map : tmap := fun x => Some (TA (AV x)).

(** Column [i] of the [j]-th fact against its pattern. *)
Fixpoint pat_eqs (j i : nat) (ps : list pat) : list hf :=
  match ps with
  | [] => []
  | PVar x :: ps' => HL (LTrue (TBin OEq (TA (AV x)) (TA (AF j i)))) :: pat_eqs j (S i) ps'
  | PConst c :: ps' => HL (LTrue (TBin OEq (TC c) (TA (AF j i)))) :: pat_eqs j (S i) ps'
  | PWild :: ps' => pat_eqs j (S i) ps'
  end.

(** The names of a property's columns, as the columns of a fact. *)
Definition col_map (mk : nat -> atom) (xs : list string) : tmap :=
  fun x => lookup (combine xs (map (fun i => TA (mk i)) (seq 0 (length xs)))) x.

(** A property of a fact the rule reads, as something known. Facts it
    requires are forgotten (the checker only uses conditions). *)
Fixpoint pf_hyp (m : tmap) (f : pf) : hf :=
  match f with
  | PfGuard e => guard_hf m e
  | PfAtom _ _ => HT
  | PfAnd a b => HA (pf_hyp m a) (pf_hyp m b)
  | PfOr a b => HO (pf_hyp m a) (pf_hyp m b)
  end.

Definition props_of (I : props) (r : rel) : list prop :=
  map snd (filter (fun p => String.eqb (fst p) r) I).

Lemma props_of_In : forall I r pr, In pr (props_of I r) <-> In (r, pr) I.
Proof.
  unfold props_of. intros I r pr. rewrite in_map_iff. split.
  - intros [[r' pr'] [Hs Hin]]. simpl in Hs. subst pr'. apply filter_In in Hin as [Hin Hr].
    simpl in Hr. apply String.eqb_eq in Hr. subst. exact Hin.
  - intros Hin. exists (r, pr). split; auto. apply filter_In. simpl. rewrite String.eqb_refl. auto.
Qed.

Definition inst_hyps (I : props) (j : nat) (r : rel) (ps : list pat) : list hf :=
  pat_eqs j 0 ps ++ map (fun pr => pf_hyp (col_map (AF j) (pvars pr)) (pbody pr)) (props_of I r).

(** Finite constant lists in [LIn x e]: extract the element constants (up to
    [fuel] elements) so [x in [0, 1, ..., 6]] gives [x == 0 || ... || x == 6],
    from which [new_bounds] also extracts [0 <= x <= 6] without splitting. *)
Fixpoint const_list (fuel : nat) (e : expr) : option (list value) :=
  match fuel with
  | O => None
  | S f =>
      match e with
      | ENil _ => Some []
      | EConst VNil _ => Some []
      | ECons (EConst v _) rest => option_map (cons v) (const_list f rest)
      | EConst (VCons h t) ty => option_map (cons h) (const_list f (EConst t ty))
      | _ => None
      end
  end.

Fixpoint hor_hf (ls : list lit) (last : hf) : hf :=
  match ls with [] => last | l :: ls' => HO (HL l) (hor_hf ls' last) end.

Lemma const_list_sound : forall fuel e vs s,
  const_list fuel e = Some vs ->
  forall L, eval s e = Some L -> elems L = vs.
Proof.
  induction fuel as [|f IH]; intros e vs s Hc L He; [discriminate |].
  destruct e; simpl in Hc; try discriminate.
  - destruct v; try discriminate; simpl in He; injection He as <-.
    + injection Hc as <-. reflexivity.
    + destruct (const_list f (EConst v2 t)) as [vs'|] eqn:E; [| discriminate].
      injection Hc as <-. simpl. f_equal. apply (IH _ _ s E v2 eq_refl).
  - injection Hc as <-. simpl in He. injection He as <-. reflexivity.
  - destruct e1; try discriminate.
    destruct (const_list f e2) as [vs'|] eqn:E; [| discriminate].
    injection Hc as <-. simpl in He.
    destruct (eval s e2) as [L2|] eqn:He2; [| discriminate].
    injection He as <-. simpl. f_equal. exact (IH _ _ s E L2 He2).
Qed.

Lemma hor_hf_holds : forall V ls last,
  (Exists (lit_holds V) ls \/ hf_holds V last) -> hf_holds V (hor_hf ls last).
Proof.
  intros V ls. induction ls as [|l ls IH]; intros last H; simpl.
  - destruct H as [H | H]; [inversion H | exact H].
  - destruct H as [H | H]; [inversion H; subst; [left; assumption | right; apply IH; auto] |].
    right. apply IH. auto.
Qed.

Definition in_const_hyps (mkv : string -> atom) (x : string) (e : expr) : list hf :=
  match const_list 32 e with
  | Some vs => [hor_hf (map (fun v => LTrue (TBin OEq (TA (mkv x)) (TC v))) vs) HF]
  | None => []
  end.

Lemma in_const_hyps_hold : forall mkv V P s x e,
  (forall y v, lookup s y = Some v -> V (mkv y) = v) ->
  holds P s (LIn x e) ->
  Forall (hf_holds V) (in_const_hyps mkv x e).
Proof.
  intros mkv V P s x e Hs [L [v [He [Hv Hx]]]].
  unfold in_const_hyps. destruct (const_list 32 e) as [vs|] eqn:Hc; [| constructor].
  constructor; [| constructor].
  apply hor_hf_holds. left.
  rewrite (const_list_sound 32 e vs s Hc L He) in Hv.
  apply Exists_exists. exists (LTrue (TBin OEq (TA (mkv x)) (TC v))). split.
  - apply in_map_iff. exists v. auto.
  - simpl. rewrite (Hs x v Hx). simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** [enumerate(l)] shape: every pair [(k, elem)] it produces has [0 <= k]. *)
Fixpoint var_in_expr (x : string) (e : expr) : bool :=
  match e with
  | EVar y => String.eqb x y
  | EConst _ _ | ENil _ => false
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => var_in_expr x a
  | EBin _ a b | EPair a b | ECons a b => var_in_expr x a || var_in_expr x b
  | EIf c a b => var_in_expr x c || var_in_expr x a || var_in_expr x b
  | ELet y a b => var_in_expr x a || (negb (String.eqb x y) && var_in_expr x b)
  | ECase a y l z r =>
      var_in_expr x a || (negb (String.eqb x y) && var_in_expr x l)
      || (negb (String.eqb x z) && var_in_expr x r)
  | EFold l i y acc b =>
      var_in_expr x l || var_in_expr x i
      || (negb (String.eqb x y) && negb (String.eqb x acc) && var_in_expr x b)
  end.

Lemma eval_ext_env : forall u E1 E2,
  (forall y, lookup E1 y = lookup E2 y) -> eval E1 u = eval E2 u.
Proof.
  induction u; intros E1 E2 Heq; cbn [eval]; try reflexivity.
  - apply Heq.
  - rewrite (IHu E1 E2 Heq). reflexivity.
  - rewrite (IHu1 E1 E2 Heq), (IHu2 E1 E2 Heq). reflexivity.
  - rewrite (IHu1 E1 E2 Heq), (IHu2 E1 E2 Heq). reflexivity.
  - rewrite (IHu E1 E2 Heq). reflexivity.
  - rewrite (IHu E1 E2 Heq). reflexivity.
  - rewrite (IHu E1 E2 Heq). reflexivity.
  - rewrite (IHu E1 E2 Heq). reflexivity.
  - rewrite (IHu1 E1 E2 Heq). destruct (eval E2 u1) as [w|]; [| reflexivity].
    destruct w; try reflexivity.
    + apply IHu2. intros y0. cbn [lookup]. destruct (String.eqb y0 x); [reflexivity | apply Heq].
    + apply IHu3. intros y0. cbn [lookup]. destruct (String.eqb y0 y); [reflexivity | apply Heq].
  - rewrite (IHu1 E1 E2 Heq). destruct (eval E2 u1) as [w|]; [| reflexivity].
    destruct w; try reflexivity. destruct b; [apply IHu2 | apply IHu3]; exact Heq.
  - rewrite (IHu1 E1 E2 Heq). destruct (eval E2 u1) as [w|]; [| reflexivity].
    apply IHu2. intros y0. cbn [lookup]. destruct (String.eqb y0 x); [reflexivity | apply Heq].
  - rewrite (IHu1 E1 E2 Heq), (IHu2 E1 E2 Heq). reflexivity.
  - rewrite (IHu1 E1 E2 Heq), (IHu2 E1 E2 Heq).
    destruct (eval E2 u1) as [vl|]; [| reflexivity].
    destruct (eval E2 u2) as [vi|]; [| reflexivity].
    induction vl; try reflexivity.
    rewrite IHvl2. match goal with |- match ?x with _ => _ end = _ => destruct x as [va|]; [| reflexivity] end.
    apply IHu3. intros y0. cbn [lookup].
    destruct (String.eqb y0 x); [reflexivity |].
    destruct (String.eqb y0 acc); [reflexivity | apply Heq].
Qed.

Lemma eval_shadow_unused : forall e x v s,
  var_in_expr x e = false -> eval ((x, v) :: s) e = eval s e.
Proof.
  induction e; intros x0 v0 s H; cbn [var_in_expr] in H; cbn [eval]; try reflexivity.
  - cbn [lookup]. rewrite String.eqb_sym in H. rewrite H. reflexivity.
  - rewrite (IHe x0 v0 s H). reflexivity.
  - apply orb_false_iff in H as [H1 H2]. rewrite (IHe1 x0 v0 s H1), (IHe2 x0 v0 s H2). reflexivity.
  - apply orb_false_iff in H as [H1 H2]. rewrite (IHe1 x0 v0 s H1), (IHe2 x0 v0 s H2). reflexivity.
  - rewrite (IHe x0 v0 s H). reflexivity.
  - rewrite (IHe x0 v0 s H). reflexivity.
  - rewrite (IHe x0 v0 s H). reflexivity.
  - rewrite (IHe x0 v0 s H). reflexivity.
  - apply orb_false_iff in H as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    rewrite (IHe1 x0 v0 s H1). destruct (eval s e1) as [ve|]; [| reflexivity].
    destruct ve; try reflexivity.
    + destruct (String.eqb x0 x) eqn:Ex.
      * apply eval_ext_env. intros y0. cbn [lookup].
        apply String.eqb_eq in Ex. subst x. destruct (String.eqb y0 x0); reflexivity.
      * cbn [negb andb] in H2.
        rewrite (eval_ext_env e2 ((x, ve) :: (x0, v0) :: s) ((x0, v0) :: (x, ve) :: s)).
        -- exact (IHe2 x0 v0 ((x, ve) :: s) H2).
        -- intros y0. cbn [lookup].
           destruct (String.eqb y0 x) eqn:Ey1; destruct (String.eqb y0 x0) eqn:Ey2; try reflexivity.
           apply String.eqb_eq in Ey1, Ey2. subst. rewrite String.eqb_refl in Ex. discriminate.
    + destruct (String.eqb x0 y) eqn:Ey.
      * apply eval_ext_env. intros y0. cbn [lookup].
        apply String.eqb_eq in Ey. subst y. destruct (String.eqb y0 x0); reflexivity.
      * cbn [negb andb] in H3.
        rewrite (eval_ext_env e3 ((y, ve) :: (x0, v0) :: s) ((x0, v0) :: (y, ve) :: s)).
        -- exact (IHe3 x0 v0 ((y, ve) :: s) H3).
        -- intros y0. cbn [lookup].
           destruct (String.eqb y0 y) eqn:Ey1; destruct (String.eqb y0 x0) eqn:Ey2; try reflexivity.
           apply String.eqb_eq in Ey1, Ey2. subst. rewrite String.eqb_refl in Ey. discriminate.
  - apply orb_false_iff in H as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    rewrite (IHe1 x0 v0 s H1). destruct (eval s e1) as [vc|]; [| reflexivity].
    destruct vc; try reflexivity. destruct b; [exact (IHe2 x0 v0 s H2) | exact (IHe3 x0 v0 s H3)].
  - apply orb_false_iff in H as [H1 H2].
    rewrite (IHe1 x0 v0 s H1). destruct (eval s e1) as [va|]; [| reflexivity].
    destruct (String.eqb x0 x) eqn:Ex.
    + apply eval_ext_env. intros y0. cbn [lookup].
      apply String.eqb_eq in Ex. subst x. destruct (String.eqb y0 x0); reflexivity.
    + cbn [negb andb] in H2.
      rewrite (eval_ext_env e2 ((x, va) :: (x0, v0) :: s) ((x0, v0) :: (x, va) :: s)).
      * exact (IHe2 x0 v0 ((x, va) :: s) H2).
      * intros y0. cbn [lookup].
        destruct (String.eqb y0 x) eqn:Ey1; destruct (String.eqb y0 x0) eqn:Ey2; try reflexivity.
        apply String.eqb_eq in Ey1, Ey2. subst. rewrite String.eqb_refl in Ex. discriminate.
  - apply orb_false_iff in H as [H1 H2]. rewrite (IHe1 x0 v0 s H1), (IHe2 x0 v0 s H2). reflexivity.
  - apply orb_false_iff in H as [H12 H3]. apply orb_false_iff in H12 as [H1 H2].
    rewrite (IHe1 x0 v0 s H1), (IHe2 x0 v0 s H2).
    destruct (eval s e1) as [vl|]; [| reflexivity].
    destruct (eval s e2) as [vi|]; [| reflexivity].
    induction vl; try reflexivity.
    rewrite IHvl2. match goal with |- match ?x with _ => _ end = _ => destruct x as [va|]; [| reflexivity] end.
    destruct (String.eqb x0 x) eqn:Ex.
    + apply eval_ext_env. intros y0. cbn [lookup].
      apply String.eqb_eq in Ex. subst x. destruct (String.eqb y0 x0); reflexivity.
    + destruct (String.eqb x0 acc) eqn:Eacc.
      * apply eval_ext_env. intros y0. cbn [lookup].
        apply String.eqb_eq in Eacc. subst acc. destruct (String.eqb y0 x); [reflexivity |];
          destruct (String.eqb y0 x0); reflexivity.
      * cbn [negb andb] in H3.
        rewrite (eval_ext_env e3 ((x, vl1) :: (acc, va) :: (x0, v0) :: s) ((x0, v0) :: (x, vl1) :: (acc, va) :: s)).
        -- exact (IHe3 x0 v0 ((x, vl1) :: (acc, va) :: s) H3).
        -- intros y0. cbn [lookup].
           destruct (String.eqb y0 x) eqn:Ey1; destruct (String.eqb y0 acc) eqn:Ey2; destruct (String.eqb y0 x0) eqn:Ey3;
             try reflexivity; apply String.eqb_eq in Ey3; subst;
             try (apply String.eqb_eq in Ey1; subst; rewrite String.eqb_refl in Ex; discriminate);
             try (apply String.eqb_eq in Ey2; subst; rewrite String.eqb_refl in Eacc; discriminate).
Qed.

Definition enum_pairs_step (x a : string) : expr :=
  EPair (EBin OSub (EFst (EVar a)) (EConst (VInt 1) TInt))
        (ECons (EPair (EFst (EVar a)) (EVar x)) (ESnd (EVar a))).

Definition enum_nonneg_shape (e : expr) : bool :=
  match e with
  | ELet n (EFold l1 (EConst (VInt 0) TInt) x1 a1 (EBin OAdd (EVar a1') (EConst (VInt 1) TInt)))
         (ESnd (EFold l2 (EPair (EBin OSub (EVar n') (EConst (VInt 1) TInt)) (ENil _)) x2 a2 step)) =>
      String.eqb n n' && String.eqb a1 a1' && negb (String.eqb x1 a1) && negb (String.eqb x2 a2) &&
      negb (var_in_expr n l1) &&
      (if pexpr_eq_dec l1 l2 then true else false) &&
      (if pexpr_eq_dec step (enum_pairs_step x2 a2) then true else false)
  | _ => false
  end.

Lemma enum_count_fold_val : forall vl s x a,
  String.eqb x a = false ->
  (fix go (v : value) : option value :=
     match v with
     | VNil => Some (VInt 0)
     | VCons h t =>
         match go t with
         | Some va => eval ((x, h) :: (a, va) :: s) (EBin OAdd (EVar a) (EConst (VInt 1) TInt))
         | None => None
         end
     | _ => None
     end) vl = Some (VInt (Z.of_nat (length (elems vl)))) \/
  (fix go (v : value) : option value :=
     match v with
     | VNil => Some (VInt 0)
     | VCons h t =>
         match go t with
         | Some va => eval ((x, h) :: (a, va) :: s) (EBin OAdd (EVar a) (EConst (VInt 1) TInt))
         | None => None
         end
     | _ => None
     end) vl = None.
Proof.
  intros vl s x a Hxa.
  assert (Hax : String.eqb a x = false) by (rewrite String.eqb_sym; exact Hxa).
  induction vl; try (right; reflexivity).
  - left. reflexivity.
  - destruct IHvl2 as [H | H]; rewrite H; [| right; reflexivity].
    left. cbn [eval lookup]. rewrite Hax, String.eqb_refl.
    cbn [eval_binop elems length]. f_equal. f_equal. lia.
Qed.

Lemma enum_pairs_fold_nonneg : forall vl s x a k,
  String.eqb x a = false ->
  forall w,
  (fix go (v : value) : option value :=
     match v with
     | VNil => Some (VPair (VInt k) VNil)
     | VCons h t =>
         match go t with
         | Some va => eval ((x, h) :: (a, va) :: s) (enum_pairs_step x a)
         | None => None
         end
     | _ => None
     end) vl = Some w ->
  exists L, w = VPair (VInt (k - Z.of_nat (length (elems vl)))) L /\
    forall u, In u (elems L) -> exists idx el, u = VPair (VInt idx) el /\ (k - Z.of_nat (length (elems vl)) < idx)%Z.
Proof.
  intros vl s x a k Hxa.
  assert (Hax : String.eqb a x = false) by (rewrite String.eqb_sym; exact Hxa).
  induction vl; intros w Hw; try discriminate.
  - injection Hw as <-. exists VNil. cbn [elems length]. split; [f_equal; f_equal; lia | intros u []].
  - destruct ((fix go (v : value) : option value := _) vl2) as [va|] eqn:E; [| discriminate].
    destruct (IHvl2 va eq_refl) as [L [-> HL]].
    unfold enum_pairs_step in Hw. cbn [eval lookup] in Hw.
    rewrite Hax, String.eqb_refl, String.eqb_refl in Hw.
    cbn [eval_binop] in Hw. injection Hw as <-.
    exists (VCons (VPair (VInt (k - Z.of_nat (length (elems vl2)))) vl1) L).
    cbn [elems length]. split.
    + f_equal. f_equal. lia.
    + intros u [<- | Hu].
      * eexists _, _. split; [reflexivity | lia].
      * destruct (HL u Hu) as [idx [el [-> Hidx]]]. eexists _, _. split; [reflexivity | lia].
Qed.

Lemma enum_count_eval : forall s l1 x1 a1 vl,
  String.eqb x1 a1 = false -> eval s l1 = Some vl ->
  eval s (EFold l1 (EConst (VInt 0) TInt) x1 a1 (EBin OAdd (EVar a1) (EConst (VInt 1) TInt))) =
    Some (VInt (Z.of_nat (length (elems vl)))) \/
  eval s (EFold l1 (EConst (VInt 0) TInt) x1 a1 (EBin OAdd (EVar a1) (EConst (VInt 1) TInt))) = None.
Proof.
  intros s l1 x1 a1 vl Hxa Hvl.
  change (match eval s l1, eval s (EConst (VInt 0) TInt) with
          | Some vl0, Some vi =>
              (fix go (v : value) : option value :=
                 match v with
                 | VNil => Some vi
                 | VCons h t =>
                     match go t with
                     | Some va => eval ((x1, h) :: (a1, va) :: s) (EBin OAdd (EVar a1) (EConst (VInt 1) TInt))
                     | None => None
                     end
                 | _ => None
                 end) vl0
          | _, _ => None
          end = Some (VInt (Z.of_nat (length (elems vl)))) \/
          match eval s l1, eval s (EConst (VInt 0) TInt) with
          | Some vl0, Some vi =>
              (fix go (v : value) : option value :=
                 match v with
                 | VNil => Some vi
                 | VCons h t =>
                     match go t with
                     | Some va => eval ((x1, h) :: (a1, va) :: s) (EBin OAdd (EVar a1) (EConst (VInt 1) TInt))
                     | None => None
                     end
                 | _ => None
                 end) vl0
          | _, _ => None
          end = None).
  rewrite Hvl. cbn [eval]. apply enum_count_fold_val. exact Hxa.
Qed.

Lemma enum_pairs_eval : forall s l1 i2 x2 a2 k vl w,
  String.eqb x2 a2 = false -> eval s l1 = Some vl -> eval s i2 = Some (VPair (VInt k) VNil) ->
  eval s (EFold l1 i2 x2 a2 (enum_pairs_step x2 a2)) = Some w ->
  exists L, w = VPair (VInt (k - Z.of_nat (length (elems vl)))) L /\
    forall u, In u (elems L) -> exists idx el, u = VPair (VInt idx) el /\ (k - Z.of_nat (length (elems vl)) < idx)%Z.
Proof.
  intros s l1 i2 x2 a2 k vl w Hxa Hvl Hi2 Hw.
  change (match eval s l1, eval s i2 with
          | Some vl0, Some vi =>
              (fix go (v : value) : option value :=
                 match v with
                 | VNil => Some vi
                 | VCons h t =>
                     match go t with
                     | Some va => eval ((x2, h) :: (a2, va) :: s) (enum_pairs_step x2 a2)
                     | None => None
                     end
                 | _ => None
                 end) vl0
          | _, _ => None
          end = Some w) in Hw.
  rewrite Hvl, Hi2 in Hw. exact (enum_pairs_fold_nonneg vl s x2 a2 k Hxa w Hw).
Qed.

Lemma enum_nonneg_shape_sound : forall e s L,
  enum_nonneg_shape e = true -> eval s e = Some L ->
  forall u, In u (elems L) -> exists idx el, u = VPair (VInt idx) el /\ (0 <= idx)%Z.
Proof.
  intros e s L Hsh He u Hu.
  destruct e as [| | | | | | | | | | | n e1 e2 | | |]; try discriminate.
  destruct e1 as [| | | | | | | | | | | | | | l1 i1 x1 a1 b1]; try discriminate.
  destruct i1; try discriminate. destruct v; try discriminate.
  destruct z; try discriminate. destruct t; try discriminate.
  destruct b1; try discriminate. destruct o; try discriminate.
  destruct b1_1 as [a1' | | | | | | | | | | | | | |]; try discriminate.
  destruct b1_2; try discriminate.
  destruct v; try discriminate. destruct z; try discriminate. destruct p; try discriminate.
  destruct t; try discriminate.
  destruct e2 as [| | | | | | e2' | | | | | | | |]; try discriminate.
  destruct e2' as [| | | | | | | | | | | | | | l2 i2 x2 a2 step]; try discriminate.
  destruct i2; try discriminate. destruct i2_1; try discriminate.
  destruct o; try discriminate.
  destruct i2_1_1 as [n' | | | | | | | | | | | | | |]; try discriminate.
  destruct i2_1_2; try discriminate. destruct v; try discriminate.
  destruct z; try discriminate. destruct p; try discriminate. destruct t; try discriminate.
  destruct i2_2; try discriminate.
  cbn [enum_nonneg_shape] in Hsh.
  repeat (apply andb_true_iff in Hsh as [Hsh ?]).
  apply String.eqb_eq in Hsh. subst n'.
  apply String.eqb_eq in H4. subst a1'.
  apply negb_true_iff in H3, H2, H1.
  destruct (pexpr_eq_dec l1 l2) as [<- | _]; [| discriminate].
  destruct (pexpr_eq_dec step (enum_pairs_step x2 a2)) as [-> | _]; [| discriminate].
  set (cnt_e := EFold l1 (EConst (VInt 0) TInt) x1 a1 (EBin OAdd (EVar a1) (EConst (VInt 1) TInt))) in *.
  set (i2_e := EPair (EBin OSub (EVar n) (EConst (VInt 1) TInt)) (ENil t)) in *.
  set (prs_e := EFold l1 i2_e x2 a2 (enum_pairs_step x2 a2)) in *.
  change (match eval s cnt_e with
          | Some v0 => match eval ((n, v0) :: s) prs_e with
                       | Some (VPair _ b) => Some b
                       | _ => None
                       end
          | None => None
          end = Some L) in He.
  destruct (eval s l1) as [vl|] eqn:Hvl.
  - destruct (enum_count_eval s l1 x1 a1 vl H3 Hvl) as [Hcnt | Hcnt]; fold cnt_e in Hcnt; rewrite Hcnt in He; [| discriminate].
    assert (Hvl' : eval ((n, VInt (Z.of_nat (length (elems vl)))) :: s) l1 = Some vl).
    { rewrite (eval_shadow_unused l1 n (VInt (Z.of_nat (length (elems vl)))) s H1). exact Hvl. }
    assert (Hi2 : eval ((n, VInt (Z.of_nat (length (elems vl)))) :: s) i2_e =
                  Some (VPair (VInt (Z.of_nat (length (elems vl)) - 1)%Z) VNil)).
    { unfold i2_e. cbn [eval lookup]. rewrite String.eqb_refl. reflexivity. }
    destruct (eval ((n, VInt (Z.of_nat (length (elems vl)))) :: s) prs_e) as [w|] eqn:Hw; [| discriminate].
    unfold prs_e in Hw.
    destruct (enum_pairs_eval _ l1 i2_e x2 a2 (Z.of_nat (length (elems vl)) - 1)%Z vl w H2 Hvl' Hi2 Hw)
      as [L' [-> HL']].
    injection He as <-.
    destruct (HL' u Hu) as [idx [el [-> Hidx]]].
    eexists _, _. split; [reflexivity | lia].
  - assert (Hcnt : eval s cnt_e = None).
    { unfold cnt_e. cbn [eval]. rewrite Hvl. reflexivity. }
    rewrite Hcnt in He. discriminate.
Qed.

(** For [el in enumerate(l)] followed by [k = el.0], emit [0 <= k]. *)
Fixpoint enum_pos_hyps (mkv : string -> atom) (el : string) (ls : list literal) : list hf :=
  match ls with
  | [] => []
  | LBind k (EFst (EVar y)) :: ls' =>
      if String.eqb y el then HL (LTrue (TBin OLe (TC (VInt 0)) (TA (mkv k)))) :: enum_pos_hyps mkv el ls'
      else enum_pos_hyps mkv el ls'
  | _ :: ls' => enum_pos_hyps mkv el ls'
  end.

Lemma enum_pos_hyps_hold : forall mkv V P s el e ls,
  (forall y v, lookup s y = Some v -> V (mkv y) = v) ->
  enum_nonneg_shape e = true ->
  holds P s (LIn el e) ->
  Forall (holds P s) ls ->
  Forall (hf_holds V) (enum_pos_hyps mkv el ls).
Proof.
  intros mkv V P s el e ls Hs Hsh [L [v [He [Hv Hel]]]] Hls.
  destruct (enum_nonneg_shape_sound e s L Hsh He v Hv) as [idx [elem [-> Hidx]]].
  induction Hls as [|l ls' Hl Hrest IH]; simpl; [constructor |].
  destruct l; try exact IH.
  destruct e0; try exact IH. destruct e0; try exact IH.
  destruct (String.eqb x0 el) eqn:Ey; [| exact IH].
  apply String.eqb_eq in Ey. subst x0.
  constructor; [| exact IH].
  destruct Hl as [vk [Hek Hxk]]. cbn [eval] in Hek. rewrite Hel in Hek.
  injection Hek as <-.
  cbn [hf_holds lit_holds tsem]. rewrite (Hs x (VInt idx) Hxk).
  cbn [eval_binop]. f_equal. f_equal. apply Z.leb_le. exact Hidx.
Qed.

(** Everything the body says: patterns, the properties of the facts read,
    bindings, conditions, and finite [LIn] / [enumerate] bounds. *)
Fixpoint body_hyps (I : props) (j : nat) (ls : list literal) : list hf :=
  match ls with
  | [] => []
  | LPos r ps :: ls' => inst_hyps I j r ps ++ body_hyps I (S j) ls'
  | LNeg _ _ :: ls' => body_hyps I j ls'
  | LBind x e :: ls' =>
      match tr rule_map e with
      | Some t => HL (LTrue (TBin OEq (TA (AV x)) t)) :: body_hyps I j ls'
      | None => body_hyps I j ls'
      end
  | LGuard e :: ls' => guard_hf rule_map e :: body_hyps I j ls'
  | LIn x e :: ls' =>
      in_const_hyps AV x e
      ++ (if enum_nonneg_shape e then enum_pos_hyps AV x ls' else [])
      ++ body_hyps I j ls'
  end.

(** Column [i] of the head is the value of the [i]-th head expression. *)
Fixpoint head_eqs (i : nat) (es : list expr) : list hf :=
  match es with
  | [] => []
  | e :: es' =>
      match tr rule_map e with
      | Some t => HL (LTrue (TBin OEq (TA (AH i)) t)) :: head_eqs (S i) es'
      | None => head_eqs (S i) es'
      end
  end.

(** *** Goals *)

Inductive gf : Type :=
| GT
| GF
| GL (t : tm)
| GA (a b : gf)
| GO (a b : gf).

Fixpoint gf_holds (V : valuation) (g : gf) : Prop :=
  match g with
  | GT => True
  | GF => False
  | GL t => tsem V t = Some (VBool true)
  | GA a b => gf_holds V a /\ gf_holds V b
  | GO a b => gf_holds V a \/ gf_holds V b
  end.

(** Every condition in the goal has a boolean value. *)
Fixpoint gf_def (V : valuation) (g : gf) : Prop :=
  match g with
  | GL t => exists b, tsem V t = Some (VBool b)
  | GA a b | GO a b => gf_def V a /\ gf_def V b
  | _ => True
  end.

Fixpoint neg_goal (g : gf) : hf :=
  match g with
  | GT => HF
  | GF => HT
  | GL t => HL (LFalse t)
  | GA a b => HO (neg_goal a) (neg_goal b)
  | GO a b => HA (neg_goal a) (neg_goal b)
  end.

Lemma gf_dec : forall V g, gf_def V g -> gf_holds V g \/ hf_holds V (neg_goal g).
Proof.
  intros V g. induction g as [| | t | a IHa b IHb | a IHa b IHb]; simpl; intros Hd; auto.
  - destruct Hd as [[|] Ht]; auto.
  - destruct Hd as [Ha Hb]. destruct (IHa Ha), (IHb Hb); tauto.
  - destruct Hd as [Ha Hb]. destruct (IHa Ha), (IHb Hb); tauto.
Qed.

(** A required fact is witnessed by a fact the body reads, matched column by
    column. *)
Fixpoint wit_eqs (m : tmap) (j i : nat) (ps : list pat) : gf :=
  match ps with
  | [] => GT
  | PWild :: ps' => wit_eqs m j (S i) ps'
  | PConst c :: ps' => GA (GL (TBin OEq (TC c) (TA (AF j i)))) (wit_eqs m j (S i) ps')
  | PVar x :: ps' =>
      match m x with
      | Some t => GA (GL (TBin OEq t (TA (AF j i)))) (wit_eqs m j (S i) ps')
      | None => GF
      end
  end.

Fixpoint wit (m : tmap) (r : rel) (ps : list pat) (j : nat) (is : list (rel * list pat)) : gf :=
  match is with
  | [] => GF
  | (r', ps') :: is' =>
      let rest := wit m r ps (S j) is' in
      if String.eqb r r' && Nat.eqb (length ps) (length ps') then GO (wit_eqs m j 0 ps) rest
      else rest
  end.

Fixpoint pf_goal (m : tmap) (is : list (rel * list pat)) (f : pf) : gf :=
  match f with
  | PfGuard e => match tr m e with Some t => GL t | None => GF end
  | PfAtom r ps => wit m r ps 0 is
  | PfAnd a b => GA (pf_goal m is a) (pf_goal m is b)
  | PfOr a b => GO (pf_goal m is a) (pf_goal m is b)
  end.

(** Types of the atoms of a rule. *)
Definition rule_aenv (D : list reldecl) (G : ctx) (is : list (rel * list pat)) (h : rel) : aenv :=
  fun a =>
    match a with
    | AV x => lookup G x
    | AF j i =>
        match nth_error is j with
        | Some (r, _) => match cols D r with Some ts => nth_error ts i | None => None end
        | None => None
        end
    | AH i => match cols D h with Some ts => nth_error ts i | None => None end
    | AW _ | AE _ => None
    end.

(** The step budget. Every soundness theorem holds for any budget; the
    extracted compiler reads it from [Ol_budget] so it can be changed with
    [--check-budget]. *)
Definition refute_fuel : nat := 100000.
#[global] Opaque refute_fuel.

(** [None]: the rule keeps the property. Otherwise a case that could not be
    ruled out. *)
Definition prove_prop (D : list reldecl) (I : props) (r : rule) (G : ctx) (pr : prop)
  : option (list lit) :=
  refute refute_fuel (rule_aenv D G (insts (body r)) (head r)) []
    ((body_hyps I 0 (body r) ++ head_eqs 0 (head_args r))
     ++ [neg_goal (pf_goal (col_map AH (pvars pr)) (insts (body r)) (pbody pr))]).

(** Every property of the rule's head, by [prove_prop] alone. *)
Definition rule_props_ok0 (D : list reldecl) (I : props) (r : rule) : bool :=
  match check_body D [] (body r) with
  | Some G =>
      forallb (fun pr => match prove_prop D I r G pr with None => true | Some _ => false end)
              (props_of I (head r))
  | None => false
  end.

(** A property is well formed: its relation exists, it names every column,
    its conditions are booleans, and a property of a state relation mentions
    no other facts (state is carried between ticks, the facts of a tick are
    not). *)
Fixpoint pf_wf (D : list reldecl) (G : ctx) (f : pf) : bool :=
  match f with
  | PfGuard e => match typeof G e with Some TBool => true | _ => false end
  | PfAtom r ps => match cols D r with Some ts => check_neg_pats G ps ts | None => false end
  | PfAnd a b | PfOr a b => pf_wf D G a && pf_wf D G b
  end.

Definition prop_wf (D : list reldecl) (rp : rel * prop) : bool :=
  match find_decl D (fst rp) with
  | Some d =>
      Nat.eqb (length (pvars (snd rp))) (length (rcols d))
      && pf_wf D (combine (pvars (snd rp)) (rcols d)) (pbody (snd rp))
      && (negb (role_eqb (rrole d) State) || pf_pure (pbody (snd rp)))
  | None => false
  end.

(** ** Sums and counts over an aggregate's list

    An aggregating rule's last column is the list of the values of its
    expression [e] over the body's solutions. [prove_prop] knows nothing of
    that list; [agg_fold_ok] proves one shape of property about it:

      0 <= fold l from c with (x, a) => a + t      (with z0 <= c, here 0)

    where [l] is that column and [t] is a constant [k >= 0] (a count) or a
    projection of the element [x] (a sum of a part of it, [x.0]). For a
    projection, every solution must make that part an int [>= 0]: the
    checker proves it with [prove_prop], as the property [0 <= v] of a rule
    [%elem(t[e/x]) :- body] it makes up for the purpose (with a declaration
    of [%elem] of its own). So the list's sum is at least [c].
    ([agg_fold_sound]; the compiler states such properties of the views a
    [sum] or [count] makes, so a user's property of a total follows.) *)

Definition elem_rel : rel := "%elem"%string.
Definition elem_decl : reldecl := {| rname := elem_rel; rcols := [TInt]; rrole := Derived |}.
Definition elem_prop : prop := mkProp ["v"%string] (PfGuard (EBin OLe (EConst (VInt 0) TInt) (EVar "v"%string))).

(* [t] with [e] for [x], when [t] is [x] under projections *)
(* a part of a pair written out is that part (the checker does not see into pairs) *)
Definition pfst (e : expr) : expr := match e with EPair a _ => a | e => EFst e end.
Definition psnd (e : expr) : expr := match e with EPair _ b => b | e => ESnd e end.

Fixpoint subst_path (x : string) (e : expr) (t : expr) : option expr :=
  match t with
  | EVar y => if String.eqb y x then Some e else None
  | EFst a => option_map pfst (subst_path x e a)
  | ESnd a => option_map psnd (subst_path x e a)
  | _ => None
  end.

Definition fold_shape (pr : prop) : option (string * Z * Z * string * string * expr) :=
  match pbody pr with
  | PfGuard (EBin OLe (EConst (VInt z0) TInt)
                  (EFold (EVar l) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a') t))) =>
      if String.eqb a a' && negb (String.eqb x a) && Z.leb z0 c then Some (l, z0, c, x, a, t) else None
  | _ => None
  end.

(* [l] is the last of [vs], and only the last *)
Definition last_is (l : string) (vs : list string) : bool :=
  match rev vs with
  | y :: rest => String.eqb y l && negb (existsb (String.eqb l) rest)
  | [] => false
  end.

Definition const_nonneg (t : expr) : bool :=
  match t with EConst (VInt k) TInt => Z.leb 0 k | _ => false end.

(* every solution makes [t] of the aggregated value an int >= 0 *)
Definition elem_ok (D : list reldecl) (I : props) (r : rule) (e : expr) (x : string) (t : expr) : bool :=
  match subst_path x e t with
  | Some te =>
      match find_decl D elem_rel, check_body (D ++ [elem_decl]) [] (body r) with
      | None, Some G' =>
          match typeof G' te with Some TInt => true | _ => false end
          && forallb (prop_wf (D ++ [elem_decl])) (I ++ [(elem_rel, elem_prop)])
          && rule_props_ok0 (D ++ [elem_decl]) (I ++ [(elem_rel, elem_prop)]) (mkRuleA elem_rel [te] Now (body r) None)
      | _, _ => false
      end
  | None => false
  end.

Definition agg_fold_ok (D : list reldecl) (I : props) (r : rule) (pr : prop) : bool :=
  match ragg r, fold_shape pr with
  | Some e, Some (l, _, _, x, _, t) => last_is l (pvars pr) && (const_nonneg t || elem_ok D I r e x t)
  | _, _ => false
  end.

(** The rule that makes a sum or count from an aggregate's list,

      total(g, fold xs from c with (x, a) => a + t) :- total#agg(g, xs).

    keeps [z0 <= s] of its last column [s] when the list's relation has the
    property [z1 <= fold l from c with (x, a) => a + t] (the same fold, of its
    own last column) with [z0 <= z1]: the fold depends only on the list.
    ([fold_rule_sound]) *)

Fixpoint pat_vars (ps : list pat) : option (list string) :=
  match ps with
  | [] => Some []
  | PVar x :: ps' => option_map (cons x) (pat_vars ps')
  | _ => None
  end.

Definition is_const_int (t : expr) : bool := match t with EConst (VInt _) TInt => true | _ => false end.

(* [t] reads nothing but the fold's element [x] *)
Definition elem_term (x : string) (t : expr) : bool :=
  is_const_int t || match subst_path x (EVar x) t with Some _ => true | None => false end.

Definition fold_rule_shape (r : rule) (pr : prop)
  : option (rel * list pat * string * Z * string * string * expr * Z * string) :=
  match ragg r, body r, rev (head_args r), pbody pr with
  | None, [LPos A ps], EFold (EVar xr) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a') t) :: _,
    PfGuard (EBin OLe (EConst (VInt z0) TInt) (EVar sv)) =>
      if String.eqb a a' then Some (A, ps, xr, c, x, a, t, z0, sv) else None
  | _, _, _, _ => None
  end.

Definition fold_rule_ok (I : props) (r : rule) (pr : prop) : bool :=
  match fold_rule_shape r pr with
  | Some (A, ps, xr, c, x, a, t, z0, sv) =>
      negb (String.eqb x a) && elem_term x t
      && last_is sv (pvars pr)
      && match pat_vars ps with Some ys => last_is xr ys | None => false end
      && existsb
           (fun pa =>
              match fold_shape pa with
              | Some (l, z1, c', x', a2, t') =>
                  last_is l (pvars pa) && Z.eqb c c' && String.eqb x x' && String.eqb a a2
                  && (if pexpr_eq_dec t t' then true else false) && Z.leb z0 z1
              | None => false
              end)
           (props_of I A)
  | None => false
  end.

(** Every property of the rule's head: by [prove_prop], or for an
    aggregate's sum or count, by [agg_fold_ok] and [fold_rule_ok]. *)
Definition alt_ok (D : list reldecl) (I : props) (r : rule) (pr : prop) : bool :=
  agg_fold_ok D I r pr || fold_rule_ok I r pr.

Definition rule_props_ok (D : list reldecl) (I : props) (r : rule) : bool :=
  match check_body D [] (body r) with
  | Some G =>
      forallb (fun pr => match prove_prop D I r G pr with None => true | Some _ => alt_ok D I r pr end)
              (props_of I (head r))
  | None => false
  end.

(** The checker for a whole program. *)
Definition props_ok (p : prog) (I : props) : bool :=
  forallb (prop_wf (decls p)) I
  && forallb (rule_props_ok (decls p) I) (concat (strata p) ++ next_rules p).

(** *** Soundness for one rule *)

Definition typed (D : list reldecl) (P : fset) : Prop :=
  forall f, P f -> exists ts, cols D (fst f) = Some ts /\ check_values (snd f) ts = true.

Lemma check_values_length : forall vs ts, check_values vs ts = true -> length vs = length ts.
Proof.
  induction vs as [|v vs IH]; destruct ts as [|t ts]; simpl; intros H; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. f_equal. auto.
Qed.

Lemma check_values_nth : forall vs ts i t, check_values vs ts = true ->
  nth_error ts i = Some t -> check_value (nth i vs VUnit) t = true.
Proof.
  induction vs as [|v vs IH]; destruct ts as [|t' ts]; intros i t H Hn; simpl in *;
    try discriminate.
  - destruct i; discriminate.
  - apply andb_true_iff in H as [Hv H]. destruct i as [|i]; simpl in Hn.
    + inversion Hn; subst. exact Hv.
    + eapply IH; eauto.
Qed.

Lemma pats_env_ok : forall ps G G1 s vs ts,
  check_pats G ps ts = Some G1 -> env_ok G s -> Forall2 (pmatch s) ps vs ->
  check_values vs ts = true -> env_ok G1 s.
Proof.
  induction ps as [|p ps IH]; intros G G1 s vs ts Hc HE Hm Hv;
    destruct ts as [|t ts]; simpl in Hc; try discriminate.
  - inversion Hc; subst. exact HE.
  - destruct vs as [|v vs]; inversion Hm as [|p' v' ps' vs' Hp Hps]; subst.
    simpl in Hv. apply andb_true_iff in Hv as [Hv Hvs].
    destruct p as [x| |c].
    + destruct (lookup G x) as [t'|] eqn:HG.
      * destruct (ty_eqb t' t); try discriminate. eapply IH; eauto.
      * eapply IH; [exact Hc | | exact Hps | exact Hvs].
        intros y ty Hy. simpl in Hy. destruct (String.eqb y x) eqn:Hyx.
        -- apply String.eqb_eq in Hyx. subst y. inversion Hy; subst.
           simpl in Hp. eauto.
        -- eauto.
    + eapply IH; eauto.
    + destruct (check_value c t); try discriminate. eapply IH; eauto.
Qed.

Lemma holds_env_ok : forall ls D G G' P s,
  check_body D G ls = Some G' -> env_ok G s -> typed D P ->
  Forall (holds P s) ls -> env_ok G' s.
Proof.
  induction ls as [|l ls IH]; intros D G G' P s Hc HE HP Hall; simpl in Hc.
  - inversion Hc; subst. exact HE.
  - inversion Hall as [|l' ls' Hl Hls]; subst.
    destruct l as [r ps | r ps | x e | e | x e].
    + destruct (cols D r) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_pats G ps ts) as [G1|] eqn:Hps; try discriminate.
      destruct Hl as [vs [Hf Hm]]. destruct (HP _ Hf) as [ts' [Hc' Hv]]. simpl in Hc', Hv.
      rewrite Hcols in Hc'. inversion Hc'; subst ts'.
      eapply IH; eauto using pats_env_ok.
    + destruct (cols D r); try discriminate.
      destruct (check_neg_pats G ps l); try discriminate. eapply IH; eauto.
    + destruct (lookup G x); try discriminate.
      destruct (typeof G e) as [t|] eqn:Ht; try discriminate.
      destruct Hl as [v [He Hx]].
      destruct (eval_sound e G s t Ht HE) as [v' [He' Hv']]. rewrite He in He'.
      inversion He'; subst v'.
      eapply IH; [exact Hc | | exact HP | exact Hls].
      intros y ty Hy. simpl in Hy. destruct (String.eqb y x) eqn:Hyx.
      * apply String.eqb_eq in Hyx. subst y. inversion Hy; subst. eauto.
      * eauto.
    + destruct (typeof G e) as [[]|]; try discriminate. eapply IH; eauto.
    + destruct (lookup G x); try discriminate.
      destruct (typeof G e) as [t0|] eqn:Ht; try discriminate.
      destruct t0 as [| | | | ? ? | ? ? | t]; try discriminate.
      destruct Hl as [lv [v [He [Hvin Hx]]]].
      destruct (eval_sound e G s (TList t) Ht HE) as [v' [He' Hv']]. rewrite He in He'.
      inversion He'; subst v'.
      eapply IH; [exact Hc | | exact HP | exact Hls].
      intros y ty Hy. simpl in Hy. destruct (String.eqb y x) eqn:Hyx.
      * apply String.eqb_eq in Hyx. subst y. inversion Hy; subst. eauto using elems_typed.
      * eauto.
Qed.

Lemma insts_facts : forall P s ls, Forall (holds P s) ls ->
  exists fs, forall k r ps, nth_error (insts ls) k = Some (r, ps) ->
    P (r, nth k fs []) /\ Forall2 (pmatch s) ps (nth k fs []).
Proof.
  intros P s ls H. induction H as [|l ls Hl Hls IH]; simpl.
  - exists []. intros k r ps Hn. destruct k; discriminate.
  - destruct IH as [fs IH]. destruct l as [r ps | r ps | x e | e | x e]; try (exists fs; exact IH).
    destruct Hl as [vs [Hf Hm]]. exists (vs :: fs).
    intros [|k] r' ps' Hn; simpl in Hn.
    + inversion Hn; subst. simpl. auto.
    + simpl. apply IH. exact Hn.
Qed.

Lemma pat_eqs_hold : forall V s j ps i vs,
  (forall x v, lookup s x = Some v -> V (AV x) = v) ->
  (forall k, V (AF j (i + k)) = nth k vs VUnit) ->
  Forall2 (pmatch s) ps vs -> Forall (hf_holds V) (pat_eqs j i ps).
Proof.
  intros V s j ps i vs Hs Hf Hm. revert i Hf.
  induction Hm as [|p v ps vs Hp Hps IH]; intros i Hf; simpl; [constructor |].
  assert (Hv : V (AF j i) = v) by (rewrite <- (Nat.add_0_r i), Hf; reflexivity).
  assert (Hf' : forall k, V (AF j (S i + k)) = nth k vs VUnit).
  { intros k. rewrite Nat.add_succ_comm, Hf. reflexivity. }
  destruct p as [x| |c]; simpl in Hp.
  - constructor; [| apply IH; exact Hf'].
    simpl. rewrite (Hs x v Hp), Hv. simpl. rewrite value_eqb_refl. reflexivity.
  - apply IH. exact Hf'.
  - constructor; [| apply IH; exact Hf'].
    simpl. rewrite Hv, Hp. simpl. rewrite value_eqb_refl. reflexivity.
Qed.

Lemma col_agrees : forall V mk xs vs k,
  (forall i, V (mk (k + i)) = nth i vs VUnit) ->
  agrees (fun x => lookup (combine xs (map (fun i => TA (mk i)) (seq k (length xs)))) x)
         (combine xs vs) V.
Proof.
  intros V mk xs. induction xs as [|x0 xs IH]; intros vs k Hk x v t Hx Hm; simpl in *.
  - discriminate.
  - destruct vs as [|v0 vs]; simpl in Hx; try discriminate.
    destruct (String.eqb x x0).
    + inversion Hx; inversion Hm; subst. simpl. rewrite <- (Nat.add_0_r k), Hk. reflexivity.
    + eapply (IH vs (S k)); eauto.
      intros i. rewrite Nat.add_succ_comm, Hk. reflexivity.
Qed.

Definition matched (m : tmap) (E : env) (V : valuation) : Prop :=
  forall x t, m x = Some t -> exists v, lookup E x = Some v /\ tsem V t = Some v.

Lemma matched_agrees : forall m E V, matched m E V -> agrees m E V.
Proof.
  intros m E V H x v t Hx Hm. destruct (H x t Hm) as [w [Hw Ht]]. congruence.
Qed.

Lemma col_matched : forall V mk xs vs k,
  length vs = length xs ->
  (forall i, V (mk (k + i)) = nth i vs VUnit) ->
  matched (fun x => lookup (combine xs (map (fun i => TA (mk i)) (seq k (length xs)))) x)
          (combine xs vs) V.
Proof.
  intros V mk xs. induction xs as [|x0 xs IH]; intros vs k Hl Hk x t Hm; simpl in *.
  - discriminate.
  - destruct vs as [|v0 vs]; simpl in Hl; try discriminate. simpl.
    destruct (String.eqb x x0).
    + inversion Hm; subst. exists v0. split; auto. simpl.
      rewrite <- (Nat.add_0_r k), Hk. reflexivity.
    + eapply (IH vs (S k)); eauto.
      intros i. rewrite Nat.add_succ_comm, Hk. reflexivity.
Qed.

Lemma pf_hyp_sound : forall f m Q E V,
  agrees m E V -> pf_holds Q E f -> hf_holds V (pf_hyp m f).
Proof.
  induction f as [e | r ps | a IHa b IHb | a IHa b IHb]; intros m Q E V HA H; simpl in *.
  - eapply guard_hf_sound; eauto.
  - exact I.
  - destruct H. split; eauto.
  - destruct H; [left | right]; eauto.
Qed.

Definition body_inv (I : props) (P Q : fset) (s : env) (ls : list literal) : Prop :=
  forall x ps vs, In (LPos x ps) ls -> P (x, vs) -> Forall2 (pmatch s) ps vs ->
    inv_fact I Q (x, vs).

Lemma rule_map_agrees : forall s V,
  (forall x v, lookup s x = Some v -> V (AV x) = v) -> agrees rule_map s V.
Proof.
  intros s V Hs x v t Hx Hm. unfold rule_map in Hm. inversion Hm; subst. simpl.
  rewrite (Hs x v Hx). reflexivity.
Qed.

Lemma body_hyps_hold : forall I V P Q s ls j,
  (forall x v, lookup s x = Some v -> V (AV x) = v) ->
  (forall k r ps, nth_error (insts ls) k = Some (r, ps) ->
     exists vs, P (r, vs) /\ Forall2 (pmatch s) ps vs /\
                (forall i, V (AF (j + k) i) = nth i vs VUnit)) ->
  Forall (holds P s) ls -> body_inv I P Q s ls ->
  Forall (hf_holds V) (body_hyps I j ls).
Proof.
  intros I V P Q s ls. induction ls as [|l ls IH]; intros j Hs Hf Hall Hinv; simpl;
    [constructor |].
  inversion Hall as [|l' ls' Hl Hls]; subst.
  assert (Hinv' : body_inv I P Q s ls).
  { intros x ps vs Hin. apply Hinv. right. exact Hin. }
  destruct l as [r ps | r ps | x e | e | x e]; simpl in Hf.
  - apply Forall_app. split.
    + destruct (Hf 0 r ps eq_refl) as [vs [Hp [Hm Hc]]].
      rewrite Nat.add_0_r in Hc. unfold inst_hyps. apply Forall_app. split.
      * eapply pat_eqs_hold; eauto.
      * apply Forall_forall. intros h Hh. apply in_map_iff in Hh as [pr [<- Hpr]].
        apply props_of_In in Hpr.
        assert (Hi : inv_fact I Q (r, vs)) by (eapply Hinv; [left; reflexivity | eauto | eauto]).
        eapply pf_hyp_sound; [| exact (Hi pr Hpr)].
        apply (col_agrees V (AF j) (pvars pr) vs 0). exact Hc.
    + apply IH; auto. intros k r' ps' Hn.
      destruct (Hf (S k) r' ps' Hn) as [vs Hvs]. exists vs.
      rewrite Nat.add_succ_comm. exact Hvs.
  - apply IH; auto.
  - destruct Hl as [v [He Hx]].
    destruct (tr rule_map e) as [t|] eqn:Ht; [constructor |]; auto.
    simpl. rewrite (Hs x v Hx), (tr_sound e rule_map s V t v (rule_map_agrees s V Hs) Ht He).
    simpl. rewrite value_eqb_refl. reflexivity.
  - constructor; auto. exact (guard_hf_sound e rule_map s V (rule_map_agrees s V Hs) Hl).
  - apply Forall_app. split; [eapply in_const_hyps_hold; eauto |].
    apply Forall_app. split; [| apply IH; auto].
    destruct (enum_nonneg_shape e) eqn:Esh; [eapply enum_pos_hyps_hold; eauto | constructor].
Qed.

Lemma head_eqs_hold : forall V s es i k,
  (forall x v, lookup s x = Some v -> V (AV x) = v) ->
  eval_exprs s es = Some k ->
  (forall n, n < length k -> V (AH (i + n)) = nth n k VUnit) ->
  Forall (hf_holds V) (head_eqs i es).
Proof.
  intros V s es. induction es as [|e es IH]; intros i k Hs He Hk; simpl; [constructor |].
  simpl in He. destruct (eval s e) as [v|] eqn:Hv; try discriminate.
  destruct (eval_exprs s es) as [k'|] eqn:Hk'; try discriminate. inversion He; subst k.
  assert (Hrest : Forall (hf_holds V) (head_eqs (S i) es)).
  { apply (IH (S i) k'); auto. intros n Hn.
    rewrite Nat.add_succ_comm. apply (Hk (S n)). simpl. lia. }
  destruct (tr rule_map e) as [t|] eqn:Ht; [constructor |]; auto.
  simpl. rewrite (tr_sound e rule_map s V t v (rule_map_agrees s V Hs) Ht Hv).
  rewrite <- (Nat.add_0_r i), (Hk 0) by (simpl; lia). simpl. rewrite value_eqb_refl. reflexivity.
Qed.

(** What the facts read by the body say, for the goal. *)
Definition inst_facts (V : valuation) (P : fset) (is : list (rel * list pat)) (j : nat) : Prop :=
  forall k r ps, nth_error is k = Some (r, ps) ->
    exists vs, P (r, vs) /\ length ps = length vs /\ (forall i, V (AF (j + k) i) = nth i vs VUnit).

Lemma wit_eqs_sound : forall m E V j ps i vs,
  matched m E V -> (forall k, V (AF j (i + k)) = nth k vs VUnit) ->
  length ps = length vs -> gf_holds V (wit_eqs m j i ps) -> Forall2 (pmatch E) ps vs.
Proof.
  intros m E V j ps. induction ps as [|p ps IH]; intros i vs HM Hf Hl Hg;
    destruct vs as [|v vs]; simpl in Hl; try discriminate; [constructor |].
  assert (Hv : V (AF j i) = v) by (rewrite <- (Nat.add_0_r i), Hf; reflexivity).
  assert (Hf' : forall k, V (AF j (S i + k)) = nth k vs VUnit).
  { intros k. rewrite Nat.add_succ_comm, Hf. reflexivity. }
  destruct p as [x| |c]; simpl in Hg.
  - destruct (m x) as [t|] eqn:Hm; try contradiction. destruct Hg as [Hg Hr].
    destruct (HM x t Hm) as [w [Hx Ht]].
    simpl in Hg. rewrite Ht, Hv in Hg. simpl in Hg. injection Hg as Hg.
    apply value_eqb_eq in Hg. subst w.
    constructor; [exact Hx | eapply IH; eauto].
  - constructor; [exact I | eapply IH; eauto].
  - destruct Hg as [Hg Hr]. simpl in Hg. rewrite Hv in Hg. simpl in Hg. injection Hg as Hg.
    apply value_eqb_eq in Hg.
    constructor; [exact Hg | eapply IH; eauto].
Qed.

Lemma wit_eqs_def : forall m E V j ps i, matched m E V -> gf_def V (wit_eqs m j i ps).
Proof.
  intros m E V j ps. induction ps as [|p ps IH]; intros i HM; simpl; auto.
  destruct p as [x| |c]; simpl; auto.
  - destruct (m x) as [t|] eqn:Hm; simpl; auto.
    destruct (HM x t Hm) as [w [_ Ht]]. split; auto. rewrite Ht. simpl. eauto.
  - split; auto. simpl. eauto.
Qed.

Lemma wit_sound : forall m E V P r ps is j,
  matched m E V -> inst_facts V P is j -> gf_holds V (wit m r ps j is) ->
  exists vs, P (r, vs) /\ Forall2 (pmatch E) ps vs.
Proof.
  intros m E V P r ps is. induction is as [|[r' ps'] is IH]; intros j HM Hf Hg; simpl in Hg.
  - contradiction.
  - assert (Hf' : inst_facts V P is (S j)).
    { intros k r'' ps'' Hn. destruct (Hf (S k) r'' ps'' Hn) as [vs Hvs].
      exists vs. rewrite Nat.add_succ_comm. exact Hvs. }
    destruct (String.eqb r r' && Nat.eqb (length ps) (length ps')) eqn:Hc; [| eauto].
    apply andb_true_iff in Hc as [Hr Hl]. apply String.eqb_eq in Hr. apply Nat.eqb_eq in Hl.
    subst r'. destruct Hg as [Hg | Hg]; [| eauto].
    destruct (Hf 0 r ps' eq_refl) as [vs [Hp [Hlen Hc]]]. rewrite Nat.add_0_r in Hc.
    exists vs. split; auto. eapply (wit_eqs_sound m E V j ps 0 vs HM); [exact Hc | lia | exact Hg].
Qed.

Lemma wit_def : forall m E V r ps is j, matched m E V -> gf_def V (wit m r ps j is).
Proof.
  intros m E V r ps is. induction is as [|[r' ps'] is IH]; intros j HM; simpl; auto.
  destruct (String.eqb r r' && Nat.eqb (length ps) (length ps')); simpl; auto.
  split; eauto using wit_eqs_def.
Qed.

Lemma pf_goal_sound : forall D Gp f m is V P Q E,
  sub P Q -> matched m E V -> env_ok Gp E -> pf_wf D Gp f = true ->
  inst_facts V P is 0 -> gf_holds V (pf_goal m is f) -> pf_holds Q E f.
Proof.
  intros D Gp f. induction f as [e | r ps | a IHa b IHb | a IHa b IHb];
    intros m is V P Q E HPQ HM HE Hwf Hf Hg; simpl in *.
  - destruct (typeof Gp e) as [[]|] eqn:Hty; try discriminate.
    destruct (tr m e) as [t|] eqn:Ht; simpl in Hg; try contradiction.
    destruct (eval_sound e Gp E TBool Hty HE) as [v [Hv Hvt]].
    destruct (canon_bool v Hvt) as [b ->].
    rewrite (tr_sound e m E V t _ (matched_agrees m E V HM) Ht Hv) in Hg.
    injection Hg as ->. exact Hv.
  - destruct (wit_sound m E V P r ps is 0 HM Hf Hg) as [vs [Hp Hm]]. eauto.
  - apply andb_true_iff in Hwf as [Hwa Hwb]. destruct Hg. split; eauto.
  - apply andb_true_iff in Hwf as [Hwa Hwb]. destruct Hg; [left | right]; eauto.
Qed.

Lemma pf_goal_def : forall D Gp f m is V E,
  matched m E V -> env_ok Gp E -> pf_wf D Gp f = true -> gf_def V (pf_goal m is f).
Proof.
  intros D Gp f. induction f as [e | r ps | a IHa b IHb | a IHa b IHb];
    intros m is V E HM HE Hwf; simpl in *.
  - destruct (typeof Gp e) as [[]|] eqn:Hty; try discriminate.
    destruct (tr m e) as [t|] eqn:Ht; simpl; auto.
    destruct (eval_sound e Gp E TBool Hty HE) as [v [Hv Hvt]].
    destruct (canon_bool v Hvt) as [b ->].
    exists b. eapply tr_sound; eauto using matched_agrees.
  - eapply wit_def; eauto.
  - apply andb_true_iff in Hwf as [Hwa Hwb]. split; eauto.
  - apply andb_true_iff in Hwf as [Hwa Hwb]. split; eauto.
Qed.

Lemma env_ok_combine : forall xs ts vs, check_values vs ts = true ->
  env_ok (combine xs ts) (combine xs vs).
Proof.
  induction xs as [|x xs IH]; intros ts vs Hv y t Hy; simpl in Hy; try discriminate.
  destruct ts as [|t0 ts]; try discriminate. destruct vs as [|v0 vs]; try discriminate.
  simpl in Hv. apply andb_true_iff in Hv as [Hv0 Hvs]. simpl. simpl in Hy.
  destruct (String.eqb y x).
  - inversion Hy; subst. eauto.
  - eapply IH; eauto.
Qed.

(** The head fact's values, for plain and aggregating rules. *)
Definition head_val (r : rule) (s : env) (hv : list value) : Prop :=
  match ragg r with
  | None => eval_exprs s (head_args r) = Some hv
  | Some _ => exists k lv, eval_exprs s (head_args r) = Some k /\ hv = k ++ [lv]
  end.

Lemma prop_one_sound : forall D I r P Q s hv G pr,
  forallb (prop_wf D) I = true -> check_body D [] (body r) = Some G -> In (head r, pr) I ->
  prove_prop D I r G pr = None ->
  sub P Q -> typed D Q ->
  Forall (holds P s) (body r) -> body_inv I P Q s (body r) ->
  head_val r s hv -> (exists ts, cols D (head r) = Some ts /\ check_values hv ts = true) ->
  prop_holds Q pr hv.
Proof.
  intros D I r P Q s hv G pr Hwf Hb Hpr Hp HPQ HQ Hall Hinv Hhv Hq.
  (* the facts the body reads, and the valuation *)
  destruct (insts_facts P s (body r) Hall) as [fs Hfs].
  pose (V := fun a => match a with
                     | AV x => match lookup s x with Some v => v | None => VUnit end
                     | AF j i => nth i (nth j fs []) VUnit
                     | AH i => nth i hv VUnit
                     | _ => VUnit
                     end).
  assert (Hs : forall x v, lookup s x = Some v -> V (AV x) = v).
  { intros x v Hx. simpl. rewrite Hx. reflexivity. }
  assert (HP : typed D P) by (intros f Hf; apply HQ, HPQ, Hf).
  assert (HE : env_ok G s) by (eapply holds_env_ok; eauto; intros x t H; discriminate).
  (* the property's shape *)
  pose proof Hwf as Hwf'. rewrite forallb_forall in Hwf'. specialize (Hwf' _ Hpr).
  unfold prop_wf in Hwf'. simpl in Hwf'.
  destruct (find_decl D (head r)) as [dcl|] eqn:Hd; try discriminate.
  apply andb_true_iff in Hwf' as [Hwf' _]. apply andb_true_iff in Hwf' as [Hlen Hpwf].
  apply Nat.eqb_eq in Hlen.
  destruct Hq as [ts [Hcols Hhvt]].
  unfold cols in Hcols. rewrite Hd in Hcols. simpl in Hcols. inversion Hcols; subst ts.
  pose proof (check_values_length _ _ Hhvt) as Hhl.
  (* types of atoms *)
  assert (HV : vtyped (rule_aenv D G (insts (body r)) (head r)) V).
  { intros a t Ha. destruct a as [x | j i | i | x | k]; simpl in Ha; try discriminate.
    - destruct (HE x t Ha) as [v [Hx Hv]]. simpl. rewrite Hx. exact Hv.
    - destruct (nth_error (insts (body r)) j) as [[r' ps']|] eqn:Hn; try discriminate.
      destruct (cols D r') as [ts'|] eqn:Hc'; try discriminate.
      destruct (Hfs j r' ps' Hn) as [Hf _]. destruct (HP _ Hf) as [ts'' [Hc'' Hv]].
      simpl in Hc'', Hv. rewrite Hc' in Hc''. inversion Hc''; subst ts''.
      simpl. eapply check_values_nth; eauto.
    - unfold cols in Ha. rewrite Hd in Ha. simpl in Ha. simpl. eapply check_values_nth; eauto. }
  (* everything assumed holds *)
  assert (Hhyps : Forall (hf_holds V) (body_hyps I 0 (body r) ++ head_eqs 0 (head_args r))).
  { apply Forall_app. split.
    - eapply body_hyps_hold; eauto. intros k r' ps' Hn.
      destruct (Hfs k r' ps' Hn) as [Hf Hm]. exists (nth k fs []). repeat split; auto.
    - unfold head_val in Hhv. destruct (ragg r) as [e|].
      + destruct Hhv as [k [lv [Hk ->]]]. eapply head_eqs_hold; eauto.
        intros n Hn. simpl. rewrite app_nth1 by exact Hn. reflexivity.
      + eapply head_eqs_hold; eauto. }
  (* the goal *)
  assert (HM : matched (col_map AH (pvars pr)) (combine (pvars pr) hv) V).
  { apply (col_matched V AH (pvars pr) hv 0); [lia | intros i; reflexivity]. }
  assert (HEp : env_ok (combine (pvars pr) (rcols dcl)) (combine (pvars pr) hv))
    by (apply env_ok_combine; exact Hhvt).
  assert (Hif : inst_facts V P (insts (body r)) 0).
  { intros k r' ps' Hn. destruct (Hfs k r' ps' Hn) as [Hf Hm].
    exists (nth k fs []). repeat split; auto. eapply Forall2_length; eauto. }
  pose proof (pf_goal_def D _ (pbody pr) _ (insts (body r)) V _ HM HEp Hpwf) as Hdef.
  destruct (gf_dec V _ Hdef) as [Hg | Hng].
  - unfold prop_holds. eapply pf_goal_sound; eauto.
  - exfalso.
    apply (refute_sound refute_fuel (rule_aenv D G (insts (body r)) (head r)) V []
             ((body_hyps I 0 (body r) ++ head_eqs 0 (head_args r))
              ++ [neg_goal (pf_goal (col_map AH (pvars pr)) (insts (body r)) (pbody pr))])
             HV Hp); [constructor |].
    apply Forall_app. split; [exact Hhyps | constructor; [exact Hng | constructor]].
Qed.

Theorem rule_props_sound0 : forall D I r P Q s hv,
  forallb (prop_wf D) I = true -> rule_props_ok0 D I r = true ->
  sub P Q -> typed D Q ->
  Forall (holds P s) (body r) -> body_inv I P Q s (body r) ->
  head_val r s hv -> (exists ts, cols D (head r) = Some ts /\ check_values hv ts = true) ->
  inv_fact I Q (head r, hv).
Proof.
  intros D I r P Q s hv Hwf Hok HPQ HQ Hall Hinv Hhv Hq pr Hpr. simpl in Hpr |- *.
  unfold rule_props_ok0 in Hok.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  rewrite forallb_forall in Hok. specialize (Hok pr (proj2 (props_of_In I (head r) pr) Hpr)).
  destruct (prove_prop D I r G pr) eqn:Hp; try discriminate.
  eapply prop_one_sound; eauto.
Qed.

(** For an aggregating rule, what the list in its head holds: each value is
    the aggregated expression's, for a solution of the body. *)
Definition agg_elems (I : props) (P Q : fset) (r : rule) (hv : list value) : Prop :=
  match ragg r with
  | None => True
  | Some e =>
      exists k l, hv = k ++ [list_to_value l] /\
        forall v, In v l -> exists s', Forall (holds P s') (body r) /\ body_inv I P Q s' (body r) /\ eval s' e = Some v
  end.

Lemma find_decl_app : forall D D2 r,
  find_decl (D ++ D2) r = match find_decl D r with Some d => Some d | None => find_decl D2 r end.
Proof.
  induction D as [|d D IH]; intros D2 r; simpl; [reflexivity |].
  destruct (String.eqb (rname d) r); [reflexivity | apply IH].
Qed.

Lemma typed_ext : forall D D2 Q, typed D Q -> typed (D ++ D2) Q.
Proof.
  intros D D2 Q H f Hf. destruct (H f Hf) as [ts [Hc Hv]]. exists ts. split; [| exact Hv].
  unfold cols in *. rewrite find_decl_app. destruct (find_decl D (fst f)); [exact Hc | discriminate].
Qed.

(* With [e]'s value [v], [te] evaluates as [t] does with [x] bound to [v];
   and a pair it is written as has a value (so its parts do). *)
Lemma subst_path_eval_inv : forall x e t te, subst_path x e t = Some te ->
  forall E E' v, eval E e = Some v -> lookup E' x = Some v ->
  eval E te = eval E' t /\ (forall p q, te = EPair p q -> eval E te <> None).
Proof.
  intros x e t. induction t; intros te H E E' w He Hx; simpl in H; try discriminate.
  - destruct (String.eqb x0 x) eqn:Ex; [| discriminate]. apply String.eqb_eq in Ex. subst.
    injection H as <-. simpl. rewrite He, Hx. split; [reflexivity | intros p q _; discriminate].
  - destruct (subst_path x e t) as [ta|] eqn:Et; [| discriminate]. simpl in H. injection H as <-.
    destruct (IHt ta eq_refl E E' w He Hx) as [Hev Hpair]. simpl. rewrite <- Hev.
    destruct ta; simpl; try (split; [reflexivity | intros p q Hpq; discriminate]).
    (* a pair written out: its first part *)
    assert (Hn : eval E (EPair ta1 ta2) <> None) by (apply (Hpair ta1 ta2); reflexivity).
    simpl in Hn. destruct (eval E ta1) as [v1|]; [| contradiction].
    destruct (eval E ta2) as [v2|]; [| contradiction].
    split; [reflexivity | intros p q -> ; simpl in *; congruence].
  - destruct (subst_path x e t) as [ta|] eqn:Et; [| discriminate]. simpl in H. injection H as <-.
    destruct (IHt ta eq_refl E E' w He Hx) as [Hev Hpair]. simpl. rewrite <- Hev.
    destruct ta; simpl; try (split; [reflexivity | intros p q Hpq; discriminate]).
    assert (Hn : eval E (EPair ta1 ta2) <> None) by (apply (Hpair ta1 ta2); reflexivity).
    simpl in Hn. destruct (eval E ta1) as [v1|]; [| contradiction].
    destruct (eval E ta2) as [v2|]; [| contradiction].
    split; [reflexivity | intros p q -> ; simpl in *; congruence].
Qed.

Lemma subst_path_eval : forall x e t te, subst_path x e t = Some te ->
  forall E E' v, eval E e = Some v -> lookup E' x = Some v -> eval E te = eval E' t.
Proof. intros. eapply subst_path_eval_inv; eauto. Qed.

Lemma fold_shape_spec : forall pr l z0 c x a t, fold_shape pr = Some (l, z0, c, x, a, t) ->
  pbody pr = PfGuard (EBin OLe (EConst (VInt z0) TInt)
                           (EFold (EVar l) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a) t)))
  /\ x <> a /\ (z0 <= c)%Z.
Proof.
  intros pr l z0 c x a t H. unfold fold_shape in H.
  destruct (pbody pr) as [e0| | |] eqn:Hb; try discriminate.
  repeat match type of H with
  | match ?v with _ => _ end = _ => is_var v; destruct v; try discriminate
  end.
  match type of H with (if ?b then _ else _) = _ => destruct b eqn:E; [| discriminate] end.
  injection H as <- <- <- <- <- <-.
  apply andb_true_iff in E as [E Hz]. apply andb_true_iff in E as [Ea Hx].
  apply String.eqb_eq in Ea. subst. apply negb_true_iff in Hx. apply Z.leb_le in Hz.
  repeat split; auto. intros Hxa. subst. rewrite String.eqb_refl in Hx. discriminate.
Qed.

Lemma lookup_last : forall (vs : list string) (hv : list value) l,
  last_is l vs = true -> length vs = length hv ->
  exists k w, hv = k ++ [w] /\ lookup (combine vs hv) l = Some w.
Proof.
  intros vs hv l H Hlen. unfold last_is in H.
  destruct (rev vs) as [|y rest] eqn:Er; [discriminate |].
  apply andb_true_iff in H as [Hy Hn]. apply String.eqb_eq in Hy. subst y.
  assert (Hvs : vs = rev rest ++ [l]) by (rewrite <- (rev_involutive vs), Er; reflexivity).
  assert (Hni : ~ In l (rev rest)).
  { intros Hin. apply in_rev in Hin. apply negb_true_iff in Hn.
    assert (existsb (String.eqb l) rest = true) by (apply existsb_exists; exists l; split; [exact Hin | apply String.eqb_refl]).
    congruence. }
  subst vs. destruct (rev hv) as [|w krev] eqn:Eh.
  - apply (f_equal (@length value)) in Eh. rewrite length_rev in Eh. simpl in Eh.
    rewrite length_app in Hlen. simpl in Hlen. lia.
  - exists (rev krev), w.
    assert (Hhv : hv = rev krev ++ [w]) by (rewrite <- (rev_involutive hv), Eh; reflexivity).
    split; [exact Hhv |]. subst hv.
    rewrite !length_app in Hlen. simpl in Hlen.
    assert (Hl : length (rev rest) = length (rev krev)) by lia.
    clear -Hl Hni. generalize dependent (rev krev). induction (rev rest) as [|y ys IH]; intros ks Hl.
    + destruct ks; [| discriminate]. simpl. rewrite String.eqb_refl. reflexivity.
    + destruct ks as [|k ks]; [discriminate |]. simpl.
      destruct (String.eqb l y) eqn:E.
      * apply String.eqb_eq in E. subst. exfalso. apply Hni. left. reflexivity.
      * apply IH; [intros Hin; apply Hni; right; exact Hin | simpl in Hl; lia].
Qed.

(* the fold: from [c], adding each element's [t], at least [c] *)
Lemma fold_sum_ge : forall E l x a t c lst,
  lookup E l = Some (list_to_value lst) -> x <> a ->
  (forall v, In v lst -> exists z, (0 <= z)%Z /\ forall E', lookup E' x = Some v -> eval E' t = Some (VInt z)) ->
  exists n, eval E (EFold (EVar l) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a) t)) = Some (VInt n) /\ (c <= n)%Z.
Proof.
  intros E l x a t c lst Hl Hxa Hel. simpl. rewrite Hl. clear Hl.
  induction lst as [|h rest IH]; simpl.
  - exists c. split; [reflexivity | lia].
  - assert (Hrest : forall v, In v rest -> exists z, (0 <= z)%Z /\ forall E', lookup E' x = Some v -> eval E' t = Some (VInt z))
      by (intros v Hv; apply Hel; right; exact Hv).
    destruct (IH Hrest) as [n [Hn Hc]].
    rewrite Hn. destruct (Hel h (or_introl eq_refl)) as [z [Hz Ht]].
    simpl. destruct (String.eqb a x) eqn:E1; [apply String.eqb_eq in E1; congruence |].
    rewrite String.eqb_refl.
    rewrite (Ht ((x, h) :: (a, VInt n) :: E)) by (simpl; rewrite String.eqb_refl; reflexivity).
    simpl. exists (n + z)%Z. split; [reflexivity | lia].
Qed.

Lemma body_inv_ext : forall D I P Q s ls pr0,
  typed D P -> find_decl D elem_rel = None ->
  body_inv I P Q s ls -> body_inv (I ++ [(elem_rel, pr0)]) P Q s ls.
Proof.
  intros D I P Q s ls pr0 HP Hn H x ps vs Hl Hx Hm pr Hpr. simpl in Hpr.
  apply in_app_or in Hpr as [Hpr | [Hpr | []]].
  - exact (H x ps vs Hl Hx Hm pr Hpr).
  - injection Hpr as Hxe _. subst x. destruct (HP _ Hx) as [ts [Hc _]].
    unfold cols in Hc. simpl in Hc. rewrite Hn in Hc. discriminate.
Qed.

Lemma const_nonneg_spec : forall t, const_nonneg t = true -> exists k, t = EConst (VInt k) TInt /\ (0 <= k)%Z.
Proof.
  intros t H. destruct t; try discriminate. destruct v; try discriminate. destruct t; try discriminate.
  exists z. split; [reflexivity | apply Z.leb_le, H].
Qed.

Lemma elem_ok_sound : forall D I r e x t P Q lst,
  elem_ok D I r e x t = true -> sub P Q -> typed D Q ->
  (forall v, In v lst -> exists s', Forall (holds P s') (body r) /\ body_inv I P Q s' (body r) /\ eval s' e = Some v) ->
  forall v, In v lst -> exists z, (0 <= z)%Z /\ forall E', lookup E' x = Some v -> eval E' t = Some (VInt z).
Proof.
  intros D I r e x t P Q lst Hok HPQ HQ Hsol v Hv.
  destruct (Hsol v Hv) as [s' [Hall [Hinv He]]].
  unfold elem_ok in Hok.
  destruct (subst_path x e t) as [te|] eqn:Ep; [| discriminate].
  destruct (find_decl D elem_rel) eqn:Hn; [discriminate |].
  destruct (check_body (D ++ [elem_decl]) [] (body r)) as [G'|] eqn:Hcb; [| discriminate].
  destruct (typeof G' te) as [[]|] eqn:Ht; try discriminate.
  apply andb_true_iff in Hok as [Hok Hr0]. apply andb_true_iff in Hok as [_ Hwf'].
  assert (HP : typed D P) by (intros f Hf; apply HQ, HPQ, Hf).
  assert (HE : env_ok G' s').
  { eapply holds_env_ok; [exact Hcb | intros y ty Hy; discriminate | apply typed_ext, HP | exact Hall]. }
  destruct (eval_sound te G' s' TInt Ht HE) as [w [Hw Hwt]].
  pose proof (rule_props_sound0 (D ++ [elem_decl]) (I ++ [(elem_rel, elem_prop)])
                (mkRuleA elem_rel [te] Now (body r) None) P Q s' [w] Hwf' Hr0 HPQ (typed_ext _ _ _ HQ) Hall
                (body_inv_ext D I P Q s' (body r) elem_prop HP Hn Hinv)) as Hinvw.
  assert (Hpw : prop_holds Q elem_prop [w]).
  { apply Hinvw.
    - unfold head_val. simpl. rewrite Hw. reflexivity.
    - exists [TInt]. split; [| simpl; rewrite Hwt; reflexivity].
      unfold cols. cbn [head]. rewrite find_decl_app, Hn. simpl. reflexivity.
    - simpl. apply in_or_app. right. left. reflexivity. }
  unfold prop_holds in Hpw. simpl in Hpw.
  destruct (canon_int w Hwt) as [z ->]. simpl in Hpw.
  injection Hpw as Hz. apply Z.leb_le in Hz.
  exists z. split; [exact Hz |]. intros E' Hx.
  rewrite <- (subst_path_eval x e t te Ep s' E' v He Hx). exact Hw.
Qed.

Theorem agg_fold_sound : forall D I r pr P Q hv,
  forallb (prop_wf D) I = true -> In (head r, pr) I -> agg_fold_ok D I r pr = true ->
  sub P Q -> typed D Q -> agg_elems I P Q r hv ->
  (exists ts, cols D (head r) = Some ts /\ check_values hv ts = true) ->
  prop_holds Q pr hv.
Proof.
  intros D I r pr P Q hv Hwf Hpr Hok HPQ HQ Hel Hq.
  unfold agg_fold_ok in Hok. unfold agg_elems in Hel.
  destruct (ragg r) as [e|] eqn:Hagg; [| discriminate].
  destruct (fold_shape pr) as [[[[[[l z0] c] x] a] t]|] eqn:Hs; [| discriminate].
  destruct (fold_shape_spec _ _ _ _ _ _ _ Hs) as [Hb [Hxa Hzc]].
  apply andb_true_iff in Hok as [Hlast Hok].
  (* the list column *)
  destruct Hel as [k [lst [Hhv Hlst]]].
  assert (Hlen : length (pvars pr) = length hv).
  { rewrite forallb_forall in Hwf. specialize (Hwf _ Hpr). unfold prop_wf in Hwf. simpl in Hwf.
    destruct Hq as [ts [Hc Hv]]. unfold cols in Hc.
    destruct (find_decl D (head r)) as [dcl|]; [| discriminate]. simpl in Hc. injection Hc as <-.
    apply andb_true_iff in Hwf as [Hwf _]. apply andb_true_iff in Hwf as [Hl _].
    apply Nat.eqb_eq in Hl. rewrite Hl. symmetry. apply check_values_length, Hv. }
  destruct (lookup_last _ _ _ Hlast Hlen) as [k' [w [Hhv' Hw]]].
  rewrite Hhv in Hhv'. apply app_inj_tail in Hhv' as [_ <-].
  (* each element's part is an int >= 0 *)
  assert (Hpart : forall v, In v lst -> exists z, (0 <= z)%Z /\ forall E', lookup E' x = Some v -> eval E' t = Some (VInt z)).
  { apply orb_true_iff in Hok as [Hc | Hc].
    - intros v _. destruct (const_nonneg_spec t Hc) as [z [-> Hz]]. exists z. split; [exact Hz | intros E' _; reflexivity].
    - eapply elem_ok_sound; eauto. }
  (* the fold, then the comparison *)
  destruct (fold_sum_ge (combine (pvars pr) hv) l x a t c lst Hw Hxa Hpart) as [n [Hn Hcn]].
  unfold prop_holds. rewrite Hb. simpl. simpl in Hn. rewrite Hn. simpl.
  f_equal. f_equal. apply Z.leb_le. lia.
Qed.

Lemma eval_bin_some : forall E o a b r, eval E (EBin o a b) = Some r ->
  exists va vb, eval E a = Some va /\ eval E b = Some vb /\ eval_binop o va vb = Some r.
Proof.
  intros E o a b r H. simpl in H.
  destruct (eval E a) as [va|]; [| discriminate]. destruct (eval E b) as [vb|]; [| discriminate]. eauto.
Qed.

Lemma pat_vars_spec : forall ps ys, pat_vars ps = Some ys -> ps = map PVar ys.
Proof.
  induction ps as [|p ps IH]; intros ys H; simpl in H.
  - injection H as <-. reflexivity.
  - destruct p as [x| |c]; try discriminate.
    destruct (pat_vars ps) as [zs|] eqn:E; try discriminate. simpl in H. injection H as <-.
    simpl. f_equal. apply IH. reflexivity.
Qed.

Lemma last_is_app : forall l vs, last_is l vs = true -> exists vs0, vs = vs0 ++ [l].
Proof.
  intros l vs H. unfold last_is in H. destruct (rev vs) as [|y rest] eqn:Er; [discriminate |].
  apply andb_true_iff in H as [Hy _]. apply String.eqb_eq in Hy. subst.
  exists (rev rest). rewrite <- (rev_involutive vs), Er. reflexivity.
Qed.

(* the last pattern variable gets the fact's last value *)
Lemma pmatch_last : forall s ys vs l, Forall2 (pmatch s) (map PVar ys) vs -> last_is l ys = true ->
  exists k w, vs = k ++ [w] /\ lookup s l = Some w.
Proof.
  intros s ys vs l H Hl. destruct (last_is_app l ys Hl) as [ys0 ->].
  rewrite map_app in H. apply Forall2_app_inv_l in H as [k [w' [Hk [Hw ->]]]].
  inversion Hw as [|p v ps' vs' Hp Hnil]; subst. inversion Hnil; subst.
  exists k, v. split; [reflexivity | exact Hp].
Qed.

Lemma eval_exprs_last : forall s es e hv, eval_exprs s (es ++ [e]) = Some hv ->
  exists hv0 v, hv = hv0 ++ [v] /\ eval s e = Some v.
Proof.
  induction es as [|e0 es IH]; intros e hv H; simpl in H.
  - destruct (eval s e) as [v|]; [| discriminate]. injection H as <-. exists [], v. auto.
  - destruct (eval s e0) as [v0|]; [| discriminate].
    destruct (eval_exprs s (es ++ [e])) as [hv1|] eqn:E; [| discriminate]. injection H as <-.
    destruct (IH e hv1 E) as [hv0 [v [-> Hv]]]. exists (v0 :: hv0), v. auto.
Qed.

(* the fold's element term reads only the element *)
Lemma elem_term_eval : forall x t E1 E2 h, elem_term x t = true ->
  lookup E1 x = Some h -> lookup E2 x = Some h -> eval E1 t = eval E2 t.
Proof.
  intros x t E1 E2 h Ht H1 H2. unfold elem_term in Ht. apply orb_true_iff in Ht as [Ht | Ht].
  - destruct t; try discriminate. reflexivity.
  - destruct (subst_path x (EVar x) t) as [t'|] eqn:Ep; [| discriminate].
    rewrite <- (subst_path_eval x (EVar x) t t' Ep E1 E1 h H1 H1).
    rewrite <- (subst_path_eval x (EVar x) t t' Ep E1 E2 h H1 H2). reflexivity.
Qed.

Lemma fold_indep : forall E E' l l' c x a t, lookup E l = lookup E' l' -> x <> a -> elem_term x t = true ->
  eval E (EFold (EVar l) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a) t))
  = eval E' (EFold (EVar l') (EConst (VInt c) TInt) x a (EBin OAdd (EVar a) t)).
Proof.
  intros E E' l l' c x a t Hl Hxa Ht. simpl. rewrite Hl. clear Hl.
  destruct (lookup E' l') as [vl|]; [| reflexivity].
  induction vl; try reflexivity. rewrite IHvl2.
  match goal with |- match ?g with _ => _ end = _ => destruct g as [va|] end; [| reflexivity].
  simpl. destruct (String.eqb a x) eqn:Eax; [apply String.eqb_eq in Eax; congruence |].
  rewrite String.eqb_refl.
  rewrite (elem_term_eval x t ((x, vl1) :: (a, va) :: E) ((x, vl1) :: (a, va) :: E') vl1 Ht)
    by (simpl; rewrite String.eqb_refl; reflexivity).
  reflexivity.
Qed.

Lemma fold_rule_shape_spec : forall r pr A ps xr c x a t z0 sv,
  fold_rule_shape r pr = Some (A, ps, xr, c, x, a, t, z0, sv) ->
  ragg r = None /\ body r = [LPos A ps] /\
  (exists rest, rev (head_args r) = EFold (EVar xr) (EConst (VInt c) TInt) x a (EBin OAdd (EVar a) t) :: rest) /\
  pbody pr = PfGuard (EBin OLe (EConst (VInt z0) TInt) (EVar sv)).
Proof.
  intros r pr A ps xr c x a t z0 sv H. unfold fold_rule_shape in H.
  repeat lazymatch type of H with
  | match ?v with _ => _ end = _ => destruct v eqn:?; cbn in H; try discriminate
  end.
  injection H as <- <- <- <- <- <- <- <- <-.
  repeat match goal with Hs : String.eqb _ _ = true |- _ => apply String.eqb_eq in Hs; subst end.
  repeat split; eauto.
Qed.

Theorem fold_rule_sound : forall D I r pr P Q s hv,
  forallb (prop_wf D) I = true -> In (head r, pr) I -> fold_rule_ok I r pr = true ->
  sub P Q -> typed D Q -> Forall (holds P s) (body r) -> body_inv I P Q s (body r) ->
  head_val r s hv -> (exists ts, cols D (head r) = Some ts /\ check_values hv ts = true) ->
  prop_holds Q pr hv.
Proof.
  intros D I r pr P Q s hv Hwf Hpr Hok HPQ HQ Hall Hinv Hhv Hq.
  unfold fold_rule_ok in Hok.
  destruct (fold_rule_shape r pr) as [[[[[[[[[A ps] s0] c'] s1] s2] t'] z0] sv]|] eqn:Hshape; [| discriminate].
  destruct (fold_rule_shape_spec _ _ _ _ _ _ _ _ _ _ _ Hshape) as [Hagg [Hb [[rest Hh] Hpb]]].
  apply andb_true_iff in Hok as [Hok Hex]. apply andb_true_iff in Hok as [Hok Hys].
  apply andb_true_iff in Hok as [Hok Hsv]. apply andb_true_iff in Hok as [Hx Ht].
  apply negb_true_iff in Hx.
  assert (Hxa : s1 <> s2) by (intros E; subst; rewrite String.eqb_refl in Hx; discriminate).
  destruct (pat_vars ps) as [ys|] eqn:Hpv; [| discriminate].
  apply pat_vars_spec in Hpv. subst ps.
  (* the body's fact, and what its relation's property says of its list *)
  rewrite Hb in Hall. inversion Hall as [|l' ls' Hl _]. simpl in Hl. destruct Hl as [vs [HPv Hm]].
  assert (HinvA : inv_fact I Q (A, vs)) by (apply (Hinv A (map PVar ys) vs); [rewrite Hb; left; reflexivity | exact HPv | exact Hm]).
  apply existsb_exists in Hex as [pa [Hpa Hpa']].
  destruct (fold_shape pa) as [[[[[[l z1] cA] xA] aA] tA]|] eqn:Hfs; [| discriminate].
  repeat rewrite andb_true_iff in Hpa'.
  destruct Hpa' as [[[[[Hla Hc] Hx'] Ha2] Ht'] Hz].
  apply Z.eqb_eq in Hc. apply String.eqb_eq in Hx'. apply String.eqb_eq in Ha2.
  destruct (pexpr_eq_dec t' tA) as [Ett|]; [| discriminate]. subst cA xA aA tA.
  apply Z.leb_le in Hz.
  destruct (fold_shape_spec _ _ _ _ _ _ _ Hfs) as [Hpab [_ _]].
  apply props_of_In in Hpa.
  pose proof (HinvA pa Hpa) as HA. unfold prop_holds in HA. rewrite Hpab in HA. cbn [pf_holds] in HA.
  apply eval_bin_some in HA as [va [vb [Hva [Hvb Hop]]]].
  (* the list is the fact's last value, both in the property and in the rule *)
  assert (HlenA : length (pvars pa) = length vs).
  { rewrite forallb_forall in Hwf. specialize (Hwf _ Hpa). unfold prop_wf in Hwf. simpl in Hwf.
    destruct (HQ _ (HPQ _ HPv)) as [ts [Hc Hv]]. unfold cols in Hc. simpl in Hc.
    destruct (find_decl D A) as [dcl|]; [| discriminate]. simpl in Hc. injection Hc as <-.
    apply andb_true_iff in Hwf as [Hwf _]. apply andb_true_iff in Hwf as [Hl _].
    apply Nat.eqb_eq in Hl. rewrite Hl. symmetry. apply check_values_length, Hv. }
  destruct (lookup_last _ _ _ Hla HlenA) as [k [w [Hvs Hw]]].
  destruct (pmatch_last s ys vs s0 Hm Hys) as [k' [w' [Hvs' Hw']]].
  rewrite Hvs in Hvs'. apply app_inj_tail in Hvs' as [_ <-].
  (* the head's last value is the same fold *)
  unfold head_val in Hhv. rewrite Hagg in Hhv.
  assert (Hha : head_args r = rev rest ++ [EFold (EVar s0) (EConst (VInt c') TInt) s1 s2 (EBin OAdd (EVar s2) t')])
    by (rewrite <- (rev_involutive (head_args r)), Hh; reflexivity).
  rewrite Hha in Hhv. destruct (eval_exprs_last _ _ _ _ Hhv) as [hv0 [hl [Hhv0 Hhl]]].
  rewrite (fold_indep s (combine (pvars pa) vs) s0 l c' s1 s2 t') in Hhl; [| rewrite Hw, Hw'; reflexivity | exact Hxa | exact Ht].
  change (snd (A, vs)) with vs in Hva, Hvb.
  rewrite Hhl in Hvb. injection Hvb as <-. simpl in Hva. injection Hva as <-.
  destruct hl as [| | n | | | | | |]; simpl in Hop; try discriminate.
  injection Hop as Hn. apply Z.leb_le in Hn.
  (* the goal: z0 <= the head's last value *)
  assert (Hlen : length (pvars pr) = length hv).
  { rewrite forallb_forall in Hwf. specialize (Hwf _ Hpr). unfold prop_wf in Hwf. simpl in Hwf.
    destruct Hq as [ts [Hc Hv]]. unfold cols in Hc.
    destruct (find_decl D (head r)) as [dcl|]; [| discriminate]. simpl in Hc. injection Hc as <-.
    apply andb_true_iff in Hwf as [Hwf _]. apply andb_true_iff in Hwf as [Hl _].
    apply Nat.eqb_eq in Hl. rewrite Hl. symmetry. apply check_values_length, Hv. }
  destruct (lookup_last _ _ _ Hsv Hlen) as [k2 [w2 [Hhv2 Hw2]]].
  rewrite Hhv0 in Hhv2. apply app_inj_tail in Hhv2 as [_ <-].
  unfold prop_holds. rewrite Hpb. simpl. rewrite Hw2. simpl.
  f_equal. f_equal. apply Z.leb_le. lia.
Qed.

Theorem rule_props_sound : forall D I r P Q s hv,
  forallb (prop_wf D) I = true -> rule_props_ok D I r = true ->
  sub P Q -> typed D Q ->
  Forall (holds P s) (body r) -> body_inv I P Q s (body r) ->
  head_val r s hv -> agg_elems I P Q r hv ->
  (exists ts, cols D (head r) = Some ts /\ check_values hv ts = true) ->
  inv_fact I Q (head r, hv).
Proof.
  intros D I r P Q s hv Hwf Hok HPQ HQ Hall Hinv Hhv Hel Hq pr Hpr. simpl in Hpr |- *.
  unfold rule_props_ok in Hok.
  destruct (check_body D [] (body r)) as [G|] eqn:Hb; try discriminate.
  rewrite forallb_forall in Hok. specialize (Hok pr (proj2 (props_of_In I (head r) pr) Hpr)).
  destruct (prove_prop D I r G pr) eqn:Hp.
  - unfold alt_ok in Hok. apply orb_true_iff in Hok as [Hok | Hok].
    + eapply agg_fold_sound; eauto.
    + eapply fold_rule_sound; eauto.
  - eapply prop_one_sound; eauto.
Qed.

(** ** Every fact of a tick *)

Lemma consequence_inv : forall D I r P Q f,
  forallb (prop_wf D) I = true -> rule_props_ok D I r = true ->
  sub P Q -> typed D Q -> (forall g, P g -> inv_fact I Q g) ->
  consequence P r f -> Q f -> inv_fact I Q f.
Proof.
  intros D I r P Q f Hwf Hok HPQ HQ HPinv Hc Hf.
  pose proof (HQ _ Hf) as Ht.
  assert (Hinv : forall s, body_inv I P Q s (body r))
    by (intros s x ps vs _ Hx _; apply HPinv, Hx).
  unfold consequence in Hc. destruct (ragg r) as [e|] eqn:Hagg.
  - destruct Hc as [k [l [[v [s [Hall [Hk Hv]]]] [_ [Hmem ->]]]]]. simpl in Ht.
    apply (rule_props_sound D I r P Q s (k ++ [list_to_value l])); auto.
    + unfold head_val. rewrite Hagg. eauto.
    + (* the list holds the aggregated values of the body's solutions *)
      unfold agg_elems. rewrite Hagg. exists k, l. split; [reflexivity |].
      intros w Hw. apply Hmem in Hw. destruct Hw as [s' [Hall' [_ Hw']]]. exists s'. auto.
  - destruct Hc as [s [vs [Hall [Hvs ->]]]]. simpl in Ht.
    apply (rule_props_sound D I r P Q s vs); auto.
    + unfold head_val. rewrite Hagg. exact Hvs.
    + unfold agg_elems. rewrite Hagg. trivial.
Qed.

(** A stratum's least model keeps the properties: the facts that satisfy them
    are already closed under its rules. *)
Lemma least_model_inv : forall D I rs B M Mf,
  forallb (prop_wf D) I = true -> (forall r, In r rs -> rule_props_ok D I r = true) ->
  neg_frozen rs -> least_model rs B M -> sub M Mf -> typed D Mf ->
  (forall f, B f -> inv_fact I Mf f) -> forall f, M f -> inv_fact I Mf f.
Proof.
  intros D I rs B M Mf Hwf Hok Hfz Hlm HMf HT HB.
  destruct Hlm as [HBM [HC [HF Hmin]]].
  set (M' := fun f => M f /\ inv_fact I Mf f).
  assert (Hnon : forall g, M g -> ~ In (fst g) (heads rs) -> M' g).
  { intros g Hg Hn. destruct (HF g Hg) as [Hb | Hh]; [split; auto | contradiction]. }
  assert (Hsub : sub M M').
  { apply Hmin.
    - intros f Hf. split; auto.
    - intros r f Hr Hc.
      assert (HcM : consequence M r f).
      { eapply consequence_transfer; [| | | exact Hc].
        + intros x ps vs _ [H _]. exact H.
        + intros x ps vs Hl Hx. apply Hnon; [exact Hx |]. simpl. eapply frozen_neg; eauto.
        + intros Ha x ps vs Hl. split; [intros [H _]; exact H |].
          intros Hx. apply Hnon; [exact Hx |]. simpl. eapply frozen_agg; eauto. }
      split; [eapply HC; eauto |].
      eapply consequence_inv; [exact Hwf | apply Hok, Hr | | exact HT | | exact Hc |].
      + intros g [Hg _]. apply HMf, Hg.
      + intros g [_ Hg]. exact Hg.
      + apply HMf. eapply HC; eauto.
    - intros f [Hf _]. apply HF, Hf. }
  intros f Hf. apply (Hsub f Hf).
Qed.

Lemma strata_model_sub : forall ss B M, strata_model ss B M -> sub B M.
Proof.
  intros ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH].
  - intros f Hf. apply HS, Hf.
  - intros f Hf. apply IH. destruct Hl as [HB _]. apply HB, Hf.
Qed.

Lemma strata_inv : forall D I ss B M, strata_model ss B M -> forall Mf,
  forallb (prop_wf D) I = true -> (forall r, In r (concat ss) -> rule_props_ok D I r = true) ->
  Forall neg_frozen ss -> sub M Mf -> typed D Mf ->
  (forall f, B f -> inv_fact I Mf f) -> forall f, M f -> inv_fact I Mf f.
Proof.
  intros D I ss B M H. induction H as [B M HS | s ss B M1 M Hl Hm IH];
    intros Mf Hwf Hok Hfz HMf HT HB f Hf.
  - apply HB, HS, Hf.
  - inversion Hfz as [|s' ss' Hfs Hfss]; subst.
    eapply IH; [exact Hwf | | exact Hfss | exact HMf | exact HT | | exact Hf].
    + intros r Hr. apply Hok. simpl. apply in_or_app. auto.
    + intros g Hg. eapply least_model_inv; [exact Hwf | | exact Hfs | exact Hl | | exact HT | exact HB | exact Hg].
      * intros r Hr. apply Hok. simpl. apply in_or_app. auto.
      * intros h Hh. apply HMf. eapply strata_model_sub; eauto.
Qed.

Lemma typed_db : forall D d, db_ok D d -> typed D (in_db d).
Proof. intros D d H f Hf. apply H, Hf. Qed.

Lemma props_ok_parts : forall p I, props_ok p I = true ->
  forallb (prop_wf (decls p)) I = true /\
  (forall r, In r (concat (strata p)) -> rule_props_ok (decls p) I r = true) /\
  (forall r, In r (next_rules p) -> rule_props_ok (decls p) I r = true).
Proof.
  unfold props_ok. intros p I H. apply andb_true_iff in H as [Hw Hr].
  rewrite forallb_forall in Hr. repeat split; auto; intros r Hin; apply Hr, in_or_app; auto.
Qed.

Lemma strata_frozen : forall D ss, strata_ok D ss -> Forall neg_frozen ss.
Proof. intros D ss H. induction H as [|s ss [_ Hf] _ IH]; constructor; auto. Qed.

Lemma state_pure : forall D I f pr, forallb (prop_wf D) I = true -> In (fst f, pr) I ->
  has_role D State f = true -> pf_pure (pbody pr) = true.
Proof.
  intros D I f pr Hwf Hin Hr. rewrite forallb_forall in Hwf. specialize (Hwf _ Hin).
  unfold prop_wf, has_role in *. simpl in Hwf.
  destruct (find_decl D (fst f)) as [d|]; try discriminate.
  apply andb_true_iff in Hwf as [_ Hp]. destruct (rrole d); try discriminate. exact Hp.
Qed.

(** One tick: if the state and the inputs satisfy the properties, then so
    does every fact of the tick, and so does the next state. The tick's facts
    [d] are the ones the strata compute from the state and the inputs (the
    [run_strata] equation pins them), so the facts a property requires are
    looked up in that tick, not in some other set; the outputs are among
    them. *)
Theorem tick_props : forall fuel p I st inp st' out,
  wf_prog p = true -> props_ok p I = true ->
  db_ok (decls p) st -> db_ok (decls p) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f, In f inp -> inv_fact I (in_db inp) f) ->
  tick fuel p st inp = Some (st', out) ->
  (forall f, In f st' -> inv_fact I (in_db st') f) /\
  exists d, run_strata fuel (strata p) (add_facts inp st) = Some d /\
    (forall f, In f out -> In f d) /\ (forall f, In f d -> inv_fact I (in_db d) f).
Proof.
  intros fuel p I st inp st' out Hwf Hok Hst Hinp Hist Hiinp Ht.
  destruct (props_ok_parts p I Hok) as [Hpw [Hnow Hnext]].
  destruct (tick_sound fuel p st inp st' out Hwf Hst Hinp Ht) as [Hst' _].
  pose proof Hwf as Hwf'. unfold wf_prog in Hwf'. repeat rewrite andb_true_iff in Hwf'.
  destruct Hwf' as [[[[Hrules _] Hnextc] Hnextw] _].
  rewrite forallb_forall in Hrules, Hnextc, Hnextw.
  rewrite tick_eq in Ht.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:Hr; try discriminate.
  injection Ht as Hst'e Hout.
  assert (Hd : db_ok (decls p) d).
  { eapply run_strata_ok; [exact Hrules | | exact Hr]. apply db_ok_add_facts; auto. }
  assert (Hm : strata_model (strata p) (in_db (add_facts inp st)) (in_db d))
    by (eapply run_strata_model; eauto using wf_strata_ok).
  assert (Hbase : sub (in_db (add_facts inp st)) (in_db d)) by (eapply strata_model_sub; eauto).
  assert (Hall : forall f, In f d -> inv_fact I (in_db d) f).
  { intros f Hf. eapply strata_inv; [exact Hm | exact Hpw | exact Hnow | | | | | exact Hf].
    - eapply strata_frozen. apply wf_strata_ok. exact Hwf.
    - intros g Hg; exact Hg.
    - apply typed_db, Hd.
    - intros g Hg. apply in_add_facts in Hg as [Hg | Hg].
      + eapply inv_fact_mono; [| apply Hiinp, Hg].
        intros h Hh. apply Hbase. apply add_facts_in. exact Hh.
      + eapply inv_fact_mono; [| apply Hist, Hg].
        intros h Hh. apply Hbase. apply add_facts_keep. exact Hh. }
  split.
  - intros f Hf. pose proof Hf as Hf0. rewrite <- Hst'e in Hf.
    apply (proj1 (apply_all_spec d (next_rules p) [])) in Hf as [[] | Hf].
    pose proof Hf as Hfm. apply in_flat_map in Hf as [r [Hrn Hfr]].
    apply (apply_rule_iff (decls p)) in Hfr; [| apply Hnextc, Hrn].
    set (Q := fun g => In g d \/ In g st').
    assert (HQ : inv_fact I Q f).
    { eapply consequence_inv; [exact Hpw | apply Hnext, Hrn | | | | exact Hfr | right; exact Hf0].
      - intros g Hg. left. exact Hg.
      - intros g [Hg | Hg]; [apply Hd, Hg | apply Hst', Hg].
      - intros g Hg. eapply inv_fact_mono; [| apply Hall, Hg]. intros h Hh. left. exact Hh. }
    assert (Hrole : has_role (decls p) State f = true).
    { eapply next_rules_state; [| exact Hfm].
      intros r' Hr'. split; [apply Hnextc, Hr' |].
      specialize (Hnextw r' Hr'). destruct (rwhen r'); congruence. }
    intros pr Hpr. eapply pf_pure_indep; [| exact (HQ pr Hpr)].
    eapply state_pure; eauto.
  - exists d. split; [reflexivity |]. split; [| exact Hall].
    intros f Hf. rewrite <- Hout, outputs_eq in Hf. apply filter_In in Hf as [Hf _]. exact Hf.
Qed.

(** ** Runs *)

(** Checking facts against properties directly (for the initial state and
    for each tick's inputs). *)
Fixpoint pats_ok (E : env) (ps : list pat) (vs : list value) : bool :=
  match ps, vs with
  | [], [] => true
  | PVar x :: ps', v :: vs' =>
      match lookup E x with Some w => value_eqb w v && pats_ok E ps' vs' | None => false end
  | PWild :: ps', _ :: vs' => pats_ok E ps' vs'
  | PConst c :: ps', v :: vs' => value_eqb c v && pats_ok E ps' vs'
  | _, _ => false
  end.

Lemma pats_ok_sound : forall E ps vs, pats_ok E ps vs = true -> Forall2 (pmatch E) ps vs.
Proof.
  intros E ps. induction ps as [|p ps IH]; intros vs H; destruct vs as [|v vs];
    simpl in H; try discriminate; [constructor | destruct p; discriminate |].
  destruct p as [x| |c].
  - destruct (lookup E x) as [w|] eqn:Hx; try discriminate. apply andb_true_iff in H as [Hw H].
    apply value_eqb_eq in Hw. subst. constructor; [exact Hx | auto].
  - constructor; [exact I | auto].
  - apply andb_true_iff in H as [Hc H]. apply value_eqb_eq in Hc. subst.
    constructor; [reflexivity | auto].
Qed.

Fixpoint pf_check (d : db) (E : env) (f : pf) : bool :=
  match f with
  | PfGuard e => match eval E e with Some (VBool true) => true | _ => false end
  | PfAtom r ps => existsb (fun g => String.eqb (fst g) r && pats_ok E ps (snd g)) d
  | PfAnd a b => pf_check d E a && pf_check d E b
  | PfOr a b => pf_check d E a || pf_check d E b
  end.

Lemma pf_check_sound : forall d E f, pf_check d E f = true -> pf_holds (in_db d) E f.
Proof.
  intros d E f. induction f as [e | r ps | a IHa b IHb | a IHa b IHb]; simpl; intros H.
  - destruct (eval E e) as [[| [|] | | | | | | |]|]; try discriminate. reflexivity.
  - apply existsb_exists in H as [[r' vs] [Hin H]]. apply andb_true_iff in H as [Hr H].
    simpl in Hr, H. apply String.eqb_eq in Hr. subst.
    exists vs. split; [exact Hin | apply pats_ok_sound, H].
  - apply andb_true_iff in H as [Ha Hb]. auto.
  - apply orb_true_iff in H as [Ha | Hb]; auto.
Qed.

Definition inv_check (I : props) (d facts : db) : bool :=
  forallb (fun f => forallb (fun pr => pf_check d (combine (pvars pr) (snd f)) (pbody pr))
                            (props_of I (fst f))) facts.

Lemma inv_check_sound : forall I d facts, inv_check I d facts = true ->
  forall f, In f facts -> inv_fact I (in_db d) f.
Proof.
  unfold inv_check, inv_fact, prop_holds. intros I d facts H f Hf pr Hpr.
  rewrite forallb_forall in H. specialize (H f Hf). rewrite forallb_forall in H.
  apply pf_check_sound. apply H. apply props_of_In. exact Hpr.
Qed.

Definition db_okb (D : list reldecl) (d : db) : bool :=
  forallb (fun f => match cols D (fst f) with Some ts => check_values (snd f) ts | None => false end) d.

Lemma db_okb_ok : forall D d, db_okb D d = true -> db_ok D d.
Proof.
  unfold db_okb, db_ok. intros D d H f Hf. rewrite forallb_forall in H. specialize (H f Hf).
  destruct (cols D (fst f)) as [ts|]; try discriminate. eauto.
Qed.

(** The states a program can reach from [init], through ticks whose inputs
    are well typed and satisfy the properties [I] (checked by [inv_check]).
    Generic: the platform's runs are [Platform.reach_ev], whose inputs are
    made from events and satisfy [I] by [Platform.inputs_inv]. *)
Inductive reach (fuel : nat) (p : prog) (I : props) (init : db) : db -> Prop :=
| reach_init : reach fuel p I init init
| reach_step : forall st inp st' out,
    reach fuel p I init st -> db_ok (decls p) inp -> inv_check I inp inp = true ->
    tick fuel p st inp = Some (st', out) -> reach fuel p I init st'.

Theorem reach_props : forall fuel p I init st,
  wf_prog p = true -> props_ok p I = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach fuel p I init st ->
  db_ok (decls p) st /\ (forall f, In f st -> inv_fact I (in_db st) f).
Proof.
  intros fuel p I init st Hwf Hok Hdb Hinit Hreach.
  induction Hreach as [| st inp st' out Hr IH Hinp Hci Ht].
  - split; [apply db_okb_ok; exact Hdb | apply inv_check_sound; exact Hinit].
  - destruct IH as [Hst Hinv]. split.
    + destruct (tick_sound fuel p st inp st' out Hwf Hst Hinp Ht) as [H _]. exact H.
    + apply (proj1 (tick_props fuel p I st inp st' out Hwf Hok Hst Hinp Hinv
                      (inv_check_sound I inp inp Hci) Ht)).
Qed.

(** And every tick taken from a reachable state: each fact of the tick (the
    facts [run_strata] computes from that state and those inputs), the outputs
    among them, satisfies the properties in that tick's facts. *)
Theorem reach_outputs : forall fuel p I init st inp st' out,
  wf_prog p = true -> props_ok p I = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach fuel p I init st -> db_ok (decls p) inp -> inv_check I inp inp = true ->
  tick fuel p st inp = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts inp st) = Some d /\
    (forall f, In f out -> In f d) /\ (forall f, In f d -> inv_fact I (in_db d) f).
Proof.
  intros fuel p I init st inp st' out Hwf Hok Hdb Hinit Hr Hinp Hci Ht.
  destruct (reach_props fuel p I init st Hwf Hok Hdb Hinit Hr) as [Hst Hinv].
  apply (proj2 (tick_props fuel p I st inp st' out Hwf Hok Hst Hinp Hinv
                  (inv_check_sound I inp inp Hci) Ht)).
Qed.
