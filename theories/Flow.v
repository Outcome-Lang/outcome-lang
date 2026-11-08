(** * Information flow: what an output can depend on.

    A labeling says, for every relation, whether the existence of its facts is
    public ("low") and which of its columns are. The checker [flow_ok] decides,
    rule by rule, that public facts and public columns are computed only from
    public facts and columns of what the rule reads, and only from string
    constants the observer may see ([ok]). Every other string constant of the
    program counts as secret.

    Main results:
    - [tick_ni]: two runs of a tick whose inputs and states agree on everything
      public produce outputs and next states that agree on everything public;
      and the two runs may be of two programs that differ only in their secret
      string constants.
    - [run_ni]: the same for whole runs, from initial states that agree on
      everything public ([init_ok] checks a program's initial facts).
    - [flow_check_sound]: what [ol] checks for an outbound message: given the
      sources a contract allows ([src_lab]), the message's facts, or one of its
      columns, are the same in both runs.

    Termination-insensitive, as usual: the theorems are about ticks that
    finish ([Termination.tick_terminates] says they do, given enough fuel).

    What the theorems do not cover:
    - Ticks that do not commit. [run] is a run in which every tick succeeds
      and its next state is kept. Outside [--sandbox], the runtime rolls a
      tick back (keeps the old state, sends nothing) when a checked outcome
      fails, when it runs out of fuel, or on a storage error; whether that
      happens can depend on secrets, and so can every later tick, which then
      starts from a different state. The guarantee is for [--sandbox], where
      fuel is unlimited and checked outcomes and ports are banned, and where
      a tick that cannot be stored stops the server instead of being dropped:
      every tick it answers commits. (Whether and when a sandboxed server
      stops is outside the theorem, as is how long a tick takes.)
    - Other starting states. [flow_check_sound] starts both runs from the
      program's initial facts. A state carried over from an earlier program,
      or from before a change of contract, is not covered: facts it holds
      may have been computed under other labels. *)

From Stdlib Require Import String List Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics.
Import ListNotations.

(** ** Labelings and views *)

Record rlab : Type := mkRlab { lrow : bool; lcols : list bool }.

(** An input relation can hold the facts of many elements (a form's fields, a
    path's segments), told apart by one key column. Its label can then be
    given per element: [pparts] for the facts whose key is a given value,
    [pdef] for every other fact. Other relations have one label, [pdef]. *)
Record plab : Type := mkPlab { pkey : option nat; pparts : list (value * rlab); pdef : rlab }.

Definition labeling := list (rel * plab).

Definition high : rlab := mkRlab false [].

(** A relation the labeling does not mention is secret. *)
Definition plab_of (L : labeling) (r : rel) : plab :=
  match lookup L r with Some p => p | None => mkPlab None [] high end.

(** The label of a relation that is not split by a key. *)
Definition lab_of (L : labeling) (r : rel) : rlab := pdef (plab_of L r).

Fixpoint part_find (v : value) (ps : list (value * rlab)) : option rlab :=
  match ps with
  | [] => None
  | (w, l) :: ps' => if value_eqb w v then Some l else part_find v ps'
  end.

(** The label of a fact with columns [vs]: its element's, by its key. *)
Definition lab_vals (p : plab) (vs : list value) : rlab :=
  match pkey p with
  | None => pdef p
  | Some k => match part_find (nth k vs VUnit) (pparts p) with Some l => l | None => pdef p end
  end.

Definition lab_fact (L : labeling) (f : fact) : rlab := lab_vals (plab_of L (fst f)) (snd f).

Definition hd_lab (cs : list bool) : bool := match cs with [] => false | c :: _ => c end.
Definition tl_lab (cs : list bool) : list bool := match cs with [] => [] | _ :: cs' => cs' end.

Fixpoint drop_lab (n : nat) (cs : list bool) : list bool :=
  match n with O => cs | S n' => drop_lab n' (tl_lab cs) end.

(** A fact's public columns, with the others blanked out. *)
Fixpoint mask (cs : list bool) (vs : list value) : list value :=
  match vs with
  | [] => []
  | v :: vs' => (if hd_lab cs then v else VUnit) :: mask (tl_lab cs) vs'
  end.

(** What an observer sees of a fact: nothing, if its existence is secret. *)
Definition view (L : labeling) (f : fact) : option fact :=
  if lrow (lab_fact L f) then Some (fst f, mask (lcols (lab_fact L f)) (snd f)) else None.

(** Every public fact of [P] looks like one of [Q]. *)
Definition vsub (L : labeling) (P Q : fset) : Prop :=
  forall f, P f -> lrow (lab_fact L f) = true -> exists g, Q g /\ view L g = view L f.

Definition veq (L : labeling) (P Q : fset) : Prop := vsub L P Q /\ vsub L Q P.

(** The same, for the facts of one relation. *)
Definition vsub_on (L : labeling) (x : rel) (P Q : fset) : Prop :=
  forall f, P f -> fst f = x -> lrow (lab_fact L f) = true -> exists g, Q g /\ view L g = view L f.

(** ** Secret constants

    A constant is public when every string in it is one the observer may see. *)

Fixpoint const_low (ok : string -> bool) (v : value) : bool :=
  match v with
  | VStr s => ok s
  | VPair a b | VCons a b => const_low ok a && const_low ok b
  | VInl a | VInr a => const_low ok a
  | _ => true
  end.

(** Two programs are related when they differ only in secret constants. *)
Definition lit_rel (ok : string -> bool) (v w : value) : bool :=
  value_eqb v w || (negb (const_low ok v) && negb (const_low ok w)).

Definition unop_eq_dec : forall a b : unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition binop_eq_dec : forall a b : binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition unop_eqb (a b : unop) : bool := if unop_eq_dec a b then true else false.
Definition binop_eqb (a b : binop) : bool := if binop_eq_dec a b then true else false.

Fixpoint expr_rel (ok : string -> bool) (e1 e2 : expr) : bool :=
  match e1, e2 with
  | EVar x, EVar y => String.eqb x y
  | EConst v t, EConst w u => ty_eqb t u && lit_rel ok v w
  | EUn o a, EUn o' a' => unop_eqb o o' && expr_rel ok a a'
  | EBin o a b, EBin o' a' b' => binop_eqb o o' && expr_rel ok a a' && expr_rel ok b b'
  | EPair a b, EPair a' b' => expr_rel ok a a' && expr_rel ok b b'
  | EFst a, EFst a' => expr_rel ok a a'
  | ESnd a, ESnd a' => expr_rel ok a a'
  | EInl t a, EInl t' a' => ty_eqb t t' && expr_rel ok a a'
  | EInr t a, EInr t' a' => ty_eqb t t' && expr_rel ok a a'
  | ECase a x l y r, ECase a' x' l' y' r' =>
      expr_rel ok a a' && String.eqb x x' && expr_rel ok l l' && String.eqb y y' && expr_rel ok r r'
  | EIf c a b, EIf c' a' b' => expr_rel ok c c' && expr_rel ok a a' && expr_rel ok b b'
  | ELet x a b, ELet x' a' b' => String.eqb x x' && expr_rel ok a a' && expr_rel ok b b'
  | ENil t, ENil t' => ty_eqb t t'
  | ECons h t, ECons h' t' => expr_rel ok h h' && expr_rel ok t t'
  | EFold l i x acc b, EFold l' i' x' acc' b' =>
      expr_rel ok l l' && expr_rel ok i i' && String.eqb x x' && String.eqb acc acc' && expr_rel ok b b'
  | _, _ => false
  end.

Fixpoint exprs_rel (ok : string -> bool) (es1 es2 : list expr) : bool :=
  match es1, es2 with
  | [], [] => true
  | e1 :: es1', e2 :: es2' => expr_rel ok e1 e2 && exprs_rel ok es1' es2'
  | _, _ => false
  end.

Definition pat_rel (ok : string -> bool) (p1 p2 : pat) : bool :=
  match p1, p2 with
  | PVar x, PVar y => String.eqb x y
  | PWild, PWild => true
  | PConst v, PConst w => lit_rel ok v w
  | _, _ => false
  end.

Fixpoint pats_rel (ok : string -> bool) (ps1 ps2 : list pat) : bool :=
  match ps1, ps2 with
  | [], [] => true
  | p1 :: ps1', p2 :: ps2' => pat_rel ok p1 p2 && pats_rel ok ps1' ps2'
  | _, _ => false
  end.

Definition lit_rel_l (ok : string -> bool) (l1 l2 : literal) : bool :=
  match l1, l2 with
  | LPos x ps, LPos y qs => String.eqb x y && pats_rel ok ps qs
  | LNeg x ps, LNeg y qs => String.eqb x y && pats_rel ok ps qs
  | LBind x e, LBind y e' => String.eqb x y && expr_rel ok e e'
  | LGuard e, LGuard e' => expr_rel ok e e'
  | LIn x e, LIn y e' => String.eqb x y && expr_rel ok e e'
  | _, _ => false
  end.

Fixpoint lits_rel (ok : string -> bool) (ls1 ls2 : list literal) : bool :=
  match ls1, ls2 with
  | [], [] => true
  | l1 :: ls1', l2 :: ls2' => lit_rel_l ok l1 l2 && lits_rel ok ls1' ls2'
  | _, _ => false
  end.

Definition when_eqb (a b : when) : bool :=
  match a, b with Now, Now | Next, Next => true | _, _ => false end.

Definition rule_rel (ok : string -> bool) (r1 r2 : rule) : bool :=
  String.eqb (head r1) (head r2) && exprs_rel ok (head_args r1) (head_args r2)
  && when_eqb (rwhen r1) (rwhen r2) && lits_rel ok (body r1) (body r2)
  && match ragg r1, ragg r2 with
     | None, None => true
     | Some e1, Some e2 => expr_rel ok e1 e2
     | _, _ => false
     end.

Fixpoint rules_rel (ok : string -> bool) (rs1 rs2 : list rule) : bool :=
  match rs1, rs2 with
  | [], [] => true
  | r1 :: rs1', r2 :: rs2' => rule_rel ok r1 r2 && rules_rel ok rs1' rs2'
  | _, _ => false
  end.

Fixpoint strata_rel (ok : string -> bool) (ss1 ss2 : list (list rule)) : bool :=
  match ss1, ss2 with
  | [], [] => true
  | s1 :: ss1', s2 :: ss2' => rules_rel ok s1 s2 && strata_rel ok ss1' ss2'
  | _, _ => false
  end.

Definition reldecl_eq_dec : forall a b : reldecl, {a = b} + {a <> b}.
Proof.
  decide equality; [ decide equality | apply list_eq_dec, ty_eq_dec | apply string_dec ].
Defined.

Definition prog_rel (ok : string -> bool) (p1 p2 : prog) : bool :=
  (if list_eq_dec reldecl_eq_dec (decls p1) (decls p2) then true else false)
  && strata_rel ok (strata p1) (strata p2) && rules_rel ok (next_rules p1) (next_rules p2).

(** ** The checker *)

(** Whether an expression is public, given which variables are. Variables
    bound inside the expression take public values from public parts. *)
Fixpoint low_e (ok : string -> bool) (Lv : list (string * bool)) (e : expr) : bool :=
  match e with
  | EVar x => match lookup Lv x with Some b => b | None => false end
  | EConst v _ => const_low ok v
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => low_e ok Lv a
  | EBin _ a b | EPair a b | ECons a b => low_e ok Lv a && low_e ok Lv b
  | ECase a x l y r => low_e ok Lv a && low_e ok ((x, true) :: Lv) l && low_e ok ((y, true) :: Lv) r
  | EIf c a b => low_e ok Lv c && low_e ok Lv a && low_e ok Lv b
  | ELet x a b => low_e ok Lv a && low_e ok ((x, true) :: Lv) b
  | ENil _ => true
  | EFold l i x acc b => low_e ok Lv l && low_e ok Lv i && low_e ok ((x, true) :: (acc, true) :: Lv) b
  end.

Fixpoint meet_cols (a b : list bool) : list bool :=
  match a, b with
  | x :: a', y :: b' => (x && y) :: meet_cols a' b'
  | _, _ => []
  end.

Definition rlab_meet (a b : rlab) : rlab := mkRlab (lrow a && lrow b) (meet_cols (lcols a) (lcols b)).

(** What an atom reads of a relation: the facts of the element its pattern
    names with a public constant in the key column, or else (it may read any
    element's facts) what every element's label allows. *)
Definition atom_lab (ok : string -> bool) (p : plab) (ps : list pat) : rlab :=
  match pkey p with
  | None => pdef p
  | Some k =>
      match nth k ps PWild with
      | PConst c =>
          if const_low ok c then match part_find c (pparts p) with Some l => l | None => pdef p end
          else fold_left rlab_meet (map snd (pparts p)) (pdef p)
      | _ => fold_left rlab_meet (map snd (pparts p)) (pdef p)
      end
  end.

(** A positive atom of a rule whose facts are public: everything it compares
    (constants, variables seen before) must be public. A variable it binds is
    as public as its column. *)
Fixpoint pats_flow (ok : string -> bool) (cs : list bool) (Lv : list (string * bool)) (ps : list pat)
  : option (list (string * bool)) :=
  match ps with
  | [] => Some Lv
  | p :: ps' =>
      match p with
      | PWild => pats_flow ok (tl_lab cs) Lv ps'
      | PConst v => if hd_lab cs && const_low ok v then pats_flow ok (tl_lab cs) Lv ps' else None
      | PVar x =>
          match lookup Lv x with
          | Some b => if hd_lab cs && b then pats_flow ok (tl_lab cs) Lv ps' else None
          | None => pats_flow ok (tl_lab cs) ((x, hd_lab cs) :: Lv) ps'
          end
      end
  end.

(** A negated atom: whether a fact matches must be decided by public columns. *)
Fixpoint neg_flow (ok : string -> bool) (cs : list bool) (Lv : list (string * bool)) (ps : list pat) : bool :=
  match ps with
  | [] => true
  | p :: ps' =>
      match p with
      | PWild => true
      | PConst v => hd_lab cs && const_low ok v
      | PVar x => hd_lab cs && match lookup Lv x with Some b => b | None => false end
      end && neg_flow ok (tl_lab cs) Lv ps'
  end.

Fixpoint body_flow (ok : string -> bool) (L : labeling) (Lv : list (string * bool)) (ls : list literal)
  : option (list (string * bool)) :=
  match ls with
  | [] => Some Lv
  | l :: ls' =>
      match l with
      | LPos x ps =>
          let lx := atom_lab ok (plab_of L x) ps in
          if lrow lx then
            match pats_flow ok (lcols lx) Lv ps with
            | Some Lv' => body_flow ok L Lv' ls'
            | None => None
            end
          else None
      | LNeg x ps =>
          let lx := atom_lab ok (plab_of L x) ps in
          if lrow lx && neg_flow ok (lcols lx) Lv ps then body_flow ok L Lv ls' else None
      | LBind x e => body_flow ok L ((x, low_e ok Lv e) :: Lv) ls'
      | LGuard e => if low_e ok Lv e then body_flow ok L Lv ls' else None
      (* how many solutions there are, and their values, come from the list:
         like a guard's condition, it must be public *)
      | LIn x e => if low_e ok Lv e then body_flow ok L ((x, true) :: Lv) ls' else None
      end
  end.

Fixpoint args_flow (ok : string -> bool) (cs : list bool) (Lv : list (string * bool)) (es : list expr) : bool :=
  match es with
  | [] => true
  | e :: es' => (negb (hd_lab cs) || low_e ok Lv e) && args_flow ok (tl_lab cs) Lv es'
  end.

(** An aggregate's list is public only if its whole group key is. *)
Definition head_flow (ok : string -> bool) (cs : list bool) (Lv : list (string * bool)) (r : rule) : bool :=
  args_flow ok cs Lv (head_args r)
  && match ragg r with
     | None => true
     | Some e =>
         negb (hd_lab (drop_lab (length (head_args r)) cs))
         || (forallb (low_e ok Lv) (head_args r) && low_e ok Lv e)
     end.

(** A rule's head is a relation with one label. A rule whose facts are
    secret needs nothing more; otherwise its body may only read public facts
    and decide on public values, and each public column of its head must be
    computed from public values. *)
Definition rule_flow (ok : string -> bool) (L : labeling) (r : rule) : bool :=
  let lh := lab_of L (head r) in
  match pkey (plab_of L (head r)) with Some _ => false | None => true end
  && (negb (lrow lh)
      || match body_flow ok L [] (body r) with
         | Some Lv => head_flow ok (lcols lh) Lv r
         | None => false
         end).

(** A key column is a string or integer column, public in each element's
    label (an element is named by its key). *)
Definition lab_wf (D : list reldecl) (L : labeling) : bool :=
  forallb (fun rp =>
    match pkey (snd rp) with
    | None => true
    | Some k =>
        match cols D (fst rp) with
        | Some ts => match nth k ts TUnit with TStr | TInt => true | _ => false end
        | None => false
        end
        && forallb (fun pl => nth k (lcols (snd pl)) false) (pparts (snd rp))
    end) L.

Definition flow_ok (ok : string -> bool) (L : labeling) (p : prog) : bool :=
  lab_wf (decls p) L && forallb (rule_flow ok L) (concat (strata p)) && forallb (rule_flow ok L) (next_rules p).

(** ** Expressions *)

Definition agreeL (Lv : list (string * bool)) (E1 E2 : env) : Prop :=
  forall x, lookup Lv x = Some true -> lookup E1 x = lookup E2 x.

Definition domL (Lv : list (string * bool)) (E : env) : Prop :=
  forall x, lookup Lv x = None <-> lookup E x = None.

Lemma agreeL_cons : forall Lv E1 E2 x b v1 v2,
  agreeL Lv E1 E2 -> (b = true -> v1 = v2) -> agreeL ((x, b) :: Lv) ((x, v1) :: E1) ((x, v2) :: E2).
Proof.
  unfold agreeL. simpl. intros Lv E1 E2 x b v1 v2 HA Hb y Hy.
  destruct (String.eqb y x); auto. inversion Hy; subst. rewrite Hb; auto.
Qed.

Lemma domL_cons : forall Lv E x b v, domL Lv E -> domL ((x, b) :: Lv) ((x, v) :: E).
Proof.
  unfold domL. simpl. intros Lv E x b v HD y.
  destruct (String.eqb y x); [split; discriminate | auto].
Qed.

Lemma agreeL_sym : forall Lv E1 E2, agreeL Lv E1 E2 -> agreeL Lv E2 E1.
Proof. unfold agreeL. intros Lv E1 E2 H x Hx. symmetry. auto. Qed.

Lemma lit_rel_low : forall ok v w, lit_rel ok v w = true -> const_low ok v = true -> v = w.
Proof.
  unfold lit_rel. intros ok v w H Hv. rewrite Hv in H. simpl in H.
  rewrite orb_false_r in H. apply value_eqb_eq. exact H.
Qed.

Lemma lit_rel_same_low : forall ok v w, lit_rel ok v w = true -> const_low ok v = const_low ok w.
Proof.
  unfold lit_rel. intros ok v w H. apply orb_true_iff in H as [H | H].
  - apply value_eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1, H2. congruence.
Qed.

Lemma lit_rel_sym : forall ok v w, lit_rel ok v w = true -> lit_rel ok w v = true.
Proof.
  unfold lit_rel. intros ok v w H. apply orb_true_iff in H as [H | H].
  - apply value_eqb_eq in H. subst. rewrite value_eqb_refl. reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite H1, H2, orb_true_r. reflexivity.
Qed.

Lemma unop_eqb_eq : forall a b, unop_eqb a b = true -> a = b.
Proof. unfold unop_eqb. intros a b. destruct (unop_eq_dec a b); congruence. Qed.
Lemma binop_eqb_eq : forall a b, binop_eqb a b = true -> a = b.
Proof. unfold binop_eqb. intros a b. destruct (binop_eq_dec a b); congruence. Qed.
Lemma unop_eqb_refl : forall a, unop_eqb a a = true.
Proof. unfold unop_eqb. intros a. destruct (unop_eq_dec a a); congruence. Qed.
Lemma binop_eqb_refl : forall a, binop_eqb a a = true.
Proof. unfold binop_eqb. intros a. destruct (binop_eq_dec a a); congruence. Qed.

Ltac split_bools :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
  | H : ty_eqb _ _ = true |- _ => apply ty_eqb_eq in H; subst
  | H : unop_eqb _ _ = true |- _ => apply unop_eqb_eq in H; subst
  | H : binop_eqb _ _ = true |- _ => apply binop_eqb_eq in H; subst
  end.

Ltac ih_rw :=
  match goal with
  | IH : forall e2 Lv E1 E2, low_e ?o Lv ?a = true -> expr_rel ?o ?a e2 = true ->
           agreeL Lv E1 E2 -> eval E1 ?a = eval E2 e2,
    H1 : low_e ?o ?Lv ?a = true, H2 : expr_rel ?o ?a ?b = true, HA : agreeL ?Lv ?E1 ?E2
    |- context [eval ?E1 ?a] =>
      rewrite (IH b Lv E1 E2 H1 H2 HA)
  end.

Ltac ih_bind :=
  match goal with
  | IH : forall e2 Lv E1 E2, low_e ?o Lv ?a = true -> expr_rel ?o ?a e2 = true ->
           agreeL Lv E1 E2 -> eval E1 ?a = eval E2 e2,
    H2 : expr_rel ?o ?a ?b = true |- eval _ ?a = eval _ ?b =>
      eapply IH; [eassumption | exact H2 | repeat (apply agreeL_cons; [| intros; reflexivity]); assumption]
  end.

(** A public expression evaluates the same in both runs, and in both programs. *)
Lemma low_eval : forall ok e1 e2 Lv E1 E2,
  low_e ok Lv e1 = true -> expr_rel ok e1 e2 = true -> agreeL Lv E1 E2 ->
  eval E1 e1 = eval E2 e2.
Proof.
  intros ok e1. induction e1; intros e2 Lv E1 E2 Hl Hr HA; destruct e2; simpl in Hr;
    try discriminate; split_bools; simpl in Hl |- *; split_bools;
    try (repeat ih_rw; reflexivity).
  - match type of Hl with context [lookup Lv ?y] =>
      destruct (lookup Lv y) as [[]|] eqn:Hx; try discriminate; apply HA; exact Hx end.
  - f_equal. apply (lit_rel_low ok); auto.
  - repeat ih_rw.
    match goal with |- match eval ?E ?a with _ => _ end = _ => destruct (eval E a) as [[]|] end;
      try reflexivity; ih_bind.
  - repeat ih_rw.
    match goal with |- match eval ?E ?a with _ => _ end = _ => destruct (eval E a) end;
      try reflexivity; ih_bind.
  - repeat ih_rw.
    match goal with |- match eval ?E ?a with _ => _ end = _ => destruct (eval E a) as [vl|] end;
      [| reflexivity].
    match goal with |- match eval ?E ?a with _ => _ end = _ => destruct (eval E a) as [vi|] end;
      [| reflexivity].
    induction vl; try reflexivity.
    simpl. rewrite IHvl2.
    match goal with |- match ?g with _ => _ end = _ => destruct g end; [| reflexivity].
    ih_bind.
Qed.

Lemma low_eval_exprs : forall ok es1 es2 Lv E1 E2,
  forallb (low_e ok Lv) es1 = true -> exprs_rel ok es1 es2 = true -> agreeL Lv E1 E2 ->
  eval_exprs E1 es1 = eval_exprs E2 es2.
Proof.
  intros ok es1. induction es1 as [|e es IH]; intros es2 Lv E1 E2 Hl Hr HA;
    destruct es2 as [|e' es']; simpl in *; try discriminate; auto.
  split_bools. erewrite (low_eval ok e e'), (IH es'); eauto.
Qed.

(** Related expressions have the same public parts. *)
Lemma low_e_rel : forall ok e1 e2 Lv, expr_rel ok e1 e2 = true -> low_e ok Lv e1 = low_e ok Lv e2.
Proof.
  intros ok e1. induction e1; intros e2 Lv Hr; destruct e2; simpl in Hr; try discriminate;
    split_bools; simpl; try reflexivity;
    repeat match goal with
    | IH : forall e2 Lv, expr_rel ok ?a e2 = true -> low_e ok Lv ?a = low_e ok Lv e2,
      H : expr_rel ok ?a ?b = true |- _ => rewrite !(IH b) by exact H; clear H
    end; try reflexivity.
  apply lit_rel_same_low. assumption.
Qed.

Lemma expr_rel_sym : forall ok e1 e2, expr_rel ok e1 e2 = true -> expr_rel ok e2 e1 = true.
Proof.
  intros ok e1. induction e1; intros e2 Hr; destruct e2; simpl in Hr; try discriminate;
    split_bools; simpl;
    repeat rewrite String.eqb_refl; repeat rewrite ty_eqb_refl;
    repeat rewrite unop_eqb_refl; repeat rewrite binop_eqb_refl;
    repeat match goal with
    | IH : forall e2, expr_rel ok ?a e2 = true -> expr_rel ok e2 ?a = true,
      H : expr_rel ok ?a ?b = true |- _ => rewrite (IH b H); clear H
    end; simpl; auto.
  apply lit_rel_sym. assumption.
Qed.

(** ** Related programs: symmetry, and the checker gives the same answer *)

Lemma exprs_rel_sym : forall ok es1 es2, exprs_rel ok es1 es2 = true -> exprs_rel ok es2 es1 = true.
Proof.
  intros ok es1. induction es1; intros es2 H; destruct es2; simpl in *; try discriminate; auto.
  split_bools. rewrite expr_rel_sym, IHes1; auto.
Qed.

Lemma pats_rel_sym : forall ok ps1 ps2, pats_rel ok ps1 ps2 = true -> pats_rel ok ps2 ps1 = true.
Proof.
  intros ok ps1. induction ps1 as [|p ps IH]; intros ps2 H; destruct ps2 as [|q qs]; simpl in *;
    try discriminate; auto.
  apply andb_true_iff in H as [Hp Hps]. rewrite (IH qs Hps), andb_true_r.
  destruct p, q; simpl in *; try discriminate; auto.
  - apply String.eqb_eq in Hp. subst. apply String.eqb_refl.
  - apply lit_rel_sym. auto.
Qed.

Lemma lits_rel_sym : forall ok ls1 ls2, lits_rel ok ls1 ls2 = true -> lits_rel ok ls2 ls1 = true.
Proof.
  intros ok ls1. induction ls1 as [|l ls IH]; intros ls2 H; destruct ls2 as [|l2 ls2]; simpl in *;
    try discriminate; auto.
  apply andb_true_iff in H as [Hl Hls]. rewrite (IH ls2 Hls), andb_true_r.
  destruct l, l2; simpl in *; try discriminate; split_bools; rewrite ?String.eqb_refl; simpl;
    auto using pats_rel_sym, expr_rel_sym.
Qed.

Lemma rule_rel_sym : forall ok r1 r2, rule_rel ok r1 r2 = true -> rule_rel ok r2 r1 = true.
Proof.
  unfold rule_rel. intros ok r1 r2 H.
  apply andb_true_iff in H as [H Hagg]. apply andb_true_iff in H as [H Hb].
  apply andb_true_iff in H as [H Hw]. apply andb_true_iff in H as [Hh Ha].
  apply String.eqb_eq in Hh. rewrite Hh, String.eqb_refl, exprs_rel_sym, lits_rel_sym by auto. simpl.
  destruct (rwhen r1), (rwhen r2); try discriminate; simpl;
  destruct (ragg r1), (ragg r2); try discriminate; auto using expr_rel_sym.
Qed.

Lemma pats_flow_rel : forall ok ps1 ps2 cs Lv,
  pats_rel ok ps1 ps2 = true -> pats_flow ok cs Lv ps1 = pats_flow ok cs Lv ps2.
Proof.
  intros ok ps1. induction ps1 as [|p ps IH]; intros ps2 cs Lv H; destruct ps2 as [|q qs]; simpl in *;
    try discriminate; auto.
  apply andb_true_iff in H as [Hp Hps].
  destruct p as [x| |c], q as [y| |c']; simpl in *; try discriminate.
  - apply String.eqb_eq in Hp. subst.
    destruct (lookup Lv y) as [b|]; [destruct (hd_lab cs && b)|]; auto.
  - auto.
  - rewrite (lit_rel_same_low ok c c' Hp). destruct (hd_lab cs && const_low ok c'); auto.
Qed.

Lemma neg_flow_rel : forall ok ps1 ps2 cs Lv,
  pats_rel ok ps1 ps2 = true -> neg_flow ok cs Lv ps1 = neg_flow ok cs Lv ps2.
Proof.
  intros ok ps1. induction ps1 as [|p ps IH]; intros ps2 cs Lv H; destruct ps2 as [|q qs]; simpl in *;
    try discriminate; auto.
  apply andb_true_iff in H as [Hp Hps]. rewrite (IH qs _ _ Hps).
  destruct p as [x| |c], q as [y| |c']; simpl in *; try discriminate; auto.
  - apply String.eqb_eq in Hp. subst. reflexivity.
  - rewrite (lit_rel_same_low ok c c' Hp). reflexivity.
Qed.

Lemma pats_rel_nth : forall ok ps qs k, pats_rel ok ps qs = true ->
  pat_rel ok (nth k ps PWild) (nth k qs PWild) = true.
Proof.
  intros ok ps. induction ps as [|p ps IH]; intros qs k H; destruct qs as [|q qs]; simpl in *;
    try discriminate.
  - destruct k; reflexivity.
  - apply andb_true_iff in H as [Hp Hps]. destruct k; auto.
Qed.

(** Related atoms read the same elements. *)
Lemma atom_lab_rel : forall ok p ps qs, pats_rel ok ps qs = true -> atom_lab ok p ps = atom_lab ok p qs.
Proof.
  intros ok p ps qs H. unfold atom_lab. destruct (pkey p) as [k|]; auto.
  pose proof (pats_rel_nth ok ps qs k H) as Hk.
  destruct (nth k ps PWild) as [x| |c], (nth k qs PWild) as [y| |c']; simpl in Hk; try discriminate; auto.
  rewrite (lit_rel_same_low ok c c' Hk).
  destruct (const_low ok c') eqn:Hl; auto.
  rewrite (lit_rel_low ok c c' Hk) by (rewrite (lit_rel_same_low ok c c' Hk); exact Hl). reflexivity.
Qed.

Lemma body_flow_rel : forall ok L ls1 ls2 Lv,
  lits_rel ok ls1 ls2 = true -> body_flow ok L Lv ls1 = body_flow ok L Lv ls2.
Proof.
  intros ok L ls1. induction ls1 as [|l ls IH]; intros ls2 Lv H; destruct ls2 as [|l2 ls2]; simpl in *;
    try discriminate; auto.
  apply andb_true_iff in H as [Hl Hls].
  destruct l as [x ps | x ps | x e | e | x e], l2 as [y qs | y qs | y e' | e' | y e']; simpl in *; try discriminate.
  - apply andb_true_iff in Hl as [Hx Hp]. apply String.eqb_eq in Hx. subst y.
    rewrite (pats_flow_rel ok ps qs), (atom_lab_rel ok (plab_of L x) ps qs) by auto.
    destruct (lrow (atom_lab ok (plab_of L x) qs)); auto.
    destruct (pats_flow ok (lcols (atom_lab ok (plab_of L x) qs)) Lv qs); auto.
  - apply andb_true_iff in Hl as [Hx Hp]. apply String.eqb_eq in Hx. subst y.
    rewrite (neg_flow_rel ok ps qs), (atom_lab_rel ok (plab_of L x) ps qs) by auto.
    destruct (lrow (atom_lab ok (plab_of L x) qs) && neg_flow ok (lcols (atom_lab ok (plab_of L x) qs)) Lv qs); auto.
  - apply andb_true_iff in Hl as [Hx He]. apply String.eqb_eq in Hx. subst y.
    rewrite (low_e_rel ok e e') by auto. auto.
  - rewrite (low_e_rel ok e e') by auto. destruct (low_e ok Lv e'); auto.
  - apply andb_true_iff in Hl as [Hx He]. apply String.eqb_eq in Hx. subst y.
    rewrite (low_e_rel ok e e') by auto. destruct (low_e ok Lv e'); auto.
Qed.

Lemma args_flow_rel : forall ok es1 es2 cs Lv,
  exprs_rel ok es1 es2 = true -> args_flow ok cs Lv es1 = args_flow ok cs Lv es2.
Proof.
  intros ok es1. induction es1 as [|e es IH]; intros es2 cs Lv H; destruct es2 as [|e2 es2];
    simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [He Hes]. rewrite (low_e_rel ok e e2), (IH es2) by auto. reflexivity.
Qed.

Lemma forallb_low_rel : forall ok es1 es2 Lv,
  exprs_rel ok es1 es2 = true -> forallb (low_e ok Lv) es1 = forallb (low_e ok Lv) es2.
Proof.
  intros ok es1. induction es1 as [|e es IH]; intros es2 Lv H; destruct es2 as [|e2 es2];
    simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [He Hes]. rewrite (low_e_rel ok e e2), (IH es2) by auto. reflexivity.
Qed.

Lemma exprs_rel_length : forall ok es1 es2, exprs_rel ok es1 es2 = true -> length es1 = length es2.
Proof.
  intros ok es1. induction es1; intros es2 H; destruct es2; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [_ H]. f_equal. auto.
Qed.

Lemma rule_rel_parts : forall ok r1 r2, rule_rel ok r1 r2 = true ->
  head r1 = head r2 /\ exprs_rel ok (head_args r1) (head_args r2) = true /\
  rwhen r1 = rwhen r2 /\ lits_rel ok (body r1) (body r2) = true /\
  match ragg r1, ragg r2 with
  | None, None => True
  | Some e1, Some e2 => expr_rel ok e1 e2 = true
  | _, _ => False
  end.
Proof.
  unfold rule_rel. intros ok r1 r2 H.
  apply andb_true_iff in H as [H Hagg]. apply andb_true_iff in H as [H Hb].
  apply andb_true_iff in H as [H Hw]. apply andb_true_iff in H as [Hh Ha].
  apply String.eqb_eq in Hh. repeat split; auto.
  - destruct (rwhen r1), (rwhen r2); try discriminate; auto.
  - destruct (ragg r1), (ragg r2); try discriminate; auto.
Qed.

Lemma rule_flow_rel : forall ok L r1 r2,
  rule_rel ok r1 r2 = true -> rule_flow ok L r1 = rule_flow ok L r2.
Proof.
  intros ok L r1 r2 H. destruct (rule_rel_parts ok r1 r2 H) as [Hh [Ha [_ [Hb Hagg]]]].
  unfold rule_flow, head_flow.
  rewrite Hh, (body_flow_rel ok L (body r1) (body r2)) by auto.
  destruct (lrow (lab_of L (head r2))); simpl; auto.
  destruct (body_flow ok L [] (body r2)) as [Lv|]; auto.
  rewrite (args_flow_rel ok (head_args r1) (head_args r2)), (exprs_rel_length ok (head_args r1) (head_args r2)),
    (forallb_low_rel ok (head_args r1) (head_args r2)) by auto.
  destruct (ragg r1), (ragg r2); try contradiction; auto.
  rewrite (low_e_rel ok e e0) by auto. reflexivity.
Qed.

(** ** Masks *)

Lemma mask_length : forall cs vs, length (mask cs vs) = length vs.
Proof. intros cs vs. revert cs. induction vs; intros cs; simpl; auto. Qed.

Lemma mask_cons_inv : forall cs v1 vs1 v2 vs2,
  mask cs (v1 :: vs1) = mask cs (v2 :: vs2) ->
  (hd_lab cs = true -> v1 = v2) /\ mask (tl_lab cs) vs1 = mask (tl_lab cs) vs2.
Proof.
  simpl. intros cs v1 vs1 v2 vs2 H. injection H as Hv Hvs. split; auto.
  intros Hc. rewrite Hc in Hv. exact Hv.
Qed.

Lemma mask_app : forall cs a b, mask cs (a ++ b) = mask cs a ++ mask (drop_lab (length a) cs) b.
Proof. intros cs a. revert cs. induction a; intros cs b; simpl; auto. rewrite IHa. reflexivity. Qed.

(** ** Patterns *)

Lemma pats_ni : forall ok ps1 ps2 cs Lv Lv' E1 E2 E1' vs1 vs2,
  pats_rel ok ps1 ps2 = true -> pats_flow ok cs Lv ps1 = Some Lv' ->
  agreeL Lv E1 E2 -> domL Lv E1 -> domL Lv E2 ->
  mask cs vs1 = mask cs vs2 ->
  match_pats E1 ps1 vs1 = Some E1' ->
  exists E2', match_pats E2 ps2 vs2 = Some E2' /\ agreeL Lv' E1' E2' /\ domL Lv' E1' /\ domL Lv' E2'.
Proof.
  intros ok ps1. induction ps1 as [|p ps IH];
    intros ps2 cs Lv Lv' E1 E2 E1' vs1 vs2 Hr Hf HA HD1 HD2 Hm Hmp;
    destruct ps2 as [|q qs]; simpl in Hr; try discriminate.
  - destruct vs1 as [|v1 vs1]; [| simpl in Hmp; discriminate].
    destruct vs2 as [|v2 vs2]; [| simpl in Hm; discriminate].
    simpl in Hf, Hmp. inversion Hf; inversion Hmp; subst. exists E2. simpl. auto.
  - apply andb_true_iff in Hr as [Hpq Hr].
    destruct vs1 as [|v1 vs1]; [simpl in Hmp; discriminate |].
    destruct vs2 as [|v2 vs2]; [simpl in Hm; discriminate |].
    destruct (mask_cons_inv _ _ _ _ _ Hm) as [Hv Hms].
    destruct p as [x| |c]; destruct q as [y| |c']; simpl in Hpq; try discriminate.
    + apply String.eqb_eq in Hpq; subst y. simpl in Hf, Hmp |- *.
      destruct (lookup Lv x) as [b|] eqn:HLx.
      * destruct (hd_lab cs && b) eqn:Hcb; try discriminate.
        apply andb_true_iff in Hcb as [Hc Hb]; subst b.
        destruct (lookup E1 x) as [w|] eqn:HE1;
          [| apply HD1 in HE1; congruence].
        destruct (value_eqb w v1) eqn:Hw; try discriminate. apply value_eqb_eq in Hw; subst w.
        rewrite <- (HA x HLx), HE1, <- (Hv Hc), value_eqb_refl.
        eapply IH; eauto.
      * assert (H1 : lookup E1 x = None) by (apply HD1; auto).
        assert (H2 : lookup E2 x = None) by (apply HD2; auto).
        rewrite H1 in Hmp. rewrite H2.
        eapply IH; eauto using agreeL_cons, domL_cons.
    + simpl in Hf, Hmp |- *. eapply IH; eauto.
    + simpl in Hf, Hmp |- *.
      destruct (hd_lab cs && const_low ok c) eqn:Hcc; try discriminate.
      apply andb_true_iff in Hcc as [Hc Hcl].
      rewrite <- (lit_rel_low ok c c' Hpq Hcl).
      destruct (value_eqb c v1) eqn:Hw; try discriminate. apply value_eqb_eq in Hw; subst c.
      rewrite <- (Hv Hc), value_eqb_refl. eapply IH; eauto.
Qed.

(** Whether a fact matches a negated atom is decided by its public columns. *)
Lemma neg_ni : forall ok ps1 ps2 cs Lv E1 E2 vs1 vs2 E2',
  pats_rel ok ps1 ps2 = true -> neg_flow ok cs Lv ps1 = true ->
  agreeL Lv E1 E2 -> domL Lv E1 -> domL Lv E2 -> mask cs vs1 = mask cs vs2 ->
  match_pats E2 ps2 vs2 = Some E2' -> exists E1', match_pats E1 ps1 vs1 = Some E1'.
Proof.
  intros ok ps1. induction ps1 as [|p ps IH];
    intros ps2 cs Lv E1 E2 vs1 vs2 E2' Hr Hf HA HD1 HD2 Hm Hmp;
    destruct ps2 as [|q qs]; simpl in Hr; try discriminate.
  - destruct vs2 as [|v2 vs2]; [| simpl in Hmp; discriminate].
    destruct vs1 as [|v1 vs1]; [| simpl in Hm; discriminate]. simpl. eauto.
  - apply andb_true_iff in Hr as [Hpq Hr].
    destruct vs2 as [|v2 vs2]; [simpl in Hmp; discriminate |].
    destruct vs1 as [|v1 vs1]; [simpl in Hm; discriminate |].
    destruct (mask_cons_inv _ _ _ _ _ Hm) as [Hv Hms].
    simpl in Hf. apply andb_true_iff in Hf as [Hp Hf].
    destruct p as [x| |c]; destruct q as [y| |c']; simpl in Hpq; try discriminate.
    + apply String.eqb_eq in Hpq; subst y. simpl in Hmp |- *.
      apply andb_true_iff in Hp as [Hc Hb].
      destruct (lookup Lv x) as [[]|] eqn:HLx; try discriminate.
      destruct (lookup E2 x) as [w|] eqn:HE2; [| apply HD2 in HE2; congruence].
      destruct (value_eqb w v2) eqn:Hw; try discriminate. apply value_eqb_eq in Hw; subst w.
      rewrite (HA x HLx), HE2, (Hv Hc), value_eqb_refl.
      eapply IH; eauto.
    + simpl in Hmp |- *. eapply IH; eauto.
    + simpl in Hmp |- *. apply andb_true_iff in Hp as [Hc Hcl].
      rewrite (lit_rel_low ok c c' Hpq Hcl).
      destruct (value_eqb c' v2) eqn:Hw; try discriminate. apply value_eqb_eq in Hw; subst c'.
      rewrite (Hv Hc), value_eqb_refl. eapply IH; eauto.
Qed.

(** ** Elements

    [a] shows no more than [b]: what is public in [a] is public in [b]. *)
Definition rle (a b : rlab) : Prop :=
  (lrow a = true -> lrow b = true) /\ (forall i, nth i (lcols a) false = true -> nth i (lcols b) false = true).

Lemma rle_refl : forall a, rle a a.
Proof. intros a. split; auto. Qed.

Lemma rle_trans : forall a b c, rle a b -> rle b c -> rle a c.
Proof. intros a b c [H1 H2] [H3 H4]. split; auto. Qed.

Lemma meet_cols_nth : forall a b i, nth i (meet_cols a b) false = nth i a false && nth i b false.
Proof.
  induction a as [|x a IH]; intros b i.
  - simpl. destruct i; reflexivity.
  - destruct b as [|y b]; destruct i; simpl; rewrite ?andb_false_r; auto.
Qed.

Lemma meet_le_l : forall a b, rle (rlab_meet a b) a.
Proof.
  intros a b. unfold rlab_meet. split; simpl.
  - intros H. apply andb_true_iff in H. tauto.
  - intros i H. rewrite meet_cols_nth in H. apply andb_true_iff in H. tauto.
Qed.

Lemma meet_le_r : forall a b, rle (rlab_meet a b) b.
Proof.
  intros a b. unfold rlab_meet. split; simpl.
  - intros H. apply andb_true_iff in H. tauto.
  - intros i H. rewrite meet_cols_nth in H. apply andb_true_iff in H. tauto.
Qed.

(** The meet of the default and all elements shows no more than any of them. *)
Lemma fold_meet_le : forall ls acc l, In l (acc :: ls) -> rle (fold_left rlab_meet ls acc) l.
Proof.
  induction ls as [|x ls IH]; intros acc l Hin; simpl in *.
  - destruct Hin as [<- | []]. apply rle_refl.
  - destruct Hin as [<- | [<- | Hin]].
    + eapply rle_trans; [apply IH; left; reflexivity | apply meet_le_l].
    + eapply rle_trans; [apply IH; left; reflexivity | apply meet_le_r].
    + apply IH. right. exact Hin.
Qed.

Lemma part_find_in : forall v ps l, part_find v ps = Some l -> In l (map snd ps).
Proof.
  intros v ps. induction ps as [|[w l'] ps IH]; intros l H; simpl in H; try discriminate.
  destruct (value_eqb w v); [inversion H; subst; left; reflexivity | right; auto].
Qed.

Lemma match_pats_nth_const : forall ps vs E E' k c,
  match_pats E ps vs = Some E' -> nth k ps PWild = PConst c -> nth k vs VUnit = c.
Proof.
  induction ps as [|p ps IH]; intros vs E E' k c Hm Hk; destruct vs as [|v vs]; simpl in *;
    try discriminate.
  - destruct k; discriminate.
  - destruct k as [|k].
    + subst p. destruct (value_eqb c v) eqn:Hcv; try discriminate. symmetry. apply value_eqb_eq. exact Hcv.
    + destruct p as [x| |c'].
      * destruct (lookup E x) as [w|]; [destruct (value_eqb w v)|]; try discriminate; eauto.
      * eauto.
      * destruct (value_eqb c' v); try discriminate. eauto.
Qed.

(** An atom shows no more of a fact it matches than the fact's own label. *)
Lemma atom_lab_le : forall ok p ps vs E E',
  match_pats E ps vs = Some E' -> rle (atom_lab ok p ps) (lab_vals p vs).
Proof.
  intros ok p ps vs E E' Hm. unfold atom_lab, lab_vals.
  destruct (pkey p) as [k|]; [| apply rle_refl].
  assert (Hall : forall l, (match part_find (nth k vs VUnit) (pparts p) with Some l => l | None => pdef p end) = l ->
                  rle (fold_left rlab_meet (map snd (pparts p)) (pdef p)) l).
  { intros l Hl. apply fold_meet_le.
    destruct (part_find (nth k vs VUnit) (pparts p)) as [l'|] eqn:Hf; subst.
    - right. eapply part_find_in. exact Hf.
    - left. reflexivity. }
  destruct (nth k ps PWild) as [x| |c] eqn:Hk; try (apply Hall; reflexivity).
  destruct (const_low ok c); [| apply Hall; reflexivity].
  rewrite (match_pats_nth_const ps vs E E' k c Hm Hk). apply rle_refl.
Qed.

Lemma mask_nth : forall cs vs i,
  nth i (mask cs vs) VUnit = if nth i cs false then nth i vs VUnit else VUnit.
Proof.
  intros cs vs. revert cs. induction vs as [|v vs IH]; intros cs i.
  - assert (H : nth i (@nil value) VUnit = VUnit) by (destruct i; reflexivity).
    cbn [mask]. rewrite H. destruct (nth i cs false); reflexivity.
  - destruct i as [|i]; destruct cs as [|c cs]; simpl; auto.
    rewrite IH. destruct i; reflexivity.
Qed.

(** Showing less keeps two masks equal. *)
Lemma mask_weaken : forall cs cs' vs1 vs2,
  (forall i, nth i cs' false = true -> nth i cs false = true) ->
  mask cs vs1 = mask cs vs2 -> mask cs' vs1 = mask cs' vs2.
Proof.
  intros cs cs' vs1 vs2 Hle Hm.
  assert (Hlen : length vs1 = length vs2).
  { rewrite <- (mask_length cs vs1), Hm, mask_length. reflexivity. }
  apply nth_ext with (d := VUnit) (d' := VUnit); [rewrite !mask_length; exact Hlen |].
  intros i _. rewrite !mask_nth.
  destruct (nth i cs' false) eqn:Hc; auto.
  pose proof (f_equal (fun l => nth i l VUnit) Hm) as Hi. simpl in Hi.
  rewrite !mask_nth, (Hle i Hc) in Hi. exact Hi.
Qed.

Lemma lookup_in : forall {A} (l : list (string * A)) x a, lookup l x = Some a -> In (x, a) l.
Proof.
  intros A l. induction l as [|[y b] l IH]; intros x a H; simpl in H; try discriminate.
  destruct (String.eqb x y) eqn:E.
  - inversion H; subst. apply String.eqb_eq in E. subst. left. reflexivity.
  - right. auto.
Qed.

(** A fact of a declared relation, with values of its column types. *)
Definition typed (D : list reldecl) (f : fact) : Prop :=
  exists ts, cols D (fst f) = Some ts /\ check_values (snd f) ts = true.

Lemma check_values_nth : forall vs ts k,
  check_values vs ts = true -> (nth k ts TUnit = TStr \/ nth k ts TUnit = TInt) -> nth k vs VUnit <> VUnit.
Proof.
  induction vs as [|v vs IH]; intros ts k H Hk; destruct ts as [|t ts]; simpl in *; try discriminate.
  - destruct k; destruct Hk; discriminate.
  - apply andb_true_iff in H as [Hv Hvs]. destruct k as [|k]; eauto.
    destruct Hk as [-> | ->]; destruct v; simpl in Hv; discriminate.
Qed.

(** Two facts that look the same belong to the same element: a key is public
    in its element's label, and a key column never holds the blank [VUnit]. *)
Lemma view_match : forall D L f g,
  lab_wf D L = true -> typed D f -> typed D g ->
  view L g = view L f -> lrow (lab_fact L f) = true ->
  fst g = fst f /\ lab_fact L g = lab_fact L f /\
  mask (lcols (lab_fact L f)) (snd g) = mask (lcols (lab_fact L f)) (snd f).
Proof.
  intros D L [fr fvs] [gr gvs] Hwf [tf [Hcf Hvf]] [tg [Hcg Hvg]] Hv Hrow. simpl in *.
  unfold view in Hv. simpl in Hv. rewrite Hrow in Hv.
  destruct (lrow (lab_fact L (gr, gvs))) eqn:Hrg; try discriminate.
  injection Hv as Hgr Hm. subst gr. unfold lab_fact in *. simpl in *.
  assert (Hlab : lab_vals (plab_of L fr) gvs = lab_vals (plab_of L fr) fvs).
  { unfold lab_vals. destruct (pkey (plab_of L fr)) as [k|] eqn:Hk; auto.
    unfold plab_of in Hk. destruct (lookup L fr) as [p|] eqn:Hl; [| discriminate].
    unfold lab_wf in Hwf. rewrite forallb_forall in Hwf.
    specialize (Hwf (fr, p) (lookup_in L fr p Hl)). simpl in Hwf. rewrite Hk, Hcf in Hwf.
    apply andb_true_iff in Hwf as [Hty Hparts]. rewrite forallb_forall in Hparts.
    assert (Hkt : nth k tf TUnit = TStr \/ nth k tf TUnit = TInt)
      by (destruct (nth k tf TUnit); try discriminate; auto).
    rewrite Hcg in Hcf. inversion Hcf; subst tg.
    pose proof (check_values_nth fvs tf k Hvf Hkt) as Hnf.
    pose proof (check_values_nth gvs tf k Hvg Hkt) as Hng.
    unfold plab_of. rewrite Hl.
    assert (Hpk : forall v l, part_find v (pparts p) = Some l -> nth k (lcols l) false = true).
    { intros v l Hf. pose proof (part_find_in v (pparts p) l Hf) as H. apply in_map_iff in H.
      destruct H as [[w l'] [Hl' Hin]]. simpl in Hl'. subst l'. apply (Hparts (w, l) Hin). }
    pose proof (f_equal (fun l => nth k l VUnit) Hm) as Hkm. simpl in Hkm. rewrite !mask_nth in Hkm.
    unfold lab_vals in Hkm. unfold plab_of in Hkm. rewrite Hl, Hk in Hkm.
    destruct (part_find (nth k fvs VUnit) (pparts p)) as [lf|] eqn:Hff;
      destruct (part_find (nth k gvs VUnit) (pparts p)) as [lg|] eqn:Hfg.
    - rewrite (Hpk _ _ Hff), (Hpk _ _ Hfg) in Hkm. rewrite Hkm in Hfg. congruence.
    - rewrite (Hpk _ _ Hff) in Hkm. destruct (nth k (lcols (pdef p)) false); [| congruence].
      rewrite Hkm in Hfg. congruence.
    - rewrite (Hpk _ _ Hfg) in Hkm. destruct (nth k (lcols (pdef p)) false); [| congruence].
      rewrite <- Hkm in Hff. congruence.
    - reflexivity. }
  rewrite Hlab in Hm. auto.
Qed.

(** ** Bodies

    Every solution of a public rule's body in the first run has a solution in
    the second that agrees on the public variables. The second run's
    expressions never fail: its database and environment are well typed. *)

Lemma body_ni : forall ok L D ls1 ls2 G G' Lv Lv' d1 d2 E1 E2 E1',
  check_body D G ls2 = Some G' -> lits_rel ok ls1 ls2 = true ->
  body_flow ok L Lv ls1 = Some Lv' ->
  lab_wf D L = true -> db_ok D d1 ->
  env_ok G E2 -> db_ok D d2 ->
  agreeL Lv E1 E2 -> domL Lv E1 -> domL Lv E2 ->
  (forall x ps, In (LPos x ps) ls1 -> vsub_on L x (in_db d1) (in_db d2)) ->
  (forall x ps, In (LNeg x ps) ls1 -> vsub_on L x (in_db d2) (in_db d1)) ->
  In E1' (eval_body d1 ls1 E1) ->
  exists E2', In E2' (eval_body d2 ls2 E2) /\ agreeL Lv' E1' E2' /\ domL Lv' E1' /\ domL Lv' E2'.
Proof.
  intros ok L D ls1. induction ls1 as [|l ls IH];
    intros ls2 G G' Lv Lv' d1 d2 E1 E2 E1' Hc Hr Hf Hwf Hd1 HE Hd HA HD1 HD2 Hpos Hneg Hin;
    destruct ls2 as [|l2 ls2]; simpl in Hr; try discriminate.
  - simpl in Hf, Hin. inversion Hf; subst. destruct Hin as [<- | []]. exists E2. simpl. auto.
  - apply andb_true_iff in Hr as [Hl Hr].
    assert (Hpos' : forall x ps, In (LPos x ps) ls -> vsub_on L x (in_db d1) (in_db d2))
      by (intros x ps H; apply (Hpos x ps); right; exact H).
    assert (Hneg' : forall x ps, In (LNeg x ps) ls -> vsub_on L x (in_db d2) (in_db d1))
      by (intros x ps H; apply (Hneg x ps); right; exact H).
    destruct l as [x ps | x ps | x e | e | x e]; destruct l2 as [y qs | y qs | y e' | e' | y e'];
      simpl in Hl; try discriminate.
    + (* a positive atom: the matching fact of the second run is of the same
         element, so it agrees on what the atom reads *)
      apply andb_true_iff in Hl as [Hxy Hpq]. apply String.eqb_eq in Hxy; subst y.
      simpl in Hc, Hf, Hin.
      destruct (cols D x) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_pats G qs ts) as [G1|] eqn:Hcp; try discriminate.
      destruct (lrow (atom_lab ok (plab_of L x) ps)) eqn:Hrow; try discriminate.
      destruct (pats_flow ok (lcols (atom_lab ok (plab_of L x) ps)) Lv ps) as [Lv1|] eqn:Hpf; try discriminate.
      apply in_flat_map in Hin as [[fr fvs] [Hf1 Hin]]. simpl in Hin.
      destruct (String.eqb fr x) eqn:Hfx; [| contradiction]. apply String.eqb_eq in Hfx. subst fr.
      destruct (match_pats E1 ps fvs) as [Ea|] eqn:Hm1; [| contradiction].
      destruct (atom_lab_le ok (plab_of L x) ps fvs E1 Ea Hm1) as [Hlr Hlc].
      assert (Hrowf : lrow (lab_fact L (x, fvs)) = true) by (apply Hlr; exact Hrow).
      destruct (Hpos x ps (or_introl eq_refl) (x, fvs) Hf1 eq_refl Hrowf) as [g [Hg Hview]].
      destruct (view_match D L (x, fvs) g Hwf (Hd1 _ Hf1) (Hd g Hg) Hview Hrowf) as [Hgx [_ Hmask]].
      simpl in Hgx, Hmask.
      assert (Hmask' : mask (lcols (atom_lab ok (plab_of L x) ps)) fvs
                     = mask (lcols (atom_lab ok (plab_of L x) ps)) (snd g))
        by (symmetry; eapply mask_weaken; [exact Hlc | exact Hmask]).
      destruct (pats_ni ok ps qs _ Lv Lv1 E1 E2 Ea fvs (snd g) Hpq Hpf HA HD1 HD2 Hmask' Hm1)
        as [Eb [Hm2 [HAb [HD1b HD2b]]]].
      assert (HEb : env_ok G1 Eb).
      { destruct (Hd g Hg) as [ts' [Hts' Hvs]]. rewrite Hgx, Hcols in Hts'.
        inversion Hts'; subst ts'. eapply match_pats_ok; eauto. }
      destruct (IH ls2 G1 G' Lv1 Lv' d1 d2 Ea Eb E1' Hc Hr Hf Hwf Hd1 HEb Hd HAb HD1b HD2b Hpos' Hneg' Hin)
        as [E2' [Hin2 Hrest]].
      destruct g as [gr gvs]. simpl in Hgx, Hm2. subst gr.
      exists E2'. split; auto. apply in_flat_map. exists (x, gvs). split; auto.
      cbn beta iota delta [fst snd]. rewrite String.eqb_refl, Hm2. exact Hin2.
    + (* a negated atom: a fact of the second run that matches has one of the
         first run of the same element, which matches too *)
      apply andb_true_iff in Hl as [Hxy Hpq]. apply String.eqb_eq in Hxy; subst y.
      simpl in Hc, Hf, Hin.
      destruct (cols D x) as [ts|] eqn:Hcols; try discriminate.
      destruct (check_neg_pats G qs ts) eqn:Hcn; try discriminate.
      destruct (lrow (atom_lab ok (plab_of L x) ps)
                && neg_flow ok (lcols (atom_lab ok (plab_of L x) ps)) Lv ps) eqn:Hnf; try discriminate.
      apply andb_true_iff in Hnf as [Hrow Hnf].
      destruct (existsb (matches E1 x ps) d1) eqn:Hex1; [contradiction |].
      destruct (IH ls2 G G' Lv Lv' d1 d2 E1 E2 E1' Hc Hr Hf Hwf Hd1 HE Hd HA HD1 HD2 Hpos' Hneg' Hin)
        as [E2' [Hin2 Hrest]].
      exists E2'. split; auto. simpl.
      destruct (existsb (matches E2 x qs) d2) eqn:Hex2; auto.
      exfalso. apply existsb_exists in Hex2 as [[gr gvs] [Hg Hmg]]. unfold matches in Hmg. simpl in Hmg.
      apply andb_true_iff in Hmg as [Hgx Hmg]. apply String.eqb_eq in Hgx. subst gr.
      destruct (match_pats E2 qs gvs) as [Eg|] eqn:Hmq; try discriminate.
      destruct (atom_lab_le ok (plab_of L x) qs gvs E2 Eg Hmq) as [Hlr Hlc].
      rewrite <- (atom_lab_rel ok (plab_of L x) ps qs Hpq) in Hlr, Hlc.
      assert (Hrowg : lrow (lab_fact L (x, gvs)) = true) by (apply Hlr; exact Hrow).
      destruct (Hneg x ps (or_introl eq_refl) (x, gvs) Hg eq_refl Hrowg) as [f1 [Hf1 Hview]].
      destruct (view_match D L (x, gvs) f1 Hwf (Hd _ Hg) (Hd1 f1 Hf1) Hview Hrowg) as [Hfx [_ Hmask]].
      simpl in Hfx, Hmask.
      assert (Hmask' : mask (lcols (atom_lab ok (plab_of L x) ps)) (snd f1)
                     = mask (lcols (atom_lab ok (plab_of L x) ps)) gvs)
        by (eapply mask_weaken; [exact Hlc | exact Hmask]).
      destruct (neg_ni ok ps qs _ Lv E1 E2 (snd f1) gvs Eg Hpq Hnf HA HD1 HD2 Hmask' Hmq)
        as [Ef Hmf].
      assert (Hex : existsb (matches E1 x ps) d1 = true).
      { apply existsb_exists. exists f1. split; auto. destruct f1 as [fr fvs]. simpl in Hfx, Hmf.
        subst fr. unfold matches. simpl. rewrite String.eqb_refl, Hmf. reflexivity. }
      congruence.
    + (* a binding *)
      apply andb_true_iff in Hl as [Hxy He]. apply String.eqb_eq in Hxy; subst y.
      simpl in Hc, Hf, Hin.
      destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e') as [t|] eqn:Ht; try discriminate.
      destruct (eval E1 e) as [v1|] eqn:Hv1; [| contradiction].
      destruct (eval_sound e' G E2 t Ht HE) as [v2 [Hv2 Hvt]].
      destruct (IH ls2 ((x, t) :: G) G' ((x, low_e ok Lv e) :: Lv) Lv' d1 d2 ((x, v1) :: E1)
                 ((x, v2) :: E2) E1' Hc Hr Hf Hwf Hd1) as [E2' [Hin2 Hrest]]; auto.
      * apply env_ok_cons; auto.
      * apply agreeL_cons; auto. intros Hlow.
        pose proof (low_eval ok e e' Lv E1 E2 Hlow He HA). congruence.
      * apply domL_cons; auto.
      * apply domL_cons; auto.
      * exists E2'. split; auto. simpl. rewrite Hv2. exact Hin2.
    + (* a guard *)
      simpl in Hc, Hf, Hin.
      destruct (typeof G e') as [t|] eqn:Ht; try discriminate. destruct t; try discriminate.
      destruct (low_e ok Lv e) eqn:Hlow; try discriminate.
      pose proof (low_eval ok e e' Lv E1 E2 Hlow Hl HA) as Hev.
      destruct (eval E1 e) as [v1|] eqn:Hv1; [| contradiction].
      destruct v1; try contradiction. destruct b; try contradiction.
      destruct (IH ls2 G G' Lv Lv' d1 d2 E1 E2 E1' Hc Hr Hf Hwf Hd1 HE Hd HA HD1 HD2 Hpos' Hneg' Hin)
        as [E2' [Hin2 Hrest]].
      exists E2'. split; auto. simpl. rewrite <- Hev. exact Hin2.
    + (* an element of a list: the list is public, so it is the same in both
         runs, and so is each element *)
      apply andb_true_iff in Hl as [Hxy He]. apply String.eqb_eq in Hxy; subst y.
      simpl in Hc, Hf, Hin.
      destruct (lookup G x) eqn:HGx; try discriminate.
      destruct (typeof G e') as [t0|] eqn:Ht; try discriminate.
      destruct t0 as [| | | | ? ? | ? ? | t]; try discriminate.
      destruct (low_e ok Lv e) eqn:Hlow; try discriminate.
      pose proof (low_eval ok e e' Lv E1 E2 Hlow He HA) as Hev.
      destruct (eval E1 e) as [lv|] eqn:Hv1; [| contradiction].
      apply in_flat_map in Hin as [v [Hvin Hin]].
      destruct (eval_sound e' G E2 (TList t) Ht HE) as [lv2 [Hv2 Hvt]].
      assert (Hl2 : lv2 = lv) by congruence. subst lv2.
      destruct (IH ls2 ((x, t) :: G) G' ((x, true) :: Lv) Lv' d1 d2 ((x, v) :: E1)
                 ((x, v) :: E2) E1' Hc Hr Hf Hwf Hd1) as [E2' [Hin2 Hrest]]; auto.
      * apply env_ok_cons; auto. eapply elems_typed; eauto.
      * apply agreeL_cons; auto.
      * apply domL_cons; auto.
      * apply domL_cons; auto.
      * exists E2'. split; auto. simpl. rewrite Hv2. apply in_flat_map. exists v. split; auto.
Qed.

Lemma args_ni : forall ok es1 es2 cs Lv E1 E2 vs1 vs2,
  args_flow ok cs Lv es1 = true -> exprs_rel ok es1 es2 = true -> agreeL Lv E1 E2 ->
  eval_exprs E1 es1 = Some vs1 -> eval_exprs E2 es2 = Some vs2 -> mask cs vs1 = mask cs vs2.
Proof.
  intros ok es1. induction es1 as [|e es IH]; intros es2 cs Lv E1 E2 vs1 vs2 Hf Hr HA H1 H2;
    destruct es2 as [|e2 es2]; simpl in *; try discriminate.
  - inversion H1; inversion H2; subst. reflexivity.
  - apply andb_true_iff in Hr as [He Hes]. apply andb_true_iff in Hf as [Hc Hf].
    destruct (eval E1 e) as [v1|] eqn:Hv1; try discriminate.
    destruct (eval_exprs E1 es) as [w1|] eqn:Hw1; try discriminate.
    destruct (eval E2 e2) as [v2|] eqn:Hv2; try discriminate.
    destruct (eval_exprs E2 es2) as [w2|] eqn:Hw2; try discriminate.
    inversion H1; inversion H2; subst. simpl. f_equal.
    + destruct (hd_lab cs) eqn:Hcs; auto. simpl in Hc.
      pose proof (low_eval ok e e2 Lv E1 E2 Hc He HA). congruence.
    + eapply IH; eauto.
Qed.

(** ** One rule *)

Lemma check_rule_parts : forall D r, check_rule D r = true ->
  exists dcl G, find_decl D (head r) = Some dcl /\ check_body D [] (body r) = Some G /\
    check_head G r (rcols dcl) = true.
Proof.
  unfold check_rule. intros D r H.
  destruct (find_decl D (head r)) as [dcl|]; try discriminate.
  destruct (check_body D [] (body r)) as [G|]; try discriminate.
  apply andb_true_iff in H as [_ H]. eauto.
Qed.

Lemma domL_nil : domL [] [].
Proof. intros x. simpl. tauto. Qed.

Lemma agreeL_nil : agreeL [] [] [].
Proof. intros x H. discriminate. Qed.

Lemma view_head : forall L h vs1 vs2,
  pkey (plab_of L h) = None ->
  lrow (lab_of L h) = true -> mask (lcols (lab_of L h)) vs1 = mask (lcols (lab_of L h)) vs2 ->
  view L (h, vs2) = view L (h, vs1).
Proof.
  intros L h vs1 vs2 Hk Hrow Hm. unfold view, lab_fact, lab_vals. simpl. rewrite Hk.
  unfold lab_of in Hrow, Hm. rewrite Hrow, Hm. reflexivity.
Qed.

(** A relation with no key has one label for all its facts. *)
Lemma lab_fact_unkeyed : forall L f, pkey (plab_of L (fst f)) = None -> lab_fact L f = lab_of L (fst f).
Proof. intros L f H. unfold lab_fact, lab_vals, lab_of. rewrite H. reflexivity. Qed.

Lemma eval_exprs_length : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E es. induction es as [|a es IH]; intros vs H; simpl in H.
  - inversion H. reflexivity.
  - destruct (eval E a); try discriminate. destruct (eval_exprs E es) eqn:Hes; try discriminate.
    inversion H; subst. simpl. f_equal. auto.
Qed.

Lemma group_ext : forall ps1 ps2 k,
  (forall v, In (k, v) ps1 <-> In (k, v) ps2) -> group ps1 k = group ps2 k.
Proof.
  intros ps1 ps2 k H. apply sorted_unique; [unfold group; apply canon_sorted | unfold group; apply canon_sorted |].
  intros v. rewrite !in_group. apply H.
Qed.

(** Related bodies read the same relations. *)
Lemma lits_rel_in : forall ok ls1 ls2 x ps, lits_rel ok ls1 ls2 = true ->
  (In (LPos x ps) ls2 -> exists ps', In (LPos x ps') ls1) /\
  (In (LNeg x ps) ls2 -> exists ps', In (LNeg x ps') ls1).
Proof.
  intros ok ls1. induction ls1 as [|l ls IH]; intros ls2 x ps H; destruct ls2 as [|l2 ls2];
    simpl in *; try discriminate.
  - split; intros [].
  - apply andb_true_iff in H as [Hl Hls]. destruct (IH ls2 x ps Hls) as [IH1 IH2].
    split; intros [Hx | Hx]; try (destruct (IH1 Hx) as [ps' H']; eauto);
      try (destruct (IH2 Hx) as [ps' H']; eauto); subst l2;
      destruct l; simpl in Hl; try discriminate;
      apply andb_true_iff in Hl as [Hr _]; apply String.eqb_eq in Hr; subst; eauto.
Qed.

(** A body solution of [r1] over [d1] has a matching one of [r2] over [d2]. *)
Lemma sols_ni : forall ok L D r1 r2 d1 d2 Lv E1,
  check_rule D r2 = true -> rule_rel ok r1 r2 = true ->
  body_flow ok L [] (body r1) = Some Lv -> lab_wf D L = true -> db_ok D d1 -> db_ok D d2 ->
  (forall x ps, In (LPos x ps) (body r1) -> vsub_on L x (in_db d1) (in_db d2)) ->
  (forall x ps, In (LNeg x ps) (body r1) -> vsub_on L x (in_db d2) (in_db d1)) ->
  In E1 (eval_body d1 (body r1) []) ->
  exists G E2, check_body D [] (body r2) = Some G /\ In E2 (eval_body d2 (body r2) []) /\
    agreeL Lv E1 E2 /\ env_ok G E2.
Proof.
  intros ok L D r1 r2 d1 d2 Lv E1 Hc2 Hr Hf Hwf Hd1 Hd2 Hpos Hneg Hin.
  destruct (check_rule_parts D r2 Hc2) as [dcl [G [_ [Hb _]]]].
  destruct (rule_rel_parts ok r1 r2 Hr) as [_ [_ [_ [Hlits _]]]].
  destruct (body_ni ok L D (body r1) (body r2) [] G [] Lv d1 d2 [] [] E1 Hb Hlits Hf Hwf Hd1 env_ok_nil
             Hd2 agreeL_nil domL_nil domL_nil Hpos Hneg Hin) as [E2 [Hin2 [HA _]]].
  exists G, E2. repeat split; auto.
  eapply eval_body_ok; eauto using env_ok_nil.
Qed.

(** The heart of it: a public fact a rule derives in one run, it derives in
    the other (over databases that agree on what the rule reads). Relations a
    rule negates, and every relation an aggregating rule reads, must agree
    both ways. *)
Lemma rule_ni : forall ok L D r1 r2 d1 d2 f1,
  check_rule D r1 = true -> check_rule D r2 = true -> rule_rel ok r1 r2 = true ->
  rule_flow ok L r1 = true -> lab_wf D L = true -> db_ok D d1 -> db_ok D d2 ->
  (forall x ps, In (LPos x ps) (body r1) -> vsub_on L x (in_db d1) (in_db d2)) ->
  (forall x ps, In (LNeg x ps) (body r1) \/ (ragg r1 <> None /\ In (LPos x ps) (body r1)) ->
     vsub_on L x (in_db d2) (in_db d1) /\ vsub_on L x (in_db d1) (in_db d2)) ->
  In f1 (apply_rule d1 r1) -> lrow (lab_fact L f1) = true ->
  exists f2, In f2 (apply_rule d2 r2) /\ view L f2 = view L f1.
Proof.
  intros ok L D r1 r2 d1 d2 f1 Hc1 Hc2 Hr Hflow Hwf Hd1 Hd2 Hpos Hboth Hf1 Hrow.
  pose proof (apply_rule_head _ _ _ Hf1) as Hh1.
  destruct (rule_rel_parts ok r1 r2 Hr) as [Hh [Hargs [_ [Hlits Hagg]]]].
  unfold rule_flow in Hflow. destruct (pkey (plab_of L (head r1))) eqn:Hkey; [discriminate |]. simpl in Hflow.
  rewrite (lab_fact_unkeyed L f1) in Hrow by (rewrite Hh1; exact Hkey). rewrite Hh1 in Hrow.
  rewrite Hrow in Hflow. simpl in Hflow.
  destruct (body_flow ok L [] (body r1)) as [Lv|] eqn:Hbf; try discriminate.
  unfold head_flow in Hflow. apply andb_true_iff in Hflow as [Hargf Haggf].
  assert (Hneg : forall x ps, In (LNeg x ps) (body r1) -> vsub_on L x (in_db d2) (in_db d1))
    by (intros x ps H; apply (Hboth x ps); auto).
  destruct (check_rule_parts D r2 Hc2) as [dcl2 [G2 [Hfd2 [Hb2 Hhd2]]]].
  unfold apply_rule in Hf1 |- *.
  destruct (ragg r1) as [e1|] eqn:Hagg1; destruct (ragg r2) as [e2|] eqn:Hagg2; try contradiction.
  - (* aggregating *)
    apply in_apply_agg in Hf1 as [k1 [Hk1 ->]].
    apply in_map_iff in Hk1 as [[k1' v1] [Hk1' Hkv]]. simpl in Hk1'. subst k1'.
    apply in_agg_pairs in Hkv as [E1 [HE1 [Hke1 Hve1]]].
    destruct (sols_ni ok L D r1 r2 d1 d2 Lv E1 Hc2 Hr Hbf Hwf Hd1 Hd2 Hpos Hneg HE1)
      as [G [E2 [HbG [HE2 [HA HEok]]]]].
    rewrite Hb2 in HbG. inversion HbG; subst G.
    unfold check_head in Hhd2. rewrite Hagg2 in Hhd2.
    destruct (typeof G2 e2) as [t|] eqn:Ht; try discriminate.
    destruct (check_agg_cols_exprs _ _ _ _ Hhd2) as [ts' Hks].
    destruct (eval_exprs_ok _ _ _ _ Hks HEok) as [k2 [Hke2 _]].
    destruct (eval_sound e2 G2 E2 t Ht HEok) as [v2 [Hve2 _]].
    assert (Hk2 : In (k2, v2) (agg_pairs d2 r2 e2)).
    { apply in_agg_pairs. exists E2. auto. }
    pose proof (args_ni ok _ _ _ _ _ _ _ _ Hargf Hargs HA Hke1 Hke2) as Hmk.
    destruct (hd_lab (drop_lab (length (head_args r1)) (lcols (lab_of L (head r1))))) eqn:Hlist.
    + (* the list is public, so the whole key is, and the groups are the same *)
      simpl in Haggf. apply andb_true_iff in Haggf as [Hkl Hel].
      assert (Hkeq : k1 = k2).
      { pose proof (low_eval_exprs ok _ _ Lv E1 E2 Hkl Hargs HA). congruence. }
      subst k2.
      assert (Hgrp : forall v, In (k1, v) (agg_pairs d1 r1 e1) <-> In (k1, v) (agg_pairs d2 r2 e2)).
      { intros v. rewrite !in_agg_pairs. split.
        - intros [E1' [HE1' [Hk' Hv']]].
          destruct (sols_ni ok L D r1 r2 d1 d2 Lv E1' Hc2 Hr Hbf Hwf Hd1 Hd2 Hpos Hneg HE1')
            as [G' [E2' [HbG' [HE2' [HA' _]]]]].
          exists E2'. split; auto.
          rewrite <- (low_eval_exprs ok _ _ Lv E1' E2' Hkl Hargs HA'),
                  <- (low_eval ok e1 e2 Lv E1' E2' Hel Hagg HA'). auto.
        - intros [E2' [HE2' [Hk' Hv']]].
          assert (Hr' : rule_rel ok r2 r1 = true) by (apply rule_rel_sym; auto).
          assert (Hbf2 : body_flow ok L [] (body r2) = Some Lv)
            by (rewrite <- (body_flow_rel ok L (body r1) (body r2)); auto).
          assert (Hne : Some e1 <> None) by discriminate.
          destruct (sols_ni ok L D r2 r1 d2 d1 Lv E2' Hc1 Hr' Hbf2 Hwf Hd2 Hd1) as [G' [E1' [_ [HE1' [HA' _]]]]].
          + intros x ps Hx. destruct (proj1 (lits_rel_in ok _ _ x ps Hlits) Hx) as [ps' Hps'].
            apply (proj1 (Hboth x ps' (or_intror (conj Hne Hps')))).
          + intros x ps Hx. destruct (proj2 (lits_rel_in ok _ _ x ps Hlits) Hx) as [ps' Hps'].
            apply (proj2 (Hboth x ps' (or_introl Hps'))).
          + exact HE2'.
          + exists E1'. split; auto.
            rewrite (low_eval_exprs ok (head_args r1) (head_args r2) Lv E1' E2' Hkl Hargs (agreeL_sym _ _ _ HA')),
              (low_eval ok e1 e2 Lv E1' E2' Hel Hagg (agreeL_sym _ _ _ HA')). auto. }
      exists (head r2, k1 ++ [list_to_value (group (agg_pairs d2 r2 e2) k1)]). split.
      * apply in_apply_agg. exists k1. split; [apply in_map_iff; exists (k1, v2); auto | reflexivity].
      * rewrite <- Hh, (group_ext _ _ _ Hgrp). reflexivity.
    + (* the list is secret: the keys' public parts are the same *)
      exists (head r2, k2 ++ [list_to_value (group (agg_pairs d2 r2 e2) k2)]). split.
      * apply in_apply_agg. exists k2. split; [apply in_map_iff; exists (k2, v2); auto | reflexivity].
      * rewrite <- Hh. apply view_head; [exact Hkey | exact Hrow |].
        rewrite !mask_app.
        assert (Hlen : length k1 = length k2).
        { rewrite <- (mask_length (lcols (lab_of L (head r1))) k1), Hmk, mask_length. reflexivity. }
        rewrite Hmk, <- Hlen, (eval_exprs_length _ _ _ Hke1). simpl. rewrite Hlist. reflexivity.
  - (* plain *)
    unfold apply_plain in Hf1 |- *. apply in_flat_map in Hf1 as [E1 [HE1 Hf1]].
    apply sols_iff in HE1.
    destruct (eval_exprs E1 (head_args r1)) as [vs1|] eqn:Hvs1; [| contradiction].
    destruct Hf1 as [<- | []].
    destruct (sols_ni ok L D r1 r2 d1 d2 Lv E1 Hc2 Hr Hbf Hwf Hd1 Hd2 Hpos Hneg HE1)
      as [G [E2 [HbG [HE2 [HA HEok]]]]].
    rewrite Hb2 in HbG. inversion HbG; subst G.
    unfold check_head in Hhd2. rewrite Hagg2 in Hhd2.
    destruct (eval_exprs_ok _ _ _ _ Hhd2 HEok) as [vs2 [Hvs2 _]].
    exists (head r2, vs2). split.
    + apply in_flat_map. exists E2. split; [apply sols_iff; auto |]. rewrite Hvs2. simpl. auto.
    + rewrite <- Hh. apply view_head; [exact Hkey | exact Hrow |].
      eapply args_ni; eauto.
Qed.

(** ** Strata *)

Lemma fact_eqb_true : forall a b, fact_eqb a b = true <-> a = b.
Proof. unfold fact_eqb. intros a b. destruct (fact_eq_dec a b); split; congruence. Qed.

(** Does a fact look like some fact of [d2]? *)
Definition keepb (L : labeling) (d2 : db) (f : fact) : bool :=
  match view L f with
  | None => true
  | Some g => existsb (fun f2 => match view L f2 with Some g2 => fact_eqb g2 g | None => false end) d2
  end.

Lemma keepb_spec : forall L d2 f, keepb L d2 f = true -> lrow (lab_fact L f) = true ->
  exists g, In g d2 /\ view L g = view L f.
Proof.
  unfold keepb. intros L d2 f H Hrow.
  destruct (view L f) as [v|] eqn:Hv; [| unfold view in Hv; rewrite Hrow in Hv; discriminate].
  apply existsb_exists in H as [g [Hg Hm]]. exists g. split; auto.
  destruct (view L g) as [v'|]; try discriminate. apply fact_eqb_true in Hm. congruence.
Qed.

Lemma keepb_base : forall L d2 f,
  (lrow (lab_fact L f) = true -> exists g, In g d2 /\ view L g = view L f) -> keepb L d2 f = true.
Proof.
  unfold keepb. intros L d2 f H.
  destruct (view L f) as [v|] eqn:Hv; auto.
  assert (Hrow : lrow (lab_fact L f) = true)
    by (unfold view in Hv; destruct (lrow (lab_fact L f)); congruence).
  destruct (H Hrow) as [g [Hg Hgv]]. apply existsb_exists. exists g. split; auto.
  rewrite Hgv. apply fact_eqb_true. reflexivity.
Qed.

Lemma rules_rel_in : forall ok rs1 rs2 r1, rules_rel ok rs1 rs2 = true -> In r1 rs1 ->
  exists r2, In r2 rs2 /\ rule_rel ok r1 r2 = true.
Proof.
  intros ok rs1. induction rs1 as [|r rs IH]; intros rs2 r1 H Hin; destruct rs2 as [|r' rs'];
    simpl in *; try discriminate; try contradiction.
  apply andb_true_iff in H as [Hr Hrs]. destruct Hin as [<- | Hin].
  - exists r'. auto.
  - destruct (IH rs' r1 Hrs Hin) as [r2 [Hr2 H2]]. exists r2. auto.
Qed.

Lemma rules_rel_sym : forall ok rs1 rs2, rules_rel ok rs1 rs2 = true -> rules_rel ok rs2 rs1 = true.
Proof.
  intros ok rs1. induction rs1; intros rs2 H; destruct rs2; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [Hr Hrs]. rewrite rule_rel_sym, IHrs1; auto.
Qed.

Lemma rules_rel_heads : forall ok rs1 rs2, rules_rel ok rs1 rs2 = true -> heads rs1 = heads rs2.
Proof.
  intros ok rs1. induction rs1; intros rs2 H; destruct rs2; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [Hr Hrs]. destruct (rule_rel_parts ok _ _ Hr) as [Hh _].
  unfold heads in *. simpl. rewrite Hh, (IHrs1 rs2 Hrs). reflexivity.
Qed.

Lemma rules_flow_rel : forall ok L rs1 rs2, rules_rel ok rs1 rs2 = true ->
  forallb (rule_flow ok L) rs1 = forallb (rule_flow ok L) rs2.
Proof.
  intros ok L rs1. induction rs1; intros rs2 H; destruct rs2; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [Hr Hrs]. rewrite (rule_flow_rel ok L _ _ Hr), (IHrs1 rs2 Hrs). reflexivity.
Qed.

(** What a stratum derives from bases that agree on everything public agrees
    on everything public: the facts of the first least model that look like
    facts of the second are closed under the rules, so they are all of it. *)
Lemma stratum_vsub : forall ok L D s1 s2 d1 d2 d1' d2',
  rules_ok D s1 -> rules_ok D s2 -> neg_frozen s1 ->
  rules_rel ok s1 s2 = true -> forallb (rule_flow ok L) s1 = true -> lab_wf D L = true ->
  db_ok D d1' -> db_ok D d2' ->
  least_model s1 (in_db d1) (in_db d1') -> least_model s2 (in_db d2) (in_db d2') ->
  veq L (in_db d1) (in_db d2) ->
  vsub L (in_db d1') (in_db d2').
Proof.
  intros ok L D s1 s2 d1 d2 d1' d2' Hok1 Hok2 Hfz1 Hrel Hflow Hwf Hd1' Hd2'
    [HB1 [HC1 [HF1 Hmin1]]] [HB2 [HC2 [HF2 _]]] [Hb12 Hb21].
  set (K := filter (keepb L d2') d1').
  assert (HKsub : forall f, In f K -> In f d1') by (intros f Hf; apply filter_In in Hf; tauto).
  assert (Hbase : forall f, In f d1 -> In f K).
  { intros f Hf. apply filter_In. split; [apply HB1; exact Hf |].
    apply keepb_base. intros Hrow. destruct (Hb12 f Hf Hrow) as [g [Hg Hgv]].
    exists g. split; auto. apply HB2. exact Hg. }
  assert (HheadsEq : heads s1 = heads s2) by (eapply rules_rel_heads; eauto).
  assert (Hclosed : closed s1 (in_db K)).
  { intros r f Hr Hcons.
    assert (Hf1 : In f d1').
    { apply (HC1 r f Hr). eapply consequence_transfer; [| | | exact Hcons].
      - intros x ps vs _ H. apply HKsub. exact H.
      - intros x ps vs Hneg Hm. destruct (HF1 _ Hm) as [H | H].
        + apply Hbase. exact H.
        + exfalso. eapply frozen_neg; eauto.
      - intros Ha x ps vs Hl. split; [apply HKsub |].
        intros Hm. destruct (HF1 _ Hm) as [H | H].
        + apply Hbase. exact H.
        + exfalso. eapply frozen_agg; eauto. }
    apply filter_In. split; auto. apply keepb_base. intros Hrow.
    destruct (rules_rel_in ok s1 s2 r Hrel Hr) as [r2 [Hr2 Hrr]].
    assert (HfK : In f (apply_rule K r)) by (apply (apply_rule_iff D); auto).
    assert (HdK : db_ok D K) by (intros g Hg; apply Hd1', HKsub, Hg).
    assert (Hfl : rule_flow ok L r = true) by (rewrite forallb_forall in Hflow; auto).
    destruct (rule_ni ok L D r r2 K d2' f (Hok1 r Hr) (Hok2 r2 Hr2) Hrr Hfl Hwf HdK Hd2') as [f2 [Hf2 Hv]];
      auto.
    - intros x ps _ g Hg Hgx Hrowx. apply filter_In in Hg as [_ Hk].
      apply keepb_spec; auto.
    - intros x ps Hx.
      assert (Hnot : ~ In x (heads s1)) by (apply (Hfz1 r x ps Hr Hx)).
      split.
      + intros g Hg Hgx Hrowx. destruct (HF2 _ Hg) as [H | H].
        * destruct (Hb21 g H Hrowx) as [f' [Hf' Hv']].
          exists f'. split; auto. apply Hbase. exact Hf'.
        * exfalso. apply Hnot. rewrite HheadsEq, <- Hgx. exact H.
      + intros g Hg Hgx Hrowx. apply filter_In in Hg as [_ Hk].
        apply keepb_spec; auto.
    - exists f2. split; auto. apply (HC2 r2 f2 Hr2). apply (apply_rule_iff D); auto. }
  assert (Hframed : framed s1 (in_db d1) (in_db K)) by (intros f Hf; apply HF1, HKsub, Hf).
  pose proof (Hmin1 (in_db K) Hbase Hclosed Hframed) as HM.
  intros f Hf Hrow. specialize (HM f Hf). apply filter_In in HM as [_ Hk].
  apply keepb_spec; auto.
Qed.

Lemma stratum_ni : forall ok L D s1 s2 fuel1 fuel2 d1 d2 d1' d2',
  rules_ok D s1 -> rules_ok D s2 -> neg_frozen s1 -> neg_frozen s2 ->
  rules_rel ok s1 s2 = true -> forallb (rule_flow ok L) s1 = true -> lab_wf D L = true ->
  db_ok D d1 -> db_ok D d2 -> veq L (in_db d1) (in_db d2) ->
  saturate fuel1 s1 d1 = Some d1' -> saturate fuel2 s2 d2 = Some d2' ->
  veq L (in_db d1') (in_db d2') /\ db_ok D d1' /\ db_ok D d2'.
Proof.
  intros ok L D s1 s2 fuel1 fuel2 d1 d2 d1' d2' Hok1 Hok2 Hfz1 Hfz2 Hrel Hflow Hwf Hd1 Hd2 Heq Hs1 Hs2.
  pose proof (saturate_least_model D s1 fuel1 d1 d1' Hok1 Hfz1 Hs1) as Hm1.
  pose proof (saturate_least_model D s2 fuel2 d2 d2' Hok2 Hfz2 Hs2) as Hm2.
  pose proof (saturate_ok fuel1 D s1 d1 d1' Hok1 Hd1 Hs1) as Hd1'.
  pose proof (saturate_ok fuel2 D s2 d2 d2' Hok2 Hd2 Hs2) as Hd2'.
  split; [split | split; assumption].
  - exact (stratum_vsub ok L D s1 s2 d1 d2 d1' d2' Hok1 Hok2 Hfz1 Hrel Hflow Hwf Hd1' Hd2' Hm1 Hm2 Heq).

  - eapply (stratum_vsub ok L D s2 s1 d2 d1); eauto using rules_rel_sym.
    + rewrite <- (rules_flow_rel ok L s1 s2); auto.
    + destruct Heq. split; auto.
Qed.

Lemma strata_ni : forall ok L D ss1 ss2 fuel1 fuel2 d1 d2 m1 m2,
  strata_ok D ss1 -> strata_ok D ss2 -> strata_rel ok ss1 ss2 = true ->
  forallb (rule_flow ok L) (concat ss1) = true -> lab_wf D L = true ->
  db_ok D d1 -> db_ok D d2 -> veq L (in_db d1) (in_db d2) ->
  run_strata fuel1 ss1 d1 = Some m1 -> run_strata fuel2 ss2 d2 = Some m2 ->
  veq L (in_db m1) (in_db m2).
Proof.
  intros ok L D ss1. induction ss1 as [|s1 ss1 IH];
    intros ss2 fuel1 fuel2 d1 d2 m1 m2 Hok1 Hok2 Hrel Hflow Hwf Hd1 Hd2 Heq Hr1 Hr2;
    destruct ss2 as [|s2 ss2]; simpl in Hrel; try discriminate; simpl in Hr1, Hr2.
  - inversion Hr1; inversion Hr2; subst. exact Heq.
  - apply andb_true_iff in Hrel as [Hs Hss].
    simpl in Hflow. rewrite forallb_app in Hflow. apply andb_true_iff in Hflow as [Hf Hfs].
    inversion Hok1 as [|? ? [Hrs1 Hfz1] Hok1']; subst.
    inversion Hok2 as [|? ? [Hrs2 Hfz2] Hok2']; subst.
    destruct (saturate fuel1 s1 d1) as [e1|] eqn:Hs1; try discriminate.
    destruct (saturate fuel2 s2 d2) as [e2|] eqn:Hs2; try discriminate.
    destruct (stratum_ni ok L D s1 s2 fuel1 fuel2 d1 d2 e1 e2 Hrs1 Hrs2 Hfz1 Hfz2 Hs Hf Hwf Hd1 Hd2 Heq Hs1 Hs2)
      as [Heq' [He1 He2]].
    exact (IH ss2 fuel1 fuel2 e1 e2 m1 m2 Hok1' Hok2' Hss Hfs Hwf He1 He2 Heq' Hr1 Hr2).
Qed.

(** ** Ticks *)

Lemma veq_union : forall L a1 b1 a2 b2,
  veq L (in_db a1) (in_db a2) -> veq L (in_db b1) (in_db b2) ->
  veq L (in_db (add_facts a1 b1)) (in_db (add_facts a2 b2)).
Proof.
  intros L a1 b1 a2 b2 [Ha12 Ha21] [Hb12 Hb21].
  split; intros f Hf Hrow; apply in_add_facts in Hf as [Hf | Hf].
  - destruct (Ha12 f Hf Hrow) as [g [Hg Hv]]. exists g. split; auto. apply add_facts_in. exact Hg.
  - destruct (Hb12 f Hf Hrow) as [g [Hg Hv]]. exists g. split; auto. apply add_facts_keep. exact Hg.
  - destruct (Ha21 f Hf Hrow) as [g [Hg Hv]]. exists g. split; auto. apply add_facts_in. exact Hg.
  - destruct (Hb21 f Hf Hrow) as [g [Hg Hv]]. exists g. split; auto. apply add_facts_keep. exact Hg.
Qed.

Lemma view_fst : forall L f g, view L g = view L f -> lrow (lab_fact L f) = true -> fst g = fst f.
Proof.
  intros L [fr fvs] [gr gvs] H Hrow. simpl in *. unfold view in H. simpl in H. rewrite Hrow in H.
  destruct (lrow (lab_fact L (gr, gvs))); try discriminate. congruence.
Qed.

Lemma outputs_vsub : forall L D m1 m2,
  vsub L (in_db m1) (in_db m2) -> vsub L (in_db (outputs D m1)) (in_db (outputs D m2)).
Proof.
  unfold in_db. intros L D m1 m2 H f Hf Hrow. rewrite outputs_eq in *.
  apply filter_In in Hf as [Hf Hro]. destruct (H f Hf Hrow) as [g [Hg Hv]].
  exists g. split; auto. apply filter_In. split; auto.
  unfold has_role in *. rewrite (view_fst L f g Hv Hrow). exact Hro.
Qed.

(** The next state: each [@next] rule reads the tick's final database, which
    agrees on everything public in both runs. *)
Lemma next_vsub : forall ok L D rs1 rs2 m1 m2,
  (forall r, In r rs1 -> check_rule D r = true) -> (forall r, In r rs2 -> check_rule D r = true) ->
  rules_rel ok rs1 rs2 = true -> forallb (rule_flow ok L) rs1 = true -> lab_wf D L = true ->
  db_ok D m1 -> db_ok D m2 -> veq L (in_db m1) (in_db m2) ->
  vsub L (in_db (fst (apply_all m1 rs1 []))) (in_db (fst (apply_all m2 rs2 []))).
Proof.
  intros ok L D rs1 rs2 m1 m2 Hc1 Hc2 Hrel Hflow Hwf Hd1 Hd2 [H12 H21] f Hf Hrow.
  unfold in_db in *. apply (proj1 (apply_all_spec m1 rs1 [])) in Hf as [[] | Hf].
  apply in_flat_map in Hf as [r1 [Hr1 Hf]].
  destruct (rules_rel_in ok rs1 rs2 r1 Hrel Hr1) as [r2 [Hr2 Hrr]].
  assert (Hfl : rule_flow ok L r1 = true) by (rewrite forallb_forall in Hflow; auto).
  destruct (rule_ni ok L D r1 r2 m1 m2 f (Hc1 r1 Hr1) (Hc2 r2 Hr2) Hrr Hfl Hwf Hd1 Hd2) as [f2 [Hf2 Hv]]; auto.
  - intros x ps _ g Hg Hgx Hrowx. apply H12; auto.
  - intros x ps _. split; intros g Hg Hgx Hrowx; [apply H21 | apply H12]; auto.
  - exists f2. split; auto. apply (proj1 (apply_all_spec m2 rs2 [])). right.
    apply in_flat_map. exists r2. auto.
Qed.

Lemma prog_rel_decls : forall ok p1 p2, prog_rel ok p1 p2 = true -> decls p1 = decls p2.
Proof.
  unfold prog_rel. intros ok p1 p2 H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  destruct (list_eq_dec reldecl_eq_dec (decls p1) (decls p2)); congruence.
Qed.

Lemma wf_parts : forall p, wf_prog p = true ->
  strata_ok (decls p) (strata p) /\
  (forall r, In r (next_rules p) -> check_rule (decls p) r = true).
Proof.
  intros p Hwf. split; [apply wf_strata_ok; auto |].
  unfold wf_prog in Hwf. repeat rewrite andb_true_iff in Hwf.
  destruct Hwf as [[[[_ _] Hn] _] _]. rewrite forallb_forall in Hn. auto.
Qed.

(** One tick, in both runs and both programs. *)
Theorem tick_ni : forall ok L p1 p2 fuel1 fuel2 st1 st2 inp1 inp2 st1' st2' out1 out2,
  wf_prog p1 = true -> wf_prog p2 = true -> prog_rel ok p1 p2 = true -> flow_ok ok L p1 = true ->
  db_ok (decls p1) st1 -> db_ok (decls p1) inp1 -> db_ok (decls p1) st2 -> db_ok (decls p1) inp2 ->
  veq L (in_db st1) (in_db st2) -> veq L (in_db inp1) (in_db inp2) ->
  tick fuel1 p1 st1 inp1 = Some (st1', out1) -> tick fuel2 p2 st2 inp2 = Some (st2', out2) ->
  veq L (in_db out1) (in_db out2) /\ veq L (in_db st1') (in_db st2').
Proof.
  intros ok L p1 p2 fuel1 fuel2 st1 st2 inp1 inp2 st1' st2' out1 out2
    Hwf1 Hwf2 Hrel Hflow Hst1 Hin1 Hst2 Hin2 Hst Hin Ht1 Ht2.
  pose proof (prog_rel_decls ok p1 p2 Hrel) as HD.
  destruct (wf_parts p1 Hwf1) as [Hok1 Hn1]. destruct (wf_parts p2 Hwf2) as [Hok2 Hn2].
  rewrite <- HD in Hok2, Hn2.
  unfold prog_rel in Hrel. apply andb_true_iff in Hrel as [Hrel Hnr].
  apply andb_true_iff in Hrel as [_ Hsr].
  unfold flow_ok in Hflow. apply andb_true_iff in Hflow as [Hfs Hfn]. apply andb_true_iff in Hfs as [Hwf Hfs].
  rewrite tick_eq in Ht1, Ht2.
  destruct (run_strata fuel1 (strata p1) (add_facts inp1 st1)) as [m1|] eqn:Hr1; try discriminate.
  destruct (run_strata fuel2 (strata p2) (add_facts inp2 st2)) as [m2|] eqn:Hr2; try discriminate.
  inversion Ht1; inversion Ht2; subst; clear Ht1 Ht2.
  assert (Hb1 : db_ok (decls p1) (add_facts inp1 st1)) by (apply db_ok_add_facts; auto).
  assert (Hb2 : db_ok (decls p1) (add_facts inp2 st2)) by (apply db_ok_add_facts; auto).
  assert (Hc1 : forall r, In r (concat (strata p1)) -> check_rule (decls p1) r = true).
  { intros r Hr. apply in_concat in Hr as [s [Hs Hr]].
    pose proof Hok1 as Hok1f. unfold strata_ok in Hok1f. rewrite Forall_forall in Hok1f. destruct (Hok1f s Hs) as [Hrs _]. auto. }
  assert (Hc2 : forall r, In r (concat (strata p2)) -> check_rule (decls p1) r = true).
  { intros r Hr. apply in_concat in Hr as [s [Hs Hr]].
    pose proof Hok2 as Hok2f. unfold strata_ok in Hok2f. rewrite Forall_forall in Hok2f. destruct (Hok2f s Hs) as [Hrs _]. auto. }
  pose proof (run_strata_ok fuel1 _ _ _ _ Hc1 Hb1 Hr1) as Hm1.
  pose proof (run_strata_ok fuel2 _ _ _ _ Hc2 Hb2 Hr2) as Hm2.
  pose proof (strata_ni ok L (decls p1) (strata p1) (strata p2) fuel1 fuel2 _ _ m1 m2 Hok1 Hok2 Hsr Hfs Hwf
                Hb1 Hb2 (veq_union L inp1 st1 inp2 st2 Hin Hst) Hr1 Hr2) as [H12 H21].
  rewrite HD. split; split.
  - apply outputs_vsub. exact H12.
  - apply outputs_vsub. exact H21.
  - eapply next_vsub; eauto. split; auto.
  - eapply (next_vsub ok L (decls p1) (next_rules p2) (next_rules p1)); eauto using rules_rel_sym.
    + rewrite <- (rules_flow_rel ok L (next_rules p1) (next_rules p2)); auto.
    + split; auto.
Qed.

(** ** Runs *)

Fixpoint run (fuel : nat) (p : prog) (st : db) (ins : list db) : option (list db * db) :=
  match ins with
  | [] => Some ([], st)
  | i :: ins' =>
      match tick fuel p st i with
      | Some (st', out) =>
          match run fuel p st' ins' with
          | Some (outs, fin) => Some (out :: outs, fin)
          | None => None
          end
      | None => None
      end
  end.

Theorem run_ni : forall ok L p1 p2 fuel1 fuel2 ins1 ins2 st1 st2 outs1 outs2 fin1 fin2,
  wf_prog p1 = true -> wf_prog p2 = true -> prog_rel ok p1 p2 = true -> flow_ok ok L p1 = true ->
  db_ok (decls p1) st1 -> db_ok (decls p1) st2 ->
  Forall (db_ok (decls p1)) ins1 -> Forall (db_ok (decls p1)) ins2 ->
  veq L (in_db st1) (in_db st2) ->
  Forall2 (fun i1 i2 => veq L (in_db i1) (in_db i2)) ins1 ins2 ->
  run fuel1 p1 st1 ins1 = Some (outs1, fin1) -> run fuel2 p2 st2 ins2 = Some (outs2, fin2) ->
  Forall2 (fun o1 o2 => veq L (in_db o1) (in_db o2)) outs1 outs2.
Proof.
  intros ok L p1 p2 fuel1 fuel2 ins1. induction ins1 as [|i1 ins1 IH];
    intros ins2 st1 st2 outs1 outs2 fin1 fin2 Hwf1 Hwf2 Hrel Hflow Hst1 Hst2 Hi1 Hi2 Hst Hins Hr1 Hr2;
    inversion Hins as [| ? i2 ? ins2' Hi Hins']; subst; simpl in Hr1, Hr2.
  - inversion Hr1; inversion Hr2; subst. constructor.
  - inversion Hi1 as [| ? ? Hdi1 Hi1']; inversion Hi2 as [| ? ? Hdi2 Hi2']; subst.
    destruct (tick fuel1 p1 st1 i1) as [[st1' o1]|] eqn:Ht1; try discriminate.
    destruct (tick fuel2 p2 st2 i2) as [[st2' o2]|] eqn:Ht2; try discriminate.
    destruct (run fuel1 p1 st1' ins1) as [[os1 f1]|] eqn:Hrr1; try discriminate.
    destruct (run fuel2 p2 st2' ins2') as [[os2 f2]|] eqn:Hrr2; try discriminate.
    inversion Hr1; inversion Hr2; subst.
    pose proof (prog_rel_decls ok p1 p2 Hrel) as HD.
    destruct (tick_ni ok L p1 p2 fuel1 fuel2 st1 st2 i1 i2 st1' st2' o1 o2 Hwf1 Hwf2 Hrel Hflow
                Hst1 Hdi1 Hst2 Hdi2 Hst Hi Ht1 Ht2) as [Ho Hs'].
    destruct (tick_sound fuel1 p1 st1 i1 st1' o1 Hwf1 Hst1 Hdi1 Ht1) as [Hst1' _].
    assert (Hdi2' : db_ok (decls p2) i2) by (rewrite <- HD; exact Hdi2).
    assert (Hst2d : db_ok (decls p2) st2) by (rewrite <- HD; exact Hst2).
    destruct (tick_sound fuel2 p2 st2 i2 st2' o2 Hwf2 Hst2d Hdi2' Ht2) as [Hst2' _].
    rewrite <- HD in Hst2'.
    constructor; [exact Ho |].
    exact (IH ins2' st1' st2' os1 os2 _ _ Hwf1 Hwf2 Hrel Hflow Hst1' Hst2' Hi1' Hi2' Hs' Hins' Hrr1 Hrr2).
Qed.

(** ** Initial facts

    A program's initial facts may hold secret constants only in secret columns
    (or in facts whose existence is secret). *)

Fixpoint cols_low (ok : string -> bool) (cs : list bool) (vs : list value) : bool :=
  match vs with
  | [] => true
  | v :: vs' => (negb (hd_lab cs) || const_low ok v) && cols_low ok (tl_lab cs) vs'
  end.

Definition init_ok (ok : string -> bool) (L : labeling) (init : db) : bool :=
  forallb (fun f =>
    match pkey (plab_of L (fst f)) with
    | Some _ => false
    | None => negb (lrow (lab_of L (fst f))) || cols_low ok (lcols (lab_of L (fst f))) (snd f)
    end) init.

Fixpoint vals_rel (ok : string -> bool) (vs ws : list value) : bool :=
  match vs, ws with
  | [], [] => true
  | v :: vs', w :: ws' => lit_rel ok v w && vals_rel ok vs' ws'
  | _, _ => false
  end.

(** Two lists of initial facts that differ only in secret constants. *)
Fixpoint db_rel (ok : string -> bool) (d1 d2 : db) : bool :=
  match d1, d2 with
  | [], [] => true
  | f :: d1', g :: d2' => String.eqb (fst f) (fst g) && vals_rel ok (snd f) (snd g) && db_rel ok d1' d2'
  | _, _ => false
  end.

Lemma vals_rel_mask : forall ok cs vs ws,
  vals_rel ok vs ws = true -> cols_low ok cs vs = true -> mask cs vs = mask cs ws /\ cols_low ok cs ws = true.
Proof.
  intros ok cs vs. revert cs. induction vs as [|v vs IH]; intros cs ws H Hl; destruct ws as [|w ws];
    simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [Hvw H]. apply andb_true_iff in Hl as [Hv Hl].
  destruct (IH (tl_lab cs) ws H Hl) as [Hm Hl']. rewrite Hm, Hl'.
  destruct (hd_lab cs); simpl in *; [| auto].
  rewrite <- (lit_rel_same_low ok v w Hvw), Hv. rewrite (lit_rel_low ok v w Hvw Hv). auto.
Qed.

Lemma db_rel_vsub : forall ok L d1 d2, db_rel ok d1 d2 = true -> init_ok ok L d1 = true ->
  vsub L (in_db d1) (in_db d2) /\ init_ok ok L d2 = true.
Proof.
  intros ok L d1. induction d1 as [|[fr fvs] d1 IH]; intros d2 H Hok; destruct d2 as [|[gr gvs] d2];
    simpl in H; try discriminate.
  - split; [intros f [] | reflexivity].
  - apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [Hr Hv].
    apply String.eqb_eq in Hr. simpl in Hr. subst gr.
    unfold init_ok in Hok. simpl in Hok. apply andb_true_iff in Hok as [Hf Hok].
    destruct (pkey (plab_of L fr)) eqn:Hkey; [discriminate |].
    destruct (IH d2 Hd Hok) as [Hsub Hok2]. split.
    + intros f [<- | Hin] Hrow.
      * rewrite (lab_fact_unkeyed L (fr, fvs) Hkey) in Hrow. simpl in Hrow.
        rewrite Hrow in Hf. simpl in Hf.
        destruct (vals_rel_mask ok _ _ _ Hv Hf) as [Hm _].
        exists (fr, gvs). split; [left; reflexivity |].
        unfold view. rewrite (lab_fact_unkeyed L (fr, gvs) Hkey), (lab_fact_unkeyed L (fr, fvs) Hkey). simpl. rewrite Hrow, Hm. reflexivity.
      * destruct (Hsub f Hin Hrow) as [g [Hg Hgv]]. exists g. split; [right |]; auto.
    + unfold init_ok. simpl. fold (init_ok ok L d2). rewrite Hok2, andb_true_r, Hkey.
      destruct (lrow (lab_of L fr)); simpl in *; auto.
      destruct (vals_rel_mask ok _ _ _ Hv Hf) as [_ Hl]. exact Hl.
Qed.

Lemma vals_rel_sym : forall ok vs ws, vals_rel ok vs ws = true -> vals_rel ok ws vs = true.
Proof.
  intros ok vs. induction vs; intros ws H; destruct ws; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2]. rewrite lit_rel_sym, IHvs; auto.
Qed.

Lemma db_rel_sym : forall ok d1 d2, db_rel ok d1 d2 = true -> db_rel ok d2 d1 = true.
Proof.
  intros ok d1. induction d1; intros d2 H; destruct d2; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [Hr Hv].
  apply String.eqb_eq in Hr. rewrite Hr, String.eqb_refl, vals_rel_sym, IHd1; auto.
Qed.

Lemma init_ni : forall ok L i1 i2, init_ok ok L i1 = true -> db_rel ok i1 i2 = true ->
  veq L (in_db i1) (in_db i2).
Proof.
  intros ok L i1 i2 Hok H. destruct (db_rel_vsub ok L i1 i2 H Hok) as [H12 Hok2].
  split; auto. apply (db_rel_vsub ok L i2 i1); auto using db_rel_sym.
Qed.

(** ** What [ol] checks for an outbound message

    A contract allows a message to depend on some sources: whether there are
    facts of an input relation, or one of its columns, either for all its
    facts or for one element's (the facts whose key column, [keys], holds a
    given value); and the string constants in [lits] (and the empty string).
    [parts] lists the elements the contracts name. [flow_check] decides that a
    labeling built for that is sound for the program and its initial facts,
    gives the inputs exactly the labels the sources say, and makes the
    message's existence and the columns [js] public. *)

Definition lits_ok (lits : list string) (s : string) : bool :=
  String.eqb s "" || existsb (String.eqb s) lits.

Definition opt_eqb (a b : option value) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => value_eqb x y
  | _, _ => false
  end.

(** The label the sources give an input relation: per element, what is
    allowed of that element or of all the relation's facts (an element's own
    key is no secret within it); for every other fact, what is allowed of all. *)
Definition src_plab (keys : list (rel * nat)) (parts : list (rel * value)) (rows : list (rel * option value))
    (colsrc : list (rel * option value * nat)) (d : reldecl) : plab :=
  let r := rname d in
  let key := lookup keys r in
  let row_of sel := existsb (fun x => String.eqb (fst x) r && (opt_eqb (snd x) sel || opt_eqb (snd x) None)) rows in
  let col_of sel i :=
    existsb (fun x => String.eqb (fst (fst x)) r && (opt_eqb (snd (fst x)) sel || opt_eqb (snd (fst x)) None)
                      && Nat.eqb (snd x) i) colsrc
    || match sel, key with Some _, Some k => Nat.eqb k i | _, _ => false end in
  let lab sel := mkRlab (row_of sel) (map (col_of sel) (seq 0 (length (rcols d)))) in
  mkPlab key (map (fun c => (c, lab (Some c))) (map snd (filter (fun x => String.eqb (fst x) r) parts))) (lab None).

Fixpoint bools_eqb (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Bool.eqb x y && bools_eqb a' b'
  | _, _ => false
  end.

Definition rlab_eqb (a b : rlab) : bool := Bool.eqb (lrow a) (lrow b) && bools_eqb (lcols a) (lcols b).

Fixpoint parts_eqb (a b : list (value * rlab)) : bool :=
  match a, b with
  | [], [] => true
  | (v, l) :: a', (w, m) :: b' => value_eqb v w && rlab_eqb l m && parts_eqb a' b'
  | _, _ => false
  end.

Definition plab_eqb (a b : plab) : bool :=
  match pkey a, pkey b with
  | None, None => true
  | Some i, Some j => Nat.eqb i j
  | _, _ => false
  end && parts_eqb (pparts a) (pparts b) && rlab_eqb (pdef a) (pdef b).

Definition inputs_ok (D : list reldecl) keys parts rows colsrc (L : labeling) : bool :=
  forallb (fun d => negb (role_eqb (rrole d) Input) || plab_eqb (plab_of L (rname d)) (src_plab keys parts rows colsrc d)) D.

Definition sink_ok (L : labeling) (s : rel) (js : list nat) : bool :=
  match pkey (plab_of L s) with Some _ => false | None => true end
  && lrow (lab_of L s) && forallb (fun j => nth j (lcols (lab_of L s)) false) js.

Definition flow_check (lits : list string) (keys : list (rel * nat)) (parts : list (rel * value))
    (rows : list (rel * option value)) (colsrc : list (rel * option value * nat))
    (L : labeling) (p : prog) (init : db) (s : rel) (js : list nat) : bool :=
  flow_ok (lits_ok lits) L p && inputs_ok (decls p) keys parts rows colsrc L && init_ok (lits_ok lits) L init
  && sink_ok L s js.

(** What an observer allowed the sources sees of an input fact. *)
Definition src_view (D : list reldecl) keys parts rows colsrc (f : fact) : option fact :=
  match find_decl D (fst f) with
  | Some d => let l := lab_vals (src_plab keys parts rows colsrc d) (snd f) in
              if lrow l then Some (fst f, mask (lcols l) (snd f)) else None
  | None => None
  end.

(** Two ticks' inputs agree on the allowed sources. *)
Definition inputs_agree (D : list reldecl) keys parts rows colsrc (i1 i2 : db) : Prop :=
  forall g, (exists f, In f i1 /\ src_view D keys parts rows colsrc f = Some g) <->
            (exists f, In f i2 /\ src_view D keys parts rows colsrc f = Some g).

(** What the platform hands a tick: well-typed facts of input relations. *)
Definition inputs_only (D : list reldecl) (i : db) : Prop :=
  db_ok D i /\ forall f, In f i -> has_role D Input f = true.

(** The columns [js] of the facts of [s]. *)
Definition proj (js : list nat) (vs : list value) : list value := map (fun j => nth j vs VUnit) js.

Definition sink_same (s : rel) (js : list nat) (o1 o2 : db) : Prop :=
  forall vs, (exists f, In f o1 /\ fst f = s /\ proj js (snd f) = vs) <->
             (exists f, In f o2 /\ fst f = s /\ proj js (snd f) = vs).

Lemma bools_eqb_eq : forall a b, bools_eqb a b = true -> a = b.
Proof.
  induction a; intros b H; destruct b; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2]. apply Bool.eqb_prop in H1. subst. f_equal. auto.
Qed.

Lemma rlab_eqb_eq : forall a b, rlab_eqb a b = true -> a = b.
Proof.
  intros [r1 c1] [r2 c2] H. unfold rlab_eqb in H. simpl in H. apply andb_true_iff in H as [H1 H2].
  apply Bool.eqb_prop in H1. apply bools_eqb_eq in H2. subst. reflexivity.
Qed.

Lemma parts_eqb_eq : forall a b, parts_eqb a b = true -> a = b.
Proof.
  induction a as [|[v l] a IH]; intros b H; destruct b as [|[w m] b]; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Hv Hl].
  apply value_eqb_eq in Hv. apply rlab_eqb_eq in Hl. subst. f_equal. auto.
Qed.

Lemma plab_eqb_eq : forall a b, plab_eqb a b = true -> a = b.
Proof.
  intros [ka pa da] [kb pb db] H. unfold plab_eqb in H. simpl in H.
  apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [Hk Hp].
  apply parts_eqb_eq in Hp. apply rlab_eqb_eq in Hd. subst.
  destruct ka, kb; try discriminate; auto. apply Nat.eqb_eq in Hk. subst. reflexivity.
Qed.

Lemma find_decl_spec : forall D x d, find_decl D x = Some d -> In d D /\ rname d = x.
Proof.
  induction D as [|d' D IH]; intros x d H; simpl in H; try discriminate.
  destruct (String.eqb (rname d') x) eqn:E.
  - inversion H; subst. apply String.eqb_eq in E. simpl. auto.
  - destruct (IH x d H). simpl. auto.
Qed.

Lemma src_view_eq : forall D keys parts rows colsrc L f,
  inputs_ok D keys parts rows colsrc L = true -> has_role D Input f = true ->
  src_view D keys parts rows colsrc f = view L f.
Proof.
  intros D keys parts rows colsrc L f Hok Hro. unfold has_role in Hro. unfold src_view, view, lab_fact.
  destruct (find_decl D (fst f)) as [d|] eqn:Hd; try discriminate.
  destruct (find_decl_spec D (fst f) d Hd) as [Hin Hname].
  unfold inputs_ok in Hok. rewrite forallb_forall in Hok. specialize (Hok d Hin).
  rewrite Hro in Hok. simpl in Hok. apply plab_eqb_eq in Hok. rewrite Hname in Hok. rewrite Hok.
  reflexivity.
Qed.

Lemma inputs_veq : forall D keys parts rows colsrc L i1 i2,
  inputs_ok D keys parts rows colsrc L = true -> inputs_only D i1 -> inputs_only D i2 ->
  inputs_agree D keys parts rows colsrc i1 i2 -> veq L (in_db i1) (in_db i2).
Proof.
  intros D keys parts rows colsrc L i1 i2 Hok [_ Hr1] [_ Hr2] Hag.
  split; intros f Hf Hrow.
  - assert (Hv : exists g, view L f = Some g)
      by (unfold view; rewrite Hrow; eauto).
    destruct Hv as [g Hg].
    destruct (proj1 (Hag g)) as [f2 [Hf2 Hv2]].
    { exists f. split; auto. rewrite (src_view_eq D keys parts rows colsrc L f Hok (Hr1 f Hf)). exact Hg. }
    exists f2. split; auto. rewrite <- (src_view_eq D keys parts rows colsrc L f2 Hok (Hr2 f2 Hf2)). congruence.
  - assert (Hv : exists g, view L f = Some g)
      by (unfold view; rewrite Hrow; eauto).
    destruct Hv as [g Hg].
    destruct (proj2 (Hag g)) as [f1 [Hf1 Hv1]].
    { exists f. split; auto. rewrite (src_view_eq D keys parts rows colsrc L f Hok (Hr2 f Hf)). exact Hg. }
    exists f1. split; auto. rewrite <- (src_view_eq D keys parts rows colsrc L f1 Hok (Hr1 f1 Hf1)). congruence.
Qed.

Lemma proj_mask : forall js cs vs,
  forallb (fun j => nth j cs false) js = true -> proj js (mask cs vs) = proj js vs.
Proof.
  unfold proj. intros js cs vs H. apply map_ext_in. intros j Hj.
  rewrite forallb_forall in H. specialize (H j Hj). clear Hj js.
  revert cs j H. induction vs as [|v vs IH]; intros cs j H; simpl.
  - destruct j; reflexivity.
  - destruct j as [|j]; destruct cs as [|c cs]; simpl in *; try discriminate.
    + rewrite H. reflexivity.
    + apply IH. exact H.
Qed.

Lemma sink_veq : forall L s js o1 o2,
  sink_ok L s js = true -> veq L (in_db o1) (in_db o2) -> sink_same s js o1 o2.
Proof.
  unfold sink_ok. intros L s js o1 o2 Hs [H12 H21] vs.
  destruct (pkey (plab_of L s)) eqn:Hkey; [discriminate |].
  simpl in Hs. apply andb_true_iff in Hs as [Hrow Hjs].
  assert (Hlab : forall f, fst f = s -> lab_fact L f = lab_of L s)
    by (intros f Hf; rewrite lab_fact_unkeyed; [rewrite Hf; reflexivity | rewrite Hf; exact Hkey]).
  split; intros [f [Hf [Hfs Hp]]].
  - assert (Hrowf : lrow (lab_fact L f) = true) by (rewrite Hlab; auto).
    destruct (H12 f Hf Hrowf) as [g [Hg Hv]]. exists g.
    pose proof (view_fst L f g Hv Hrowf) as Hgf. split; [exact Hg | split; [congruence |]].
    unfold view in Hv. rewrite (Hlab g) in Hv by congruence. rewrite (Hlab f) in Hv by congruence.
    rewrite Hrow in Hv. injection Hv as _ Hm.
    rewrite <- Hp, <- (proj_mask js _ (snd g) Hjs), Hm, proj_mask; auto.
  - assert (Hrowf : lrow (lab_fact L f) = true) by (rewrite Hlab; auto).
    destruct (H21 f Hf Hrowf) as [g [Hg Hv]]. exists g.
    pose proof (view_fst L f g Hv Hrowf) as Hgf. split; [exact Hg | split; [congruence |]].
    unfold view in Hv. rewrite (Hlab g) in Hv by congruence. rewrite (Hlab f) in Hv by congruence.
    rewrite Hrow in Hv. injection Hv as _ Hm.
    rewrite <- Hp, <- (proj_mask js _ (snd g) Hjs), Hm, proj_mask; auto.
Qed.

(** The guarantee behind [ol]'s outbound contracts: take the program and its
    initial facts, and any program and initial facts that differ from them
    only in string constants the contract does not list. Run both on any two
    sequences of platform inputs that agree tick by tick on the sources the
    contract allows (whole relations, or named elements of them). Then at
    every tick, the facts of the message [s] agree on the columns [js]: they
    cannot depend on anything else. *)
Theorem flow_check_sound : forall lits keys parts rows colsrc L p1 p2 init1 init2 s js fuel1 fuel2
    ins1 ins2 outs1 outs2 fin1 fin2,
  flow_check lits keys parts rows colsrc L p1 init1 s js = true ->
  wf_prog p1 = true -> wf_prog p2 = true ->
  prog_rel (lits_ok lits) p1 p2 = true -> db_rel (lits_ok lits) init1 init2 = true ->
  db_ok (decls p1) init1 -> db_ok (decls p1) init2 ->
  Forall (inputs_only (decls p1)) ins1 -> Forall (inputs_only (decls p1)) ins2 ->
  Forall2 (inputs_agree (decls p1) keys parts rows colsrc) ins1 ins2 ->
  run fuel1 p1 init1 ins1 = Some (outs1, fin1) -> run fuel2 p2 init2 ins2 = Some (outs2, fin2) ->
  Forall2 (sink_same s js) outs1 outs2.
Proof.
  intros lits keys parts rows colsrc L p1 p2 init1 init2 s js fuel1 fuel2 ins1 ins2 outs1 outs2 fin1 fin2
    Hc Hwf1 Hwf2 Hrel Hirel Hi1 Hi2 Hin1 Hin2 Hag Hr1 Hr2.
  unfold flow_check in Hc. apply andb_true_iff in Hc as [Hc Hsink].
  apply andb_true_iff in Hc as [Hc Hinit]. apply andb_true_iff in Hc as [Hflow Hinp].
  assert (Hrun : Forall2 (fun o1 o2 => veq L (in_db o1) (in_db o2)) outs1 outs2).
  { eapply (run_ni (lits_ok lits) L p1 p2 fuel1 fuel2 ins1 ins2 init1 init2); eauto.
    - rewrite Forall_forall in *. intros i Hi. apply Hin1. auto.
    - rewrite Forall_forall in *. intros i Hi. apply Hin2. auto.
    - apply (init_ni (lits_ok lits)); auto.
    - clear - Hin1 Hin2 Hag Hinp. induction Hag as [| i1 i2 ins1 ins2 Hi Hrest IH]; constructor.
      + inversion Hin1; inversion Hin2; subst. eapply inputs_veq; eauto.
      + inversion Hin1; inversion Hin2; subst. auto. }
  clear - Hrun Hsink. induction Hrun; constructor; auto. eapply sink_veq; eauto.
Qed.
