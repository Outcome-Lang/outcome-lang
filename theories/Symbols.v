(** * Symbols: equality-only string columns as integers (W8)

    A string column that a program reads only by equality (joins, keys,
    negation, membership, [=] against another such value or a constant) can
    hold integers instead: any injective renaming of its values leaves every
    test the program makes the same. Integer columns compare inline in the
    Wasm module, where string columns call a comparison helper per row.

    The renaming is an involution [sg] on values ([sg_inv]): it swaps a
    string with the integer standing for it, and leaves every other value
    alone. Strings of at most 7 bytes are packed into an integer the module
    can compute itself ([pack]: their bytes as base-257 digits), so a string
    the program computes ([l = code_of(...)] with [len(l) == 5]) may enter a
    symbol column when the rule proves it short ([sg_short]); longer strings
    get integers from the host's table (negative ones), so they may come only
    from inputs, constants and other symbol columns.

    - [sym_ok C p]: [C], a list of (relation, column), is used only by
      equality in [p] (every rule: [rule_ok]).
    - [sym_prog sg C p]: [p] with those columns integers: constants at them
      renamed by [sg], short computed strings packed, the declarations'
      column types [TStr] there made [TInt].
    - [rnf sg C]: a fact with [sg] applied at its symbol columns (an
      involution on facts).
    - [consequence_ren]: a rule's consequences, renamed, are the renamed
      rule's consequences over the renamed facts.
    - [sym_tick] (the headline): the renamed program's tick on the renamed
      state and inputs succeeds exactly when the program's tick does, and
      then its next state and outputs are the renamed ones, re-sorted
      ([norm]): [tick] commutes with the renaming up to sorting.
    - [sym_cols]: the analysis (a greatest fixpoint from every string
      column, checked: [sym_cols_ok]).
    - [sg_pack]: an involution meeting [sg_short] ([sg_pack_inv],
      [sg_pack_short], [sym_tick_pack]), so the hypotheses can be met; the
      host's [sg] (runtime/wasmrt/wasmsym.ml) is [sg_pack] with its
      table's longer strings swapped with the negative integers. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Termination.
Import ListNotations.

(** ** Packing short strings *)

(** A string's byte at [i], plus one, or 0 past its end: a base-257 digit. *)
Definition pk_digit (w : string) (i : Z) : Z := (str_byte w i + 1)%Z.

(** The first 7 bytes as base-257 digits, the first the lowest. On strings
    of at most 7 bytes this is injective (the digits past the end are 0, the
    others 1 to 256), and below [257^7 < 2^57]. *)
Definition pack (w : string) : Z :=
  (pk_digit w 0 + 257 * (pk_digit w 1 + 257 * (pk_digit w 2 + 257 * (pk_digit w 3
     + 257 * (pk_digit w 4 + 257 * (pk_digit w 5 + 257 * pk_digit w 6))))))%Z.

(** [pack] as an expression over a variable holding the string. *)
Definition pk_dg (x : string) (i : Z) : expr :=
  EBin OAdd (EBin OByte (EVar x) (EConst (VInt i) TInt)) (EConst (VInt 1) TInt).
Definition pk_hn (a b : expr) : expr := EBin OAdd a (EBin OMul (EConst (VInt 257) TInt) b).
Definition pk_e (x : string) : expr :=
  pk_hn (pk_dg x 0) (pk_hn (pk_dg x 1) (pk_hn (pk_dg x 2) (pk_hn (pk_dg x 3)
    (pk_hn (pk_dg x 4) (pk_hn (pk_dg x 5) (pk_dg x 6)))))).

Lemma eval_pk_e : forall E x w, lookup E x = Some (VStr w) -> eval E (pk_e x) = Some (VInt (pack w)).
Proof. intros E x w H. cbn [eval pk_e pk_hn pk_dg]. rewrite H. reflexivity. Qed.

(** ** Columns, variables, and what a rule may do with them *)

Definition col := (rel * nat)%type.

(** Is column [i] of [r] a symbol column? *)
Definition scol (C : list col) (r : rel) (i : nat) : bool :=
  existsb (fun c => String.eqb (fst c) r && Nat.eqb (snd c) i) C.

(** The variables at symbol columns of a list of patterns, from column [i]. *)
Fixpoint pat_syms (C : list col) (r : rel) (i : nat) (ps : list pat) : list string :=
  match ps with
  | [] => []
  | PVar x :: ps' => (if scol C r i then [x] else []) ++ pat_syms C r (S i) ps'
  | _ :: ps' => pat_syms C r (S i) ps'
  end.

Definition lit_syms (C : list col) (l : literal) : list string :=
  match l with LPos r ps | LNeg r ps => pat_syms C r 0 ps | _ => [] end.

(** A rule's symbol variables: those at a symbol column of a body atom. *)
Definition rule_syms (C : list col) (rl : rule) : list string := flat_map (lit_syms C) (body rl).

(** Every variable of a pattern list sits at a column of its own kind. *)
Fixpoint sym_pats_ok (C : list col) (V : list string) (r : rel) (i : nat) (ps : list pat) : bool :=
  match ps with
  | [] => true
  | PVar x :: ps' => Bool.eqb (mem x V) (scol C r i) && sym_pats_ok C V r (S i) ps'
  | _ :: ps' => sym_pats_ok C V r (S i) ps'
  end.

Definition is_svar (V : list string) (e : expr) : bool := match e with EVar x => mem x V | _ => false end.

(** A symbol variable or a constant: what may stand where a symbol is. *)
Definition sym_atom (V : list string) (e : expr) : bool :=
  match e with EVar x => mem x V | EConst _ _ => true | _ => false end.

(** [a = b] between symbols. *)
Definition sym_eq (V : list string) (a b : expr) : bool := sym_atom V a && sym_atom V b && (is_svar V a || is_svar V b).

Definition is_oeq (o : binop) : bool := match o with OEq => true | _ => false end.

(** An expression whose value does not depend on how symbols are named: no
    symbol variable outside a [sym_eq], and no binder named like one. *)
Fixpoint expr_ok (V : list string) (e : expr) : bool :=
  match e with
  | EVar x => negb (mem x V)
  | EConst _ _ | ENil _ => true
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => expr_ok V a
  | EBin o a b => (is_oeq o && sym_eq V a b) || (expr_ok V a && expr_ok V b)
  | EPair a b | ECons a b => expr_ok V a && expr_ok V b
  | ECase a x l y r => expr_ok V a && negb (mem x V) && negb (mem y V) && expr_ok V l && expr_ok V r
  | EIf c a b => expr_ok V c && expr_ok V a && expr_ok V b
  | ELet x a b => expr_ok V a && negb (mem x V) && expr_ok V b
  | EFold l i x acc b => expr_ok V l && expr_ok V i && negb (mem x V) && negb (mem acc V) && expr_ok V b
  end.

(** A literal's guard that bounds [x]'s length by at most 7 bytes. *)
Definition short_k (k : Z) : bool := (0 <=? k)%Z && (k <=? 7)%Z.
Definition guard_short (x : string) (e : expr) : bool :=
  match e with
  | EBin OEq (EUn OStrLen (EVar y)) (EConst (VInt k) _)
  | EBin OLe (EUn OStrLen (EVar y)) (EConst (VInt k) _)
  | EBin OLt (EUn OStrLen (EVar y)) (EConst (VInt k) _) => String.eqb x y && short_k k
  | _ => false
  end.
Definition body_short (x : string) (bd : list literal) : bool :=
  existsb (fun l => match l with LGuard e => guard_short x e | _ => false end) bd.

(** A computed string the rule proves short, at a symbol column of the head:
    packed there. Only in a rule that already creates values ([generative]),
    so the stratification check is unchanged. *)
Definition short_var (V : list string) (bd : list literal) (gen : bool) (e : expr) : bool :=
  match e with EVar x => negb (mem x V) && gen && body_short x bd | _ => false end.

Definition sym_lit_ok (C : list col) (V : list string) (l : literal) : bool :=
  match l with
  | LPos r ps | LNeg r ps => sym_pats_ok C V r 0 ps
  | LBind x e => if mem x V then sym_atom V e else expr_ok V e
  | LGuard e => expr_ok V e
  | LIn x e => negb (mem x V) && expr_ok V e
  end.

Fixpoint sym_args_ok (C : list col) (V : list string) (h : rel) (bd : list literal) (gen : bool) (i : nat) (es : list expr) : bool :=
  match es with
  | [] => true
  | e :: es' =>
      (if scol C h i then sym_atom V e || short_var V bd gen e else expr_ok V e)
      && sym_args_ok C V h bd gen (S i) es'
  end.

Definition rule_ok (C : list col) (rl : rule) : bool :=
  let V := rule_syms C rl in
  forallb (sym_lit_ok C V) (body rl) &&
  sym_args_ok C V (head rl) (body rl) (generative rl) 0 (head_args rl) &&
  match ragg rl with
  | None => true
  | Some e => expr_ok V e && negb (scol C (head rl) (length (head_args rl)))
  end.

(** [C] is used only by equality in [p]. *)
Definition sym_ok (C : list col) (p : prog) : bool :=
  forallb (rule_ok C) (concat (strata p)) && forallb (rule_ok C) (next_rules p).

(** ** The renaming *)

Section Ren.
Variable sg : value -> value.

Fixpoint ren_from (C : list col) (r : rel) (i : nat) (vs : list value) : list value :=
  match vs with
  | [] => []
  | v :: vs' => (if scol C r i then sg v else v) :: ren_from C r (S i) vs'
  end.

(** A fact with its symbol columns renamed. *)
Definition rnf (C : list col) (f : fact) : fact := (fst f, ren_from C (fst f) 0 (snd f)).

Fixpoint ren_pats (C : list col) (r : rel) (i : nat) (ps : list pat) : list pat :=
  match ps with
  | [] => []
  | PConst c :: ps' => PConst (if scol C r i then sg c else c) :: ren_pats C r (S i) ps'
  | p :: ps' => p :: ren_pats C r (S i) ps'
  end.

Definition ren_atom (e : expr) : expr := match e with EConst v _ => EConst (sg v) TInt | _ => e end.

Fixpoint ren_e (V : list string) (e : expr) : expr :=
  match e with
  | EVar _ | EConst _ _ | ENil _ => e
  | EUn o a => EUn o (ren_e V a)
  | EBin o a b =>
      if is_oeq o && sym_eq V a b then EBin o (ren_atom a) (ren_atom b)
      else EBin o (ren_e V a) (ren_e V b)
  | EPair a b => EPair (ren_e V a) (ren_e V b)
  | EFst a => EFst (ren_e V a)
  | ESnd a => ESnd (ren_e V a)
  | EInl t a => EInl t (ren_e V a)
  | EInr t a => EInr t (ren_e V a)
  | ECase a x l y r => ECase (ren_e V a) x (ren_e V l) y (ren_e V r)
  | EIf c a b => EIf (ren_e V c) (ren_e V a) (ren_e V b)
  | ELet x a b => ELet x (ren_e V a) (ren_e V b)
  | ECons h t => ECons (ren_e V h) (ren_e V t)
  | EFold l i x acc b => EFold (ren_e V l) (ren_e V i) x acc (ren_e V b)
  end.

Definition ren_lit (C : list col) (V : list string) (l : literal) : literal :=
  match l with
  | LPos r ps => LPos r (ren_pats C r 0 ps)
  | LNeg r ps => LNeg r (ren_pats C r 0 ps)
  | LBind x e => LBind x (if mem x V then ren_atom e else ren_e V e)
  | LGuard e => LGuard (ren_e V e)
  | LIn x e => LIn x (ren_e V e)
  end.

Definition ren_arg (C : list col) (V : list string) (h : rel) (i : nat) (e : expr) : expr :=
  if scol C h i then
    (if sym_atom V e then ren_atom e else match e with EVar x => pk_e x | _ => e end)
  else ren_e V e.

Fixpoint ren_args (C : list col) (V : list string) (h : rel) (i : nat) (es : list expr) : list expr :=
  match es with
  | [] => []
  | e :: es' => ren_arg C V h i e :: ren_args C V h (S i) es'
  end.

Definition ren_rule (C : list col) (rl : rule) : rule :=
  let V := rule_syms C rl in
  mkRuleA (head rl) (ren_args C V (head rl) 0 (head_args rl)) (rwhen rl)
          (map (ren_lit C V) (body rl)) (option_map (ren_e V) (ragg rl)).

End Ren.

Fixpoint retype_from (C : list col) (r : rel) (i : nat) (ts : list ty) : list ty :=
  match ts with
  | [] => []
  | t :: ts' => (if scol C r i then match t with TStr => TInt | _ => t end else t) :: retype_from C r (S i) ts'
  end.

Definition retype (C : list col) (d : reldecl) : reldecl :=
  mkDecl (rname d) (retype_from C (rname d) 0 (rcols d)) (rrole d).

(** The program with its symbol columns as integers. *)
Definition sym_prog (sg : value -> value) (C : list col) (p : prog) : prog :=
  mkProg (map (retype C) (decls p)) (map (map (ren_rule sg C)) (strata p)) (map (ren_rule sg C) (next_rules p)).

(** ** Expressions and literals under the renaming *)

Section Lemmas.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.

Lemma sg_inj : forall a b, sg a = sg b -> a = b.
Proof. intros a b H. rewrite <- (sg_inv a), <- (sg_inv b), H. reflexivity. Qed.

Lemma value_eqb_sg : forall a b, value_eqb (sg a) (sg b) = value_eqb a b.
Proof.
  intros a b. unfold value_eqb.
  destruct (value_eq_dec (sg a) (sg b)) as [E | N]; destruct (value_eq_dec a b) as [E' | N']; auto.
  - apply sg_inj in E. contradiction.
  - subst. contradiction.
Qed.

Lemma ren_from_inv : forall C r i vs, ren_from sg C r i (ren_from sg C r i vs) = vs.
Proof.
  intros C r i vs. revert i. induction vs as [|v vs IH]; intros i; cbn; [reflexivity |].
  rewrite IH. destruct (scol C r i); rewrite ?sg_inv; reflexivity.
Qed.

Lemma ren_from_length : forall C r i vs, length (ren_from sg C r i vs) = length vs.
Proof. intros C r i vs. revert i. induction vs; intros i; cbn; auto. Qed.

Lemma ren_from_app : forall C r a b i,
  ren_from sg C r i (a ++ b) = ren_from sg C r i a ++ ren_from sg C r (i + length a) b.
Proof.
  intros C r a. induction a as [|v a IH]; intros b i; cbn.
  - rewrite PeanoNat.Nat.add_0_r. reflexivity.
  - rewrite IH. replace (S i + length a) with (i + S (length a)) by lia. reflexivity.
Qed.

Lemma ren_from_inj : forall C r i a b, ren_from sg C r i a = ren_from sg C r i b -> a = b.
Proof. intros C r i a b H. rewrite <- (ren_from_inv C r i a), <- (ren_from_inv C r i b), H. reflexivity. Qed.

Lemma rnf_inv : forall C f, rnf sg C (rnf sg C f) = f.
Proof. intros C [r vs]. unfold rnf. cbn. rewrite ren_from_inv. reflexivity. Qed.

Lemma rnf_fst : forall C f, fst (rnf sg C f) = fst f.
Proof. reflexivity. Qed.

(** Environments: symbol variables renamed, the others the same. *)
Definition env_rel (V : list string) (s s2 : env) : Prop :=
  forall x, lookup s2 x = if mem x V then option_map sg (lookup s x) else lookup s x.

Definition ren_env (V : list string) (s : env) : env :=
  map (fun b => (fst b, if mem (fst b) V then sg (snd b) else snd b)) s.

Lemma env_rel_ren : forall V s, env_rel V s (ren_env V s).
Proof.
  intros V s x. induction s as [|[y v] s IH]; cbn; [destruct (mem x V); reflexivity |].
  destruct (String.eqb x y) eqn:E.
  - apply String.eqb_eq in E. subst. destruct (mem y V); reflexivity.
  - exact IH.
Qed.

Lemma env_rel_sym : forall V s s2, env_rel V s s2 -> env_rel V s2 s.
Proof.
  intros V s s2 H x. rewrite (H x). destruct (mem x V); [| reflexivity].
  destruct (lookup s x); cbn; rewrite ?sg_inv; reflexivity.
Qed.

Lemma env_rel_cons : forall V s s2 x v, env_rel V s s2 -> mem x V = false ->
  env_rel V ((x, v) :: s) ((x, v) :: s2).
Proof.
  intros V s s2 x v H Hx y. cbn. destruct (String.eqb y x) eqn:E.
  - apply String.eqb_eq in E. subst. rewrite Hx. reflexivity.
  - apply H.
Qed.

Lemma eval_atom : forall V e s s2, sym_atom V e = true -> env_rel V s s2 ->
  eval s2 (ren_atom sg e) = option_map sg (eval s e).
Proof.
  intros V e s s2 Ha H. destruct e; cbn in Ha |- *; try discriminate.
  - rewrite (H x), Ha. reflexivity.
  - reflexivity.
Qed.

(** The right fold [eval] runs for [EFold]. *)
Definition efold (ev : value -> value -> option value) (vi : value) : value -> option value :=
  fix go (v : value) : option value :=
    match v with
    | VNil => Some vi
    | VCons h t => match go t with Some va => ev h va | None => None end
    | _ => None
    end.

Lemma eval_fold_eq : forall E l i x acc b, eval E (EFold l i x acc b) =
  match eval E l, eval E i with
  | Some vl, Some vi => efold (fun h va => eval ((x, h) :: (acc, va) :: E) b) vi vl
  | _, _ => None
  end.
Proof. reflexivity. Qed.

Lemma efold_ext : forall ev1 ev2 vi vl, (forall h va, ev1 h va = ev2 h va) -> efold ev1 vi vl = efold ev2 vi vl.
Proof.
  intros ev1 ev2 vi vl H. induction vl as [| | | | | | | | h _ t IHt]; cbn; auto.
  fold (efold ev1 vi t) (efold ev2 vi t). rewrite IHt. destruct (efold ev2 vi t); auto.
Qed.

Lemma eval_ren : forall e V s s2, expr_ok V e = true -> env_rel V s s2 ->
  eval s2 (ren_e sg V e) = eval s e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | t a IHa | t a IHa
                 | a IHa x l IHl y r IHr | c IHc a IHa b IHb | x a IHa b IHb | t | h IHh tl IHt
                 | l IHl i IHi x acc b IHb];
    intros V s s2 Ok H; cbn [expr_ok] in Ok; cbn [ren_e].
  - apply negb_true_iff in Ok. cbn. rewrite (H x), Ok. reflexivity.
  - reflexivity.
  - cbn. rewrite (IHa V s s2 Ok H). reflexivity.
  - destruct (is_oeq o && sym_eq V a b) eqn:Es.
    + apply andb_true_iff in Es as [Eo Es]. destruct o; try discriminate.
      unfold sym_eq in Es. apply andb_true_iff in Es as [Es _]. apply andb_true_iff in Es as [Ea Eb].
      cbn. rewrite (eval_atom V a s s2 Ea H), (eval_atom V b s s2 Eb H).
      destruct (eval s a), (eval s b); cbn; auto. rewrite value_eqb_sg. reflexivity.
    + cbn in Ok. apply andb_true_iff in Ok as [Oa Ob].
      cbn. rewrite (IHa V s s2 Oa H), (IHb V s s2 Ob H). reflexivity.
  - apply andb_true_iff in Ok as [Oa Ob]. cbn. rewrite (IHa V s s2 Oa H), (IHb V s s2 Ob H). reflexivity.
  - cbn. rewrite (IHa V s s2 Ok H). reflexivity.
  - cbn. rewrite (IHa V s s2 Ok H). reflexivity.
  - cbn. rewrite (IHa V s s2 Ok H). reflexivity.
  - cbn. rewrite (IHa V s s2 Ok H). reflexivity.
  - apply andb_true_iff in Ok as [Ok Or]. apply andb_true_iff in Ok as [Ok Ol].
    apply andb_true_iff in Ok as [Ok Oy]. apply andb_true_iff in Ok as [Oa Ox].
    apply negb_true_iff in Ox, Oy.
    cbn. rewrite (IHa V s s2 Oa H).
    destruct (eval s a) as [[] |]; auto.
    + apply IHl; [exact Ol | apply env_rel_cons; auto].
    + apply IHr; [exact Or | apply env_rel_cons; auto].
  - apply andb_true_iff in Ok as [Ok Ob]. apply andb_true_iff in Ok as [Oc Oa].
    cbn. rewrite (IHc V s s2 Oc H), (IHa V s s2 Oa H), (IHb V s s2 Ob H). reflexivity.
  - apply andb_true_iff in Ok as [Ok Ob]. apply andb_true_iff in Ok as [Oa Ox]. apply negb_true_iff in Ox.
    cbn. rewrite (IHa V s s2 Oa H). destruct (eval s a); auto.
    apply IHb; [exact Ob | apply env_rel_cons; auto].
  - reflexivity.
  - apply andb_true_iff in Ok as [Oh Ot]. cbn. rewrite (IHh V s s2 Oh H), (IHt V s s2 Ot H). reflexivity.
  - apply andb_true_iff in Ok as [Ok Ob]. apply andb_true_iff in Ok as [Ok Oa].
    apply andb_true_iff in Ok as [Ok Ox]. apply andb_true_iff in Ok as [Ol Oi].
    apply negb_true_iff in Ox, Oa.
    rewrite !eval_fold_eq. rewrite (IHl V s s2 Ol H), (IHi V s s2 Oi H).
    destruct (eval s l), (eval s i); auto.
    apply efold_ext. intros h va. apply IHb; [exact Ob |].
    apply env_rel_cons; [apply env_rel_cons |]; auto.
Qed.

Lemma pats_ren : forall C V r s s2 ps i vs, sym_pats_ok C V r i ps = true -> env_rel V s s2 ->
  (Forall2 (pmatch s) ps vs <-> Forall2 (pmatch s2) (ren_pats sg C r i ps) (ren_from sg C r i vs)).
Proof.
  intros C V r s s2 ps. induction ps as [|p ps IH]; intros i vs Ok H; destruct vs as [|v vs]; cbn.
  - split; constructor.
  - split; intros F; inversion F.
  - destruct p; split; intros F; inversion F.
  - destruct p as [x | | c]; cbn in Ok.
    + apply andb_true_iff in Ok as [Ex Ok]. apply Bool.eqb_prop in Ex.
      split; intros F; inversion F as [| ? ? ? ? Hp Hr]; subst; constructor.
      * cbn in Hp |- *. rewrite (H x), Ex, Hp. destruct (scol C r i); reflexivity.
      * apply (IH (S i) vs Ok H). exact Hr.
      * cbn in Hp |- *. rewrite (H x), Ex in Hp. destruct (scol C r i).
        -- destruct (lookup s x) as [w|]; cbn in Hp; [| discriminate].
           injection Hp as Hp. apply sg_inj in Hp. subst. reflexivity.
        -- exact Hp.
      * apply (IH (S i) vs Ok H). exact Hr.
    + split; intros F; inversion F as [| ? ? ? ? Hp Hr]; subst; constructor; cbn; auto;
        apply (IH (S i) vs Ok H); exact Hr.
    + split; intros F; inversion F as [| ? ? ? ? Hp Hr]; subst; constructor.
      * cbn in Hp |- *. subst. reflexivity.
      * apply (IH (S i) vs Ok H). exact Hr.
      * cbn in Hp |- *. destruct (scol C r i); [apply sg_inj |]; exact Hp.
      * apply (IH (S i) vs Ok H). exact Hr.
Qed.

(** An atom's facts: [Q] is [P] renamed. *)
Lemma atom_ren : forall C V (P Q : fset) r s s2 ps, sym_pats_ok C V r 0 ps = true -> env_rel V s s2 ->
  (forall f, Q f <-> P (rnf sg C f)) ->
  ((exists vs, P (r, vs) /\ Forall2 (pmatch s) ps vs) <->
   (exists vs, Q (r, vs) /\ Forall2 (pmatch s2) (ren_pats sg C r 0 ps) vs)).
Proof.
  intros C V P Q r s s2 ps Ok H HQ. split.
  - intros [vs [Hp Hm]]. exists (ren_from sg C r 0 vs). split.
    + apply HQ. unfold rnf. cbn. rewrite ren_from_inv. exact Hp.
    + apply (pats_ren C V r s s2 ps 0 vs Ok H). exact Hm.
  - intros [vs2 [Hq Hm]]. exists (ren_from sg C r 0 vs2). split.
    + apply HQ in Hq. exact Hq.
    + apply (pats_ren C V r s s2 ps 0 _ Ok H). rewrite ren_from_inv. exact Hm.
Qed.

Lemma holds_ren : forall C V (P Q : fset) s s2 l, sym_lit_ok C V l = true -> env_rel V s s2 ->
  (forall f, Q f <-> P (rnf sg C f)) ->
  (holds P s l <-> holds Q s2 (ren_lit sg C V l)).
Proof.
  intros C V P Q s s2 l Ok H HQ. destruct l as [r ps | r ps | x e | e | x e]; cbn in Ok |- *.
  - apply (atom_ren C V P Q r s s2 ps Ok H HQ).
  - rewrite (atom_ren C V P Q r s s2 ps Ok H HQ). reflexivity.
  - rewrite (H x). destruct (mem x V).
    + rewrite (eval_atom V e s s2 Ok H). split.
      * intros [v [Ev Lv]]. exists (sg v). rewrite Ev, Lv. auto.
      * intros [v [Ev Lv]]. destruct (eval s e) as [a|] eqn:Ea; [| discriminate].
        destruct (lookup s x) as [b|]; [| discriminate]. cbn in Ev, Lv.
        injection Ev as Ev. injection Lv as Lv. subst. apply sg_inj in Lv. subst. eauto.
    + rewrite (eval_ren e V s s2 Ok H). reflexivity.
  - rewrite (eval_ren e V s s2 Ok H). reflexivity.
  - apply andb_true_iff in Ok as [Ox Ok]. apply negb_true_iff in Ox.
    rewrite (H x), Ox, (eval_ren e V s s2 Ok H). reflexivity.
Qed.

Lemma body_ren : forall C V (P Q : fset) s s2 bd, forallb (sym_lit_ok C V) bd = true -> env_rel V s s2 ->
  (forall f, Q f <-> P (rnf sg C f)) ->
  (Forall (holds P s) bd <-> Forall (holds Q s2) (map (ren_lit sg C V) bd)).
Proof.
  intros C V P Q s s2 bd Ok H HQ. induction bd as [|l bd IH]; cbn in Ok |- *; [split; constructor |].
  apply andb_true_iff in Ok as [Ol Ok]. rewrite !Forall_cons_iff, (holds_ren C V P Q s s2 l Ol H HQ), (IH Ok).
  reflexivity.
Qed.

End Lemmas.

(** ** Rules: consequences under the renaming *)

Section Rules.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
(** A string of at most 7 bytes stands for its [pack]. *)
Hypothesis sg_short : forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w).

Lemma eval_exprs_len : forall E es vs, eval_exprs E es = Some vs -> length vs = length es.
Proof.
  intros E es. induction es as [|e es IH]; intros vs H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (eval E e), (eval_exprs E es) as [vs'|] eqn:Ev; try discriminate.
    injection H as <-. cbn. rewrite (IH vs' eq_refl). reflexivity.
Qed.

Lemma ren_args_length : forall C V h i es, length (ren_args sg C V h i es) = length es.
Proof. intros C V h i es. revert i. induction es; intros i; cbn; auto. Qed.

Lemma guard_short_holds : forall (P : fset) s x e, guard_short x e = true -> holds P s (LGuard e) ->
  exists w, lookup s x = Some (VStr w) /\ (String.length w <= 7)%nat.
Proof.
  intros P s x e G Hh. cbn [holds] in Hh.
  destruct e as [| | | o a b | | | | | | | | | | |]; try (cbn in G; discriminate).
  destruct o; try (cbn in G; discriminate);
  (destruct a as [| | o' a | | | | | | | | | | | |]; try (cbn in G; discriminate);
   destruct o'; try (cbn in G; discriminate);
   destruct a as [y | | | | | | | | | | | | | |]; try (cbn in G; discriminate);
   destruct b as [| v t | | | | | | | | | | | | |]; try (cbn in G; discriminate);
   destruct v as [| | k | | | | | |]; try (cbn in G; discriminate);
   cbn in G; apply andb_true_iff in G as [Ex Sk]; apply String.eqb_eq in Ex; subst y;
   unfold short_k in Sk; apply andb_true_iff in Sk as [S0 S7]; apply Z.leb_le in S0, S7;
   cbn in Hh; destruct (lookup s x) as [v|]; [| discriminate];
   destruct v as [| | | w | | | | |]; try (cbn in Hh; discriminate);
   exists w; split; [reflexivity |]; cbn in Hh; injection Hh as Hh).
  - apply Z.ltb_lt in Hh. lia.
  - apply Z.leb_le in Hh. lia.
  - unfold value_eqb in Hh. destruct (value_eq_dec _ _) as [E|]; [| discriminate]. injection E as E. lia.
Qed.

Lemma body_short_holds : forall (P : fset) s x bd, body_short x bd = true -> Forall (holds P s) bd ->
  exists w, lookup s x = Some (VStr w) /\ (String.length w <= 7)%nat.
Proof.
  intros P s x bd B F. unfold body_short in B. apply existsb_exists in B as [l [Hin G]].
  destruct l; try discriminate. rewrite Forall_forall in F. eapply guard_short_holds; [exact G |]. apply F, Hin.
Qed.

Lemma eval_arg_ren : forall C V h bd gen (P : fset) s s2 i e,
  (if scol C h i then sym_atom V e || short_var V bd gen e else expr_ok V e) = true ->
  env_rel sg V s s2 -> Forall (holds P s) bd ->
  eval s2 (ren_arg sg C V h i e) = option_map (fun v => if scol C h i then sg v else v) (eval s e).
Proof.
  intros C V h bd gen P s s2 i e Ok H F. unfold ren_arg. revert Ok. destruct (scol C h i); intros Ok.
  - destruct (sym_atom V e) eqn:Sa; [apply (eval_atom sg V e s s2 Sa H) |].
    rewrite orb_false_l in Ok. destruct e as [x | | | | | | | | | | | | | |]; try discriminate.
    unfold short_var in Ok. apply andb_true_iff in Ok as [Ok Bs]. apply andb_true_iff in Ok as [Nx _].
    apply negb_true_iff in Nx.
    destruct (body_short_holds P s x bd Bs F) as [w [Lw Sw]].
    assert (L2 : lookup s2 x = Some (VStr w)) by (rewrite (H x), Nx; exact Lw).
    rewrite (eval_pk_e s2 x w L2). cbn. rewrite Lw. cbn. rewrite (sg_short w Sw). reflexivity.
  - rewrite (eval_ren sg sg_inv e V s s2 Ok H). destruct (eval s e); reflexivity.
Qed.

Lemma eval_args_ren : forall C V h bd gen (P : fset) s s2 es i,
  sym_args_ok C V h bd gen i es = true -> env_rel sg V s s2 -> Forall (holds P s) bd ->
  eval_exprs s2 (ren_args sg C V h i es) = option_map (ren_from sg C h i) (eval_exprs s es).
Proof.
  intros C V h bd gen P s s2 es. induction es as [|e es IH]; intros i Ok H F;
    cbn [sym_args_ok ren_args eval_exprs] in Ok |- *; [reflexivity |].
  apply andb_true_iff in Ok as [Oe Ok].
  rewrite (eval_arg_ren C V h bd gen P s s2 i e Oe H F), (IH (S i) Ok H F).
  destruct (eval s e), (eval_exprs s es); reflexivity.
Qed.

Lemma agg_group_ren : forall C rl e (P Q : fset) k v, rule_ok C rl = true -> ragg rl = Some e ->
  (forall f, Q f <-> P (rnf sg C f)) ->
  (agg_group P rl e k v <->
   agg_group Q (ren_rule sg C rl) (ren_e sg (rule_syms C rl) e) (ren_from sg C (head rl) 0 k) v).
Proof.
  intros C rl e P Q k v Ok Eg HQ. unfold rule_ok in Ok. rewrite Eg in Ok.
  apply andb_true_iff in Ok as [Ok Og]. apply andb_true_iff in Ok as [Ob Oa].
  apply andb_true_iff in Og as [Oe _]. set (V := rule_syms C rl) in *.
  unfold agg_group. cbn [ren_rule body head_args]. fold V. split.
  - intros [s [Hb [He Hv]]]. exists (ren_env sg V s).
    assert (R : env_rel sg V s (ren_env sg V s)) by apply env_rel_ren.
    split; [apply (body_ren sg sg_inv C V P Q s _ _ Ob R HQ); exact Hb |].
    split; [rewrite (eval_args_ren C V (head rl) (body rl) (generative rl) P s _ _ 0 Oa R Hb), He; reflexivity |].
    rewrite (eval_ren sg sg_inv e V s _ Oe R). exact Hv.
  - intros [s2 [Hb2 [He2 Hv2]]]. set (s := ren_env sg V s2).
    assert (R : env_rel sg V s s2) by (apply env_rel_sym; [exact sg_inv | apply env_rel_ren]).
    assert (Hb : Forall (holds P s) (body rl)) by (apply (body_ren sg sg_inv C V P Q s s2 _ Ob R HQ); exact Hb2).
    exists s. split; [exact Hb |].
    rewrite (eval_args_ren C V (head rl) (body rl) (generative rl) P s s2 _ 0 Oa R Hb) in He2.
    destruct (eval_exprs s (head_args rl)) as [k'|]; [| discriminate]. injection He2 as He2.
    apply ren_from_inj in He2; [| exact sg_inv]. subst k'.
    split; [reflexivity |]. rewrite <- (eval_ren sg sg_inv e V s s2 Oe R). exact Hv2.
Qed.

Theorem consequence_ren : forall C rl (P Q : fset), rule_ok C rl = true ->
  (forall f, Q f <-> P (rnf sg C f)) ->
  forall f, consequence P rl f <-> consequence Q (ren_rule sg C rl) (rnf sg C f).
Proof.
  intros C rl P Q Ok HQ f.
  pose proof Ok as Ok0. unfold rule_ok in Ok.
  apply andb_true_iff in Ok as [Ok Og]. apply andb_true_iff in Ok as [Ob Oa].
  set (V := rule_syms C rl) in *.
  unfold consequence. cbn [ren_rule ragg]. fold V.
  destruct (ragg rl) as [e|] eqn:Eg; cbn [option_map].
  - (* an aggregate *)
    apply andb_true_iff in Og as [_ Nc]. apply negb_true_iff in Nc.
    unfold agg_consequence. cbn [ren_rule head]. split.
    + intros [k [l [[v Hv] [Hs [Hl Hf]]]]].
      assert (Lk : length k = length (head_args rl)).
      { destruct Hv as [s [_ [He _]]]. exact (eval_exprs_len _ _ _ He). }
      exists (ren_from sg C (head rl) 0 k), l.
      split; [exists v; apply (agg_group_ren C rl e P Q k v Ok0 Eg HQ); exact Hv |].
      split; [exact Hs |]. split.
      * intros w. rewrite (Hl w). apply (agg_group_ren C rl e P Q k w Ok0 Eg HQ).
      * subst f. unfold rnf. cbn [fst snd]. rewrite (ren_from_app sg C (head rl) k [list_to_value l] 0).
        cbn. rewrite Lk, Nc. reflexivity.
    + intros [k2 [l [[v Hv] [Hs [Hl Hf]]]]].
      set (k := ren_from sg C (head rl) 0 k2).
      assert (E2 : k2 = ren_from sg C (head rl) 0 k) by (unfold k; rewrite ren_from_inv; [reflexivity | exact sg_inv]).
      assert (Lk : length k2 = length (head_args rl)).
      { destruct Hv as [s [_ [He _]]]. cbn [ren_rule head_args] in He.
        rewrite (eval_exprs_len _ _ _ He), ren_args_length. reflexivity. }
      exists k, l. rewrite E2 in Hv, Hl.
      split; [exists v; apply (agg_group_ren C rl e P Q k v Ok0 Eg HQ); exact Hv |].
      split; [exact Hs |]. split.
      * intros w. rewrite (Hl w). symmetry. apply (agg_group_ren C rl e P Q k w Ok0 Eg HQ).
      * rewrite <- (rnf_inv sg sg_inv C f), Hf. unfold rnf. cbn [fst snd].
        rewrite (ren_from_app sg C (head rl) k2 [list_to_value l] 0). cbn. rewrite Lk, Nc. reflexivity.
  - (* a plain rule *)
    unfold plain_consequence. cbn [ren_rule head head_args body]. fold V. split.
    + intros [s [vs [Hb [He Hf]]]]. exists (ren_env sg V s), (ren_from sg C (head rl) 0 vs).
      assert (R : env_rel sg V s (ren_env sg V s)) by apply env_rel_ren.
      split; [apply (body_ren sg sg_inv C V P Q s _ _ Ob R HQ); exact Hb |].
      split; [rewrite (eval_args_ren C V (head rl) (body rl) (generative rl) P s _ _ 0 Oa R Hb), He; reflexivity |].
      subst f. reflexivity.
    + intros [s2 [vs2 [Hb2 [He2 Hf2]]]]. set (s := ren_env sg V s2).
      assert (R : env_rel sg V s s2) by (apply env_rel_sym; [exact sg_inv | apply env_rel_ren]).
      assert (Hb : Forall (holds P s) (body rl)) by (apply (body_ren sg sg_inv C V P Q s s2 _ Ob R HQ); exact Hb2).
      rewrite (eval_args_ren C V (head rl) (body rl) (generative rl) P s s2 _ 0 Oa R Hb) in He2.
      destruct (eval_exprs s (head_args rl)) as [vs|] eqn:He; [| discriminate]. injection He2 as He2.
      exists s, vs. split; [exact Hb |]. split; [exact He |].
      rewrite <- (rnf_inv sg sg_inv C f), Hf2, <- He2. unfold rnf. cbn. rewrite ren_from_inv; [reflexivity | exact sg_inv].
Qed.

End Rules.

(** ** Ticks under the renaming *)

Section Tick.
Variable sg : value -> value.
Hypothesis sg_inv : forall v, sg (sg v) = v.
Hypothesis sg_short : forall w, (String.length w <= 7)%nat -> sg (VStr w) = VInt (pack w).
Variable C : list col.

(** [d2] is [d] renamed (as sets). *)
Definition corr (d d2 : db) : Prop := forall f, In f d2 <-> In (rnf sg C f) d.

Lemma corr_map : forall d, corr d (map (rnf sg C) d).
Proof.
  intros d f. rewrite in_map_iff. split.
  - intros [g [<- Hg]]. rewrite (rnf_inv sg sg_inv C g). exact Hg.
  - intros H. exists (rnf sg C f). split; [apply (rnf_inv sg sg_inv) | exact H].
Qed.

Lemma corr_sym : forall d d2, corr d d2 -> forall f, In f d <-> In (rnf sg C f) d2.
Proof. intros d d2 H f. rewrite (H (rnf sg C f)), (rnf_inv sg sg_inv C f). reflexivity. Qed.

(** Both sides strictly sorted: [d2] is the renamed [d], re-sorted. *)
Lemma corr_norm : forall d d2, corr d d2 -> StronglySorted flt d2 -> d2 = norm (map (rnf sg C) d).
Proof.
  intros d d2 H S2. apply fsorted_unique; [exact S2 | apply (proj2 (norm_spec _)) |].
  intros f. rewrite (proj1 (norm_spec _)), (corr_map d f). apply H.
Qed.

Lemma corr_norm' : forall d d2, corr d d2 -> StronglySorted flt d -> d = norm (map (rnf sg C) d2).
Proof.
  intros d d2 H S1. apply fsorted_unique; [exact S1 | apply (proj2 (norm_spec _)) |].
  intros f. rewrite (proj1 (norm_spec _)), in_map_iff. split.
  - intros Hf. exists (rnf sg C f). split; [apply (rnf_inv sg sg_inv) | apply H; rewrite (rnf_inv sg sg_inv); exact Hf].
  - intros [g [<- Hg]]. apply H in Hg. exact Hg.
Qed.

(** What a rule needs: used by equality only, and well typed before and
    after the renaming. *)
Definition rok (D D2 : list reldecl) (r : rule) : Prop :=
  rule_ok C r = true /\ check_rule D r = true /\ check_rule D2 (ren_rule sg C r) = true.

Lemma apply_rule_ren : forall D D2 r d d2, rok D D2 r -> corr d d2 ->
  forall f, In f (apply_rule d2 (ren_rule sg C r)) <-> In (rnf sg C f) (apply_rule d r).
Proof.
  intros D D2 r d d2 [Ok [Ck Ck2]] Hc f.
  rewrite (apply_rule_iff D2 _ d2 f Ck2), (apply_rule_iff D r d _ Ck).
  rewrite (consequence_ren sg sg_inv sg_short C r (in_db d) (in_db d2) Ok Hc (rnf sg C f)).
  rewrite (rnf_inv sg sg_inv C f). reflexivity.
Qed.

Lemma outs_ren : forall D D2 rs d d2, Forall (rok D D2) rs -> corr d d2 ->
  forall f, In f (flat_map (apply_rule d2) (map (ren_rule sg C) rs)) <-> In (rnf sg C f) (flat_map (apply_rule d) rs).
Proof.
  intros D D2 rs d d2 Hr Hc f. induction rs as [|r rs IH]; cbn; [tauto |].
  inversion Hr as [| ? ? Hr0 Hrs]; subst.
  rewrite !in_app_iff, (apply_rule_ren D D2 r d d2 Hr0 Hc f), (IH Hrs). reflexivity.
Qed.

Lemma ch_iff : forall src rs acc, StronglySorted flt acc ->
  (snd (apply_all src rs acc) = false <-> forall x, In x (flat_map (apply_rule src) rs) -> In x acc).
Proof.
  intros src rs acc Sa. destruct (apply_all_spec src rs acc) as [A [U [S [_ G]]]]. split; [exact U |].
  intros Hin. destruct (snd (apply_all src rs acc)) eqn:E; [| reflexivity]. exfalso.
  specialize (G eq_refl). specialize (S Sa).
  assert (Inc : incl (fst (apply_all src rs acc)) acc).
  { intros x Hx. apply A in Hx as [Hx | Hx]; auto. }
  pose proof (NoDup_incl_length (sorted_nodup _ S) Inc). lia.
Qed.

Lemma apply_all_ren : forall D D2 rs d d2 acc acc2, Forall (rok D D2) rs -> corr d d2 -> corr acc acc2 ->
  StronglySorted flt acc -> StronglySorted flt acc2 ->
  corr (fst (apply_all d rs acc)) (fst (apply_all d2 (map (ren_rule sg C) rs) acc2)) /\
  snd (apply_all d rs acc) = snd (apply_all d2 (map (ren_rule sg C) rs) acc2).
Proof.
  intros D D2 rs d d2 acc acc2 Hr Hc Ha Sa Sa2.
  destruct (apply_all_spec d rs acc) as [A1 _]. destruct (apply_all_spec d2 (map (ren_rule sg C) rs) acc2) as [A2 _].
  split.
  - intros f. rewrite A2, A1, (Ha f), (outs_ren D D2 rs d d2 Hr Hc f). reflexivity.
  - pose proof (ch_iff d rs acc Sa) as I1. pose proof (ch_iff d2 (map (ren_rule sg C) rs) acc2 Sa2) as I2.
    assert (X : (forall x, In x (flat_map (apply_rule d) rs) -> In x acc) <->
                (forall x, In x (flat_map (apply_rule d2) (map (ren_rule sg C) rs)) -> In x acc2)).
    { split; intros H x Hx.
      - apply (outs_ren D D2 rs d d2 Hr Hc x) in Hx. apply Ha. exact (H _ Hx).
      - apply (corr_sym acc acc2 Ha). apply H. apply (outs_ren D D2 rs d d2 Hr Hc).
        rewrite (rnf_inv sg sg_inv C x). exact Hx. }
    destruct (snd (apply_all d rs acc)), (snd (apply_all d2 (map (ren_rule sg C) rs) acc2)); auto.
    + apply I1, X, I2. reflexivity.
    + symmetry. apply I2, X, I1. reflexivity.
Qed.

Lemma existsb_lit_ren : forall hs V ls,
  existsb (fun l => match l with LPos x _ | LNeg x _ => mem x hs | _ => false end) (map (ren_lit sg C V) ls) =
  existsb (fun l => match l with LPos x _ | LNeg x _ => mem x hs | _ => false end) ls.
Proof. intros hs V ls. induction ls as [|l ls IH]; cbn; [reflexivity |]. rewrite IH. destruct l; reflexivity. Qed.

Lemma heads_ren : forall rs, heads (map (ren_rule sg C) rs) = heads rs.
Proof. intros rs. unfold heads. rewrite map_map. reflexivity. Qed.

Lemma reads_own_ren : forall rs, reads_own (map (ren_rule sg C) rs) = reads_own rs.
Proof.
  intros rs. unfold reads_own. rewrite heads_ren. generalize (heads rs) as hs. intros hs.
  induction rs as [|r rs IH]; cbn; [reflexivity |]. rewrite IH. cbn [ren_rule body]. rewrite existsb_lit_ren. reflexivity.
Qed.

Lemma saturate_ref_ren : forall D D2 n rs d d2, Forall (rok D D2) rs ->
  StronglySorted flt d -> StronglySorted flt d2 -> corr d d2 ->
  match saturate_ref n rs d, saturate_ref n (map (ren_rule sg C) rs) d2 with
  | Some M, Some M2 => corr M M2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros D D2 n. induction n as [|n IH]; intros rs d d2 Hr S1 S2 Hc; [exact I |].
  cbn [saturate_ref]. rewrite reads_own_ren.
  destruct (apply_all_ren D D2 rs d d2 d d2 Hr Hc Hc S1 S2) as [Hc' Hch].
  destruct (apply_all_spec d rs d) as [_ [_ [Ss1 _]]]. destruct (apply_all_spec d2 (map (ren_rule sg C) rs) d2) as [_ [_ [Ss2 _]]].
  revert Hc' Hch Ss1 Ss2.
  destruct (apply_all d rs d) as [d' ch]. destruct (apply_all d2 (map (ren_rule sg C) rs) d2) as [d2' ch2].
  cbn [fst snd]. intros Hc' Hch Ss1 Ss2. subst ch2. cbn beta iota zeta.
  destruct (negb (reads_own rs)); [exact Hc' |]. destruct ch; [| exact Hc].
  apply (IH rs d' d2' Hr (Ss1 S1) (Ss2 S2) Hc').
Qed.

Lemma run_strata_sorted_s : forall fuel ss d M, StronglySorted flt d -> run_strata fuel ss d = Some M -> StronglySorted flt M.
Proof.
  intros fuel ss. induction ss as [|s ss IH]; intros d M Sd H; cbn in H; [injection H as <-; exact Sd |].
  destruct (saturate fuel s d) as [d1|] eqn:E; [| discriminate].
  exact (IH d1 M (saturate_sorted _ _ _ _ Sd E) H).
Qed.

Lemma run_strata_ren : forall D D2 n ss d d2, Forall (Forall (rok D D2)) ss ->
  StronglySorted flt d -> StronglySorted flt d2 -> corr d d2 ->
  match run_strata n ss d, run_strata n (map (map (ren_rule sg C)) ss) d2 with
  | Some M, Some M2 => corr M M2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros D D2 n ss. induction ss as [|s ss IH]; intros d d2 Hr S1 S2 Hc; cbn [run_strata map]; [exact Hc |].
  inversion Hr as [| ? ? Hs Hss]; subst.
  rewrite !saturate_eq.
  pose proof (saturate_ref_ren D D2 n s d d2 Hs S1 S2 Hc) as H. revert H.
  destruct (saturate_ref n s d) as [M|] eqn:E1; destruct (saturate_ref n (map (ren_rule sg C) s) d2) as [M2|] eqn:E2;
    intros H; try contradiction; [| exact I].
  apply (IH M M2 Hss (saturate_ref_sorted _ _ _ _ S1 E1) (saturate_ref_sorted _ _ _ _ S2 E2) H).
Qed.

Lemma find_decl_retype : forall D x, find_decl (map (retype C) D) x = option_map (retype C) (find_decl D x).
Proof. intros D x. induction D as [|d D IH]; cbn; [reflexivity |]. destruct (String.eqb (rname d) x); auto. Qed.

Lemma has_role_ren : forall D ro f, has_role (map (retype C) D) ro f = has_role D ro (rnf sg C f).
Proof. intros D ro f. unfold has_role. cbn [rnf fst]. rewrite find_decl_retype. destruct (find_decl D (fst f)); reflexivity. Qed.

Lemma tick_outs_sorted : forall fuel p st inp s' o, StronglySorted flt st ->
  tick fuel p st inp = Some (s', o) -> StronglySorted flt o.
Proof.
  intros fuel p st inp s' o Ss H. rewrite tick_eq in H.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|] eqn:E; [| discriminate].
  injection H as _ <-. rewrite outputs_eq. apply sorted_filter.
  exact (run_strata_sorted_s _ _ _ _ (add_facts_sorted _ _ Ss) E).
Qed.

Lemma rok_of_wf : forall p, sym_ok C p = true -> wf_prog p = true -> wf_prog (sym_prog sg C p) = true ->
  Forall (Forall (rok (decls p) (map (retype C) (decls p)))) (strata p) /\
  Forall (rok (decls p) (map (retype C) (decls p))) (next_rules p).
Proof.
  intros p Hs W W2. unfold sym_ok in Hs. apply andb_true_iff in Hs as [Hs Hn].
  unfold wf_prog in W, W2. cbn [decls strata next_rules sym_prog] in W2.
  repeat rewrite andb_true_iff in W, W2.
  destruct W as [[[[Wc _] Wn] _] _]. destruct W2 as [[[[Wc2 _] Wn2] _] _].
  rewrite forallb_forall in Hs, Hn, Wc, Wn, Wc2, Wn2. split.
  - apply Forall_forall. intros s Hin. apply Forall_forall. intros r Hr.
    assert (Hc : In r (concat (strata p))) by (apply in_concat; eauto).
    split; [apply Hs, Hc |]. split; [apply Wc, Hc |]. apply Wc2.
    apply in_concat. exists (map (ren_rule sg C) s). split; apply in_map; auto.
  - apply Forall_forall. intros r Hr. split; [apply Hn, Hr |]. split; [apply Wn, Hr |]. apply Wn2, in_map, Hr.
Qed.

(** The renamed program's tick, from the renamed state and inputs, succeeds
    exactly when the program's does, with the renamed next state and
    outputs. *)
Theorem tick_ren : forall fuel p st st2 inp,
  sym_ok C p = true -> wf_prog p = true -> wf_prog (sym_prog sg C p) = true ->
  StronglySorted flt st -> StronglySorted flt st2 -> corr st st2 ->
  match tick fuel p st inp, tick fuel (sym_prog sg C p) st2 (map (rnf sg C) inp) with
  | Some (s', o), Some (s2', o2) => corr s' s2' /\ corr o o2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fuel p st st2 inp Hs W W2 S1 S2 Hc.
  destruct (rok_of_wf p Hs W W2) as [Rs Rn].
  rewrite !tick_eq. cbn [strata next_rules decls sym_prog].
  assert (Ha : corr (add_facts inp st) (add_facts (map (rnf sg C) inp) st2)).
  { intros f. split.
    - intros Hf. apply in_add_facts in Hf as [Hf | Hf].
      + apply add_facts_in. apply (corr_map inp f), Hf.
      + apply add_facts_keep, Hc, Hf.
    - intros Hf. apply in_add_facts in Hf as [Hf | Hf].
      + apply add_facts_in. apply (corr_map inp f), Hf.
      + apply add_facts_keep, Hc, Hf. }
  pose proof (run_strata_ren _ _ fuel (strata p) _ _ Rs (add_facts_sorted inp st S1)
    (add_facts_sorted (map (rnf sg C) inp) st2 S2) Ha) as H. revert H.
  destruct (run_strata fuel (strata p) (add_facts inp st)) as [d|];
    destruct (run_strata fuel (map (map (ren_rule sg C)) (strata p)) (add_facts (map (rnf sg C) inp) st2)) as [d2|];
    intros H; try contradiction; [| exact I].
  cbn beta iota zeta. split.
  - destruct (apply_all_ren _ _ (next_rules p) d d2 [] [] Rn H ltac:(intros f; cbn; tauto)
      ltac:(constructor) ltac:(constructor)) as [Hn _]. exact Hn.
  - intros f. rewrite !outputs_eq, !filter_In, (H f), has_role_ren. reflexivity.
Qed.

(** The headline: [tick] commutes with the renaming, up to sorting. From
    the renamed (and re-sorted) state and the renamed inputs, the renamed
    program's tick succeeds exactly when the program's does; its next state
    and outputs are the program's, renamed and re-sorted, and renaming them
    back and re-sorting gives the program's. *)
Theorem sym_tick : forall fuel p st inp,
  sym_ok C p = true -> wf_prog p = true -> wf_prog (sym_prog sg C p) = true -> StronglySorted flt st ->
  match tick fuel p st inp, tick fuel (sym_prog sg C p) (norm (map (rnf sg C) st)) (map (rnf sg C) inp) with
  | Some (s', o), Some (s2', o2) =>
      s2' = norm (map (rnf sg C) s') /\ o2 = norm (map (rnf sg C) o) /\
      s' = norm (map (rnf sg C) s2') /\ o = norm (map (rnf sg C) o2)
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fuel p st inp Hs W W2 S1.
  assert (S2 : StronglySorted flt (norm (map (rnf sg C) st))) by apply (proj2 (norm_spec _)).
  assert (Hc : corr st (norm (map (rnf sg C) st))).
  { intros f. rewrite (proj1 (norm_spec _)). apply corr_map. }
  pose proof (tick_ren fuel p st _ inp Hs W W2 S1 S2 Hc) as H. revert H.
  destruct (tick fuel p st inp) as [[s' o]|] eqn:E1;
    destruct (tick fuel (sym_prog sg C p) (norm (map (rnf sg C) st)) (map (rnf sg C) inp)) as [[s2' o2]|] eqn:E2;
    intros H; try contradiction; [| exact I].
  destruct H as [Hs' Ho].
  pose proof (tick_state_sorted _ _ _ _ _ _ E1) as T1. pose proof (tick_state_sorted _ _ _ _ _ _ E2) as T2.
  pose proof (tick_outs_sorted _ _ _ _ _ _ S1 E1) as O1. pose proof (tick_outs_sorted _ _ _ _ _ _ S2 E2) as O2.
  split; [apply corr_norm; assumption |]. split; [apply corr_norm; assumption |].
  split; apply corr_norm'; assumption.
Qed.

End Tick.

(** ** The analysis *)

(** Every string column: where the analysis starts. *)
Fixpoint str_idx (r : rel) (i : nat) (ts : list ty) : list col :=
  match ts with
  | [] => []
  | t :: ts' => (match t with TStr => [(r, i)] | _ => [] end) ++ str_idx r (S i) ts'
  end.
Definition str_cols (p : prog) : list col := flat_map (fun d => str_idx (rname d) 0 (rcols d)) (decls p).

(** The variables an expression mentions or binds. *)
Fixpoint evars_all (e : expr) : list string :=
  match e with
  | EVar x => [x]
  | EConst _ _ | ENil _ => []
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => evars_all a
  | EBin _ a b | EPair a b | ECons a b => evars_all a ++ evars_all b
  | ECase a x l y r => x :: y :: evars_all a ++ evars_all l ++ evars_all r
  | EIf c a b => evars_all c ++ evars_all a ++ evars_all b
  | ELet x a b => x :: evars_all a ++ evars_all b
  | EFold l i x acc b => x :: acc :: evars_all l ++ evars_all i ++ evars_all b
  end.

(** The symbol columns of a rule's body where [x] stands. *)
Fixpoint pat_cols (C : list col) (r : rel) (i : nat) (x : string) (ps : list pat) : list col :=
  match ps with
  | [] => []
  | PVar y :: ps' => (if String.eqb x y && scol C r i then [(r, i)] else []) ++ pat_cols C r (S i) x ps'
  | _ :: ps' => pat_cols C r (S i) x ps'
  end.
Definition var_cols (C : list col) (bd : list literal) (x : string) : list col :=
  flat_map (fun l => match l with LPos r ps | LNeg r ps => pat_cols C r 0 x ps | _ => [] end) bd.

(** What breaks [rule_ok]: the columns to give up. *)
Definition e_bad (C : list col) (V : list string) (bd : list literal) (e : expr) : list col :=
  if expr_ok V e then [] else flat_map (var_cols C bd) (filter (fun x => mem x V) (evars_all e)).

Fixpoint pats_bad (C : list col) (V : list string) (bd : list literal) (r : rel) (i : nat) (ps : list pat) : list col :=
  match ps with
  | [] => []
  | PVar x :: ps' => (if Bool.eqb (mem x V) (scol C r i) then [] else var_cols C bd x) ++ pats_bad C V bd r (S i) ps'
  | _ :: ps' => pats_bad C V bd r (S i) ps'
  end.

Definition lit_bad (C : list col) (V : list string) (bd : list literal) (l : literal) : list col :=
  match l with
  | LPos r ps | LNeg r ps => pats_bad C V bd r 0 ps
  | LBind x e => if mem x V then (if sym_atom V e then [] else var_cols C bd x) else e_bad C V bd e
  | LGuard e => e_bad C V bd e
  | LIn x e => (if mem x V then var_cols C bd x else []) ++ e_bad C V bd e
  end.

Fixpoint args_bad (C : list col) (V : list string) (h : rel) (bd : list literal) (gen : bool) (i : nat) (es : list expr) : list col :=
  match es with
  | [] => []
  | e :: es' =>
      (if scol C h i then (if sym_atom V e || short_var V bd gen e then [] else [(h, i)]) else e_bad C V bd e)
      ++ args_bad C V h bd gen (S i) es'
  end.

Definition rule_bad (C : list col) (rl : rule) : list col :=
  let V := rule_syms C rl in
  flat_map (lit_bad C V (body rl)) (body rl) ++
  args_bad C V (head rl) (body rl) (generative rl) 0 (head_args rl) ++
  match ragg rl with
  | None => []
  | Some e => e_bad C V (body rl) e ++
      (if scol C (head rl) (length (head_args rl)) then [(head rl, length (head_args rl))] else [])
  end.

Definition prog_bad (C : list col) (p : prog) : list col := flat_map (rule_bad C) (concat (strata p) ++ next_rules p).

Definition col_eqb (a b : col) : bool := String.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).

(** Give up what breaks [rule_ok] until nothing does (each round gives up at
    least one column, so the string columns' count of rounds suffices). *)
Fixpoint refine (n : nat) (C : list col) (p : prog) : list col :=
  match n with
  | O => C
  | S n' =>
      match prog_bad C p with
      | [] => C
      | B => refine n' (filter (fun c => negb (existsb (col_eqb c) B)) C) p
      end
  end.

(** The symbol columns of [p]: checked, so [sym_ok] holds whatever the
    fixpoint found ([sym_cols_ok]). *)
Definition sym_cols (p : prog) : list col :=
  let C0 := str_cols p in
  let C := refine (S (length C0)) C0 p in
  if sym_ok C p then C else [].

Lemma expr_ok_nil : forall e, expr_ok [] e = true.
Proof.
  induction e; cbn [expr_ok mem existsb]; rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; cbn; rewrite ?orb_true_r; reflexivity.
Qed.

Lemma pats_ok_nil : forall r i ps, sym_pats_ok [] [] r i ps = true.
Proof. intros r i ps. revert i. induction ps as [|[] ps IH]; intros i; cbn; auto. Qed.

Lemma pat_syms_nil : forall r i ps, pat_syms [] r i ps = [].
Proof. intros r i ps. revert i. induction ps as [|[] ps IH]; intros i; cbn; auto. Qed.

Lemma rule_syms_nil : forall rl, rule_syms [] rl = [].
Proof.
  intros rl. unfold rule_syms. induction (body rl) as [|l bd IH]; cbn; [reflexivity |].
  rewrite IH. destruct l; cbn; rewrite ?pat_syms_nil; reflexivity.
Qed.

Lemma args_ok_nil : forall h bd gen i es, sym_args_ok [] [] h bd gen i es = true.
Proof. intros h bd gen i es. revert i. induction es; intros i; cbn; rewrite ?expr_ok_nil, ?IHes; auto. Qed.

Lemma rule_ok_nil : forall rl, rule_ok [] rl = true.
Proof.
  intros rl. unfold rule_ok. rewrite rule_syms_nil, args_ok_nil.
  assert (Hb : forallb (sym_lit_ok [] []) (body rl) = true).
  { apply forallb_forall. intros l _. destruct l; cbn; rewrite ?pats_ok_nil, ?expr_ok_nil; reflexivity. }
  rewrite Hb. destruct (ragg rl); cbn; rewrite ?expr_ok_nil; reflexivity.
Qed.

(** The analysis is sound: what it returns is used only by equality. *)
Theorem sym_cols_ok : forall p, sym_ok (sym_cols p) p = true.
Proof.
  intros p. unfold sym_cols. cbv zeta.
  destruct (sym_ok (refine (S (length (str_cols p))) (str_cols p) p) p) eqn:E; [exact E |].
  unfold sym_ok. apply andb_true_iff. split; apply forallb_forall; intros; apply rule_ok_nil.
Qed.


(** ** The hypotheses can be met: [sg_pack]

    [unpack] reads a [pack] back; [sg_pack] swaps each string of at most 7
    bytes with its [pack] and leaves every other value alone. It is an
    involution meeting [sg_short] ([sg_pack_inv], [sg_pack_short]), so
    [sym_tick] holds of it ([sym_tick_pack]). The host's table adds the
    longer strings, as the negative integers, the same way. *)

Fixpoint digits (k : nat) (n : Z) : list Z :=
  match k with O => [] | S k' => (n mod 257)%Z :: digits k' (n / 257)%Z end.

Fixpoint horner (ds : list Z) : Z :=
  match ds with [] => 0%Z | d :: ds' => (d + 257 * horner ds')%Z end.

(** The bytes of a list of digits: its nonzero prefix (each digit less
    one), when only zeros follow. *)
Fixpoint undig (ds : list Z) : option (list Ascii.ascii) :=
  match ds with
  | [] => Some []
  | d :: ds' =>
      if (d =? 0)%Z then (if forallb (Z.eqb 0) ds' then Some [] else None)
      else match undig ds' with Some l => Some (Ascii.ascii_of_nat (Z.to_nat (d - 1)) :: l) | None => None end
  end.

Definition unpack (n : Z) : option string :=
  if ((0 <=? n) && (n <? 257 ^ 7))%Z then option_map string_of_list_ascii (undig (digits 7 n)) else None.

(** The digits [pack] reads from a list of bytes. *)
Definition dl (l : list Ascii.ascii) (k : nat) : list Z := map (fun i => (byte_l l (Z.of_nat i) + 1)%Z) (seq 0 k).

Lemma byte_l_succ : forall c r i, (0 <= i)%Z -> byte_l (c :: r) (i + 1) = byte_l r i.
Proof.
  intros c r i Hi. cbn. destruct (Z.eqb (i + 1) 0) eqn:E; [apply Z.eqb_eq in E; lia |].
  f_equal. lia.
Qed.

Lemma dl_cons : forall c r k, dl (c :: r) (S k) = (Z.of_nat (Ascii.nat_of_ascii c) + 1)%Z :: dl r k.
Proof.
  intros c r k. unfold dl. cbn [seq map]. f_equal. rewrite <- seq_shift, map_map.
  apply map_ext. intros i. rewrite Nat2Z.inj_succ, <- Z.add_1_r, byte_l_succ by lia. reflexivity.
Qed.

Lemma dl_nil : forall k, dl [] k = repeat 0%Z k.
Proof.
  intros k. unfold dl. generalize 0%nat. induction k as [|k IH]; intros s; cbn; [reflexivity |]. f_equal. apply IH.
Qed.

Lemma forallb_repeat0 : forall k, forallb (Z.eqb 0) (repeat 0%Z k) = true.
Proof. induction k; cbn; auto. Qed.

Lemma undig_dl : forall l k, (length l <= k)%nat -> undig (dl l k) = Some l.
Proof.
  induction l as [|c r IH]; intros k Hk.
  - rewrite dl_nil. destruct k as [|k]; cbn; [reflexivity |]. rewrite forallb_repeat0. reflexivity.
  - destruct k as [|k]; cbn in Hk; [lia |]. rewrite dl_cons. cbn [undig].
    destruct (Z.eqb (Z.of_nat (Ascii.nat_of_ascii c) + 1) 0) eqn:E; [apply Z.eqb_eq in E; lia |].
    rewrite (IH k) by lia. f_equal. f_equal.
    replace (Z.of_nat (Ascii.nat_of_ascii c) + 1 - 1)%Z with (Z.of_nat (Ascii.nat_of_ascii c)) by lia.
    rewrite Nat2Z.id. apply Ascii.ascii_nat_embedding.
Qed.

Lemma undig_bytes : forall ds l, undig ds = Some l -> Forall (fun d => (0 <= d <= 256)%Z) ds ->
  ds = dl l (length ds) /\ (length l <= length ds)%nat.
Proof.
  induction ds as [|d ds IH]; intros l H F; cbn in H.
  - injection H as <-. split; reflexivity.
  - inversion F as [| ? ? Fd Fs]; subst. destruct (Z.eqb d 0) eqn:E.
    + apply Z.eqb_eq in E. subst d. destruct (forallb (Z.eqb 0) ds) eqn:Z0; [| discriminate].
      injection H as <-. cbn [length]. rewrite dl_nil. split; [| lia]. cbn. f_equal.
      clear IH Fs F. induction ds as [|d ds IHd]; cbn [forallb repeat length] in Z0 |- *; [reflexivity |].
      apply andb_true_iff in Z0 as [Ed Z0]. apply Z.eqb_eq in Ed. subst d. f_equal. apply IHd, Z0.
    + destruct (undig ds) as [l'|] eqn:U; [| discriminate]. injection H as <-.
      destruct (IH l' eq_refl Fs) as [Eds Len]. cbn [length]. rewrite dl_cons. split; [| lia].
      rewrite Eds at 1. rewrite <- Eds. f_equal.
      apply Z.eqb_neq in E. rewrite Ascii.nat_ascii_embedding by (apply Nat2Z.inj_lt; rewrite Z2Nat.id; lia).
      rewrite Z2Nat.id by lia. lia.
Qed.

Lemma digits_horner : forall k n, (0 <= n < 257 ^ Z.of_nat k)%Z -> horner (digits k n) = n.
Proof.
  induction k as [|k IH]; intros n Hn; cbn [digits horner].
  - cbn in Hn. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by lia.
    rewrite IH by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (Z.div_mod n 257 ltac:(lia)). lia.
Qed.

Lemma digits_bound : forall k n, Forall (fun d => (0 <= d <= 256)%Z) (digits k n).
Proof.
  induction k as [|k IH]; intros n; cbn; constructor; [| apply IH].
  pose proof (Z.mod_pos_bound n 257 ltac:(lia)). lia.
Qed.

Lemma digits_length : forall k n, length (digits k n) = k.
Proof. induction k; intros n; cbn; auto. Qed.

Lemma horner_digits : forall ds, Forall (fun d => (0 <= d <= 256)%Z) ds -> digits (length ds) (horner ds) = ds.
Proof.
  induction ds as [|d ds IH]; intros F; cbn [length digits horner]; [reflexivity |].
  inversion F as [| ? ? Fd Fs]; subst. f_equal.
  - rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_small. lia.
  - rewrite Z.mul_comm, Z_div_plus_full by lia. rewrite Z.div_small by lia. rewrite Z.add_0_l. apply IH, Fs.
Qed.

Lemma dl_bound : forall l k, Forall (fun d => (0 <= d <= 256)%Z) (dl l k).
Proof.
  intros l k. unfold dl. apply Forall_map, Forall_forall. intros i _.
  pose proof (byte_l_range l (Z.of_nat i)). lia.
Qed.

Lemma horner_bound : forall ds, Forall (fun d => (0 <= d <= 256)%Z) ds -> (0 <= horner ds < 257 ^ Z.of_nat (length ds))%Z.
Proof.
  induction ds as [|d ds IH]; intros F; cbn [horner length]; [cbn; lia |].
  inversion F as [| ? ? Fd Fs]; subst. specialize (IH Fs).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. nia.
Qed.

Lemma pack_dl : forall w, pack w = horner (dl (list_ascii_of_string w) 7).
Proof. intros w. unfold pack, pk_digit, str_byte, dl. cbn [seq map horner Z.of_nat Pos.of_succ_nat Pos.succ]. ring. Qed.

Lemma length_list_ascii : forall w, length (list_ascii_of_string w) = String.length w.
Proof. induction w as [|c w IH]; cbn; auto. Qed.

Lemma dl_length : forall l k, length (dl l k) = k.
Proof. intros l k. unfold dl. rewrite length_map, length_seq. reflexivity. Qed.

Lemma unpack_pack : forall w, (String.length w <= 7)%nat -> unpack (pack w) = Some w.
Proof.
  intros w Hw. unfold unpack. rewrite pack_dl.
  pose proof (horner_bound _ (dl_bound (list_ascii_of_string w) 7)) as B. rewrite dl_length in B.
  destruct B as [B0 B1]. apply Z.leb_le in B0. apply Z.ltb_lt in B1.
  change (257 ^ 7)%Z with (257 ^ Z.of_nat 7)%Z. rewrite B0, B1. cbn [andb].
  rewrite <- (dl_length (list_ascii_of_string w) 7) at 1.
  rewrite horner_digits by apply dl_bound.
  rewrite undig_dl by (rewrite length_list_ascii; exact Hw). cbn. rewrite string_of_list_ascii_of_string. reflexivity.
Qed.

Lemma unpack_some : forall n w, unpack n = Some w -> (String.length w <= 7)%nat /\ pack w = n.
Proof.
  intros n w H. unfold unpack in H.
  destruct ((0 <=? n) && (n <? 257 ^ 7))%Z eqn:R; [| discriminate].
  apply andb_true_iff in R as [R0 R1]. apply Z.leb_le in R0. apply Z.ltb_lt in R1.
  destruct (undig (digits 7 n)) as [l|] eqn:U; [| discriminate]. cbn in H. injection H as <-.
  destruct (undig_bytes _ _ U (digits_bound 7 n)) as [E L]. rewrite digits_length in E, L.
  rewrite <- length_list_ascii, list_ascii_of_string_of_list_ascii.
  split; [exact L |]. rewrite pack_dl, list_ascii_of_string_of_list_ascii, <- E.
  apply digits_horner. exact (conj R0 R1).
Qed.

Definition sg_pack (v : value) : value :=
  match v with
  | VStr w => if (String.length w <=? 7)%nat then VInt (pack w) else v
  | VInt n => match unpack n with Some w => VStr w | None => v end
  | _ => v
  end.

Theorem sg_pack_inv : forall v, sg_pack (sg_pack v) = v.
Proof.
  intros v. destruct v as [| | n | w | | | | |]; cbn [sg_pack]; try reflexivity.
  - destruct (unpack n) as [w|] eqn:U; cbn [sg_pack]; [| rewrite U; reflexivity].
    destruct (unpack_some n w U) as [L P]. apply Nat.leb_le in L. rewrite L, P. reflexivity.
  - destruct (String.length w <=? 7)%nat eqn:L; cbn [sg_pack]; [| rewrite L; reflexivity].
    apply Nat.leb_le in L. rewrite unpack_pack by exact L. reflexivity.
Qed.

Theorem sg_pack_short : forall w, (String.length w <= 7)%nat -> sg_pack (VStr w) = VInt (pack w).
Proof. intros w L. cbn. apply Nat.leb_le in L. rewrite L. reflexivity. Qed.

(** [sym_tick] at [sg_pack]: its hypotheses are met. *)
Corollary sym_tick_pack : forall C fuel p st inp,
  sym_ok C p = true -> wf_prog p = true -> wf_prog (sym_prog sg_pack C p) = true -> StronglySorted flt st ->
  match tick fuel p st inp, tick fuel (sym_prog sg_pack C p) (norm (map (rnf sg_pack C) st)) (map (rnf sg_pack C) inp) with
  | Some (s', o), Some (s2', o2) =>
      s2' = norm (map (rnf sg_pack C) s') /\ o2 = norm (map (rnf sg_pack C) o) /\
      s' = norm (map (rnf sg_pack C) s2') /\ o = norm (map (rnf sg_pack C) o2)
  | None, None => True
  | _, _ => False
  end.
Proof. intros. apply sym_tick; [exact sg_pack_inv | exact sg_pack_short | assumption ..]. Qed.

Print Assumptions consequence_ren.
Print Assumptions tick_ren.
Print Assumptions sym_tick.
Print Assumptions sym_cols_ok.
Print Assumptions sym_tick_pack.
