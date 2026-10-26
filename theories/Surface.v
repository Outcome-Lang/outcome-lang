(** * The surface language of properties, and its translation, proved.

    The checkers of [Props.v] prove core properties. A program states them in
    the surface language: operators as written ([!=], [>], [>=],
    [starts_with(s, p)]), calls of the program's functions, columns named or
    [_], required facts. The compiler is untrusted, so a proof is only about
    what the program says if the translation is right. This file gives the
    surface language its own meaning ([seval], [spf_holds], [sprop_holds]),
    defines the translation ([sxtr], [tr_spf], [tr_sprop]), and proves the
    translation means the same:

    - [tr_eval]: a translated expression evaluates in the core exactly as the
      surface expression does, in any environment; function calls are inlined
      through [let]s, and the translation itself checks what that needs (no
      program name starts with [%], function bodies only use their
      parameters);
    - [tr_spf_ok], [tr_sprop_ok]: a translated property holds of a fact
      exactly when the surface property does;
    - [tr_key_ok]: a key's or answer's columns are the ones named.

    What is left untrusted is the step from the parsed text to [sexpr], which
    keeps the program's own tree (the compiler's [Elab.surf]). Both
    evaluators spend one unit of fuel per node they visit, so the fuel the
    translation needs is the fuel the meaning needs; [seval_mono] shows more
    fuel never changes a value. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Arith.
From OC Require Import Types Expr Rules Semantics Props.
Import ListNotations.

(** ** Names *)

(** A program's names never start with [%] (the lexer has no such
    identifier); the translation's own names do. *)
Definition user_name (x : string) : bool :=
  match x with
  | String c _ => negb (Ascii.eqb c "%"%char)
  | EmptyString => true
  end.

Fixpoint ticks (k : nat) : string := match k with O => EmptyString | S k => String "'" (ticks k) end.

(** The temporaries that hold a call's arguments, and the names of [_] columns. *)
Definition tmp (k : nat) : string := String "%" (ticks k).
Definition wild (k : nat) : string := String "%" (String "w" (ticks k)).

Lemma ticks_inj : forall i j, ticks i = ticks j -> i = j.
Proof. induction i; destruct j; simpl; intros H; try discriminate; auto. inversion H; f_equal; auto. Qed.

Lemma tmp_inj : forall i j, tmp i = tmp j -> i = j.
Proof. unfold tmp. intros i j H. inversion H. apply ticks_inj; auto. Qed.

Lemma tmp_not_user : forall k, user_name (tmp k) = false.
Proof. reflexivity. Qed.

Lemma wild_not_user : forall k, user_name (wild k) = false.
Proof. reflexivity. Qed.

Lemma user_not_tmp : forall x k, user_name x = true -> x <> tmp k.
Proof. intros x k H E. subst. rewrite tmp_not_user in H. discriminate. Qed.

Lemma user_not_wild : forall x k, user_name x = true -> x <> wild k.
Proof. intros x k H E. subst. rewrite wild_not_user in H. discriminate. Qed.

(** ** Surface expressions *)

Inductive sbin : Type :=
| SAdd | SSub | SMul | SDiv | SMod
| SLt | SLe | SGt | SGe | SEq | SNe
| SAnd | SOr | SConcat
| SOp (o : binop).   (* a core operation as it is: slice, byte, find, split, repeat *)

Inductive sexpr : Type :=
| SVar (x : string)
| SConst (v : value) (t : ty)
| SUn (o : unop) (a : sexpr)
| SBin (o : sbin) (a b : sexpr)
| SStarts (s p : sexpr)            (* starts_with(s, p): p is a prefix of s *)
| SPair (a b : sexpr)
| SFst (a : sexpr)
| SSnd (a : sexpr)
| SIf (c a b : sexpr)
| SLet (x : string) (a b : sexpr)
| SNil (t : ty)
| SCons (h tl : sexpr)
| SFold (l i : sexpr) (x acc : string) (b : sexpr)
| SInl (t : ty) (a : sexpr)          (* none, as inl () *)
| SInr (t : ty) (a : sexpr)          (* some(a), as inr a *)
| SCase (a : sexpr) (x : string) (l : sexpr) (y : string) (r : sexpr)   (* match *)
| SCall (f : string) (args : sargs)
with sargs : Type :=
| SANil
| SACons (a : sexpr) (r : sargs).

(** The program's functions: name, parameters, body. *)
Definition sfns := list (string * (list string * sexpr)).

(** What the operators mean, as written. *)
Definition sbin_eval (o : sbin) (a b : value) : option value :=
  match o, a, b with
  | SAdd, VInt x, VInt y => Some (VInt (x + y))
  | SSub, VInt x, VInt y => Some (VInt (x - y))
  | SMul, VInt x, VInt y => Some (VInt (x * y))
  | SDiv, VInt x, VInt y => Some (VInt (x / y))
  | SMod, VInt x, VInt y => Some (VInt (x mod y))
  | SLt, VInt x, VInt y => Some (VBool (x <? y)%Z)
  | SLe, VInt x, VInt y => Some (VBool (x <=? y)%Z)
  | SGt, VInt x, VInt y => Some (VBool (x >? y)%Z)
  | SGe, VInt x, VInt y => Some (VBool (x >=? y)%Z)
  | SEq, x, y => Some (VBool (value_eqb x y))
  | SNe, x, y => Some (VBool (negb (value_eqb x y)))
  | SAnd, VBool x, VBool y => Some (VBool (x && y))
  | SOr, VBool x, VBool y => Some (VBool (x || y))
  | SConcat, VStr x, VStr y => Some (VStr (String.append x y))
  | SOp o, x, y => eval_binop o x y
  | _, _, _ => None
  end.

(** A right fold, [f] taking an element and the accumulator. *)
Fixpoint fold_go (f : value -> value -> option value) (vi : value) (v : value) : option value :=
  match v with
  | VNil => Some vi
  | VCons h t => match fold_go f vi t with Some va => f h va | None => None end
  | _ => None
  end.

Lemma fold_go_ext : forall f g vi v, (forall h va, f h va = g h va) -> fold_go f vi v = fold_go g vi v.
Proof. intros f g vi v H. induction v; simpl; auto. rewrite IHv2. destruct (fold_go g vi v2); auto. Qed.

Lemma fold_go_mono : forall f g vi v w, (forall h va r, f h va = Some r -> g h va = Some r) ->
  fold_go f vi v = Some w -> fold_go g vi v = Some w.
Proof.
  intros f g vi v. induction v; intros w H Hf; simpl in Hf |- *; auto; try discriminate.
  revert Hf. case_eq (fold_go f vi v2); [intros va Q Hf | intros _ Hf; discriminate].
  rewrite (IHv2 va H Q). apply H. exact Hf.
Qed.

(** The core's fold is this one. *)
Lemma eval_fold : forall E l i x acc b,
  eval E (EFold l i x acc b) =
  match eval E l, eval E i with
  | Some vl, Some vi => fold_go (fun h va => eval ((x, h) :: (acc, va) :: E) b) vi vl
  | _, _ => None
  end.
Proof.
  intros. simpl. destruct (eval E l) as [vl |], (eval E i) as [vi |]; try reflexivity.
  induction vl; simpl; try reflexivity. rewrite IHvl2. reflexivity.
Qed.

Section Meaning.

Variable F : sfns.

(** A call evaluates its arguments, then the function's body with its
    parameters bound to them. *)
Fixpoint seval (n : nat) (E : env) (e : sexpr) {struct n} : option value :=
  match n with
  | O => None
  | S n =>
      match e with
      | SVar x => lookup E x
      | SConst v _ => Some v
      | SUn o a => match seval n E a with Some v => eval_unop o v | None => None end
      | SBin o a b =>
          match seval n E a, seval n E b with
          | Some x, Some y => sbin_eval o x y
          | _, _ => None
          end
      | SStarts s p =>
          match seval n E s, seval n E p with
          | Some (VStr s), Some (VStr p) => Some (VBool (String.prefix p s))
          | _, _ => None
          end
      | SPair a b =>
          match seval n E a, seval n E b with
          | Some x, Some y => Some (VPair x y)
          | _, _ => None
          end
      | SFst a => match seval n E a with Some (VPair x _) => Some x | _ => None end
      | SSnd a => match seval n E a with Some (VPair _ y) => Some y | _ => None end
      | SIf c a b =>
          match seval n E c with
          | Some (VBool true) => seval n E a
          | Some (VBool false) => seval n E b
          | _ => None
          end
      | SLet x a b => match seval n E a with Some v => seval n ((x, v) :: E) b | None => None end
      | SNil _ => Some VNil
      | SCons h tl =>
          match seval n E h, seval n E tl with
          | Some x, Some y => Some (VCons x y)
          | _, _ => None
          end
      | SFold l i x acc b =>
          match seval n E l, seval n E i with
          | Some vl, Some vi => fold_go (fun h va => seval n ((x, h) :: (acc, va) :: E) b) vi vl
          | _, _ => None
          end
      | SInl _ a => match seval n E a with Some v => Some (VInl v) | None => None end
      | SInr _ a => match seval n E a with Some v => Some (VInr v) | None => None end
      | SCase a x l y r =>
          match seval n E a with
          | Some (VInl v) => seval n ((x, v) :: E) l
          | Some (VInr v) => seval n ((y, v) :: E) r
          | _ => None
          end
      | SCall f args =>
          match lookup F f with
          | Some (ps, body) =>
              match seval_args n E args with
              | Some vs => if Nat.eqb (length ps) (length vs) then seval n (combine ps vs) body else None
              | None => None
              end
          | None => None
          end
      end
  end
with seval_args (n : nat) (E : env) (a : sargs) {struct n} : option (list value) :=
  match n with
  | O => None
  | S n =>
      match a with
      | SANil => Some []
      | SACons x r =>
          match seval n E x, seval_args n E r with
          | Some v, Some vs => Some (v :: vs)
          | _, _ => None
          end
      end
  end.

(** ** Free names *)

Fixpoint sfv (e : sexpr) : list string :=
  match e with
  | SVar x => [x]
  | SConst _ _ | SNil _ => []
  | SUn _ a | SFst a | SSnd a => sfv a
  | SBin _ a b | SStarts a b | SPair a b | SCons a b => sfv a ++ sfv b
  | SIf c a b => sfv c ++ sfv a ++ sfv b
  | SLet x a b => sfv a ++ filter (fun y => negb (String.eqb y x)) (sfv b)
  | SFold l i x acc b =>
      sfv l ++ sfv i ++ filter (fun y => negb (String.eqb y x) && negb (String.eqb y acc)) (sfv b)
  | SInl _ a | SInr _ a => sfv a
  | SCase a x l y r =>
      sfv a ++ filter (fun z => negb (String.eqb z x)) (sfv l) ++ filter (fun z => negb (String.eqb z y)) (sfv r)
  | SCall _ args => sfv_args args
  end
with sfv_args (a : sargs) : list string :=
  match a with SANil => [] | SACons x r => sfv x ++ sfv_args r end.

Definition agree (s : list string) (E1 E2 : env) : Prop :=
  forall x, In x s -> lookup E1 x = lookup E2 x.

Lemma agree_app_l : forall a b E1 E2, agree (a ++ b) E1 E2 -> agree a E1 E2.
Proof. unfold agree; intros. apply H. apply in_or_app; auto. Qed.

Lemma agree_app_r : forall a b E1 E2, agree (a ++ b) E1 E2 -> agree b E1 E2.
Proof. unfold agree; intros. apply H. apply in_or_app; auto. Qed.

Lemma agree_cons : forall s x v E1 E2,
  agree (filter (fun y => negb (String.eqb y x)) s) E1 E2 -> agree s ((x, v) :: E1) ((x, v) :: E2).
Proof.
  unfold agree; intros s x v E1 E2 H y Hy. simpl. destruct (String.eqb y x) eqn:Q; auto.
  apply H. apply filter_In. rewrite Q. auto.
Qed.

Lemma agree_cons2 : forall s x acc v w E1 E2,
  agree (filter (fun y => negb (String.eqb y x) && negb (String.eqb y acc)) s) E1 E2 ->
  agree s ((x, v) :: (acc, w) :: E1) ((x, v) :: (acc, w) :: E2).
Proof.
  unfold agree; intros s x acc v w E1 E2 H y Hy. simpl.
  destruct (String.eqb y x) eqn:Q1; auto. destruct (String.eqb y acc) eqn:Q2; auto.
  apply H. apply filter_In. rewrite Q1, Q2. auto.
Qed.

(** The value of an expression only depends on its free names. *)
Lemma seval_agree : forall n,
  (forall e E1 E2, agree (sfv e) E1 E2 -> seval n E1 e = seval n E2 e) /\
  (forall a E1 E2, agree (sfv_args a) E1 E2 -> seval_args n E1 a = seval_args n E2 a).
Proof.
  induction n as [| n [IH IHa]]; [split; reflexivity |].
  split.
  - intros e E1 E2 H. destruct e; simpl in H |- *;
      try (rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)), (IH _ _ _ (agree_app_r _ _ _ _ H)); reflexivity);
      try (rewrite (IH _ _ _ H); reflexivity); try reflexivity.
    + apply H. simpl. auto.
    + rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)).
      pose proof (agree_app_r _ _ _ _ H) as H'.
      rewrite (IH _ _ _ (agree_app_l _ _ _ _ H')), (IH _ _ _ (agree_app_r _ _ _ _ H')). reflexivity.
    + rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)).
      destruct (seval n E2 e1); [| reflexivity].
      apply IH, agree_cons, (agree_app_r _ _ _ _ H).
    + rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)).
      pose proof (agree_app_r _ _ _ _ H) as H'.
      rewrite (IH _ _ _ (agree_app_l _ _ _ _ H')).
      destruct (seval n E2 e1), (seval n E2 e2); try reflexivity.
      apply fold_go_ext. intros h va. apply IH, agree_cons2, (agree_app_r _ _ _ _ H').
    + rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)).
      pose proof (agree_app_r _ _ _ _ H) as H'.
      match goal with |- context [seval n E2 ?a] => destruct (seval n E2 a) as [[] |] end; try reflexivity.
      * apply IH, agree_cons, (agree_app_l _ _ _ _ H').
      * apply IH, agree_cons, (agree_app_r _ _ _ _ H').
    + rewrite (IHa _ _ _ H). reflexivity.
  - intros a E1 E2 H. destruct a; simpl in H |- *; [reflexivity |].
    rewrite (IH _ _ _ (agree_app_l _ _ _ _ H)), (IHa _ _ _ (agree_app_r _ _ _ _ H)). reflexivity.
Qed.

(** More fuel never changes a value. *)
Lemma seval_mono : forall n m, n <= m ->
  (forall e E v, seval n E e = Some v -> seval m E e = Some v) /\
  (forall a E vs, seval_args n E a = Some vs -> seval_args m E a = Some vs).
Proof.
  induction n as [| n IH]; intros m Hm; [split; discriminate |].
  destruct m as [| m]; [lia |]. destruct (IH m ltac:(lia)) as [IHe IHa].
  split.
  - intros e E v H. destruct e; simpl in H |- *; auto.
    + destruct (seval n E e) eqn:Q; [| discriminate]. rewrite (IHe _ _ _ Q). exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. destruct (seval n E e2) eqn:Q2; [| discriminate].
      rewrite (IHe _ _ _ Q1), (IHe _ _ _ Q2). exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. destruct (seval n E e2) eqn:Q2; [| destruct v0; discriminate].
      rewrite (IHe _ _ _ Q1), (IHe _ _ _ Q2). exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. destruct (seval n E e2) eqn:Q2; [| discriminate].
      rewrite (IHe _ _ _ Q1), (IHe _ _ _ Q2). exact H.
    + destruct (seval n E e) eqn:Q; [| discriminate]. rewrite (IHe _ _ _ Q). exact H.
    + destruct (seval n E e) eqn:Q; [| discriminate]. rewrite (IHe _ _ _ Q). exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. rewrite (IHe _ _ _ Q1).
      destruct v0; try discriminate. destruct b; apply IHe; exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. rewrite (IHe _ _ _ Q1). apply IHe. exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. destruct (seval n E e2) eqn:Q2; [| discriminate].
      rewrite (IHe _ _ _ Q1), (IHe _ _ _ Q2). exact H.
    + destruct (seval n E e1) eqn:Q1; [| discriminate]. destruct (seval n E e2) eqn:Q2; [| discriminate].
      rewrite (IHe _ _ _ Q1), (IHe _ _ _ Q2).
      eapply fold_go_mono; [| exact H]. intros h va r Hr. apply IHe. exact Hr.
    + match goal with H : context [seval n E ?a] |- _ => destruct (seval n E a) eqn:Q end; [| discriminate].
      rewrite (IHe _ _ _ Q). exact H.
    + match goal with H : context [seval n E ?a] |- _ => destruct (seval n E a) eqn:Q end; [| discriminate].
      rewrite (IHe _ _ _ Q). exact H.
    + match goal with H : context [seval n E ?a] |- _ => destruct (seval n E a) as [w |] eqn:Q end; [| discriminate].
      rewrite (IHe _ _ _ Q). destruct w; try discriminate; apply IHe; exact H.
    + destruct (lookup F f) as [[ps body] |]; [| discriminate].
      destruct (seval_args n E args) eqn:Q; [| discriminate].
      rewrite (IHa _ _ _ Q). destruct (Nat.eqb _ _); [apply IHe; exact H | discriminate].
  - intros a E vs H. destruct a; simpl in H |- *; auto.
    destruct (seval n E a) eqn:Q1; [| discriminate].
    destruct (seval_args n E a0) eqn:Q2; [| discriminate].
    rewrite (IHe _ _ _ Q1), (IHa _ _ _ Q2). exact H.
Qed.

(** ** The translation *)

(** [a > b] is [b < a]; [a != b] is [!(a == b)]; [starts_with(s, p)] is
    [OPrefix p s]. *)
Definition tr_bin (o : sbin) (a b : expr) : expr :=
  match o with
  | SAdd => EBin OAdd a b
  | SSub => EBin OSub a b
  | SMul => EBin OMul a b
  | SDiv => EBin ODiv a b
  | SMod => EBin OMod a b
  | SLt => EBin OLt a b
  | SLe => EBin OLe a b
  | SGt => EBin OLt b a
  | SGe => EBin OLe b a
  | SEq => EBin OEq a b
  | SNe => EUn ONot (EBin OEq a b)
  | SAnd => EBin OAnd a b
  | SOr => EBin OOr a b
  | SConcat => EBin OConcat a b
  | SOp o => EBin o a b
  end.

(** A call: the arguments into temporaries, then the parameters, the last
    one bound outermost, so the body sees [combine ps vs] first. *)
Fixpoint bind_tmps (k : nat) (args : list expr) (b : expr) : expr :=
  match args with
  | [] => b
  | a :: r => ELet (tmp k) a (bind_tmps (S k) r b)
  end.

Fixpoint bind_params (k : nat) (ps : list string) (b : expr) : expr :=
  match ps with
  | [] => b
  | p :: r => bind_params (S k) r (ELet p (EVar (tmp k)) b)
  end.

Definition closed_in (ps : list string) (body : sexpr) : bool :=
  forallb (fun x => existsb (String.eqb x) ps) (sfv body).

Fixpoint sxtr (n : nat) (e : sexpr) {struct n} : option expr :=
  match n with
  | O => None
  | S n =>
      match e with
      | SVar x => if user_name x then Some (EVar x) else None
      | SConst v t => Some (EConst v t)
      | SUn o a => match sxtr n a with Some a' => Some (EUn o a') | None => None end
      | SBin o a b =>
          match sxtr n a, sxtr n b with Some a', Some b' => Some (tr_bin o a' b') | _, _ => None end
      | SStarts s p =>
          match sxtr n s, sxtr n p with Some s', Some p' => Some (EBin OPrefix p' s') | _, _ => None end
      | SPair a b => match sxtr n a, sxtr n b with Some a', Some b' => Some (EPair a' b') | _, _ => None end
      | SFst a => match sxtr n a with Some a' => Some (EFst a') | None => None end
      | SSnd a => match sxtr n a with Some a' => Some (ESnd a') | None => None end
      | SIf c a b =>
          match sxtr n c, sxtr n a, sxtr n b with
          | Some c', Some a', Some b' => Some (EIf c' a' b')
          | _, _, _ => None
          end
      | SLet x a b =>
          if user_name x then
            match sxtr n a, sxtr n b with Some a', Some b' => Some (ELet x a' b') | _, _ => None end
          else None
      | SNil t => Some (ENil t)
      | SCons h tl => match sxtr n h, sxtr n tl with Some h', Some t' => Some (ECons h' t') | _, _ => None end
      | SFold l i x acc b =>
          if user_name x && user_name acc then
            match sxtr n l, sxtr n i, sxtr n b with
            | Some l', Some i', Some b' => Some (EFold l' i' x acc b')
            | _, _, _ => None
            end
          else None
      | SInl t a => match sxtr n a with Some a' => Some (EInl t a') | None => None end
      | SInr t a => match sxtr n a with Some a' => Some (EInr t a') | None => None end
      | SCase a x l y r =>
          if user_name x && user_name y then
            match sxtr n a, sxtr n l, sxtr n r with
            | Some a', Some l', Some r' => Some (ECase a' x l' y r')
            | _, _, _ => None
            end
          else None
      | SCall f args =>
          match lookup F f with
          | Some (ps, body) =>
              if forallb user_name ps && closed_in ps body then
                match sxtr n body, sxtr_args n args with
                | Some body', Some args' =>
                    if Nat.eqb (length ps) (length args') then
                      Some (bind_tmps 0 args' (bind_params 0 ps body'))
                    else None
                | _, _ => None
                end
              else None
          | None => None
          end
      end
  end
with sxtr_args (n : nat) (a : sargs) {struct n} : option (list expr) :=
  match n with
  | O => None
  | S n =>
      match a with
      | SANil => Some []
      | SACons x r =>
          match sxtr n x, sxtr_args n r with Some x', Some r' => Some (x' :: r') | _, _ => None end
      end
  end.

(** A translated expression's free names are the program's. *)
Lemma tr_user : forall n,
  (forall e ce, sxtr n e = Some ce -> forall x, In x (sfv e) -> user_name x = true) /\
  (forall a ces, sxtr_args n a = Some ces -> forall x, In x (sfv_args a) -> user_name x = true).
Proof.
  induction n as [| n [IH IHa]]; [split; discriminate |].
  split.
  - intros e ce H x Hx.
    destruct e as [y | v t | o a | o a b | a b | a b | a | a | c a b | y a b | t | a b | a b y z c | t a | t a | a y b z c | f args];
      simpl in H, Hx.
    + destruct Hx as [-> | []]. destruct (user_name x); [reflexivity | discriminate].
    + contradiction.
    + destruct (sxtr n a) eqn:Q; [| discriminate]. exact (IH _ _ Q x Hx).
    + destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) | exact (IH _ _ Q2 x Hx)].
    + destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) | exact (IH _ _ Q2 x Hx)].
    + destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) | exact (IH _ _ Q2 x Hx)].
    + destruct (sxtr n a) eqn:Q; [| discriminate]. exact (IH _ _ Q x Hx).
    + destruct (sxtr n a) eqn:Q; [| discriminate]. exact (IH _ _ Q x Hx).
    + destruct (sxtr n c) eqn:Q1; [| discriminate]. destruct (sxtr n a) eqn:Q2; [| discriminate].
      destruct (sxtr n b) eqn:Q3; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) |].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q2 x Hx) | exact (IH _ _ Q3 x Hx)].
    + destruct (user_name y); [| discriminate].
      destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) |].
      apply filter_In in Hx as [Hx _]. exact (IH _ _ Q2 x Hx).
    + contradiction.
    + destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) | exact (IH _ _ Q2 x Hx)].
    + destruct (user_name y && user_name z); [| discriminate].
      destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      destruct (sxtr n c) eqn:Q3; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) |].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q2 x Hx) |].
      apply filter_In in Hx as [Hx _]. exact (IH _ _ Q3 x Hx).
    + destruct (sxtr n a) eqn:Q; [| discriminate]. exact (IH _ _ Q x Hx).
    + destruct (sxtr n a) eqn:Q; [| discriminate]. exact (IH _ _ Q x Hx).
    + destruct (user_name y && user_name z); [| discriminate].
      destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr n b) eqn:Q2; [| discriminate].
      destruct (sxtr n c) eqn:Q3; [| discriminate].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [exact (IH _ _ Q1 x Hx) |].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx]; apply filter_In in Hx as [Hx _];
        [exact (IH _ _ Q2 x Hx) | exact (IH _ _ Q3 x Hx)].
    + destruct (lookup F f) as [[ps body] |]; [| discriminate].
      destruct (_ && _); [| discriminate].
      destruct (sxtr n body); [| discriminate].
      destruct (sxtr_args n args) eqn:Q; [| discriminate]. exact (IHa _ _ Q x Hx).
  - intros a ces H x Hx. destruct a; simpl in H, Hx; [contradiction |].
    destruct (sxtr n a) eqn:Q1; [| discriminate]. destruct (sxtr_args n a0) eqn:Q2; [| discriminate].
    apply in_app_or in Hx. destruct Hx; eauto.
Qed.

Lemma tr_bin_ok : forall o a b E,
  eval E (tr_bin o a b) =
  match eval E a, eval E b with Some x, Some y => sbin_eval o x y | _, _ => None end.
Proof.
  intros o a b E. destruct o; simpl;
    destruct (eval E a) as [x |], (eval E b) as [y |]; try reflexivity;
    destruct x, y; try reflexivity; simpl; try (rewrite Z.gtb_ltb || rewrite Z.geb_leb); reflexivity.
Qed.

Lemma lookup_app_combine : forall ps (vs : list value) (T : env) x, length ps = length vs ->
  In x ps -> lookup (combine ps vs ++ T) x = lookup (combine ps vs) x.
Proof.
  induction ps as [| p ps IH]; intros vs T x L Hx; [contradiction |].
  destruct vs as [| v vs]; [discriminate |]. simpl in *.
  destruct (String.eqb x p) eqn:Q; [reflexivity |].
  apply IH; [lia |]. destruct Hx as [-> | Hx]; auto. rewrite String.eqb_refl in Q. discriminate.
Qed.

Lemma lookup_app_combine_out : forall ps (vs : list value) (T : env) x, (forall p, In p ps -> x <> p) ->
  lookup (combine ps vs ++ T) x = lookup T x.
Proof.
  induction ps as [| p ps IH]; intros vs T x H; [reflexivity |].
  destruct vs as [| v vs]; [reflexivity |]. simpl.
  destruct (String.eqb x p) eqn:Q.
  - apply String.eqb_eq in Q. exfalso. apply (H p); simpl; auto.
  - apply IH. intros q Hq. apply H. simpl. auto.
Qed.

(** The parameters: with the temporaries in [T], the body sees
    [combine ps vs] in front of [T]. *)
Lemma bind_params_eval : forall ps k b T vs,
  length ps = length vs -> forallb user_name ps = true ->
  (forall i v, nth_error vs i = Some v -> lookup T (tmp (k + i)) = Some v) ->
  eval T (bind_params k ps b) = eval (combine ps vs ++ T) b.
Proof.
  induction ps as [| p ps IH]; intros k b T vs L U Ht.
  - destruct vs; [reflexivity | discriminate].
  - destruct vs as [| v vs]; [discriminate |]. simpl in L, U |- *.
    apply andb_true_iff in U as [Up U].
    rewrite (IH (S k) _ T vs ltac:(lia) U).
    + simpl. rewrite lookup_app_combine_out.
      * pose proof (Ht 0 v eq_refl) as H0. rewrite Nat.add_0_r in H0. rewrite H0. reflexivity.
      * intros q Hq E. subst q. rewrite forallb_forall in U. specialize (U _ Hq).
        rewrite tmp_not_user in U. discriminate.
    + intros i w Hi. replace (S k + i) with (k + S i) by lia. apply Ht. exact Hi.
Qed.

(** The temporaries: evaluating the arguments one by one (each free of
    temporaries) gives an environment that holds them and otherwise agrees
    with the one before. *)
Fixpoint eval_list (E : env) (l : list expr) : option (list value) :=
  match l with
  | [] => Some []
  | a :: r => match eval E a, eval_list E r with Some v, Some vs => Some (v :: vs) | _, _ => None end
  end.

Definition tmp_free (a : expr) : Prop :=
  forall E1 E2, (forall x, user_name x = true -> lookup E1 x = lookup E2 x) -> eval E1 a = eval E2 a.

Lemma eval_list_agree : forall l E1 E2, Forall tmp_free l ->
  (forall x, user_name x = true -> lookup E1 x = lookup E2 x) -> eval_list E1 l = eval_list E2 l.
Proof.
  intros l E1 E2 Hf Hu. induction Hf as [| a l Ha Hr IHr]; simpl; [reflexivity |].
  rewrite (Ha E1 E2 Hu), IHr. reflexivity.
Qed.

Lemma bind_tmps_eval : forall args k b E,
  Forall tmp_free args ->
  match eval_list E args with
  | Some vs =>
      exists T, eval E (bind_tmps k args b) = eval T b /\
        (forall i v, nth_error vs i = Some v -> lookup T (tmp (k + i)) = Some v) /\
        (forall x, (forall i, i < length args -> x <> tmp (k + i)) -> lookup T x = lookup E x)
  | None => eval E (bind_tmps k args b) = None
  end.
Proof.
  induction args as [| a args IH]; intros k b E Hf.
  - simpl. exists E. split; [reflexivity |]. split; [intros [|] v H; discriminate | auto].
  - inversion Hf as [| ? ? Ha Hr]; subst. simpl.
    destruct (eval E a) as [v |] eqn:Qa; [| reflexivity].
    set (E' := (tmp k, v) :: E).
    assert (Hag : forall x, x <> tmp k -> lookup E' x = lookup E x).
    { intros x Nx. unfold E'; simpl. destruct (String.eqb x (tmp k)) eqn:Q; auto.
      apply String.eqb_eq in Q. contradiction. }
    assert (Hl : eval_list E' args = eval_list E args).
    { apply eval_list_agree; [exact Hr |]. intros x Ux. apply Hag. exact (user_not_tmp x k Ux). }
    specialize (IH (S k) b E' Hr). rewrite Hl in IH.
    destruct (eval_list E args) as [vs |] eqn:Ql.
    + destruct IH as [T [HT [Ht Hu]]]. exists T. split; [exact HT |]. split.
      * intros [| i] w Hi; simpl in Hi.
        -- inversion Hi; subst w. rewrite Nat.add_0_r, Hu.
           ++ unfold E'. simpl. rewrite String.eqb_refl. reflexivity.
           ++ intros i _ Q. apply tmp_inj in Q. lia.
        -- replace (k + S i) with (S k + i) by lia. apply Ht. exact Hi.
      * intros x Hx. rewrite Hu.
        -- apply Hag. specialize (Hx 0 ltac:(simpl; lia)). rewrite Nat.add_0_r in Hx. exact Hx.
        -- intros i Hi. replace (S k + i) with (k + S i) by lia. apply Hx. simpl. lia.
    + exact IH.
Qed.

Lemma eval_list_length : forall E l vs, eval_list E l = Some vs -> length l = length vs.
Proof.
  induction l as [| a l IH]; intros vs H; simpl in H.
  - inversion H; reflexivity.
  - destruct (eval E a), (eval_list E l) eqn:Q; inversion H; subst. simpl. f_equal. apply IH; auto.
Qed.

Lemma closed_in_ok : forall ps body x, closed_in ps body = true -> In x (sfv body) -> In x ps.
Proof.
  unfold closed_in. intros ps body x H Hx. rewrite forallb_forall in H. specialize (H x Hx).
  apply existsb_exists in H as [y [Hy Q]]. apply String.eqb_eq in Q. subst. exact Hy.
Qed.

(** The translation means what the program says: in any environment, the
    translated expression has the surface expression's value. *)
Theorem tr_eval : forall n,
  (forall e ce, sxtr n e = Some ce -> forall E, eval E ce = seval n E e) /\
  (forall a ces, sxtr_args n a = Some ces -> forall E, eval_list E ces = seval_args n E a) /\
  (forall a ces, sxtr_args n a = Some ces -> Forall tmp_free ces).
Proof.
  induction n as [| n [IH [IHa IHf]]]; [split; [| split]; discriminate |].
  (* a translated expression only reads the program's names *)
  assert (Free : forall e ce, sxtr n e = Some ce -> tmp_free ce).
  { intros e ce H E1 E2 Hu. rewrite (IH _ _ H E1), (IH _ _ H E2).
    apply (proj1 (seval_agree n)). intros x Hx. apply Hu. exact (proj1 (tr_user n) _ _ H x Hx). }
  split; [| split].
  - intros e ce H E.
    destruct e as [y | v t | o a | o a b | a b | a b | a | a | c a b | y a b | t | a b | a b y z c | t a | t a | a y b z c | f args];
      simpl in H |- *.
    + destruct (user_name y); inversion H; reflexivity.
    + inversion H; reflexivity.
    + destruct (sxtr n a) eqn:Q; inversion H; subst. simpl. rewrite (IH _ _ Q). reflexivity.
    + destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2; inversion H; subst.
      rewrite tr_bin_ok, (IH _ _ Q1), (IH _ _ Q2). reflexivity.
    + destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2; inversion H; subst. simpl.
      rewrite (IH _ _ Q1), (IH _ _ Q2).
      destruct (seval n E a) as [[] |], (seval n E b) as [[] |]; reflexivity.
    + destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2; inversion H; subst. simpl.
      rewrite (IH _ _ Q1), (IH _ _ Q2). reflexivity.
    + destruct (sxtr n a) eqn:Q; inversion H; subst. simpl. rewrite (IH _ _ Q). reflexivity.
    + destruct (sxtr n a) eqn:Q; inversion H; subst. simpl. rewrite (IH _ _ Q). reflexivity.
    + destruct (sxtr n c) eqn:Q1, (sxtr n a) eqn:Q2, (sxtr n b) eqn:Q3; inversion H; subst. simpl.
      rewrite (IH _ _ Q1), (IH _ _ Q2), (IH _ _ Q3). reflexivity.
    + destruct (user_name y); [| discriminate].
      destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2; inversion H; subst. simpl.
      rewrite (IH _ _ Q1). destruct (seval n E a); [| reflexivity]. apply (IH _ _ Q2).
    + inversion H; reflexivity.
    + destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2; inversion H; subst. simpl.
      rewrite (IH _ _ Q1), (IH _ _ Q2). reflexivity.
    + destruct (user_name y && user_name z); [| discriminate].
      destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2, (sxtr n c) eqn:Q3; inversion H; subst.
      rewrite eval_fold, (IH _ _ Q1), (IH _ _ Q2).
      destruct (seval n E a) as [vl |], (seval n E b) as [vi |]; try reflexivity.
      apply fold_go_ext. intros h va. apply (IH _ _ Q3).
    + destruct (sxtr n a) eqn:Q; inversion H; subst. simpl. rewrite (IH _ _ Q). reflexivity.
    + destruct (sxtr n a) eqn:Q; inversion H; subst. simpl. rewrite (IH _ _ Q). reflexivity.
    + destruct (user_name y && user_name z); [| discriminate].
      destruct (sxtr n a) eqn:Q1, (sxtr n b) eqn:Q2, (sxtr n c) eqn:Q3; inversion H; subst. simpl.
      rewrite (IH _ _ Q1).
      destruct (seval n E a) as [[] |]; try reflexivity; [apply (IH _ _ Q2) | apply (IH _ _ Q3)].
    + destruct (lookup F f) as [[ps body] |]; [| discriminate].
      destruct (forallb user_name ps && closed_in ps body) eqn:Qc; [| discriminate].
      apply andb_true_iff in Qc as [Up Cl].
      destruct (sxtr n body) as [body' |] eqn:Qb; [| discriminate].
      destruct (sxtr_args n args) as [args' |] eqn:Qa; [| discriminate].
      destruct (Nat.eqb (length ps) (length args')) eqn:Ql; [| discriminate].
      apply Nat.eqb_eq in Ql. inversion H; subst ce.
      rewrite <- (IHa _ _ Qa E).
      pose proof (bind_tmps_eval args' 0 (bind_params 0 ps body') E (IHf _ _ Qa)) as Hb.
      destruct (eval_list E args') as [vs |] eqn:Qv; [| exact Hb].
      destruct Hb as [T [HT [Ht _]]]. rewrite HT.
      pose proof (eval_list_length _ _ _ Qv) as Lv.
      replace (Nat.eqb (length ps) (length vs)) with true by (symmetry; apply Nat.eqb_eq; lia).
      rewrite (bind_params_eval ps 0 body' T vs ltac:(lia) Up Ht), (IH _ _ Qb).
      apply (proj1 (seval_agree n)). intros x Hx.
      apply lookup_app_combine; [lia |]. exact (closed_in_ok _ _ _ Cl Hx).
  - intros a ces H E. destruct a; simpl in H |- *.
    + inversion H; reflexivity.
    + destruct (sxtr n a) eqn:Q1, (sxtr_args n a0) eqn:Q2; inversion H; subst. simpl.
      rewrite (IH _ _ Q1), (IHa _ _ Q2). reflexivity.
  - intros a ces H. destruct a; simpl in H.
    + inversion H; constructor.
    + destruct (sxtr n a) eqn:Q1, (sxtr_args n a0) eqn:Q2; inversion H; subst.
      constructor; [exact (Free _ _ Q1) | exact (IHf _ _ Q2)].
Qed.

(** ** Properties *)

(** A required fact's arguments: a column, any value, or a constant. *)
Inductive sarg : Type := SAVar (x : string) | SAWild | SAConst (v : value).

Inductive spf : Type :=
| SPGuard (e : sexpr)
| SPAtom (r : rel) (args : list sarg)
| SPAnd (a b : spf)
| SPOr (a b : spf).

Definition smatch (E : env) (a : sarg) (v : value) : Prop :=
  match a with SAVar x => lookup E x = Some v | SAWild => True | SAConst c => c = v end.

Fixpoint spf_holds (n : nat) (P : fset) (E : env) (f : spf) : Prop :=
  match f with
  | SPGuard e => seval n E e = Some (VBool true)
  | SPAtom r args => exists vs, P (r, vs) /\ Forall2 (smatch E) args vs
  | SPAnd a b => spf_holds n P E a /\ spf_holds n P E b
  | SPOr a b => spf_holds n P E a \/ spf_holds n P E b
  end.

(** [always R(c1, ..., ck) => f]: each column is named ([Some x]) or [_]. *)
Definition sprop := (list (option string) * spf)%type.

(** The named columns' values: a [_] column is no name at all. *)
Fixpoint senv (cols : list (option string)) (vs : list value) : env :=
  match cols, vs with
  | Some x :: cs, v :: vs => (x, v) :: senv cs vs
  | None :: cs, _ :: vs => senv cs vs
  | _, _ => []
  end.

Definition sprop_holds (n : nat) (P : fset) (p : sprop) (vs : list value) : Prop :=
  spf_holds n P (senv (fst p) vs) (snd p).

Definition tr_sarg (a : sarg) : option pat :=
  match a with
  | SAVar x => if user_name x then Some (PVar x) else None
  | SAWild => Some PWild
  | SAConst c => Some (PConst c)
  end.

Fixpoint tr_sargs (l : list sarg) : option (list pat) :=
  match l with
  | [] => Some []
  | a :: r => match tr_sarg a, tr_sargs r with Some p, Some ps => Some (p :: ps) | _, _ => None end
  end.

Fixpoint tr_spf (n : nat) (f : spf) : option pf :=
  match f with
  | SPGuard e => match sxtr n e with Some e' => Some (PfGuard e') | None => None end
  | SPAtom r args => match tr_sargs args with Some ps => Some (PfAtom r ps) | None => None end
  | SPAnd a b => match tr_spf n a, tr_spf n b with Some a', Some b' => Some (PfAnd a' b') | _, _ => None end
  | SPOr a b => match tr_spf n a, tr_spf n b with Some a', Some b' => Some (PfOr a' b') | _, _ => None end
  end.

(** A [_] column gets a name no program can use. *)
Fixpoint col_names (k : nat) (cols : list (option string)) : list string :=
  match cols with
  | [] => []
  | Some x :: cs => x :: col_names (S k) cs
  | None :: cs => wild k :: col_names (S k) cs
  end.

Definition tr_sprop (n : nat) (p : sprop) : option prop :=
  if forallb (fun c => match c with Some x => user_name x | None => true end) (fst p) then
    match tr_spf n (snd p) with
    | Some b => Some (mkProp (col_names 0 (fst p)) b)
    | None => None
    end
  else None.

Lemma tr_sargs_ok : forall args ps E vs,
  tr_sargs args = Some ps -> (Forall2 (pmatch E) ps vs <-> Forall2 (smatch E) args vs).
Proof.
  induction args as [| a args IH]; intros ps E vs H; simpl in H.
  - inversion H; subst. split; intros F2; inversion F2; constructor.
  - destruct (tr_sarg a) as [p |] eqn:Qa, (tr_sargs args) as [ps' |] eqn:Qr; inversion H; subst.
    assert (Hp : forall v, pmatch E p v <-> smatch E a v).
    { intros v. destruct a; simpl in Qa; [destruct (user_name x); [|discriminate] | |]; inversion Qa; subst; simpl; tauto. }
    split; intros F2; inversion F2; subst; constructor;
      try (apply Hp; assumption); apply (IH ps'); auto.
Qed.

Lemma tr_spf_ok : forall n f pf P E,
  tr_spf n f = Some pf -> (pf_holds P E pf <-> spf_holds n P E f).
Proof.
  intros n. induction f; intros pf P E H; simpl in H.
  - destruct (sxtr n e) eqn:Q; inversion H; subst. simpl. rewrite (proj1 (tr_eval n) _ _ Q E). tauto.
  - destruct (tr_sargs args) eqn:Q; inversion H; subst. simpl.
    split; intros [vs [Hp Hm]]; exists vs; split; auto; apply (tr_sargs_ok _ _ _ _ Q); auto.
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; inversion H; subst. simpl.
    rewrite (IHf1 _ P E eq_refl), (IHf2 _ P E eq_refl). tauto.
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; inversion H; subst. simpl.
    rewrite (IHf1 _ P E eq_refl), (IHf2 _ P E eq_refl). tauto.
Qed.

(** A surface property only reads the program's names. *)
Fixpoint spf_names (f : spf) : list string :=
  match f with
  | SPGuard e => sfv e
  | SPAtom _ args => flat_map (fun a => match a with SAVar x => [x] | _ => [] end) args
  | SPAnd a b | SPOr a b => spf_names a ++ spf_names b
  end.

Lemma spf_agree : forall n f pf P E1 E2,
  tr_spf n f = Some pf -> agree (spf_names f) E1 E2 -> (spf_holds n P E1 f <-> spf_holds n P E2 f).
Proof.
  intros n. induction f; intros pf P E1 E2 H Ha; simpl in H, Ha |- *.
  - rewrite (proj1 (seval_agree n) _ _ _ Ha). tauto.
  - assert (Hm : forall vs, Forall2 (smatch E1) args vs <-> Forall2 (smatch E2) args vs).
    { clear H. induction args as [| a args IHa]; intros vs; simpl in Ha.
      - split; intros F2; inversion F2; constructor.
      - assert (Hx : forall v, smatch E1 a v <-> smatch E2 a v).
        { intros v. destruct a; simpl; try tauto. rewrite (Ha x); [tauto | simpl; auto]. }
        assert (Hr : agree (flat_map (fun a => match a with SAVar x => [x] | _ => [] end) args) E1 E2).
        { intros y Hy. apply Ha. apply in_or_app. auto. }
        split; intros F2; inversion F2; subst; constructor;
          try (apply Hx; assumption); apply (IHa Hr); auto. }
    split; intros [vs [Hp Hv]]; exists vs; split; auto; apply Hm; auto.
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; inversion H; subst.
    rewrite (IHf1 _ P E1 E2 eq_refl (agree_app_l _ _ _ _ Ha)), (IHf2 _ P E1 E2 eq_refl (agree_app_r _ _ _ _ Ha)). tauto.
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; inversion H; subst.
    rewrite (IHf1 _ P E1 E2 eq_refl (agree_app_l _ _ _ _ Ha)), (IHf2 _ P E1 E2 eq_refl (agree_app_r _ _ _ _ Ha)). tauto.
Qed.

Lemma spf_names_user : forall n f pf, tr_spf n f = Some pf -> forall x, In x (spf_names f) -> user_name x = true.
Proof.
  intros n. induction f; intros pf H x Hx; simpl in H, Hx.
  - destruct (sxtr n e) eqn:Q; [| discriminate]. exact (proj1 (tr_user n) _ _ Q x Hx).
  - destruct (tr_sargs args) eqn:Q; [| discriminate]. clear H.
    revert l Q. induction args as [| a args IHa]; intros l Q; simpl in Q, Hx; [contradiction |].
    destruct (tr_sarg a) eqn:Qa, (tr_sargs args) eqn:Qr; try discriminate.
    apply in_app_or in Hx. destruct Hx as [Hx | Hx]; [| eapply IHa; eauto].
    destruct a; simpl in Hx; try contradiction. destruct Hx as [<- | []].
    simpl in Qa. destruct (user_name x0); [reflexivity | discriminate].
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; try discriminate.
    apply in_app_or in Hx. destruct Hx; eauto.
  - destruct (tr_spf n f1) eqn:Q1, (tr_spf n f2) eqn:Q2; try discriminate.
    apply in_app_or in Hx. destruct Hx; eauto.
Qed.

(** The core's environment for a fact agrees with the surface one on every
    name a program can use: the [_] columns' names are not such names. *)
Lemma col_names_env : forall cols k vs x, user_name x = true -> length vs = length cols ->
  lookup (combine (col_names k cols) vs) x = lookup (senv cols vs) x.
Proof.
  induction cols as [| c cols IH]; intros k vs x Ux L; [reflexivity |].
  destruct vs as [| v vs]; [discriminate |]. simpl in L.
  destruct c as [y |]; simpl.
  - destruct (String.eqb x y); auto.
  - destruct (String.eqb x (wild k)) eqn:Q.
    + apply String.eqb_eq in Q. exfalso. exact (user_not_wild x k Ux Q).
    + auto.
Qed.

(** A translated property holds of a fact exactly when the surface property
    does. *)
Theorem tr_sprop_ok : forall n p pr P vs,
  tr_sprop n p = Some pr -> length vs = length (fst p) ->
  (prop_holds P pr vs <-> sprop_holds n P p vs).
Proof.
  intros n [cols f] pr P vs H L. unfold tr_sprop in H. simpl in *.
  destruct (forallb _ cols); [| discriminate].
  destruct (tr_spf n f) as [b |] eqn:Q; inversion H; subst. unfold prop_holds, sprop_holds. simpl.
  rewrite (tr_spf_ok n f b P _ Q).
  apply (spf_agree n f b P _ _ Q). intros x Hx.
  apply col_names_env; [exact (spf_names_user n f b Q x Hx) | exact L].
Qed.

End Meaning.

(** ** Keys and answers: columns by name *)

Fixpoint col_index (cols : list string) (x : string) : option nat :=
  match cols with
  | [] => None
  | c :: cs => if String.eqb x c then Some 0 else match col_index cs x with Some i => Some (S i) | None => None end
  end.

Fixpoint tr_cols (cols names : list string) : option (list nat) :=
  match names with
  | [] => Some []
  | x :: r => match col_index cols x, tr_cols cols r with Some i, Some is => Some (i :: is) | _, _ => None end
  end.

Lemma col_index_ok : forall cols x i, col_index cols x = Some i -> nth_error cols i = Some x.
Proof.
  induction cols as [| c cols IH]; intros x i H; simpl in H; [discriminate |].
  destruct (String.eqb x c) eqn:Q.
  - inversion H; subst. apply String.eqb_eq in Q. subst. reflexivity.
  - destruct (col_index cols x) eqn:Q2; inversion H; subst. simpl. auto.
Qed.

(** Each column the core gets is the column of that name. *)
Theorem tr_key_ok : forall cols names is,
  tr_cols cols names = Some is -> Forall2 (fun x i => nth_error cols i = Some x) names is.
Proof.
  intros cols. induction names as [| x r IH]; intros is H; simpl in H.
  - inversion H; constructor.
  - destruct (col_index cols x) eqn:Q1, (tr_cols cols r) eqn:Q2; inversion H; subst.
    constructor; [apply col_index_ok; auto | apply IH; auto].
Qed.
