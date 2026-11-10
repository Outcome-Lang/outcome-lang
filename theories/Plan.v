(** * Compiled rule bodies (plans)

    The evaluator interprets a rule body literal by literal over an
    environment of named variables: every variable use is a lookup by name,
    every pattern decides at run time whether it binds or compares, every
    expression is walked by [eval]. A rule's body is fixed when the program
    is loaded, so all of that can be decided once. This file compiles a rule
    into a [prule]:

    - variables become positions in a list of values (the "slots"), chosen
      from the static order in which the body binds them: [slot_of];
    - expressions become trees reading slots by position ([texp]), then
      functions built once ([ccompile]), kept with their tree: [cexp];
    - each atom's columns become one action each (skip, compare with a
      constant, compare with a slot, bind a new slot): [ccols];
    - each atom gets its access path (the relation's slice, or its
      first-key index with a key from a constant or a slot), the same one
      [eval_body_ix] would pick at run time: [ckey];
    - the head's expressions are compiled against the slots the body binds.

    [plan_out m (compile_rule r)] is then exactly [flat_out m r], the output
    the evaluator computes for a rule of a non-recursive stratum, on every
    relation map ([plan_out_eq]). Strata evaluated with plans
    ([stratum_mp], [run_strata_cp]) are therefore exactly the evaluator's,
    and so is an incremental tick that uses them ([citick_eq]), which by
    [IncrProof.itick_spec] computes [tick] ([citick_spec]).

    The correspondence behind it all: a slot list [sv] under the static
    context [cx] (the names of the slots, most recent first) stands for the
    environment [combine cx sv]. *)

From Stdlib Require Import String List Bool Lia Setoid.
From Stdlib Require MSetRBT Orders.
From OC Require Import Types Order Expr Rules Safety Props Incr IncrProof Ivm.
Import ListNotations.

(** ** Slots *)

(** The slot of variable [x]: its first position in [cx]. *)
Fixpoint slot_of (cx : list string) (x : string) : option nat :=
  match cx with
  | [] => None
  | y :: cx' => if String.eqb x y then Some 0 else option_map S (slot_of cx' x)
  end.

Lemma lookup_combine : forall cx (sv : list value) x, length sv = length cx ->
  lookup (combine cx sv) x = match slot_of cx x with Some i => nth_error sv i | None => None end.
Proof.
  induction cx as [|y cx IH]; intros [|v sv] x H; cbn in *; try discriminate; [reflexivity |].
  destruct (String.eqb x y); [reflexivity |].
  rewrite IH by (injection H; auto). destruct (slot_of cx x); reflexivity.
Qed.

Lemma slot_of_lt : forall cx x i, slot_of cx x = Some i -> i < length cx.
Proof.
  induction cx as [|y cx IH]; intros x i H; cbn in H; [discriminate |].
  destruct (String.eqb x y); [injection H as <-; cbn; lia |].
  destruct (slot_of cx x) as [j|] eqn:Hj; cbn in H; [| discriminate].
  injection H as <-. cbn. specialize (IH x j Hj). lia.
Qed.

(** ** Compiled expressions *)

Inductive ctree : Type :=
| CVar (i : nat)
| CNone                (* a variable the body does not bind: no value *)
| CConst (v : value)
| CUn (o : unop) (a : ctree)
| CBin (o : binop) (a b : ctree)
| CPair (a b : ctree)
| CFst (a : ctree)
| CSnd (a : ctree)
| CInl (a : ctree)
| CInr (a : ctree)
| CCase (a l r : ctree)     (* [l], [r] see the payload at slot 0 *)
| CIf (c a b : ctree)
| CLet (a b : ctree)        (* [b] sees [a]'s value at slot 0 *)
| CNil
| CCons (h t : ctree)
| CFold (l i b : ctree).    (* [b] sees the element at slot 0, the accumulator at 1 *)

Fixpoint teval (sv : list value) (e : ctree) : option value :=
  match e with
  | CVar i => nth_error sv i
  | CNone => None
  | CConst v => Some v
  | CUn o a => match teval sv a with Some va => eval_unop o va | None => None end
  | CBin o a b =>
      match teval sv a, teval sv b with
      | Some va, Some vb => eval_binop o va vb
      | _, _ => None
      end
  | CPair a b =>
      match teval sv a, teval sv b with
      | Some va, Some vb => Some (VPair va vb)
      | _, _ => None
      end
  | CFst a => match teval sv a with Some (VPair va _) => Some va | _ => None end
  | CSnd a => match teval sv a with Some (VPair _ vb) => Some vb | _ => None end
  | CInl a => match teval sv a with Some va => Some (VInl va) | None => None end
  | CInr a => match teval sv a with Some va => Some (VInr va) | None => None end
  | CCase a l r =>
      match teval sv a with
      | Some (VInl v) => teval (v :: sv) l
      | Some (VInr v) => teval (v :: sv) r
      | _ => None
      end
  | CIf c a b =>
      match teval sv c with
      | Some (VBool true) => teval sv a
      | Some (VBool false) => teval sv b
      | _ => None
      end
  | CLet a b => match teval sv a with Some va => teval (va :: sv) b | None => None end
  | CNil => Some VNil
  | CCons h t =>
      match teval sv h, teval sv t with
      | Some vh, Some vt => Some (VCons vh vt)
      | _, _ => None
      end
  | CFold l i b =>
      match teval sv l, teval sv i with
      | Some vl, Some vi =>
          (fix go (v : value) : option value :=
             match v with
             | VNil => Some vi
             | VCons h t =>
                 match go t with
                 | Some va => teval (h :: va :: sv) b
                 | None => None
                 end
             | _ => None
             end) vl
      | _, _ => None
      end
  end.

Fixpoint texp (cx : list string) (e : expr) : ctree :=
  match e with
  | EVar x => match slot_of cx x with Some i => CVar i | None => CNone end
  | EConst v _ => CConst v
  | EUn o a => CUn o (texp cx a)
  | EBin o a b => CBin o (texp cx a) (texp cx b)
  | EPair a b => CPair (texp cx a) (texp cx b)
  | EFst a => CFst (texp cx a)
  | ESnd a => CSnd (texp cx a)
  | EInl _ a => CInl (texp cx a)
  | EInr _ a => CInr (texp cx a)
  | ECase a x l y r => CCase (texp cx a) (texp (x :: cx) l) (texp (y :: cx) r)
  | EIf c a b => CIf (texp cx c) (texp cx a) (texp cx b)
  | ELet x a b => CLet (texp cx a) (texp (x :: cx) b)
  | ENil _ => CNil
  | ECons h t => CCons (texp cx h) (texp cx t)
  | EFold l i x acc b => CFold (texp cx l) (texp cx i) (texp (x :: acc :: cx) b)
  end.

Theorem texp_correct : forall e cx sv, length sv = length cx ->
  teval sv (texp cx e) = eval (combine cx sv) e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | t a IHa | t a IHa
                 | a IHa x l IHl y r IHr | c IHc a IHa b IHb | x a IHa b IHb | t | h IHh tl IHt
                 | l IHl i IHi x acc b IHb];
    intros cx sv H; cbn [texp teval eval].
  - rewrite lookup_combine by exact H. destruct (slot_of cx x); reflexivity.
  - reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa, IHb by exact H. reflexivity.
  - rewrite IHa, IHb by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. destruct (eval (combine cx sv) a) as [[]|]; try reflexivity.
    + rewrite IHl by (cbn; f_equal; exact H). reflexivity.
    + rewrite IHr by (cbn; f_equal; exact H). reflexivity.
  - rewrite IHc by exact H. destruct (eval (combine cx sv) c) as [[]|]; try reflexivity.
    destruct b0; [apply IHa | apply IHb]; exact H.
  - rewrite IHa by exact H. destruct (eval (combine cx sv) a); [| reflexivity].
    rewrite IHb by (cbn; f_equal; exact H). reflexivity.
  - reflexivity.
  - rewrite IHh, IHt by exact H. reflexivity.
  - rewrite IHl, IHi by exact H.
    destruct (eval (combine cx sv) l) as [vl|]; [| reflexivity].
    destruct (eval (combine cx sv) i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | h IHh tl IHt]; try reflexivity.
    rewrite IHt.
    match goal with |- match ?o with Some _ => _ | None => None end = _ => destruct o end; [| reflexivity].
    rewrite IHb by (cbn; f_equal; f_equal; exact H). reflexivity.
Qed.

(** *** Expressions compiled once to functions

    A plan evaluates its expressions for every candidate, so they are
    compiled once more, when the plan is built, into OCaml closures
    ([ccompile]): the constructors of the tree are looked at once, not at
    every evaluation. On the way, a chain of projections ([CFst]/[CSnd],
    a record's field) becomes one walk down the record's pairs
    ([field_value]), read straight from its slot when it is one
    ([field_slot]). [ccompile_correct]: the closure is [teval] of the tree,
    failures included. The tree stays beside its closure ([cexpr]), for what
    reads expressions as trees (the cost model, the code generator). *)

(** A record is a right-nested pair: its [n]th tail, then its first
    component ([first]) or the tail itself. *)
Fixpoint field_value (n : nat) (first : bool) (v : value) : option value :=
  match n with
  | 0 => if first then match v with VPair a _ => Some a | _ => None end else Some v
  | S n => match v with VPair _ b => field_value n first b | _ => None end
  end.

Fixpoint field_slot (i n : nat) (first : bool) (sv : list value) : option value :=
  match sv with
  | [] => None
  | v :: rest => match i with 0 => field_value n first v | S j => field_slot j n first rest end
  end.

Lemma field_slot_correct : forall i n first sv,
  field_slot i n first sv = match nth_error sv i with Some v => field_value n first v | None => None end.
Proof. induction i; intros n first [|v sv]; cbn; auto. Qed.

(** Trees with projection chains fused into fields. *)
Inductive ftree : Type :=
| FVar (i : nat)
| FNone
| FConst (v : value)
| FUn (o : unop) (a : ftree)
| FBin (o : binop) (a b : ftree)
| FPair (a b : ftree)
| FField (n : nat) (first : bool) (a : ftree)
| FInl (a : ftree)
| FInr (a : ftree)
| FCase (a l r : ftree)
| FIf (c a b : ftree)
| FLet (a b : ftree)
| FNil
| FCons (h t : ftree)
| FFold (l i b : ftree).

Fixpoint feval (sv : list value) (e : ftree) : option value :=
  match e with
  | FVar i => nth_error sv i
  | FNone => None
  | FConst v => Some v
  | FUn o a => match feval sv a with Some va => eval_unop o va | None => None end
  | FBin o a b =>
      match feval sv a, feval sv b with
      | Some va, Some vb => eval_binop o va vb
      | _, _ => None
      end
  | FPair a b =>
      match feval sv a, feval sv b with
      | Some va, Some vb => Some (VPair va vb)
      | _, _ => None
      end
  | FField n first a => match feval sv a with Some v => field_value n first v | None => None end
  | FInl a => match feval sv a with Some va => Some (VInl va) | None => None end
  | FInr a => match feval sv a with Some va => Some (VInr va) | None => None end
  | FCase a l r =>
      match feval sv a with
      | Some (VInl v) => feval (v :: sv) l
      | Some (VInr v) => feval (v :: sv) r
      | _ => None
      end
  | FIf c a b =>
      match feval sv c with
      | Some (VBool true) => feval sv a
      | Some (VBool false) => feval sv b
      | _ => None
      end
  | FLet a b => match feval sv a with Some va => feval (va :: sv) b | None => None end
  | FNil => Some VNil
  | FCons h t =>
      match feval sv h, feval sv t with
      | Some vh, Some vt => Some (VCons vh vt)
      | _, _ => None
      end
  | FFold l i b =>
      match feval sv l, feval sv i with
      | Some vl, Some vi =>
          (fix go (v : value) : option value :=
             match v with
             | VNil => Some vi
             | VCons h t => match go t with Some va => feval (h :: va :: sv) b | None => None end
             | _ => None
             end) vl
      | _, _ => None
      end
  end.

Definition ffst (a : ftree) : ftree := match a with FField n false b => FField n true b | _ => FField 0 true a end.
Definition fsnd (a : ftree) : ftree := match a with FField n false b => FField (S n) false b | _ => FField 1 false a end.

Lemma field_value_fst : forall n v,
  field_value n true v = match field_value n false v with Some (VPair a _) => Some a | _ => None end.
Proof. induction n; intros v; destruct v; cbn; auto. Qed.

Lemma field_value_snd : forall n v,
  field_value (S n) false v = match field_value n false v with Some (VPair _ b) => Some b | _ => None end.
Proof. induction n; intros v; destruct v; cbn; auto. apply IHn. Qed.

Lemma ffst_correct : forall a sv,
  feval sv (ffst a) = match feval sv a with Some (VPair v _) => Some v | _ => None end.
Proof.
  intros a sv. destruct a; cbn [ffst]; try reflexivity.
  destruct first; cbn [ffst feval field_value].
  - destruct (feval sv a) as [v|]; [destruct (field_value n true v) as [[]|] |]; reflexivity.
  - destruct (feval sv a) as [v|]; [apply field_value_fst | reflexivity].
Qed.

Lemma fsnd_correct : forall a sv,
  feval sv (fsnd a) = match feval sv a with Some (VPair _ v) => Some v | _ => None end.
Proof.
  intros a sv. destruct a; cbn [fsnd]; try reflexivity.
  destruct first; cbn [fsnd feval field_value].
  - destruct (feval sv a) as [v|]; [destruct (field_value n true v) as [[]|] |]; reflexivity.
  - destruct (feval sv a) as [v|]; [apply field_value_snd | reflexivity].
Qed.

Fixpoint fuse (e : ctree) : ftree :=
  match e with
  | CVar i => FVar i
  | CNone => FNone
  | CConst v => FConst v
  | CUn o a => FUn o (fuse a)
  | CBin o a b => FBin o (fuse a) (fuse b)
  | CPair a b => FPair (fuse a) (fuse b)
  | CFst a => ffst (fuse a)
  | CSnd a => fsnd (fuse a)
  | CInl a => FInl (fuse a)
  | CInr a => FInr (fuse a)
  | CCase a l r => FCase (fuse a) (fuse l) (fuse r)
  | CIf c a b => FIf (fuse c) (fuse a) (fuse b)
  | CLet a b => FLet (fuse a) (fuse b)
  | CNil => FNil
  | CCons h t => FCons (fuse h) (fuse t)
  | CFold l i b => FFold (fuse l) (fuse i) (fuse b)
  end.

Lemma fuse_correct : forall e sv, feval sv (fuse e) = teval sv e.
Proof.
  induction e as [i | | v | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | a IHa | a IHa
                 | a IHa l IHl r IHr | c IHc a IHa b IHb | a IHa b IHb | | h IHh t IHt | l IHl i IHi b IHb];
    intros sv; cbn [fuse feval teval]; try reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite ffst_correct, IHa. reflexivity.
  - rewrite fsnd_correct, IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. destruct (teval sv a) as [[]|]; try reflexivity; [apply IHl | apply IHr].
  - rewrite IHc. destruct (teval sv c) as [[]|]; try reflexivity. destruct b0; [apply IHa | apply IHb].
  - rewrite IHa. destruct (teval sv a); [apply IHb | reflexivity].
  - rewrite IHh, IHt. reflexivity.
  - rewrite IHl, IHi.
    destruct (teval sv l) as [vl|]; [| reflexivity]. destruct (teval sv i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | h IHh tl IHt]; try reflexivity.
    rewrite IHt. match goal with |- match ?o with Some _ => _ | None => None end = _ => destruct o end; [| reflexivity].
    apply IHb.
Qed.

(** A right fold with bounded call-stack use, including improper-list refusal. *)
Fixpoint vfold_ref (f : value -> value -> option value) (vi v : value) : option value :=
  match v with
  | VNil => Some vi
  | VCons h t => match vfold_ref f vi t with Some a => f h a | None => None end
  | _ => None
  end.

Fixpoint vfold_collect (v : value) (acc : list value) : option (list value) :=
  match v with
  | VNil => Some acc
  | VCons h t => vfold_collect t (h :: acc)
  | _ => None
  end.

Fixpoint vfold_run (f : value -> value -> option value) (acc : value) (xs : list value) : option value :=
  match xs with
  | [] => Some acc
  | h :: t => match f h acc with Some a => vfold_run f a t | None => None end
  end.

Definition vfold (f : value -> value -> option value) (vi v : value) : option value :=
  match vfold_collect v [] with Some xs => vfold_run f vi xs | None => None end.

Lemma vfold_collect_correct : forall v acc f vi,
  (match vfold_collect v acc with Some xs => vfold_run f vi xs | None => None end) =
  (match vfold_ref f vi v with Some a => vfold_run f a acc | None => None end).
Proof.
  induction v as [| | | | | | | | h IHh t IHt]; intros acc f vi; cbn; try reflexivity.
  rewrite IHt. destruct (vfold_ref f vi t) as [a|]; [| reflexivity].
  cbn. destruct (f h a); reflexivity.
Qed.

Lemma vfold_correct : forall f vi v, vfold f vi v = vfold_ref f vi v.
Proof.
  intros. unfold vfold. rewrite vfold_collect_correct.
  destruct (vfold_ref f vi v); reflexivity.
Qed.

(** Closures: each node's closure built once from its children's. *)
Fixpoint fcomp (e : ftree) : list value -> option value :=
  match e with
  | FVar i => fun sv => nth_error sv i
  | FNone => fun _ => None
  | FConst v => fun _ => Some v
  | FUn o a => let fa := fcomp a in
      fun sv => match fa sv with Some va => eval_unop o va | None => None end
  | FBin o a b => let fa := fcomp a in let fb := fcomp b in
      fun sv => match fa sv, fb sv with Some va, Some vb => eval_binop o va vb | _, _ => None end
  | FPair a b => let fa := fcomp a in let fb := fcomp b in
      fun sv => match fa sv, fb sv with Some va, Some vb => Some (VPair va vb) | _, _ => None end
  | FField n first a =>
      match a with
      | FVar i => fun sv => field_slot i n first sv
      | _ => let fa := fcomp a in fun sv => match fa sv with Some v => field_value n first v | None => None end
      end
  | FInl a => let fa := fcomp a in fun sv => match fa sv with Some va => Some (VInl va) | None => None end
  | FInr a => let fa := fcomp a in fun sv => match fa sv with Some va => Some (VInr va) | None => None end
  | FCase a l r => let fa := fcomp a in let fl := fcomp l in let fr := fcomp r in
      fun sv => match fa sv with Some (VInl v) => fl (v :: sv) | Some (VInr v) => fr (v :: sv) | _ => None end
  | FIf c a b => let fc := fcomp c in let fa := fcomp a in let fb := fcomp b in
      fun sv => match fc sv with Some (VBool true) => fa sv | Some (VBool false) => fb sv | _ => None end
  | FLet a b => let fa := fcomp a in let fb := fcomp b in
      fun sv => match fa sv with Some va => fb (va :: sv) | None => None end
  | FNil => fun _ => Some VNil
  | FCons h t => let fh := fcomp h in let ft := fcomp t in
      fun sv => match fh sv, ft sv with Some vh, Some vt => Some (VCons vh vt) | _, _ => None end
  | FFold l i b => let fl := fcomp l in let fi := fcomp i in let fb := fcomp b in
      fun sv => match fl sv, fi sv with
        | Some vl, Some vi =>
            vfold (fun h va => fb (h :: va :: sv)) vi vl
        | _, _ => None end
  end.

Lemma fcomp_correct : forall e sv, fcomp e sv = feval sv e.
Proof.
  induction e as [i | | v | o a IHa | o a IHa b IHb | a IHa b IHb | n first a IHa | a IHa | a IHa
                 | a IHa l IHl r IHr | c IHc a IHa b IHb | a IHa b IHb | | h IHh t IHt | l IHl i IHi b IHb];
    intros sv; cbn [fcomp feval]; try reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - destruct a; cbn [feval]; try (rewrite IHa; reflexivity). apply field_slot_correct.
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - rewrite IHa. destruct (feval sv a) as [[]|]; try reflexivity; [apply IHl | apply IHr].
  - rewrite IHc. destruct (feval sv c) as [[]|]; try reflexivity. destruct b0; [apply IHa | apply IHb].
  - rewrite IHa. destruct (feval sv a); [apply IHb | reflexivity].
  - rewrite IHh, IHt. reflexivity.
  - rewrite IHl, IHi.
    destruct (feval sv l) as [vl|]; [| reflexivity]. destruct (feval sv i) as [vi|]; [| reflexivity].
    rewrite vfold_correct.
    induction vl as [| | | | | | | | h IHh tl IHt]; cbn [vfold_ref]; try reflexivity.
    rewrite IHt. match goal with |- match ?o with Some _ => _ | None => None end = _ => destruct o end; [| reflexivity].
    apply IHb.
Qed.

Definition ccompile (e : ctree) : list value -> option value := fcomp (fuse e).

Lemma ccompile_correct : forall e sv, ccompile e sv = teval sv e.
Proof. intros e sv. unfold ccompile. rewrite fcomp_correct. apply fuse_correct. Qed.

(** A compiled expression: its tree, and its closure, which computes the
    tree's value. *)
Record cexpr : Type := mk_cexpr {
  ce_t : ctree;
  ce_f : list value -> option value;
  ce_ok : forall sv, ce_f sv = teval sv ce_t
}.

Definition ceval (sv : list value) (e : cexpr) : option value := ce_f e sv.

Lemma ceval_t : forall sv e, ceval sv e = teval sv (ce_t e).
Proof. intros sv e. apply (ce_ok e). Qed.

Definition cexp (cx : list string) (e : expr) : cexpr :=
  let t := texp cx e in mk_cexpr t (ccompile t) (ccompile_correct t).

Lemma ce_t_cexp : forall cx e, ce_t (cexp cx e) = texp cx e.
Proof. reflexivity. Qed.

Theorem cexp_correct : forall e cx sv, length sv = length cx ->
  ceval sv (cexp cx e) = eval (combine cx sv) e.
Proof. intros e cx sv H. rewrite ceval_t, ce_t_cexp. apply texp_correct, H. Qed.


Fixpoint ceval_list (sv : list value) (es : list cexpr) : option (list value) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match ceval sv e, ceval_list sv es' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Lemma ceval_list_correct : forall es cx sv, length sv = length cx ->
  ceval_list sv (map (cexp cx) es) = eval_exprs (combine cx sv) es.
Proof.
  induction es as [|e es IH]; intros cx sv H; [reflexivity |].
  cbn [map ceval_list eval_exprs]. rewrite cexp_correct, IH by exact H. reflexivity.
Qed.

(** ** Compiled atoms *)

(** What to do with one column of a fact. *)
Inductive colop : Type :=
| OSkip                (* a wildcard *)
| OConst (c : value)   (* must equal [c] *)
| OSlot (i : nat)      (* must equal slot [i] *)
| OBind.               (* becomes the new slot 0 *)

Fixpoint exec_cols (os : list colop) (sv : list value) (vs : list value) : option (list value) :=
  match os, vs with
  | [], [] => Some sv
  | o :: os', v :: vs' =>
      match o with
      | OSkip => exec_cols os' sv vs'
      | OConst c => if value_eqb c v then exec_cols os' sv vs' else None
      | OSlot i =>
          match nth_error sv i with
          | Some v' => if value_eqb v' v then exec_cols os' sv vs' else None
          | None => None
          end
      | OBind => exec_cols os' (v :: sv) vs'
      end
  | _, _ => None
  end.

Fixpoint ccols (cx : list string) (ps : list pat) : list colop * list string :=
  match ps with
  | [] => ([], cx)
  | PWild :: ps' => let (os, cx') := ccols cx ps' in (OSkip :: os, cx')
  | PConst c :: ps' => let (os, cx') := ccols cx ps' in (OConst c :: os, cx')
  | PVar x :: ps' =>
      match slot_of cx x with
      | Some i => let (os, cx') := ccols cx ps' in (OSlot i :: os, cx')
      | None => let (os, cx') := ccols (x :: cx) ps' in (OBind :: os, cx')
      end
  end.

Lemma ccols_correct : forall ps cx sv vs, length sv = length cx ->
  match_pats (combine cx sv) ps vs = option_map (combine (snd (ccols cx ps))) (exec_cols (fst (ccols cx ps)) sv vs) /\
  (forall sv', exec_cols (fst (ccols cx ps)) sv vs = Some sv' -> length sv' = length (snd (ccols cx ps))).
Proof.
  induction ps as [|p ps IH]; intros cx sv vs H.
  - destruct vs; cbn; [split; [reflexivity | intros sv' E; injection E as <-; exact H] |].
    split; [reflexivity | discriminate].
  - destruct p as [x | | c].
    + cbn [ccols]. destruct (slot_of cx x) as [i|] eqn:Hi.
      * destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
        destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
        cbn [match_pats exec_cols]. rewrite lookup_combine, Hi by exact H.
        destruct (nth_error sv i) eqn:En;
          [| exfalso; apply nth_error_None in En; pose proof (slot_of_lt cx x i Hi); lia].
        destruct (value_eqb v0 v); [| split; [reflexivity | discriminate]].
        specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
      * destruct (ccols (x :: cx) ps) as [os cx'] eqn:Hc. cbn [fst snd].
        destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
        cbn [match_pats exec_cols]. rewrite lookup_combine, Hi by exact H.
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        specialize (IH (x :: cx) (v :: sv) vs H'). rewrite Hc in IH. exact IH.
    + cbn [ccols]. destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
      destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
      cbn [match_pats exec_cols]. specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
    + cbn [ccols]. destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
      destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
      cbn [match_pats exec_cols]. destruct (value_eqb c v); [| split; [reflexivity | discriminate]].
      specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
Qed.

(** The first-key lookup of an atom, if it has one ([K2]: the first two
    arguments are bound). *)
Inductive kref : Type := KNone | KConst (c : value) | KSlot (i : nat) | K2 (a b : kref).

Fixpoint kval (sv : list value) (k : kref) : option value :=
  match k with KNone => None | KConst c => Some c | KSlot i => nth_error sv i | K2 a _ => kval sv a end.

(** The second argument's value, for [K2]. *)
Definition kval2 (sv : list value) (k : kref) : option value :=
  match k with K2 _ b => kval sv b | _ => None end.

Definition pkref (cx : list string) (p : pat) : kref :=
  match p with
  | PVar x => match slot_of cx x with Some i => KSlot i | None => KNone end
  | PConst c => KConst c
  | PWild => KNone
  end.

(** The access path [cands] picks for an atom on [r]: the first-key index
    when [r] is in [rels] and the first argument is bound (with the second
    one too, when it is). *)
Definition ckey (rels : list rel) (cx : list string) (r : rel) (ps : list pat) : kref :=
  if mem r rels then
    match ps with
    | p0 :: rest =>
        match pkref cx p0 with
        | KNone => KNone
        | a => match rest with
               | p1 :: _ => match pkref cx p1 with KNone => a | b => K2 a b end
               | [] => a
               end
        end
    | [] => KNone
    end
  else KNone.

Lemma pkref_val : forall cx sv p, length sv = length cx -> kval sv (pkref cx p) = bound_val (combine cx sv) p.
Proof.
  intros cx sv [x | | c] H; cbn; try reflexivity.
  rewrite lookup_combine by exact H. destruct (slot_of cx x); reflexivity.
Qed.

Lemma ckey_correct : forall rels cx sv r ps, length sv = length cx ->
  kval sv (ckey rels cx r ps) =
  if mem r rels then match ps with p0 :: _ => bound_val (combine cx sv) p0 | [] => None end else None.
Proof.
  intros rels cx sv r ps H. unfold ckey. destruct (mem r rels); [| reflexivity].
  destruct ps as [|p0 rest]; [reflexivity |]. rewrite <- (pkref_val cx sv p0 H).
  destruct (pkref cx p0) as [| c | i | a b] eqn:E0; [reflexivity | | |];
    (destruct rest as [|p1 rest']; [reflexivity |]; destruct (pkref cx p1); reflexivity).
Qed.

Lemma pkref_k2 : forall cx p a b, pkref cx p <> K2 a b.
Proof. intros cx [x | | c] a b H; cbn in H; try discriminate. destruct (slot_of cx x); discriminate. Qed.

Lemma ckey2_correct : forall rels cx sv r ps v, length sv = length cx ->
  kval sv (ckey rels cx r ps) = Some v -> kval2 sv (ckey rels cx r ps) = second_val (combine cx sv) ps.
Proof.
  intros rels cx sv r ps v H Hv. unfold ckey in *. destruct (mem r rels); [| discriminate].
  destruct ps as [|p0 rest]; [discriminate |].
  destruct (pkref cx p0) as [| c | i | a b] eqn:E0; [discriminate | | | exfalso; exact (pkref_k2 _ _ _ _ E0)];
    (destruct rest as [|p1 rest']; [reflexivity |]; unfold second_val; rewrite <- (pkref_val cx sv p1 H);
     destruct (pkref cx p1); reflexivity).
Qed.

(** ** Plans *)

Inductive pstep : Type :=
| PScan (r : rel) (k : kref) (os : list colop)   (* join with the facts of [r] *)
| PNot (r : rel) (k : kref) (os : list colop)    (* no fact of [r] matches *)
| PLet (e : cexpr)                               (* [e]'s value becomes slot 0 *)
| PIf (e : cexpr)                                (* [e] must be true *)
| PIn (e : cexpr).                               (* each element of the list [e] becomes slot 0 *)

Definition pplan := list pstep.

(** The facts an atom looks at, in a relation map. *)
Definition pcands (m : rmap) (sv : list value) (r : rel) (k : kref) : list fact :=
  match kval sv k with
  | Some v => first2 m r v (kval2 sv k)
  | None => rm_get m (VStr r)
  end.

Definition matches_c (r : rel) (os : list colop) (sv : list value) (f : fact) : bool :=
  String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end.

(** Every slot list satisfying the plan, extending [sv]. *)
Fixpoint exec (m : rmap) (p : pplan) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | PScan r k os :: p' =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' => exec m p' sv'
          | None => []
          end
        else []) (pcands m sv r k)
  | PNot r k os :: p' =>
      if existsb (matches_c r os sv) (pcands m sv r k) then [] else exec m p' sv
  | PLet e :: p' =>
      match ceval sv e with
      | Some v => exec m p' (v :: sv)
      | None => []
      end
  | PIf e :: p' =>
      match ceval sv e with
      | Some (VBool true) => exec m p' sv
      | _ => []
      end
  | PIn e :: p' =>
      match ceval sv e with
      | Some l => flat_map (fun v => exec m p' (v :: sv)) (elems l)
      | None => []
      end
  end.

(** The plan of a body, and the names of the slots it ends with. *)
Fixpoint cbody (rels : list rel) (cx : list string) (ls : list literal) : pplan * list string :=
  match ls with
  | [] => ([], cx)
  | LPos r ps :: ls' =>
      let (os, cx1) := ccols cx ps in
      let (p, cx2) := cbody rels cx1 ls' in (PScan r (ckey rels cx r ps) os :: p, cx2)
  | LNeg r ps :: ls' =>
      let (p, cx2) := cbody rels cx ls' in (PNot r (ckey rels cx r ps) (fst (ccols cx ps)) :: p, cx2)
  | LBind x e :: ls' =>
      let (p, cx2) := cbody rels (x :: cx) ls' in (PLet (cexp cx e) :: p, cx2)
  | LGuard e :: ls' =>
      let (p, cx2) := cbody rels cx ls' in (PIf (cexp cx e) :: p, cx2)
  | LIn x e :: ls' =>
      let (p, cx2) := cbody rels (x :: cx) ls' in (PIn (cexp cx e) :: p, cx2)
  end.

Lemma flat_map_ext_in : forall {A B} (f g : A -> list B) (l : list A),
  (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  intros A B f g l H. induction l as [|x l IH]; [reflexivity |].
  cbn. rewrite H by (left; reflexivity). rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma flat_map_nil_in : forall {A B} (f : A -> list B) (l : list A),
  (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof.
  intros A B f l H. induction l as [|x l IH]; [reflexivity |].
  cbn. rewrite H by (left; reflexivity). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma map_flat_map :forall {A B C} (g : B -> C) (f : A -> list B) (l : list A),
  map g (flat_map f l) = flat_map (fun x => map g (f x)) l.
Proof.
  intros A B C g f l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite map_app, IH. reflexivity.
Qed.

Lemma flat_map_map : forall {A B C} (f : B -> list C) (g : A -> B) (l : list A),
  flat_map f (map g l) = flat_map (fun x => f (g x)) l.
Proof. intros A B C f g l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma existsb_ext : forall {A} (f g : A -> bool) (l : list A), (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros A f g l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite H, IH. reflexivity. Qed.

Lemma pcands_correct : forall rels srels m cx sv r ps, length sv = length cx -> mem r srels = true ->
  pcands m sv r (ckey rels cx r ps) = Rules.cands rels srels (mk_index m []) [] (combine cx sv) r ps.
Proof.
  intros rels srels m cx sv r ps H Hs. unfold pcands, Rules.cands.
  destruct (kval sv (ckey rels cx r ps)) as [v|] eqn:Hk.
  - rewrite (ckey2_correct rels cx sv r ps v H Hk). rewrite ckey_correct in Hk by exact H. rewrite Hk. cbn [ix_map]. rewrite first2M_eq. reflexivity.
  - rewrite ckey_correct in Hk by exact H. rewrite Hk, Hs. reflexivity.
Qed.

Lemma mem_in : forall x l, In x l -> mem x l = true.
Proof.
  intros x l H. unfold mem. apply existsb_exists. exists x. split; [exact H | apply String.eqb_refl].
Qed.

(** A plan computes exactly the environments [eval_body_ix] does (as slot
    lists, under the plan's final names), in the same order. *)
Theorem cbody_correct : forall ls rels srels m cx sv, length sv = length cx ->
  (forall x, In x (body_rels ls) -> mem x srels = true) ->
  eval_body_ix rels srels (mk_index m []) [] ls (combine cx sv) =
    map (combine (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv) /\
  Forall (fun sv' => length sv' = length (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv).
Proof.
  induction ls as [|l ls IH]; intros rels srels m cx sv H Hs.
  - cbn. split; [reflexivity | constructor; [exact H | constructor]].
  - destruct l as [r ps | r ps | x e | e | x e].
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (ccols cx ps) as [os cx1] eqn:Hc.
      destruct (cbody rels cx1 ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite <- (pcands_correct rels srels m cx sv r ps H (Hs r (or_introl eq_refl))).
      assert (Hs' : forall x, In x (body_rels ls) -> mem x srels = true) by (intros x Hx; apply Hs; right; exact Hx).
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros f _. destruct (String.eqb (fst f) r); [| reflexivity].
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm Hl]. rewrite Hc in Hm, Hl. cbn [fst snd] in Hm, Hl.
        rewrite Hm. destruct (exec_cols os sv (snd f)) as [sv'|]; [| reflexivity]. cbn [option_map].
        destruct (IH rels srels m cx1 sv' (Hl sv' eq_refl) Hs') as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [f [_ Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        destruct (ccols_correct ps cx sv (snd f) H) as [_ Hl]. rewrite Hc in Hl. cbn [fst snd] in Hl.
        destruct (exec_cols os sv (snd f)) as [sv'|]; [| contradiction].
        destruct (IH rels srels m cx1 sv' (Hl sv' eq_refl) Hs') as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels cx ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite <- (pcands_correct rels srels m cx sv r ps H (Hs r (or_introl eq_refl))).
      assert (Hs' : forall x, In x (body_rels ls) -> mem x srels = true) by (intros x Hx; apply Hs; right; exact Hx).
      assert (Hx : existsb (matches (combine cx sv) r ps) (pcands m sv r (ckey rels cx r ps)) =
                   existsb (matches_c r (fst (ccols cx ps)) sv) (pcands m sv r (ckey rels cx r ps))).
      { apply existsb_ext. intros f. unfold matches, matches_c.
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm _]. rewrite Hm.
        destruct (exec_cols (fst (ccols cx ps)) sv (snd f)); reflexivity. }
      rewrite Hx. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) (pcands m sv r (ckey rels cx r ps))).
      { split; [reflexivity | constructor]. }
      destruct (IH rels srels m cx sv H Hs') as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [v|]; [| split; [reflexivity | constructor]].
      assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
      destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels cx ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [[]|]; try (split; [reflexivity | constructor]).
      destruct b; [| split; [reflexivity | constructor]].
      destruct (IH rels srels m cx sv H Hs) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [l|]; [| split; [reflexivity | constructor]].
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros v _.
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [v [_ Hin]].
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
Qed.

(** ** Compiled rules *)

Record prule : Type := mk_prule {
  pr_head : rel;
  pr_copy : option (rel * nat);    (* a copy rule: its relation and arity *)
  pr_plan : pplan;
  pr_args : list cexpr;
  pr_agg : option cexpr;
  pr_ivm : bool;                   (* maintainable incrementally ([Ivm.ivm_ok]) *)
  pr_join : bool                   (* not a copy of a relation (worth maintaining) *)
}.

Definition compile_rule (r : rule) : prule :=
  let (p, cx) := cbody (ix_rels [] (body r)) [] (body r) in
  mk_prule (head r) (copy_of r) p (map (cexp cx) (head_args r)) (option_map (cexp cx) (ragg r)) (ivm_ok r)
    (match copy_of r with Some _ => false | None => true end).

(** The head of a compiled rule over its body's slot lists. *)
Definition heads_out (pr : prule) (sl : list (list value)) : db :=
  match pr_agg pr with
  | None =>
      flat_map (fun sv => match ceval_list sv (pr_args pr) with
                          | Some vs => [(pr_head pr, vs)]
                          | None => []
                          end) sl
  | Some ce =>
      apply_agg_ps (pr_head pr)
        (flat_map (fun sv => match ceval_list sv (pr_args pr), ceval sv ce with
                             | Some k, Some v => [(k, v)]
                             | _, _ => []
                             end) sl)
  end.

(** A compiled rule's output from a relation map, by [exec] (as [flat_out]:
    copy rules take their relation's facts). *)
Definition plan_out_go (m : rmap) (pr : prule) : db :=
  match pr_copy pr with
  | Some (x, n) => filter (fun f => PeanoNat.Nat.eqb (length (snd f)) n) (rm_get m (VStr x))
  | None => heads_out pr (exec m (pr_plan pr) [])
  end.

(** *** Plans with their relations looked up once

    [exec] finds an atom's relation in the map for every candidate lookup.
    Before running a rule, every atom's map entry is looked up once
    ([resolve_plan]); a rule with an atom whose relation has no facts (decided
    from its entry alone) is not run at all. *)

Inductive rstep : Type :=
| RScan (r : rel) (e : option rentry) (k : kref) (os : list colop)
| RNot (r : rel) (e : option rentry) (k : kref) (os : list colop)
| RLet (e : cexpr)
| RIf (e : cexpr)
| RIn (e : cexpr).

Definition resolve_plan (m : rmap) (p : pplan) : list rstep :=
  map (fun st => match st with
                 | PScan r k os => RScan r (RMap.find (VStr r) m) k os
                 | PNot r k os => RNot r (RMap.find (VStr r) m) k os
                 | PLet e => RLet e
                 | PIf e => RIf e
                 | PIn e => RIn e
                 end) p.

(** [first2_e] with the second slot read only when there is an index by
    two columns to use it ([first2K_eq]). *)
Definition first2K (e : option rentry) (r : rel) (v0 : value) (sv : list value) (k : kref) : list fact :=
  match e with
  | Some (_, Some ix) =>
      match kix_cols c01 ix with
      | Some t =>
          match kval2 sv k with
          | Some v1 => kix_find (VPair (VStr r) (list_to_value [v0; v1])) t
          | None => kix_find (VPair (VStr r) v0) ix
          end
      | None => kix_find (VPair (VStr r) v0) ix
      end
  | Some (fs, None) => filter (fun f => value_eqb (first_key f) (VPair (VStr r) v0)) fs
  | None => []
  end.

Lemma first2K_eq : forall e r v0 sv k, first2K e r v0 sv k = first2_e e r v0 (kval2 sv k).
Proof.
  intros e r v0 sv k. unfold first2K, first2_e.
  destruct e as [[fs [ix|]]|]; try reflexivity. destruct (kix_cols c01 ix), (kval2 sv k); reflexivity.
Qed.

(** [pcands], from the relation's entry. *)
Definition ecands (e : option rentry) (sv : list value) (r : rel) (k : kref) : list fact :=
  match kval sv k with
  | Some v => first2K e r v sv k
  | None => match e with Some (fs, _) => fs | None => [] end
  end.

Fixpoint rexec (p : list rstep) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | RScan r e k os :: p' =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' => rexec p' sv'
          | None => []
          end
        else []) (ecands e sv r k)
  | RNot r e k os :: p' =>
      if existsb (matches_c r os sv) (ecands e sv r k) then [] else rexec p' sv
  | RLet e :: p' =>
      match ceval sv e with
      | Some v => rexec p' (v :: sv)
      | None => []
      end
  | RIf e :: p' =>
      match ceval sv e with
      | Some (VBool true) => rexec p' sv
      | _ => []
      end
  | RIn e :: p' =>
      match ceval sv e with
      | Some l => flat_map (fun v => rexec p' (v :: sv)) (elems l)
      | None => []
      end
  end.

(** An entry with no facts: an empty slice, with no index or the index of
    no facts. *)
Definition entry_empty (e : option rentry) : bool :=
  match e with
  | None => true
  | Some (fs, ix) =>
      match ix with
      | None | Some (IxTree IxLeaf []) =>
          match rows_force fs with [] => true | _ => false end
      | _ => false
      end
  end.

Definition rp_empty (p : list rstep) : bool :=
  existsb (fun st => match st with RScan _ e _ _ => entry_empty e | _ => false end) p.

Definition plan_out (m : rmap) (pr : prule) : db :=
  match pr_copy pr with
  | Some (x, n) => filter (fun f => PeanoNat.Nat.eqb (length (snd f)) n) (rm_get m (VStr x))
  | None =>
      let rp := resolve_plan m (pr_plan pr) in
      if rp_empty rp then [] else heads_out pr (rexec rp [])
  end.

Lemma ecands_find : forall m sv r k, ecands (RMap.find (VStr r) m) sv r k = pcands m sv r k.
Proof.
  intros m sv r k. unfold ecands, pcands, first2, rm_get.
  destruct (kval sv k); [rewrite first2K_eq |]; destruct (RMap.find (VStr r) m) as [[fs [ki|]]|]; reflexivity.
Qed.

Lemma rexec_resolve : forall m p sv, rexec (resolve_plan m p) sv = exec m p sv.
Proof.
  intros m p. induction p as [|st p IH]; intros sv; [reflexivity |].
  destruct st as [r k os | r k os | e | e | e]; cbn [resolve_plan map rexec exec]; fold (resolve_plan m p).
  - rewrite ecands_find. apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
    destruct (exec_cols os sv (snd f)); [apply IH | reflexivity].
  - rewrite ecands_find. destruct (existsb _ _); [reflexivity | apply IH].
  - destruct (ceval sv e); [apply IH | reflexivity].
  - destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
  - destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
Qed.

Lemma entry_empty_cands : forall e sv r k, entry_empty e = true -> ecands e sv r k = [].
Proof.
  intros e sv r k H. unfold entry_empty in H. unfold ecands. rewrite ?first2K_eq.
  destruct e as [[[fs] [ki|]]|]; [| | destruct (kval sv k); reflexivity].
  - destruct ki as [t rest | l | b more]; [| discriminate | discriminate].
    destruct t; [| discriminate]. destruct rest; [| discriminate]. destruct fs; [| discriminate]. destruct (kval sv k); [| reflexivity].
    unfold first2K. destruct (kval2 sv k); reflexivity.
  - destruct fs; [| discriminate]. destruct (kval sv k); reflexivity.
Qed.

Lemma rexec_empty : forall p sv, rp_empty p = true -> rexec p sv = [].
Proof.
  induction p as [|st p IH]; intros sv H; [discriminate |].
  cbn [rp_empty existsb] in H. fold (rp_empty p) in H.
  destruct st as [r e k os | r e k os | c | c | c]; cbn [rexec]; cbn in H.
  - destruct (entry_empty e) eqn:Ee.
    + rewrite entry_empty_cands by exact Ee. reflexivity.
    + apply flat_map_nil_in. intros f _. destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (exec_cols os sv (snd f)); [apply IH, H | reflexivity].
  - destruct (existsb _ _); [reflexivity | apply IH, H].
  - destruct (ceval sv c); [apply IH, H | reflexivity].
  - destruct (ceval sv c) as [[]|]; try reflexivity. destruct b; [apply IH, H | reflexivity].
  - destruct (ceval sv c); [| reflexivity]. apply flat_map_nil_in. intros w _. apply IH, H.
Qed.

Lemma heads_out_nil : forall pr, heads_out pr [] = [].
Proof. intros pr. unfold heads_out. destruct (pr_agg pr); reflexivity. Qed.

Lemma plan_out_go_eq : forall m pr, plan_out m pr = plan_out_go m pr.
Proof.
  intros m pr. unfold plan_out, plan_out_go. destruct (pr_copy pr) as [[x n]|]; [reflexivity |].
  destruct (rp_empty (resolve_plan m (pr_plan pr))) eqn:He.
  - rewrite <- rexec_resolve, (rexec_empty _ _ He), heads_out_nil. reflexivity.
  - rewrite rexec_resolve. reflexivity.
Qed.

(** The compiled rule computes exactly what the evaluator computes for the
    rule, on any relation map. *)
Theorem plan_out_eq : forall m r, plan_out m (compile_rule r) = flat_out m r.
Proof.
  intros m r. rewrite plan_out_go_eq. unfold compile_rule, flat_out.
  destruct (cbody_correct (body r) (ix_rels [] (body r)) (body_rels (body r)) m [] [] eq_refl
              (fun x Hx => mem_in x _ Hx)) as [E F].
  cbn [combine] in E.
  destruct (cbody (ix_rels [] (body r)) [] (body r)) as [p cx] eqn:Hb. cbn [fst snd] in E, F.
  unfold plan_out_go, heads_out. cbn [pr_copy pr_plan pr_args pr_agg pr_head].
  destruct (copy_of r) as [[x n]|]; [reflexivity |].
  rewrite E. rewrite Forall_forall in F. unfold rule_of. destruct (ragg r) as [e|]; cbn [option_map].
  - f_equal. unfold pairs_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct, cexp_correct by (apply F, Hin). reflexivity.
  - unfold plain_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct by (apply F, Hin). reflexivity.
Qed.

(** ** Recursive strata through plans

    A recursive stratum saturates through [Rules.sat_split]: each round
    evaluates its rules over an index of the frozen relations and a list of
    facts; a linear rule reads the previous round's new facts appended to
    all frozen facts ([delta ++ frz]), scanning [frz] for facts of its own
    relation it never contains. Here each rule is compiled once per
    saturation ([xcompile]) into a plan with the same access paths as
    [eval_body_ix] ([xbody_correct]), and a linear rule reads [delta] alone
    ([xexec_app]): the same rounds, exactly ([saturate_x_eq]). *)

Inductive xstep : Type :=
| XScan (r : rel) (k : kref) (sr : bool) (os : list colop)
| XNot (r : rel) (k : kref) (sr : bool) (os : list colop)
| XLet (e : cexpr)
| XIf (e : cexpr)
| XIn (e : cexpr).

(** [Rules.cands], with the literal's choices made when compiled. *)
Definition xcands (ix : index) (d : db) (sv : list value) (r : rel) (k : kref) (sr : bool) : list fact :=
  match kval sv k with
  | Some v => first2K (RMap.find (VStr r) (ix_map ix)) r v sv k
  | None => if sr then rel_find r ix else d
  end.

Fixpoint xexec (ix : index) (d : db) (p : list xstep) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | XScan r k sr os :: p' =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' => xexec ix d p' sv'
          | None => []
          end
        else []) (xcands ix d sv r k sr)
  | XNot r k sr os :: p' =>
      if existsb (matches_c r os sv) (xcands ix d sv r k sr) then [] else xexec ix d p' sv
  | XLet e :: p' =>
      match ceval sv e with
      | Some v => xexec ix d p' (v :: sv)
      | None => []
      end
  | XIf e :: p' =>
      match ceval sv e with
      | Some (VBool true) => xexec ix d p' sv
      | _ => []
      end
  | XIn e :: p' =>
      match ceval sv e with
      | Some l => flat_map (fun v => xexec ix d p' (v :: sv)) (elems l)
      | None => []
      end
  end.

Fixpoint xbody (rels srels : list rel) (cx : list string) (ls : list literal) : list xstep * list string :=
  match ls with
  | [] => ([], cx)
  | LPos r ps :: ls' =>
      let (os, cx1) := ccols cx ps in
      let (p, cx2) := xbody rels srels cx1 ls' in (XScan r (ckey rels cx r ps) (mem r srels) os :: p, cx2)
  | LNeg r ps :: ls' =>
      let (p, cx2) := xbody rels srels cx ls' in (XNot r (ckey rels cx r ps) (mem r srels) (fst (ccols cx ps)) :: p, cx2)
  | LBind x e :: ls' =>
      let (p, cx2) := xbody rels srels (x :: cx) ls' in (XLet (cexp cx e) :: p, cx2)
  | LGuard e :: ls' =>
      let (p, cx2) := xbody rels srels cx ls' in (XIf (cexp cx e) :: p, cx2)
  | LIn x e :: ls' =>
      let (p, cx2) := xbody rels srels (x :: cx) ls' in (XIn (cexp cx e) :: p, cx2)
  end.

Lemma xcands_correct : forall rels srels ix d cx sv r ps, length sv = length cx ->
  xcands ix d sv r (ckey rels cx r ps) (mem r srels) = Rules.cands rels srels ix d (combine cx sv) r ps.
Proof.
  intros rels srels ix d cx sv r ps H. unfold xcands, Rules.cands.
  destruct (kval sv (ckey rels cx r ps)) as [v|] eqn:Hk.
  - rewrite first2K_eq, (ckey2_correct rels cx sv r ps v H Hk). rewrite ckey_correct in Hk by exact H. rewrite Hk. rewrite first2M_eq. unfold first2. reflexivity.
  - rewrite ckey_correct in Hk by exact H. rewrite Hk. reflexivity.
Qed.

Theorem xbody_correct : forall ls rels srels ix d cx sv, length sv = length cx ->
  eval_body_ix rels srels ix d ls (combine cx sv) =
    map (combine (snd (xbody rels srels cx ls))) (xexec ix d (fst (xbody rels srels cx ls)) sv) /\
  Forall (fun sv' => length sv' = length (snd (xbody rels srels cx ls))) (xexec ix d (fst (xbody rels srels cx ls)) sv).
Proof.
  induction ls as [|l ls IH]; intros rels srels ix d cx sv H.
  - cbn. split; [reflexivity | constructor; [exact H | constructor]].
  - destruct l as [r ps | r ps | x e | e | x e].
    + cbn [xbody eval_body_ix].
      destruct (ccols cx ps) as [os cx1] eqn:Hc.
      destruct (xbody rels srels cx1 ls) as [p cx2] eqn:Hb. cbn [fst snd xexec].
      rewrite <- (xcands_correct rels srels ix d cx sv r ps H).
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros f _. destruct (String.eqb (fst f) r); [| reflexivity].
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm Hl]. rewrite Hc in Hm, Hl. cbn [fst snd] in Hm, Hl.
        rewrite Hm. destruct (exec_cols os sv (snd f)) as [sv'|]; [| reflexivity]. cbn [option_map].
        destruct (IH rels srels ix d cx1 sv' (Hl sv' eq_refl)) as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [f [_ Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        destruct (ccols_correct ps cx sv (snd f) H) as [_ Hl]. rewrite Hc in Hl. cbn [fst snd] in Hl.
        destruct (exec_cols os sv (snd f)) as [sv'|] eqn:He; [| contradiction].
        destruct (IH rels srels ix d cx1 sv' (Hl sv' eq_refl)) as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
    + cbn [xbody eval_body_ix].
      destruct (xbody rels srels cx ls) as [p cx2] eqn:Hb. cbn [fst snd xexec].
      rewrite <- (xcands_correct rels srels ix d cx sv r ps H).
      assert (Hx : existsb (matches (combine cx sv) r ps) (xcands ix d sv r (ckey rels cx r ps) (mem r srels)) =
                   existsb (matches_c r (fst (ccols cx ps)) sv) (xcands ix d sv r (ckey rels cx r ps) (mem r srels))).
      { apply existsb_ext. intros f. unfold matches, matches_c.
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm _]. rewrite Hm.
        destruct (exec_cols (fst (ccols cx ps)) sv (snd f)); reflexivity. }
      rewrite Hx. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) (xcands ix d sv r (ckey rels cx r ps) (mem r srels))).
      { split; [reflexivity | constructor]. }
      destruct (IH rels srels ix d cx sv H) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [xbody eval_body_ix].
      destruct (xbody rels srels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd xexec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [v|]; [| split; [reflexivity | constructor]].
      assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
      destruct (IH rels srels ix d (x :: cx) (v :: sv) H') as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [xbody eval_body_ix].
      destruct (xbody rels srels cx ls) as [p cx2] eqn:Hb. cbn [fst snd xexec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [[]|]; try (split; [reflexivity | constructor]).
      destruct b; [| split; [reflexivity | constructor]].
      destruct (IH rels srels ix d cx sv H) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [xbody eval_body_ix].
      destruct (xbody rels srels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd xexec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [l|]; [| split; [reflexivity | constructor]].
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros v _.
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels ix d (x :: cx) (v :: sv) H') as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [v [_ Hin]].
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels ix d (x :: cx) (v :: sv) H') as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
Qed.

Lemma eval_body_ix_nil : forall ix d ls E, eval_body_ix [] [] ix d ls E = eval_body d ls E.
Proof.
  intros ix d. induction ls as [|l ls IH]; intros E; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body_ix eval_body Rules.cands mem existsb].
  - apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
    destruct (match_pats E ps (snd f)); [apply IH | reflexivity].
  - destruct (existsb _ _); [reflexivity | apply IH].
  - destruct (eval E e); [apply IH | reflexivity].
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
  - destruct (eval E e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
Qed.

(** A rule compiled for a stratum's saturation. *)
Record xrule : Type := mk_xrule {
  xr_rule : rule;
  xr_plan : list xstep;
  xr_args : list cexpr;
  xr_agg : option cexpr
}.

Definition xcompile (rels srels : list rel) (r : rule) : xrule :=
  let rels' := filter (fun x => mem x rels) (ix_rels [] (body r)) in
  let srels' := filter (fun x => mem x srels) (body_rels (body r)) in
  let (p, cx) := xbody rels' srels' [] (body r) in
  mk_xrule r p (map (cexp cx) (head_args r)) (option_map (cexp cx) (ragg r)).

Definition xheads (xr : xrule) (sl : list (list value)) : db :=
  match xr_agg xr with
  | None =>
      flat_map (fun sv => match ceval_list sv (xr_args xr) with
                          | Some vs => [(head (xr_rule xr), vs)]
                          | None => []
                          end) sl
  | Some ce =>
      apply_agg_ps (head (xr_rule xr))
        (flat_map (fun sv => match ceval_list sv (xr_args xr), ceval sv ce with
                             | Some k, Some v => [(k, v)]
                             | _, _ => []
                             end) sl)
  end.

(** [Rules.fast_out], compiled. *)
Definition xout (ix : index) (src : db) (xr : xrule) : db :=
  match copy_of (xr_rule xr) with
  | Some (x, n) => copy_out_ix ix src x n
  | None => xheads xr (xexec ix src (xr_plan xr) [])
  end.

Lemma sols_c_ix : forall rels ix d r,
  sols_c rels ix d r = eval_body_ix (filter (fun x => mem x rels) (ix_rels [] (body r)))
                                    (filter (fun x => mem x (ix_srels ix)) (body_rels (body r))) ix d (body r) [].
Proof.
  intros rels ix d r. unfold sols_c.
  destruct (filter (fun x => mem x rels) (ix_rels [] (body r))); [| reflexivity].
  destruct (filter (fun x => mem x (ix_srels ix)) (body_rels (body r))); [| reflexivity].
  symmetry. apply eval_body_ix_nil.
Qed.

Lemma xout_eq : forall rels ix src r, xout ix src (xcompile rels (ix_srels ix) r) = fast_out rels ix src r.
Proof.
  intros rels ix src r. unfold xcompile, fast_out. rewrite sols_c_ix.
  set (rels' := filter (fun x => mem x rels) (ix_rels [] (body r))).
  set (srels' := filter (fun x => mem x (ix_srels ix)) (body_rels (body r))).
  destruct (xbody_correct (body r) rels' srels' ix src [] [] eq_refl) as [E F]. cbn [combine] in E.
  destruct (xbody rels' srels' [] (body r)) as [p cx] eqn:Hb. cbn [fst snd] in E, F.
  unfold xout, xheads. cbn [xr_rule xr_plan xr_args xr_agg].
  destruct (copy_of r) as [[x n]|]; [reflexivity |].
  rewrite E. rewrite Forall_forall in F. unfold rule_of. destruct (ragg r) as [e|]; cbn [option_map].
  - f_equal. unfold pairs_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct, cexp_correct by (apply F, Hin). reflexivity.
  - unfold plain_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct by (apply F, Hin). reflexivity.
Qed.

(** The relations a plan may read from the fact list. *)
Definition xfall (p : list xstep) : list rel :=
  flat_map (fun st => match st with XScan r _ false _ | XNot r _ false _ => [r] | _ => [] end) p.

Lemma xexec_app : forall ix (dl frz : db) p sv, (forall f r, In f frz -> In r (xfall p) -> fst f <> r) ->
  xexec ix (dl ++ frz) p sv = xexec ix dl p sv.
Proof.
  intros ix dl frz. induction p as [|st p IH]; intros sv H; [reflexivity |].
  assert (H' : forall f r, In f frz -> In r (xfall p) -> fst f <> r).
  { intros f r Hf Hr. apply (H f r Hf). cbn [xfall flat_map]. apply in_app_iff. right. exact Hr. }
  destruct st as [r k sr os | r k sr os | e | e | e]; cbn [xexec].
  - unfold xcands. rewrite ?first2K_eq. destruct (kval sv k).
    + apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (exec_cols os sv (snd f)); [apply IH, H' | reflexivity].
    + destruct sr.
      * apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
        destruct (exec_cols os sv (snd f)); [apply IH, H' | reflexivity].
      * rewrite flat_map_app.
        rewrite (flat_map_nil_in _ frz).
        -- rewrite app_nil_r. apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
           destruct (exec_cols os sv (snd f)); [apply IH, H' | reflexivity].
        -- intros f Hf. match goal with |- (if ?c then _ else _) = _ => destruct c eqn:E end; [| reflexivity].
           exfalso. apply (H f r Hf); [cbn; left; reflexivity | apply String.eqb_eq, E].
  - unfold xcands. rewrite ?first2K_eq. destruct (kval sv k).
    + destruct (existsb _ _); [reflexivity | apply IH, H'].
    + destruct sr.
      * destruct (existsb _ _); [reflexivity | apply IH, H'].
      * rewrite existsb_app.
        match goal with |- context [existsb ?g frz] =>
          assert (Hf : existsb g frz = false); [| rewrite Hf, orb_false_r] end.
        { match goal with |- ?c = false => destruct c eqn:E end; [| reflexivity].
          apply existsb_exists in E as [f [Hf Hm]]. unfold matches_c in Hm. apply andb_true_iff in Hm as [Hm _].
          exfalso. apply (H f r Hf); [cbn; left; reflexivity | apply String.eqb_eq, Hm]. }
        destruct (existsb (matches_c r os sv) dl); [reflexivity | apply IH, H'].
  - destruct (ceval sv e); [apply IH, H' | reflexivity].
  - destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH, H' | reflexivity].
  - destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros x. apply IH, H'.
Qed.
(** A compiled rule reads no frozen relation from the fact list: frozen
    facts appended to its source change nothing ([xout_app]). *)
Definition xlean (rs : list rule) (srels : list rel) (xr : xrule) : bool :=
  match copy_of (xr_rule xr) with
  | Some (x, _) => mem x srels || negb (frozen_rel rs x)
  | None => forallb (fun x => negb (frozen_rel rs x)) (xfall (xr_plan xr))
  end.

Lemma xout_app : forall rs ix xr (dl frz : db), xlean rs (ix_srels ix) xr = true ->
  (forall f, In f frz -> frozen_rel rs (fst f) = true) -> xout ix (dl ++ frz) xr = xout ix dl xr.
Proof.
  intros rs ix xr dl frz H Hf. unfold xout, xlean in *. destruct (copy_of (xr_rule xr)) as [[x n]|].
  - unfold copy_out_ix. destruct (mem x (ix_srels ix)) eqn:Em; [reflexivity |]. cbn [orb] in H.
    unfold copy_out. rewrite !filter_rel_eq, filter_app.
    cbv beta. match goal with |- _ ++ filter ?g frz = _ => assert (Hn : filter g frz = []) end.
    { clear Em. induction frz as [|f frz IHf]; [reflexivity |]. cbn [filter]. cbv beta.
      rewrite IHf by (intros g Hg; apply Hf; right; exact Hg).
      match goal with |- (if ?c && _ then _ else _) = _ => destruct c eqn:E end; cbn [andb]; [| reflexivity]. apply String.eqb_eq in E.
      specialize (Hf f (or_introl eq_refl)). subst x. destruct f as [y vs]. cbn in Hf, H. rewrite Hf in H. discriminate. }
    match goal with |- ?a ++ ?b = _ => replace b with (@nil (rel * list value)) by (symmetry; exact Hn) end. apply app_nil_r.
  - rewrite xexec_app; [reflexivity |]. intros f r Hin Hr E. specialize (Hf f Hin).
    rewrite forallb_forall in H. specialize (H r Hr). subst r. destruct f as [y vs]. cbn in Hf, H. rewrite Hf in H. discriminate.
Qed.

(** A rule compiled for a saturation, with its round decisions. *)
Record srule : Type := mk_srule {
  sr_x : xrule;
  sr_frozen : bool;                (* [body_frozen]: skipped after round one *)
  sr_linear : bool;                (* [linear]: reads the last round's new facts *)
  sr_lean : bool                   (* [xlean]: its source leaves out frozen facts *)
}.

Definition scompile (rs : list rule) (rels srels : list rel) (r : rule) : srule :=
  let xr := xcompile rels srels r in mk_srule xr (body_frozen rs r) (linear rs r) (xlean rs srels xr).

(** [Rules.contrib] with the stratum's facts in two parts, [own] and [frz]. *)
Definition contrib_x (ix : index) (frz : db) (delta : option db) (own : db) (s : srule) : option db :=
  let src := if sr_lean s then own else own ++ frz in
  match delta with
  | None => Some (xout ix src (sr_x s))
  | Some dl =>
      if sr_frozen s then None
      else Some (xout ix (if sr_linear s then (if sr_lean s then dl else dl ++ frz) else src) (sr_x s))
  end.

Definition sn_stepx (c : srule -> option db) (st : db * bool * db) (s : srule) : db * bool * db :=
  match c s with
  | None => st
  | Some x =>
      let '(l, ch, nd) := st in
      let out := norm x in
      let (l', ch') := merge out l in (l', orb ch ch', fresh out l ++ nd)
  end.

Fixpoint sat_split_x (fuel : nat) (ix : index) (srs : list srule) (frz : db) (delta : option db) (own : db)
    : option db :=
  match fuel with
  | O => None
  | S n =>
      let '(own', ch, nd) := fold_left (sn_stepx (contrib_x ix frz delta own)) srs (own, false, []) in
      if ch then sat_split_x n ix srs frz (Some nd) own' else Some (fst (merge own frz))
  end.

Definition saturate_x (fuel : nat) (rs : list rule) (d : db) : option db :=
  let rels := stratum_ix_rels rs in
  let ix := build_index rels (stratum_rd_rels rs) d in
  if reads_own rs then
    if sorted_b d then
      sat_split_x fuel ix (map (scompile rs rels (ix_srels ix)) rs)
                  (filter_rel (frozen_rel rs) (fun _ => true) d) None
                  (filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d)
    else saturate_ref fuel rs d
  else sat_loop fuel rels ix rs [] None d.

Lemma fold_sn : forall c c' (g : rule -> srule) (l : list rule) st, (forall r, In r l -> c (g r) = c' r) ->
  fold_left (sn_stepx c) (map g l) st = fold_left (sn_step c') l st.
Proof.
  intros c c' g. induction l as [|a l IH]; intros st H; [reflexivity |]. cbn [map fold_left].
  replace (sn_stepx c st (g a)) with (sn_step c' st a)
    by (unfold sn_stepx, sn_step; rewrite H by (left; reflexivity); reflexivity).
  apply IH. intros r Hr. apply H. right. exact Hr.
Qed.

Lemma contrib_x_eq : forall rs rels ix frz delta own r, (forall f, In f frz -> frozen_rel rs (fst f) = true) ->
  contrib_x ix frz delta own (scompile rs rels (ix_srels ix) r) = contrib rels ix rs frz delta (own ++ frz) r.
Proof.
  intros rs rels ix frz delta own r Hf. unfold contrib_x, contrib, scompile. cbv zeta. cbn [sr_x sr_frozen sr_linear sr_lean].
  assert (Hs : forall dl, xout ix (if xlean rs (ix_srels ix) (xcompile rels (ix_srels ix) r) then dl else dl ++ frz)
                               (xcompile rels (ix_srels ix) r) = fast_out rels ix (dl ++ frz) r).
  { intros dl. rewrite <- xout_eq. destruct (xlean rs (ix_srels ix) (xcompile rels (ix_srels ix) r)) eqn:E; [| reflexivity].
    symmetry. apply (xout_app rs); assumption. }
  destruct delta as [dl|]; [| f_equal; apply Hs].
  destruct (body_frozen rs r); [reflexivity |]. f_equal. destruct (linear rs r); apply Hs.
Qed.

Lemma sat_split_x_eq : forall fuel rs rels ix frz delta own, (forall f, In f frz -> frozen_rel rs (fst f) = true) ->
  sat_split_x fuel ix (map (scompile rs rels (ix_srels ix)) rs) frz delta own = sat_split fuel rels ix rs frz delta own.
Proof.
  induction fuel as [|fuel IH]; intros rs rels ix frz delta own Hf; [reflexivity |]. cbn [sat_split_x sat_split].
  rewrite (fold_sn (contrib_x ix frz delta own) (contrib rels ix rs frz delta (own ++ frz)) (scompile rs rels (ix_srels ix)))
    by (intros r _; apply contrib_x_eq, Hf).
  destruct (fold_left _ rs _) as [[own' ch] nd]. destruct ch; [apply IH, Hf | reflexivity].
Qed.

Theorem saturate_x_eq : forall fuel rs d, saturate_x fuel rs d = saturate fuel rs d.
Proof.
  intros fuel rs d. unfold saturate_x, saturate. cbv zeta. destruct (reads_own rs); [| reflexivity].
  destruct (sorted_b d); [| reflexivity]. apply sat_split_x_eq. intros f Hf.
  rewrite filter_rel_eq1 in Hf. apply filter_In in Hf. apply Hf.
Qed.

(** ** Strata and incremental ticks with plans *)

(** A stratum with its rules compiled. Recursive strata saturate through [saturate_x]. *)
Definition stratum_mp (fuel : nat) (sp : splan) (prs : list prule) (m : rmap) : option rmap :=
  if sp_own sp then
    match saturate_x fuel (sp_rules sp) (norm (flat_map (rfacts m) (sp_all sp))) with
    | Some ds => Some (rm_add (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) ds) m)
    | None => None
    end
  else
    match fuel with
    | O => None
    | S _ => let m1 := sp_index sp m in Some (rm_add (flat_map (plan_out m1) prs) m1)
    end.

Lemma stratum_mp_eq : forall fuel sp m,
  stratum_mp fuel sp (map compile_rule (sp_rules sp)) m = stratum_m fuel sp m.
Proof.
  intros fuel sp m. unfold stratum_mp, stratum_m. destruct (sp_own sp); [rewrite saturate_x_eq; reflexivity |].
  destruct fuel; [reflexivity |]. rewrite flat_map_map.
  rewrite (flat_map_ext (fun r => plan_out _ (compile_rule r)) (flat_out _)) by (intros r; apply plan_out_eq).
  reflexivity.
Qed.

Fixpoint run_strata_cp (fuel : nat) (sps : list (splan * list prule)) (dirty : option rset) (m : rmap)
    : option rmap :=
  match sps with
  | [] => Some m
  | (sp, prs) :: sps' =>
      if dirty_in dirty (sp_reads sp) then
        match stratum_mp fuel sp prs (rm_clear (sp_heads sp) m) with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_cp fuel sps' (option_map (rs_add_all ch) dirty) m1
        | None => None
        end
      else run_strata_cp fuel sps' dirty m
  end.

Definition plans_of (sps : list splan) : list (splan * list prule) :=
  map (fun sp => (sp, map compile_rule (sp_rules sp))) sps.

Lemma run_strata_cp_eq : forall fuel sps dirty m,
  run_strata_cp fuel (plans_of sps) dirty m = run_strata_c fuel sps dirty m.
Proof.
  intros fuel sps. induction sps as [|sp sps IH]; intros dirty m; [reflexivity |].
  cbn [plans_of map run_strata_cp run_strata_c]. fold (plans_of sps).
  destruct (dirty_in dirty (sp_reads sp)); [| apply IH].
  rewrite stratum_mp_eq. destruct (stratum_m fuel sp (rm_clear (sp_heads sp) m)); [apply IH | reflexivity].
Qed.

(** *** Readers of each relation

    For each relation, the positions of the strata whose bodies read it
    (most recent first). Computed once with the compiled plan, so that a
    tick finds the strata a change makes dirty by these positions, compared
    as machine integers, instead of testing every stratum's reads against
    the changed relations by name ([IvmTick.run_strata_ivm_r]). *)

Module NatOT <: Orders.OrderedType.
  Definition t := nat.
  Definition eq := @Logic.eq nat.
  #[global] Instance eq_equiv : Equivalence eq := eq_equivalence.
  Definition lt := Peano.lt.
  #[global] Instance lt_strorder : StrictOrder lt.
  Proof. split; [intros x H; unfold lt in H; lia | intros x y z H1 H2; unfold lt in *; lia]. Qed.
  #[global] Instance lt_compat : Morphisms.Proper (Morphisms.respectful eq (Morphisms.respectful eq iff)) lt.
  Proof. intros x x' Hx y y' Hy. unfold eq in *. subst. reflexivity. Qed.
  (* Through [Nat.ltb] (extracted with [Int.succ], so OCaml types it [int]
     and compares natively; [Nat.compare]'s realization is polymorphic and
     would go through OCaml's generic comparison). *)
  Definition compare (x y : nat) : comparison :=
    if PeanoNat.Nat.ltb x y then Lt else if PeanoNat.Nat.ltb y x then Gt else Eq.
  Lemma compare_spec : forall x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros x y. unfold compare, eq, lt.
    destruct (PeanoNat.Nat.ltb x y) eqn:E1; [apply PeanoNat.Nat.ltb_lt in E1; constructor; exact E1 |].
    destruct (PeanoNat.Nat.ltb y x) eqn:E2; [apply PeanoNat.Nat.ltb_lt in E2; constructor; exact E2 |].
    apply PeanoNat.Nat.ltb_ge in E1, E2. constructor. lia.
  Qed.
  Definition eq_dec := PeanoNat.Nat.eq_dec.
End NatOT.

Module NatSet := MSetRBT.Make NatOT.

Definition rdmap : Type := RMap.t (list nat).

Definition rd_get (rd : rdmap) (x : rel) : list nat :=
  match RMap.find (VStr x) rd with Some l => l | None => [] end.

Definition rd_add1 (i : nat) (rd : rdmap) (x : rel) : rdmap := RMap.add (VStr x) (i :: rd_get rd x) rd.

Fixpoint readers_go (i : nat) (sps : list (splan * list prule)) (rd : rdmap) : rdmap :=
  match sps with
  | [] => rd
  | (sp, _) :: sps' => readers_go (S i) sps' (fold_left (rd_add1 i) (sp_reads sp) rd)
  end.

Definition readers_of (sps : list (splan * list prule)) : rdmap := readers_go 0 sps (RMap.empty (list nat)).

Lemma rd_get_add1 : forall i rd x y j, In j (rd_get (rd_add1 i rd x) y) <-> In j (rd_get rd y) \/ (j = i /\ x = y).
Proof.
  intros i rd x y j. unfold rd_get, rd_add1. destruct (string_dec x y) as [E | E].
  - subst y. rewrite RMapF.add_eq_o by reflexivity. cbn [In]. fold (rd_get rd x). intuition.
  - rewrite RMapF.add_neq_o by (intros C; apply E; injection C; auto). intuition.
Qed.

Lemma rd_get_fold : forall i l rd y j, In j (rd_get (fold_left (rd_add1 i) l rd) y) <-> In j (rd_get rd y) \/ (j = i /\ In y l).
Proof.
  intros i l. induction l as [|x l IH]; intros rd y j; cbn [fold_left In]; [tauto |].
  rewrite IH, rd_get_add1. intuition.
Qed.

Lemma readers_go_spec : forall sps i rd x j,
  In j (rd_get (readers_go i sps rd) x) <->
  In j (rd_get rd x) \/ exists k e, j = i + k /\ nth_error sps k = Some e /\ In x (sp_reads (fst e)).
Proof.
  induction sps as [|[sp prs] sps IH]; intros i rd x j; cbn [readers_go].
  - split; [tauto |]. intros [H | [k [e [_ [H _]]]]]; [exact H | destruct k; discriminate].
  - rewrite IH, rd_get_fold. split.
    + intros [[H | [-> H]] | [k [e [-> [Hk Hx]]]]]; [tauto | |].
      * right. exists 0, (sp, prs). split; [lia | auto].
      * right. exists (S k), e. split; [lia | auto].
    + intros [H | [k [e [-> [Hk Hx]]]]]; [tauto |]. destruct k as [|k].
      * injection Hk as <-. left. right. split; [lia | auto].
      * right. exists k, e. split; [lia | auto].
Qed.

Theorem readers_of_spec : forall sps x j,
  In j (rd_get (readers_of sps) x) <-> exists e, nth_error sps j = Some e /\ In x (sp_reads (fst e)).
Proof.
  intros sps x j. unfold readers_of. rewrite readers_go_spec. unfold rd_get at 1.
  rewrite RMapF.empty_o. cbn [In]. split.
  - intros [[] | [k [e [-> H]]]]. exists e. exact H.
  - intros [e H]. right. exists j, e. auto.
Qed.

(** *** The next step, compiled

    [Incr.rel_delta] evaluates a relation's generator and candidate rules
    with [flat_out] and its keep rules with [keep_holds], which work out the
    rules' static parts ([copy_of], [ix_rels], [body_rels]) again on every
    call, for keep rules once per fact. Here they are worked out once, with
    the plan: generator and candidate rules compiled ([plan_out_eq]), keep
    rules with their relation lists. [rel_delta_c_eq]: the same delta. *)

Definition keep_holds_x (ixr br : list rel) (m : rmap) (f : fact) (k : list string * list literal) : bool :=
  match match_pats [] (map PVar (fst k)) (snd f) with
  | Some E => nonempty (eval_body_ix ixr br (mk_index m []) [] (snd k) E)
  | None => false
  end.

Record cnplan : Type := mk_cnplan {
  cn_np : nplan;
  cn_gens : list prule;                                    (* [np_gens], compiled *)
  cn_cands : list prule;                                   (* [KAnti]'s rules, compiled *)
  cn_keeps : list (list rel * list rel * (list string * list literal))
}.

Definition cnplan_of (np : nplan) : cnplan :=
  mk_cnplan np (map compile_rule (np_gens np))
    (match np_mode np with KAnti cs => map compile_rule cs | _ => [] end)
    (map (fun k => (ix_rels (fst k) (snd k), body_rels (snd k), k)) (np_keeps np)).

Definition rel_delta_c (m : rmap) (cn : cnplan) : db * db :=
  let np := cn_np cn in
  let gen := norm (flat_map (plan_out m) (cn_gens cn)) in
  let added := filter (fun f => negb (in_rmap m f)) gen in
  let lost := fun f => negb (existsb (fun x => keep_holds_x (fst (fst x)) (snd (fst x)) m f (snd x)) (cn_keeps cn)) in
  let removed := match np_mode np with
    | KAll => []
    | KAnti _ => fresh (filter lost (norm (flat_map (plan_out m) (cn_cands cn)))) gen
    | KScan => fresh (filter lost (norm (rfacts m (np_rel np)))) gen
    end in
  (added, removed).

Lemma flat_map_plan_out : forall m rs, flat_map (plan_out m) (map compile_rule rs) = flat_map (flat_out m) rs.
Proof.
  intros m rs. induction rs as [|r rs IH]; [reflexivity |]. cbn [map flat_map]. rewrite IH, plan_out_eq. reflexivity.
Qed.

Theorem rel_delta_c_eq : forall m np, rel_delta_c m (cnplan_of np) = rel_delta m np.
Proof.
  intros m np. unfold rel_delta_c, rel_delta, cnplan_of. cbn [cn_np cn_gens cn_cands cn_keeps].
  rewrite flat_map_plan_out.
  assert (Hl : forall f, existsb (fun x => keep_holds_x (fst (fst x)) (snd (fst x)) m f (snd x))
                           (map (fun k => (ix_rels (fst k) (snd k), body_rels (snd k), k)) (np_keeps np)) =
                         existsb (keep_holds m f) (np_keeps np)).
  { intros f. induction (np_keeps np) as [|k ks IH]; [reflexivity |]. cbn [map existsb]. rewrite IH. reflexivity. }
  destruct (np_mode np) as [| cs |]; [reflexivity | | ].
  - rewrite flat_map_plan_out. f_equal. f_equal. apply filter_ext. intros f. rewrite Hl. reflexivity.
  - f_equal. f_equal. apply filter_ext. intros f. rewrite Hl. reflexivity.
Qed.

Definition next_one_c (m : rmap) (st : rmap * db * db * list rel) (cn : cnplan) : rmap * db * db * list rel :=
  let '(acc, ad, rm, ch) := st in
  let (a, r) := rel_delta_c m cn in
  if nonempty a || nonempty r then
    (rm_set acc (np_rel (cn_np cn)) (fst (merge a (fresh (norm (rfacts m (np_rel (cn_np cn)))) r))),
     a ++ ad, r ++ rm, np_rel (cn_np cn) :: ch)
  else (acc, ad, rm, ch).

Lemma next_one_c_eq : forall m st np, next_one_c m st (cnplan_of np) = next_one m st np.
Proof. intros m [[[acc ad] rm] ch] np. unfold next_one_c, next_one. rewrite rel_delta_c_eq. reflexivity. Qed.

(** A program's incremental plan with its strata compiled. *)
Record cplan : Type := mk_cplan {
  cp_ip : iplan;
  cp_strata : list (splan * list prule);
  cp_rd : rdmap;                   (* [readers_of cp_strata] *)
  cp_next : list cnplan;           (* [map cnplan_of (ip_next cp_ip)] *)
  cp_hset : rset                   (* [rs_of (ip_hs cp_ip ++ ip_nh cp_ip)] *)
}.

Definition cplan_of (p : prog) : cplan :=
  let ip := iplan_of p in
  let sps := plans_of (ip_strata ip) in
  mk_cplan ip sps (readers_of sps) (map cnplan_of (ip_next ip)) (rs_of (ip_hs ip ++ ip_nh ip)).

(** [Incr.itick_ok], with the relations rules define as a set
    ([itick_ok_c_eq]) instead of two lists searched by name. *)
Definition itick_ok_c (cp : cplan) (ps : pstate) (inputs : db) : bool :=
  ip_ok (cp_ip cp) && negb (existsb (fun r => rs_mem r (cp_hset cp)) (fact_rels inputs))
  && match ps_dirty ps with
     | None => negb (existsb (fun r => nonempty (rfacts (ps_map ps) r)) (ip_hs (cp_ip cp)))
     | Some _ => true
     end.

Lemma itick_ok_c_eq : forall p ps inputs, itick_ok_c (cplan_of p) ps inputs = itick_ok (iplan_of p) ps inputs.
Proof.
  intros p ps inputs. unfold itick_ok_c, itick_ok, cplan_of. cbn [cp_ip cp_hset].
  f_equal. f_equal. f_equal. apply existsb_ext. intros r.
  apply Bool.eq_iff_eq_true. rewrite rs_mem_spec, rs_of_In, in_app_iff, Bool.orb_true_iff, !mem_iff. reflexivity.
Qed.

(** [Incr.itick_go], with the strata evaluated through plans. *)
Definition citick_go (cp : cplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  match run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps))
                      (rm_add inputs (ps_map ps)) with
  | Some mf =>
      let m1 := rm_index (ip_nix pl) mf in
      let '(m2, ad, rm, ch) := next_step m1 (ip_next pl) m1 in
      Some (mk_pst (rm_clear (junk ++ irs) m2) (Some (junk ++ ch ++ irs)), norm ad,
            norm (flat_map (rfacts (ps_map ps)) junk ++ rm), norm (flat_map (rfacts mf) (ip_outs pl)))
  | None => None
  end.

Definition citick (cp : cplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  if itick_ok (cp_ip cp) ps inputs then citick_go cp fuel ps inputs else itick_full (cp_ip cp) fuel ps inputs.

(** Any plan whose strata are its incremental plan's, compiled. *)
Theorem citick_eq_gen : forall cp fuel ps inputs, cp_strata cp = plans_of (ip_strata (cp_ip cp)) ->
  citick cp fuel ps inputs = itick (cp_ip cp) fuel ps inputs.
Proof.
  intros cp fuel ps inputs H. unfold citick, itick, citick_go, itick_go. rewrite H.
  rewrite run_strata_cp_eq. reflexivity.
Qed.

Theorem citick_eq : forall p fuel ps inputs,
  citick (cplan_of p) fuel ps inputs = itick (iplan_of p) fuel ps inputs.
Proof. intros p fuel ps inputs. apply citick_eq_gen. reflexivity. Qed.

(** So an incremental tick through plans computes [tick]. *)
Corollary citick_spec : forall fuel p ps s inputs,
  wf_prog p = true -> db_ok (decls p) s -> pst_ok fuel p ps s ->
  match citick (cplan_of p) fuel ps inputs with
  | Some (ps', adds, dels, outs) =>
      exists s', tick fuel p s inputs = Some (s', outs) /\ pst_ok fuel p ps' s' /\
                 adds = fresh s' s /\ dels = fresh s s'
  | None => tick fuel p s inputs = None
  end.
Proof. intros fuel p ps s inputs Hwf Hdb Hok. rewrite citick_eq. apply itick_spec; assumption. Qed.

(** ** Plans over any sound candidate source

    The plans above take the evaluator's access path for every atom, which
    makes them equal to it list for list. A plan may instead look an atom up
    by any of its columns whose value is known before the atom is matched
    (constants, and variables bound earlier): [avail] lists them, a
    selection [sel] picks some, and a candidate [source] returns facts of the
    relation agreeing on the picked columns. Any source that returns only
    facts of the database ([source_ok], first half) and every fact agreeing
    on the given columns (second half) gives the same solutions as the
    reference [eval_body], as a set ([gbody_iff]), and so the same rule
    outputs ([gplan_out_iff]). Composite-key indexes, or any other access
    path, then only need [source_ok]. *)

(** Key columns of an atom: a column and where its value comes from. *)
Definition keys := list (nat * kref).

Inductive gstep : Type :=
| GScan (r : rel) (ks : keys) (os : list colop)
| GNot (r : rel) (ks : keys) (os : list colop)
| GLet (e : cexpr)
| GIf (e : cexpr)
| GIn (e : cexpr).

Definition gplan := list gstep.

(** Facts of relation [r] agreeing with the given (column, value) pairs. *)
Definition source := rel -> list (nat * value) -> list fact.

Definition col_ok (vs : list value) (kv : nat * value) : Prop := nth_error vs (fst kv) = Some (snd kv).

Definition source_ok (get : source) (d : db) : Prop :=
  forall r kvs f,
    (In f (get r kvs) -> In f d /\ fst f = r) /\
    (In f d -> fst f = r -> Forall (col_ok (snd f)) kvs -> In f (get r kvs)).

Fixpoint kvals (sv : list value) (ks : keys) : option (list (nat * value)) :=
  match ks with
  | [] => Some []
  | (i, k) :: ks' =>
      match kval sv k, kvals sv ks' with
      | Some v, Some kvs => Some ((i, v) :: kvs)
      | _, _ => None
      end
  end.

Definition gcands (get : source) (sv : list value) (r : rel) (ks : keys) : list fact :=
  match kvals sv ks with Some kvs => get r kvs | None => get r [] end.

Fixpoint gexec (get : source) (p : gplan) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | GScan r ks os :: p' =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' => gexec get p' sv'
          | None => []
          end
        else []) (gcands get sv r ks)
  | GNot r ks os :: p' =>
      if existsb (matches_c r os sv) (gcands get sv r ks) then [] else gexec get p' sv
  | GLet e :: p' =>
      match ceval sv e with
      | Some v => gexec get p' (v :: sv)
      | None => []
      end
  | GIf e :: p' =>
      match ceval sv e with
      | Some (VBool true) => gexec get p' sv
      | _ => []
      end
  | GIn e :: p' =>
      match ceval sv e with
      | Some l => flat_map (fun v => gexec get p' (v :: sv)) (elems l)
      | None => []
      end
  end.

(** The columns of an atom (from column [i] on) whose value is known
    before it is matched. *)
Fixpoint avail (cx : list string) (i : nat) (ps : list pat) : keys :=
  match ps with
  | [] => []
  | PConst c :: ps' => (i, KConst c) :: avail cx (S i) ps'
  | PVar x :: ps' =>
      match slot_of cx x with
      | Some j => (i, KSlot j) :: avail cx (S i) ps'
      | None => avail cx (S i) ps'
      end
  | PWild :: ps' => avail cx (S i) ps'
  end.

Fixpoint gbody (sel : rel -> keys -> keys) (cx : list string) (ls : list literal) : gplan * list string :=
  match ls with
  | [] => ([], cx)
  | LPos r ps :: ls' =>
      let (os, cx1) := ccols cx ps in
      let (p, cx2) := gbody sel cx1 ls' in (GScan r (sel r (avail cx 0 ps)) os :: p, cx2)
  | LNeg r ps :: ls' =>
      let (p, cx2) := gbody sel cx ls' in (GNot r (sel r (avail cx 0 ps)) (fst (ccols cx ps)) :: p, cx2)
  | LBind x e :: ls' =>
      let (p, cx2) := gbody sel (x :: cx) ls' in (GLet (cexp cx e) :: p, cx2)
  | LGuard e :: ls' =>
      let (p, cx2) := gbody sel cx ls' in (GIf (cexp cx e) :: p, cx2)
  | LIn x e :: ls' =>
      let (p, cx2) := gbody sel (x :: cx) ls' in (GIn (cexp cx e) :: p, cx2)
  end.

Lemma slot_some : forall cx (sv : list value) x j, length sv = length cx -> slot_of cx x = Some j ->
  exists v, nth_error sv j = Some v.
Proof.
  intros cx sv x j H Hj. destruct (nth_error sv j) as [v|] eqn:E; [eauto |].
  apply nth_error_None in E. pose proof (slot_of_lt cx x j Hj). lia.
Qed.

(** A fact an atom matches agrees with every available column. *)
Lemma avail_ok : forall ps cx sv, length sv = length cx ->
  forall E vs E' i (pre : list value), length pre = i ->
  (forall y j, slot_of cx y = Some j -> lookup E y = nth_error sv j) ->
  match_pats E ps vs = Some E' ->
  forall n k, In (n, k) (avail cx i ps) -> exists v, kval sv k = Some v /\ nth_error (pre ++ vs) n = Some v.
Proof.
  induction ps as [|p ps IH]; intros cx sv H E vs E' i pre Hi HE Hm n k Hin; [contradiction |].
  destruct vs as [|v vs]; [destruct p; discriminate |].
  assert (Hpre : nth_error (pre ++ v :: vs) i = Some v).
  { rewrite nth_error_app2 by lia. replace (i - length pre) with 0 by lia. reflexivity. }
  assert (Hnext : forall E1, (forall y j, slot_of cx y = Some j -> lookup E1 y = nth_error sv j) ->
                  match_pats E1 ps vs = Some E' -> In (n, k) (avail cx (S i) ps) ->
                  exists w, kval sv k = Some w /\ nth_error (pre ++ v :: vs) n = Some w).
  { intros E1 HE1 Hm1 Hin1.
    destruct (IH cx sv H E1 vs E' (S i) (pre ++ [v])) with (n := n) (k := k) as [w [Hw Hn]];
      try assumption.
    - rewrite length_app. cbn. lia.
    - exists w. split; [exact Hw |]. rewrite <- app_assoc in Hn. exact Hn. }
  destruct p as [x | | c]; cbn [match_pats avail] in Hm, Hin.
  - destruct (slot_of cx x) as [j|] eqn:Hj.
    + rewrite (HE x j Hj) in Hm. destruct (slot_some cx sv x j H Hj) as [w Hw]. rewrite Hw in Hm.
      destruct (value_eqb w v) eqn:Hwv; [| discriminate]. apply value_eqb_eq in Hwv. subst w.
      destruct Hin as [Hin | Hin].
      * injection Hin as <- <-. exists v. split; [exact Hw | exact Hpre].
      * exact (Hnext E HE Hm Hin).
    + destruct (lookup E x) as [w|] eqn:Ex.
      * destruct (value_eqb w v); [| discriminate]. exact (Hnext E HE Hm Hin).
      * apply (Hnext ((x, v) :: E)); [| exact Hm | exact Hin].
        intros y j Hy. cbn. destruct (String.eqb y x) eqn:Eyx.
        -- apply String.eqb_eq in Eyx. subst y. congruence.
        -- apply HE, Hy.
  - exact (Hnext E HE Hm Hin).
  - destruct (value_eqb c v) eqn:Hcv; [| discriminate]. apply value_eqb_eq in Hcv. subst c.
    destruct Hin as [Hin | Hin].
    + injection Hin as <- <-. exists v. split; [reflexivity | exact Hpre].
    + exact (Hnext E HE Hm Hin).
Qed.

Lemma kvals_ok : forall sv vs ks,
  (forall n k, In (n, k) ks -> exists v, kval sv k = Some v /\ nth_error vs n = Some v) ->
  exists kvs, kvals sv ks = Some kvs /\ Forall (col_ok vs) kvs.
Proof.
  intros sv vs. induction ks as [|[n k] ks IH]; intros H; [exists []; split; [reflexivity | constructor] |].
  destruct (H n k (or_introl eq_refl)) as [v [Hk Hn]].
  destruct IH as [kvs [Hks F]]; [intros n' k' Hin; apply H; right; exact Hin |].
  exists ((n, v) :: kvs). cbn. rewrite Hk, Hks. split; [reflexivity |]. constructor; [exact Hn | exact F].
Qed.

(** A fact of the database an atom matches is among its candidates. *)
Lemma gcands_complete : forall get d sel cx sv r ps f E',
  source_ok get d -> (forall r ks, incl (sel r ks) ks) -> length sv = length cx ->
  In f d -> fst f = r -> match_pats (combine cx sv) ps (snd f) = Some E' ->
  In f (gcands get sv r (sel r (avail cx 0 ps))).
Proof.
  intros get d sel cx sv r ps f E' Hg Hsel H Hf Hr Hm.
  destruct (kvals_ok sv (snd f) (sel r (avail cx 0 ps))) as [kvs [Hk F]].
  { intros n k Hin. apply Hsel in Hin.
    refine (avail_ok ps cx sv H (combine cx sv) (snd f) E' 0 [] eq_refl _ Hm n k Hin).
    intros y j Hy. rewrite lookup_combine by exact H. rewrite Hy. reflexivity. }
  unfold gcands. rewrite Hk. apply (proj2 (Hg r kvs f)); assumption.
Qed.

Lemma gcands_sound : forall get d sv r ks f, source_ok get d ->
  In f (gcands get sv r ks) -> In f d /\ fst f = r.
Proof.
  intros get d sv r ks f Hg Hin. unfold gcands in Hin.
  destruct (kvals sv ks) as [kvs|]; [exact (proj1 (Hg r kvs f) Hin) | exact (proj1 (Hg r [] f) Hin)].
Qed.

(** Over any sound and complete source, a plan computes the reference
    solutions [eval_body], as a set. *)
Theorem gbody_iff : forall ls sel get d cx sv,
  source_ok get d -> (forall r ks, incl (sel r ks) ks) -> length sv = length cx ->
  (forall E', In E' (eval_body d ls (combine cx sv)) <->
              exists sv', In sv' (gexec get (fst (gbody sel cx ls)) sv) /\ E' = combine (snd (gbody sel cx ls)) sv') /\
  Forall (fun sv' => length sv' = length (snd (gbody sel cx ls))) (gexec get (fst (gbody sel cx ls)) sv).
Proof.
  induction ls as [|l ls IH]; intros sel get d cx sv Hg Hsel H.
  - cbn. split; [| constructor; [exact H | constructor]].
    intros E'. split; [intros [<- | []]; exists sv; auto | intros [sv' [[<- | []] ->]]; left; reflexivity].
  - destruct l as [r ps | r ps | x e | e | x e].
    + cbn [gbody eval_body].
      destruct (ccols cx ps) as [os cx1] eqn:Hc.
      destruct (gbody sel cx1 ls) as [p cx2] eqn:Hb. cbn [fst snd gexec].
      assert (Hcc : forall vs, match_pats (combine cx sv) ps vs = option_map (combine cx1) (exec_cols os sv vs) /\
                               (forall sv', exec_cols os sv vs = Some sv' -> length sv' = length cx1)).
      { intros vs. pose proof (ccols_correct ps cx sv vs H) as C. rewrite Hc in C. exact C. }
      split.
      * intros E'. rewrite in_flat_map. split.
        -- intros [f [Hf Hin]]. destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
           apply String.eqb_eq in Hr.
           destruct (match_pats (combine cx sv) ps (snd f)) as [E1|] eqn:Hm; [| contradiction].
           pose proof (gcands_complete get d sel cx sv r ps f E1 Hg Hsel H Hf Hr Hm) as Hgc.
           destruct (Hcc (snd f)) as [Hm' Hl]. rewrite Hm in Hm'.
           destruct (exec_cols os sv (snd f)) as [sv1|] eqn:He; [| discriminate].
           injection Hm' as ->.
           destruct (IH sel get d cx1 sv1 Hg Hsel (Hl sv1 eq_refl)) as [I _]. rewrite Hb in I. cbn [fst snd] in I.
           apply I in Hin as [sv' [Hin ->]]. exists sv'. split; [| reflexivity].
           apply in_flat_map. exists f. split; [exact Hgc |]. rewrite (proj2 (String.eqb_eq _ _) Hr), He. exact Hin.
        -- intros [sv' [Hin ->]]. apply in_flat_map in Hin as [f [Hf Hin]].
           destruct (String.eqb (fst f) r) eqn:Hr; [| contradiction].
           destruct (exec_cols os sv (snd f)) as [sv1|] eqn:He; [| contradiction].
           destruct (gcands_sound get d sv r _ f Hg Hf) as [Hd _].
           exists f. split; [exact Hd |]. rewrite Hr.
           destruct (Hcc (snd f)) as [Hm' Hl]. rewrite He in Hm'. cbn [option_map] in Hm'. rewrite Hm'.
           destruct (IH sel get d cx1 sv1 Hg Hsel (Hl sv1 He)) as [I _]. rewrite Hb in I. cbn [fst snd] in I.
           apply I. exists sv'. split; [exact Hin | reflexivity].
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [f [_ Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        destruct (exec_cols os sv (snd f)) as [sv1|] eqn:He; [| contradiction].
        destruct (Hcc (snd f)) as [_ Hl].
        destruct (IH sel get d cx1 sv1 Hg Hsel (Hl sv1 He)) as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
    + cbn [gbody eval_body].
      destruct (gbody sel cx ls) as [p cx2] eqn:Hb. cbn [fst snd gexec].
      assert (Hx : existsb (matches (combine cx sv) r ps) d =
                   existsb (matches_c r (fst (ccols cx ps)) sv) (gcands get sv r (sel r (avail cx 0 ps)))).
      { destruct (existsb (matches_c r (fst (ccols cx ps)) sv) (gcands get sv r (sel r (avail cx 0 ps)))) eqn:E2.
        - apply existsb_exists in E2 as [f [Hf Hm]]. apply existsb_exists. exists f.
          destruct (gcands_sound get d sv r _ f Hg Hf) as [Hd _]. split; [exact Hd |].
          unfold matches_c, matches in *. apply andb_true_iff in Hm as [Hr Hm]. rewrite Hr.
          rewrite (proj1 (ccols_correct ps cx sv (snd f) H)).
          destruct (exec_cols (fst (ccols cx ps)) sv (snd f)); [reflexivity | discriminate].
        - destruct (existsb (matches (combine cx sv) r ps) d) eqn:E1; [| reflexivity].
          apply existsb_exists in E1 as [f [Hf Hm]]. unfold matches in Hm.
          apply andb_true_iff in Hm as [Hr Hm]. apply String.eqb_eq in Hr.
          destruct (match_pats (combine cx sv) ps (snd f)) as [E1|] eqn:Hmp; [| discriminate].
          pose proof (gcands_complete get d sel cx sv r ps f E1 Hg Hsel H Hf Hr Hmp) as Hgc.
          assert (existsb (matches_c r (fst (ccols cx ps)) sv) (gcands get sv r (sel r (avail cx 0 ps))) = true).
          { apply existsb_exists. exists f. split; [exact Hgc |]. unfold matches_c.
            rewrite (proj2 (String.eqb_eq _ _) Hr). cbn.
            rewrite (proj1 (ccols_correct ps cx sv (snd f) H)) in Hmp.
            destruct (exec_cols (fst (ccols cx ps)) sv (snd f)); [reflexivity | discriminate]. }
          congruence. }
      rewrite Hx. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) (gcands get sv r (sel r (avail cx 0 ps)))).
      { split; [| constructor]. intros E'. split; [intros [] | intros [sv' [[] _]]]. }
      destruct (IH sel get d cx sv Hg Hsel H) as [I F]. rewrite Hb in I, F. exact (conj I F).
    + cbn [gbody eval_body].
      destruct (gbody sel (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd gexec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [v|].
      * assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH sel get d (x :: cx) (v :: sv) Hg Hsel H') as [I F]. rewrite Hb in I, F. exact (conj I F).
      * split; [| constructor]. intros E'. split; [intros [] | intros [sv' [[] _]]].
    + cbn [gbody eval_body].
      destruct (gbody sel cx ls) as [p cx2] eqn:Hb. cbn [fst snd gexec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [[]|];
        try (split; [| constructor]; intros E'; split; [intros [] | intros [sv' [[] _]]]).
      destruct b; [| split; [| constructor]; intros E'; split; [intros [] | intros [sv' [[] _]]]].
      destruct (IH sel get d cx sv Hg Hsel H) as [I F]. rewrite Hb in I, F. exact (conj I F).
    + cbn [gbody eval_body].
      destruct (gbody sel (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd gexec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [l|];
        [| split; [| constructor]; intros E'; split; [intros [] | intros [sv' [[] _]]]].
      assert (IHv : forall v, (forall E', In E' (eval_body d ls ((x, v) :: combine cx sv)) <->
                                exists sv', In sv' (gexec get p (v :: sv)) /\ E' = combine cx2 sv') /\
                              Forall (fun sv' => length sv' = length cx2) (gexec get p (v :: sv))).
      { intros v. assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH sel get d (x :: cx) (v :: sv) Hg Hsel H') as [I F]. rewrite Hb in I, F. exact (conj I F). }
      split.
      * intros E'. rewrite in_flat_map. split.
        -- intros [v [Hv Hin]]. apply (proj1 (IHv v)) in Hin as [sv' [Hin ->]].
           exists sv'. split; [| reflexivity]. apply in_flat_map. exists v. split; assumption.
        -- intros [sv' [Hin ->]]. apply in_flat_map in Hin as [v [Hv Hin]].
           exists v. split; [exact Hv |]. apply (proj1 (IHv v)). exists sv'. split; [exact Hin | reflexivity].
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [v [_ Hin]].
        pose proof (proj2 (IHv v)) as F. rewrite Forall_forall in F. apply F, Hin.
Qed.

(** Compiled rules with free access paths. *)
Record grule : Type := mk_grule {
  gr_head : rel;
  gr_plan : gplan;
  gr_args : list cexpr;
  gr_agg : option cexpr
}.

Definition gcompile (sel : rel -> keys -> keys) (r : rule) : grule :=
  let (p, cx) := gbody sel [] (body r) in
  mk_grule (head r) p (map (cexp cx) (head_args r)) (option_map (cexp cx) (ragg r)).

Definition gplan_out (get : source) (gr : grule) : db :=
  let sl := gexec get (gr_plan gr) [] in
  match gr_agg gr with
  | None =>
      flat_map (fun sv => match ceval_list sv (gr_args gr) with
                          | Some vs => [(gr_head gr, vs)]
                          | None => []
                          end) sl
  | Some ce =>
      apply_agg_ps (gr_head gr)
        (flat_map (fun sv => match ceval_list sv (gr_args gr), ceval sv ce with
                             | Some k, Some v => [(k, v)]
                             | _, _ => []
                             end) sl)
  end.

(** Over any sound and complete source for [d], a compiled rule outputs
    exactly the facts the rule derives from [d] (as a set). *)
Theorem gplan_out_iff : forall sel get d r f,
  source_ok get d -> (forall r ks, incl (sel r ks) ks) ->
  In f (gplan_out get (gcompile sel r)) <-> In f (rule_out d r).
Proof.
  intros sel get d r f Hg Hsel. rewrite rule_out_iff, apply_rule_of.
  destruct (gbody_iff (body r) sel get d [] [] Hg Hsel eq_refl) as [I F]. cbn [combine] in I.
  unfold gcompile. destruct (gbody sel [] (body r)) as [p cx] eqn:Hb. cbn [fst snd] in I, F.
  rewrite Forall_forall in F.
  assert (Hout : gplan_out get (mk_grule (head r) p (map (cexp cx) (head_args r)) (option_map (cexp cx) (ragg r)))
                 = rule_of (map (combine cx) (gexec get p [])) r).
  { unfold gplan_out, rule_of. cbn [gr_plan gr_args gr_agg gr_head]. destruct (ragg r) as [e|]; cbn [option_map].
    - f_equal. unfold pairs_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
      rewrite ceval_list_correct, cexp_correct by (apply F, Hin). reflexivity.
    - unfold plain_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
      rewrite ceval_list_correct by (apply F, Hin). reflexivity. }
  rewrite Hout. apply rule_of_ext. intros E. rewrite sols_iff, I, in_map_iff.
  split; [intros [sv' [<- Hin]]; exists sv'; auto | intros [sv' [Hin ->]]; exists sv'; auto].
Qed.

(** A source from a relation map: the first-key index when the first
    column is given, else the relation's facts, filtered on every given
    column. (A carried multi-column index would replace the filter, and
    only needs [source_ok].) *)
Definition cols_match (vs : list value) (kvs : list (nat * value)) : bool :=
  forallb (fun kv => match nth_error vs (fst kv) with Some v => value_eqb v (snd kv) | None => false end) kvs.

Definition rm_source (m : rmap) : source := fun r kvs =>
  filter (fun f => cols_match (snd f) kvs)
    (match find (fun kv => PeanoNat.Nat.eqb (fst kv) 0) kvs with
     | Some (_, v) => rm_first m (VPair (VStr r) v)
     | None => rm_get m (VStr r)
     end).

Lemma cols_match_iff : forall vs kvs, cols_match vs kvs = true <-> Forall (col_ok vs) kvs.
Proof.
  intros vs kvs. unfold cols_match. rewrite forallb_forall, Forall_forall. unfold col_ok.
  split; intros H kv Hin; specialize (H kv Hin).
  - destruct (nth_error vs (fst kv)) as [v|]; [| discriminate]. apply value_eqb_eq in H. subst. reflexivity.
  - rewrite H. unfold value_eqb. destruct (value_eq_dec (snd kv) (snd kv)); congruence.
Qed.

Lemma rm_source_ok : forall m d, rm_ok m d -> source_ok (rm_source m) d.
Proof.
  intros m d [W Hm] r kvs f. unfold rm_source. rewrite filter_In, cols_match_iff.
  destruct (find (fun kv => PeanoNat.Nat.eqb (fst kv) 0) kvs) as [[i v]|] eqn:Hf.
  - rewrite (rm_first_spec m r v f W), Hm.
    apply find_some in Hf as [Hin Hi]. cbn in Hi. apply PeanoNat.Nat.eqb_eq in Hi. subst i.
    split.
    + intros [[[Hd Hr] _] _]. split; assumption.
    + intros Hd Hr F. split; [| exact F]. split; [split; assumption |].
      rewrite Forall_forall in F. specialize (F (0, v) Hin). unfold col_ok in F. cbn in F.
      destruct f as [fr [|w ws]]; cbn in *; [discriminate |]. injection F as ->. subst fr. reflexivity.
  - rewrite Hm. split; [intros [[Hd Hr] _]; split; assumption | intros Hd Hr F; split; [split |]; assumption].
Qed.

(** With every known column used as a key, through a relation map: a rule's
    output is, as a set, what the evaluator computes. *)
Corollary gplan_out_flat : forall m d r f, rm_ok m d ->
  In f (gplan_out (rm_source m) (gcompile (fun _ ks => ks) r)) <-> In f (flat_out m r).
Proof.
  intros m d r f Hm. rewrite (flat_out_iff m d r f Hm).
  apply gplan_out_iff; [apply rm_source_ok, Hm | intros _ ks; apply incl_refl].
Qed.
