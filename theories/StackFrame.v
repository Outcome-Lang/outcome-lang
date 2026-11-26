(** Scalar replacement of a fixed integer scratch array. Both templates are
    extracted and instantiated with the parser's expression constructors.
    Literal subscripts select a slot during compilation. Dynamic accesses
    compare an already evaluated index; the write's value is bound once. *)
From Stdlib Require Import String List Bool ZArith Lia.
From OC Require Import Types Expr.
Import ListNotations.
Local Open Scope Z_scope.

Section Templates.
  Context {A : Type}.
  Variable var : string -> A.
  Variable branch : Z -> A -> A -> A.

  Fixpoint frame_get (known : option Z) (k : Z) (slots : list string) (zero : A) : A :=
    match slots with
    | [] => zero
    | s :: ss =>
        match known with
        | Some i => if i =? k then var s else frame_get known (k+1) ss zero
        | None => branch k (var s) (frame_get known (k+1) ss zero)
        end
    end.

  Variable bind : string -> A -> A -> A.
  Fixpoint frame_put (known : option Z) (k : Z) (slots : list string) (v rest : A) : A :=
    match slots with
    | [] => rest
    | s :: ss =>
        let tail := frame_put known (k+1) ss v rest in
        match known with
        | Some i => if i =? k then bind s v tail else tail
        | None => bind s (branch k v (var s)) tail
        end
    end.
End Templates.

Definition icon (i : Z) := EConst (VInt i) TInt.
(** An unrolled loop supplies a known integer counter. Writes to the
    counter or to the counter plus a literal can select their slot directly. *)
Definition counter_index (i offset : Z) := i + offset.
Theorem counter_index_eval : forall E x i offset, lookup E x = Some (VInt i) ->
  eval E (EBin OAdd (EVar x) (icon offset)) = Some (VInt (counter_index i offset)).
Proof. intros. cbn [eval icon]. now rewrite H. Qed.

Definition test_slot idx k := EIf (EBin OEq (EVar idx) (icon k)).
Definition index_ok (known : option Z) (idx : string) E i :=
  match known with Some j => j = i | None => lookup E idx = Some (VInt i) end.

Lemma eval_test_slot : forall E idx i k a b, lookup E idx = Some (VInt i) ->
  eval E (test_slot idx k a b) = if i =? k then eval E a else eval E b.
Proof.
  intros. unfold test_slot, icon. cbn [eval]. rewrite H. cbn [eval_binop].
  unfold value_eqb. destruct (value_eq_dec (VInt i) (VInt k)); destruct (Z.eqb_spec i k); congruence.
Qed.

Theorem frame_get_eval : forall slots known idx E k i,
  index_ok known idx E i ->
  eval E (frame_get EVar (test_slot idx) known k slots (icon 0)) =
  match (if i <? k then None else nth_error slots (Z.to_nat (i-k))) with
  | Some s => lookup E s | None => Some (VInt 0) end.
Proof.
  induction slots as [|s ss IH]; intros known idx E k i H.
  - cbn [frame_get eval icon]. destruct (i <? k); [reflexivity|].
    now destruct (Z.to_nat (i-k)).
  - cbn [frame_get]. destruct known as [j|]; cbn [index_ok] in H.
    + subst j. destruct (Z.eqb_spec i k) as [->|D].
      * rewrite Z.ltb_irrefl, Z.sub_diag. reflexivity.
      * rewrite (IH (Some i) idx E (k+1) i eq_refl).
        destruct (Z.ltb_spec i k).
        -- replace (i <? k+1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        -- replace (i <? k+1) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (Z.to_nat (i-k)) with (S (Z.to_nat (i-(k+1)))) by lia. reflexivity.
    + rewrite eval_test_slot with (i:=i) by exact H.
      destruct (Z.eqb_spec i k) as [->|D].
      * rewrite Z.ltb_irrefl, Z.sub_diag. reflexivity.
      * rewrite (IH None idx E (k+1) i H). destruct (Z.ltb_spec i k).
        -- replace (i <? k+1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        -- replace (i <? k+1) with false by (symmetry; apply Z.ltb_ge; lia).
           replace (Z.to_nat (i-k)) with (S (Z.to_nat (i-(k+1)))) by lia. reflexivity.
Qed.

(** The reference write visits the frame, changes the one matching slot,
    and keeps the previous value of each other slot. A literal store can
    omit the identity bindings entirely. *)
Fixpoint written_env (literal : bool) k slots i (v : value) (E : env) : option env :=
  match slots with
  | [] => Some E
  | s :: ss =>
    let continue := written_env literal (k+1) ss i v in
    if i =? k then continue ((s,v)::E)
    else if literal then continue E else
      match lookup E s with Some old => continue ((s,old)::E) | None => None end
  end.

Theorem frame_put_eval : forall slots known idx value_name E k i v body,
  ~ In idx slots -> ~ In value_name slots ->
  index_ok known idx E i -> lookup E value_name = Some v ->
  eval E (frame_put EVar (test_slot idx) ELet known k slots (EVar value_name) body) =
    match written_env (if known then true else false) k slots i v E with
    | Some E' => eval E' body | None => None end.
Proof.
  induction slots as [|s ss IH]; intros known idx vn E k i v b Di Dv Hi Hv; [reflexivity|].
  assert (Ei : String.eqb idx s = false) by (apply String.eqb_neq; intro Q; apply Di; left; now symmetry).
  assert (Ev : String.eqb vn s = false) by (apply String.eqb_neq; intro Q; apply Dv; left; now symmetry).
  cbn [frame_put written_env]. destruct known as [j|]; cbn [index_ok] in Hi.
  - subst j. destruct (i =? k); cbn [eval]; rewrite ?Hv; apply IH; cbn [index_ok lookup];
      rewrite ?Ev; intuition auto with *.
  - cbn [eval]. rewrite (eval_test_slot _ _ _ _ _ _ Hi).
    destruct (i =? k); cbn [eval]; rewrite ?Hv.
    + apply IH; cbn [index_ok lookup]; rewrite ?Ei, ?Ev; intuition auto with *.
    + destruct (lookup E s); [|reflexivity]. apply IH; cbn [index_ok lookup]; rewrite ?Ei, ?Ev; intuition auto with *.
Qed.

Fixpoint frame_hit k slots i x :=
  match slots with
  | [] => false
  | s :: ss => ((i =? k) && String.eqb x s) || frame_hit (k+1) ss i x
  end.

(** Every name outside the selected slot retains its original value. *)
Theorem written_env_lookup : forall slots literal k i v E E' x,
  written_env literal k slots i v E = Some E' ->
  lookup E' x = if frame_hit k slots i x then Some v else lookup E x.
Proof.
  induction slots as [|s ss IH]; intros literal k i v E E' x W.
  - inversion W. reflexivity.
  - cbn [written_env] in W. cbn [frame_hit]. destruct (i =? k).
    + rewrite (IH _ _ _ _ _ _ x W). cbn [lookup andb].
      destruct (String.eqb x s), (frame_hit (k+1) ss i x); reflexivity.
    + cbn [andb orb]. destruct literal.
      * exact (IH _ _ _ _ _ _ x W).
      * destruct (lookup E s) as [old|] eqn:S; [|discriminate].
        rewrite (IH _ _ _ _ _ _ x W). cbn [lookup].
        destruct (frame_hit (k+1) ss i x); [reflexivity|].
        destruct (String.eqb_spec x s); [subst; symmetry; exact S|reflexivity].
Qed.

(** Loop statements compose a single continuation for each counter in order.
    If a step returns early it can discard that continuation altogether. *)
Fixpoint frame_for {A : Type} (n : nat) (step : nat -> A -> A) (tail : A) : A :=
  match n with
  | O => tail
  | S k => frame_for k step (step k tail)
  end.

Theorem frame_for_order : forall (A : Type) n step (tail : A),
  frame_for n step tail = fold_right step tail (seq 0 n).
Proof.
  induction n; intros; [reflexivity|].
  cbn [frame_for]. rewrite IHn, seq_S, fold_right_app. reflexivity.
Qed.
