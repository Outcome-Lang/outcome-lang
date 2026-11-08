(** * Types and values of the Outcome Core (OC) calculus. *)

From Stdlib Require Import ZArith String List Bool.
Import ListNotations.

Inductive ty : Type :=
| TUnit
| TBool
| TInt
| TStr
| TProd (a b : ty)
| TSum (a b : ty)
| TList (a : ty).

(** Lists are built from [VNil]/[VCons] rather than a nested [list value], so
    that the standard induction principle is strong enough. *)
Inductive value : Type :=
| VUnit
| VBool (b : bool)
| VInt (z : Z)
| VStr (s : string)
| VPair (a b : value)
| VInl (a : value)
| VInr (a : value)
| VNil
| VCons (h t : value).

Definition ty_eq_dec : forall a b : ty, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition value_eq_dec : forall a b : value, {a = b} + {a <> b}.
Proof. decide equality; auto using bool_dec, Z.eq_dec, string_dec. Defined.

Definition ty_eqb (a b : ty) : bool := if ty_eq_dec a b then true else false.
Definition value_eqb (a b : value) : bool := if value_eq_dec a b then true else false.

Lemma ty_eqb_eq : forall a b, ty_eqb a b = true -> a = b.
Proof. unfold ty_eqb. intros a b. destruct (ty_eq_dec a b); congruence. Qed.

Lemma ty_eqb_refl : forall a, ty_eqb a a = true.
Proof. unfold ty_eqb. intros a. destruct (ty_eq_dec a a); congruence. Qed.

Lemma value_eqb_eq : forall a b, value_eqb a b = true -> a = b.
Proof. unfold value_eqb. intros a b. destruct (value_eq_dec a b); congruence. Qed.

(** Value typing, as a decidable check. *)
Fixpoint check_value (v : value) (t : ty) : bool :=
  match v, t with
  | VUnit, TUnit => true
  | VBool _, TBool => true
  | VInt _, TInt => true
  | VStr _, TStr => true
  | VPair a b, TProd ta tb => check_value a ta && check_value b tb
  | VInl a, TSum ta _ => check_value a ta
  | VInr b, TSum _ tb => check_value b tb
  | VNil, TList _ => true
  | VCons h tl, TList te => check_value h te && check_value tl t
  | _, _ => false
  end.

(** Row typing: a tuple of values against a list of column types. *)
Fixpoint check_values (vs : list value) (ts : list ty) : bool :=
  match vs, ts with
  | [], [] => true
  | v :: vs', t :: ts' => check_value v t && check_values vs' ts'
  | _, _ => false
  end.

(** Canonical forms. *)
Lemma canon_bool : forall v, check_value v TBool = true -> exists b, v = VBool b.
Proof. destruct v; simpl; intros; try discriminate; eauto. Qed.

Lemma canon_int : forall v, check_value v TInt = true -> exists z, v = VInt z.
Proof. destruct v; simpl; intros; try discriminate; eauto. Qed.

Lemma canon_str : forall v, check_value v TStr = true -> exists s, v = VStr s.
Proof. destruct v; simpl; intros; try discriminate; eauto. Qed.

Lemma canon_prod : forall v a b, check_value v (TProd a b) = true ->
  exists x y, v = VPair x y /\ check_value x a = true /\ check_value y b = true.
Proof.
  destruct v; simpl; intros; try discriminate.
  apply andb_true_iff in H as [? ?]. eauto.
Qed.

Lemma canon_sum : forall v a b, check_value v (TSum a b) = true ->
  (exists x, v = VInl x /\ check_value x a = true) \/
  (exists y, v = VInr y /\ check_value y b = true).
Proof. destruct v; simpl; intros; try discriminate; eauto. Qed.

(** Association lists, used for typing contexts and environments. *)
Fixpoint lookup {A} (l : list (string * A)) (x : string) : option A :=
  match l with
  | [] => None
  | (y, a) :: l' => if String.eqb x y then Some a else lookup l' x
  end.
