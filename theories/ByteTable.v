(** Compile-time packing of immutable byte table literals. All indexing goes
    through the ordinary, total [str_byte] expression and its existing budget. *)
From Stdlib Require Import String Ascii List ZArith Bool Lia.
From OC Require Import Expr.
Import ListNotations.
Local Open Scope Z_scope.

Definition fits_byte (x : Z) := (0 <=? x) && (x <? 256).
Definition pack_bytes (xs : list Z) : option string :=
  if forallb fits_byte xs then
    Some (string_of_list_ascii (map (fun x => ascii_of_nat (Z.to_nat x)) xs))
  else None.

Definition table_entry (xs : list Z) (i : Z) :=
  if i <? 0 then -1 else nth (Z.to_nat i) xs (-1).

Theorem pack_bytes_lookup : forall xs s, pack_bytes xs = Some s ->
  forall i, str_byte s i = table_entry xs i.
Proof.
  intros xs s. unfold pack_bytes. destruct (forallb fits_byte xs) eqn:V; try discriminate.
  intro H; inversion H; subst; clear H. unfold str_byte. rewrite list_ascii_of_string_of_list_ascii.
  induction xs as [|x xs IH]; intro i.
  - unfold table_entry. destruct (i <? 0); [reflexivity | destruct (Z.to_nat i); reflexivity].
  - cbn [forallb] in V. apply andb_true_iff in V as [Vx Vxs]. specialize (IH Vxs).
    unfold fits_byte in Vx. apply andb_true_iff in Vx as [Lo Hi].
    apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    cbn [map byte_l]. destruct (i =? 0) eqn:E.
    + apply Z.eqb_eq in E. subst. rewrite nat_ascii_embedding by lia.
      unfold table_entry. cbn. lia.
    + apply Z.eqb_neq in E. rewrite IH. unfold table_entry.
      destruct (i <? 0) eqn:N.
      * apply Z.ltb_lt in N. assert (i - 1 <? 0 = true) as P by (apply Z.ltb_lt; lia).
        now rewrite P.
      * apply Z.ltb_ge in N. assert (i - 1 <? 0 = false) as P by (apply Z.ltb_ge; lia).
        rewrite P. replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. reflexivity.
Qed.

Theorem pack_bytes_size : forall xs s, pack_bytes xs = Some s ->
  String.length s = List.length xs.
Proof.
  intros xs s. unfold pack_bytes. destruct (forallb fits_byte xs); try discriminate.
  intro H; inversion H; subst; clear H. induction xs; cbn; auto.
Qed.
