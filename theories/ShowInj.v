(** * ShowInj: [show_int] is injective (decimal text determines the integer). *)

From Stdlib Require Import ZArith String List.
From OC Require Import Types Expr Protocol.
Import ListNotations.

Lemma show_int_inj : forall z1 z2, show_int z1 = show_int z2 -> z1 = z2.
Proof.
  intros z1 z2 H. pose proof (dec_int_chars z1 [] I) as H1. pose proof (dec_int_chars z2 [] I) as H2.
  rewrite app_nil_r in H1, H2. rewrite <- show_int_chars in H1, H2. rewrite H in H1. congruence.
Qed.
