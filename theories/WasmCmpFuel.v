(** * The comparison fuel of the sort and merge kernels

    [WasmSortV] and [WasmRowOrigin] run a comparison block, given as a
    hypothesis, at fuel [cf lim + 1] for the memory limit [lim]. Flat rows
    need [cf = N.to_nat]; rows whose list columns hold strings need about
    twice that ([WasmRowsList.cfL]). A merge inside the sort compares
    below the sort's limit, so [cf] must grow with it: [cf_mono], a class
    so that existing uses find the instance for [N.to_nat] themselves.
    [cf_bounded] has instances for [N.to_nat] only: an instance for
    [cfL] (bound [big + big]) would make the search for [N.to_nat]'s
    bound compare [big] with [big + big], which computes [big] in unary
    and overflows the stack, so [WasmPrimSortL] passes [cfL]'s bound by
    name. *)
From Stdlib Require Import NArith Lia.

Class cf_mono (cf : N -> nat) : Prop :=
  cf_mono_le : forall a b, (a <= b)%N -> (cf a <= cf b)%nat.

Global Instance cf_mono_to_nat : cf_mono N.to_nat.
Proof. intros a b H. lia. Qed.

Global Instance cf_mono_to_nat_eta : cf_mono (fun l => N.to_nat l).
Proof. intros a b H. lia. Qed.

(** The fuel a whole sort needs: [cf l] stays below [B] for every 32-bit
    limit. [B] is the bound the caller's fuel must cover. *)
Class cf_bounded (cf : N -> nat) (B : nat) : Prop :=
  cf_bound : forall l, (l < 2 ^ 32)%N -> (cf l < B)%nat.
