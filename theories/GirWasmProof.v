(** * The GIR to WasmSub compiler is correct

    [GirWasm.compile]'s module, run on inputs laid out in its memory,
    returns normally only with [run_prog]'s result laid out at the result
    type (soundness), and returns or traps at some fuel (termination). A
    trap is always allowed: the host then falls back to the proved
    interpreter. The proof is equational over WasmSub's big-step semantics:
    a weakest-precondition reading of a code sequence ([wp]), lemmas per
    code fragment, then one lemma per GIR construct. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require String Ascii.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Bytes *)

Lemma byte_of_Z_spec : forall z, Z_of_byte (byte_of_Z z) = z mod 256.
Proof.
  intros z. unfold byte_of_Z, Z_of_byte.
  assert (H : 0 <= z mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  destruct (Byte.of_N (Z.to_N (z mod 256))) as [b|] eqn:E.
  - apply Byte.to_of_N in E. rewrite E. lia.
  - exfalso. assert (Hn : (Z.to_N (z mod 256) <= 255)%N) by lia.
    destruct (Byte.of_N_None_iff (Z.to_N (z mod 256))) as [H1 _]. specialize (H1 E). lia.
Qed.

Lemma Z_of_byte_range : forall b, 0 <= Z_of_byte b < 256.
Proof. intros b. unfold Z_of_byte. pose proof (Byte.to_N_bounded b). lia. Qed.

Lemma le_Z_le_bytes : forall k z, le_Z (le_bytes k z) = z mod 2 ^ (8 * Z.of_nat k).
Proof.
  induction k as [|k IH]; intros z; cbn [le_bytes le_Z].
  - rewrite Z.mul_0_r, Z.pow_0_r, Z.mod_1_r. reflexivity.
  - rewrite IH, byte_of_Z_spec.
    replace (8 * Z.of_nat (S k)) with (8 + 8 * Z.of_nat k) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by (try lia; apply Z.pow_pos_nonneg; lia). reflexivity.
Qed.

Lemma le_Z_range : forall bs, 0 <= le_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  induction bs as [|b bs IH]; cbn [le_Z length]; [cbn; lia |].
  pose proof (Z_of_byte_range b).
  replace (8 * Z.of_nat (S (length bs))) with (8 + 8 * Z.of_nat (length bs)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.

Lemma read_bytes_length : forall f a k, length (read_bytes f a k) = k.
Proof. intros f a k. revert a. induction k; intros a; cbn; auto. Qed.

Lemma read_bytes_ext : forall f g a k,
  (forall i, (a <= i < a + N.of_nat k)%N -> f i = g i) -> read_bytes f a k = read_bytes g a k.
Proof.
  intros f g a k. revert a. induction k as [|k IH]; intros a H; cbn; [reflexivity |].
  rewrite H by lia. f_equal. apply IH. intros i Hi. apply H. lia.
Qed.

Lemma read_bytes_nth : forall f a k i d, (i < k)%nat -> nth i (read_bytes f a k) d = f (a + N.of_nat i)%N.
Proof.
  intros f a k. revert a. induction k as [|k IH]; intros a i d Hi; [lia |].
  destruct i as [|i]; cbn [read_bytes nth].
  - f_equal. lia.
  - rewrite IH by lia. f_equal. lia.
Qed.

Lemma read_write_same : forall f a bs, read_bytes (write_bytes f a bs) a (length bs) = bs.
Proof.
  intros f a bs. apply nth_ext with (d := x00) (d' := x00); [apply read_bytes_length |].
  intros i Hi. rewrite read_bytes_length in Hi. rewrite read_bytes_nth by exact Hi.
  unfold write_bytes. replace ((a <=? a + N.of_nat i)%N && (a + N.of_nat i <? a + N.of_nat (length bs))%N) with true
    by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  f_equal. lia.
Qed.

Lemma write_bytes_out : forall f a bs x, (x < a \/ a + N.of_nat (length bs) <= x)%N -> write_bytes f a bs x = f x.
Proof.
  intros f a bs x H. unfold write_bytes.
  destruct ((a <=? x)%N && (x <? a + N.of_nat (length bs))%N) eqn:E; [| reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply N.leb_le in E1. apply N.ltb_lt in E2. lia.
Qed.

Lemma read_write_out : forall f a bs b k, (b + N.of_nat k <= a \/ a + N.of_nat (length bs) <= b)%N ->
  read_bytes (write_bytes f a bs) b k = read_bytes f b k.
Proof. intros. apply read_bytes_ext. intros i Hi. apply write_bytes_out. lia. Qed.

Lemma le_bytes_length : forall k z, length (le_bytes k z) = k.
Proof. induction k; intros; cbn; auto. Qed.

(** A load right after a store of the same width. *)
Lemma ld_write : forall f a k z, ld (write_bytes f a (le_bytes k z)) a k = z mod 2 ^ (8 * Z.of_nat k).
Proof.
  intros. unfold ld. rewrite <- (le_bytes_length k z) at 2. rewrite read_write_same. apply le_Z_le_bytes.
Qed.

Lemma ld_write_out : forall f a bs b k, (b + N.of_nat k <= a \/ a + N.of_nat (length bs) <= b)%N ->
  ld (write_bytes f a bs) b k = ld f b k.
Proof. intros. unfold ld. rewrite read_write_out by exact H. reflexivity. Qed.

Lemma ld_range : forall f a k, 0 <= ld f a k < 2 ^ (8 * Z.of_nat k).
Proof. intros. unfold ld. pose proof (le_Z_range (read_bytes f a k)). rewrite read_bytes_length in H. exact H. Qed.

Lemma ld_ext : forall f g a k, (forall i, (a <= i < a + N.of_nat k)%N -> f i = g i) -> ld f a k = ld g a k.
Proof. intros. unfold ld. rewrite (read_bytes_ext f g a k H). reflexivity. Qed.

(** ** Induction over types *)

Lemma gty_ind' : forall (P : gty -> Prop),
  P YBot -> P YU -> P YB -> P YI -> P YS ->
  (forall ts, Forall P ts -> P (YT ts)) ->
  (forall a b, P a -> P b -> P (YSum a b)) ->
  (forall t, P t -> P (YL t)) -> (forall t, P t -> P (YA t)) -> (forall t, P t -> P (YV t)) ->
  (forall t, P t -> P (YRef t)) -> (forall tys, P (YRaw tys)) ->
  forall t, P t.
Proof.
  intros P H0 H1 H2 H3 H4 HT HS HL HA HV HR HW. fix IH 1. intros t. destruct t.
  - exact H0.
  - exact H1.
  - exact H2.
  - exact H3.
  - exact H4.
  - apply HT. induction ts as [|t ts IHts]; constructor; [apply IH | exact IHts].
  - apply HS; apply IH.
  - apply HL, IH.
  - apply HA, IH.
  - apply HV, IH.
  - apply HR, IH.
  - apply HW.
Qed.

(** ** The representation does not depend on memory above its bound *)

Definition mono (m m' : N -> byte) (lim lim' : N) : Prop := same_below lim m m' /\ (lim <= lim')%N.

Lemma mono_ld : forall m m' lim lim' a k, mono m m' lim lim' -> (a + N.of_nat k <= lim)%N -> ld m' a k = ld m a k.
Proof. intros m m' lim lim' a k [Sb _] H. apply ld_ext. intros i Hi. apply Sb. lia. Qed.

Lemma mono_inb : forall m m' lim lim' a k, mono m m' lim lim' -> inb lim a k -> inb lim' a k.
Proof. unfold inb. intros m m' lim lim' a k [_ L] H. lia. Qed.

Lemma mono_read : forall m m' lim lim' a k, mono m m' lim lim' -> (a + N.of_nat k <= lim)%N ->
  read_bytes m' a k = read_bytes m a k.
Proof. intros m m' lim lim' a k [Sb _] H. apply read_bytes_ext. intros i Hi. apply Sb. lia. Qed.

Lemma str_at_mono : forall m m' lim lim' p s, mono m m' lim lim' -> str_at m lim p s -> str_at m' lim' p s.
Proof.
  intros m m' lim lim' p s Hm [Hb Hr]. split; [eapply mono_inb; eauto |].
  rewrite (mono_read m m' lim lim') by (try exact Hm; unfold inb, payload in *; lia). exact Hr.
Qed.

Lemma cells_mono : forall (R R' : N -> gv -> Prop) m m' lim lim', mono m m' lim lim' ->
  (forall a x, R a x -> R' a x) -> forall l p, cells R m lim p l -> cells R' m' lim' p l.
Proof.
  intros R R' m m' lim lim' Hm HR l. induction l as [|x r IH]; intros p H; cbn [cells] in *; [exact H |].
  destruct H as [H0 [Hb [Hx Hr]]]. split; [exact H0 |]. split; [eapply mono_inb; eauto |].
  split; [apply HR, Hx |]. unfold ldN in *. rewrite (mono_ld m m' lim lim') by (try exact Hm; unfold inb, payload in *; lia).
  apply IH, Hr.
Qed.

Lemma elems_mono : forall (R R' : N -> gv -> Prop) sz, (forall a x, R a x -> R' a x) ->
  forall l p, elems R sz p l -> elems R' sz p l.
Proof.
  intros R R' sz HR l. induction l as [|x r IH]; intros p H; cbn [elems] in *; [exact I |].
  destruct H as [Hx Hr]. split; [apply HR, Hx | apply IH, Hr].
Qed.

Lemma flds_mono : forall (R R' : gty -> N -> gv -> Prop) ts,
  Forall (fun t => forall a x, R t a x -> R' t a x) ts -> forall b a l, flds R ts b a l -> flds R' ts b a l.
Proof.
  intros R R' ts HR. induction HR as [|t ts Ht Hts IH]; intros b a l H; destruct l as [|x l]; cbn [flds] in *; auto.
  destruct H as [Hx Hl]. split; [apply Ht, Hx | apply IH, Hl].
Qed.

Lemma sumb_mono : forall Ra Rb Ra' Rb' m m' lim lim' p v, mono m m' lim lim' ->
  (forall a x, Ra a x -> Ra' a x) -> (forall a x, Rb a x -> Rb' a x) ->
  sumb Ra Rb m lim p v -> sumb Ra' Rb' m' lim' p v.
Proof.
  intros Ra Rb Ra' Rb' m m' lim lim' p v Hm Ha Hb [Hi H]. split; [eapply mono_inb; eauto |].
  rewrite (mono_ld m m' lim lim') by (try exact Hm; unfold inb, payload in *; lia).
  destruct v; try contradiction; destruct H as [E H]; split; auto.
Qed.

Lemma arr_mono : forall (R R' : N -> gv -> Prop) m m' sz lim lim' p c l, mono m m' lim lim' ->
  (forall a x, R a x -> R' a x) -> arr R sz lim p c l -> arr R' sz lim' p c l.
Proof.
  intros R R' m m' sz lim lim' p c l Hm HR [Hc [Hb He]]. split; [exact Hc |]. split; [eapply mono_inb; eauto |].
  eapply elems_mono; eauto.
Qed.

Lemma hdr_mono : forall (R R' : N -> gv -> Prop) m m' sz lim lim' h v, mono m m' lim lim' ->
  (forall a x, R a x -> R' a x) -> hdr R sz m lim h v -> hdr R' sz m' lim' h v.
Proof.
  intros R R' m m' sz lim lim' h v Hm HR H. destruct v; try contradiction. cbn [hdr] in *.
  destruct H as [Eh [Hb [Hc [Hcap Ha]]]]. unfold inb in Hb.
  unfold ldN in *. rewrite !(mono_ld m m' lim lim') by (try exact Hm; lia).
  split; [exact Eh |]. split; [eapply mono_inb; eauto |]. split; [exact Hc |].
  split; [eapply mono_inb; eauto |]. eapply arr_mono; eauto.
Qed.

Ltac mono_ld_rw Hm :=
  unfold ldN in *;
  repeat match goal with
  | |- context [ld ?m' ?a ?k] =>
      match goal with
      | Hm0 : mono ?m m' ?lim _ |- _ =>
          rewrite (mono_ld m m' lim _ a k Hm0) by (unfold inb, payload in *; lia)
      end
  end.

Lemma rmem_ty_mono : forall t m m' lim lim' a v, mono m m' lim lim' -> rmem_ty m lim t a v -> rmem_ty m' lim' t a v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros m m' lim lim' a v Hm H;
    destruct v; cbn [rmem_ty] in *; try contradiction; try exact I.
  - destruct H as [Hb E]. split; [eapply mono_inb; eauto |]. mono_ld_rw Hm. exact E.
  - destruct H as [Hr [Hb E]]. split; [exact Hr |]. split; [eapply mono_inb; eauto |]. mono_ld_rw Hm. exact E.
  - destruct H as [Hb [Hs E]]. mono_ld_rw Hm.
    split; [eapply mono_inb; eauto |]. split; [eapply str_at_mono; eauto | exact E].
  - destruct l as [|x [|y [|z l]]]; try contradiction; try (destruct H as [Hx Hy]; split; eauto).
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply cells_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
Qed.

Lemma flds_ty_mono : forall tys m m' lim lim' b a l, mono m m' lim lim' -> flds_ty m lim tys b a l -> flds_ty m' lim' tys b a l.
Proof.
  induction tys as [|t tys IH]; intros m m' lim lim' b a l Hm H; destruct l as [|x l]; cbn [flds_ty] in *; auto.
  destruct H as [Hx Hl]. split; [eapply rmem_ty_mono; eauto | eapply IH; eauto].
Qed.

Lemma rmem_mono : forall t m m' lim lim' a v, mono m m' lim lim' -> rmem m lim t a v -> rmem m' lim' t a v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros m m' lim lim' a v Hm H; destruct v; cbn [rmem] in *; try contradiction; try exact I.
  - destruct H as [Hb E]. split; [eapply mono_inb; eauto |]. mono_ld_rw Hm. exact E.
  - destruct H as [Hr [Hb E]]. split; [exact Hr |]. split; [eapply mono_inb; eauto |]. mono_ld_rw Hm. exact E.
  - destruct H as [Hb [Hs E]]. mono_ld_rw Hm.
    split; [eapply mono_inb; eauto |]. split; [eapply str_at_mono; eauto | exact E].
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht a' x. apply Ht. exact Hm.
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply cells_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
  - destruct H as [Hb Hs]. mono_ld_rw Hm. split; [eapply mono_inb; eauto |]. eapply hdr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hs].
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr | eapply flds_ty_mono; eauto].
Qed.

Lemma rflat_mono : forall t m m' lim lim' ws v, mono m m' lim lim' -> rflat m lim t ws v -> rflat m' lim' t ws v.
Proof.
  intros t m m' lim lim' ws v Hm H. destruct t; cbn [rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [Hp [Hn Hs]]. split; [exact Hp |]. split; [exact Hn | eapply str_at_mono; eauto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply flds_mono; [| exact Hf].
    apply Forall_forall. intros t _ a x. apply rmem_mono. exact Hm.
  - destruct H as [Hp Hs]. split; [exact Hp |]. eapply sumb_mono; [exact Hm | intros; eapply rmem_mono; eauto | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |]. eapply sumb_mono; [exact Hm | intros; eapply rmem_mono; eauto | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |]. eapply cells_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |]. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |]. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |]. eapply arr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |]. eapply hdr_mono; [exact Hm | intros; eapply rmem_mono; eauto | exact Hs].
  - destruct H as [Hp [gs [Hr Hf]]]. split; [exact Hp |]. exists gs. split; [exact Hr | eapply flds_ty_mono; eauto].
Qed.

(** ** Types: equality and join *)

Lemma tys_eqb_eq : forall a b, tys_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; cbn; intros H; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2]. apply ty_eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.

Lemma tys_eqb_refl : forall a, tys_eqb a a = true.
Proof.
  induction a as [|x a IH]; cbn; [reflexivity |]. rewrite IH, andb_true_r.
  unfold ty_eqb. destruct (ty_eq_dec x x); congruence.
Qed.

Lemma gty_eqb_eq : forall a b, gty_eqb a b = true -> a = b.
Proof.
  intros a. induction a as [| | | | | xs IH | a1 a2 IH1 IH2 | x IH | x IH | x IH | x IH | x] using gty_ind';
    destruct b; cbn [gty_eqb]; intros H; try discriminate; auto.
  - f_equal. revert ts H. induction IH as [|x xs Hx Hxs IHxs]; destruct ts as [|y ys]; cbn; intros H; try discriminate; auto.
    apply andb_true_iff in H as [H1 H2]. rewrite (Hx y H1), (IHxs ys H2). reflexivity.
  - apply andb_true_iff in H as [H1 H2]. rewrite (IH1 _ H1), (IH2 _ H2). reflexivity.
  - rewrite (IH _ H). reflexivity.
  - rewrite (IH _ H). reflexivity.
  - rewrite (IH _ H). reflexivity.
  - rewrite (IH _ H). reflexivity.
  - rewrite (tys_eqb_eq _ _ H). reflexivity.
Qed.

Lemma gty_eqb_refl : forall a, gty_eqb a a = true.
Proof.
  intros a. induction a as [| | | | | xs IH | a1 a2 IH1 IH2 | x IH | x IH | x IH | x IH | x] using gty_ind'; cbn [gty_eqb]; auto.
  - induction IH as [|x xs Hx Hxs IHxs]; cbn; [reflexivity | rewrite Hx, IHxs; reflexivity].
  - rewrite IH1, IH2. reflexivity.
  - apply tys_eqb_refl.
Qed.

Lemma sub_join : forall a b, sub a b = true -> join a b = Some b.
Proof.
  unfold sub. intros a b H. destruct (join a b) as [c|] eqn:E; [| discriminate].
  rewrite (gty_eqb_eq _ _ H). reflexivity.
Qed.

(** What [join] keeps: a value laid out at one side is laid out at the
    join, in as many bytes. *)
Lemma join_comm : forall a b, join a b = join b a.
Proof.
  intros a. induction a as [| | | | | xs IH | a1 a2 IH1 IH2 | x IH | x IH | x IH | x IH | x] using gty_ind';
    destruct b as [| | | | | ys | b1 b2 | y | y | y | y | ys]; cbn [join]; try reflexivity.
  - f_equal. revert ys. induction IH as [|x xs Hx Hxs IHxs]; destruct ys as [|y ys]; cbn; try reflexivity.
    rewrite Hx, IHxs. reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - destruct (gty_eqb x y) eqn:E1, (gty_eqb y x) eqn:E2; try reflexivity.
    + apply gty_eqb_eq in E1. subst. reflexivity.
    + apply gty_eqb_eq in E1. subst. rewrite gty_eqb_refl in E2. discriminate.
    + apply gty_eqb_eq in E2. subst. rewrite gty_eqb_refl in E1. discriminate.
  - destruct (tys_eqb x ys) eqn:E1, (tys_eqb ys x) eqn:E2; try reflexivity.
    + apply tys_eqb_eq in E1. subst. reflexivity.
    + apply tys_eqb_eq in E1. subst. rewrite tys_eqb_refl in E2. discriminate.
    + apply tys_eqb_eq in E2. subst. rewrite tys_eqb_refl in E1. discriminate.
Qed.

Lemma join_flat : forall a b c, join a b = Some c -> a <> YBot -> flat c = flat a.
Proof.
  intros a b c H Ha. destruct a; destruct b; cbn [join] in H; try discriminate;
    try (injection H as <-; reflexivity); try congruence;
    repeat match goal with
    | H : option_map _ ?x = Some _ |- _ => destruct x; cbn in H; [injection H as <-; reflexivity | discriminate]
    | H : (match ?x with _ => _ end) = Some _ |- _ => destruct x; try discriminate
    end; try (injection H as <-; reflexivity).
Qed.

Definition fend (ts : list gty) (off : N) : N := fold_left (fun o x => up (galign x) o + msize x)%N ts off.

Lemma join_list_flds : forall m lim xs ys zs b off l,
  Forall (fun x => forall y z a v, join x y = Some z -> rmem m lim x a v ->
                   rmem m lim z a v /\ msize z = msize x /\ galign z = galign x) xs ->
  join_list join xs ys = Some zs -> flds (rmem m lim) xs b off l ->
  flds (rmem m lim) zs b off l /\ fend zs off = fend xs off.
Proof.
  intros m lim xs. induction xs as [|x xs IH]; intros ys zs b off l Hf Hj Hl.
  - destruct ys; cbn in Hj; [| discriminate]. injection Hj as <-. destruct l; [| contradiction]. auto.
  - inversion Hf as [| ? ? Hx Hxs]; subst. destruct ys as [|y ys]; cbn in Hj; [discriminate |].
    destruct (join x y) as [z|] eqn:Ez; [| discriminate].
    destruct (join_list join xs ys) as [zs'|] eqn:Ezs; [| discriminate]. injection Hj as <-.
    destruct l as [|v l]; [contradiction |]. destruct Hl as [Hv Hl].
    destruct (Hx y z _ v Ez Hv) as [Hz [Sz Az]]. rewrite <- Sz, <- Az in Hl.
    destruct (IH ys zs' b _ l Hxs Ezs Hl) as [Hl' S']. cbn [flds]. split; [split; [rewrite Az; exact Hz | exact Hl'] |].
    unfold fend in *. cbn [fold_left]. rewrite S', Az, Sz. reflexivity.
Qed.

Lemma join_galign : forall x y z, join x y = Some z -> x <> YBot -> galign z = galign x.
Proof.
  intros x y z H Hx. destruct x; destruct y; cbn [join] in H; try congruence;
    repeat match goal with
    | H : option_map _ ?o = Some _ |- _ => destruct o; cbn in H; [injection H as <-; reflexivity | discriminate]
    | H : (match ?o with _ => _ end) = Some _ |- _ => destruct o; try discriminate
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate
    end; try (injection H as <-; reflexivity).
Qed.

Lemma join_rmem : forall x y z m lim a v, join x y = Some z -> rmem m lim x a v ->
  rmem m lim z a v /\ msize z = msize x /\ galign z = galign x.
Proof.
  intros x. induction x as [| | | | | xs IH | a1 a2 IH1 IH2 | x IH | x IH | x IH | x IH | x] using gty_ind';
    intros y z m lim a v Hj Hv; [contradiction | | | | | | | | | | |];
    destruct y; cbn [join] in Hj; try discriminate;
    try (injection Hj as <-; split; [exact Hv | split; reflexivity]).
  - destruct (join_list join xs ts) as [zs|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    destruct v; try contradiction. cbn [rmem msize galign] in *.
    destruct (join_list_flds m lim xs ts zs a 0 l) as [H1 H2]; auto.
    + eapply Forall_impl; [| exact IH]. intros t Ht y z a' v' Hj' Hv'. eapply Ht; eauto.
    + split; [exact H1 |]. split; [| reflexivity]. unfold fend in H2. rewrite H2. reflexivity.
  - destruct (join a1 y1) as [z1|] eqn:E1; [| discriminate]. destruct (join a2 y2) as [z2|] eqn:E2; [| discriminate].
    injection Hj as <-. split; [| split; reflexivity]. destruct v; try contradiction; cbn [rmem] in *;
    destruct Hv as [Hb [Hi Hs]]; split; auto; split; auto; destruct Hs as [Et Hp]; split; auto.
    + eapply IH1; eauto.
    + eapply IH2; eauto.
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-. split; [| split; reflexivity].
    destruct v; try contradiction. cbn [rmem] in *. destruct Hv as [Hb Hc]. split; [exact Hb |].
    eapply cells_mono; [split; [intros ? ?; reflexivity | apply N.le_refl] | | exact Hc].
    intros a' v' H'. eapply IH; eauto.
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    split; [| split; reflexivity].
    assert (Hgen : forall l, inb lim a 8 /\ arr (rmem m lim x) (msize x) lim (ldN m a) (ld m (a + 4)%N 4) l ->
                             inb lim a 8 /\ arr (rmem m lim z') (msize z') lim (ldN m a) (ld m (a + 4)%N 4) l).
    { intros l [Hb [Hc [Hi He]]]. split; [exact Hb |].
      assert (Hsz : l = [] \/ msize z' = msize x).
      { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _]. apply (proj1 (proj2 (IH y z' m lim _ v0 E H0))). }
      destruct Hsz as [-> | Hsz].
      + split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
      + rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
        intros a' v' H'. eapply IH; eauto. }
    destruct v; try contradiction; cbn [rmem msize] in *; apply Hgen, Hv.
  - destruct (join x y) as [z'|] eqn:E; cbn in Hj; [| discriminate]. injection Hj as <-.
    split; [| split; reflexivity].
    assert (Hgen : forall l, inb lim a 8 /\ arr (rmem m lim x) (msize x) lim (ldN m a) (ld m (a + 4)%N 4) l ->
                             inb lim a 8 /\ arr (rmem m lim z') (msize z') lim (ldN m a) (ld m (a + 4)%N 4) l).
    { intros l [Hb [Hc [Hi He]]]. split; [exact Hb |].
      assert (Hsz : l = [] \/ msize z' = msize x).
      { destruct l as [|v0 l]; [left; reflexivity | right]. destruct He as [H0 _]. apply (proj1 (proj2 (IH y z' m lim _ v0 E H0))). }
      destruct Hsz as [-> | Hsz].
      + split; [exact Hc |]. cbn. split; [unfold inb in *; cbn in *; lia | exact I].
      + rewrite Hsz. split; [exact Hc |]. split; [exact Hi |]. eapply elems_mono; [| exact He].
        intros a' v' H'. eapply IH; eauto. }
    destruct v; try contradiction; cbn [rmem msize] in *; apply Hgen, Hv.
  - destruct (gty_eqb x y); [injection Hj as <-; split; [exact Hv | split; reflexivity] | discriminate].
  - destruct (tys_eqb x tys); [injection Hj as <-; split; [exact Hv | split; reflexivity] | discriminate].
Qed.

(** ** Running code: a weakest precondition

    [wp M run code s st P]: running [code] from [s] and [st] either traps,
    runs out of fuel, or ends normally in a state and stack satisfying [P];
    never a branch or return out of it. *)

Definition wp (M : wmodule) (run : list instr -> state -> list val -> outcome) (code : list instr)
    (s : state) (st : list val) (P : state -> list val -> Prop) : Prop :=
  match seq (step M run) code s st with
  | ONormal s' st' => P s' st'
  | OTrap | OOutOfFuel => True
  | _ => False
  end.

Lemma wp_nil : forall M run s st (P : state -> list val -> Prop), P s st -> wp M run [] s st P.
Proof. intros. exact H. Qed.

Lemma wp_app : forall M run a b s st P,
  wp M run a s st (fun s1 st1 => wp M run b s1 st1 P) -> wp M run (a ++ b) s st P.
Proof.
  intros M run a b s st P H. unfold wp in *. rewrite seq_app.
  destruct (seq (step M run) a s st); auto.
Qed.

Lemma wp_cons : forall M run i rest s st P,
  match step M run i s st with
  | ONormal s1 st1 => wp M run rest s1 st1 P
  | OTrap | OOutOfFuel => True
  | _ => False
  end -> wp M run (i :: rest) s st P.
Proof. intros M run i rest s st P H. unfold wp. cbn [seq]. destruct (step M run i s st); auto. Qed.

Lemma wp_mono : forall M run code s st (P Q : state -> list val -> Prop),
  (forall s' st', P s' st' -> Q s' st') -> wp M run code s st P -> wp M run code s st Q.
Proof. intros M run code s st P Q H W. unfold wp in *. destruct (seq (step M run) code s st); auto. Qed.

Lemma wp_trap : forall M run rest s st P, wp M run (IUnreachable :: rest) s st P.
Proof. intros. apply wp_cons. cbn. exact I. Qed.

(** ** Locals *)

(** [n] locals from [k]. *)
Definition lslice (ls : list val) (k n : nat) : list val := firstn n (skipn k ls).

Lemma skipn_nth_error : forall {A} (l : list A) k v, nth_error l k = Some v -> skipn k l = v :: skipn (S k) l.
Proof.
  intros A l. induction l as [|x l IH]; intros [|k] v E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - apply IH, E.
Qed.

Lemma lslice_S : forall ls k n v, nth_error ls k = Some v -> lslice ls k (S n) = v :: lslice ls (S k) n.
Proof. intros ls k n v E. unfold lslice. rewrite (skipn_nth_error ls k v E). reflexivity. Qed.

Lemma wp_get_vars : forall M run n k rest s st P,
  (k + n <= length (s_locals s))%nat ->
  wp M run rest s (rev (lslice (s_locals s) k n) ++ st) P ->
  wp M run (get_vars k n ++ rest) s st P.
Proof.
  intros M run n. induction n as [|n IH]; intros k rest s st P Hk H.
  - exact H.
  - unfold get_vars. cbn [List.seq map app]. apply wp_cons. cbn [step exec_basic].
    destruct (nth_error (s_locals s) k) as [v|] eqn:E; [| apply nth_error_None in E; lia].
    fold (get_vars (S k) n). apply IH; [lia |].
    rewrite (lslice_S _ _ _ v E) in H. cbn [rev] in H. rewrite <- app_assoc in H. exact H.
Qed.
