(** * Frames for the union of two possibly disjoint regions.
    Both positional footprints are needed: the gap between the regions
    may contain constant data. No interval hull is taken. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition agree_union (a b c d lim : N) (m m' : N -> byte) : Prop :=
  forall x, x < lim -> (x < a \/ b <= x) -> (x < c \/ d <= x) -> m' x = m x.

Definition fsY2 (a b c d : N) (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  fsY a b m lim t ws v /\ fsY c d m lim t ws v.

Lemma agree_union_swap : forall a b c d lim m m',
  agree_union a b c d lim m m' -> agree_union c d a b lim m m'.
Proof. intros a b c d lim m m' H x Hx Hc Ha. exact (H x Hx Ha Hc). Qed.

Lemma ld_union : forall a b c d lim m m' p k,
  agree_union a b c d lim m m' -> p + N.of_nat k <= lim ->
  outs a b p (N.of_nat k) -> outs c d p (N.of_nat k) -> ld m' p k = ld m p k.
Proof.
  intros a b c d lim m m' p k Ag L O P. apply ld_ext.
  intros i Hi. apply Ag; [lia | apply O; lia | apply P; lia].
Qed.

Lemma str_at_union : forall a b c d lim m m' q s,
  agree_union a b c d lim m m' ->
  outs a b q (N.of_nat (String.length s)) -> outs c d q (N.of_nat (String.length s)) ->
  str_at m lim q s -> str_at m' lim q s.
Proof.
  intros a b c d lim m m' q s Ag O P [Hb Hr]. split; [exact Hb |].
  rewrite <- Hr. apply read_bytes_ext. intros i Hi.
  apply Ag; [unfold inb in Hb; lia | apply O; lia | apply P; lia].
Qed.

Ltac union_reads := unfold ldN; repeat match goal with
  Ag : agree_union ?a ?b ?c ?d ?lim ?m ?m' |- context [ld ?m' ?p ?k] =>
    rewrite (ld_union a b c d lim m m' p k Ag)
      by (unfold inb, ldN, payload in *; first [lia | outs_by])
  end.

Lemma elems_zipF : forall (R1 R2 R3 : N -> gv -> Prop) sz p l,
  (forall q x, R1 q x -> R2 q x -> R3 q x) ->
  elems R1 sz p l -> elems R2 sz p l -> elems R3 sz p l.
Proof.
  intros R1 R2 R3 sz p l HR. revert p.
  induction l as [|x l IH]; intros p H J; cbn [elems] in *; [exact I |].
  destruct H as [Hx Hl]. destruct J as [Jx Jl]. split; [exact (HR _ _ Hx Jx) | exact (IH _ Hl Jl)].
Qed.

Lemma arr_zipF : forall (R1 R2 R3 : N -> gv -> Prop) sz lim p cnt l,
  (forall q x, R1 q x -> R2 q x -> R3 q x) ->
  arr R1 sz lim p cnt l -> arr R2 sz lim p cnt l -> arr R3 sz lim p cnt l.
Proof.
  intros R1 R2 R3 sz lim p cnt l HR [Hc [Hb H]] [_ [_ J]].
  split; [exact Hc |]. split; [exact Hb |]. exact (elems_zipF _ _ _ _ _ _ HR H J).
Qed.

Lemma cells_union_left : forall a b c d lim m m'
  (R1 R2 R3 O1 O2 O3 : N -> gv -> Prop),
  agree_union a b c d lim m m' ->
  (forall q x, R1 q x -> R2 q x -> O1 q x -> O2 q x -> R3 q x /\ O3 q x) ->
  forall l p, cells R1 m lim p l -> cells R2 m lim p l ->
  cellsO O1 a b m p l -> cellsO O2 c d m p l ->
  cells R3 m' lim p l /\ cellsO O3 a b m' p l.
Proof.
  intros a b c d lim m m' R1 R2 R3 O1 O2 O3 Ag HR l.
  induction l as [|x l IH]; intros p H J O P; cbn [cells cellsO] in *; [auto |].
  destruct H as [Hn [Hb [Hx Hl]]]. destruct J as [_ [_ [Jx Jl]]].
  destruct O as [Oo [Ox Ol]]. destruct P as [Po [Px Pl]].
  destruct (HR _ _ Hx Jx Ox Px) as [Rx Qx].
  assert (El : ldN m' p = ldN m p).
  { unfold ldN. f_equal. eapply ld_union; [exact Ag | unfold inb, payload in Hb; lia | exact Oo | exact Po]. }
  destruct (IH _ Hl Jl Ol Pl) as [Rl Ql].
  split.
  - split; [exact Hn |]. split; [exact Hb |]. split; [exact Rx |]. rewrite El. exact Rl.
  - split; [exact Oo |]. split; [exact Qx |]. rewrite El. exact Ql.
Qed.

Lemma rty_union_left : forall t a b c d lim m m' p v,
  agree_union a b c d lim m m' -> rmem_ty m lim t p v ->
  rtyO a b m t p v -> rtyO c d m t p v ->
  rmem_ty m' lim t p v /\ rtyO a b m' t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe];
    intros a b c d lim m m' p v Ag H O P;
    destruct v; cbn [rmem_ty rtyO] in *; try contradiction; try (split; exact I).
  - destruct H as [Hb E]. split; [| exact O]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [Hr [Hb E]]. split; [| exact O]. split; [exact Hr |]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [Hb [Hs E]]. destruct O as [O1 O2]. destruct P as [P1 P2]. unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]].
    split; [eapply str_at_union; eauto | exact E].
  - destruct l as [|x [|y [|z l]]]; try contradiction; try (split; exact I).
    destruct H as [Hx Hy]. destruct O as [O1 O2]. destruct P as [P1 P2].
    destruct (IHa _ _ _ _ _ _ _ _ _ Ag Hx O1 P1).
    destruct (IHb _ _ _ _ _ _ _ _ _ Ag Hy O2 P2). auto.
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. destruct P as [P1 [P2 P3]].
    unfold ldN in *. union_reads.
    destruct (IHa _ _ _ _ _ _ _ _ _ Ag Hx O3 P3).
    split; [split; [exact Hb |] | auto]. split; [exact Hi |]. split; [union_reads; exact E | auto].
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. destruct P as [P1 [P2 P3]].
    unfold ldN in *. union_reads.
    destruct (IHb _ _ _ _ _ _ _ _ _ Ag Hx O3 P3).
    split; [split; [exact Hb |] | auto]. split; [exact Hi |]. split; [union_reads; exact E | auto].
  - destruct H as [Hb Hc]. destruct O as [O1 O2]. destruct P as [P1 P2].
    unfold ldN in *. union_reads.
    destruct (cells_union_left a b c d lim m m'
      (rmem_ty m lim te) (rmem_ty m lim te) (rmem_ty m' lim te)
      (rtyO a b m te) (rtyO c d m te) (rtyO a b m' te) Ag
      (fun q x Hx _ Ox Px => IHe _ _ _ _ _ _ _ _ _ Ag Hx Ox Px) _ _ Hc Hc O2 P2) as [Hc' O2'].
    auto.
Qed.

Lemma fldsty_union_left : forall tys a b c d lim m m' base off l,
  agree_union a b c d lim m m' -> flds_ty m lim tys base off l ->
  fldstyO a b m tys base off l -> fldstyO c d m tys base off l ->
  flds_ty m' lim tys base off l /\ fldstyO a b m' tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b c d lim m m' base off l Ag H O P;
    destruct l as [|x l]; cbn [flds_ty fldstyO] in *; try contradiction; try (split; auto; fail).
  destruct H as [Hx Hl]. destruct O as [O1 O2]. destruct P as [P1 P2].
  destruct (rty_union_left _ _ _ _ _ _ _ _ _ _ Ag Hx O1 P1).
  destruct (IH _ _ _ _ _ _ _ _ _ _ Ag Hl O2 P2). auto.
Qed.

Lemma raw_row_uniqueF : forall ts l gs gs', raw_row ts l gs -> raw_row ts l gs' -> gs = gs'.
Proof. intros ts l gs gs' [vs [E R]] [vs' [E' R']]. congruence. Qed.

Lemma rY_union_left : forall t a b c d lim m m' p v,
  yfree t = true -> agree_union a b c d lim m m' ->
  rY a b m lim t p v -> rY c d m lim t p v -> rY a b m' lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b c d lim m m' p v Yf Ag H J; destruct v; cbn [rY yfree] in *;
    try contradiction; try exact I; try discriminate.
  - destruct H as [[Hb E] O]. destruct J as [_ P].
    split; [| exact O]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [[Hr [Hb E]] O]. destruct J as [_ P].
    split; [| exact O]. split; [exact Hr |]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [[Hb [Hs E]] [O1 O2]]. destruct J as [_ [P1 P2]]. unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]].
    split; [eapply str_at_union; eauto | exact E].
  - revert H J Yf. generalize 0. revert l.
    induction IHts as [|t ts Ht Hts IH]; intros l off H J Yf;
      destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl]. destruct J as [Jx Jl].
    split; [eapply Ht; [exact Y1 | exact Ag | exact Hx | exact Jx] | exact (IH _ _ Hl Jl Y2)].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]].
    destruct J as [[_ [_ [_ Jx]]] [P1 P2]]. unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]].
    split; [exact Hi |]. split; [union_reads; exact E | eapply IHa; eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]].
    destruct J as [[_ [_ [_ Jx]]] [P1 P2]]. unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]].
    split; [exact Hi |]. split; [union_reads; exact E | eapply IHb; eauto].
  - destruct H as [[Hb Hc] [O1 O2]]. destruct J as [[_ Jc] [P1 P2]]. unfold ldN in *. union_reads.
    destruct (cells_union_left a b c d lim m m'
      (rY a b m lim te) (rY c d m lim te) (rY a b m' lim te)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Ag
      (fun q x Hx Jx _ _ => conj (IHe _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx) I)
      _ _ Hc Jc O2 P2) as [Hc' O2']. auto.
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. unfold ldN in *. union_reads.
    split; [| exact O]. split; [exact Hb |]. eapply arr_zipF; [| exact Hc | exact Jc].
    intros q x Hx Jx. exact (IHe _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx).
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. unfold ldN in *. union_reads.
    split; [| exact O]. split; [exact Hb |]. eapply arr_zipF; [| exact Hc | exact Jc].
    intros q x Hx Jx. exact (IHe _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx).
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. unfold ldN in *. union_reads.
    split; [| exact O]. split; [exact Hb |]. eapply arr_zipF; [| exact Hc | exact Jc].
    intros q x Hx Jx. exact (IHe _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx).
  - destruct H as [gs [Hr [Hf Ho]]]. destruct J as [gs' [Jr [Jf Jo]]].
    assert (Egs : gs = gs') by (eapply raw_row_uniqueF; eauto). subst gs'.
    destruct (fldsty_union_left _ _ _ _ _ _ _ _ _ _ _ Ag Hf Ho Jo).
    exists gs. auto.
Qed.

Lemma fsY_union_left : forall a b c d m m' lim t ws v,
  yfree t = true -> agree_union a b c d lim m m' ->
  fsY a b m lim t ws v -> fsY c d m lim t ws v -> fsY a b m' lim t ws v.
Proof.
  intros a b c d m m' lim t ws v Yf Ag H J. destruct t; cbn [fsY yfree] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto; try discriminate.
  - destruct H as [[Hp [Hn Hs]] O]. destruct J as [_ P].
    split; [| exact O]. split; [exact Hp |]. split; [exact Hn | eapply str_at_union; eauto].
  - destruct H as [Hp Hf]. destruct J as [_ Jf]. split; [exact Hp |].
    revert Hf Jf Yf. generalize 0%N. revert l.
    induction ts as [|t ts IH]; intros l off H J Yf; destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl]. destruct J as [Jx Jl].
    split; [eapply rY_union_left; [exact Y1 | exact Ag | exact Hx | exact Jx] | exact (IH _ _ Hl Jl Y2)].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O]. destruct J as [[_ [_ [_ Jx]]] P].
    split; [| exact O]. split; [exact Hp |]. split; [exact Hi |].
    split; [union_reads; exact E | eapply rY_union_left; eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O]. destruct J as [[_ [_ [_ Jx]]] P].
    split; [| exact O]. split; [exact Hp |]. split; [exact Hi |].
    split; [union_reads; exact E | eapply rY_union_left; eauto].
  - destruct H as [[Hp Hc] O]. destruct J as [[_ Jc] P]. split; [split; [exact Hp |] |].
    all: destruct (cells_union_left a b c d lim m m'
      (rY a b m lim t) (rY c d m lim t) (rY a b m' lim t)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Ag
      (fun q x Hx Jx _ _ => conj (rY_union_left _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx) I)
      _ _ Hc Jc O P); assumption.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zipF; [| exact Hs | exact Js]. intros q x Hx Jx. eapply rY_union_left; eauto.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zipF; [| exact Hs | exact Js]. intros q x Hx Jx. eapply rY_union_left; eauto.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zipF; [| exact Hs | exact Js]. intros q x Hx Jx. eapply rY_union_left; eauto.
  - destruct H as [Hp [gs [Hr [Hf Ho]]]]. destruct J as [_ [gs' [Jr [Jf Jo]]]].
    assert (Egs : gs = gs') by (eapply raw_row_uniqueF; eauto). subst gs'.
    destruct (fldsty_union_left _ _ _ _ _ _ _ _ _ _ _ Ag Hf Ho Jo).
    split; [exact Hp |]. exists gs. auto.
Qed.

(** Both footprints survive a write anywhere in the union (or above lim). *)
Theorem fsY_union : forall a b c d m m' lim t ws v,
  yfree t = true -> agree_union a b c d lim m m' ->
  fsY2 a b c d m lim t ws v -> fsY2 a b c d m' lim t ws v.
Proof.
  intros a b c d m m' lim t ws v Yf Ag [H J]. split.
  - exact (fsY_union_left _ _ _ _ _ _ _ _ _ _ Yf Ag H J).
  - exact (fsY_union_left _ _ _ _ _ _ _ _ _ _ Yf (agree_union_swap _ _ _ _ _ _ _ Ag) J H).
Qed.

Lemma fsY_union_rflat : forall a b c d m m' lim t ws v,
  yfree t = true -> agree_union a b c d lim m m' ->
  fsY2 a b c d m lim t ws v -> rflat m' lim t ws v.
Proof.
  intros a b c d m m' lim t ws v Yf Ag H.
  exact (fsY_rflat _ _ _ _ _ _ _ (proj1 (fsY_union _ _ _ _ _ _ _ _ _ _ Yf Ag H))).
Qed.

Timeout 300 Print Assumptions agree_union_swap.
Timeout 300 Print Assumptions ld_union.
Timeout 300 Print Assumptions str_at_union.
Timeout 300 Print Assumptions elems_zipF.
Timeout 300 Print Assumptions arr_zipF.
Timeout 300 Print Assumptions cells_union_left.
Timeout 300 Print Assumptions rty_union_left.
Timeout 300 Print Assumptions fldsty_union_left.
Timeout 300 Print Assumptions raw_row_uniqueF.
Timeout 300 Print Assumptions rY_union_left.
Timeout 300 Print Assumptions fsY_union_left.
Timeout 300 Print Assumptions fsY_union.
Timeout 300 Print Assumptions fsY_union_rflat.
