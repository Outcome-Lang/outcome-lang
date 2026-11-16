(** * A third footprint across a write in the union of two regions

    [GirWasmFootUnion.fsY_union] keeps the two footprints whose regions
    contain the write. A value usually carries more footprints (the table
    headers, the gap, other tables' capacities): when its reads avoid both
    written regions, every OTHER footprint survives too. [rY_union3] and
    [fsY_union3] say so; [ctabF_union3] lifts it to a carried table whose
    header words are kept. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmCarried GirWasmCarriedLayout.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma cells_union3 : forall a b c d e f lim m m'
  (R1 R2 R4 R3 O1 O2 O4 O3 : N -> gv -> Prop),
  agree_union a b c d lim m m' ->
  (forall q x, R1 q x -> R2 q x -> R4 q x -> O1 q x -> O2 q x -> O4 q x -> R3 q x /\ O3 q x) ->
  forall l p, cells R1 m lim p l -> cells R2 m lim p l -> cells R4 m lim p l ->
  cellsO O1 a b m p l -> cellsO O2 c d m p l -> cellsO O4 e f m p l ->
  cells R3 m' lim p l /\ cellsO O3 e f m' p l.
Proof.
  intros a b c d e f lim m m' R1 R2 R4 R3 O1 O2 O4 O3 Ag HR l.
  induction l as [|x l IH]; intros p H J K O P Q; cbn [cells cellsO] in *; [auto |].
  destruct H as [Hn [Hb [Hx Hl]]]. destruct J as [_ [_ [Jx Jl]]]. destruct K as [_ [_ [Kx Kl]]].
  destruct O as [Oo [Ox Ol]]. destruct P as [Po [Px Pl]]. destruct Q as [Qo [Qx Ql]].
  destruct (HR _ _ Hx Jx Kx Ox Px Qx) as [Rx Sx].
  assert (El : ldN m' p = ldN m p).
  { unfold ldN. f_equal. eapply ld_union; [exact Ag | unfold inb, payload in Hb; lia | exact Oo | exact Po]. }
  destruct (IH _ Hl Jl Kl Ol Pl Ql) as [Rl Sl].
  split.
  - split; [exact Hn |]. split; [exact Hb |]. split; [exact Rx |]. rewrite El. exact Rl.
  - split; [exact Qo |]. split; [exact Sx |]. rewrite El. exact Sl.
Qed.

Lemma rty_union3 : forall t a b c d e f lim m m' p v,
  agree_union a b c d lim m m' -> rmem_ty m lim t p v ->
  rtyO a b m t p v -> rtyO c d m t p v -> rtyO e f m t p v ->
  rmem_ty m' lim t p v /\ rtyO e f m' t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe];
    intros a b c d e f lim m m' p v Ag H O P Q;
    destruct v; cbn [rmem_ty rtyO] in *; try contradiction; try (split; exact I).
  - destruct H as [Hb E]. split; [| exact Q]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [Hr [Hb E]]. split; [| exact Q]. split; [exact Hr |]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [Hb [Hs E]]. destruct O as [O1 O2]. destruct P as [P1 P2]. destruct Q as [Q1 Q2].
    unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact Q1 | exact Q2]].
    split; [eapply str_at_union; eauto | exact E].
  - destruct l as [|x [|y [|z l]]]; try contradiction; try (split; exact I).
    destruct H as [Hx Hy]. destruct O as [O1 O2]. destruct P as [P1 P2]. destruct Q as [Q1 Q2].
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Ag Hx O1 P1 Q1).
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Ag Hy O2 P2 Q2). auto.
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. destruct P as [P1 [P2 P3]].
    destruct Q as [Q1 [Q2 Q3]].
    unfold ldN in *. union_reads.
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Ag Hx O3 P3 Q3).
    split; [split; [exact Hb |] | auto]. split; [exact Hi |]. split; [union_reads; exact E | auto].
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. destruct P as [P1 [P2 P3]].
    destruct Q as [Q1 [Q2 Q3]].
    unfold ldN in *. union_reads.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Ag Hx O3 P3 Q3).
    split; [split; [exact Hb |] | auto]. split; [exact Hi |]. split; [union_reads; exact E | auto].
  - destruct H as [Hb Hc]. destruct O as [O1 O2]. destruct P as [P1 P2]. destruct Q as [Q1 Q2].
    unfold ldN in *. union_reads.
    destruct (cells_union3 a b c d e f lim m m'
      (rmem_ty m lim te) (rmem_ty m lim te) (rmem_ty m lim te) (rmem_ty m' lim te)
      (rtyO a b m te) (rtyO c d m te) (rtyO e f m te) (rtyO e f m' te) Ag
      (fun q x Hx _ _ Ox Px Qx => IHe _ _ _ _ _ _ _ _ _ _ _ Ag Hx Ox Px Qx) _ _ Hc Hc Hc O2 P2 Q2) as [Hc' Q2'].
    auto.
Qed.

Lemma fldsty_union3 : forall tys a b c d e f lim m m' base off l,
  agree_union a b c d lim m m' -> flds_ty m lim tys base off l ->
  fldstyO a b m tys base off l -> fldstyO c d m tys base off l -> fldstyO e f m tys base off l ->
  flds_ty m' lim tys base off l /\ fldstyO e f m' tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b c d e f lim m m' base off l Ag H O P Q;
    destruct l as [|x l]; cbn [flds_ty fldstyO] in *; try contradiction; try (split; auto; fail).
  destruct H as [Hx Hl]. destruct O as [O1 O2]. destruct P as [P1 P2]. destruct Q as [Q1 Q2].
  destruct (rty_union3 _ _ _ _ _ _ _ _ _ _ _ _ Ag Hx O1 P1 Q1).
  destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Ag Hl O2 P2 Q2). auto.
Qed.

Lemma elems_zip3 : forall (R1 R2 R4 R3 : N -> gv -> Prop) sz p l,
  (forall q x, R1 q x -> R2 q x -> R4 q x -> R3 q x) ->
  elems R1 sz p l -> elems R2 sz p l -> elems R4 sz p l -> elems R3 sz p l.
Proof.
  intros R1 R2 R4 R3 sz p l HR. revert p.
  induction l as [|x l IH]; intros p H J K; cbn [elems] in *; [exact I |].
  destruct H as [Hx Hl]. destruct J as [Jx Jl]. destruct K as [Kx Kl].
  split; [exact (HR _ _ Hx Jx Kx) | exact (IH _ Hl Jl Kl)].
Qed.

Lemma arr_zip3 : forall (R1 R2 R4 R3 : N -> gv -> Prop) sz lim p cnt l,
  (forall q x, R1 q x -> R2 q x -> R4 q x -> R3 q x) ->
  arr R1 sz lim p cnt l -> arr R2 sz lim p cnt l -> arr R4 sz lim p cnt l -> arr R3 sz lim p cnt l.
Proof.
  intros R1 R2 R4 R3 sz lim p cnt l HR [Hc [Hb H]] [_ [_ J]] [_ [_ K]].
  split; [exact Hc |]. split; [exact Hb |]. exact (elems_zip3 _ _ _ _ _ _ _ HR H J K).
Qed.

Lemma rY_union3 : forall t a b c d e f lim m m' p v,
  yfree t = true -> agree_union a b c d lim m m' ->
  rY a b m lim t p v -> rY c d m lim t p v -> rY e f m lim t p v -> rY e f m' lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b c d e f lim m m' p v Yf Ag H J K; destruct v; cbn [rY yfree] in *;
    try contradiction; try exact I; try discriminate.
  - destruct H as [[Hb E] O]. destruct J as [_ P]. destruct K as [_ Q].
    split; [| exact Q]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [[Hr [Hb E]] O]. destruct J as [_ P]. destruct K as [_ Q].
    split; [| exact Q]. split; [exact Hr |]. split; [exact Hb |]. union_reads. exact E.
  - destruct H as [[Hb [Hs E]] [O1 O2]]. destruct J as [_ [P1 P2]]. destruct K as [_ [Q1 Q2]].
    unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact Q1 | exact Q2]].
    split; [eapply str_at_union; eauto | exact E].
  - revert H J K Yf. generalize 0. revert l.
    induction IHts as [|t ts Ht Hts IH]; intros l off H J K Yf;
      destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl]. destruct J as [Jx Jl].
    destruct K as [Kx Kl].
    split; [eapply Ht; [exact Y1 | exact Ag | exact Hx | exact Jx | exact Kx] | exact (IH _ _ Hl Jl Kl Y2)].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]].
    destruct J as [[_ [_ [_ Jx]]] [P1 P2]]. destruct K as [[_ [_ [_ Kx]]] [Q1 Q2]].
    unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact Q1 | exact Q2]].
    split; [exact Hi |]. split; [union_reads; exact E | eapply IHa; eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]].
    destruct J as [[_ [_ [_ Jx]]] [P1 P2]]. destruct K as [[_ [_ [_ Kx]]] [Q1 Q2]].
    unfold ldN in *. union_reads.
    split; [split; [exact Hb |] | split; [exact Q1 | exact Q2]].
    split; [exact Hi |]. split; [union_reads; exact E | eapply IHb; eauto].
  - destruct H as [[Hb Hc] [O1 O2]]. destruct J as [[_ Jc] [P1 P2]].
    destruct K as [[_ Kc] [Q1 Q2]]. unfold ldN in *. union_reads.
    destruct (cells_union3 a b c d e f lim m m'
      (rY a b m lim te) (rY c d m lim te) (rY e f m lim te) (rY e f m' lim te)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Ag
      (fun q x Hx Jx Kx _ _ _ => conj (IHe _ _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx Kx) I)
      _ _ Hc Jc Kc O2 P2 Q2) as [Hc' Q2']. auto.
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. destruct K as [[_ Kc] Q].
    unfold ldN in *. union_reads.
    split; [| exact Q]. split; [exact Hb |]. eapply arr_zip3; [| exact Hc | exact Jc | exact Kc].
    intros q x Hx Jx Kx. exact (IHe _ _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx Kx).
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. destruct K as [[_ Kc] Q].
    unfold ldN in *. union_reads.
    split; [| exact Q]. split; [exact Hb |]. eapply arr_zip3; [| exact Hc | exact Jc | exact Kc].
    intros q x Hx Jx Kx. exact (IHe _ _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx Kx).
  - destruct H as [[Hb Hc] O]. destruct J as [[_ Jc] P]. destruct K as [[_ Kc] Q].
    unfold ldN in *. union_reads.
    split; [| exact Q]. split; [exact Hb |]. eapply arr_zip3; [| exact Hc | exact Jc | exact Kc].
    intros q x Hx Jx Kx. exact (IHe _ _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx Kx).
  - destruct H as [gs [Hr [Hf Ho]]]. destruct J as [gs' [Jr [Jf Jo]]].
    destruct K as [gs'' [Kr [Kf Ko]]].
    assert (Egs : gs = gs') by (eapply raw_row_uniqueF; eauto). subst gs'.
    assert (Egs' : gs = gs'') by (eapply raw_row_uniqueF; eauto). subst gs''.
    destruct (fldsty_union3 _ _ _ _ _ _ _ _ _ _ _ _ _ Ag Hf Ho Jo Ko).
    exists gs. auto.
Qed.

Lemma fsY_union3 : forall a b c d e f m m' lim t ws v,
  yfree t = true -> agree_union a b c d lim m m' ->
  fsY a b m lim t ws v -> fsY c d m lim t ws v -> fsY e f m lim t ws v -> fsY e f m' lim t ws v.
Proof.
  intros a b c d e f m m' lim t ws v Yf Ag H J K. destruct t; cbn [fsY yfree] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto; try discriminate.
  - destruct H as [[Hp [Hn Hs]] O]. destruct J as [_ P]. destruct K as [_ Q].
    split; [| exact Q]. split; [exact Hp |]. split; [exact Hn | eapply str_at_union; eauto].
  - destruct H as [Hp Hf]. destruct J as [_ Jf]. destruct K as [_ Kf]. split; [exact Hp |].
    revert Hf Jf Kf Yf. generalize 0%N. revert l.
    induction ts as [|t ts IH]; intros l off H J K Yf; destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl]. destruct J as [Jx Jl].
    destruct K as [Kx Kl].
    split; [eapply rY_union3; [exact Y1 | exact Ag | exact Hx | exact Jx | exact Kx] | exact (IH _ _ Hl Jl Kl Y2)].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O].
    destruct J as [[_ [_ [_ Jx]]] P]. destruct K as [[_ [_ [_ Kx]]] Q].
    split; [| exact Q]. split; [exact Hp |]. split; [exact Hi |].
    split; [union_reads; exact E | eapply rY_union3; eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O].
    destruct J as [[_ [_ [_ Jx]]] P]. destruct K as [[_ [_ [_ Kx]]] Q].
    split; [| exact Q]. split; [exact Hp |]. split; [exact Hi |].
    split; [union_reads; exact E | eapply rY_union3; eauto].
  - destruct H as [[Hp Hc] O]. destruct J as [[_ Jc] P]. destruct K as [[_ Kc] Q].
    split; [split; [exact Hp |] |].
    all: destruct (cells_union3 a b c d e f lim m m'
      (rY a b m lim t) (rY c d m lim t) (rY e f m lim t) (rY e f m' lim t)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Ag
      (fun q x Hx Jx Kx _ _ _ => conj (rY_union3 _ _ _ _ _ _ _ _ _ _ _ _ Yf Ag Hx Jx Kx) I)
      _ _ Hc Jc Kc O P Q); assumption.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. destruct K as [_ [_ Ks]].
    split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zip3; [| exact Hs | exact Js | exact Ks]. intros q x Hx Jx Kx. eapply rY_union3; eauto.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. destruct K as [_ [_ Ks]].
    split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zip3; [| exact Hs | exact Js | exact Ks]. intros q x Hx Jx Kx. eapply rY_union3; eauto.
  - destruct H as [Hp [Hc Hs]]. destruct J as [_ [_ Js]]. destruct K as [_ [_ Ks]].
    split; [exact Hp |]. split; [exact Hc |].
    eapply arr_zip3; [| exact Hs | exact Js | exact Ks]. intros q x Hx Jx Kx. eapply rY_union3; eauto.
  - destruct H as [Hp [gs [Hr [Hf Ho]]]]. destruct J as [_ [gs' [Jr [Jf Jo]]]].
    destruct K as [_ [gs'' [Kr [Kf Ko]]]].
    assert (Egs : gs = gs') by (eapply raw_row_uniqueF; eauto). subst gs'.
    assert (Egs' : gs = gs'') by (eapply raw_row_uniqueF; eauto). subst gs''.
    destruct (fldsty_union3 _ _ _ _ _ _ _ _ _ _ _ _ _ Ag Hf Ho Jo Ko).
    split; [exact Hp |]. exists gs. auto.
Qed.

(** A carried table: its header words kept, its rows read through it. *)
Lemma ctabF_union3 : forall a b c d e f m m' lim j tys l,
  yfree (tab_ty tys) = true -> agree_union a b c d lim m m' ->
  (forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x) ->
  ctabF a b m lim j tys l -> ctabF c d m lim j tys l -> ctabF e f m lim j tys l ->
  ctabF e f m' lim j tys l.
Proof.
  intros a b c d e f m m' lim j tys l Y Ag Hd H J K.
  unfold ctabF, fsY in H, J, K |- *. rewrite N2Z.id in H, J, K |- *.
  destruct H as [Hp H]. destruct J as [_ J]. destruct K as [_ K].
  split; [exact Hp |]. cbn [hdr] in H, J, K |- *.
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E4 : ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  rewrite E0, E4, E8. destruct K as [E [Hb [Hcap [Hbuf Harr]]]].
  destruct H as [_ [_ [_ [_ Harr1]]]]. destruct J as [_ [_ [_ [_ Harr2]]]].
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  eapply arr_zip3; [| exact Harr1 | exact Harr2 | exact Harr]. intros q v Hv Jv Kv.
  eapply rY_union3; eauto.
Qed.

(** The two footprints of the write region survive too (from fsY_union). *)
Lemma ctabF_union_both : forall a b c d m m' lim j tys l,
  yfree (tab_ty tys) = true -> agree_union a b c d lim m m' ->
  (forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x) ->
  ctabF a b m lim j tys l -> ctabF c d m lim j tys l ->
  ctabF a b m' lim j tys l /\ ctabF c d m' lim j tys l.
Proof.
  intros a b c d m m' lim j tys l Y Ag Hd H J. split.
  - exact (ctabF_union3 a b c d a b m m' lim j tys l Y Ag Hd H J H).
  - exact (ctabF_union3 a b c d c d m m' lim j tys l Y Ag Hd H J J).
Qed.

Timeout 300 Print Assumptions cells_union3.
Timeout 300 Print Assumptions rty_union3.
Timeout 300 Print Assumptions fldsty_union3.
Timeout 300 Print Assumptions rY_union3.
Timeout 300 Print Assumptions fsY_union3.
Timeout 300 Print Assumptions ctabF_union3.
Timeout 300 Print Assumptions ctabF_union_both.
