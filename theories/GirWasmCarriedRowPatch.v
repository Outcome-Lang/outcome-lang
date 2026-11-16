(** * A carried table across a relocation of one of its string fields

    [keep_str] copies one string payload into the gap and patches the row's
    pointer field ([str_patch]). [ctabF_patch] says the table keeps its
    value and every footprint the new payload position respects, given
    that the written bytes avoid the header, the other rows' and fields'
    bytes and every payload of the table. [rY_impl]/[ctabF_impl] move a
    footprint to a smaller region; [ctabF_payload_outs] reads a payload's
    footprint back out of a table's. *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedKeep GirWasmCarriedScan GirWasmCarriedLoadOwn GirWasmFootUnion3.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** ** Footprints to smaller regions *)

Lemma cells_impl : forall (R R' : N -> gv -> Prop) m lim l p,
  (forall q x, R q x -> R' q x) -> cells R m lim p l -> cells R' m lim p l.
Proof.
  intros R R' m lim l. induction l as [|x l IH]; intros p HR H; cbn [cells] in *; [exact H |].
  destruct H as [Hn [Hb [Hx Hl]]]. split; [exact Hn |]. split; [exact Hb |].
  split; [exact (HR _ _ Hx) | exact (IH _ HR Hl)].
Qed.

Lemma cellsO_impl : forall (O O' : N -> gv -> Prop) a b a' b' m l p,
  (forall q k, outs a b q k -> outs a' b' q k) -> (forall q x, O q x -> O' q x) ->
  cellsO O a b m p l -> cellsO O' a' b' m p l.
Proof.
  intros O O' a b a' b' m l. induction l as [|x l IH]; intros p Hab HO H; cbn [cellsO] in *; [exact I |].
  destruct H as [Ho [Hx Hl]]. split; [exact (Hab _ _ Ho) |].
  split; [exact (HO _ _ Hx) | exact (IH _ Hab HO Hl)].
Qed.

Lemma rtyO_impl : forall t a b a' b' m p v,
  (forall q k, outs a b q k -> outs a' b' q k) -> rtyO a b m t p v -> rtyO a' b' m t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe];
    intros a b a' b' m p v Hab H; destruct v; cbn [rtyO] in *; try exact I; auto.
  - destruct H as [O1 O2]. split; auto.
  - destruct l as [|x [|y [|z l]]]; try exact I. destruct H as [H1 H2]. split; eauto.
  - destruct H as [O1 [O2 O3]]. split; [auto |]. split; [auto | eauto].
  - destruct H as [O1 [O2 O3]]. split; [auto |]. split; [auto | eauto].
  - destruct H as [O1 O2]. split; [auto |].
    eapply cellsO_impl; [exact Hab | | exact O2]. intros q x Hx. eapply IHe; eauto.
Qed.

Lemma fldstyO_impl : forall tys a b a' b' m base off l,
  (forall q k, outs a b q k -> outs a' b' q k) -> fldstyO a b m tys base off l -> fldstyO a' b' m tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b a' b' m base off l Hab H;
    destruct l as [|x l]; cbn [fldstyO] in *; try exact I.
  destruct H as [H1 H2]. split; [eapply rtyO_impl; eauto | eauto].
Qed.

Lemma rY_impl : forall t a b a' b' m lim p v,
  (forall q k, outs a b q k -> outs a' b' q k) -> rY a b m lim t p v -> rY a' b' m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b a' b' m lim p v Hab H; destruct v; cbn [rY] in *; try contradiction; try exact I.
  - destruct H as [V O]. split; [exact V | auto].
  - destruct H as [V O]. split; [exact V | auto].
  - destruct H as [V [O1 O2]]. split; [exact V |]. split; auto.
  - revert H. generalize 0. revert l.
    induction IHts as [|t ts Ht Hts IH]; intros l off H; destruct l as [|x l]; cbn [flds] in *; auto.
    destruct H as [Hx Hl]. split; [eapply Ht; eauto | exact (IH _ _ Hl)].
  - destruct H as [[Hb [Hi [E Hx]]] [O1 O2]]. split; [| split; auto].
    split; [exact Hb |]. split; [exact Hi |]. split; [exact E | eapply IHa; eauto].
  - destruct H as [[Hb [Hi [E Hx]]] [O1 O2]]. split; [| split; auto].
    split; [exact Hb |]. split; [exact Hi |]. split; [exact E | eapply IHb; eauto].
  - destruct H as [[Hb Hc] [O1 O2]]. split; [split; [exact Hb |] | split; [auto |]].
    + eapply cells_impl; [| exact Hc]. intros q x Hx. eapply IHe; eauto.
    + eapply cellsO_impl; [exact Hab | | exact O2]. auto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | auto].
    eapply arr_impl; [| exact Hc]. intros q x Hx. eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | auto].
    eapply arr_impl; [| exact Hc]. intros q x Hx. eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | auto].
    eapply arr_impl; [| exact Hc]. intros q x Hx. eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | auto].
    cbn [hdr] in Hc |- *.
    destruct Hc as [E [Hi [Hcap [Hbuf Harr]]]]. split; [exact E |]. split; [exact Hi |].
    split; [exact Hcap |]. split; [exact Hbuf |].
    eapply arr_impl; [| exact Harr]. intros q x Hx. eapply IHe; eauto.
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |]. split; [exact Hf |].
    eapply fldstyO_impl; eauto.
Qed.

Lemma ctabF_impl : forall a b a' b' m lim j tys l,
  (forall q k, outs a b q k -> outs a' b' q k) -> ctabF a b m lim j tys l -> ctabF a' b' m lim j tys l.
Proof.
  intros a b a' b' m lim j tys l Hab H.
  unfold ctabF, fsY in H |- *. rewrite N2Z.id in H |- *.
  destruct H as [Hp H]. split; [exact Hp |]. cbn [hdr] in H |- *.
  destruct H as [E [Hb [Hcap [Hbuf Harr]]]].
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  eapply arr_impl; [| exact Harr]. intros q x Hx. eapply rY_impl; eauto.
Qed.

Lemma fsY_impl : forall a b a' b' m lim t ws v,
  (forall q k, outs a b q k -> outs a' b' q k) -> fsY a b m lim t ws v -> fsY a' b' m lim t ws v.
Proof.
  intros a b a' b' m lim t ws v Hab H. destruct t; cbn [fsY] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [V O]. split; [exact V | auto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. revert Hf. generalize 0%N. revert l.
    induction ts as [|t ts IH]; intros l off H; destruct l as [|x l]; cbn [flds] in *; auto.
    destruct H as [Hx Hl]. split; [eapply rY_impl; eauto | exact (IH _ _ Hl)].
  - destruct H as [[Hp [Hi [E Hx]]] O]. split; [| auto]. split; [exact Hp |]. split; [exact Hi |].
    split; [exact E | eapply rY_impl; eauto].
  - destruct H as [[Hp [Hi [E Hx]]] O]. split; [| auto]. split; [exact Hp |]. split; [exact Hi |].
    split; [exact E | eapply rY_impl; eauto].
  - destruct H as [[Hp Hc] O]. split; [split; [exact Hp |] |].
    + eapply cells_impl; [| exact Hc]. intros q x Hx. eapply rY_impl; eauto.
    + eapply cellsO_impl; [exact Hab | | exact O]. auto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_impl; [| exact Hs]. intros q x Hx. eapply rY_impl; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_impl; [| exact Hs]. intros q x Hx. eapply rY_impl; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_impl; [| exact Hs]. intros q x Hx. eapply rY_impl; eauto.
  - destruct H as [Hp Hh]. split; [exact Hp |]. cbn [hdr] in Hh |- *.
    destruct Hh as [E [Hi [Hcap [Hbuf Harr]]]]. split; [exact E |]. split; [exact Hi |].
    split; [exact Hcap |]. split; [exact Hbuf |].
    eapply arr_impl; [| exact Harr]. intros q x Hx. eapply rY_impl; eauto.
  - destruct H as [Hp [gs [Hr [Hf Ho]]]]. split; [exact Hp |]. exists gs.
    split; [exact Hr |]. split; [exact Hf | eapply fldstyO_impl; eauto].
Qed.

Lemma outs_shrink : forall a b a' b' q k, a <= a' -> b' <= b -> outs a b q k -> outs a' b' q k.
Proof. intros a b a' b' q k Ha Hb H x Lo Hi. destruct (H x Lo Hi); lia. Qed.

Lemma agree_union_grow : forall a b c d a' b' c' d' lim m m',
  a' <= a -> b <= b' -> c' <= c -> d <= d' ->
  agree_union a b c d lim m m' -> agree_union a' b' c' d' lim m m'.
Proof. intros a b c d a' b' c' d' lim m m' H1 H2 H3 H4 Ag x Hx Ha Hc. apply Ag; lia. Qed.

(** ** Row layout *)

Lemma flds_impl_at : forall (R R' : gty -> N -> gv -> Prop) ts p off l,
  (forall i t o x, nth_error ts i = Some t -> nth_error (offsets off ts) i = Some o ->
     nth_error l i = Some x -> R t (p + o) x -> R' t (p + o) x) ->
  flds R ts p off l -> flds R' ts p off l.
Proof.
  intros R R' ts. induction ts as [|t ts IH]; intros p off l HR H;
    destruct l as [|x l]; cbn [flds] in *; auto.
  destruct H as [Hx Hl]. split.
  - exact (HR 0%nat t (up (galign t) off) x eq_refl eq_refl eq_refl Hx).
  - apply (IH p _ l); [| exact Hl]. intros i t' o x' Ei Eo El. exact (HR (S i) t' o x' Ei Eo El).
Qed.

Lemma offsets_ge : forall ts off o, In o (offsets off ts) -> off <= o.
Proof.
  induction ts as [|t ts IH]; intros off o H; cbn [offsets In] in H; [contradiction |].
  pose proof (up_ge (galign t) off (galign_pos t)). destruct H as [<- | H]; [lia |].
  specialize (IH _ _ H). lia.
Qed.

Lemma offsets_disjoint : forall ts off i k ti oi ok,
  (i < k)%nat -> nth_error ts i = Some ti ->
  nth_error (offsets off ts) i = Some oi -> nth_error (offsets off ts) k = Some ok ->
  oi + msize ti <= ok.
Proof.
  induction ts as [|t ts IH]; intros off i k ti oi ok Lt Ei Eo Ek; [destruct i; discriminate |].
  destruct i as [|i]; destruct k as [|k]; try lia; cbn [nth_error offsets] in Ei, Eo, Ek.
  - injection Ei as <-. injection Eo as <-.
    apply (offsets_ge ts (up (galign t) off + msize t) ok). eapply nth_error_In. exact Ek.
  - exact (IH _ i k ti oi ok ltac:(lia) Ei Eo Ek).
Qed.

Lemma nth_error_combine_both : forall {A B} (a : list A) (b : list B) i x y,
  nth_error a i = Some x -> nth_error b i = Some y -> nth_error (combine a b) i = Some (x, y).
Proof.
  intros A B a. induction a as [|u a IH]; intros [|w b] i x y Ha Hb;
    [destruct i; discriminate | destruct i; discriminate | destruct i; discriminate |].
  destruct i as [|i]; cbn in *; [congruence | exact (IH _ _ _ _ Ha Hb)].
Qed.

Lemma str_offs_index : forall tys o, In o (str_offs tys) ->
  exists i, nth_error tys i = Some TStr /\ nth_error (offsets 0 (map ty_gty tys)) i = Some o.
Proof.
  intros tys o H. unfold str_offs in H. apply in_map_iff in H as [[t q] [E H]]. cbn in E. subst q.
  apply filter_In in H as [H T]. destruct t; try discriminate.
  apply In_nth_error in H as [i Hi]. apply nth_error_combine2 in Hi as [Et Eo]. eauto.
Qed.

Lemma index_str_offs : forall tys i o, nth_error tys i = Some TStr ->
  nth_error (offsets 0 (map ty_gty tys)) i = Some o -> In o (str_offs tys).
Proof.
  intros tys i o Et Eo. unfold str_offs. apply in_map_iff. exists (TStr, o).
  split; [reflexivity |]. apply filter_In. split; [| reflexivity].
  eapply nth_error_In. apply nth_error_combine_both; eauto.
Qed.

Lemma field_bound : forall tys i t o,
  nth_error (map ty_gty tys) i = Some t -> nth_error (offsets 0 (map ty_gty tys)) i = Some o ->
  o + msize t <= msize (tab_ty tys).
Proof.
  intros tys i t o Et Eo. pose proof (offsets_field_end _ _ _ _ _ Et Eo) as B.
  pose proof (up_ge 8 (fend (map ty_gty tys) 0) ltac:(discriminate)) as U.
  unfold tab_ty. cbn [msize] in B |- *. unfold fend in *. lia.
Qed.

Lemma flat_field : forall tys i t, forallb flat_col tys = true ->
  nth_error (map ty_gty tys) i = Some t ->
  exists tc, nth_error tys i = Some tc /\ t = ty_gty tc /\ flat_col tc = true.
Proof.
  intros tys i t Flat Et. rewrite nth_error_map in Et.
  destruct (nth_error tys i) as [tc|] eqn:Etc; [| discriminate]. injection Et as <-.
  exists tc. split; [reflexivity |]. split; [reflexivity |].
  rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In. exact Etc.
Qed.

(** ** Frames for a flat field and a flat row *)

Lemma rY_field_frame : forall tc a b m m' lim A v,
  flat_col tc = true -> rY a b m lim (ty_gty tc) A v ->
  (forall x, A <= x < A + msize (ty_gty tc) -> m' x = m x) ->
  (tc = TStr -> forall x, ldN m A <= x < ldN m A + Z.to_N (ld m (A + 4) 4) -> m' x = m x) ->
  rY a b m' lim (ty_gty tc) A v.
Proof.
  intros tc a b m m' lim A v F H Hb Hp.
  destruct tc; try discriminate; cbn [ty_gty msize rY] in *; destruct v; try contradiction.
  - exact I.
  - destruct H as [[Hi E] O]. split; [| exact O]. split; [exact Hi |].
    rewrite <- E. apply ld_ext. intros x Hx. apply Hb. lia.
  - destruct H as [[Hr [Hi E]] O]. split; [| exact O]. split; [exact Hr |]. split; [exact Hi |].
    rewrite <- E. apply ld_ext. intros x Hx. apply Hb. lia.
  - destruct H as [[Hi [[Hs Hr] E]] [O1 O2]].
    assert (E0 : ldN m' A = ldN m A).
    { unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hb. lia. }
    assert (E4 : ld m' (A + 4) 4 = ld m (A + 4) 4).
    { apply ld_ext. intros x Hx. apply Hb. lia. }
    rewrite E0, E4. split; [| split; [exact O1 | exact O2]].
    split; [exact Hi |]. split; [| exact E]. split; [exact Hs |].
    rewrite <- Hr. apply read_bytes_ext. intros x Hx. apply Hp; [reflexivity |].
    rewrite E, ZN_nat. lia.
Qed.

Lemma rY_row_frame : forall tys a b m m' lim A v,
  forallb flat_col tys = true -> rY a b m lim (tab_ty tys) A v ->
  (forall x, A <= x < A + msize (tab_ty tys) -> m' x = m x) ->
  (forall o, In o (str_offs tys) -> forall x,
     ldN m (A + o) <= x < ldN m (A + o) + Z.to_N (ld m (A + o + 4) 4) -> m' x = m x) ->
  rY a b m' lim (tab_ty tys) A v.
Proof.
  intros tys a b m m' lim A v Flat H Hb Hp. unfold tab_ty in H |- *.
  destruct v; cbn [rY] in H |- *; try contradiction.
  eapply flds_impl_at; [| exact H]. intros i t o x Ei Eo Ex Hx.
  pose proof (field_bound tys i t o Ei Eo) as B.
  destruct (flat_field tys i t Flat Ei) as [tc [Etc [-> Ftc]]].
  apply (rY_field_frame tc a b m m' lim); [exact Ftc | exact Hx | |].
  - intros y Hy. apply Hb. lia.
  - intros Es y Hy. subst tc. apply (Hp o); [eapply index_str_offs; eauto | exact Hy].
Qed.

(** The patched row: one string field relocated to [d], the bytes copied. *)
Lemma rY_row_patch : forall tys a b m lim A v o d n,
  forallb flat_col tys = true -> rY a b m lim (tab_ty tys) A v -> In o (str_offs tys) ->
  n = Z.to_N (ld m (A + o + 4) 4) ->
  (d + n <= A \/ A + msize (tab_ty tys) <= d) ->
  (forall o', In o' (str_offs tys) -> forall x,
     ldN m (A + o') <= x < ldN m (A + o') + Z.to_N (ld m (A + o' + 4) 4) ->
     (x < A + o \/ A + o + 4 <= x) /\ (x < d \/ d + n <= x)) ->
  outs a b d n -> d + n <= lim -> d < 2 ^ 32 ->
  rY a b (str_patch m (A + o) d (ldN m (A + o)) n) lim (tab_ty tys) A v.
Proof.
  intros tys a b m lim A v o d n Flat H Ho En Dis Pay Od Lim Rd.
  destruct (str_offs_index tys o Ho) as [k0 [Ek0 Eo0]].
  pose proof (str_offs_bound tys o Ho) as Ob. fold (tab_ty tys) in Ob.
  unfold tab_ty in H |- *. destruct v; cbn [rY] in H |- *; try contradiction.
  eapply flds_impl_at; [| exact H]. intros i t oi x Ei Eo Ex Hx.
  pose proof (field_bound tys i t oi Ei Eo) as B.
  destruct (flat_field tys i t Flat Ei) as [tc [Etc [-> Ftc]]].
  destruct (Nat.eq_dec i k0) as [-> | Ne].
  - rewrite Ek0 in Etc. injection Etc as <-. rewrite Eo0 in Eo. injection Eo as <-.
    cbn [ty_gty rY] in Hx |- *. destruct x; try contradiction.
    destruct Hx as [[Hi [Hs E]] [O1 O2]].
    assert (Ln : n = N.of_nat (String.length s)) by (rewrite En, E, ZN_nat; reflexivity).
    clear En. subst n.
    assert (R : rmem m lim YS (A + o) (GS s)) by (split; [exact Hi |]; split; [exact Hs | exact E]).
    pose proof (str_patch_string m lim lim (A + o) d s R ltac:(unfold inb in Hi; lia) Lim Rd ltac:(lia)) as R'.
    destruct R' as [Hi' [Hs' E']]. rewrite str_patch_pointer in Hs' by exact Rd.
    split; [split; [exact Hi' |]; split; [rewrite str_patch_pointer by exact Rd; exact Hs' |] |].
    + exact E'.
    + split; [exact O1 |]. rewrite str_patch_pointer by exact Rd. exact Od.
  - assert (Far : forall y, A + oi <= y < A + oi + msize (ty_gty tc) -> y < A + o \/ A + o + 4 <= y).
    { intros y Hy. destruct (Nat.lt_ge_cases i k0) as [Lt | Ge].
      - pose proof (offsets_disjoint _ _ _ _ _ _ _ Lt Ei Eo Eo0). lia.
      - assert (Gt : (k0 < i)%nat) by lia.
        assert (Ek0' : nth_error (map ty_gty tys) k0 = Some YS) by (rewrite nth_error_map, Ek0; reflexivity).
        pose proof (offsets_disjoint _ _ _ _ _ _ _ Gt Ek0' Eo0 Eo) as D. cbn [msize] in D. lia. }
    apply (rY_field_frame tc a b m _ lim); [exact Ftc | exact Hx | |].
    + intros y Hy. apply str_patch_out; [exact (Far y Hy) | lia].
    + intros Es y Hy. subst tc.
      assert (Hoi : In oi (str_offs tys)) by (eapply index_str_offs; eauto).
      destruct (Pay oi Hoi y Hy) as [P1 P2].
      apply str_patch_out; assumption.
Qed.

(** ** The whole table *)

Lemma elems_impl_at : forall (R R' : N -> gv -> Prop) sz l p,
  (forall i x, nth_error l i = Some x -> R (p + N.of_nat i * sz) x -> R' (p + N.of_nat i * sz) x) ->
  elems R sz p l -> elems R' sz p l.
Proof.
  intros R R' sz l. induction l as [|x l IH]; intros p HR H; cbn [elems] in *; [exact I |].
  destruct H as [Hx Hl]. split.
  - specialize (HR 0%nat x eq_refl). rewrite N.mul_0_l, N.add_0_r in HR. exact (HR Hx).
  - apply IH; [| exact Hl]. intros i y Ei Hy.
    specialize (HR (S i) y Ei). rewrite Nat2N.inj_succ, N.mul_succ_l in HR.
    replace (p + (N.of_nat i * sz + sz)) with (p + sz + N.of_nat i * sz) in HR by lia. exact (HR Hy).
Qed.

Lemma row_le : forall i k sz, (i < k)%nat -> N.of_nat i * sz + sz <= N.of_nat k * sz.
Proof. intros i k sz H. rewrite <- N.mul_succ_l. apply N.mul_le_mono_r. lia. Qed.

Lemma ctabF_payload_outs : forall a b m lim j tys rows i o,
  ctabF a b m lim j tys rows -> (i < List.length rows)%nat -> In o (str_offs tys) ->
  let a' := ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tys) + o in
  outs a b (ldN m a') (Z.to_N (ld m (a' + 4) 4)) /\ outs a b a' 8.
Proof.
  intros a b m lim j tys rows i o H Hi Ho. cbv zeta.
  unfold ctabF, fsY in H. rewrite N2Z.id in H. destruct H as [_ H]. cbn [hdr] in H.
  destruct H as [_ [_ [_ [_ [_ [_ El]]]]]].
  destruct (nth_error rows i) as [v|] eqn:Ev; [| apply nth_error_None in Ev; lia].
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ El Ev) as R.
  destruct (row_string_field _ _ _ _ _ _ _ _ R Ho) as [txt [[_ [_ E]] [O1 O2]]].
  rewrite E, ZN_nat. split; [exact O2 | exact O1].
Qed.

(** [keep_str]'s successful branch on table [j]'s row [i], string field [o]:
    every footprint the new payload position [d, d+n) respects survives. *)
Lemma ctabF_patch : forall a b m lim j tys rows i o A d n,
  forallb flat_col tys = true -> ctabF a b m lim j tys rows ->
  (i < List.length rows)%nat -> In o (str_offs tys) ->
  A = ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tys) ->
  n = Z.to_N (ld m (A + o + 4) 4) ->
  (A + o + 4 <= tab_hdr j \/ tab_hdr j + 12 <= A + o) ->
  (d + n <= tab_hdr j \/ tab_hdr j + 12 <= d) ->
  (d + n <= ldN m (tab_hdr j) \/
    ldN m (tab_hdr j) + N.of_nat (List.length rows) * msize (tab_ty tys) <= d) ->
  (forall i' o' x, (i' < List.length rows)%nat -> In o' (str_offs tys) ->
     let a' := ldN m (tab_hdr j) + N.of_nat i' * msize (tab_ty tys) + o' in
     ldN m a' <= x < ldN m a' + Z.to_N (ld m (a' + 4) 4) ->
     (x < A + o \/ A + o + 4 <= x) /\ (x < d \/ d + n <= x)) ->
  outs a b d n -> d + n <= lim -> d < 2 ^ 32 ->
  ctabF a b (str_patch m (A + o) d (ldN m (A + o)) n) lim j tys rows.
Proof.
  intros a b m lim j tys rows i o A d n Flat H Hi Ho EA En Fh Dh Dr Pay Od Lim Rd.
  set (m' := str_patch m (A + o) d (ldN m (A + o)) n).
  pose proof (str_offs_bound tys o Ho) as Ob. fold (tab_ty tys) in Ob.
  set (sz := msize (tab_ty tys)) in *.
  set (P := ldN m (tab_hdr j)) in *.
  assert (Hd : forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x).
  { intros x Hx. apply str_patch_out; lia. }
  unfold ctabF, fsY in H |- *. rewrite N2Z.id in H |- *.
  destruct H as [Hp H]. split; [exact Hp |]. cbn [hdr] in H |- *.
  assert (E0 : ldN m' (tab_hdr j) = P).
  { unfold P, ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E4 : ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  rewrite E0, E4, E8. destruct H as [E [Hb [Hcap [Hbuf [Hc [Hin Harr]]]]]].
  fold sz P in Hbuf, Hc, Hin, Harr |- *.
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  split; [exact Hc |]. split; [exact Hin |].
  eapply elems_impl_at; [| exact Harr]. intros i' v Ev Hv.
  assert (Hi' : (i' < List.length rows)%nat) by (apply nth_error_Some; congruence).
  pose proof (row_le i' (List.length rows) sz Hi') as Le'.
  pose proof (row_le i (List.length rows) sz Hi) as Le.
  destruct (Nat.eq_dec i' i) as [-> | Ne].
  - rewrite <- EA in Hv |- *. unfold m'.
    apply (rY_row_patch tys a b m lim A v o d n Flat Hv Ho En); [lia | | exact Od | exact Lim | exact Rd].
    intros o' Ho' x Hx. rewrite EA in Hx. exact (Pay i o' x Hi Ho' Hx).
  - apply (rY_row_frame tys a b m m' lim); [exact Flat | exact Hv | |].
    + intros x Hx. unfold m'. apply str_patch_out; [| lia].
      destruct (Nat.lt_ge_cases i' i) as [Lt | Ge].
      * pose proof (row_le i' i sz Lt). lia.
      * assert (Gt : (i < i')%nat) by lia. pose proof (row_le i i' sz Gt). lia.
    + intros o' Ho' x Hx. unfold m'. destruct (Pay i' o' x Hi' Ho' Hx) as [P1 P2].
      apply str_patch_out; assumption.
Qed.

(** ** A smaller limit, when every byte read lies below it *)

Lemma rY_field_lim : forall tc a b m lim lim' A v,
  flat_col tc = true -> rY a b m lim (ty_gty tc) A v -> A + msize (ty_gty tc) <= lim' ->
  (tc = TStr -> ldN m A + Z.to_N (ld m (A + 4) 4) <= lim') ->
  rY a b m lim' (ty_gty tc) A v.
Proof.
  intros tc a b m lim lim' A v F H Hb Hp.
  destruct tc; try discriminate; cbn [ty_gty msize rY] in *; destruct v; try contradiction.
  - exact I.
  - destruct H as [[Hi E] O]. split; [| exact O]. split; [unfold inb; lia | exact E].
  - destruct H as [[Hr [Hi E]] O]. split; [| exact O]. split; [exact Hr |]. split; [unfold inb; lia | exact E].
  - destruct H as [[Hi [[Hs Hr] E]] [O1 O2]]. specialize (Hp eq_refl). rewrite E, ZN_nat in Hp.
    split; [| split; [exact O1 | exact O2]].
    split; [unfold inb; lia |]. split; [| exact E]. split; [unfold inb; lia | exact Hr].
Qed.

Lemma rY_row_lim : forall tys a b m lim lim' A v,
  forallb flat_col tys = true -> rY a b m lim (tab_ty tys) A v ->
  A + msize (tab_ty tys) <= lim' ->
  (forall o, In o (str_offs tys) -> ldN m (A + o) + Z.to_N (ld m (A + o + 4) 4) <= lim') ->
  rY a b m lim' (tab_ty tys) A v.
Proof.
  intros tys a b m lim lim' A v Flat H Hb Hp. unfold tab_ty in H |- *.
  destruct v; cbn [rY] in H |- *; try contradiction.
  eapply flds_impl_at; [| exact H]. intros i t o x Ei Eo Ex Hx.
  pose proof (field_bound tys i t o Ei Eo) as B.
  destruct (flat_field tys i t Flat Ei) as [tc [Etc [-> Ftc]]].
  apply (rY_field_lim tc a b m lim lim'); [exact Ftc | exact Hx | lia |].
  intros Es. subst tc. exact (Hp o (index_str_offs tys i o Etc Eo)).
Qed.

Lemma ctabF_lim : forall a b m lim lim' j tys l,
  forallb flat_col tys = true -> ctabF a b m lim j tys l ->
  tab_hdr j + 12 <= lim' ->
  ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= lim' ->
  (forall i o, (i < List.length l)%nat -> In o (str_offs tys) ->
     let a' := ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tys) + o in
     ldN m a' + Z.to_N (ld m (a' + 4) 4) <= lim') ->
  ctabF a b m lim' j tys l.
Proof.
  intros a b m lim lim' j tys l Flat H Hh Hc Hp.
  unfold ctabF, fsY in H |- *. rewrite N2Z.id in H |- *.
  destruct H as [Hp32 H]. split; [exact Hp32 |]. cbn [hdr] in H |- *.
  destruct H as [E [Hb [Cap [Buf [[Cnt C32] [Ib Harr]]]]]].
  assert (Mc : msize (tab_ty tys) * N.of_nat (List.length l) <=
    msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4)).
  { apply N.mul_le_mono_l. lia. }
  split; [exact E |]. split; [unfold inb; lia |]. split; [exact Cap |]. split; [unfold inb; lia |].
  split; [split; [exact Cnt | exact C32] |]. split; [unfold inb; lia |].
  eapply elems_impl_at; [| exact Harr]. intros i v Ev Hv.
  assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
  pose proof (row_le i (List.length l) (msize (tab_ty tys)) Hi) as R.
  apply (rY_row_lim tys a b m lim lim'); [exact Flat | exact Hv | lia |].
  intros o Ho. exact (Hp i o Hi Ho).
Qed.

Timeout 300 Print Assumptions ctabF_lim.
Timeout 300 Print Assumptions elems_impl_at.
Timeout 300 Print Assumptions ctabF_payload_outs.
Timeout 300 Print Assumptions ctabF_patch.
Timeout 300 Print Assumptions rY_impl.
Timeout 300 Print Assumptions ctabF_impl.
Timeout 300 Print Assumptions flds_impl_at.
Timeout 300 Print Assumptions offsets_disjoint.
Timeout 300 Print Assumptions rY_field_frame.
Timeout 300 Print Assumptions rY_row_frame.
Timeout 300 Print Assumptions rY_row_patch.
