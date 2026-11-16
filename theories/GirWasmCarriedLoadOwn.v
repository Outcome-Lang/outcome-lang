(** * Ownership at the load header-installation boundary

    Value correctness alone does not distinguish two arrays with the same
    contents.  This file consumes byte-copy provenance and disjoint result
    buffers.  Shared string payloads in the input snapshot remain allowed.
    Acquiring these facts from the generated load's list PArr calls is a
    separate execution obligation; no such instance is assumed here. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFootUnion GirWasmCarried GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedLayout GirWasmCarriedFinish GirWasmCarriedLoad GirWasmTick
  GirWasmCarriedOwn WasmRows WasmMerge WasmMergeV WasmRowOrigin WasmRowFoot.
From OC Require Import Static GirWasmCons GirWasmCarriedScan GirWasmCarriedIns.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** Unlike rY_inline_reloc, this rule accepts a destination on either side
    of the protected interval.  This matters for earlier AND later tables. *)
Section RelocateOutside.
  Variables (a b : N) (m0 m1 : N -> byte) (hp lim : N).
  Hypothesis Same : same_below hp m0 m1.
  Hypothesis Bound : hp <= lim.

  Lemma fields_reloc_out : forall ts,
    Forall (fun t => forall src dst v,
      rY a b m0 hp t src v ->
      (forall j, j < msize t -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + msize t <= lim -> outs a b dst (msize t) ->
      rY a b m1 lim t dst v) ts ->
    forall off src dst l,
      flds (rY a b m0 hp) ts src off l ->
      (forall j, off <= j < fend ts off -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + fend ts off <= lim -> outs a b dst (fend ts off) ->
      flds (rY a b m1 lim) ts dst off l.
  Proof.
    intros ts H. induction H as [|t ts Ht Hts IH]; intros off src dst l R Copy B O;
      destruct l as [|v l]; cbn [flds] in *; try contradiction; try exact I.
    destruct R as [Rv Rl]. cbn [fend fold_left] in Copy, B, O.
    fold (fend ts (up (galign t) off + msize t)) in Copy, B, O.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as End.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    split.
    - apply (Ht (src + up (galign t) off) (dst + up (galign t) off) v Rv).
      + intros j Hj Hh. rewrite <- !N.add_assoc. apply Copy; lia.
      + lia.
      + eapply outs_sub; [| | exact O]; lia.
    - apply (IH _ src dst l Rl); [| exact B | exact O].
      intros j Hj Hh. apply Copy; lia.
  Qed.

  Theorem rY_inline_reloc_out : forall t, inline_tree t = true ->
    forall src dst v, rY a b m0 hp t src v ->
    (forall j, j < msize t -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
    dst + msize t <= lim -> outs a b dst (msize t) -> rY a b m1 lim t dst v.
  Proof.
    intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
      intros It src dst v R Copy B O; cbn [inline_tree] in It; try discriminate;
      destruct v; cbn [rY] in R |- *; try contradiction; try exact I.
    - destruct R as [R _]. split; [| exact O].
      exact (field_reloc m0 m1 hp lim Same Bound YB src dst (GB b0) eq_refl R Copy B).
    - destruct R as [R _]. split; [| exact O].
      exact (field_reloc m0 m1 hp lim Same Bound YI src dst (GI n) eq_refl R Copy B).
    - destruct R as [R [_ Payload]]. split.
      + exact (field_reloc m0 m1 hp lim Same Bound YS src dst (GS s) eq_refl R Copy B).
      + split; [exact O |].
        assert (E : ldN m1 dst = ldN m0 src).
        { pose proof (proj1 R) as Ib. unfold inb in Ib.
          unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Copy; cbn [msize] in *; lia. }
        rewrite E. exact Payload.
    - pose proof (msize_YT_fend ts) as Sz.
      apply (fields_reloc_out ts) with (src := src) (off := 0).
      + apply Forall_forall. intros t Hin.
        exact (proj1 (Forall_forall _ _) IHts t Hin (proj1 (forallb_forall _ _) It t Hin)).
      + exact R.
      + intros j Hj Hh. apply Copy; lia.
      + lia.
      + eapply outs_sub; [| | exact O]; lia.
  Qed.
End RelocateOutside.

(** The output buffer, rather than its address relative to b, supplies the
    destination frame.  The source predicate retains string provenance. *)
Theorem copied_array_fsY_out : forall a b m0 m1 hp lim t p c l,
  inline_tree t = true -> hp <= lim -> same_below hp m0 m1 ->
  rflat m1 lim (YA t) [V32 p; V32 c] (GA l) ->
  outs a b (Z.to_N p) (msize t * N.of_nat (List.length l)) ->
  elems (RowOrigin.good (origin := rY a b m0 hp t) t m0 hp m1)
    (msize t) (Z.to_N p) l ->
  fsY a b m1 lim (YA t) [V32 p; V32 c] (GA l).
Proof.
  intros a b m0 m1 hp lim t p c l It B Same [P [C [Count [Ib _]]]] Out Copies.
  split; [exact P |]. split; [exact C |]. split; [exact Count |]. split; [exact Ib |].
  clear P C Count c.
  revert p Ib Out Copies. induction l as [|v l IH]; intros p Ib Out Copies; cbn [elems] in *; [exact I |].
  destruct Copies as [[src [R [F Copy]]] Rest].
  assert (Size : msize t * N.of_nat (List.length (v :: l)) =
    msize t + msize t * N.of_nat (List.length l)).
  { cbn [List.length]. rewrite Nat2N.inj_succ, N.mul_succ_r. lia. }
  unfold inb in Ib. rewrite Size in Ib, Out.
  split.
  - apply (rY_inline_reloc_out a b m0 m1 hp lim Same B t It src _ v F Copy).
    + lia.
    + eapply outs_sub; [| | exact Out]; lia.
  - specialize (IH (Z.of_N (Z.to_N p + msize t))). rewrite N2Z.id in IH.
    apply IH; [unfold inb; lia | | exact Rest].
    eapply outs_sub; [| | exact Out]; lia.
Qed.

Lemma tab_ty_inline : forall tys, forallb GirWasm.flat_col tys = true ->
  inline_tree (tab_ty tys) = true.
Proof.
  intros tys Flat. unfold tab_ty. cbn [inline_tree].
  rewrite forallb_forall in Flat |- *. intros t Hin.
  apply in_map_iff in Hin as [u [<- Hin]]. specialize (Flat u Hin).
  destruct u; try discriminate; reflexivity.
Qed.

(** Installing a count-sized array as a table does not alter its row
    interpretation.  Headers are exempt in ctabF, so their equations are
    explicit.  The source footprint must exclude the header writes. *)
Lemma load_array_headerF : forall a b m m' lim nt j tys p c l,
  forallb GirWasm.flat_col tys = true ->
  tab_hdr j + 12 <= lim -> lim < 2 ^ 32 ->
  agree_out tab_base (heap_base nt) lim m m' ->
  fsY tab_base (heap_base nt) m lim (YA (tab_ty tys)) [V32 p; V32 c] (GA l) ->
  fsY a b m lim (YA (tab_ty tys)) [V32 p; V32 c] (GA l) ->
  ldN m' (tab_hdr j) = Z.to_N p -> ld m' (tab_hdr j + 4) 4 = c ->
  ld m' (tab_hdr j + 8) 4 = c -> ctabF a b m' lim j tys l.
Proof.
  intros a b m m' lim nt j tys p c l Flat Hdr U32 Ag F H E0 E4 E8.
  assert (H' : fsY a b m' lim (YA (tab_ty tys)) [V32 p; V32 c] (GA l)).
  { eapply fsY_union_left; [cbn [yfree]; apply tab_ty_yfree; exact Flat | | exact H | exact F].
    intros x Hx _ Oh. exact (Ag x Hx Oh). }
  destruct H' as [P [C [[Ec C32] [Ib Rows]]]].
  unfold ctabF. cbn [fsY]. split; [unfold tab_hdr, tab_base in *; lia |].
  rewrite N2Z.id. cbn [hdr]. split; [reflexivity |]. split; [exact Hdr |].
  rewrite E0, E4, E8. split; [lia |]. split; [rewrite Ec, ZN_nat; exact Ib |].
  split; [auto | auto].
Qed.

Timeout 300 Print Assumptions fields_reloc_out.
Timeout 300 Print Assumptions rY_inline_reloc_out.
Timeout 300 Print Assumptions copied_array_fsY_out.
Timeout 300 Print Assumptions tab_ty_inline.
Timeout 300 Print Assumptions load_array_headerF.

(** A trace certificate before the final header stores: every result row
    is a byte copy of a header-safe row in the original input snapshot.
    p/c are the result descriptors, not postulated table ownership. *)
Definition load_copies (sts : list (list ty)) (rows : list (list gv))
    (m0 m : N -> byte) (hp0 hp : N) (p c : nat -> Z) : Prop :=
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    rflat m hp (YA (tab_ty tys)) [V32 (p j); V32 (c j)] (GA l) /\
    hp0 <= Z.to_N (p j) /\
    elems (RowOrigin.good
      (origin := rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 m) (msize (tab_ty tys)) (Z.to_N (p j)) l.

Definition load_buffers_separate (sts : list (list ty)) (p c : nat -> Z) : Prop :=
  forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
    Z.to_N (p i) + msize (tab_ty ti) * Z.to_N (c i) <= Z.to_N (p j) \/
    Z.to_N (p j) + msize (tab_ty tj) * Z.to_N (c j) <= Z.to_N (p i).

Definition load_headers (sts : list (list ty)) (m : N -> byte) (p c : nat -> Z) : Prop :=
  forall j tys, nth_error sts j = Some tys ->
    ldN m (tab_hdr j) = Z.to_N (p j) /\
    ld m (tab_hdr j + 4) 4 = c j /\ ld m (tab_hdr j + 8) 4 = c j.

Lemma load_headers_meta : forall sts m p c,
  load_headers sts m p c -> forall j tys, nth_error sts j = Some tys ->
  cbuf m j = Z.to_N (p j) /\
  cend m j tys = Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j).
Proof.
  intros sts m p c H j tys Ej. destruct (H j tys Ej) as [E0 [_ E8]].
  unfold cend, cbuf. rewrite E0, E8. auto.
Qed.

(** This is the non-aliasing part missing from load_sound_foot.  No
    ownership assertion occurs in its hypotheses.  The execution proof
    must still provide Copies and Separate, for its actual PArr calls. *)
Theorem load_copies_cown : forall sts rows m0 m mf hp0 hp p c,
  List.length rows = List.length sts -> forallb (forallb GirWasm.flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  same_below hp0 m0 m -> agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  load_copies sts rows m0 m hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts mf p c -> cown sts rows mf hp.
Proof.
  intros sts rows m0 m mf hp0 hp p c Len Flat Hb B U32 Same Ag Copies Separate Headers.
  assert (Types : forall j tys, nth_error sts j = Some tys ->
    forallb GirWasm.flat_col tys = true).
  { intros j tys Ej. exact (proj1 (forallb_forall _ _) Flat tys (nth_error_In _ _ Ej)). }
  assert (Rows : forall j tys, nth_error sts j = Some tys ->
    exists l, nth_error rows j = Some l).
  { intros j tys Ej. destruct (nth_error rows j) as [l|] eqn:El; [eauto |].
    apply nth_error_None in El.
    assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  assert (Meta : forall j tys, nth_error sts j = Some tys ->
    cbuf mf j = Z.to_N (p j) /\
    cend mf j tys = Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j)).
  { exact (load_headers_meta sts mf p c Headers). }
  assert (Bounds : forall j tys, nth_error sts j = Some tys ->
    hp0 <= cbuf mf j /\ cbuf mf j <= cend mf j tys /\ cend mf j tys <= hp).
  { intros j tys Ej. destruct (Rows j tys Ej) as [l El].
    destruct (Copies j tys l Ej El) as [R [Start _]].
    destruct R as [_ [_ [[Count _] [Ib _]]]].
    destruct (Meta j tys Ej) as [E0 E8]. rewrite E0, E8, Count, ZN_nat.
    unfold inb in Ib. lia. }
  assert (Header : forall j tys, nth_error sts j = Some tys -> tab_hdr j + 12 <= hp).
  { intros j tys Ej. assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
    unfold heap_base, tab_hdr, tab_base in *. lia. }
  assert (ArrayF : forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    fsY tab_base (heap_base (List.length sts)) m hp (YA (tab_ty tys))
      [V32 (p j); V32 (c j)] (GA l)).
  { intros j tys l Ej El. destruct (Copies j tys l Ej El) as [R [Start Origin]].
    eapply copied_array_fsY_out; [apply tab_ty_inline; exact (Types j tys Ej) |
      exact B | exact Same | exact R | | exact Origin].
    apply outs_above. lia. }
  assert (BufferOut : forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
    outs (cbuf mf i) (cend mf i ti) (cbuf mf j) (cend mf j tj - cbuf mf j)).
  { intros i j ti tj Ei Ej Ne. destruct (Meta i ti Ei) as [I0 I8].
    destruct (Meta j tj Ej) as [J0 J8]. rewrite I0, I8, J0, J8.
    pose proof (Separate i j ti tj Ei Ej Ne) as Disjoint. unfold outs. intros x Hx. lia. }
  split.
  - intros j tys l Ej El. destruct (Headers j tys Ej) as [E0 [E4 E8]].
    exact (load_array_headerF _ _ m mf hp (List.length sts) j tys (p j) (c j) l
      (Types j tys Ej) (Header j tys Ej) U32 Ag (ArrayF j tys l Ej El)
      (ArrayF j tys l Ej El) E0 E4 E8).
  - split.
    + intros j tys Ej. apply outs_above. pose proof (Bounds j tys Ej). lia.
    + split; [exact BufferOut |]. intros i j ti tj l Ei Ej El Ne.
      destruct (Copies j tj l Ej El) as [R [Start Origin]].
      destruct (Headers j tj Ej) as [E0 [E4 E8]].
      apply (load_array_headerF _ _ m mf hp (List.length sts) j tj (p j) (c j) l
        (Types j tj Ej) (Header j tj Ej) U32 Ag (ArrayF j tj l Ej El)); [| exact E0 | exact E4 | exact E8].
      eapply copied_array_fsY_out; [apply tab_ty_inline; exact (Types j tj Ej) |
        exact B | exact Same | exact R | |].
      * destruct (Meta j tj Ej) as [J0 J8].
        pose proof (BufferOut i j ti tj Ei Ej Ne) as O.
        rewrite J0, J8 in O.
        destruct R as [_ [_ [[Count _] _]]]. rewrite Count, ZN_nat in O.
        replace (Z.to_N (p j) + msize (tab_ty tj) * N.of_nat (List.length l) - Z.to_N (p j))
          with (msize (tab_ty tj) * N.of_nat (List.length l)) in O by lia. exact O.
      * eapply elems_impl; [| exact Origin]. intros dst v [src [Rs [_ Copy]]].
        exists src. split; [exact Rs |]. split; [| exact Copy].
        apply rmem_rY_below; [pose proof (Bounds i ti Ei); lia | exact Rs].
Qed.

(** Direct composition with load_sound's cinv conclusion.  Copies and
    Separate are deliberately visible until the generated-load trace is
    proved; this is not named load_genh_owned or step_sound. *)
Corollary cinv_owned_load_copies : forall M sts rows g mf m0 m hp0 hp p c,
  cinv M sts rows g mf -> nth_error g 1 = Some (V32 (Z.of_N hp)) ->
  forallb (forallb GirWasm.flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  same_below hp0 m0 m ->
  agree_out tab_base (heap_base (List.length sts)) hp m (mem_bytes mf) ->
  load_copies sts rows m0 m hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts (mem_bytes mf) p c -> cinv_owned M sts rows g mf.
Proof.
  intros M sts rows g mf m0 m hp0 hp p c C Eg Flat Hb B U32 Same Ag Copies Separate Headers.
  split; [exact C |]. exists hp. split; [exact Eg |].
  destruct C as (h & h1 & tail & _ & _ & _ & _ & Len & _).
  exact (load_copies_cown sts rows m0 m (mem_bytes mf) hp0 hp p c Len Flat Hb B U32
    Same Ag Copies Separate Headers).
Qed.

Timeout 300 Print Assumptions load_headers_meta.
Timeout 300 Print Assumptions load_copies_cown.
Timeout 300 Print Assumptions cinv_owned_load_copies.

(** The insertion precondition also excludes a table's OWN capacity from
    its string payloads.  cown intentionally does not imply that fact.
    Byte-copy provenance from the original input snapshot does. *)
Lemma row_string_field : forall a b m hp tys src v o,
  rY a b m hp (tab_ty tys) src v -> In o (str_offs tys) ->
  exists txt, rY a b m hp YS (src + o) (GS txt).
Proof.
  intros a b m hp tys src v o R O.
  unfold str_offs in O. apply in_map_iff in O as [[t q] [E H]]. cbn in E. subst q.
  apply filter_In in H as [H T]. destruct t; try discriminate.
  apply In_nth_error in H as [i Hi]. apply nth_error_combine2 in Hi as [Et Eo].
  assert (Em : nth_error (map ty_gty tys) i = Some YS).
  { rewrite nth_error_map, Et. reflexivity. }
  destruct v; cbn [tab_ty rY] in R; try contradiction.
  destruct (flds_nth _ _ _ _ _ _ _ _ R Em Eo) as [v [Ev Rv]].
  destruct v; try contradiction. exists s. exact Rv.
Qed.

Lemma copied_row_payloads : forall (sts : list (list ty)) tys m0 m mf hp0 hp dst v,
  RowOrigin.good
    (origin := rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys))
    (tab_ty tys) m0 hp0 m dst v ->
  heap_base (List.length sts) <= dst -> dst + msize (tab_ty tys) <= hp ->
  agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  forall o, In o (str_offs tys) ->
    let p := ldN mf (dst + o) in let n := Z.to_N (ld mf (dst + o + 4) 4) in
    p + n <= hp0 /\ outs tab_base (heap_base (List.length sts)) p n.
Proof.
  intros sts tys m0 m mf hp0 hp dst v [src [R [F Copy]]] D B Ag o Ho.
  pose proof (str_offs_bound tys o Ho) as Off. fold (tab_ty tys) in Off.
  destruct (row_string_field _ _ _ _ _ _ _ _ F Ho) as [txt [[Ib [[Str Eq] Len]] [_ Payload]]].
  unfold inb in Ib, Str.
  assert (Bytes : forall j, j < 8 -> mf (dst + o + j) = m0 (src + o + j)).
  { intros j Hj. rewrite Ag; [| lia | right; lia].
    rewrite <- !N.add_assoc. apply Copy; lia. }
  assert (E0 : ldN mf (dst + o) = ldN m0 (src + o)).
  { unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Bytes. lia. }
  assert (E4 : ld mf (dst + o + 4) 4 = ld m0 (src + o + 4) 4).
  { apply ld_shift. intros j Hj.
    replace (dst + o + 4 + j) with (dst + o + (4 + j)) by lia.
    replace (src + o + 4 + j) with (src + o + (4 + j)) by lia.
    apply Bytes. lia. }
  cbv zeta. rewrite E0, E4, Len, ZN_nat. split; [exact Str | exact Payload].
Qed.

Theorem load_copies_payloads : forall sts rows m0 m mf hp0 hp p c,
  heap_base (List.length sts) <= hp0 ->
  agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  load_copies sts rows m0 m hp0 hp p c -> load_headers sts mf p c ->
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    ins_payloads_out mf j tys (List.length l).
Proof.
  intros sts rows m0 m mf hp0 hp p c Hb Ag Copies Headers j tys l Ej El.
  destruct (Copies j tys l Ej El) as [R [Start Origin]].
  destruct R as [_ [_ [_ [Ib _]]]]. unfold inb in Ib.
  destruct (Headers j tys Ej) as [E0 [E4 E8]].
  assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  intros i o x Hi Ho. cbv zeta.
  destruct (nth_error l i) as [v|] eqn:Ei; [| apply nth_error_None in Ei; lia].
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ Origin Ei) as Row.
  replace (N.of_nat i * msize (tab_ty tys)) with (msize (tab_ty tys) * N.of_nat i) in Row by apply N.mul_comm.
  assert (Mul : msize (tab_ty tys) * N.of_nat i + msize (tab_ty tys) <=
    msize (tab_ty tys) * N.of_nat (List.length l)).
  { rewrite <- N.mul_succ_r. apply N.mul_le_mono_l. lia. }
  destruct (copied_row_payloads sts tys m0 m mf hp0 hp
    (Z.to_N (p j) + msize (tab_ty tys) * N.of_nat i) v Row ltac:(lia) ltac:(lia) Ag o Ho) as [Payload O].
  rewrite E0. intros Hx. unfold ins_write. rewrite E0.
  intros [Wh|Wb].
  - specialize (O x ltac:(lia)). unfold heap_base, tab_hdr, tab_base in *. lia.
  - lia.
Qed.

Timeout 300 Print Assumptions row_string_field.
Timeout 300 Print Assumptions copied_row_payloads.
Timeout 300 Print Assumptions load_copies_payloads.
