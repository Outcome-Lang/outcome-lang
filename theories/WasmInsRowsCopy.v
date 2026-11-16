(** * Insertion copies: the write frame and string-pointer provenance

    These lemmas apply to nonempty insertion, including writes below the
    original arena top. They are memory lemmas, not an execution theorem
    for [ins_fn]. In particular [pins_copied_payloads_out] still requires
    a source witness for every result row. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedIns WasmCopy WasmMerge WasmMergeV
  WasmRowOrigin GirWasmCarriedScan GirWasmCons.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** A copy can write inside the owned region or above the original top.
    Neither the source nor the destination has to be above that top. *)
Lemma ins_copy_frame : forall hp W m mk dst src n,
  same_below_except hp W m mk ->
  (forall x, dst <= x < dst + n -> x < hp -> W x) ->
  same_below_except hp W m (copy_bytes mk dst src n).
Proof.
  intros hp W m mk dst src n Frame Own x Hx Out.
  unfold copy_bytes.
  destruct (N.leb_spec dst x); destruct (N.ltb_spec x (dst + n));
    cbn [andb]; try (apply Frame; assumption).
  exfalso. apply Out. apply Own; lia.
Qed.

Lemma ins_cwm_frame : forall hp W m mk dst src sz,
  (0 <= sz)%Z -> (sz mod 8 = 0)%Z ->
  (dst + Z.to_N sz <= src \/ src + Z.to_N sz <= dst) ->
  same_below_except hp W m (mem_bytes mk) ->
  (forall x, dst <= x < dst + Z.to_N sz -> x < hp -> W x) ->
  same_below_except hp W m
    (mem_bytes (cwm mk dst src (Z.to_nat (sz / 8)) 0)).
Proof.
  intros hp W m mk dst src sz Sz Mod Disj Frame Own x Hx Out.
  rewrite (cwm_row sz mk dst src Sz Mod Disj).
  exact (ins_copy_frame hp W m (mem_bytes mk) dst src (Z.to_N sz)
    Frame Own x Hx Out).
Qed.

(** Retain the original source through repeated shifts, not merely the
    row's value. [copy_bytes] snapshots its source, so overlap is allowed. *)
Lemma ins_copy_origin : forall (origin : N -> gv -> Prop) te m hp mk src dst v,
  RowOrigin.good (origin := origin) te m hp mk src v ->
  RowOrigin.good (origin := origin) te m hp
    (copy_bytes mk dst src (msize te)) dst v.
Proof.
  intros origin te m hp mk src dst v H.
  eapply RowOrigin.good_copy; [exact H |].
  intros o Ho. unfold copy_bytes.
  replace ((dst <=? dst + o) && (dst + o <? dst + msize te)) with true
    by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  f_equal. lia.
Qed.

Lemma ins_cwm_origin : forall (origin : N -> gv -> Prop) te m hp mk src dst v,
  (dst + msize te <= src \/ src + msize te <= dst) ->
  (Z.of_N (msize te) mod 8 = 0)%Z ->
  RowOrigin.good (origin := origin) te m hp (mem_bytes mk) src v ->
  RowOrigin.good (origin := origin) te m hp
    (mem_bytes (cwm mk dst src (Z.to_nat (Z.of_N (msize te) / 8)) 0)) dst v.
Proof.
  intros origin te m hp mk src dst v Disj Mod H.
  eapply RowOrigin.good_copy; [exact H |]. intros o Ho.
  rewrite (cwm_row (Z.of_N (msize te)) mk dst src ltac:(lia) Mod
    ltac:(rewrite N2Z.id; exact Disj)), N2Z.id.
  unfold copy_bytes.
  replace ((dst <=? dst + o) && (dst + o <? dst + msize te)) with true
    by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  f_equal. lia.
Qed.

(** Both fields of a copied string descriptor retain their original bits.
    Padding outside [hp] is immaterial; only the eight descriptor bytes
    have to lie below [hp]. *)
Lemma ins_copy_descriptor : forall m m' hp tys src dst o,
  In o (str_offs tys) -> src + o + 8 <= hp ->
  (forall q, q < msize (tab_ty tys) -> src + q < hp ->
    m' (dst + q) = m (src + q)) ->
  ldN m' (dst + o) = ldN m (src + o) /\
  ld m' (dst + o + 4) 4 = ld m (src + o + 4) 4.
Proof.
  intros m m' hp tys src dst o Ho Bound Copy.
  pose proof (str_offs_bound tys o Ho) as Sz. fold (tab_ty tys) in Sz.
  split.
  - unfold ldN. f_equal. apply WasmMerge.ld_shift.
    intros q Hq. rewrite <- !N.add_assoc. apply Copy; cbn in Hq; lia.
  - apply WasmMerge.ld_shift. intros q Hq.
    replace (dst + o + 4 + q) with (dst + (o + 4 + q)) by lia.
    replace (src + o + 4 + q) with (src + (o + 4 + q)) by lia.
    apply Copy; cbn in Hq; lia.
Qed.

(** Below the old top, the new write region is contained in the old
    write region. On growth this follows from freshness, not a hull of
    the old header and capacity. *)
Lemma pins_post_write_subset : forall s hp j tys old ins s',
  pins_post s hp j tys old ins s' ->
  forall x, x < hp -> ins_write (mem_bytes (s_mem s')) j tys x ->
    ins_write (mem_bytes (s_mem s)) j tys x.
Proof.
  intros s hp j tys old ins s' H x Hx W.
  destruct H as (hp' & Ar & Hp & Loc & Gl & Frame & Tab & Sort & Branch).
  unfold ins_write in W |- *. destruct W as [Hh | Hr]; [left; exact Hh |].
  destruct (N.of_nat (List.length old + List.length ins) <=?
    Z.to_N (ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4)) eqn:E.
  - destruct Branch as (Ptr & Cap & Rest). right. rewrite Ptr, Cap in Hr. exact Hr.
  - destruct Branch as (Fresh & Rest). lia.
Qed.

(** The source facts needed for a string-bearing row. These are about
    the original memory, before any shifts overwrite its inline fields. *)
Definition ins_source_payloads (m : N -> byte) (hp : N) (j : nat)
    (tys : list ty) (src : N) : Prop :=
  forall o, In o (str_offs tys) ->
    src + o + 8 <= hp /\
    ldN m (src + o) + Z.to_N (ld m (src + o + 4) 4) <= hp /\
    (forall x, ldN m (src + o) <= x <
      ldN m (src + o) + Z.to_N (ld m (src + o + 4) 4) ->
      ~ ins_write m j tys x).

Lemma ins_str_field : forall (R : gty -> N -> gv -> Prop) tys src l o,
  flds R (map ty_gty tys) src 0 l -> In o (str_offs tys) ->
  exists v, R YS (src + o) v.
Proof.
  intros R tys src l o Fields Ho. unfold str_offs in Ho.
  apply in_map_iff in Ho as [[t q] [Eq Ho]]. cbn in Eq. subst q.
  apply filter_In in Ho as [Ho Ft]. destruct t; try discriminate.
  apply In_nth_error in Ho as [i Hi].
  apply nth_error_combine2 in Hi as [Et Eo].
  assert (Em : nth_error (map ty_gty tys) i = Some YS).
  { rewrite nth_error_map, Et. reflexivity. }
  destruct (flds_nth _ _ _ _ _ i _ _ Fields Em Eo) as [v [_ Hv]].
  exists v. exact Hv.
Qed.

Lemma ins_rmem_payload_bounds : forall m hp tys src v,
  rmem m hp (tab_ty tys) src v -> forall o, In o (str_offs tys) ->
  src + o + 8 <= hp /\
  ldN m (src + o) + Z.to_N (ld m (src + o + 4) 4) <= hp.
Proof.
  intros m hp tys src v H o Ho. destruct v; cbn [tab_ty rmem] in H; try contradiction.
  destruct (ins_str_field _ _ _ _ _ H Ho) as [v Hv].
  destruct v; cbn [rmem] in Hv; try contradiction.
  destruct Hv as [Field [[Bound Bytes] Len]]. unfold inb in Field, Bound.
  rewrite Len. split; lia.
Qed.

(** Every initial carried row supplies the source-side facts, directly
    from [pins_pre], with no assumption about the destination memory. *)
Lemma pins_old_source_payloads : forall m hp j tys tl ws old ins i v,
  pins_pre m hp j tys tl ws old ins -> nth_error old i = Some v ->
  ins_source_payloads m hp j tys
    (ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat i).
Proof.
  intros m hp j tys tl ws old ins i v Pre Ei.
  destruct Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Payloads & Rest).
  unfold ctab in Tab. cbn [rflat] in Tab.
  destruct Tab as [_ [_ [_ [_ [_ [_ [_ Rows]]]]]]].
  rewrite N2Z.id in Rows.
  pose proof (elems_nth' _ _ _ _ _ _ Rows Ei) as Row.
  replace (N.of_nat i * msize (tab_ty tys)) with
    (msize (tab_ty tys) * N.of_nat i) in Row by lia.
  intros o Ho. destruct (ins_rmem_payload_bounds _ _ _ _ _ Row o Ho) as [Field Bound].
  split; [exact Field |]. split; [exact Bound |].
  intros x Range. apply (Payloads i o x); [| exact Ho | exact Range].
  apply nth_error_Some. congruence.
Qed.

(** The two input footprints give the same source facts for an inserted
    row. The array/cell setup can carry this predicate as its [origin]. *)
Lemma pins_input_source_payloads : forall m hp j tys src v,
  rY (tab_hdr j) (tab_hdr j + 16) m hp (tab_ty tys) src v ->
  rY (ldN m (tab_hdr j))
    (ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4))
    m hp (tab_ty tys) src v ->
  ins_source_payloads m hp j tys src.
Proof.
  intros m hp j tys src v Header Buffer.
  pose proof (rY_rmem _ _ _ _ _ _ _ Header) as Row.
  intros o Ho. destruct (ins_rmem_payload_bounds _ _ _ _ _ Row o Ho) as [Field Bound].
  split; [exact Field |]. split; [exact Bound |].
  destruct v; cbn [tab_ty rY] in Header, Buffer; try contradiction.
  destruct (ins_str_field _ _ _ _ _ Header Ho) as [v Hh].
  destruct (ins_str_field _ _ _ _ _ Buffer Ho) as [u Hb].
  destruct v; cbn [rY] in Hh; try contradiction.
  destruct u; cbn [rY] in Hb; try contradiction.
  destruct Hh as [[_ [_ Len]] [_ Oh]].
  destruct Hb as [[_ [_ Len']] [_ Ob]].
  intros x Range [Wh | Wb].
  - rewrite Len in Range. unfold outs in Oh. specialize (Oh x ltac:(lia) ltac:(lia)). lia.
  - rewrite Len' in Range. unfold outs in Ob. specialize (Ob x ltac:(lia) ltac:(lia)). lia.
Qed.

(** This rules out the header-alias countermodel. It does not infer
    provenance from value equality: the copy witnesses are essential. *)
Theorem pins_copied_payloads_out : forall s hp j tys old ins s',
  pins_post s hp j tys old ins s' ->
  (forall i, (i < List.length (gmerge row_cmp old ins))%nat ->
    exists src,
      ins_source_payloads (mem_bytes (s_mem s)) hp j tys src /\
      (forall o, o < msize (tab_ty tys) -> src + o < hp ->
        mem_bytes (s_mem s')
          (ldN (mem_bytes (s_mem s')) (tab_hdr j) +
            msize (tab_ty tys) * N.of_nat i + o) =
        mem_bytes (s_mem s) (src + o))) ->
  ins_payloads_out (mem_bytes (s_mem s')) j tys
    (List.length (gmerge row_cmp old ins)).
Proof.
  intros s hp j tys old ins s' Post Sources i o x Hi Ho.
  destruct (Sources i Hi) as [src [Safe Copy]].
  destruct (Safe o Ho) as [Field [Bound Out]].
  destruct (ins_copy_descriptor _ _ hp tys src _ o Ho Field Copy) as [Ptr Len].
  cbn zeta. rewrite Ptr, Len. intros Range New.
  apply (Out x Range). apply (pins_post_write_subset _ _ _ _ _ _ _ Post x);
    [lia | exact New].
Qed.

Timeout 300 Print Assumptions ins_copy_frame.
Timeout 300 Print Assumptions ins_cwm_frame.
Timeout 300 Print Assumptions ins_copy_origin.
Timeout 300 Print Assumptions ins_cwm_origin.
Timeout 300 Print Assumptions ins_copy_descriptor.
Timeout 300 Print Assumptions pins_post_write_subset.
Timeout 300 Print Assumptions ins_str_field.
Timeout 300 Print Assumptions ins_rmem_payload_bounds.
Timeout 300 Print Assumptions pins_old_source_payloads.
Timeout 300 Print Assumptions pins_input_source_payloads.
Timeout 300 Print Assumptions pins_copied_payloads_out.
