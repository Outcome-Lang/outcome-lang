(** * Relocating insertion rows across an in-place write frame

    Unlike [WasmRowFoot.rY_inline_reloc], this does not require agreement
    on all bytes below the old top, nor a fresh destination. Only string
    payloads are preserved; inline fields follow the byte-copy witness. *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedIns WasmRows WasmMerge WasmMergeV WasmInsRowsCopy.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition ins_field_keep (m m' : N -> byte) (t : gty) (p : N) : Prop :=
  match t with
  | YS => forall x, ldN m p <= x < ldN m p + Z.to_N (ld m (p + 4) 4) -> m' x = m x
  | _ => True
  end.

Lemma ins_field_relocF : forall a b m m' hp hp' t src dst v,
  flat_col t = true -> hp <= hp' ->
  rY a b m hp t src v -> ins_field_keep m m' t src ->
  (forall o, o < msize t -> src + o < hp -> m' (dst + o) = m (src + o)) ->
  dst + msize t <= hp' -> outs a b dst (msize t) ->
  rY a b m' hp' t dst v.
Proof.
  intros a b m m' hp hp' t src dst v Flat Grow Row Keep Copy Bound Out.
  destruct t; try discriminate; destruct v;
    cbn [rY msize] in *; try contradiction; try exact I.
  - destruct Row as [[Ib Ld] Old]. split; [| exact Out].
    unfold inb in Ib. split; [unfold inb; lia |].
    rewrite <- Ld. apply WasmMerge.ld_shift. intros o Ho. apply Copy; cbn in Ho; lia.
  - destruct Row as [[Range [Ib Ld]] Old]. split; [| exact Out].
    unfold inb in Ib. split; [exact Range |]. split; [unfold inb; lia |].
    rewrite <- Ld. apply WasmMerge.ld_shift. intros o Ho. apply Copy; cbn in Ho; lia.
  - destruct Row as [[Ib [[Sb Bytes] Len]] [Old Payload]]. unfold inb in Ib, Sb.
    assert (Ptr : ldN m' dst = ldN m src).
    { unfold ldN. f_equal. apply WasmMerge.ld_shift. intros o Ho. apply Copy; cbn in Ho; lia. }
    assert (Ln : ld m' (dst + 4) 4 = ld m (src + 4) 4).
    { apply WasmMerge.ld_shift. intros o Ho. rewrite <- !N.add_assoc. apply Copy; cbn in Ho; lia. }
    split.
    + split; [unfold inb; lia |]. rewrite Ptr, Ln. split; [| exact Len].
      split; [unfold inb; lia |]. rewrite <- Bytes. apply read_bytes_ext.
      intros x Hx. apply Keep. rewrite Len. lia.
    + split; [exact Out |]. rewrite Ptr. exact Payload.
Qed.

Lemma ins_fields_relocF : forall a b m m' hp hp' ts off src dst l n,
  forallb flat_col ts = true -> hp <= hp' ->
  flds (rY a b m hp) ts src off l ->
  flds (fun t p _ => ins_field_keep m m' t p) ts src off l ->
  (forall o, o < n -> src + o < hp -> m' (dst + o) = m (src + o)) ->
  fend ts off <= n -> dst + n <= hp' -> outs a b dst n ->
  flds (rY a b m' hp') ts dst off l.
Proof.
  intros a b m m' hp hp' ts. induction ts as [|t ts IH];
    intros off src dst l n Flat Grow Rows Keep Copy End Bound Out;
    destruct l as [|v l]; cbn [flds] in *; try contradiction; try exact I.
  apply andb_true_iff in Flat as [Ft Fts].
  destruct Rows as [Row Rows]. destruct Keep as [K Keep].
  cbn [fend fold_left] in End.
  fold (fend ts (up (galign t) off + msize t)) in End.
  pose proof (fend_ge ts (up (galign t) off + msize t)) as Fe.
  split.
  - apply (ins_field_relocF a b m m' hp hp' t (src + up (galign t) off)
      (dst + up (galign t) off) v Ft Grow Row K).
    + intros o Ho Hh. rewrite <- !N.add_assoc. apply Copy; lia.
    + lia.
    + eapply outs_sub; [| | exact Out]; lia.
  - exact (IH _ src dst l n Fts Grow Rows Keep Copy End Bound Out).
Qed.

Theorem ins_row_relocF : forall a b m m' hp hp' ts src dst v,
  forallb flat_col ts = true -> hp <= hp' ->
  rY a b m hp (YT ts) src v ->
  (match v with GT l => flds (fun t p _ => ins_field_keep m m' t p) ts src 0 l | _ => False end) ->
  (forall o, o < msize (YT ts) -> src + o < hp -> m' (dst + o) = m (src + o)) ->
  dst + msize (YT ts) <= hp' -> outs a b dst (msize (YT ts)) ->
  rY a b m' hp' (YT ts) dst v.
Proof.
  intros a b m m' hp hp' ts src dst v Flat Grow Row Keep Copy Bound Out.
  destruct v; cbn [rY] in Row |- *; try contradiction.
  exact (ins_fields_relocF a b m m' hp hp' ts 0 src dst l (msize (YT ts))
    Flat Grow Row Keep Copy (msize_YT_fend ts) Bound Out).
Qed.

Lemma ins_fields_keep_intro : forall (R : gty -> N -> gv -> Prop) m m' ts off src l,
  flds R ts src off l ->
  (forall t o, In (t, o) (combine ts (offsets off ts)) -> ins_field_keep m m' t (src + o)) ->
  flds (fun t p _ => ins_field_keep m m' t p) ts src off l.
Proof.
  intros R m m' ts. induction ts as [|t ts IH]; intros off src l Rows Keep;
    destruct l as [|v l]; cbn [flds] in *; try contradiction; try exact I.
  destruct Rows as [Row Rows]. split.
  - apply Keep. left. reflexivity.
  - apply (IH _ _ _ Rows). intros u o Ho. apply Keep. right. exact Ho.
Qed.

Lemma ins_string_offset : forall tys (os : list N) o,
  In (YS, o) (combine (map ty_gty tys) os) ->
  In o (map snd (filter (fun x => match fst x with TStr => true | _ => false end)
    (combine tys os))).
Proof.
  induction tys as [|t tys IH]; intros [|q os] o H; cbn in H; try contradiction.
  destruct H as [E | H].
  - injection E as Et Eo. subst q. destruct t; try discriminate. cbn. left. reflexivity.
  - pose proof (IH os o H) as Rest. destruct t; cbn; auto.
Qed.

Lemma pins_source_fields_keep : forall m m' hp j tys src v,
  rmem m hp (tab_ty tys) src v ->
  ins_source_payloads m hp j tys src ->
  same_below_except hp (ins_write m j tys) m m' ->
  match v with
  | GT l => flds (fun t p _ => ins_field_keep m m' t p) (map ty_gty tys) src 0 l
  | _ => False
  end.
Proof.
  intros m m' hp j tys src v Row Safe Frame.
  destruct v; cbn [tab_ty rmem] in Row; try contradiction.
  apply (ins_fields_keep_intro _ m m' _ _ _ _ Row).
  intros t o Ho. destruct t; cbn [ins_field_keep]; try exact I.
  assert (Hs : In o (str_offs tys)) by (apply ins_string_offset; exact Ho).
  destruct (Safe o Hs) as [Field [Bound Out]].
  intros x Range. apply Frame; [lia | apply Out; exact Range].
Qed.

(** The insertion-specialized relocation rule: inline fields can be
    overwritten below [hp], while the strings keep their original bits,
    addresses, and every requested protected-interval footprint. *)
Theorem pins_row_relocF : forall a b m m' hp hp' j tys src dst v,
  forallb flat_col (map ty_gty tys) = true -> hp <= hp' ->
  same_below_except hp (ins_write m j tys) m m' ->
  rY a b m hp (tab_ty tys) src v -> ins_source_payloads m hp j tys src ->
  (forall o, o < msize (tab_ty tys) -> src + o < hp -> m' (dst + o) = m (src + o)) ->
  dst + msize (tab_ty tys) <= hp' -> outs a b dst (msize (tab_ty tys)) ->
  rY a b m' hp' (tab_ty tys) dst v.
Proof.
  intros a b m m' hp hp' j tys src dst v Flat Grow Frame Row Safe Copy Bound Out.
  apply (ins_row_relocF a b m m' hp hp' (map ty_gty tys) src dst v
    Flat Grow Row); [| exact Copy | exact Bound | exact Out].
  exact (pins_source_fields_keep m m' hp j tys src v
    (rY_rmem _ _ _ _ _ _ _ Row) Safe Frame).
Qed.

Timeout 300 Print Assumptions ins_field_relocF.
Timeout 300 Print Assumptions ins_fields_relocF.
Timeout 300 Print Assumptions ins_row_relocF.
Timeout 300 Print Assumptions ins_fields_keep_intro.
Timeout 300 Print Assumptions ins_string_offset.
Timeout 300 Print Assumptions pins_source_fields_keep.
Timeout 300 Print Assumptions pins_row_relocF.
