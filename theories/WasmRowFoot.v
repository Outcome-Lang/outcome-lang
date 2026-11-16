(** * Relocating inline rows while retaining their typed footprint *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub GirWasm GirWasmProof
  GirWasmFoot WasmRows WasmMerge WasmRowOrigin WasmMergeOrigin.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Fixpoint inline_tree (t : gty) : bool :=
  match t with
  | YU | YB | YI | YS => true
  | YT ts => forallb inline_tree ts
  | _ => false
  end.

Lemma flat_col_inline : forall t, flat_col t = true -> inline_tree t = true.
Proof. destruct t; cbn; intros; try discriminate; reflexivity. Qed.

Section Relocate.
  Variables (a b : N) (m0 m1 : N -> byte) (hp lim1 : N).
  Hypothesis Hsame : same_below hp m0 m1.
  Hypothesis Hlim : hp <= lim1.

  Lemma fields_relocF : forall ts,
    Forall (fun t => forall src dst v,
      rY a b m0 hp t src v ->
      (forall j, j < msize t -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + msize t <= lim1 -> b <= dst -> rY a b m1 lim1 t dst v) ts ->
    forall off src dst l,
      flds (rY a b m0 hp) ts src off l ->
      (forall j, off <= j < fend ts off -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + fend ts off <= lim1 -> b <= dst ->
      flds (rY a b m1 lim1) ts dst off l.
  Proof.
    intros ts HI. induction HI as [|t ts Ht HI IH]; intros off src dst l H Hb Hd Ho;
      destruct l as [|x l]; cbn [flds] in *; try contradiction; try exact I.
    destruct H as [Hx Hl]. cbn [fend fold_left] in Hb, Hd.
    fold (fend ts (up (galign t) off + msize t)) in Hb, Hd.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as Fe.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    split.
    - apply (Ht (src + up (galign t) off) (dst + up (galign t) off) x Hx); [| lia | lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; lia.
    - apply (IH _ src dst l Hl); [| exact Hd | exact Ho]. intros j Hj Hh. apply Hb; lia.
  Qed.

  Theorem rY_inline_reloc : forall t, inline_tree t = true ->
    forall src dst v, rY a b m0 hp t src v ->
    (forall j, j < msize t -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
    dst + msize t <= lim1 -> b <= dst -> rY a b m1 lim1 t dst v.
  Proof.
    intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
      intros Ht src dst v H Hb Hd Ho; cbn [inline_tree] in Ht; try discriminate;
      destruct v; cbn [rY] in H |- *; try contradiction; try exact I.
    - destruct H as [Hr O]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YB src dst (GB b0) eq_refl Hr Hb Hd).
      + apply outs_above. exact Ho.
    - destruct H as [Hr O]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YI src dst (GI n) eq_refl Hr Hb Hd).
      + apply outs_above. exact Ho.
    - destruct H as [Hr [O Os]]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YS src dst (GS s) eq_refl Hr Hb Hd).
      + split; [apply outs_above; exact Ho |].
        assert (Ep : ldN m1 dst = ldN m0 src).
        { pose proof (proj1 Hr) as Ib. unfold inb in Ib.
          unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn [msize] in *; lia. }
        rewrite Ep. exact Os.
    - pose proof (msize_YT_fend ts) as Hsz.
      apply (fields_relocF ts) with (src := src) (off := 0).
      + apply Forall_forall. intros t Hin.
        pose proof (proj1 (Forall_forall _ _) IHts t Hin) as IH.
        apply IH. exact (proj1 (forallb_forall _ _) Ht t Hin).
      + exact H.
      + intros j Hj Hh. apply Hb; lia.
      + lia.
      + exact Ho.
  Qed.
End Relocate.

Timeout 300 Print Assumptions rY_inline_reloc.

Lemma copied_array_fsY : forall a b m0 m1 hp hp' t p c l,
  inline_tree t = true -> b <= hp -> hp <= Z.to_N p -> hp <= hp' ->
  same_below hp m0 m1 ->
  rflat m1 hp' (YV t) [V32 p; V32 c] (GL l) ->
  elems (RowOrigin.good (origin := rY a b m0 hp t) t m0 hp m1) (msize t) (Z.to_N p) l ->
  fsY a b m1 hp' (YV t) [V32 p; V32 c] (GL l).
Proof.
  intros a b m0 m1 hp hp' t p c l Ht Hb Hp Hh Sb [Pa [Pc [Hc [Ib E]]]] Rc.
  split; [exact Pa |]. split; [exact Pc |]. split; [exact Hc |]. split; [exact Ib |].
  apply WasmMergeV.elems_intro. intros j v En.
  assert (Hj : (j < List.length l)%nat) by (apply nth_error_Some; congruence).
  destruct (WasmMergeV.elems_nth' _ _ _ _ _ _ Rc En) as [src [R [O B]]].
  apply (rY_inline_reloc a b m0 m1 hp hp' Sb Hh t Ht src _ v O B).
  - unfold inb in Ib. nia.
  - nia.
Qed.

Timeout 300 Print Assumptions copied_array_fsY.
