(** * Concrete source witnesses discharge insertion's footprint post

    An origin is either an indexed old row or an indexed inserted row
    at its original array/cell address. The execution proof must retain
    these witnesses through [RowOrigin.good]; it is not supplied here. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFoldL GirWasmCarried GirWasmCarriedLayout GirWasmCarriedOwn
  GirWasmCarriedIns GirWasmCarriedInsFoot WasmRows WasmMergeV WasmRowOrigin
  WasmInsRowsCopy WasmInsRowsReloc.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition ins_input_address (m : N -> Byte.byte) (tys : list ty)
    (tl : gty) (ws : list val) (i : nat) (src : N) : Prop :=
  match tl, ws with
  | YL _, [V32 p] => src = cptr m (Z.to_N p) i + payload
  | YV _, [V32 p; V32 _] => src = Z.to_N p + msize (tab_ty tys) * N.of_nat i
  | _, _ => False
  end.

Definition ins_origin (m : N -> Byte.byte) (j : nat) (tys : list ty)
    (tl : gty) (ws : list val) (old ins : list gv) (src : N) (v : gv) : Prop :=
  (exists i, nth_error old i = Some v /\
    src = ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat i) \/
  (exists i, nth_error ins i = Some v /\ ins_input_address m tys tl ws i src).

Lemma ins_input_rY : forall a b m hp tys tl ws ins i src v,
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) ->
  fsY a b m hp tl ws (GL ins) -> nth_error ins i = Some v ->
  ins_input_address m tys tl ws i src -> rY a b m hp (tab_ty tys) src v.
Proof.
  intros a b m hp tys tl ws ins i src v Tl Input Ei Addr.
  destruct Tl as [-> | ->].
  - destruct ws as [|[p|p] [|w ws]]; cbn [fsY] in Input; try contradiction.
    cbn [ins_input_address] in Addr. subst src.
    destruct Input as [[_ Cells] _].
    exact (proj2 (proj2 (cells_at _ _ _ _ _ _ _ Cells Ei))).
  - destruct ws as [|[p|p] [|[c|c] [|w ws]]]; cbn [fsY] in Input; try contradiction.
    cbn [ins_input_address] in Addr. subst src.
    destruct Input as [_ [_ [_ [_ Rows]]]].
    rewrite N.mul_comm. exact (elems_nth' _ _ _ _ _ _ Rows Ei).
Qed.

Lemma ins_origin_rY : forall a b m hp j tys tl ws old ins src v,
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) ->
  ctabF a b m hp j tys old -> fsY a b m hp tl ws (GL ins) ->
  ins_origin m j tys tl ws old ins src v -> rY a b m hp (tab_ty tys) src v.
Proof.
  intros a b m hp j tys tl ws old ins src v Tl Tab Input Origin.
  destruct Origin as [[i [Ei ->]] | [i [Ei Addr]]].
  - unfold ctabF in Tab. cbn [fsY] in Tab. rewrite N2Z.id in Tab.
    destruct Tab as [_ [_ [_ [_ [_ [_ [_ Rows]]]]]]].
    rewrite N.mul_comm. exact (elems_nth' _ _ _ _ _ _ Rows Ei).
  - exact (ins_input_rY _ _ _ _ _ _ _ _ _ _ _ Tl Input Ei Addr).
Qed.

Lemma ins_origin_safe : forall m hp j tys tl ws old ins src v,
  pins_pre m hp j tys tl ws old ins -> ins_origin m j tys tl ws old ins src v ->
  ins_source_payloads m hp j tys src.
Proof.
  intros m hp j tys tl ws old ins src v Pre Origin.
  destruct Origin as [[i [Ei ->]] | [i [Ei Addr]]].
  - exact (pins_old_source_payloads _ _ _ _ _ _ _ _ _ _ Pre Ei).
  - destruct Pre as (Ft & Sz & Tl & Tab & Hb & Disj & [Header Buffer] & Rest).
    apply (pins_input_source_payloads m hp j tys src v).
    + exact (ins_input_rY _ _ _ _ _ _ _ _ _ _ _ Tl Header Ei Addr).
    + exact (ins_input_rY _ _ _ _ _ _ _ _ _ _ _ Tl Buffer Ei Addr).
Qed.

Definition ins_result_copies (m m' : N -> Byte.byte) (hp : N) (j : nat)
    (tys : list ty) (tl : gty) (ws : list val) (old ins : list gv) : Prop :=
  elems (RowOrigin.good (origin := ins_origin m j tys tl ws old ins)
    (tab_ty tys) m hp m') (msize (tab_ty tys)) (ldN m' (tab_hdr j))
    (gmerge row_cmp old ins).

Theorem pins_origin_payloads_out : forall s hp j tys tl ws old ins s',
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
  pins_post s hp j tys old ins s' ->
  ins_result_copies (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp j tys tl ws old ins ->
  ins_payloads_out (mem_bytes (s_mem s')) j tys (List.length (gmerge row_cmp old ins)).
Proof.
  intros s hp j tys tl ws old ins s' Pre Post Copies.
  apply (pins_copied_payloads_out _ _ _ _ _ _ _ Post).
  intros i Hi. destruct (nth_error (gmerge row_cmp old ins) i) as [v|] eqn:Ei.
  - destruct (elems_nth' _ _ _ _ _ _ Copies Ei) as [src [Row [Origin Copy]]].
    exists src. split.
    + exact (ins_origin_safe _ _ _ _ _ _ _ _ _ _ Pre Origin).
    + rewrite N.mul_comm. exact Copy.
  - apply nth_error_None in Ei. lia.
Qed.

Theorem pins_origin_foot_post : forall s hp j tys tl ws old ins s' hp',
  pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
  pins_post s hp j tys old ins s' -> arena (s_globals s') (s_mem s') hp' ->
  ins_result_copies (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) hp j tys tl ws old ins ->
  pins_foot_post (mem_bytes (s_mem s)) hp j tys tl ws old ins (mem_bytes (s_mem s')) hp'.
Proof.
  intros s hp j tys tl ws old ins s' hp' Pre Post Arena Copies.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Rest).
  destruct Post as (lim & Ar & Grow & Loc & Gl & Frame & Result & Sort & Branch).
  assert (Elim : lim = hp').
  { destruct Ar as [gs [E _]]. destruct Arena as [gs' [E' _]]. rewrite E in E'.
    injection E' as Eq _. lia. }
  subst lim. intros a b Bh Out OldF InputF.
  unfold ctabF, ctab in *. cbn [rflat fsY] in Result |- *. rewrite N2Z.id in Result |- *.
  destruct Result as (Ptr & Hdr & Hbound & Cap & Cbound & Count & Rbound & Rows).
  split; [exact Ptr |]. split; [exact Hdr |]. split; [exact Hbound |].
  split; [exact Cap |]. split; [exact Cbound |]. split; [exact Count |]. split; [exact Rbound |].
  assert (Flat : forallb WasmRows.flat_col (map ty_gty tys) = true).
  { clear - Ft. induction tys as [|t tys IH]; [reflexivity |].
    apply andb_true_iff in Ft as [F1 F2]. cbn [map forallb]. rewrite IH by exact F2.
    destruct t; try discriminate; reflexivity. }
  assert (Dest : outs a b (ldN (mem_bytes (s_mem s')) (tab_hdr j))
    (msize (tab_ty tys) * N.of_nat (List.length (gmerge row_cmp old ins)))).
  { destruct (N.of_nat (List.length old + List.length ins) <=?
      Z.to_N (ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4)) eqn:Fit.
    - destruct Branch as (P & C & Rest'). rewrite P.
      unfold cend, cbuf in Out.
      rewrite N.add_sub_swap in Out by lia.
      rewrite N.sub_diag, N.add_0_l in Out.
      eapply outs_sub; [| | exact Out].
      + lia.
      + rewrite <- C. apply N.add_le_mono_l. apply N.mul_le_mono_l. lia.
    - apply outs_above. destruct Branch as [Fresh _]. lia. }
  apply elems_intro. intros i v Ei.
  assert (Hi : (i < List.length (gmerge row_cmp old ins))%nat)
    by (apply nth_error_Some; congruence).
  destruct (elems_nth' _ _ _ _ _ _ Copies Ei) as [src [Row [Origin Copy]]].
  apply (pins_row_relocF a b _ _ hp hp' j tys src _ v Flat Grow Frame).
  - exact (ins_origin_rY _ _ _ _ _ _ _ _ _ _ _ _ Tl OldF InputF Origin).
  - exact (ins_origin_safe _ _ _ _ _ _ _ _ _ _ Pre Origin).
  - exact Copy.
  - unfold inb in Rbound. nia.
  - eapply outs_sub; [| | exact Dest]; nia.
Qed.

Timeout 300 Print Assumptions ins_input_rY.
Timeout 300 Print Assumptions ins_origin_rY.
Timeout 300 Print Assumptions ins_origin_safe.
Timeout 300 Print Assumptions pins_origin_payloads_out.
Timeout 300 Print Assumptions pins_origin_foot_post.
