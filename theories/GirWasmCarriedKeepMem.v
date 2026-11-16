(** * The carried keep epilogue at the memory level: what each write keeps

    The keep code ([keep_tabs] in GirWasm.cstep) writes in three kinds of
    places only: a table header, the free part of the gap above its
    cursor, and the row buffer of the table it is scanning (its initial
    capacity, or the block of the gap it was moved to). Every carried
    table and output the code is not working on reads none of them, so it
    keeps all its footprints ([tabF_step], [outF_step]). The table being
    worked on keeps its own through the move ([moved_ctabF_gen]) and each
    pointer patch ([GirWasmCarriedRowPatch.ctabF_patch]). *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedLoadOwn
  GirWasmCarriedScan GirWasmFootUnion3 GirWasmCarriedRowPatch GirWasmSim.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** [MoveValue.moved_ctabF] for any footprint the destination respects.
    The source rows lie outside the gap block they are copied to (or are
    no rows at all). *)
Theorem moved_ctabF_gen : forall nt j tys rows m hp gaplo gaphi dst e f,
  (j < nt)%nat -> forallb flat_col tys = true -> hp < 2 ^ 32 ->
  heap_base nt <= gaplo -> gaplo <= dst -> gaphi <= hp ->
  dst + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= gaphi ->
  outs gaplo gaphi (ldN m (tab_hdr j)) (msize (tab_ty tys) * N.of_nat (List.length rows)) ->
  outs tab_base (heap_base nt) (ldN m (tab_hdr j)) (msize (tab_ty tys) * N.of_nat (List.length rows)) ->
  ctabF tab_base (heap_base nt) m hp j tys rows ->
  ctabF gaplo gaphi m hp j tys rows ->
  ctabF e f m hp j tys rows ->
  outs e f dst (msize (tab_ty tys) * N.of_nat (List.length rows)) ->
  ctabF e f
    (moved_bytes m j dst (ldN m (tab_hdr j))
      (msize (tab_ty tys) * N.of_nat (List.length rows))) hp j tys rows.
Proof.
  intros nt j tys rows m hp gaplo gaphi dst e f J Flat U32 Hdr Dst Gap Fit Src SrcH H G K Out.
  set (sz := msize (tab_ty tys)) in *.
  set (src := ldN m (tab_hdr j)) in *.
  set (len := sz * N.of_nat (List.length rows)) in *.
  set (mf := moved_bytes m j dst src len).
  unfold ctabF, fsY in H, G, K |- *. rewrite N2Z.id in H, G, K |- *.
  destruct H as [H32 [He [Hb [Cap [Buf [[Count C32] [Ib Rh]]]]]]].
  destruct G as [_ [_ [_ [_ [_ [_ [_ Rg]]]]]]].
  destruct K as [_ [_ [_ [_ [_ [_ [_ Rk]]]]]]].
  fold sz src in Rh, Rg, Rk, Ib, Buf.
  assert (CountCap : N.of_nat (List.length rows) <= Z.to_N (ld m (tab_hdr j + 8) 4)) by lia.
  assert (LenCap : len <= sz * Z.to_N (ld m (tab_hdr j + 8) 4))
    by (unfold len; apply N.mul_le_mono_l; exact CountCap).
  assert (End : dst + len <= gaphi) by lia.
  assert (Hd : tab_hdr j + 16 <= dst) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Ag : agree_union tab_base (heap_base nt) gaplo gaphi hp m mf).
  { intros x Hx Hh Hg. unfold mf. apply moved_bytes_out.
    - unfold heap_base, tab_hdr, tab_base in *. lia.
    - lia. }
  assert (Old : elems (rY e f mf hp (tab_ty tys)) sz src rows).
  { eapply elems_zip3; [| exact Rh | exact Rg | exact Rk]. intros p v Hr Gr Kr.
    exact (rY_union3 (tab_ty tys) tab_base (heap_base nt) gaplo gaphi e f hp m mf p v
      (tab_ty_yfree tys Flat) Ag Hr Gr Kr). }
  assert (Bytes : forall k, k < len -> mf (dst + k) = mf (src + k)).
  { intros k Hk.
    assert (Es : mf (src + k) = m (src + k)).
    { unfold mf. apply moved_bytes_out.
      - destruct (SrcH (src + k) ltac:(lia) ltac:(lia)); unfold heap_base, tab_hdr, tab_base in *; lia.
      - destruct (Src (src + k) ltac:(lia) ltac:(lia)); lia. }
    rewrite Es. unfold mf, moved_bytes.
    rewrite !write4_out by lia. unfold copy_bytes.
    replace ((dst <=? dst + k) && (dst + k <? dst + len)) with true
      by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
    f_equal. lia. }
  destruct (moved_bytes_header m j dst src len ltac:(lia) ltac:(lia)) as [E0 [E4 [E8 E12]]].
  fold mf in E0, E4, E8, E12.
  split; [exact H32 |]. cbn [hdr]. rewrite E0, E4, E8.
  split; [exact He |]. split; [exact Hb |]. split; [exact Cap |].
  split; [unfold inb; lia |]. split; [auto |]. split; [unfold inb; lia |].
  apply GirWasmTick.elems_intro. intros i v Ei.
  assert (Hi : (i < List.length rows)%nat) by (apply nth_error_Some; congruence).
  assert (RowEnd : N.of_nat i * sz + sz <= len).
  { unfold len. rewrite N.mul_comm. rewrite <- N.mul_succ_r.
    apply N.mul_le_mono_l. lia. }
  eapply (rY_inline_reloc_out e f mf mf hp hp).
  - intros x Hx. reflexivity.
  - lia.
  - apply tab_ty_inline. exact Flat.
  - exact (WasmMergeV.elems_nth' _ _ _ _ _ _ Old Ei).
  - intros k Hk Hs. rewrite <- !N.add_assoc. apply Bytes. fold sz in Hk. lia.
  - fold sz. lia.
  - eapply outs_sub; [| | exact Out]; fold sz; lia.
Qed.

Timeout 300 Print Assumptions moved_ctabF_gen.

Section KeepMem.
Variables (M : wmodule) (sts : list (list ty)) (outtys : list (list ty))
  (rd : list (list (list value))) (hp h g1 b : N) (m0 : N -> byte).
Local Notation HB := (heap_base (List.length sts)).

(** A carried table's footprints while the keep runs: the headers, the
    free gap above [lo], the part [g1, st) of the gap used before it was
    worked on, and every OTHER table's initial capacity. *)
Definition tabF (lo st : N) (m : N -> byte) (j : nat) (tys : list ty) (l : list gv) : Prop :=
  ctabF tab_base HB m hp j tys l /\ ctabF lo b m hp j tys l /\ ctabF g1 st m hp j tys l /\
  forall k tk, nth_error sts k = Some tk -> k <> j -> ctabF (cbuf m0 k) (cend m0 k tk) m hp j tys l.

(** An output: its descriptor and rows outside the headers, the gap and
    every table's initial capacity. *)
Definition outF (m : N -> byte) (p : N) (ts : list ty) (rs : list (list value)) : Prop :=
  inb hp p 8 /\ outs tab_base HB p 8 /\ outs g1 b p 8 /\
  (forall k tk, nth_error sts k = Some tk -> outs (cbuf m0 k) (cend m0 k tk) p 8) /\
  exists l,
    fsY tab_base HB m hp (YV (YRaw ts)) [V32 (ld m p 4); V32 (ld m (p + 4) 4)] (GL l) /\
    fsY g1 b m hp (YV (YRaw ts)) [V32 (ld m p 4); V32 (ld m (p + 4) 4)] (GL l) /\
    (forall k tk, nth_error sts k = Some tk ->
      fsY (cbuf m0 k) (cend m0 k tk) m hp (YV (YRaw ts)) [V32 (ld m p 4); V32 (ld m (p + 4) 4)] (GL l)) /\
    all_some (map unrow l) = Some rs.

Definition outsF (m : N -> byte) : Prop :=
  List.length rd = List.length outtys /\
  forall i ts rs, nth_error outtys i = Some ts -> nth_error rd i = Some rs ->
    outF m (h + 8 * N.of_nat i) ts rs.

(** The regions a keep write may touch while table [j] is worked on, for
    tracked values whose free gap starts at or below [lo]. *)
Definition wk (j : nat) (lo : N) (X : N * N) : Prop :=
  X = (tab_base, HB) \/
  (exists tj, nth_error sts j = Some tj /\ X = (cbuf m0 j, cend m0 j tj)) \/
  (exists lo', lo <= lo' /\ X = (lo', b)).

Lemma tabF_wk : forall lo st m k tk rk j lo' X,
  k <> j -> lo <= lo' -> wk j lo' X -> tabF lo st m k tk rk ->
  ctabF (fst X) (snd X) m hp k tk rk.
Proof.
  intros lo st m k tk rk j lo' X Ne Le W [Hh [Hg [Hu Hc]]].
  destruct W as [-> | [[tj [Ej ->]] | [l' [Hl ->]]]]; cbn [fst snd].
  - exact Hh.
  - exact (Hc j tj Ej (not_eq_sym Ne)).
  - eapply ctabF_impl; [| exact Hg]. intros q n. apply outs_shrink; lia.
Qed.

(** A tracked table keeps every footprint across a write in two keep regions. *)
Lemma tabF_step : forall X1 X2 j lo' lo st m m' k tk rk,
  forallb flat_col tk = true -> k <> j -> lo <= lo' -> wk j lo' X1 -> wk j lo' X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall x, tab_hdr k <= x < tab_hdr k + 12 -> m' x = m x) ->
  tabF lo st m k tk rk -> tabF lo st m' k tk rk.
Proof.
  intros X1 X2 j lo' lo st m m' k tk rk Flat Ne Le W1 W2 Ag Hd T.
  pose proof (tabF_wk _ _ _ _ _ _ _ _ _ Ne Le W1 T) as C1.
  pose proof (tabF_wk _ _ _ _ _ _ _ _ _ Ne Le W2 T) as C2.
  pose proof (tab_ty_yfree tk Flat) as Y.
  destruct T as [Hh [Hg [Hu Hc]]].
  split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd C1 C2 Hh) |].
  split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd C1 C2 Hg) |].
  split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd C1 C2 Hu) |].
  intros i ti Ei Ni. exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd C1 C2 (Hc i ti Ei Ni)).
Qed.

Lemma outs_wk : forall j lo X p k, wk j lo X -> g1 <= lo ->
  outs tab_base HB p k -> outs g1 b p k ->
  (forall i ti, nth_error sts i = Some ti -> outs (cbuf m0 i) (cend m0 i ti) p k) ->
  outs (fst X) (snd X) p k.
Proof.
  intros j lo X p k W Lo Oh Og Oc.
  destruct W as [-> | [[tj [Ej ->]] | [l' [Hl ->]]]]; cbn [fst snd].
  - exact Oh.
  - exact (Oc j tj Ej).
  - apply (outs_shrink g1 b); [lia | lia | exact Og].
Qed.

Lemma outF_step : forall X1 X2 j lo m m' p ts rs,
  g1 <= lo -> wk j lo X1 -> wk j lo X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  outF m p ts rs -> outF m' p ts rs.
Proof.
  intros X1 X2 j lo m m' p ts rs Lo W1 W2 Ag [Ib [Oh [Og [Oc [l [Fh [Fg [Fc Er]]]]]]]].
  assert (D1 : outs (fst X1) (snd X1) p 8) by (eapply outs_wk; eauto).
  assert (D2 : outs (fst X2) (snd X2) p 8) by (eapply outs_wk; eauto).
  assert (Ed : forall x, p <= x < p + 8 -> m' x = m x).
  { intros x Hx. apply Ag; [unfold inb in Ib; lia | apply D1; lia | apply D2; lia]. }
  assert (E1 : ld m' p 4 = ld m p 4) by (apply ld_ext; intros i Hi; apply Ed; lia).
  assert (E2 : ld m' (p + 4) 4 = ld m (p + 4) 4) by (apply ld_ext; intros i Hi; apply Ed; lia).
  assert (Fx : forall X, wk j lo X ->
    fsY (fst X) (snd X) m hp (YV (YRaw ts)) [V32 (ld m p 4); V32 (ld m (p + 4) 4)] (GL l)).
  { intros X W. destruct W as [-> | [[tj [Ej ->]] | [l' [Hl ->]]]]; cbn [fst snd].
    - exact Fh.
    - exact (Fc j tj Ej).
    - eapply fsY_impl; [| exact Fg]. intros q n. apply outs_shrink; lia. }
  pose proof (Fx X1 W1) as F1. pose proof (Fx X2 W2) as F2.
  assert (Y : yfree (YV (YRaw ts)) = true) by reflexivity.
  split; [exact Ib |]. split; [exact Oh |]. split; [exact Og |]. split; [exact Oc |].
  exists l. rewrite E1, E2.
  split; [exact (fsY_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag F1 F2 Fh) |].
  split; [exact (fsY_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag F1 F2 Fg) |].
  split; [intros k tk Ek; exact (fsY_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag F1 F2 (Fc k tk Ek)) | exact Er].
Qed.

Lemma outsF_step : forall X1 X2 j lo m m',
  g1 <= lo -> wk j lo X1 -> wk j lo X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  outsF m -> outsF m'.
Proof.
  intros X1 X2 j lo m m' Lo W1 W2 Ag [Len O]. split; [exact Len |].
  intros i ts rs Et Er. exact (outF_step X1 X2 j lo m m' _ ts rs Lo W1 W2 Ag (O i ts rs Et Er)).
Qed.

(** The static data lies in [HB, g1), apart from every initial capacity. *)
Definition dataF (m : N -> byte) : Prop :=
  Forall (fun d => data_ok (d_offset d) (d_bytes d) m g1 /\ HB <= d_offset d /\
    forall k tk, nth_error sts k = Some tk ->
      outs (cbuf m0 k) (cend m0 k tk) (d_offset d) (N.of_nat (List.length (d_bytes d)))) (wm_data M).

Lemma dataF_step : forall X1 X2 j lo m m',
  g1 <= lo -> g1 <= hp -> wk j lo X1 -> wk j lo X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  dataF m -> dataF m'.
Proof.
  intros X1 X2 j lo m m' Lo Lh W1 W2 Ag D. eapply Forall_impl; [| exact D].
  intros d [[Lim Rb] [Off Oc]].
  assert (Out : forall X, wk j lo X -> outs (fst X) (snd X) (d_offset d) (N.of_nat (List.length (d_bytes d)))).
  { intros X W. destruct W as [-> | [[tj [Ej ->]] | [l' [Hl ->]]]]; cbn [fst snd].
    - unfold outs. intros x Hx _. right. lia.
    - exact (Oc j tj Ej).
    - unfold outs. intros x _ Hx. left. lia. }
  pose proof (Out X1 W1) as O1. pose proof (Out X2 W2) as O2.
  split; [split; [exact Lim |] | split; [exact Off | exact Oc]].
  transitivity (read_bytes m (d_offset d) (List.length (d_bytes d))); [| exact Rb].
  apply read_bytes_ext. intros x Hx. apply Ag; [lia | apply O1; lia | apply O2; lia].
Qed.

End KeepMem.

Timeout 300 Print Assumptions tabF_step.
Timeout 300 Print Assumptions outF_step.
Timeout 300 Print Assumptions dataF_step.
