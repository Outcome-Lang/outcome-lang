(** * The keep epilogue: per-table tracked facts and the table it works on

    [trk]: a carried table the keep is not working on keeps its footprints
    and its self-payload separation across any keep write ([trk_step]).
    [own_patch]/[own_move]/[own_reset]: the table it works on keeps them
    across the pointer patch, the row-buffer move and the low-water reset,
    with the new free-gap bound. Field words ([fld]) of a table are kept by
    every write its footprints exclude ([ctabF_fields_same]). *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedLoadOwn
  GirWasmCarriedScan GirWasmFootUnion3 GirWasmCarriedRowPatch GirWasmSim GirWasmCarriedKeepMem.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** The address of string field [o] of row [i] of table [j]. *)
Definition fld (m : N -> byte) (j : nat) (tys : list ty) (i : nat) (o : N) : N :=
  cbuf m j + N.of_nat i * msize (tab_ty tys) + o.

Lemma str_offs_disjoint : forall tys o o', In o (str_offs tys) -> In o' (str_offs tys) -> o <> o' ->
  o + 8 <= o' \/ o' + 8 <= o.
Proof.
  intros tys o o' Ho Ho' Ne.
  destruct (str_offs_index tys o Ho) as [i [Ei Eo]].
  destruct (str_offs_index tys o' Ho') as [i' [Ei' Eo']].
  assert (Mi : nth_error (map ty_gty tys) i = Some YS) by (rewrite nth_error_map, Ei; reflexivity).
  assert (Mi' : nth_error (map ty_gty tys) i' = Some YS) by (rewrite nth_error_map, Ei'; reflexivity).
  destruct (Nat.lt_trichotomy i i') as [Lt | [Eq | Gt]].
  - left. pose proof (offsets_disjoint _ _ _ _ _ _ _ Lt Mi Eo Eo') as D. cbn [msize] in D. lia.
  - subst i'. rewrite Eo in Eo'. injection Eo' as E. contradiction.
  - right. pose proof (offsets_disjoint _ _ _ _ _ _ _ Gt Mi' Eo' Eo) as D. cbn [msize] in D. lia.
Qed.

Lemma fld_apart : forall m j tys i i' o o', In o (str_offs tys) -> In o' (str_offs tys) ->
  (i <> i' \/ o <> o') ->
  fld m j tys i o + 8 <= fld m j tys i' o' \/ fld m j tys i' o' + 8 <= fld m j tys i o.
Proof.
  intros m j tys i i' o o' Ho Ho' Ne. unfold fld.
  pose proof (str_offs_bound tys o Ho) as B. pose proof (str_offs_bound tys o' Ho') as B'.
  fold (tab_ty tys) in B, B'. set (sz := msize (tab_ty tys)) in *.
  destruct (Nat.eq_dec i i') as [<- | Ni].
  - destruct Ne as [Ne | Ne]; [contradiction |].
    destruct (str_offs_disjoint tys o o' Ho Ho' Ne); lia.
  - destruct (Nat.lt_ge_cases i i') as [Lt | Ge].
    + pose proof (row_le i i' sz Lt). lia.
    + assert (Gt : (i' < i)%nat) by lia. pose proof (row_le i' i sz Gt). lia.
Qed.

Lemma ctabF_fld_bound : forall a b m lim j tys rs i o,
  ctabF a b m lim j tys rs -> (i < List.length rs)%nat -> In o (str_offs tys) ->
  fld m j tys i o + 8 <= lim /\ fld m j tys i o + 8 <= cend m j tys.
Proof.
  intros a b m lim j tys rs i o H Hi Ho. unfold fld, cend, cbuf.
  pose proof (str_offs_bound tys o Ho) as B. fold (tab_ty tys) in B.
  unfold ctabF, fsY in H. rewrite N2Z.id in H. destruct H as [_ H]. cbn [hdr] in H.
  destruct H as [_ [_ [Cap [Buf [[Cnt _] [Ib _]]]]]]. unfold inb in Ib, Buf.
  pose proof (row_le i (List.length rs) (msize (tab_ty tys)) Hi) as R.
  assert (Lc : N.of_nat (List.length rs) <= Z.to_N (ld m (tab_hdr j + 8) 4)) by lia.
  assert (Mc : msize (tab_ty tys) * N.of_nat (List.length rs) <=
    msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4)) by (apply N.mul_le_mono_l; exact Lc).
  rewrite (N.mul_comm (msize (tab_ty tys)) (N.of_nat (List.length rs))) in Ib, Mc. lia.
Qed.

Lemma ctabF_fields_same : forall a b c d m m' lim j tys rs i o,
  ctabF a b m lim j tys rs -> ctabF c d m lim j tys rs -> agree_union a b c d lim m m' ->
  (i < List.length rs)%nat -> In o (str_offs tys) ->
  ld m' (fld m j tys i o) 4 = ld m (fld m j tys i o) 4 /\
  ld m' (fld m j tys i o + 4) 4 = ld m (fld m j tys i o + 4) 4.
Proof.
  intros a b c d m m' lim j tys rs i o H J Ag Hi Ho.
  destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ H Hi Ho) as [Lim _].
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ H Hi Ho) as [_ O1].
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ J Hi Ho) as [_ O2].
  change (ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tys) + o) with (fld m j tys i o) in O1, O2.
  split; apply ld_ext; intros x Hx; apply Ag; try lia.
  - apply O1; lia. - apply O2; lia. - apply O1; lia. - apply O2; lia.
Qed.

Lemma payloads_transfer : forall m m' j tys n,
  (forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x) ->
  (forall i o, (i < n)%nat -> In o (str_offs tys) ->
     ld m' (fld m j tys i o) 4 = ld m (fld m j tys i o) 4 /\
     ld m' (fld m j tys i o + 4) 4 = ld m (fld m j tys i o + 4) 4) ->
  ins_payloads_out m j tys n -> ins_payloads_out m' j tys n.
Proof.
  intros m m' j tys n Hd Hf H i o x Hi Ho. cbv zeta.
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros y Hy. apply Hd. lia. }
  destruct (Hf i o Hi Ho) as [F0 F4].
  assert (P0 : ldN m' (fld m j tys i o) = ldN m (fld m j tys i o)) by (unfold ldN; rewrite F0; reflexivity).
  rewrite E0, (N.mul_comm (msize (tab_ty tys)) (N.of_nat i)).
  change (ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tys) + o) with (fld m j tys i o).
  rewrite P0, F4. intros Hx W.
  apply (H i o x Hi Ho).
  - cbv zeta. rewrite (N.mul_comm (msize (tab_ty tys)) (N.of_nat i)). exact Hx.
  - unfold ins_write in W |- *. rewrite E0, E8 in W. exact W.
Qed.

Section KeepTrack.
Variables (M : wmodule) (sts : list (list ty)) (outtys : list (list ty))
  (rd : list (list (list value))) (hp h g1 b : N) (m0 : N -> byte).
Local Notation HB := (heap_base (List.length sts)).
Local Notation tabF := (tabF sts hp g1 b m0).
Local Notation wk := (wk sts b m0).

(** The table the keep works on, started at cursor [st], with free gap
    from [lo]: its footprints (none in [g1, st), where the tables before
    it were placed, nor in [lo, b)) and its self-payload separation. *)
Definition ownF (st lo : N) (m : N -> byte) (j : nat) (tys : list ty) (l : list gv) : Prop :=
  tabF lo st m j tys l /\ ins_payloads_out m j tys (List.length l).

(** A table the keep is not working on: some free-gap bound at most [lo_max]. *)
Definition trk (lo_max : N) (m : N -> byte) (j : nat) (tys : list ty) (l : list gv) : Prop :=
  exists st lo, g1 <= lo <= lo_max /\ ownF st lo m j tys l.

Lemma trk_mono : forall lo lo' m j tys l, lo <= lo' -> trk lo m j tys l -> trk lo' m j tys l.
Proof. intros lo lo' m j tys l Le [y [x [Hx O]]]. exists y, x. split; [lia | exact O]. Qed.

Lemma trk_step : forall X1 X2 j lo' m m' k tk rk,
  forallb flat_col tk = true -> k <> j -> wk j lo' X1 -> wk j lo' X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall x, tab_hdr k <= x < tab_hdr k + 12 -> m' x = m x) ->
  trk lo' m k tk rk -> trk lo' m' k tk rk.
Proof.
  intros X1 X2 j lo' m m' k tk rk Flat Ne W1 W2 Ag Hd [st [lo [Lo [T P]]]].
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W1 T) as C1.
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W2 T) as C2.
  exists st, lo. split; [exact Lo |]. split.
  - exact (tabF_step sts hp g1 b m0 _ _ _ _ _ _ _ _ _ _ _ Flat Ne (proj2 Lo) W1 W2 Ag Hd T).
  - apply (payloads_transfer m m' k tk (List.length rk) Hd); [| exact P].
    intros i o Hi Ho. exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ C1 C2 Ag Hi Ho).
Qed.

(** Any footprint fact of a tracked table survives a keep write it avoids. *)
Lemma trk_ctabF : forall X1 X2 j lo' m m' k tk rk a c,
  forallb flat_col tk = true -> k <> j -> wk j lo' X1 -> wk j lo' X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall x, tab_hdr k <= x < tab_hdr k + 12 -> m' x = m x) ->
  trk lo' m k tk rk -> ctabF a c m hp k tk rk -> ctabF a c m' hp k tk rk.
Proof.
  intros X1 X2 j lo' m m' k tk rk a c Flat Ne W1 W2 Ag Hd [st [lo [Lo [T _]]]] H.
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W1 T) as C1.
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W2 T) as C2.
  exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ (tab_ty_yfree tk Flat) Ag Hd C1 C2 H).
Qed.

Lemma ctabF_hdr_facts : forall a b' m lim j tys l, ctabF a b' m lim j tys l ->
  ld m (tab_hdr j + 4) 4 = Z.of_nat (List.length l) /\
  N.of_nat (List.length l) <= Z.to_N (ld m (tab_hdr j + 8) 4) /\
  cend m j tys <= lim /\ tab_hdr j + 12 <= lim /\ cbuf m j <= cend m j tys /\
  (ld m (tab_hdr j + 8) 4 < 2 ^ 32)%Z.
Proof.
  intros a b' m lim j tys l H. unfold ctabF, fsY in H. rewrite N2Z.id in H.
  destruct H as [_ H]. cbn [hdr] in H. destruct H as [_ [Hb [Cap [Buf [[Cnt C32] _]]]]].
  pose proof (ld4_range m (tab_hdr j + 8)) as R8.
  unfold cend, cbuf, inb in *. split; [exact Cnt |]. split; [lia |]. split; [lia |].
  split; [lia |]. split; [lia | lia].
Qed.

(** The keep's pointer patch of row [i], field [o] of the table it works
    on, copying the payload to the free gap at [d]. *)
Lemma own_patch : forall m j tj rj i o st d,
  forallb flat_col tj = true -> (j < List.length sts)%nat ->
  hp < 2 ^ 32 -> HB <= g1 -> g1 <= d -> b <= hp ->
  (forall k tk, nth_error sts k = Some tk -> cend m0 k tk <= g1 \/ b <= cbuf m0 k) ->
  outs tab_base HB (cbuf m j) (cend m j tj - cbuf m j) ->
  (cend m j tj <= d \/ b <= cbuf m j) ->
  st <= d -> ownF st d m j tj rj ->
  (i < List.length rj)%nat -> In o (str_offs tj) ->
  d + Z.to_N (ld m (fld m j tj i o + 4) 4) <= b ->
  let F := fld m j tj i o in
  let n := Z.to_N (ld m (F + 4) 4) in
  let m' := str_patch m F d (ldN m F) n in
  ownF st (d + n) m' j tj rj /\
  (forall x, tab_hdr j <= x < tab_hdr j + 16 -> m' x = m x) /\
  ldN m' F = d /\ ld m' (F + 4) 4 = ld m (F + 4) 4 /\
  (forall i' o', (i' < List.length rj)%nat -> In o' (str_offs tj) -> (i' <> i \/ o' <> o) ->
     ld m' (fld m j tj i' o') 4 = ld m (fld m j tj i' o') 4 /\
     ld m' (fld m j tj i' o' + 4) 4 = ld m (fld m j tj i' o' + 4) 4) /\
  agree_union (cbuf m j) (cend m j tj) d b hp m m'.
Proof.
  intros m j tj rj i o st d Flat J U32 Hg1 Gd Bh Pos CapH CapG Sd [[Hh [Hg [Hu Hc]]] P] Hi Ho Fit F n m'.
  fold F n in Fit.
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ Hh) as [Cnt [Cap [Ce [Hb [Cb C32]]]]].
  destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ Hh Hi Ho) as [FL FC].
  fold F in FL, FC.
  assert (Fb : cbuf m j <= F) by (unfold F, fld; lia).
  assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Fh : F + 4 <= tab_base \/ HB <= F).
  { pose proof (CapH F ltac:(lia) ltac:(lia)) as O1. pose proof (CapH (F + 3) ltac:(lia) ltac:(lia)) as O2.
    unfold tab_hdr, tab_base, heap_base in *. lia. }
  assert (Tb : tab_base <= tab_hdr j) by (unfold tab_hdr; lia).
  assert (Dr : d + n <= cbuf m j \/ cbuf m j + N.of_nat (List.length rj) * msize (tab_ty tj) <= d).
  { destruct CapG as [Le | Le]; [right | left; lia].
    assert (Mc : N.of_nat (List.length rj) * msize (tab_ty tj) <=
      msize (tab_ty tj) * Z.to_N (ld m (tab_hdr j + 8) 4)).
    { rewrite N.mul_comm. apply N.mul_le_mono_l. exact Cap. }
    unfold cend in Le. lia. }
  (* payloads of the table avoid the patched pointer and the copy target *)
  assert (Pay : forall i' o' x, (i' < List.length rj)%nat -> In o' (str_offs tj) ->
     let a' := ldN m (tab_hdr j) + N.of_nat i' * msize (tab_ty tj) + o' in
     ldN m a' <= x < ldN m a' + Z.to_N (ld m (a' + 4) 4) ->
     (x < F \/ F + 4 <= x) /\ (x < d \/ d + n <= x)).
  { intros i' o' x Hi' Ho' a' Hx. split.
    - pose proof (P i' o' x Hi' Ho') as Px. cbv zeta in Px.
      rewrite (N.mul_comm (msize (tab_ty tj)) (N.of_nat i')) in Px. specialize (Px Hx).
      unfold ins_write in Px. unfold F, fld, cbuf in *. unfold cend, cbuf in FC. lia.
    - destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ Hg Hi' Ho') as [O _].
      cbv zeta in O. destruct (O x (proj1 Hx) (proj2 Hx)); lia. }
  assert (Od : forall k tk, nth_error sts k = Some tk -> outs (cbuf m0 k) (cend m0 k tk) d n).
  { intros k tk Ek x Lo Hx. destruct (Pos k tk Ek); lia. }
  assert (Rd : d < 2 ^ 32) by lia.
  assert (EA : F = (ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tj)) + o) by reflexivity.
  assert (Patch : forall a' b'', outs a' b'' d n -> ctabF a' b'' m hp j tj rj -> ctabF a' b'' m' hp j tj rj).
  { intros a' b'' O C. unfold m'. rewrite EA. unfold cbuf in Dr.
    apply (ctabF_patch a' b'' m hp j tj rj i o (ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tj)) d n
      Flat C Hi Ho eq_refl eq_refl); [rewrite <- EA; lia | lia | exact Dr | exact Pay | exact O | lia | exact Rd]. }
  assert (Hd : forall x, tab_hdr j <= x < tab_hdr j + 16 -> m' x = m x).
  { intros x Hx. unfold m'. apply str_patch_out; lia. }
  assert (EF : ldN m' F = d) by (unfold m'; apply str_patch_pointer; exact Rd).
  assert (EF4 : ld m' (F + 4) 4 = ld m (F + 4) 4).
  { apply ld_ext. intros x Hx. unfold m'. apply str_patch_out; lia. }
  assert (Others : forall i' o', (i' < List.length rj)%nat -> In o' (str_offs tj) -> (i' <> i \/ o' <> o) ->
     ld m' (fld m j tj i' o') 4 = ld m (fld m j tj i' o') 4 /\
     ld m' (fld m j tj i' o' + 4) 4 = ld m (fld m j tj i' o' + 4) 4).
  { intros i' o' Hi' Ho' Ne.
    destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ Hh Hi' Ho') as [_ FC'].
    pose proof (fld_apart m j tj i i' o o' Ho Ho' ltac:(destruct Ne; [left | right]; congruence)) as Ap.
    fold F in Ap.
    assert (Fb' : cbuf m j <= fld m j tj i' o') by (unfold fld; lia).
    split; apply ld_ext; intros x Hx; unfold m'; apply str_patch_out; try lia;
      destruct CapG as [Le | Le]; lia. }
  split; [split |].
  - split; [exact (Patch tab_base HB ltac:(intros x Lx Hx; right; lia) Hh) |].
    split; [apply Patch; [intros x Lx Hx; left; lia | eapply ctabF_impl; [| exact Hg]; intros q k0; apply outs_shrink; lia] |].
    split; [apply Patch; [intros x Lx Hx; lia | exact Hu] |].
    intros k tk Ek Nk. exact (Patch _ _ (Od k tk Ek) (Hc k tk Ek Nk)).
  - (* the self-payload separation, with the patched field at [d, d + n) *)
    intros i' o' x Hi' Ho'. cbv zeta.
    assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
    { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Hd. lia. }
    assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
    { apply ld_ext. intros y Hy. apply Hd. lia. }
    unfold ins_write. rewrite E0, E8. rewrite (N.mul_comm (msize (tab_ty tj)) (N.of_nat i')).
    change (ldN m (tab_hdr j) + N.of_nat i' * msize (tab_ty tj) + o') with (fld m j tj i' o').
    destruct (Nat.eq_dec i' i) as [-> | Ni]; [destruct (N.eq_dec o' o) as [-> | No] |].
    + fold F. rewrite EF, EF4. fold n. intros Hx W.
      destruct W as [W | W]; [unfold heap_base, tab_hdr, tab_base in *; lia |].
      destruct CapG as [Le | Le]; unfold cend, cbuf in Le; lia.
    + destruct (Others i o' Hi Ho' (or_intror No)) as [O0 O4].
      unfold ldN at 1 2. rewrite O0, O4. intros Hx W.
      apply (P i o' x Hi Ho'). cbv zeta. rewrite (N.mul_comm (msize (tab_ty tj)) (N.of_nat i)). exact Hx.
      unfold ins_write. exact W.
    + destruct (Others i' o' Hi' Ho' (or_introl Ni)) as [O0 O4].
      unfold ldN at 1 2. rewrite O0, O4. intros Hx W.
      apply (P i' o' x Hi' Ho'). cbv zeta. rewrite (N.mul_comm (msize (tab_ty tj)) (N.of_nat i')). exact Hx.
      unfold ins_write. exact W.
  - split; [exact Hd |]. split; [exact EF |]. split; [exact EF4 |]. split; [exact Others |].
    intros x Hx Ha Hb'. unfold m'. apply str_patch_out; [| lia].
    unfold cend, cbuf in *. lia.
Qed.

(** [keep_tabs]' low-water reset of an array's header. *)
Lemma own_reset : forall st lo m j tj rj,
  forallb flat_col tj = true -> (j < List.length sts)%nat ->
  ownF st lo m j tj rj ->
  let m' := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z) in
  ownF st lo m' j tj rj /\ cbuf m' j = cbuf m j /\ cend m' j tj = cend m j tj /\
  ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4 /\ ld m' (tab_hdr j + 12) 4 = 0%Z /\
  (forall k, k <> j -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x) /\
  agree_union tab_base HB tab_base HB hp m m'.
Proof.
  intros st lo m j tj rj Flat J [[Hh [Hg [Hu Hc]]] P] m'.
  assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Hd : forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x).
  { intros x Hx. unfold m'. apply write4_out. lia. }
  assert (Ag : agree_union tab_base HB tab_base HB hp m m').
  { intros x Hx Ha _. unfold m'. apply write4_out. unfold tab_hdr in *. lia. }
  assert (Y : yfree (tab_ty tj) = true) by exact (tab_ty_yfree tj Flat).
  assert (E0 : cbuf m' j = cbuf m j).
  { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  split; [split |].
  - split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hh) |].
    split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hg) |].
    split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hu) |].
    intros k tk Ek Nk. exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh (Hc k tk Ek Nk)).
  - apply (payloads_transfer m m' j tj (List.length rj) Hd); [| exact P].
    intros i o Hi Ho. exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh Ag Hi Ho).
  - split; [exact E0 |]. split; [unfold cend; rewrite E0, E8; reflexivity |].
    split; [apply ld_ext; intros x Hx; apply Hd; lia |].
    split; [unfold m'; apply ld_write4; lia |].
    split; [| exact Ag].
    intros k Nk x Hx. unfold m'. apply write4_out.
    destruct (Nat.lt_ge_cases k j) as [Lt | Ge].
    + pose proof (tab_hdr_le (S k) j ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
    + assert (Lt : (j < k)%nat) by lia. pose proof (tab_hdr_le (S j) k ltac:(lia)) as L.
      rewrite tab_hdr_S in L. lia.
Qed.

(** [move_tab]'s successful branch on the table it works on: its rows
    copied to the free gap at [d], its capacity reserved after them. *)
Lemma own_move : forall m j tj rj st d,
  forallb flat_col tj = true -> (j < List.length sts)%nat ->
  hp < 2 ^ 32 -> HB <= g1 -> g1 <= d -> b <= hp ->
  (forall k tk, nth_error sts k = Some tk -> cend m0 k tk <= g1 \/ b <= cbuf m0 k) ->
  outs tab_base HB (cbuf m j) (cend m j tj - cbuf m j) ->
  (cend m j tj <= g1 \/ b <= cbuf m j) -> g1 <= cbuf m j ->
  st <= d -> ownF st d m j tj rj ->
  d + (cend m j tj - cbuf m j) <= b ->
  let m' := moved_bytes m j d (cbuf m j) (msize (tab_ty tj) * N.of_nat (List.length rj)) in
  ownF st (d + (cend m j tj - cbuf m j)) m' j tj rj /\
  cbuf m' j = d /\ cend m' j tj = d + (cend m j tj - cbuf m j) /\
  ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4 /\ ld m' (tab_hdr j + 12) 4 = 0%Z /\
  (forall k, k <> j -> (k < List.length sts)%nat -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x) /\
  agree_union tab_base HB d b hp m m' /\
  (forall i o, (i < List.length rj)%nat -> In o (str_offs tj) ->
     ld m' (fld m' j tj i o) 4 = ld m (fld m j tj i o) 4 /\
     ld m' (fld m' j tj i o + 4) 4 = ld m (fld m j tj i o + 4) 4).
Proof.
  intros m j tj rj st d Flat J U32 Hg1 Gd Bh Pos CapH CapG Src Sd [[Hh [Hg [Hu Hc]]] P] Fit m'.
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ Hh) as [Cnt [Cap [Ce [Hb [Cb C32]]]]].
  set (sz := msize (tab_ty tj)) in *.
  set (src := cbuf m j) in *.
  set (len := sz * N.of_nat (List.length rj)) in *.
  assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Caprs : cend m j tj - src = sz * Z.to_N (ld m (tab_hdr j + 8) 4)) by (unfold cend; fold src sz; lia).
  assert (LenCap : len <= sz * Z.to_N (ld m (tab_hdr j + 8) 4)) by (unfold len; apply N.mul_le_mono_l; exact Cap).
  assert (SrcG : outs d b src len).
  { intros x Lo Hi. destruct CapG as [Le | Le]; [| right; lia].
    unfold cend in Le. fold src sz in Le. lia. }
  assert (SrcH : outs tab_base HB src len) by (eapply outs_sub; [| | exact CapH]; lia).
  assert (Rd : d < 2 ^ 32) by lia.
  assert (Dis : d + len <= tab_hdr j \/ tab_hdr j + 16 <= d) by lia.
  destruct (moved_bytes_header m j d src len Rd Dis) as [E0 [E4 [E8 E12]]]. fold m' in E0, E4, E8, E12.
  assert (Copy : forall k, k < len -> m' (d + k) = m (src + k)).
  { intros k Hk. unfold m', moved_bytes. rewrite !write4_out by lia. unfold copy_bytes.
    replace ((d <=? d + k) && (d + k <? d + len)) with true
      by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
    f_equal. lia. }
  assert (Moved : forall e f, ctabF e f m hp j tj rj -> outs e f d len -> ctabF e f m' hp j tj rj).
  { intros e f K O. unfold m', src, len, sz.
    apply (moved_ctabF_gen (List.length sts) j tj rj m hp d b d e f J Flat U32); try lia; try assumption. }
  assert (EB : cbuf m' j = d) by (unfold cbuf; exact E0).
  assert (EE : cend m' j tj = d + (cend m j tj - src)).
  { unfold cend at 1. rewrite EB, E8. fold sz. rewrite Caprs. reflexivity. }
  assert (Words : forall i o, (i < List.length rj)%nat -> In o (str_offs tj) ->
     ld m' (fld m' j tj i o) 4 = ld m (fld m j tj i o) 4 /\
     ld m' (fld m' j tj i o + 4) 4 = ld m (fld m j tj i o + 4) 4).
  { intros i o Hi Ho. pose proof (str_offs_bound tj o Ho) as Ob. fold (tab_ty tj) sz in Ob.
    pose proof (row_le i (List.length rj) sz Hi) as R.
    assert (Lin : N.of_nat (List.length rj) * sz = len) by (unfold len; lia).
    unfold fld. rewrite EB. fold src sz.
    split; apply ld_shift; intros k Hk.
    - replace (d + N.of_nat i * sz + o + k) with (d + (N.of_nat i * sz + o + k)) by lia.
      rewrite Copy by lia. f_equal. lia.
    - replace (d + N.of_nat i * sz + o + 4 + k) with (d + (N.of_nat i * sz + o + 4 + k)) by lia.
      rewrite Copy by lia. f_equal. lia. }
  split; [split |].
  - split; [apply Moved; [exact Hh | intros x Lx Hx; right; lia] |].
    split; [apply Moved; [eapply ctabF_impl; [| exact Hg]; intros q k0; apply outs_shrink; lia | intros x Lx Hx; left; lia] |].
    split; [apply Moved; [exact Hu | intros x Lx Hx; lia] |].
    intros k tk Ek Nk. apply Moved; [exact (Hc k tk Ek Nk) |].
    intros x Lx Hx. destruct (Pos k tk Ek); lia.
  - (* payloads read through the copied rows *)
    intros i o x Hi Ho. cbv zeta. pose proof (str_offs_bound tj o Ho) as Ob. fold (tab_ty tj) sz in Ob.
    pose proof (row_le i (List.length rj) sz Hi) as R.
    assert (Lin : N.of_nat (List.length rj) * sz = len) by (unfold len; lia).
    assert (W : forall k, k < 8 -> m' (d + sz * N.of_nat i + o + k) = m (src + sz * N.of_nat i + o + k)).
    { intros k Hk. replace (d + sz * N.of_nat i + o + k) with (d + (sz * N.of_nat i + o + k)) by lia.
      rewrite Copy by lia. f_equal. lia. }
    assert (W0 : ld m' (d + sz * N.of_nat i + o) 4 = ld m (src + sz * N.of_nat i + o) 4).
    { apply ld_shift. intros k Hk. apply W. lia. }
    assert (W4 : ld m' (d + sz * N.of_nat i + o + 4) 4 = ld m (src + sz * N.of_nat i + o + 4) 4).
    { apply ld_shift. intros k Hk. rewrite <- !N.add_assoc. rewrite !(N.add_assoc o).
      replace (d + (sz * N.of_nat i + (o + 4 + k))) with (d + sz * N.of_nat i + o + (4 + k)) by lia.
      replace (src + (sz * N.of_nat i + (o + 4 + k))) with (src + sz * N.of_nat i + o + (4 + k)) by lia.
      apply W. lia. }
    unfold ins_write. rewrite E0, E8. fold sz. unfold ldN at 1 2. rewrite W0, W4.
    intros Hx Wr.
    pose proof (P i o x Hi Ho) as Px. cbv zeta in Px. fold sz src in Px. specialize (Px Hx).
    destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ Hg Hi Ho) as [O _]. cbv zeta in O.
    fold sz src in O. rewrite (N.mul_comm (N.of_nat i) sz) in O. specialize (O x (proj1 Hx) (proj2 Hx)).
    destruct Wr as [Wh | Wb]; [apply Px; left; exact Wh |].
    rewrite <- Caprs in Wb. clearbody src sz len.
    destruct O as [O | O]; [lia |].
    pose proof (N.lt_le_trans _ _ _ (proj2 Wb) Fit) as Xb.
    exact (N.lt_irrefl _ (N.lt_le_trans _ _ _ Xb O)).
  - split; [exact EB |]. split; [exact EE |]. split; [exact E4 |]. split; [exact E12 |].
    split.
    + intros k Nk Kn x Hx. unfold m'. apply moved_bytes_out; [| unfold heap_base, tab_hdr, tab_base in *; lia].
      destruct (Nat.lt_ge_cases k j) as [Lt | Ge].
      * pose proof (tab_hdr_le (S k) j ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
      * assert (Lt : (j < k)%nat) by lia. pose proof (tab_hdr_le (S j) k ltac:(lia)) as L.
        rewrite tab_hdr_S in L. lia.
    + split; [| exact Words].
      intros x Hx Ha Hb'. unfold m'. apply moved_bytes_out; [unfold tab_hdr in *; lia | lia].
Qed.

End KeepTrack.

Timeout 300 Print Assumptions own_reset.
Timeout 300 Print Assumptions own_move.
Timeout 300 Print Assumptions own_patch.
Timeout 300 Print Assumptions str_offs_disjoint.
Timeout 300 Print Assumptions fld_apart.
Timeout 300 Print Assumptions ctabF_fields_same.
Timeout 300 Print Assumptions payloads_transfer.
Timeout 300 Print Assumptions trk_step.
