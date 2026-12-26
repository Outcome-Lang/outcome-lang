(** * The keep epilogue run: invariants of the tables it is not working on

    [oth j d0 f d m]: while [keep_tabs] works on table [j] (having started
    it at cursor [d0]), every other table is tracked ([trk d0]); a table it
    already finished meets its retained bound when the flag is still 0
    ([retk]); one it has not reached keeps its header and its low-water
    facts ([lwf1]/[lwf2]); the outputs and the static data keep theirs.
    [oth_step]: every keep write in the worked table's region and the free
    gap keeps all of it. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedLoadOwn
  GirWasmCarriedScan GirWasmFootUnion3 GirWasmCarriedRowPatch GirWasmSim GirWasmCarriedKeepMem
  GirWasmCarriedKeepTrack GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmTickOut GirWasmFrag
  GirWasmCarriedTab.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition pstart (m : N -> byte) (j : nat) (tys : list ty) (i : nat) (o : N) : N :=
  ldN m (fld m j tys i o).
Definition pend (m : N -> byte) (j : nat) (tys : list ty) (i : nat) (o : N) : N :=
  ldN m (fld m j tys i o) + Z.to_N (ld m (fld m j tys i o + 4) 4).

Definition isYA (t : gty) : bool := match t with YA _ => true | _ => false end.

(** Header words 0..16 and every string field's two words of table [j]'s
    first [n] rows are the same in [m] and [m']. *)
Definition same_tab (m m' : N -> byte) (j : nat) (tys : list ty) (n : nat) : Prop :=
  (forall x, tab_hdr j <= x < tab_hdr j + 16 -> m' x = m x) /\
  forall i o, (i < n)%nat -> In o (str_offs tys) ->
    ld m' (fld m j tys i o) 4 = ld m (fld m j tys i o) 4 /\
    ld m' (fld m j tys i o + 4) 4 = ld m (fld m j tys i o + 4) 4.

Lemma same_tab_meta : forall m m' j tys n, same_tab m m' j tys n ->
  cbuf m' j = cbuf m j /\ cend m' j tys = cend m j tys /\
  ld m' (tab_hdr j + 12) 4 = ld m (tab_hdr j + 12) 4 /\
  forall i o, (i < n)%nat -> In o (str_offs tys) ->
    pstart m' j tys i o = pstart m j tys i o /\ pend m' j tys i o = pend m j tys i o.
Proof.
  intros m m' j tys n [Hd Hf].
  assert (E0 : cbuf m' j = cbuf m j).
  { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  split; [exact E0 |]. split; [unfold cend; rewrite E0, E8; reflexivity |].
  split; [apply ld_ext; intros x Hx; apply Hd; lia |].
  intros i o Hi Ho. destruct (Hf i o Hi Ho) as [F0 F4].
  assert (Ef : fld m' j tys i o = fld m j tys i o) by (unfold fld; rewrite E0; reflexivity).
  unfold pstart, pend. rewrite Ef. unfold ldN. rewrite F0, F4. split; reflexivity.
Qed.

Section KeepRun.
Variables (M : wmodule) (sts : list (list ty)) (tgs : list gty) (rows : list (list gv))
  (outtys : list (list ty)) (rd : list (list (list value)))
  (hp h g1 b : N) (m0 : N -> byte).
Local Notation HB := (heap_base (List.length sts)).
Local Notation tabF := (tabF sts hp g1 b m0).
Local Notation wk := (wk sts b m0).
Local Notation trk := (trk sts hp g1 b m0).
Local Notation ownF := (ownF sts hp g1 b m0).
Local Notation outsF := (outsF sts outtys rd hp h g1 b m0).
Local Notation dataF := (dataF M sts g1 m0).

(** A finished table's retained bound, while the flag is 0. *)
Definition retk (f : Z) (d : N) (m : N -> byte) (k : nat) (tk : list ty) (n : nat) : Prop :=
  Z.eqb (wrap I32 f) 0 = true ->
  cend m k tk <= d /\ forall i o, (i < n)%nat -> In o (str_offs tk) -> pend m k tk i o <= d.

(** A payload starting below global 1 ends there. *)
Definition lwf1 (m : N -> byte) (k : nat) (tk : list ty) (n : nat) : Prop :=
  forall i o, (i < n)%nat -> In o (str_offs tk) -> pstart m k tk i o < g1 -> pend m k tk i o <= g1.

(** What the keep boundary gives instead of [lwf1]: [lwf1], or no gap
    ([g1 = b]) and a nonempty capacity at or above the base. In the second
    case the keep never needs [lwf1]: such a table cannot move into the
    empty gap, so its move sets the flag (only while the flag is 0 does
    the keep use [lwf1]). A fresh array of a step whose inputs leave no gap
    is in that case: nothing but provenance keeps its payloads from
    straddling global 1. *)
Definition lwf1x (m : N -> byte) (k : nat) (tk : list ty) (n : nat) : Prop :=
  lwf1 m k tk n \/ (g1 = b /\ b <= cbuf m k /\ cbuf m k < cend m k tk).

(** A carried table's low-water word: when its buffer is below global 1,
    the strings of the rows below it start below global 1 or end there.
    (An empty string's pointer may be global 1 itself: a keep that moves
    an empty string last leaves it at its final cursor, the next step's
    global 1.) A buffer at or above global 1, one an insertion outgrew,
    needs nothing: the keep moves it and resets the word, or keeps the
    whole arena; its rows below the word need not be the old rows (the
    grown buffer holds the merge, and the insertion leaves the word). *)
Definition lwf2 (m : N -> byte) (k : nat) (tk : list ty) (n : nat) (tg : gty) : Prop :=
  isYA tg = false -> exists lo, ld m (tab_hdr k + 12) 4 = Z.of_nat lo /\ (lo <= n)%nat /\
    (cbuf m k < g1 -> forall i o, (i < lo)%nat -> In o (str_offs tk) ->
       pstart m k tk i o < g1 \/ pend m k tk i o <= g1).

Lemma retk_transfer : forall f f' d d' m m' k tk n,
  (Z.eqb (wrap I32 f') 0 = true -> Z.eqb (wrap I32 f) 0 = true) -> d <= d' ->
  same_tab m m' k tk n -> retk f d m k tk n -> retk f' d' m' k tk n.
Proof.
  intros f f' d d' m m' k tk n Hf Hd S R F0.
  destruct (same_tab_meta _ _ _ _ _ S) as [E0 [E8 [E12 Ep]]].
  destruct (R (Hf F0)) as [Ce Pe]. rewrite E8. split; [lia |].
  intros i o Hi Ho. destruct (Ep i o Hi Ho) as [_ ->]. specialize (Pe i o Hi Ho). lia.
Qed.

Lemma lwf1_transfer : forall m m' k tk n, same_tab m m' k tk n -> lwf1 m k tk n -> lwf1 m' k tk n.
Proof.
  intros m m' k tk n S L i o Hi Ho Hs.
  destruct (same_tab_meta _ _ _ _ _ S) as [_ [_ [_ Ep]]]. destruct (Ep i o Hi Ho) as [Es Ee].
  rewrite Es in Hs. rewrite Ee. exact (L i o Hi Ho Hs).
Qed.

Lemma lwf1x_transfer : forall m m' k tk n, same_tab m m' k tk n -> lwf1x m k tk n -> lwf1x m' k tk n.
Proof.
  intros m m' k tk n S [L | [Eg [Lb Lc]]]; [left; exact (lwf1_transfer _ _ _ _ _ S L) |].
  destruct (same_tab_meta _ _ _ _ _ S) as [E0 [E8 _]]. right. rewrite E0, E8. auto.
Qed.

Lemma lwf2_transfer : forall m m' k tk n tg, same_tab m m' k tk n -> lwf2 m k tk n tg -> lwf2 m' k tk n tg.
Proof.
  intros m m' k tk n tg S L Y. destruct (L Y) as [lo [El [Le Lb]]].
  destruct (same_tab_meta _ _ _ _ _ S) as [E0 [_ [E12 Ep]]].
  exists lo. split; [rewrite E12; exact El |]. split; [exact Le |].
  intros Cb i o Hi Ho. rewrite E0 in Cb. destruct (Ep i o ltac:(lia) Ho) as [Es Ee]. rewrite Es, Ee.
  exact (Lb Cb i o Hi Ho).
Qed.

(** A tracked table's header and fields survive a keep write it avoids. *)
Lemma trk_same_tab : forall X1 X2 j lo' m m' k tk rk,
  k <> j -> wk j lo' X1 -> wk j lo' X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x) ->
  trk lo' m k tk rk -> same_tab m m' k tk (List.length rk).
Proof.
  intros X1 X2 j lo' m m' k tk rk Ne W1 W2 Ag Hd [st [lo [Lo [T _]]]].
  split; [exact Hd |]. intros i o Hi Ho.
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W1 T) as C1.
  pose proof (tabF_wk sts hp g1 b m0 _ _ _ _ _ _ _ _ _ Ne (proj2 Lo) W2 T) as C2.
  exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ C1 C2 Ag Hi Ho).
Qed.

(** Where a table's capacity may lie: inside its initial one, in the
    block [a, e) of the gap, or nowhere (empty). *)
Definition plc (a e : N) (m : N -> byte) (k : nat) (tk : list ty) : Prop :=
  (cbuf m0 k <= cbuf m k /\ cend m k tk <= cend m0 k tk) \/
  (a <= cbuf m k /\ cend m k tk <= e) \/ cend m k tk <= cbuf m k.

(** A finished table's capacity: initial, or in the gap below [e]. *)
Definition capF (e : N) (m : N -> byte) (k : nat) (tk : list ty) : Prop := plc g1 e m k tk.

(** The cross-table facts: a table not yet reached ([u <= k]) has no
    footprint in the gap; a finished one ([k < j]) has its capacity placed
    below [e]; two finished ones keep their footprints out of each
    other's capacity, and their capacities apart. *)
Definition finX (j u : nat) (e : N) (m : N -> byte) : Prop :=
  (forall k tk rk, (u <= k)%nat -> nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF g1 b m hp k tk rk) /\
  (forall k tk, (k < j)%nat -> nth_error sts k = Some tk -> capF e m k tk) /\
  (forall k k' tk tk' rk, (k < j)%nat -> (k' < j)%nat -> k <> k' -> nth_error sts k = Some tk ->
     nth_error sts k' = Some tk' -> nth_error rows k = Some rk ->
     ctabF (cbuf m k') (cend m k' tk') m hp k tk rk) /\
  (forall k k' tk tk', (k < j)%nat -> (k' < j)%nat -> k <> k' -> nth_error sts k = Some tk ->
     nth_error sts k' = Some tk' ->
     outs (cbuf m k) (cend m k tk) (cbuf m k') (cend m k' tk' - cbuf m k')).

(** Everything but the worked table [j]. *)
Definition oth (j : nat) (d0 : N) (f : Z) (d : N) (m : N -> byte) : Prop :=
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk -> k <> j -> trk d0 m k tk rk) /\
  (forall k tk rk, (k < j)%nat -> nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     retk f d m k tk (List.length rk)) /\
  (forall k tk rk tg, (j < k)%nat -> nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     nth_error tgs k = Some tg -> lwf1x m k tk (List.length rk) /\ lwf2 m k tk (List.length rk) tg) /\
  (forall k, (j < k)%nat -> (k < List.length sts)%nat ->
     forall x, tab_hdr k <= x < tab_hdr k + 16 -> m x = m0 x) /\
  outsF m /\ dataF m /\ finX j (S j) d0 m.

Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis G1hp : g1 <= hp.
Hypothesis HBg1 : HB <= g1.

Lemma flat_nth : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true.
Proof.
  intros k tk Ek. rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In. exact Ek.
Qed.

(** The cross-table facts survive a keep write in two keep regions of
    the worked table [j] that keeps every other header. *)
Lemma finX_step : forall X1 X2 j u d0 e m m',
  (j < u)%nat -> wk j d0 X1 -> wk j d0 X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall k, k <> j -> (k < List.length sts)%nat -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x) ->
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk -> k <> j -> trk d0 m k tk rk) ->
  finX j u e m -> finX j u e m'.
Proof.
  intros X1 X2 j u d0 e m m' Ju W1 W2 Ag Hd T [U [C [P1 P2]]].
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  assert (Hm : forall k tk, nth_error sts k = Some tk -> k <> j ->
    cbuf m' k = cbuf m k /\ cend m' k tk = cend m k tk).
  { intros k tk Ek Ne.
    assert (E0 : cbuf m' k = cbuf m k).
    { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (Hd k Ne (Kn k tk Ek)). lia. }
    split; [exact E0 |]. unfold cend. rewrite E0. f_equal. f_equal. f_equal.
    apply ld_ext. intros x Hx. apply (Hd k Ne (Kn k tk Ek)). lia. }
  assert (Keep : forall k tk rk a c, nth_error sts k = Some tk -> nth_error rows k = Some rk -> k <> j ->
    ctabF a c m hp k tk rk -> ctabF a c m' hp k tk rk).
  { intros k tk rk a c Ek Er Ne H.
    apply (trk_ctabF sts hp g1 b m0 X1 X2 j d0 m m' k tk rk a c (flat_nth k tk Ek) Ne W1 W2 Ag);
      [intros x Hx; apply (Hd k Ne (Kn k tk Ek)); lia | exact (T k tk rk Ek Er Ne) | exact H]. }
  split; [| split; [| split]].
  - intros k tk rk Lk Ek Er. apply (Keep k tk rk g1 b Ek Er ltac:(lia)). exact (U k tk rk Lk Ek Er).
  - intros k tk Lk Ek. destruct (Hm k tk Ek ltac:(lia)) as [E0 E1].
    unfold capF, plc. rewrite E0, E1. exact (C k tk Lk Ek).
  - intros k k' tk tk' rk Lk Lk' Ne Ek Ek' Er. destruct (Hm k' tk' Ek' ltac:(lia)) as [E0 E1].
    rewrite E0, E1. apply (Keep k tk rk _ _ Ek Er ltac:(lia)). exact (P1 k k' tk tk' rk Lk Lk' Ne Ek Ek' Er).
  - intros k k' tk tk' Lk Lk' Ne Ek Ek'. destruct (Hm k tk Ek ltac:(lia)) as [E0 E1].
    destruct (Hm k' tk' Ek' ltac:(lia)) as [E2 E3]. rewrite E0, E1, E2, E3.
    exact (P2 k k' tk tk' Lk Lk' Ne Ek Ek').
Qed.

(** A keep write in two keep regions of the worked table [j], keeping
    every other header, keeps everything but [j]. *)
Lemma oth_step : forall X1 X2 j d0 f f' d d' m m',
  g1 <= d0 -> d <= d' -> (Z.eqb (wrap I32 f') 0 = true -> Z.eqb (wrap I32 f) 0 = true) ->
  wk j d0 X1 -> wk j d0 X2 ->
  agree_union (fst X1) (snd X1) (fst X2) (snd X2) hp m m' ->
  (forall k, k <> j -> (k < List.length sts)%nat -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x) ->
  oth j d0 f d m -> oth j d0 f' d' m'.
Proof.
  intros X1 X2 j d0 f f' d d' m m' Gd Le Hf W1 W2 Ag Hd [T [R [L [H0 [O [D X]]]]]].
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros k tk rk Ek Er Ne.
    eapply (trk_step sts hp g1 b m0 X1 X2 j d0 m m' k tk rk (flat_nth k tk Ek) Ne W1 W2 Ag);
      [intros x Hx; apply (Hd k Ne (Kn k tk Ek)); lia | exact (T k tk rk Ek Er Ne)].
  - intros k tk rk Lt Ek Er. apply (retk_transfer f f' d d' m m' k tk _ Hf Le); [| exact (R k tk rk Lt Ek Er)].
    apply (trk_same_tab X1 X2 j d0 m m' k tk rk ltac:(lia) W1 W2 Ag); [| exact (T k tk rk Ek Er ltac:(lia))].
    exact (Hd k ltac:(lia) (Kn k tk Ek)).
  - intros k tk rk tg Lt Ek Er Eg.
    assert (S : same_tab m m' k tk (List.length rk)).
    { apply (trk_same_tab X1 X2 j d0 m m' k tk rk ltac:(lia) W1 W2 Ag); [| exact (T k tk rk Ek Er ltac:(lia))].
      exact (Hd k ltac:(lia) (Kn k tk Ek)). }
    destruct (L k tk rk tg Lt Ek Er Eg) as [L1 L2].
    split; [exact (lwf1x_transfer _ _ _ _ _ S L1) | exact (lwf2_transfer _ _ _ _ _ _ S L2)].
  - intros k Lt Kl x Hx. rewrite (Hd k ltac:(lia) Kl x Hx). exact (H0 k Lt Kl x Hx).
  - exact (outsF_step sts outtys rd hp h g1 b m0 X1 X2 j d0 m m' Gd W1 W2 Ag O).
  - exact (dataF_step M sts hp g1 b m0 X1 X2 j d0 m m' Gd G1hp W1 W2 Ag D).
  - exact (finX_step X1 X2 j (S j) d0 d0 m m' (Nat.lt_succ_diag_r j) W1 W2 Ag Hd T X).
Qed.

(** Only the flag and the cursor change. *)
Lemma oth_flag : forall j d0 f f' d d' m,
  d <= d' -> (Z.eqb (wrap I32 f') 0 = true -> Z.eqb (wrap I32 f) 0 = true) ->
  oth j d0 f d m -> oth j d0 f' d' m.
Proof.
  intros j d0 f f' d d' m Le Hf [T [R [L [H0 [O D]]]]].
  split; [exact T |]. split; [| exact (conj L (conj H0 (conj O D)))].
  intros k tk rk Lt Ek Er. apply (retk_transfer f f' d d' m m k tk _ Hf Le); [| exact (R k tk rk Lt Ek Er)].
  split; [intros; reflexivity | intros; split; reflexivity].
Qed.

Hypothesis Bnds : g1 <= b /\ b <= hp /\ hp < 2 ^ 32.
Hypothesis Pos : forall k tk, nth_error sts k = Some tk -> cend m0 k tk <= g1 \/ b <= cbuf m0 k.
Hypothesis CapH0 : forall k tk, nth_error sts k = Some tk ->
  outs tab_base HB (cbuf m0 k) (cend m0 k tk - cbuf m0 k).
Hypothesis CapD0 : forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
  outs (cbuf m0 i) (cend m0 i ti) (cbuf m0 j) (cend m0 j tj - cbuf m0 j).

(** Two placed capacities in disjoint gap blocks are apart. *)
Lemma plc_apart : forall k k' tk tk' m a1 e1 a2 e2,
  nth_error sts k = Some tk -> nth_error sts k' = Some tk' -> k <> k' ->
  g1 <= a1 -> e1 <= b -> g1 <= a2 -> e2 <= b -> (e1 <= a2 \/ e2 <= a1) ->
  plc a1 e1 m k tk -> plc a2 e2 m k' tk' ->
  outs (cbuf m k) (cend m k tk) (cbuf m k') (cend m k' tk' - cbuf m k').
Proof.
  intros k k' tk tk' m a1 e1 a2 e2 Ek Ek' Ne G1 E1 G2 E2 Ap P1 P2 x Lo Hi.
  pose proof (Pos k tk Ek) as Q1. pose proof (Pos k' tk' Ek') as Q2.
  destruct P1 as [P1 | [P1 | P1]]; destruct P2 as [P2 | [P2 | P2]]; try lia.
  pose proof (CapD0 k k' tk tk' Ek Ek' Ne x ltac:(lia) ltac:(lia)). lia.
Qed.

(** A table about to be worked on, with no footprint in the gap, starts
    at cursor [d]. *)
Lemma ownF_begin : forall st lo d m j tj rj, g1 <= d -> d <= b ->
  ownF st lo m j tj rj -> ctabF g1 b m hp j tj rj -> ownF d d m j tj rj.
Proof.
  intros st lo d m j tj rj Gd Db [[Hh [_ [_ Hc]]] P] G. split; [| exact P].
  split; [exact Hh |]. split; [| split; [| exact Hc]];
    (eapply ctabF_impl; [| exact G]); intros q k; apply outs_shrink; lia.
Qed.

(** The table [keep_tabs] works on, started at cursor [d0]: its region [R]
    is its initial capacity, or the gap from [d0] it moved to. [doneP]:
    the string fields already scanned, whose payloads are retained by the
    cursor while the flag is 0. *)
Definition wrk (j : nat) (tj : list ty) (rj : list gv) (d0 : N) (R : N * N)
    (doneP : nat -> N -> Prop) (f : Z) (d : N) (m : N -> byte) : Prop :=
  ownF d0 d m j tj rj /\
  (cend m j tj <= d \/ b <= cbuf m j) /\
  (R = (cbuf m0 j, cend m0 j tj) \/ R = (d0, b)) /\ fst R <= cbuf m j /\ cend m j tj <= snd R /\
  outs tab_base HB (cbuf m j) (cend m j tj - cbuf m j) /\
  (forall i o, (i < List.length rj)%nat -> In o (str_offs tj) -> doneP i o ->
     Z.eqb (wrap I32 f) 0 = true -> pstart m j tj i o < g1 \/ pend m j tj i o <= d) /\
  (Z.eqb (wrap I32 f) 0 = true -> lwf1 m j tj (List.length rj)) /\
  (Z.eqb (wrap I32 f) 0 = true -> cend m j tj <= d).

Lemma wrk_wk : forall j tj rj d0 R doneP f d m, nth_error sts j = Some tj ->
  wrk j tj rj d0 R doneP f d m -> wk j d0 R.
Proof.
  intros j tj rj d0 R doneP f d m Ej W. destruct W as (_ & _ & [-> | ->] & _).
  - right. left. exists tj. split; [exact Ej | reflexivity].
  - right. right. exists d0. split; [lia | reflexivity].
Qed.

Lemma hdr_outside_R : forall j tj d0 R k x, nth_error sts j = Some tj ->
  (k < List.length sts)%nat -> tab_hdr k <= x < tab_hdr k + 16 ->
  (R = (cbuf m0 j, cend m0 j tj) \/ R = (d0, b)) -> g1 <= d0 -> x < fst R \/ snd R <= x.
Proof.
  intros j tj d0 R k x Ej Kn Hx [-> | ->] Gd; cbn [fst snd].
  - destruct (N.lt_ge_cases x (cbuf m0 j)) as [Lt | Ge]; [left; exact Lt |].
    destruct (N.lt_ge_cases x (cend m0 j tj)) as [Lt | Ge']; [| right; exact Ge'].
    exfalso. destruct (CapH0 j tj Ej x Ge ltac:(lia)); unfold heap_base, tab_hdr, tab_base in *; lia.
  - left. unfold heap_base, tab_hdr, tab_base in *. lia.
Qed.

Lemma wrk_flag : forall j tj rj d0 R doneP doneP' f f' d m,
  Z.eqb (wrap I32 f') 0 = false ->
  wrk j tj rj d0 R doneP f d m -> wrk j tj rj d0 R doneP' f' d m.
Proof.
  intros j tj rj d0 R doneP doneP' f f' d m F0 (O & C & Rf & R1 & R2 & CH & Q & L1 & RC).
  refine (conj O (conj C (conj Rf (conj R1 (conj R2 (conj CH (conj _ (conj _ _)))))))).
  - intros i o Hi Ho Hd F'. rewrite F0 in F'. discriminate.
  - intros F'. rewrite F0 in F'. discriminate.
  - intros F'. rewrite F0 in F'. discriminate.
Qed.

(** The worked table [j], finished at cursor [d] (started at [d0]), joins
    the finished tables: its capacity is initial or in [d0, d), its
    footprints avoid [g1, d0) and the earlier capacities; the earlier
    tables' footprints avoid [d0, b). *)
Lemma finX_finish : forall j tj rj d0 R doneP f d m,
  nth_error sts j = Some tj -> nth_error rows j = Some rj ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  wrk j tj rj d0 R doneP f d m ->
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk -> k <> j -> trk d0 m k tk rk) ->
  finX j (S j) d0 m -> finX (S j) (S j) d m.
Proof.
  intros j tj rj d0 R doneP f d m Ej Er Gd0 D0 Db W T [U [C [P1 P2]]].
  destruct W as ([[Hh [Hg [Hu Hc]]] Pj] & Cg & Rf & R1 & R2 & CH & _).
  assert (Cj : plc d0 d m j tj).
  { destruct Rf as [Ef | Ef]; rewrite Ef in R1, R2; cbn [fst snd] in R1, R2.
    - left. split; [exact R1 | exact R2].
    - destruct Cg as [Le | Le]; [right; left; split; [exact R1 | exact Le] | right; right; lia]. }
  assert (Mono : forall k tk, (k < j)%nat -> nth_error sts k = Some tk -> plc g1 d0 m k tk).
  { intros k tk Lk Ek. exact (C k tk Lk Ek). }
  split; [| split; [| split]].
  - intros k tk rk Lk Ek Erk. exact (U k tk rk Lk Ek Erk).
  - intros k tk Lk Ek. unfold capF. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-.
      destruct Cj as [X | [X | X]]; [left; exact X | right; left; lia | right; right; exact X].
    + destruct (Mono k tk ltac:(lia) Ek) as [X | [X | X]]; [left; exact X | right; left; lia | right; right; exact X].
  - intros k k' tk tk' rk Lk Lk' Ne Ek Ek' Erk.
    destruct (Nat.eq_dec k j) as [-> | Nk]; [| destruct (Nat.eq_dec k' j) as [-> | Nk']].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      destruct (Mono k' tk' ltac:(lia) Ek') as [X | [X | X]].
      * eapply ctabF_impl; [| exact (Hc k' tk' Ek' (not_eq_sym Ne))]. intros q n. apply outs_shrink; lia.
      * eapply ctabF_impl; [| exact Hu]. intros q n. apply outs_shrink; lia.
      * eapply ctabF_impl; [| exact Hh]. intros q n _ x _ _. lia.
    + rewrite Ej in Ek'. injection Ek' as <-.
      destruct (T k tk rk Ek Erk Nk) as [stk [lok [Lo [[Kh [Kg [Ku Kc]]] _]]]].
      destruct Cj as [X | [X | X]].
      * eapply ctabF_impl; [| exact (Kc j tj Ej (not_eq_sym Nk))]. intros q n. apply outs_shrink; lia.
      * eapply ctabF_impl; [| exact Kg]. intros q n. apply outs_shrink; lia.
      * eapply ctabF_impl; [| exact Kh]. intros q n _ x _ _. lia.
    + exact (P1 k k' tk tk' rk ltac:(lia) ltac:(lia) Ne Ek Ek' Erk).
  - intros k k' tk tk' Lk Lk' Ne Ek Ek'.
    destruct (Nat.eq_dec k j) as [-> | Nk]; [| destruct (Nat.eq_dec k' j) as [-> | Nk']].
    + rewrite Ej in Ek. injection Ek as <-.
      exact (plc_apart j k' tj tk' m d0 d g1 d0 Ej Ek' Ne Gd0 Db (N.le_refl g1) ltac:(lia) ltac:(lia)
        Cj (Mono k' tk' ltac:(lia) Ek')).
    + rewrite Ej in Ek'. injection Ek' as <-.
      exact (plc_apart k j tk tj m g1 d0 d0 d Ek Ej Ne (N.le_refl g1) ltac:(lia) Gd0 Db ltac:(lia)
        (Mono k tk ltac:(lia) Ek) Cj).
    + exact (P2 k k' tk tk' ltac:(lia) ltac:(lia) Ne Ek Ek').
Qed.

Lemma flag1 : Z.eqb (wrap I32 1) 0 = false.
Proof. reflexivity. Qed.

Lemma keep_str_flagv : forall kp' ks' kl' kd' kf' o p d b' g1' s zs zl zf,
  NoDup [0%nat; kp'; ks'; kl'; kd'; kf'] ->
  lv s ks' (V32 zs) -> lv s kl' (V32 zl) -> lv s kd' (V32 d) -> lv s kf' (V32 zf) ->
  let q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 in
  let n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 in
  lv (keep_str_state ks' kl' kd' kf' o p d b' g1' s) kf'
    (V32 (if (g1' <=? q)%Z && negb (n <=? b' - d)%Z then 1%Z else zf)).
Proof.
  intros kp' ks' kl' kd' kf' o p d b' g1' s zs zl zf Ns Ks Kl Kd Kf. cbv zeta. unfold keep_str_state.
  repeat destruct (Z.leb _ _); cbn [andb negb]; klvs.
Qed.

Lemma keep_str_mem : forall ks' kl' kd' kf' o p d b' g1' s,
  let q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4 in
  let n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 in
  mem_bytes (s_mem (keep_str_state ks' kl' kd' kf' o p d b' g1' s)) =
    if (g1' <=? q)%Z && (n <=? b' - d)%Z then
      str_patch (mem_bytes (s_mem s)) (Z.to_N p + o) (Z.to_N d) (Z.to_N q) (Z.to_N n)
    else mem_bytes (s_mem s).
Proof. intros. cbv zeta. unfold keep_str_state. repeat destruct (Z.leb _ _); reflexivity. Qed.

Lemma wrk_done : forall j tj rj d0 R doneP doneP' f d m,
  (forall i o, (i < List.length rj)%nat -> In o (str_offs tj) -> doneP' i o ->
     doneP i o \/ pstart m j tj i o < g1) ->
  wrk j tj rj d0 R doneP f d m -> wrk j tj rj d0 R doneP' f d m.
Proof.
  intros j tj rj d0 R doneP doneP' f d m Hd (O & C & Rf & R1 & R2 & CH & Q & L1 & RC).
  refine (conj O (conj C (conj Rf (conj R1 (conj R2 (conj CH (conj _ (conj L1 RC)))))))).
  intros i o Hi Ho Dp F0.
  destruct (Hd i o Hi Ho Dp) as [D | D]; [exact (Q i o Hi Ho D F0) | left; exact D].
Qed.

Variables (kp ke ks kl kd kf kq : nat).
Hypothesis Nd : NoDup [0%nat; kp; ke; ks; kl; kd; kf; kq].

(** One [keep_str] on the worked table's row [i], field [o]. *)
Lemma str_step : forall j tj rj d0 R doneP f d s i o zs zl,
  nth_error sts j = Some tj -> (j < List.length sts)%nat ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) ->
  wrk j tj rj d0 R doneP f d (mem_bytes (s_mem s)) -> oth j d0 f d (mem_bytes (s_mem s)) ->
  (i < List.length rj)%nat -> In o (str_offs tj) ->
  let s' := keep_str_state ks kl kd kf o
    (Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj)))
    (Z.of_N d) (Z.of_N b) (Z.of_N g1) s in
  exists d' f', d <= d' <= b /\ (Z.eqb (wrap I32 f') 0 = true -> Z.eqb (wrap I32 f) 0 = true) /\
    lv s' kd (V32 (Z.of_N d')) /\ lv s' kf (V32 f') /\
    cbuf (mem_bytes (s_mem s')) j = cbuf (mem_bytes (s_mem s)) j /\
    wrk j tj rj d0 R (fun i' o' => doneP i' o' \/ (i' = i /\ o' = o)) f' d' (mem_bytes (s_mem s')) /\
    oth j d0 f' d' (mem_bytes (s_mem s')).
Proof.
  intros j tj rj d0 R doneP f d s i o zs zl Ej Jn Gd0 D0 Db Ks Kl Kd Kf W O Hi Ho s'.
  set (m := mem_bytes (s_mem s)) in *.
  set (F := fld m j tj i o).
  assert (EF : Z.to_N (Z.of_N (cbuf m j + N.of_nat i * msize (tab_ty tj))) + o = F)
    by (unfold F, fld; rewrite N2Z.id; reflexivity).
  pose proof (ld4_range m F) as Rq. pose proof (ld4_range m (F + 4)) as Rn.
  pose proof W as (Own & Cg & Rf & R1 & R2 & CH & Qd & L1 & RC).
  assert (Wk : wk j d0 R) by exact (wrk_wk _ _ _ _ _ _ _ _ _ Ej W).
  pose proof (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf; kq] ke Nd) as N1.
  pose proof (NoDup_remove_1 [0%nat; kp; ks; kl; kd; kf] [] kq N1) as Ns. cbn [app] in Ns.
  set (p := Z.of_N (cbuf m j + N.of_nat i * msize (tab_ty tj))) in s', EF.
  pose proof (keep_str_cursor kp ks kl kd kf o p (Z.of_N d) (Z.of_N b) (Z.of_N g1) s zs zl f Ns Ks Kl Kd Kf) as Cur.
  pose proof (keep_str_flagv kp ks kl kd kf o p (Z.of_N d) (Z.of_N b) (Z.of_N g1) s zs zl f Ns Ks Kl Kd Kf) as Flg.
  pose proof (keep_str_mem ks kl kd kf o p (Z.of_N d) (Z.of_N b) (Z.of_N g1) s) as Mem.
  cbv zeta in Cur, Flg, Mem. fold m in Cur, Flg, Mem. fold s' in Cur, Flg, Mem. rewrite EF in Cur, Flg, Mem.
  destruct (Z.leb (Z.of_N g1) (ld m F 4)) eqn:Eq;
    [destruct (Z.leb (ld m (F + 4) 4) (Z.of_N b - Z.of_N d)) eqn:En |]; cbn [andb negb] in Cur, Flg, Mem.
  - apply Z.leb_le in En. apply Z.leb_le in Eq.
      set (n := Z.to_N (ld m (F + 4) 4)).
      assert (Fit : d + Z.to_N (ld m (fld m j tj i o + 4) 4) <= b) by (fold F n; lia).
      destruct (own_patch sts hp g1 b m0 m j tj rj i o d0 d (flat_nth j tj Ej) Jn ltac:(lia) HBg1
        ltac:(lia) ltac:(lia) Pos CH Cg D0 Own Hi Ho Fit) as (Own' & Hd & EF0 & EF4 & Oth & Ag).
      fold F n in Own', Hd, EF0, EF4, Oth, Ag.
      set (m' := str_patch m F d (ldN m F) n) in *.
      rewrite N2Z.id in Mem. change (Z.to_N (ld m F 4)) with (ldN m F) in Mem. fold n m' in Mem.
      rewrite Mem. exists (d + n), f.
      assert (Eb : cbuf m' j = cbuf m j).
      { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
      assert (Ee : cend m' j tj = cend m j tj).
      { unfold cend. rewrite Eb. f_equal. f_equal. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
      assert (Ef' : forall i' o', fld m' j tj i' o' = fld m j tj i' o') by (intros; unfold fld; rewrite Eb; reflexivity).
      split; [lia |]. split; [auto |].
      split; [replace (Z.of_N (d + n)) with (Z.of_N d + ld m (F + 4) 4)%Z by (unfold n; lia); exact Cur |].
      split; [exact Flg |]. split; [exact Eb |]. split.
      * split; [exact Own' |]. rewrite Eb, Ee. split; [destruct Cg; [left; lia | right; exact H] |].
        split; [exact Rf |]. split; [exact R1 |]. split; [exact R2 |]. split; [exact CH |].
        split; [| split; [| intros F0; specialize (RC F0); lia]].
        -- intros i' o' Hi' Ho' Dp F0.
           destruct (Nat.eq_dec i' i) as [-> | Ni]; [destruct (N.eq_dec o' o) as [-> | No] |].
           ++ right. unfold pend. rewrite Ef'. fold F. rewrite EF0, EF4. fold n. lia.
           ++ destruct Dp as [Dp | [_ Eo]]; [| contradiction].
              destruct (Oth i o' Hi' Ho' (or_intror No)) as [O0 O4].
              unfold pstart, pend. rewrite !Ef'. unfold ldN. rewrite O0, O4.
              destruct (Qd i o' Hi' Ho' Dp F0) as [Q | Q]; [left; exact Q | right; unfold pend, ldN in Q; lia].
           ++ destruct Dp as [Dp | [Ei _]]; [| contradiction].
              destruct (Oth i' o' Hi' Ho' (or_introl Ni)) as [O0 O4].
              unfold pstart, pend. rewrite !Ef'. unfold ldN. rewrite O0, O4.
              destruct (Qd i' o' Hi' Ho' Dp F0) as [Q | Q]; [left; exact Q | right; unfold pend, ldN in Q; lia].
        -- intros F0 i' o' Hi' Ho' Hs.
           destruct (Nat.eq_dec i' i) as [-> | Ni]; [destruct (N.eq_dec o' o) as [-> | No] |].
           ++ unfold pstart in Hs. rewrite Ef' in Hs. fold F in Hs. rewrite EF0 in Hs. lia.
           ++ destruct (Oth i o' Hi' Ho' (or_intror No)) as [O0 O4].
              unfold pstart, pend in Hs |- *. rewrite !Ef' in *. unfold ldN in *. rewrite O0 in Hs |- *. rewrite O4.
              exact (L1 F0 i o' Hi' Ho' Hs).
           ++ destruct (Oth i' o' Hi' Ho' (or_introl Ni)) as [O0 O4].
              unfold pstart, pend in Hs |- *. rewrite !Ef' in *. unfold ldN in *. rewrite O0 in Hs |- *. rewrite O4.
              exact (L1 F0 i' o' Hi' Ho' Hs).
      * apply (oth_step R (d0, b) j d0 f f d (d + n) m m' Gd0 ltac:(lia) (fun x => x) Wk
          ltac:(right; right; exists d0; split; [lia | reflexivity])).
        -- eapply agree_union_grow; [| | | | exact Ag]; cbn [fst snd]; lia.
        -- intros k Nk Kn x Hx. apply Ag; [unfold heap_base, tab_hdr, tab_base in *; lia | |].
           ++ destruct (hdr_outside_R j tj d0 R k x Ej Kn Hx Rf Gd0) as [Lt | Ge]; [left; lia | right; lia].
           ++ left. unfold heap_base, tab_hdr, tab_base in *. lia.
        -- exact O.
  - exists d, 1%Z. split; [lia |]. split; [intros E; rewrite flag1 in E; discriminate E |].
    rewrite Mem. split; [exact Cur |]. split; [exact Flg |]. split; [reflexivity |]. split.
    + exact (wrk_flag j tj rj d0 R doneP _ f 1 d m flag1 W).
    + apply (oth_flag j d0 f 1 d d m (N.le_refl _)); [intros E; rewrite flag1 in E; discriminate E | exact O].
  - exists d, f. split; [lia |]. split; [auto |].
    rewrite Mem. split; [exact Cur |]. split; [exact Flg |]. split; [reflexivity |]. split; [| exact O].
    eapply wrk_done; [| exact W]. intros i' o' _ _ [Dp | [-> ->]]; [left; exact Dp |].
    right. apply Z.leb_gt in Eq. unfold pstart. fold F. unfold ldN. lia.
Qed.

Lemma keep_str_lv : forall o p d s k v zs zl zd zf,
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  In k [0%nat; kp; ke; kq] -> lv s k v ->
  lv (keep_str_state ks kl kd kf o p d (Z.of_N b) (Z.of_N g1) s) k v.
Proof.
  intros o p d s k v zs zl zd zf Ks Kl Kd Kf Hk Kv.
  cbn [In] in Hk. unfold keep_str_state.
  Timeout 200 destruct Hk as [<- | [<- | [<- | [<- | []]]]]; repeat destruct (Z.leb _ _); klvs.
Qed.

Lemma keep_fields_lv : forall os p s k v zs zl zd zf,
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  In k [0%nat; kp; ke; kq] -> lv s k v ->
  lv (keep_fields_state ks kl kd kf os p (Z.of_N b) (Z.of_N g1) s) k v.
Proof.
  pose proof (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf; kq] ke Nd) as N1.
  pose proof (NoDup_remove_1 [0%nat; kp; ks; kl; kd; kf] [] kq N1) as Ns. cbn [app] in Ns.
  induction os as [|o os IH]; intros p s k v zs zl zd zf Ks Kl Kd Kf Hk Kv; cbn [keep_fields_state]; [exact Kv |].
  set (s1 := keep_str_state ks kl kd kf o p (local32 s kd) (Z.of_N b) (Z.of_N g1) s).
  pose proof (keep_str_cursor kp ks kl kd kf o p zd (Z.of_N b) (Z.of_N g1) s zs zl zf Ns Ks Kl Kd Kf) as Cur.
  pose proof (keep_str_flagv kp ks kl kd kf o p zd (Z.of_N b) (Z.of_N g1) s zs zl zf Ns Ks Kl Kd Kf) as Flg.
  assert (E1 : s1 = keep_str_state ks kl kd kf o p zd (Z.of_N b) (Z.of_N g1) s)
    by (unfold s1; rewrite (local32_lv _ _ _ Kd); reflexivity).
  cbv zeta in Cur, Flg. rewrite <- E1 in Cur, Flg.
  assert (Ks1 : exists z, lv s1 ks (V32 z)).
  { rewrite E1. unfold keep_str_state. repeat destruct (Z.leb _ _); eexists; klvs. }
  assert (Kl1 : exists z, lv s1 kl (V32 z)).
  { rewrite E1. unfold keep_str_state. repeat destruct (Z.leb _ _); eexists; klvs. }
  destruct Ks1 as [zs1 Ks1]. destruct Kl1 as [zl1 Kl1].
  eapply IH; [exact Ks1 | exact Kl1 | exact Cur | exact Flg | exact Hk |].
  rewrite E1. exact (keep_str_lv o p zd s k v zs zl zd zf Ks Kl Kd Kf Hk Kv).
Qed.

(** The string fields [os] of the worked table's row [i]. *)
Lemma fields_step : forall os j tj rj d0 R doneP f d s i zs zl,
  nth_error sts j = Some tj -> (j < List.length sts)%nat ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  (forall o, In o os -> In o (str_offs tj)) ->
  lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) ->
  wrk j tj rj d0 R doneP f d (mem_bytes (s_mem s)) -> oth j d0 f d (mem_bytes (s_mem s)) ->
  (i < List.length rj)%nat ->
  let p := Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj)) in
  let s' := keep_fields_state ks kl kd kf os p (Z.of_N b) (Z.of_N g1) s in
  exists d' f' zs' zl', d <= d' <= b /\ (Z.eqb (wrap I32 f') 0 = true -> Z.eqb (wrap I32 f) 0 = true) /\
    lv s' ks (V32 zs') /\ lv s' kl (V32 zl') /\ lv s' kd (V32 (Z.of_N d')) /\ lv s' kf (V32 f') /\
    cbuf (mem_bytes (s_mem s')) j = cbuf (mem_bytes (s_mem s)) j /\
    wrk j tj rj d0 R (fun i' o' => doneP i' o' \/ (i' = i /\ In o' os)) f' d' (mem_bytes (s_mem s')) /\
    oth j d0 f' d' (mem_bytes (s_mem s')).
Proof.
  pose proof (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf; kq] ke Nd) as N1.
  pose proof (NoDup_remove_1 [0%nat; kp; ks; kl; kd; kf] [] kq N1) as Ns. cbn [app] in Ns.
  induction os as [|o os IH]; intros j tj rj d0 R doneP f d s i zs zl Ej Jn Gd0 D0 Db Hos Ks Kl Kd Kf W O Hi p s';
    cbn [keep_fields_state] in s'.
  - exists d, f, zs, zl. split; [lia |]. split; [auto |]. unfold s'.
    split; [exact Ks |]. split; [exact Kl |]. split; [exact Kd |]. split; [exact Kf |]. split; [reflexivity |].
    split; [| exact O]. eapply wrk_done; [| exact W]. intros i' o' _ _ [Dp | [_ []]]. left. exact Dp.
  - set (s1 := keep_str_state ks kl kd kf o p (local32 s kd) (Z.of_N b) (Z.of_N g1) s) in s'.
    assert (E1 : s1 = keep_str_state ks kl kd kf o p (Z.of_N d) (Z.of_N b) (Z.of_N g1) s)
      by (unfold s1; rewrite (local32_lv _ _ _ Kd); reflexivity).
    destruct (str_step j tj rj d0 R doneP f d s i o zs zl Ej Jn Gd0 D0 Db Ks Kl Kd Kf W O Hi
      (Hos o (or_introl eq_refl))) as (d1 & f1 & D1 & F1 & Kd1 & Kf1 & Cb1 & W1 & O1).
    fold p in Kd1, Kf1, Cb1, W1, O1. rewrite <- E1 in Kd1, Kf1, Cb1, W1, O1.
    assert (Ks1 : exists z, lv s1 ks (V32 z)).
    { rewrite E1. unfold keep_str_state. repeat destruct (Z.leb _ _); eexists; klvs. }
    assert (Kl1 : exists z, lv s1 kl (V32 z)).
    { rewrite E1. unfold keep_str_state. repeat destruct (Z.leb _ _); eexists; klvs. }
    destruct Ks1 as [zs1 Ks1]. destruct Kl1 as [zl1 Kl1].
    destruct (IH j tj rj d0 R (fun i' o' => doneP i' o' \/ (i' = i /\ o' = o)) f1 d1 s1 i zs1 zl1 Ej Jn Gd0
      ltac:(lia) ltac:(lia) (fun o' H => Hos o' (or_intror H)) Ks1 Kl1 Kd1 Kf1 W1 O1 Hi)
      as (d2 & f2 & zs2 & zl2 & D2 & F2 & Ks2 & Kl2 & Kd2 & Kf2 & Cb2 & W2 & O2).
    rewrite Cb1 in Kd2, Kf2, Ks2, Kl2, Cb2, W2, O2. fold p s' in Kd2, Kf2, Ks2, Kl2, Cb2, W2, O2.
    exists d2, f2, zs2, zl2. split; [lia |]. split; [auto |].
    split; [exact Ks2 |]. split; [exact Kl2 |]. split; [exact Kd2 |]. split; [exact Kf2 |].
    split; [exact Cb2 |]. split; [| exact O2].
    eapply wrk_done; [| exact W2]. intros i' o' _ _ [Dp | [-> Hin]].
    + left. left. left. exact Dp.
    + destruct Hin as [<- | Hin]; [left; left; right; split; reflexivity | left; right; split; [reflexivity | exact Hin]].
Qed.

(** The scan loop's invariant at row [i], from the state [s0] it started at. *)
Definition scanK (j : nat) (tj : list ty) (rj : list gv) (d0 : N) (R : N * N) (f0 : Z) (dA : N)
    (s0 : state) (i : nat) (s : state) : Prop :=
  mem_pages (s_mem s) = mem_pages (s_mem s0) /\ s_globals s = s_globals s0 /\
  (exists zq, lv s kq (V32 zq)) /\
  exists d f, dA <= d <= b /\ (Z.eqb (wrap I32 f) 0 = true -> Z.eqb (wrap I32 f0) 0 = true) /\
    lv s kd (V32 (Z.of_N d)) /\ lv s kf (V32 f) /\
    cbuf (mem_bytes (s_mem s)) j = cbuf (mem_bytes (s_mem s0)) j /\
    wrk j tj rj d0 R (fun i' _ => (i' < i)%nat) f d (mem_bytes (s_mem s)) /\
    oth j d0 f d (mem_bytes (s_mem s)).

Lemma scanK_setl : forall j tj rj d0 R f0 dA s0 i s k v w, In k [kp; ke] -> lv s k w ->
  scanK j tj rj d0 R f0 dA s0 i s -> scanK j tj rj d0 R f0 dA s0 i (setl s k v).
Proof.
  intros j tj rj d0 R f0 dA s0 i s k v w Hk Kw (Pg & Gl & [zq Kq] & d & f & D & Fm & Kd & Kf & Cb & W & O).
  cbn [In] in Hk.
  split; [exact Pg |]. split; [exact Gl |].
  split; [exists zq; destruct Hk as [<- | [<- | []]]; klvs |].
  exists d, f. split; [exact D |]. split; [exact Fm |].
  split; [destruct Hk as [<- | [<- | []]]; klvs |]. split; [destruct Hk as [<- | [<- | []]]; klvs |].
  rewrite setl_mem. auto.
Qed.

(** The active scan of the worked table, rows [lo] to its count. *)
Lemma scan_wp : forall F j tj rj d0 R f d s st rest P lo zp ze zq,
  nth_error sts j = Some tj -> (j < List.length sts)%nat ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  str_offs tj <> [] -> (lo < List.length rj)%nat ->
  keep_ctrl kp ke ks kl kd kf zp ze (Z.of_N b) (Z.of_N g1) s ->
  lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) -> lv s kq (V32 zq) ->
  hp <= mem_size (s_mem s) ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = Z.of_nat lo ->
  wrk j tj rj d0 R (fun i _ => (i < lo)%nat) f d (mem_bytes (s_mem s)) ->
  oth j d0 f d (mem_bytes (s_mem s)) ->
  (forall s', scanK j tj rj d0 R f d s (List.length rj) s' ->
     (exists e, keep_ctrl kp ke ks kl kd kf e e (Z.of_N b) (Z.of_N g1) s') -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (keep_tab kp ke ks kl kd kf j tj ++ rest) s st P.
Proof.
  intros F j tj rj d0 R f d s st rest P lo zp ze zq Ej Jn Gd0 D0 Db Os Llo Ctrl Kd Kf Kq Ms El W O Done.
  pose proof (NoDup_remove_1 [0%nat; kp; ke; ks; kl; kd; kf] [] kq Nd) as N7. cbn [app] in N7.
  set (m := mem_bytes (s_mem s)) in *.
  pose proof W as ((T & _) & Cg & Rf & R1 & R2 & CH & _).
  destruct T as [Hh _].
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ Hh) as [Cnt [Cap [Ce [Hb [Cb C32]]]]].
  set (sz := msize (tab_ty tj)) in *.
  set (cnt := List.length rj) in *.
  assert (Ep : ld m (tab_hdr j) 4 = Z.of_N (cbuf m j)).
  { unfold cbuf, ldN. pose proof (ld4_range m (tab_hdr j)). lia. }
  assert (RowsEnd : cbuf m j + N.of_nat cnt * sz <= hp).
  { assert (Mc : N.of_nat cnt * sz <= sz * Z.to_N (ld m (tab_hdr j + 8) 4)).
    { rewrite N.mul_comm. apply N.mul_le_mono_l. exact Cap. }
    unfold cend in Ce. fold sz in Ce. lia. }
  assert (Szb : sz <= N.of_nat cnt * sz) by (pose proof (row_le 0 cnt sz ltac:(lia)); lia).
  apply (keep_tab_wp M kp ke ks kl kd kf j tj (Z.of_N (cbuf m j)) lo cnt zp ze (Z.of_N b) (Z.of_N g1)
    (scanK j tj rj d0 R f d s) F s st rest P N7 Os Llo Ctrl).
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - exact Ep.
  - exact Cnt.
  - exact El.
  - fold (tab_ty tj) sz. lia.
  - fold (tab_ty tj) sz. lia.
  - lia.
  - lia.
  - intros i s' (Pg & _). rewrite <- (Z2N.id (Z.of_nat cnt)) by lia. unfold mem_size in *. rewrite Pg.
    fold (tab_ty tj) sz. lia.
  - intros i s' Ii (Pg & Gl & [zq' Kq'] & d' & f' & D' & Fm & Kd' & Kf' & Cb' & W' & O') Ctl.
    fold (tab_ty tj) sz.
    destruct Ctl as (K0 & Kp & Ke & G1 & d'' & zs & zl & zf & Db'' & Kd'' & Ks & Kl & Kf'').
    assert (Ep' : (Z.of_N (cbuf m j) + Z.of_nat i * Z.of_N sz)%Z =
      Z.of_N (cbuf (mem_bytes (s_mem s')) j + N.of_nat i * sz))
      by (rewrite Cb', N2Z.inj_add, N2Z.inj_mul, nat_N_Z; reflexivity).
    destruct (fields_step (str_offs tj) j tj rj d0 R (fun i' _ => (i' < i)%nat) f' d' s' i zs zl Ej Jn Gd0
      ltac:(lia) ltac:(lia) (fun o H => H) Ks Kl Kd' Kf' W' O' ltac:(lia))
      as (d2 & f2 & zs2 & zl2 & D2 & F2 & Ks2 & Kl2 & Kd2 & Kf2 & Cb2 & W2 & O2).
    cbv zeta in Ks2, Kl2, Kd2, Kf2, Cb2, W2, O2. fold sz in Ks2, Kl2, Kd2, Kf2, Cb2, W2, O2.
    rewrite <- Ep' in Ks2, Kl2, Kd2, Kf2, Cb2, W2, O2.
    unfold keep_row_state.
    set (s2 := keep_fields_state ks kl kd kf (str_offs tj) (Z.of_N (cbuf m j) + Z.of_nat i * Z.of_N sz)%Z
      (Z.of_N b) (Z.of_N g1) s') in *.
    assert (Kp2 : lv s2 kp (V32 (Z.of_N (cbuf m j) + Z.of_nat i * Z.of_N sz)%Z)).
    { apply (keep_fields_lv _ _ _ _ _ zs zl _ zf Ks Kl Kd'' Kf''); [cbn; tauto | exact Kp]. }
    assert (Kq2 : lv s2 kq (V32 zq')).
    { apply (keep_fields_lv _ _ _ _ _ zs zl _ zf Ks Kl Kd'' Kf''); [cbn; tauto | exact Kq']. }
    split; [rewrite setl_mem; unfold s2; rewrite keep_fields_pages; exact Pg |].
    split; [rewrite setl_globals; unfold s2; rewrite keep_fields_globals; exact Gl |].
    split; [exists zq'; klvs |].
    exists d2, f2. split; [lia |]. split; [auto |].
    split; [klvs |]. split; [klvs |]. rewrite setl_mem.
    split; [rewrite Cb2; exact Cb' |]. split; [| exact O2].
    eapply wrk_done; [| exact W2]. intros i' o Hi' Ho Lt. left.
    destruct (Nat.lt_ge_cases i' i) as [L | G]; [left; exact L | right; split; [lia | exact Ho]].
  - unfold keep_tab_init. fold (tab_ty tj) sz.
    pose proof Ctrl as (_ & Kp0 & Ke0 & _).
    eapply scanK_setl; [cbn; tauto | klvs |].
    eapply scanK_setl; [cbn; tauto | klvs |].
    eapply scanK_setl; [cbn; tauto | exact Kp0 |].
    split; [reflexivity |]. split; [reflexivity |]. split; [exists zq; exact Kq |].
    exists d, f. split; [lia |]. split; [auto |]. split; [exact Kd |]. split; [exact Kf |].
    split; [reflexivity |]. split; [exact W | exact O].
  - intros s' K' C'. apply (Done s' K'). eexists. exact C'.
Qed.

Variables (G0 : list val) (pg : N).
Hypothesis HG1 : nth_error G0 1 = Some (V32 (Z.of_N g1)).
Hypothesis Hpg : hp <= pg * page_size.

(** Before [keep_tabs] works on table [j]: tables before it finished. *)
Definition tabI (j : nat) (s : state) : Prop :=
  s_globals s = G0 /\ mem_pages (s_mem s) = pg /\ lv s 0 (V32 (Z.of_N b)) /\
  (exists zp ze zs zl zq, lv s kp (V32 zp) /\ lv s ke (V32 ze) /\ lv s ks (V32 zs) /\
     lv s kl (V32 zl) /\ lv s kq (V32 zq)) /\
  exists d f, g1 <= d <= b /\ lv s kd (V32 (Z.of_N d)) /\ lv s kf (V32 f) /\
    (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       trk d (mem_bytes (s_mem s)) k tk rk) /\
    (forall k tk rk, (k < j)%nat -> nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       retk f d (mem_bytes (s_mem s)) k tk (List.length rk)) /\
    (forall k tk rk tg, (j <= k)%nat -> nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       nth_error tgs k = Some tg ->
       lwf1x (mem_bytes (s_mem s)) k tk (List.length rk) /\ lwf2 (mem_bytes (s_mem s)) k tk (List.length rk) tg) /\
    (forall k, (j <= k)%nat -> (k < List.length sts)%nat ->
       forall x, tab_hdr k <= x < tab_hdr k + 16 -> mem_bytes (s_mem s) x = m0 x) /\
    outsF (mem_bytes (s_mem s)) /\ dataF (mem_bytes (s_mem s)) /\ finX j j d (mem_bytes (s_mem s)).

(** The worked table, all its rows scanned: on to the next one. *)
Lemma finish_table : forall j tj rj d0 R f d s,
  nth_error sts j = Some tj -> nth_error rows j = Some rj ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> lv s 0 (V32 (Z.of_N b)) ->
  (exists zp ze zs zl zq, lv s kp (V32 zp) /\ lv s ke (V32 ze) /\ lv s ks (V32 zs) /\
     lv s kl (V32 zl) /\ lv s kq (V32 zq)) ->
  lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) ->
  wrk j tj rj d0 R (fun i _ => (i < List.length rj)%nat) f d (mem_bytes (s_mem s)) ->
  oth j d0 f d (mem_bytes (s_mem s)) -> tabI (S j) s.
Proof.
  intros j tj rj d0 R f d s Ej Er Gd0 D0 Db Gl Pg K0 Ks Kd Kf W O.
  pose proof (finX_finish j tj rj d0 R _ f d (mem_bytes (s_mem s)) Ej Er Gd0 D0 Db W (proj1 O)
    (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 O))))))) as X.
  destruct W as (Own & Cg & Rf & R1 & R2 & CH & Q & L1 & RC).
  destruct O as (T & Rt & Lw & H0 & Os & Ds & _).
  split; [exact Gl |]. split; [exact Pg |]. split; [exact K0 |]. split; [exact Ks |].
  exists d, f. split; [lia |]. split; [exact Kd |]. split; [exact Kf |].
  split; [| split; [| split; [| split; [| split; [exact Os | split; [exact Ds | exact X]]]]]].
  - intros k tk rk Ek Erk. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      exists d0, d. split; [lia | exact Own].
    + exact (trk_mono sts hp g1 b m0 d0 d _ k tk rk D0 (T k tk rk Ek Erk Ne)).
  - intros k tk rk Lt Ek Erk. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      intros F0. split; [exact (RC F0) |]. intros i o Hi Ho.
      destruct (Q i o Hi Ho Hi F0) as [Ps | Pe]; [| exact Pe].
      pose proof (L1 F0 i o Hi Ho Ps). lia.
    + exact (Rt k tk rk ltac:(lia) Ek Erk).
  - intros k tk rk tg Le Ek Erk Eg. exact (Lw k tk rk tg ltac:(lia) Ek Erk Eg).
  - intros k Le Kn x Hx. exact (H0 k ltac:(lia) Kn x Hx).
Qed.

Lemma move_tab_flag : forall kp' kq' kd' kf' j tys d b' g1' s zp zq zf,
  NoDup [0%nat; kp'; kq'; kd'; kf'] ->
  lv s kp' (V32 zp) -> lv s kq' (V32 zq) -> lv s kd' (V32 d) -> lv s kf' (V32 zf) ->
  let p := ld (mem_bytes (s_mem s)) (tab_hdr j) 4 in
  let cap := ld (mem_bytes (s_mem s)) (tab_hdr j + 8) 4 in
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  lv (move_tab_state kp' kq' kd' kf' j tys d b' g1' s) kf'
    (V32 (if (g1' <=? p)%Z && negb (cap * rs <=? b' - d)%Z then 1%Z else zf)).
Proof.
  intros kp' kq' kd' kf' j tys d b' g1' s zp zq zf Nm Kp Kq Kd Kf. cbv zeta. unfold move_tab_state.
  repeat destruct (Z.leb _ _); cbn [andb negb]; klvs.
Qed.

Lemma move_tab_lv : forall j tys d s k v zp zq zd zf,
  NoDup [0%nat; kp; kq; kd; kf] ->
  lv s kp (V32 zp) -> lv s kq (V32 zq) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  In k [0%nat; ke; ks; kl] -> lv s k v ->
  lv (move_tab_state kp kq kd kf j tys d (Z.of_N b) (Z.of_N g1) s) k v.
Proof.
  intros j tys d s k v zp zq zd zf Nm Kp Kq Kd Kf Hk Kv. cbn [In] in Hk. unfold move_tab_state.
  destruct Hk as [<- | [<- | [<- | [<- | []]]]]; repeat destruct (Z.leb _ _); klvs.
Qed.

Lemma move_tab_lv32 : forall j tys d s k zp zq zd zf,
  NoDup [0%nat; kp; kq; kd; kf] ->
  lv s kp (V32 zp) -> lv s kq (V32 zq) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  In k [kp; kq] -> exists z, lv (move_tab_state kp kq kd kf j tys d (Z.of_N b) (Z.of_N g1) s) k (V32 z).
Proof.
  intros j tys d s k zp zq zd zf Nm Kp Kq Kd Kf Hk. cbn [In] in Hk. unfold move_tab_state.
  destruct Hk as [<- | [<- | []]]; repeat destruct (Z.leb _ _); eexists; klvs.
Qed.

Lemma lwf1_words : forall m m' j tj n,
  (forall i o, (i < n)%nat -> In o (str_offs tj) ->
     ld m' (fld m' j tj i o) 4 = ld m (fld m j tj i o) 4 /\
     ld m' (fld m' j tj i o + 4) 4 = ld m (fld m j tj i o + 4) 4) ->
  lwf1 m j tj n -> lwf1 m' j tj n.
Proof.
  intros m m' j tj n W L i o Hi Ho Hs. destruct (W i o Hi Ho) as [W0 W4].
  unfold lwf1, pstart, pend, ldN in *. rewrite W0 in Hs |- *. rewrite W4. exact (L i o Hi Ho Hs).
Qed.

Lemma lwf1x_words : forall m m' j tj n,
  (forall i o, (i < n)%nat -> In o (str_offs tj) ->
     ld m' (fld m' j tj i o) 4 = ld m (fld m j tj i o) 4 /\
     ld m' (fld m' j tj i o + 4) 4 = ld m (fld m j tj i o + 4) 4) ->
  cbuf m' j = cbuf m j -> cend m' j tj = cend m j tj ->
  lwf1x m j tj n -> lwf1x m' j tj n.
Proof.
  intros m m' j tj n W E0 E1 [L | X]; [left; exact (lwf1_words m m' j tj n W L) |].
  right. rewrite E0, E1. exact X.
Qed.

Hypothesis Hsz : forall k tk, nth_error sts k = Some tk -> msize (tab_ty tk) < 2 ^ 32.

(** [keep_tab] in all its cases (no string column, nothing above the
    low-water word, an active scan), then on to the next table. *)
Lemma keep_tab_any_wp : forall F j tj rj d0 R f d s st rest P lo zp ze zs zl zq,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> (j < List.length sts)%nat ->
  g1 <= d0 -> d0 <= d -> d <= b ->
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> lv s 0 (V32 (Z.of_N b)) ->
  lv s kp (V32 zp) -> lv s ke (V32 ze) -> lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kq (V32 zq) ->
  lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = Z.of_nat lo ->
  wrk j tj rj d0 R (fun i _ => (i < lo)%nat) f d (mem_bytes (s_mem s)) ->
  oth j d0 f d (mem_bytes (s_mem s)) ->
  (forall s', tabI (S j) s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (keep_tab kp ke ks kl kd kf j tj ++ rest) s st P.
Proof.
  intros F j tj rj d0 R f d s st rest P lo zp ze zs zl zq Ej Er Jn Gd0 D0 Db Gl Pg K0 Kp Ke Ks Kl Kq Kd Kf El W O Done.
  assert (Ms : hp <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  pose proof W as ((T & _) & _). destruct T as [Hh _].
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ Hh) as [Cnt _].
  destruct (str_offs tj) as [|o0 os] eqn:Eos.
  - apply keep_tab_nostr_wp; [exact Eos |]. apply Done.
    apply (finish_table j tj rj d0 R f d s Ej Er Gd0 D0 Db Gl Pg K0); [eauto 10 | exact Kd | exact Kf | | exact O].
    eapply wrk_done; [| exact W]. intros i o _ Ho _. rewrite Eos in Ho. destruct Ho.
  - destruct (Nat.lt_ge_cases lo (List.length rj)) as [Lt | Ge].
    + assert (Ctrl : keep_ctrl kp ke ks kl kd kf zp ze (Z.of_N b) (Z.of_N g1) s).
      { split; [exact K0 |]. split; [exact Kp |]. split; [exact Ke |]. split; [rewrite Gl; exact HG1 |].
        exists (Z.of_N d), zs, zl, f. split; [lia |]. auto. }
      apply (scan_wp F j tj rj d0 R f d s st rest P lo zp ze zq Ej Jn Gd0 D0 Db
        ltac:(rewrite Eos; discriminate) Lt Ctrl Kd Kf Kq Ms El W O).
      intros s' (Pg' & Gl' & [zq' Kq'] & d' & f' & D' & Fm & Kd' & Kf' & Cb' & W' & O') [e Ctl].
      destruct Ctl as (K0' & Kp' & Ke' & _ & d'' & zs' & zl' & zf' & _ & _ & Ks' & Kl' & _).
      apply Done. apply (finish_table j tj rj d0 R f' d' s' Ej Er Gd0 ltac:(lia) ltac:(lia)).
      * rewrite Gl'. exact Gl.
      * rewrite Pg'. exact Pg.
      * exact K0'.
      * exists e, e, zs', zl', zq'. auto.
      * exact Kd'.
      * exact Kf'.
      * exact W'.
      * exact O'.
    + apply keep_tab_skip_wp.
      * unfold heap_base, tab_hdr, tab_base in *. lia.
      * unfold mem_size in *. rewrite Pg in *. lia.
      * rewrite Cnt, El. lia.
      * apply Done. apply (finish_table j tj rj d0 R f d s Ej Er Gd0 D0 Db Gl Pg K0); [eauto 10 | exact Kd | exact Kf | | exact O].
        eapply wrk_done; [| exact W]. intros i o Hi _ _. left. lia.
Qed.

(** [move_tab] in all its cases, then [keep_tab]. *)
Lemma move_scan_wp : forall F j tj rj s st rest P d f lo zp ze zs zl zq,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> (j < List.length sts)%nat ->
  g1 <= d -> d <= b ->
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> lv s 0 (V32 (Z.of_N b)) ->
  lv s kp (V32 zp) -> lv s ke (V32 ze) -> lv s ks (V32 zs) -> lv s kl (V32 zl) -> lv s kq (V32 zq) ->
  lv s kd (V32 (Z.of_N d)) -> lv s kf (V32 f) ->
  ownF d d (mem_bytes (s_mem s)) j tj rj ->
  cbuf (mem_bytes (s_mem s)) j = cbuf m0 j -> cend (mem_bytes (s_mem s)) j tj = cend m0 j tj ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = Z.of_nat lo ->
  (cbuf (mem_bytes (s_mem s)) j < g1 ->
   forall i o, (i < lo)%nat -> (i < List.length rj)%nat -> In o (str_offs tj) ->
     pstart (mem_bytes (s_mem s)) j tj i o < g1 \/ pend (mem_bytes (s_mem s)) j tj i o <= g1) ->
  lwf1x (mem_bytes (s_mem s)) j tj (List.length rj) ->
  oth j d f d (mem_bytes (s_mem s)) ->
  (forall s', tabI (S j) s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (move_tab kp kq kd kf j tj ++ keep_tab kp ke ks kl kd kf j tj ++ rest) s st P.
Proof.
  intros F j tj rj s st rest P d f lo zp ze zs zl zq Ej Er Jn Gd Db Gl Pg K0 Kp Ke Ks Kl Kq Kd Kf
    Own Cb0 Ce0 El Low L1 O Done.
  set (m := mem_bytes (s_mem s)) in *.
  pose proof (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf; kq] ke Nd) as N1.
  pose proof (NoDup_remove_1 [0%nat; kp] [kl; kd; kf; kq] ks N1) as N2.
  pose proof (NoDup_remove_1 [0%nat; kp] [kd; kf; kq] kl N2) as N3. cbn [app] in N3.
  assert (Nm : NoDup [0%nat; kp; kq; kd; kf]).
  { refine (Permutation_NoDup _ N3). apply perm_skip, perm_skip. apply Permutation_sym.
    exact (Permutation_cons_append [kd; kf] kq). }
  pose proof Own as [[Hh [Hg [Hu Hc]]] P0].
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ Hh) as [Cnt [Cap [Ce [Hb [Cb C32]]]]].
  assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
  assert (Ms : hp <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  pose proof (Hsz j tj Ej) as Sz.
  apply (move_tab_wp M (exec F M) kp kq kd kf j tj (Z.of_N d) (Z.of_N b) (Z.of_N g1) s st _ P zp zq f
    Nm K0 Kp Kq Kd Kf).
  - rewrite Gl. exact HG1.
  - lia.
  - lia.
  - lia.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - exact Sz.
  - fold m. rewrite Cnt. pose proof (ld4_range m (tab_hdr j + 8)). lia.
  - set (s1 := move_tab_state kp kq kd kf j tj (Z.of_N d) (Z.of_N b) (Z.of_N g1) s).
    pose proof (move_tab_state_mem kp kq kd kf j tj (Z.of_N d) (Z.of_N b) (Z.of_N g1) s ltac:(lia)) as Mem.
    pose proof (move_tab_cursor kp kq kd kf j tj (Z.of_N d) (Z.of_N b) (Z.of_N g1) s zp zq f Nm Kp Kq Kd Kf) as Cur.
    pose proof (move_tab_flag kp kq kd kf j tj (Z.of_N d) (Z.of_N b) (Z.of_N g1) s zp zq f Nm Kp Kq Kd Kf) as Flg.
    cbv zeta in Mem, Cur, Flg. fold m s1 in Mem, Cur, Flg.
    assert (K0' : lv s1 0 (V32 (Z.of_N b)))
      by (apply (move_tab_lv j tj (Z.of_N d) s 0 _ zp zq (Z.of_N d) f Nm Kp Kq Kd Kf); [cbn; tauto | exact K0]).
    assert (Ke' : lv s1 ke (V32 ze))
      by (apply (move_tab_lv j tj (Z.of_N d) s ke _ zp zq (Z.of_N d) f Nm Kp Kq Kd Kf); [cbn; tauto | exact Ke]).
    assert (Ks' : lv s1 ks (V32 zs))
      by (apply (move_tab_lv j tj (Z.of_N d) s ks _ zp zq (Z.of_N d) f Nm Kp Kq Kd Kf); [cbn; tauto | exact Ks]).
    assert (Kl' : lv s1 kl (V32 zl))
      by (apply (move_tab_lv j tj (Z.of_N d) s kl _ zp zq (Z.of_N d) f Nm Kp Kq Kd Kf); [cbn; tauto | exact Kl]).
    destruct (move_tab_lv32 j tj (Z.of_N d) s kp zp zq (Z.of_N d) f Nm Kp Kq Kd Kf ltac:(cbn; tauto)) as [zp1 Kp1].
    destruct (move_tab_lv32 j tj (Z.of_N d) s kq zp zq (Z.of_N d) f Nm Kp Kq Kd Kf ltac:(cbn; tauto)) as [zq1 Kq1].
    fold s1 in Kp1, Kq1.
    assert (Gl1 : s_globals s1 = G0) by (unfold s1; rewrite move_tab_globals; exact Gl).
    assert (Pg1 : mem_pages (s_mem s1) = pg) by (unfold s1; rewrite move_tab_pages; exact Pg).
    assert (Ep : ld m (tab_hdr j) 4 = Z.of_N (cbuf m j)).
    { unfold cbuf, ldN. pose proof (ld4_range m (tab_hdr j)). lia. }
    pose proof (ld4_range m (tab_hdr j + 8)) as R8.
    assert (Caprs : (Z.of_N (cend m j tj - cbuf m j) =
      ld m (tab_hdr j + 8) 4 * Z.of_N (msize (YT (map ty_gty tj))))%Z).
    { unfold cend. change (YT (map ty_gty tj)) with (tab_ty tj).
      replace (cbuf m j + msize (tab_ty tj) * Z.to_N (ld m (tab_hdr j + 8) 4) - cbuf m j)
        with (msize (tab_ty tj) * Z.to_N (ld m (tab_hdr j + 8) 4)) by lia.
      rewrite N2Z.inj_mul, Z2N.id by lia. lia. }
    rewrite Ep in Mem, Cur, Flg.
    assert (Unmoved : forall f', (Z.eqb (wrap I32 f') 0 = true -> cend m j tj <= d) ->
      (Z.eqb (wrap I32 f') 0 = true -> lwf1 m j tj (List.length rj)) ->
      (Z.eqb (wrap I32 f') 0 = true -> cbuf m j < g1) ->
      wrk j tj rj d (cbuf m0 j, cend m0 j tj) (fun i _ => (i < lo)%nat) f' d m).
    { intros f' RC L1' CL. split; [exact Own |].
      split; [rewrite Cb0, Ce0; destruct (Pos j tj Ej); [left; lia | right; assumption] |].
      split; [left; reflexivity |]. cbn [fst snd]. rewrite Cb0, Ce0.
      split; [lia |]. split; [lia |]. split; [exact (CapH0 j tj Ej) |].
      split; [| split; [exact L1' | rewrite <- Ce0; exact RC]].
      intros i o Hi Ho Lt F0. destruct (Low (CL F0) i o Lt Hi Ho) as [Lw0 | Lw0]; [left; exact Lw0 | right; lia]. }
    destruct (Z.leb (Z.of_N g1) (Z.of_N (cbuf m j))) eqn:Eg;
      [destruct (Z.leb (ld m (tab_hdr j + 8) 4 * Z.of_N (msize (YT (map ty_gty tj)))) (Z.of_N b - Z.of_N d)) eqn:Ef |];
      cbn [andb negb] in Mem, Cur, Flg.
    + (* the rows move into the gap at d *)
      apply Z.leb_le in Eg. apply Z.leb_le in Ef.
      assert (Fit : d + (cend m j tj - cbuf m j) <= b) by lia.
      assert (CapH : outs tab_base HB (cbuf m j) (cend m j tj - cbuf m j)) by (rewrite Cb0, Ce0; exact (CapH0 j tj Ej)).
      assert (CapG : cend m j tj <= g1 \/ b <= cbuf m j) by (rewrite Cb0, Ce0; exact (Pos j tj Ej)).
      destruct (own_move sts hp g1 b m0 m j tj rj d d (flat_nth j tj Ej) Jn ltac:(lia) HBg1 Gd ltac:(lia)
        Pos CapH CapG ltac:(lia) (N.le_refl d) Own Fit) as (Own1 & Cb1 & Ce1 & E4 & E12 & Hdr1 & Ag1 & Words).
      set (m1 := moved_bytes m j d (cbuf m j) (msize (tab_ty tj) * N.of_nat (List.length rj))) in *.
      assert (Em : mem_bytes (s_mem s1) = m1).
      { rewrite Mem. unfold m1. rewrite !N2Z.id. f_equal. rewrite Cnt.
        rewrite Z2N.inj_mul by lia. rewrite ZN_nat, N2Z.id. change (YT (map ty_gty tj)) with (tab_ty tj). lia. }
      set (d1 := d + (cend m j tj - cbuf m j)).
      assert (Cur1 : lv s1 kd (V32 (Z.of_N d1))).
      { replace (Z.of_N d1) with (Z.of_N d + ld m (tab_hdr j + 8) 4 * Z.of_N (msize (YT (map ty_gty tj))))%Z
          by (unfold d1; lia). exact Cur. }
      apply (keep_tab_any_wp F j tj rj d (d, b) f d1 s1 st rest P 0 zp1 ze zs zl zq1 Ej Er Jn Gd ltac:(lia)
        ltac:(unfold d1; lia) Gl1 Pg1 K0' Kp1 Ke' Ks' Kl' Kq1 Cur1 Flg); [rewrite Em; exact E12 | | | exact Done].
      * rewrite Em. split; [exact Own1 |]. split; [left; rewrite Ce1; unfold d1; lia |].
        split; [right; reflexivity |]. cbn [fst snd]. rewrite Cb1, Ce1.
        split; [lia |]. split; [unfold d1 in *; lia |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros i o Hi Ho Lt; lia |]. split; [| intros _; unfold d1; lia].
        intros _. destruct L1 as [L1 | [E1 [Lb Lc]]]; [exact (lwf1_words m m1 j tj _ Words L1) |].
        exfalso. lia.
      * rewrite Em. apply (oth_step (tab_base, HB) (d, b) j d f f d d1 m m1 Gd ltac:(unfold d1; lia) (fun x => x)).
        -- left. reflexivity.
        -- right. right. exists d. split; [lia | reflexivity].
        -- exact Ag1.
        -- exact Hdr1.
        -- exact O.
    + (* the gap is too small: the flag *)
      assert (Em : mem_bytes (s_mem s1) = m) by exact Mem.
      apply (keep_tab_any_wp F j tj rj d (cbuf m0 j, cend m0 j tj) 1%Z d s1 st rest P lo zp1 ze zs zl zq1
        Ej Er Jn Gd ltac:(lia) Db Gl1 Pg1 K0' Kp1 Ke' Ks' Kl' Kq1 Cur Flg); [rewrite Em; exact El | | | exact Done].
      * rewrite Em. apply Unmoved; intros F0; rewrite flag1 in F0; discriminate.
      * rewrite Em. apply (oth_flag j d f 1 d d m (N.le_refl _)); [intros F0; rewrite flag1 in F0; discriminate | exact O].
    + (* the rows stay below global 1 *)
      apply Z.leb_gt in Eg.
      assert (Em : mem_bytes (s_mem s1) = m) by exact Mem.
      apply (keep_tab_any_wp F j tj rj d (cbuf m0 j, cend m0 j tj) f d s1 st rest P lo zp1 ze zs zl zq1
        Ej Er Jn Gd ltac:(lia) Db Gl1 Pg1 K0' Kp1 Ke' Ks' Kl' Kq1 Cur Flg); [rewrite Em; exact El | | | exact Done].
      * rewrite Em. apply Unmoved.
        -- intros _. rewrite Ce0. rewrite Cb0 in Eg. destruct (Pos j tj Ej); lia.
        -- intros _. destruct L1 as [L1 | [E1 [Lb Lc]]]; [exact L1 | exfalso; lia].
        -- intros _. lia.
      * rewrite Em. exact O.
Qed.

Lemma lv_with_mem : forall s k v mm, lv s k v -> lv (with_mem s mm) k v.
Proof. intros. exact H. Qed.

(** One table of [keep_tabs]: an array's low-water reset, the move, the scan. *)
Lemma table_wp : forall F j tj rj tg s st rest P,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> nth_error tgs j = Some tg ->
  tabI j s -> (forall s', tabI (S j) s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M)
    ((match tg with YA _ => [IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] | _ => [] end) ++
     move_tab kp kq kd kf j tj ++ keep_tab kp ke ks kl kd kf j tj ++ rest) s st P.
Proof.
  intros F j tj rj tg s st rest P Ej Er Eg I Done.
  assert (Jn : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  destruct I as (Gl & Pg & K0 & (zp & ze & zs & zl & zq & Kp & Ke & Ks & Kl & Kq) & d & f & Db & Kd & Kf &
    T & Rt & Lw & H0 & Os & Ds & U & C & P1 & P2).
  set (m := mem_bytes (s_mem s)) in *.
  destruct (T j tj rj Ej Er) as [st0 [lo0 [Lo0 Own0]]].
  pose proof (ownF_begin st0 lo0 d m j tj rj (proj1 Db) (proj2 Db) Own0
    (U j tj rj (Nat.le_refl _) Ej Er)) as Own.
  destruct (Lw j tj rj tg (Nat.le_refl _) Ej Er Eg) as [L1 L2].
  assert (Hj : forall x, tab_hdr j <= x < tab_hdr j + 16 -> m x = m0 x) by exact (H0 j (Nat.le_refl _) Jn).
  assert (Cb0 : cbuf m j = cbuf m0 j).
  { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply Hj. lia. }
  assert (Ce0 : cend m j tj = cend m0 j tj).
  { unfold cend. rewrite Cb0. f_equal. f_equal. f_equal. apply ld_ext. intros x Hx. apply Hj. lia. }
  assert (O : oth j d f d m).
  { split; [intros k tk rk Ek Erk Nk; exact (T k tk rk Ek Erk) |].
    split; [exact Rt |].
    split; [intros k tk rk tg' Lt Ek Erk Eg'; exact (Lw k tk rk tg' ltac:(lia) Ek Erk Eg') |].
    split; [intros k Lt Kn x Hx; exact (H0 k ltac:(lia) Kn x Hx) |].
    split; [exact Os |]. split; [exact Ds |].
    split; [intros k tk rk Lk Ek Erk; exact (U k tk rk ltac:(lia) Ek Erk) |].
    exact (conj C (conj P1 P2)). }
  assert (Code : (match tg with YA _ => [IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] | _ => [] end) =
    if isYA tg then [IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] else []) by (destruct tg; reflexivity).
  rewrite Code. destruct (isYA tg) eqn:Ya.
  - (* an array: its low-water word to 0 *)
    assert (Jh : tab_hdr j + 16 <= HB) by (unfold heap_base, tab_hdr, tab_base in *; lia).
    assert (Ms : hp <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
    cbn [app]. apply wp_cons. cbn [step exec_basic mkval].
    rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; lia).
    apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
    apply wp_store32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
    fold m.
    destruct (own_reset sts hp g1 b m0 d d m j tj rj (flat_nth j tj Ej) Jn Own)
      as (Own1 & Cb1 & Ce1 & E4 & E12 & Hdr1 & Ag1).
    set (m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z)) in *.
    set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
    pose proof Own as [[Hh _] _].
    assert (Fields : forall i o, (i < List.length rj)%nat -> In o (str_offs tj) ->
      ld m1 (fld m1 j tj i o) 4 = ld m (fld m j tj i o) 4 /\
      ld m1 (fld m1 j tj i o + 4) 4 = ld m (fld m j tj i o + 4) 4).
    { intros i o Hi Ho. assert (Ef : fld m1 j tj i o = fld m j tj i o) by (unfold fld; rewrite Cb1; reflexivity).
      rewrite Ef. exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh Ag1 Hi Ho). }
    apply (move_scan_wp F j tj rj s1 st rest P d f 0 zp ze zs zl zq Ej Er Jn (proj1 Db) (proj2 Db)).
    + exact Gl.
    + exact Pg.
    + exact K0.
    + exact Kp.
    + exact Ke.
    + exact Ks.
    + exact Kl.
    + exact Kq.
    + exact Kd.
    + exact Kf.
    + exact Own1.
    + cbn [s1 with_mem s_mem mem_bytes]. rewrite Cb1. exact Cb0.
    + cbn [s1 with_mem s_mem mem_bytes]. rewrite Ce1. exact Ce0.
    + exact E12.
    + intros _ i o Lt. lia.
    + exact (lwf1x_words m m1 j tj _ Fields Cb1 Ce1 L1).
    + apply (oth_step (tab_base, HB) (tab_base, HB) j d f f d d m m1 (proj1 Db) (N.le_refl _) (fun x => x)).
      * left. reflexivity.
      * left. reflexivity.
      * exact Ag1.
      * intros k Nk Kn x Hx. exact (Hdr1 k Nk x Hx).
      * exact O.
    + exact Done.
  - (* a carried table: its low-water word as the insertion left it *)
    destruct (L2 Ya) as [lo [El [Le Lb]]].
    cbn [app]. apply (move_scan_wp F j tj rj s st rest P d f lo zp ze zs zl zq Ej Er Jn (proj1 Db) (proj2 Db)
      Gl Pg K0 Kp Ke Ks Kl Kq Kd Kf Own Cb0 Ce0 El); [| exact L1 | exact O | exact Done].
    intros Cb i o Lt _ Ho. exact (Lb Cb i o Lt Ho).
Qed.

Hypothesis Hlen : List.length rows = List.length sts.
Hypothesis Hlen' : List.length tgs = List.length sts.

Lemma tabI_end : forall j s, (List.length sts <= j)%nat -> tabI j s -> tabI (List.length sts) s.
Proof.
  intros j s Le (Gl & Pg & K0 & Ks & d & f & Db & Kd & Kf & T & Rt & Lw & H0 & Os & Ds & U & C & P1 & P2).
  split; [exact Gl |]. split; [exact Pg |]. split; [exact K0 |]. split; [exact Ks |].
  exists d, f. split; [exact Db |]. split; [exact Kd |]. split; [exact Kf |]. split; [exact T |].
  split; [intros k tk rk Lt Ek Er; exact (Rt k tk rk ltac:(lia) Ek Er) |].
  split; [intros k tk rk tg Lk Ek; exfalso; assert (Kn : (k < List.length sts)%nat) by (apply nth_error_Some; congruence); lia |].
  split; [intros k Lk Kn; lia |]. split; [exact Os |]. split; [exact Ds |].
  split; [intros k tk rk Lk Ek; exfalso; assert (Kn : (k < List.length sts)%nat) by (apply nth_error_Some; congruence); lia |].
  split; [intros k tk Lk Ek; exact (C k tk ltac:(lia) Ek) |].
  split; [intros k k' tk tk' rk Lk Lk' Ne Ek Ek' Er; exact (P1 k k' tk tk' rk ltac:(lia) ltac:(lia) Ne Ek Ek' Er) |].
  intros k k' tk tk' Lk Lk' Ne Ek Ek'. exact (P2 k k' tk tk' ltac:(lia) ltac:(lia) Ne Ek Ek').
Qed.

(** All of [keep_tabs] from table [j] on. *)
Lemma keep_tabs_wp : forall F sts' tgs' j s st rest P,
  skipn j sts = sts' -> skipn j tgs = tgs' ->
  tabI j s -> (forall s', tabI (List.length sts) s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (keep_tabs kp ke ks kl kd kf kq j tgs' sts' ++ rest) s st P.
Proof.
  intros F sts'. induction sts' as [|tys sts' IH]; intros tgs' j s st rest P Es Eg I Done.
  - destruct tgs' as [|t tgs']; cbn [keep_tabs app]; apply Done;
      (apply (tabI_end j s); [| exact I]);
      (destruct (Nat.le_gt_cases (List.length sts) j) as [Le | Gt]; [exact Le |]);
      exfalso; pose proof (f_equal (@List.length _) Es) as L; rewrite length_skipn in L; cbn in L; lia.
  - destruct tgs' as [|t tgs'].
    + exfalso. pose proof (f_equal (@List.length _) Es) as L1. pose proof (f_equal (@List.length _) Eg) as L2.
      rewrite length_skipn in L1, L2. cbn in L1, L2. lia.
    + assert (Ej : nth_error sts j = Some tys).
      { rewrite <- (Nat.add_0_r j), <- nth_error_skipn, Es. reflexivity. }
      assert (Eg' : nth_error tgs j = Some t).
      { rewrite <- (Nat.add_0_r j), <- nth_error_skipn, Eg. reflexivity. }
      destruct (nth_error rows j) as [rj|] eqn:Er.
      2: { exfalso. apply nth_error_None in Er.
           assert (Jn : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
      cbn [keep_tabs]. rewrite <- !app_assoc.
      apply (table_wp F j tys rj t s st _ P Ej Er Eg' I).
      intros s' I'. apply (IH tgs' (S j) s' st rest P); [| | exact I' | exact Done].
      * rewrite <- (skipn_skipn 1 j), Es. reflexivity.
      * rewrite <- (skipn_skipn 1 j), Eg. reflexivity.
Qed.

(** The whole keep code of cstep, from the boundary the suffix leaves. *)
Theorem keep_all_wp : forall F s zp ze zs zl zq zd zf,
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> mem_bytes (s_mem s) = m0 ->
  lv s 0 (V32 (Z.of_N b)) -> lv s kp (V32 zp) -> lv s ke (V32 ze) -> lv s ks (V32 zs) ->
  lv s kl (V32 zl) -> lv s kq (V32 zq) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk -> ownF g1 g1 m0 k tk rk) ->
  (forall k tk rk tg, nth_error sts k = Some tk -> nth_error rows k = Some rk -> nth_error tgs k = Some tg ->
     lwf1x m0 k tk (List.length rk) /\ lwf2 m0 k tk (List.length rk) tg) ->
  outsF m0 -> dataF m0 ->
  wp M (exec F M)
    [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
     IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
     ILocalGet kf; IEqz I32; IIf None (keep_tabs kp ke ks kl kd kf kq 0 tgs sts) []] s []
    (fun s' st' => st' = [] /\ tabI (List.length sts) s').
Proof.
  intros F s zp ze zs zl zq zd zf Gl Pg Em K0 Kp Ke Ks Kl Kq Kd Kf Own Lw Os Ds.
  destruct Bnds as (Gb & Bh & U32).
  apply wp_cons. cbn [step exec_basic]. rewrite Gl, HG1.
  apply (wp_lset' M _ kd _ s [] _ (V32 (Z.of_N g1)) (V32 zd) Kd eq_refl).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  eapply wp_lset' with (w := V32 zf); [klvs | reflexivity |].
  set (s2 := setl (setl s kd (V32 (Z.of_N g1))) kf (V32 0)).
  apply wp_cons. cbn [step exec_basic]. unfold s2. rewrite !setl_globals, Gl, HG1. fold s2.
  apply wp_lget' with (w := V32 (Z.of_N b)); [unfold s2; klvs |].
  apply wp_cons. cbn [step exec_basic as_t eval_rel].
  rewrite !(GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; lia).
  replace (Z.of_N b <? Z.of_N g1)%Z with false by (symmetry; apply Z.ltb_ge; lia).
  apply wp_if_false. apply wp_nil. split; [reflexivity |].
  apply wp_lget' with (w := V32 0); [unfold s2; klvs |].
  apply wp_cons. cbn [step exec_basic as_t]. change (wrap I32 0 =? 0)%Z with true.
  apply wp_if_true. rewrite <- (app_nil_r (keep_tabs kp ke ks kl kd kf kq 0 tgs sts)).
  apply (keep_tabs_wp F sts tgs 0 s2 [] [] _ eq_refl eq_refl).
  - unfold s2. split; [rewrite !setl_globals; exact Gl |]. split; [rewrite !setl_mem; exact Pg |].
    split; [klvs |]. split; [exists zp, ze, zs, zl, zq; repeat split; klvs |].
    exists g1, 0%Z. split; [lia |]. split; [klvs |]. split; [klvs |].
    rewrite !setl_mem, Em.
    split; [| split; [| split; [| split; [| split; [exact Os | split; [exact Ds |]]]]]].
    + intros k tk rk Ek Er. exists g1, g1. split; [lia | exact (Own k tk rk Ek Er)].
    + intros k tk rk Lt. lia.
    + intros k tk rk tg _ Ek Er Eg. exact (Lw k tk rk tg Ek Er Eg).
    + intros k _ _ x _. reflexivity.
    + split; [intros k tk rk _ Ek Er; exact (proj1 (proj2 (proj1 (Own k tk rk Ek Er)))) |].
      split; [intros k tk Lk; lia |]. split; [intros k k' tk tk' rk Lk; lia |]. intros k k' tk tk' Lk; lia.
  - intros s' I'. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity | exact I'].
Qed.

(** What the finished keep gives: every table's value at the arena top,
    within the kept cursor when no fallback happened, the outputs and the
    static data. *)
Lemma keep_results : forall s, tabI (List.length sts) s ->
  exists d f, g1 <= d <= b /\ lv s kd (V32 (Z.of_N d)) /\ lv s kf (V32 f) /\
    s_globals s = G0 /\ mem_pages (s_mem s) = pg /\
    (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       ctabF tab_base HB (mem_bytes (s_mem s)) hp k tk rk) /\
    (Z.eqb (wrap I32 f) 0 = true -> forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       ctabF tab_base HB (mem_bytes (s_mem s)) d k tk rk) /\
    outsF (mem_bytes (s_mem s)) /\ dataF (mem_bytes (s_mem s)) /\
    (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
       ins_payloads_out (mem_bytes (s_mem s)) k tk (List.length rk)) /\
    (forall k tk, nth_error sts k = Some tk -> capF d (mem_bytes (s_mem s)) k tk) /\
    (forall k k' tk tk' rk lim, k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
       nth_error rows k = Some rk -> (lim = hp \/ (lim = d /\ Z.eqb (wrap I32 f) 0 = true)) ->
       ctabF (cbuf (mem_bytes (s_mem s)) k') (cend (mem_bytes (s_mem s)) k' tk')
         (mem_bytes (s_mem s)) lim k tk rk) /\
    (forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
       outs (cbuf (mem_bytes (s_mem s)) k) (cend (mem_bytes (s_mem s)) k tk)
         (cbuf (mem_bytes (s_mem s)) k') (cend (mem_bytes (s_mem s)) k' tk' - cbuf (mem_bytes (s_mem s)) k')).
Proof.
  intros s (Gl & Pg & K0 & Ks & d & f & Db & Kd & Kf & T & Rt & Lw & H0 & Os & Ds & U & C & P1 & P2).
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  exists d, f. split; [exact Db |]. split; [exact Kd |]. split; [exact Kf |].
  split; [exact Gl |]. split; [exact Pg |].
  assert (Val : forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
    ctabF tab_base HB (mem_bytes (s_mem s)) hp k tk rk).
  { intros k tk rk Ek Er. destruct (T k tk rk Ek Er) as [st [lo [_ [[Hh _] _]]]]. exact Hh. }
  assert (Lim : Z.eqb (wrap I32 f) 0 = true -> forall a c k tk rk, nth_error sts k = Some tk ->
    nth_error rows k = Some rk -> ctabF a c (mem_bytes (s_mem s)) hp k tk rk ->
    ctabF a c (mem_bytes (s_mem s)) d k tk rk).
  { intros F0 a c k tk rk Ek Er H. pose proof (Kn k tk Ek) as Kk.
    destruct (Rt k tk rk Kk Ek Er F0) as [Ce Pe].
    apply (ctabF_lim a c (mem_bytes (s_mem s)) hp d k tk rk (flat_nth k tk Ek) H).
    - clear Kn. unfold heap_base, tab_hdr, tab_base in *. lia.
    - exact Ce.
    - intros i o Hi Ho. cbv zeta. exact (Pe i o Hi Ho). }
  split; [exact Val |].
  split; [intros F0 k tk rk Ek Er; exact (Lim F0 _ _ k tk rk Ek Er (Val k tk rk Ek Er)) |].
  split; [exact Os |]. split; [exact Ds |].
  split; [intros k tk rk Ek Er; destruct (T k tk rk Ek Er) as [st [lo [_ [_ P]]]]; exact P |].
  split; [intros k tk Ek; exact (C k tk (Kn k tk Ek) Ek) |].
  split.
  - intros k k' tk tk' rk lim Ne Ek Ek' Er [-> | [-> F0]].
    + exact (P1 k k' tk tk' rk (Kn k tk Ek) (Kn k' tk' Ek') Ne Ek Ek' Er).
    + exact (Lim F0 _ _ k tk rk Ek Er (P1 k k' tk tk' rk (Kn k tk Ek) (Kn k' tk' Ek') Ne Ek Ek' Er)).
  - intros k k' tk tk' Ne Ek Ek'. exact (P2 k k' tk tk' (Kn k tk Ek) (Kn k' tk' Ek') Ne Ek Ek').
Qed.

End KeepRun.

Timeout 300 Print Assumptions keep_all_wp.
Timeout 300 Print Assumptions keep_results.
