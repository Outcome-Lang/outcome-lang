(** * One copy of the in-module reclaim

    [GirWasmReclaim.copy_all sts] is the step's keep code ([keep_tabs],
    every table an array result) run with global 1 at 0, so that every row
    buffer moves: table by table, its header's low-water word is set to 0,
    then [move_tab] copies its rows to the cursor (local [rc_d]) and
    reserves its capacity there, when the room left up to local 0 holds
    it, and sets the flag (local [rc_f]) when it does not. On carried
    schemas of integer, boolean and unit columns ([word_col]) a table's
    rows are its whole footprint, and [keep_tab] does nothing.

    [copy_all_wp]: when every table's capacity lies apart from the
    destination [D, b) and from the headers, a normal end of the copy
    leaves every table holding its rows ([ctabF] from the headers), each
    one either moved (its capacity inside [D, d), [d] the final cursor) or
    kept (its capacity as before), every one moved when the flag is 0,
    capacities still pairwise apart, and every byte below [D] outside the
    headers unchanged. The reclaim function runs it twice
    (GirWasmReclaimSound). *)
From Stdlib Require Import ZArith NArith List Bool Lia String Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot GirWasmFootUnion
  GirWasmFootUnion3 GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedRowPatch GirWasmCarriedKeepTrack
  GirWasmCarriedKeepMem GirWasmCarriedTab GirWasmSim GirWasmLoop GirWasmArith GirWasmReclaim.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** ** Rows without pointers *)

Lemma word_flat : forall tys, forallb word_col tys = true -> forallb flat_col tys = true.
Proof.
  intros tys H. rewrite forallb_forall in H |- *. intros t Ht. specialize (H t Ht).
  destruct t; try discriminate; reflexivity.
Qed.

Lemma word_no_str : forall tys, forallb word_col tys = true -> str_offs tys = [].
Proof.
  intros tys H. unfold str_offs.
  assert (F : forall offs : list N, filter (fun x : ty * N => match fst x with TStr => true | _ => false end) (combine tys offs) = []).
  { induction tys as [|t tys IH]; intros offs; [reflexivity |].
    cbn [forallb] in H. apply andb_true_iff in H as [Ht Hr].
    destruct offs as [|o offs]; [reflexivity |]. cbn [combine filter fst].
    destruct t; try discriminate; apply IH; exact Hr. }
  rewrite F. reflexivity.
Qed.

(** A row of word columns reads only its own bytes. *)
Lemma rY_word_row : forall tys a b a' b' m lim A v,
  forallb word_col tys = true -> rY a' b' m lim (tab_ty tys) A v ->
  outs a b A (msize (tab_ty tys)) -> rY a b m lim (tab_ty tys) A v.
Proof.
  intros tys a b a' b' m lim A v Wd H O. unfold tab_ty in H |- *.
  destruct v; cbn [rY] in H |- *; try contradiction.
  eapply flds_impl_at; [| exact H]. intros i t o x Ei Eo Ex Hx.
  pose proof (field_bound tys i t o Ei Eo) as B.
  rewrite nth_error_map in Ei. destruct (nth_error tys i) as [tc|] eqn:Etc; [| discriminate].
  injection Ei as <-.
  assert (Wc : word_col tc = true).
  { rewrite forallb_forall in Wd. apply Wd. eapply nth_error_In. exact Etc. }
  set (R := msize (tab_ty tys)) in *. clearbody R.
  destruct tc; try discriminate; cbn [ty_gty rY msize] in *; destruct x; try contradiction.
  all: first [exact I | (destruct Hx as [Rx _]; split; [exact Rx | eapply outs_sub; [| | exact O]; lia])].
Qed.

(** A table of word columns whose capacity avoids [[a, b)] has its
    footprint outside [[a, b)]. *)
Lemma ctabF_word : forall tys a b a' b' m lim j l,
  forallb word_col tys = true -> ctabF a' b' m lim j tys l ->
  outs a b (cbuf m j) (cend m j tys - cbuf m j) -> ctabF a b m lim j tys l.
Proof.
  intros tys a b a' b' m lim j l Wd H O.
  unfold ctabF, fsY in H |- *. rewrite N2Z.id in H |- *.
  destruct H as [Hp H]. split; [exact Hp |]. cbn [hdr] in H |- *.
  destruct H as [E [Hb [Hcap [Hbuf [Hc [Hin Harr]]]]]].
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  split; [exact Hc |]. split; [exact Hin |].
  eapply elems_impl_at; [| exact Harr]. intros i v Ev Hv.
  assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
  pose proof (row_le i (List.length l) (msize (tab_ty tys)) Hi) as R.
  assert (Lc : N.of_nat (List.length l) * msize (tab_ty tys) <=
    msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4)).
  { rewrite N.mul_comm. apply N.mul_le_mono_l. lia. }
  apply (rY_word_row tys a b a' b' m lim _ v Wd Hv).
  unfold cend, cbuf in O. eapply outs_sub; [| | exact O]; lia.
Qed.

(** ** The copy *)

Lemma copy_nodup : NoDup [0%nat; rc_p; rc_q; rc_d; rc_f].
Proof. unfold rc_p, rc_q, rc_d, rc_f. repeat constructor; cbn; intuition discriminate. Qed.

Lemma rc_nodup : NoDup [0%nat; rc_p; rc_e; rc_s; rc_l; rc_d; rc_f; rc_q; rc_g; rc_t; rc_r].
Proof. unfold rc_p, rc_e, rc_s, rc_l, rc_d, rc_f, rc_q, rc_g, rc_t, rc_r. repeat constructor; cbn; intuition discriminate. Qed.

Definition capd (m : N -> byte) (k k' : nat) (tk tk' : list ty) : Prop :=
  outs (cbuf m k) (cend m k tk) (cbuf m k') (cend m k' tk' - cbuf m k').

(** Two blocks apart, either way round. *)
Lemma apart_sym : forall a e c k, a <= e -> outs a e c k -> outs c (c + k) a (e - a).
Proof.
  intros a e c k Le O x Lo Hi. destruct (N.lt_ge_cases x c) as [Lt | Ge]; [left; exact Lt |].
  destruct (N.lt_ge_cases x (c + k)) as [Lt' | Ge']; [| right; exact Ge'].
  destruct (O x Ge Lt'); lia.
Qed.

Lemma cend_ge : forall m k tk, cbuf m k <= cend m k tk.
Proof. intros. unfold cend. lia. Qed.

Lemma hdr_bytes : forall m j k z x, k <> j -> tab_hdr k <= x < tab_hdr k + 16 ->
  write_bytes m (tab_hdr j + 12) (le_bytes 4 z) x = m x.
Proof.
  intros m j k z x Ne Hx. apply write4_out. unfold tab_hdr, tab_base in *.
  destruct (Nat.lt_total k j) as [Lt | [-> | Gt]]; [lia | congruence | lia].
Qed.

Lemma moved_hdr_other : forall m j k dst src n x, k <> j -> tab_hdr k <= x < tab_hdr k + 16 ->
  dst + n <= tab_hdr k \/ tab_hdr k + 16 <= dst ->
  moved_bytes m j dst src n x = m x.
Proof.
  intros m j k dst src n x Ne Hx Hd. apply moved_bytes_out; [| lia]. unfold tab_hdr, tab_base in *.
  destruct (Nat.lt_total k j) as [Lt | [-> | Gt]]; [lia | congruence | lia].
Qed.

Lemma tab_ty_yfree' : forall tys, forallb word_col tys = true -> yfree (tab_ty tys) = true.
Proof. intros tys H. apply GirWasmCarriedOwn.tab_ty_yfree. exact (word_flat _ H). Qed.

Section Copy.
Variables (M : wmodule) (sts : list (list ty)) (rows : list (list gv)) (m0 : N -> byte)
  (D b L : N) (G0 : list val) (pg : N) (zg zt zr : Z).
Local Notation HB := (heap_base (List.length sts)).

Hypothesis Words : forallb (forallb word_col) sts = true.
Hypothesis Hlen : List.length rows = List.length sts.
Hypothesis HD : HB <= D.
Hypothesis HDb : D <= b.
Hypothesis HbL : b <= L.
Hypothesis HL : L < 2 ^ 32.
Hypothesis Hpg : b <= pg * page_size.
Hypothesis HG1 : nth_error G0 1 = Some (V32 0).
Hypothesis Hsz : forall k tk, nth_error sts k = Some tk -> msize (tab_ty tk) < 2 ^ 32.

Hypothesis Val0 : forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
  ctabF tab_base HB m0 L k tk rk.
Hypothesis Out0 : forall k tk, nth_error sts k = Some tk ->
  outs D b (cbuf m0 k) (cend m0 k tk - cbuf m0 k).
Hypothesis CapH0 : forall k tk, nth_error sts k = Some tk ->
  outs tab_base HB (cbuf m0 k) (cend m0 k tk - cbuf m0 k).
Hypothesis CapD0 : forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
  capd m0 k k' tk tk'.

Lemma words_nth : forall k tk, nth_error sts k = Some tk -> forallb word_col tk = true.
Proof. intros k tk Ek. rewrite forallb_forall in Words. apply Words. eapply nth_error_In. exact Ek. Qed.

Lemma flat_nth' : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true.
Proof. intros k tk Ek. exact (word_flat _ (words_nth k tk Ek)). Qed.

Lemma rows_nth : forall k tk, nth_error sts k = Some tk -> exists rk, nth_error rows k = Some rk.
Proof.
  intros k tk Ek. destruct (nth_error rows k) as [rk|] eqn:Er; [eauto |].
  apply nth_error_None in Er. assert (K : (k < List.length sts)%nat) by (apply nth_error_Some; congruence). lia.
Qed.

Lemma hdr_lt : forall k, (k < List.length sts)%nat -> tab_hdr k + 16 <= HB.
Proof. intros k Hk. unfold heap_base, tab_hdr, tab_base. lia. Qed.

(** The memory between two tables, with the cursor at [d] and the flag
    [f]: every table holds its rows; tables before [j] moved below the
    cursor or kept their capacity (all moved while the flag is 0); the
    capacities pairwise apart; the headers from [j] on and every byte
    below [D] outside the headers as at the start. *)
Definition cM (j : nat) (d : N) (f : Z) (m : N -> byte) : Prop :=
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF tab_base HB m L k tk rk) /\
  (forall k tk, nth_error sts k = Some tk ->
     ld m (tab_hdr k + 8) 4 = ld m0 (tab_hdr k + 8) 4 /\
     ((k < j)%nat /\ D <= cbuf m k /\ cend m k tk <= d \/
      cbuf m k = cbuf m0 k /\ (Z.eqb (wrap I32 f) 0 = true -> (j <= k)%nat))) /\
  (forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
     capd m k k' tk tk') /\
  (forall k, (j <= k)%nat -> (k < List.length sts)%nat ->
     forall x, tab_hdr k <= x < tab_hdr k + 16 -> m x = m0 x) /\
  (forall x, x < D -> (x < tab_base \/ HB <= x) -> m x = m0 x).

(** Between two tables, the state. *)
Definition cI (j : nat) (s : state) : Prop :=
  s_globals s = G0 /\ mem_pages (s_mem s) = pg /\ lv s 0 (V32 (Z.of_N b)) /\
  (exists zp ze zs zl zq, lv s rc_p (V32 zp) /\ lv s rc_e (V32 ze) /\ lv s rc_s (V32 zs) /\
     lv s rc_l (V32 zl) /\ lv s rc_q (V32 zq)) /\
  lv s rc_g (V32 zg) /\ lv s rc_t (V32 zt) /\ lv s rc_r (V32 zr) /\
  exists d f, D <= d <= b /\ lv s rc_d (V32 (Z.of_N d)) /\ lv s rc_f (V32 f) /\
    cM j d f (mem_bytes (s_mem s)).

(** A capacity that avoids [[D, b)], or that ends below [d], avoids [[d, b)]. *)
Lemma cap_free : forall m k tk d, D <= d ->
  (cend m k tk <= d \/ outs D b (cbuf m k) (cend m k tk - cbuf m k)) ->
  outs d b (cbuf m k) (cend m k tk - cbuf m k).
Proof.
  intros m k tk d Dd [E | O].
  - apply (outs_below _ _ _ _ d); [unfold inb; pose proof (cend_ge m k tk); lia | lia].
  - eapply outs_shrink; [| | exact O]; lia.
Qed.

Lemma hdr_words : forall m j k o z, (k < List.length sts)%nat -> (j < List.length sts)%nat -> o + 4 <= 12 ->
  ld (write_bytes m (tab_hdr j + 12) (le_bytes 4 z)) (tab_hdr k + o) 4 = ld m (tab_hdr k + o) 4.
Proof.
  intros m j k o z Hk Hj Ho. apply ld_write4_out. unfold tab_hdr, tab_base.
  destruct (Nat.lt_total k j) as [Lt | [-> | Gt]]; lia.
Qed.

(** The low-water word of table [j] to 0: nothing the copy tracks
    changes, but [j]'s header bytes. *)
Lemma cM_low : forall j d f m, (j < List.length sts)%nat -> cM j d f m ->
  let m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z) in
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF tab_base HB m1 L k tk rk) /\
  (forall k, (k < List.length sts)%nat -> cbuf m1 k = cbuf m k /\
     ld m1 (tab_hdr k + 4) 4 = ld m (tab_hdr k + 4) 4 /\ ld m1 (tab_hdr k + 8) 4 = ld m (tab_hdr k + 8) 4) /\
  (forall k tk, (k < List.length sts)%nat -> cend m1 k tk = cend m k tk) /\
  (forall k, k <> j -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m1 x = m x) /\
  (forall x, (x < tab_base \/ HB <= x) -> m1 x = m x).
Proof.
  intros j d f m Jn (V & _ & _ & _ & _) m1.
  pose proof (hdr_lt j Jn) as Jh.
  assert (Jb : tab_base <= tab_hdr j) by (unfold tab_hdr; lia).
  assert (W : forall k o, (k < List.length sts)%nat -> o + 4 <= 12 -> ld m1 (tab_hdr k + o) 4 = ld m (tab_hdr k + o) 4).
  { intros k o Hk Ho. apply hdr_words; assumption. }
  assert (Cb : forall k, (k < List.length sts)%nat -> cbuf m1 k = cbuf m k).
  { intros k Hk. unfold cbuf, ldN. rewrite <- (N.add_0_r (tab_hdr k)), (W k 0 Hk ltac:(lia)). reflexivity. }
  split; [| split; [| split; [| split]]].
  - intros k tk rk Ek Erk.
    assert (Kn : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
    apply (ctabF_write tab_base HB m m1 L k tk rk (flat_nth' k tk Ek)).
    + intros x _ Hx. apply write4_out. lia.
    + intros x Hx. destruct (Nat.eq_dec k j) as [-> | Ne]; [apply write4_out; lia |].
      apply (hdr_bytes m j k 0%Z x Ne). lia.
    + exact (V k tk rk Ek Erk).
  - intros k Hk. split; [exact (Cb k Hk) |]. split; apply W; (exact Hk || lia).
  - intros k tk Hk. unfold cend. rewrite (Cb k Hk), (W k 8 Hk ltac:(lia)). reflexivity.
  - intros k Ne x Hx. exact (hdr_bytes m j k 0%Z x Ne Hx).
  - intros x Hx. apply write4_out. lia.
Qed.

(** No room for table [j]: the flag, and the table stays. *)
Lemma cM_stay : forall j d f m, (j < List.length sts)%nat -> cM j d f m ->
  cM (S j) d 1 (write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z)).
Proof.
  intros j d f m Jn I.
  destruct (cM_low j d f m Jn I) as (V1 & W1 & Ce1 & Ho1 & Fr1).
  destruct I as (V & Hk & C & H0 & Fr).
  set (m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z)) in *.
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  split; [exact V1 |]. split; [| split; [| split]].
  - intros k tk Ek. destruct (W1 k (Kn k tk Ek)) as (Cb & _ & E8).
    destruct (Hk k tk Ek) as [E8k Mk]. split; [rewrite E8; exact E8k |].
    rewrite Cb, (Ce1 k tk (Kn k tk Ek)).
    destruct Mk as [[Lt Mk] | [Kk _]]; [left; split; [lia | exact Mk] |].
    right. split; [exact Kk |]. intros F0. change (Z.eqb (wrap I32 1) 0) with false in F0. discriminate.
  - intros k k' tk tk' Ne Ek Ek'. unfold capd.
    destruct (W1 k (Kn k tk Ek)) as (Cb & _ & _). destruct (W1 k' (Kn k' tk' Ek')) as (Cb' & _ & _).
    rewrite Cb, Cb', (Ce1 k tk (Kn k tk Ek)), (Ce1 k' tk' (Kn k' tk' Ek')). exact (C k k' tk tk' Ne Ek Ek').
  - intros k Le Hk' x Hx. rewrite (Ho1 k ltac:(lia) x Hx). exact (H0 k ltac:(lia) Hk' x Hx).
  - intros x Lx Hx. rewrite (Fr1 x Hx). exact (Fr x Lx Hx).
Qed.

(** Room for table [j]: its rows at the cursor, its capacity reserved. *)
Lemma cM_move : forall j tj rj d f m, nth_error sts j = Some tj -> nth_error rows j = Some rj ->
  D <= d -> cM j d f m ->
  let m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z) in
  let rs := msize (tab_ty tj) in
  let cap := Z.to_N (ld m1 (tab_hdr j + 8) 4) in
  d + rs * cap <= b ->
  cM (S j) (d + rs * cap) f (moved_bytes m1 j d (cbuf m1 j) (rs * N.of_nat (List.length rj))).
Proof.
  intros j tj rj d f m Ej Er Dd I m1 rs cap Fit.
  assert (Jn : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  pose proof (hdr_lt j Jn) as Jh.
  assert (Jb : tab_base <= tab_hdr j) by (unfold tab_hdr; lia).
  destruct (cM_low j d f m Jn I) as (V1 & W1 & Ce1 & Ho1 & Fr1). fold m1 in V1, W1, Ce1, Ho1, Fr1.
  destruct I as (V & Hk & C & H0 & Fr).
  (* table j is kept: its capacity is the initial one *)
  destruct (Hk j tj Ej) as [E8j [[Lt _] | [Kj _]]]; [lia |].
  destruct (W1 j Jn) as (Cb1j & _ & E81j).
  assert (Capj : cbuf m1 j = cbuf m0 j /\ cend m1 j tj = cend m0 j tj).
  { rewrite (Ce1 j tj Jn), Cb1j. split; [exact Kj |]. unfold cend. rewrite Kj, E8j. reflexivity. }
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ (V1 j tj rj Ej Er)) as [Cnt [CntCap [CeL [HbL' [CbCe C32]]]]].
  set (n := rs * N.of_nat (List.length rj)).
  assert (Ln : n <= rs * cap) by (unfold n, cap, rs; apply N.mul_le_mono_l; lia).
  assert (Ecap : cend m1 j tj = cbuf m1 j + rs * cap) by reflexivity.
  assert (SrcD : outs D b (cbuf m1 j) (cend m1 j tj - cbuf m1 j))
    by (destruct Capj as [-> ->]; exact (Out0 j tj Ej)).
  assert (SrcH : outs tab_base HB (cbuf m1 j) (cend m1 j tj - cbuf m1 j))
    by (destruct Capj as [-> ->]; exact (CapH0 j tj Ej)).
  set (m2 := moved_bytes m1 j d (cbuf m1 j) n).
  destruct (moved_bytes_header m1 j d (cbuf m1 j) n ltac:(lia) ltac:(right; lia)) as [H0' [H4' [H8' H12']]].
  fold m2 in H0', H4', H8', H12'.
  assert (Ag : agree_union tab_base HB d b L m1 m2).
  { intros x Lx Hx1 Hx2. apply moved_bytes_out; lia. }
  assert (Oth : forall k, k <> j -> (k < List.length sts)%nat ->
    forall x, tab_hdr k <= x < tab_hdr k + 16 -> m2 x = m1 x).
  { intros k Ne Hk' x Hx. apply (moved_hdr_other m1 j k d (cbuf m1 j) n x Ne Hx).
    right. pose proof (hdr_lt k Hk'). lia. }
  assert (Cb2 : forall k, k <> j -> (k < List.length sts)%nat -> cbuf m2 k = cbuf m1 k).
  { intros k Ne Hk'. unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (Oth k Ne Hk'). lia. }
  assert (W82 : forall k, (k < List.length sts)%nat -> ld m2 (tab_hdr k + 8) 4 = ld m1 (tab_hdr k + 8) 4).
  { intros k Hk'. destruct (Nat.eq_dec k j) as [-> | Ne]; [exact H8' |].
    apply ld_ext. intros x Hx. apply (Oth k Ne Hk'). lia. }
  assert (Ce2 : forall k tk, k <> j -> (k < List.length sts)%nat -> cend m2 k tk = cend m1 k tk).
  { intros k tk Ne Hk'. unfold cend. rewrite (Cb2 k Ne Hk'), (W82 k Hk'). reflexivity. }
  assert (Cbj : cbuf m2 j = d) by exact H0'.
  assert (Cej : cend m2 j tj = d + rs * cap) by (unfold cend; rewrite Cbj, H8'; reflexivity).
  (* every other table's capacity avoids the free gap [d, b) *)
  assert (Free : forall k tk, k <> j -> nth_error sts k = Some tk ->
    outs d b (cbuf m1 k) (cend m1 k tk - cbuf m1 k)).
  { intros k tk Ne Ek. pose proof (Kn k tk Ek) as Hk'.
    destruct (W1 k Hk') as (Cbk & _ & E8k1). rewrite Cbk, (Ce1 k tk Hk').
    apply cap_free; [exact Dd |]. destruct (Hk k tk Ek) as [E8k [[_ [_ Le]] | [Kk _]]]; [left; exact Le |].
    right. unfold cend. rewrite Kk, E8k. exact (Out0 k tk Ek). }
  split; [| split; [| split; [| split]]].
  - (* every table's rows *)
    intros k tk rk Ek Erk. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      apply (moved_ctabF_gen (List.length sts) j tj rj m1 L d b d tab_base HB Jn (flat_nth' j tj Ej) HL).
      * lia.
      * lia.
      * exact HbL.
      * fold rs cap. lia.
      * fold rs n. eapply outs_sub; [| | eapply outs_shrink; [| | exact SrcD]]; unfold cbuf in *; lia.
      * fold rs n. eapply outs_sub; [| | exact SrcH]; unfold cbuf in *; lia.
      * exact (V1 j tj rj Ej Er).
      * apply (ctabF_word tj d b tab_base HB m1 L j rj (words_nth j tj Ej) (V1 j tj rj Ej Er)).
        eapply outs_shrink; [| | exact SrcD]; lia.
      * exact (V1 j tj rj Ej Er).
      * apply outs_above. lia.
    + apply (ctabF_union_both tab_base HB d b m1 m2 L k tk rk (tab_ty_yfree' tk (words_nth k tk Ek)) Ag).
      * intros x Hx. apply (Oth k Ne (Kn k tk Ek)). lia.
      * exact (V1 k tk rk Ek Erk).
      * apply (ctabF_word tk d b tab_base HB m1 L k rk (words_nth k tk Ek) (V1 k tk rk Ek Erk)).
        exact (Free k tk Ne Ek).
  - intros k tk Ek. pose proof (Kn k tk Ek) as Hk'.
    destruct (W1 k Hk') as (Cbk & _ & E8k1). destruct (Hk k tk Ek) as [E8k Mk].
    split; [rewrite (W82 k Hk'), E8k1; exact E8k |].
    destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. left. rewrite Cbj, Cej. split; [lia |]. split; lia.
    + rewrite (Cb2 k Ne Hk'), (Ce2 k tk Ne Hk'), Cbk, (Ce1 k tk Hk').
      destruct Mk as [[Lt Mk] | [Kk F0]]; [left; split; [lia | lia] |].
      right. split; [exact Kk |]. intros Z0. specialize (F0 Z0). lia.
  - intros k k' tk tk' Ne Ek Ek'. unfold capd.
    pose proof (Kn k tk Ek) as Ka. pose proof (Kn k' tk' Ek') as Kb.
    destruct (Nat.eq_dec k j) as [-> | Nk]; [| destruct (Nat.eq_dec k' j) as [-> | Nk']].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Cbj, Cej.
      rewrite (Cb2 k' (not_eq_sym Ne) Kb), (Ce2 k' tk' (not_eq_sym Ne) Kb).
      eapply outs_shrink; [| | exact (Free k' tk' (not_eq_sym Ne) Ek')]; lia.
    + rewrite Ej in Ek'. injection Ek' as <-. rewrite Cbj, Cej.
      rewrite (Cb2 k Nk Ka), (Ce2 k tk Nk Ka).
      pose proof (cend_ge m1 k tk) as Ge.
      pose proof (apart_sym d (d + rs * cap) (cbuf m1 k) (cend m1 k tk - cbuf m1 k) ltac:(lia)
        ltac:(eapply outs_shrink; [| | exact (Free k tk Nk Ek)]; lia)) as A.
      replace (cbuf m1 k + (cend m1 k tk - cbuf m1 k)) with (cend m1 k tk) in A by lia.
      replace (d + rs * cap - d) with (rs * cap) in A |- * by lia. exact A.
    + rewrite (Cb2 k Nk Ka), (Ce2 k tk Nk Ka), (Cb2 k' Nk' Kb), (Ce2 k' tk' Nk' Kb).
      destruct (W1 k Ka) as (Cbk & _ & _). destruct (W1 k' Kb) as (Cbk' & _ & _).
      rewrite Cbk, Cbk', (Ce1 k tk Ka), (Ce1 k' tk' Kb). exact (C k k' tk tk' Ne Ek Ek').
  - intros k Le Hk' x Hx. rewrite (Oth k ltac:(lia) Hk' x Hx), (Ho1 k ltac:(lia) x Hx).
    exact (H0 k ltac:(lia) Hk' x Hx).
  - intros x Lx Hx. assert (E2 : m2 x = m1 x) by (apply moved_bytes_out; lia).
    rewrite E2, (Fr1 x Hx). exact (Fr x Lx Hx).
Qed.

Variable (F : nat).
Local Notation run := (exec F M).

(** One table of [copy_all]: its low-water word to 0, [move_tab] in both
    cases, and [keep_tab], which has nothing to do. *)
Lemma copy_table_wp : forall j tj rest s st P,
  nth_error sts j = Some tj -> cI j s ->
  (forall s', cI (S j) s' -> wp M run rest s' st P) ->
  wp M run
    ([IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] ++
     move_tab rc_p rc_q rc_d rc_f j tj ++ keep_tab rc_p rc_e rc_s rc_l rc_d rc_f j tj ++ rest) s st P.
Proof.
  intros j tj rest s st P Ej I Done.
  pose proof rc_nodup as Nd.
  assert (Jn : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  destruct (rows_nth j tj Ej) as [rj Er].
  destruct I as (Gl & Pg & K0 & (zp & ze & zs & zl & zq & Kp & Ke & Ks & Kl & Kq) & Kg & Kt & Kr &
    d & f & Db & Kd & Kf & I).
  set (m := mem_bytes (s_mem s)) in *.
  assert (Ms : b <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  pose proof (hdr_lt j Jn) as Jh.
  (* the low-water word *)
  cbn [app]. apply wp_cons. cbn [step exec_basic mkval].
  rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; lia).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  apply wp_store32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
  fold m.
  set (m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z)).
  set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
  pose proof (cM_low j d f m Jn I) as (V1 & _ & _ & _ & _). fold m1 in V1.
  pose proof (Hsz j tj Ej) as Sz.
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ (V1 j tj rj Ej Er)) as [Cnt [CntCap _]].
  apply (move_tab_wp M run rc_p rc_q rc_d rc_f j tj (Z.of_N d) (Z.of_N b) 0%Z s1 st _ P zp zq f
    copy_nodup K0 Kp Kq Kd Kf).
  - unfold s1. cbn [s_globals with_mem]. rewrite Gl. exact HG1.
  - lia.
  - lia.
  - lia.
  - unfold s1. cbn [with_mem s_mem]. unfold mem_size in *. cbn [mem_pages]. lia.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - exact Sz.
  - unfold s1. cbn [with_mem s_mem mem_bytes]. fold m1. rewrite Cnt.
    pose proof (ld4_range m1 (tab_hdr j + 8)). lia.
  - set (s2 := move_tab_state rc_p rc_q rc_d rc_f j tj (Z.of_N d) (Z.of_N b) 0 s1).
    pose proof (move_tab_state_mem rc_p rc_q rc_d rc_f j tj (Z.of_N d) (Z.of_N b) 0 s1 ltac:(lia)) as Mem.
    pose proof (move_tab_cursor rc_p rc_q rc_d rc_f j tj (Z.of_N d) (Z.of_N b) 0 s1 zp zq f
      copy_nodup Kp Kq Kd Kf) as Cur.
    assert (Flg : lv s2 rc_f
      (V32 (if (0 <=? ld (mem_bytes (s_mem s1)) (tab_hdr j) 4)%Z &&
               negb (ld (mem_bytes (s_mem s1)) (tab_hdr j + 8) 4 * Z.of_N (msize (YT (map ty_gty tj))) <=?
                     Z.of_N b - Z.of_N d)%Z then 1%Z else f))).
    { unfold s2, move_tab_state. repeat destruct (Z.leb _ _); cbn [andb negb]; klvs. }
    cbv zeta in Mem, Cur. fold s2 in Mem, Cur, Flg.
    assert (Em1 : mem_bytes (s_mem s1) = m1) by reflexivity.
    rewrite Em1 in Mem, Cur, Flg.
    assert (Gl2 : s_globals s2 = G0) by (unfold s2; rewrite move_tab_globals; exact Gl).
    assert (Pg2 : mem_pages (s_mem s2) = pg) by (unfold s2; rewrite move_tab_pages; exact Pg).
    assert (Lv2 : forall k v, In k [0%nat; rc_e; rc_s; rc_l; rc_g; rc_t; rc_r] -> lv s k v -> lv s2 k v).
    { intros k v Hin Lk. unfold s2, move_tab_state. cbn [In] in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]; repeat destruct (Z.leb _ _); klvs. }
    assert (Lv2' : forall k, In k [rc_p; rc_q] -> exists z, lv s2 k (V32 z)).
    { intros k Hin. unfold s2, move_tab_state. cbn [In] in Hin.
      destruct Hin as [<- | [<- | []]]; repeat destruct (Z.leb _ _); eexists; klvs. }
    destruct (Lv2' rc_p ltac:(cbn; tauto)) as [zp2 Kp2]. destruct (Lv2' rc_q ltac:(cbn; tauto)) as [zq2 Kq2].
    assert (K02 : lv s2 0 (V32 (Z.of_N b))) by (apply Lv2; [cbn; tauto | exact K0]).
    assert (Ke2 : lv s2 rc_e (V32 ze)) by (apply Lv2; [cbn; tauto | exact Ke]).
    assert (Ks2 : lv s2 rc_s (V32 zs)) by (apply Lv2; [cbn; tauto | exact Ks]).
    assert (Kl2 : lv s2 rc_l (V32 zl)) by (apply Lv2; [cbn; tauto | exact Kl]).
    assert (Kg2 : lv s2 rc_g (V32 zg)) by (apply Lv2; [cbn; tauto | exact Kg]).
    assert (Kt2 : lv s2 rc_t (V32 zt)) by (apply Lv2; [cbn; tauto | exact Kt]).
    assert (Kr2 : lv s2 rc_r (V32 zr)) by (apply Lv2; [cbn; tauto | exact Kr]).
    apply keep_tab_nostr_wp; [exact (word_no_str tj (words_nth j tj Ej)) |].
    apply Done.
    assert (Ep : ld m1 (tab_hdr j) 4 = Z.of_N (cbuf m1 j)).
    { unfold cbuf, ldN. pose proof (ld4_range m1 (tab_hdr j)). lia. }
    rewrite Ep in Mem, Cur, Flg.
    replace (0 <=? Z.of_N (cbuf m1 j))%Z with true in Mem, Cur, Flg by (symmetry; apply Z.leb_le; lia).
    cbn [andb negb] in Mem, Cur, Flg.
    pose proof (ld4_range m1 (tab_hdr j + 8)) as R8.
    set (rs := msize (tab_ty tj)) in *.
    set (cap := Z.to_N (ld m1 (tab_hdr j + 8) 4)) in *.
    assert (Ecap : (ld m1 (tab_hdr j + 8) 4 * Z.of_N (msize (YT (map ty_gty tj))) = Z.of_N (rs * cap))%Z).
    { change (YT (map ty_gty tj)) with (tab_ty tj). fold rs. unfold cap. rewrite N2Z.inj_mul, Z2N.id by lia. lia. }
    rewrite Ecap in Mem, Cur, Flg.
    split; [exact Gl2 |]. split; [exact Pg2 |]. split; [exact K02 |].
    split; [exists zp2, ze, zs, zl, zq2; auto |].
    split; [exact Kg2 |]. split; [exact Kt2 |]. split; [exact Kr2 |].
    destruct (Z.leb (Z.of_N (rs * cap)) (Z.of_N b - Z.of_N d)) eqn:Fit; cbn [negb] in Mem, Cur, Flg.
    + (* moved to the cursor *)
      apply Z.leb_le in Fit.
      exists (d + rs * cap), f. split; [lia |]. split; [rewrite N2Z.inj_add; exact Cur |]. split; [exact Flg |].
      assert (Em : mem_bytes (s_mem s2) = moved_bytes m1 j d (cbuf m1 j) (rs * N.of_nat (List.length rj))).
      { rewrite Mem. rewrite !N2Z.id. f_equal. rewrite Cnt.
        change (YT (map ty_gty tj)) with (tab_ty tj). fold rs.
        apply N2Z.inj. rewrite Z2N.id by lia. rewrite N2Z.inj_mul, nat_N_Z. lia. }
      rewrite Em. apply (cM_move j tj rj d f m Ej Er (proj1 Db) I). fold m1 rs cap. lia.
    + (* no room: the flag *)
      exists d, 1%Z. split; [exact Db |]. split; [exact Cur |]. split; [exact Flg |].
      rewrite Mem. exact (cM_stay j d f m Jn I).
Qed.

(** All of [keep_tabs] from table [j] on. *)
Lemma copy_tabs_wp : forall sts' j s st rest P,
  skipn j sts = sts' -> cI j s ->
  (forall s', cI (List.length sts) s' -> wp M run rest s' st P) ->
  wp M run (keep_tabs rc_p rc_e rc_s rc_l rc_d rc_f rc_q j (rc_tgs sts') sts' ++ rest) s st P.
Proof.
  intros sts'. induction sts' as [|tys sts' IH]; intros j s st rest P Es I Done.
  - cbn [rc_tgs map keep_tabs app]. apply Done.
    assert (Le : (List.length sts <= j)%nat).
    { destruct (Nat.le_gt_cases (List.length sts) j) as [Le | Gt]; [exact Le |].
      exfalso. pose proof (f_equal (@List.length _) Es) as L'. rewrite length_skipn in L'. cbn in L'. lia. }
    destruct I as (Gl & Pg & K0 & Ks & Kg & Kt & Kr & d & f & Db & Kd & Kf & V & Hk & C & H0 & Fr).
    split; [exact Gl |]. split; [exact Pg |]. split; [exact K0 |]. split; [exact Ks |].
    split; [exact Kg |]. split; [exact Kt |]. split; [exact Kr |].
    exists d, f. split; [exact Db |]. split; [exact Kd |]. split; [exact Kf |].
    split; [exact V |]. split; [| split; [exact C | split; [| exact Fr]]].
    + intros k tk Ek. assert (Kn : (k < List.length sts)%nat) by (apply nth_error_Some; congruence).
      destruct (Hk k tk Ek) as [E8 [[Lt Mk] | [Kk F0]]]; split; try exact E8.
      * left. split; [exact Kn | exact Mk].
      * right. split; [exact Kk |]. intros Z0. specialize (F0 Z0). lia.
    + intros k Le' Kn. lia.
  - assert (Ej : nth_error sts j = Some tys).
    { rewrite <- (Nat.add_0_r j), <- nth_error_skipn, Es. reflexivity. }
    cbn [rc_tgs map keep_tabs]. rewrite <- !app_assoc.
    apply (copy_table_wp j tys _ s st P Ej I).
    intros s' I'. apply (IH (S j) s' st rest P); [| exact I' | exact Done].
    rewrite <- (skipn_skipn 1 j), Es. reflexivity.
Qed.

End Copy.

Timeout 300 Print Assumptions copy_table_wp.
Timeout 300 Print Assumptions copy_tabs_wp.
Timeout 300 Print Assumptions cM_move.
Timeout 300 Print Assumptions ctabF_word.
