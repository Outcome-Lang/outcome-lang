(** * One copy of the in-module reclaim

    [GirWasmReclaim.copy_all sts] is the step's keep code ([keep_tabs],
    every table an array result) run with global 1 at 0, so that every row
    buffer and every string moves: table by table, its header's low-water
    word is set to 0, then [move_tab] copies its rows to the cursor (local
    [rc_d]) and reserves its capacity there, when the room left up to local
    0 holds it, and sets the flag (local [rc_f]) when it does not; then
    [keep_tab] copies each row's strings to the cursor and patches the
    row's pointer ([keep_str]), or sets the flag when a string does not
    fit.

    [copy_tabs_wp]: when every table's capacity lies wholly below the
    destination [D, b) or wholly above it, apart from the headers and from
    the others, and every string payload lies apart from every capacity
    and at a place [OP] says is outside the destination, a normal end of
    the copy leaves every table holding its rows ([ctabF] from the
    headers) and the invariant [cM]: each table either moved (its capacity
    inside [D, d), [d] the final cursor) or kept (its capacity as before),
    each payload either copied (inside [D, d)) or still where [OP] put it,
    all of them moved and copied when the flag is 0, capacities pairwise
    apart, payloads apart from every capacity, and every byte outside the
    headers, the destination and the initial capacities unchanged. The
    reclaim function runs it twice (GirWasmReclaimSound). *)
From Stdlib Require Import ZArith NArith List Bool Lia String Permutation.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot GirWasmFootUnion
  GirWasmFootUnion3 GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedRowPatch GirWasmCarriedKeepTrack
  GirWasmCarriedKeepMem GirWasmCarriedTab GirWasmCarriedScan GirWasmCarriedLoadOwn GirWasmSim GirWasmLoop
  GirWasmArith GirWasmReclaim.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** ** Payloads and footprints of rows of flat columns *)

(** The payload of string field [o] of row [i] of table [k]: its start
    and its length. *)
Definition plo (m : N -> byte) (k : nat) (tk : list ty) (i : nat) (o : N) : N := ldN m (fld m k tk i o).
Definition pln (m : N -> byte) (k : nat) (tk : list ty) (i : nat) (o : N) : N :=
  Z.to_N (ld m (fld m k tk i o + 4) 4).

(** [[p, p + n)] inside [[a, e)]. *)
Definition inside (a e p n : N) : Prop := a <= p /\ p + n <= e.

(** A row of flat columns reads its own bytes and its payloads. *)
Lemma rY_flat_row : forall tys a b a' b' m lim A v,
  forallb flat_col tys = true -> rY a' b' m lim (tab_ty tys) A v ->
  outs a b A (msize (tab_ty tys)) ->
  (forall o, In o (str_offs tys) -> outs a b (ldN m (A + o)) (Z.to_N (ld m (A + o + 4) 4))) ->
  rY a b m lim (tab_ty tys) A v.
Proof.
  intros tys a b a' b' m lim A v Fl H O P. unfold tab_ty in H |- *.
  destruct v; cbn [rY] in H |- *; try contradiction.
  eapply flds_impl_at; [| exact H]. intros i t o x Ei Eo Ex Hx.
  pose proof (field_bound tys i t o Ei Eo) as B.
  destruct (flat_field tys i t Fl Ei) as [tc [Etc [-> Ftc]]].
  pose proof (fun H => P o (index_str_offs tys i o H Eo)) as Po.
  set (R := msize (tab_ty tys)) in *. clearbody R.
  destruct tc; try discriminate; cbn [ty_gty rY msize] in *; destruct x; try contradiction; try exact I.
  all: try (destruct Hx as [Rx _]; split; [exact Rx | eapply outs_sub; [| | exact O]; lia]; fail).
  destruct Hx as [Rx [_ _]]. split; [exact Rx |]. split; [eapply outs_sub; [| | exact O]; lia |].
  specialize (Po Etc). destruct Rx as [_ [_ E]]. rewrite E, ZN_nat in Po. exact Po.
Qed.

(** A table of flat columns whose capacity and payloads avoid [[a, b)]
    has its footprint outside [[a, b)]. *)
Lemma ctabF_flat : forall tys a b a' b' m lim j l,
  forallb flat_col tys = true -> ctabF a' b' m lim j tys l ->
  outs a b (cbuf m j) (cend m j tys - cbuf m j) ->
  (forall i o, (i < List.length l)%nat -> In o (str_offs tys) -> outs a b (plo m j tys i o) (pln m j tys i o)) ->
  ctabF a b m lim j tys l.
Proof.
  intros tys a b a' b' m lim j l Fl H O P.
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
  apply (rY_flat_row tys a b a' b' m lim _ v Fl Hv).
  - unfold cend, cbuf in O. eapply outs_sub; [| | exact O]; lia.
  - intros o Ho. exact (P i o Hi Ho).
Qed.

(** What a table's footprint says of one payload. *)
Lemma ctabF_pay : forall a b m lim j tys l i o,
  ctabF a b m lim j tys l -> (i < List.length l)%nat -> In o (str_offs tys) ->
  outs a b (plo m j tys i o) (pln m j tys i o) /\ plo m j tys i o + pln m j tys i o <= lim /\
  outs a b (fld m j tys i o) 8.
Proof.
  intros a b m lim j tys l i o H Hi Ho.
  destruct (ctabF_payload_outs a b m lim j tys l i o H Hi Ho) as [O O8]. cbv zeta in O, O8.
  split; [exact O |]. split; [| exact O8].
  unfold ctabF, fsY in H. rewrite N2Z.id in H. destruct H as [_ H]. cbn [hdr] in H.
  destruct H as [_ [_ [_ [_ [_ [_ El]]]]]].
  destruct (nth_error l i) as [v|] eqn:Ev; [| apply nth_error_None in Ev; lia].
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ El Ev) as R.
  destruct (row_string_field _ _ _ _ _ _ _ _ R Ho) as [txt [[_ [[Hs _] E]] _]].
  unfold plo, pln, fld, cbuf. rewrite E, ZN_nat. unfold inb in Hs. lia.
Qed.

(** A payload is read through its field's two words. *)
Lemma pay_same : forall m m' k tk i o,
  (forall x, tab_hdr k <= x < tab_hdr k + 4 -> m' x = m x) ->
  (forall x, fld m k tk i o <= x < fld m k tk i o + 8 -> m' x = m x) ->
  fld m' k tk i o = fld m k tk i o /\ plo m' k tk i o = plo m k tk i o /\ pln m' k tk i o = pln m k tk i o.
Proof.
  intros m m' k tk i o Hh Hf.
  assert (Ef : fld m' k tk i o = fld m k tk i o).
  { unfold fld, cbuf, ldN. f_equal. f_equal. f_equal. apply ld_ext. intros x Hx. apply Hh. lia. }
  split; [exact Ef |]. unfold plo, pln, ldN. rewrite Ef.
  split; f_equal; apply ld_ext; intros x Hx; apply Hf; lia.
Qed.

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

(** The copy's locals: distinct. *)
Lemma copy_nodup : NoDup [0%nat; rc_p; rc_q; rc_d; rc_f].
Proof. unfold rc_p, rc_q, rc_d, rc_f. repeat constructor; cbn; intuition discriminate. Qed.

Lemma rc_nodup : NoDup [0%nat; rc_p; rc_e; rc_s; rc_l; rc_d; rc_f; rc_q; rc_g; rc_t; rc_r].
Proof. unfold rc_p, rc_e, rc_s, rc_l, rc_d, rc_f, rc_q, rc_g, rc_t, rc_r. repeat constructor; cbn; intuition discriminate. Qed.

Lemma keep_nodup : NoDup [0%nat; rc_p; rc_e; rc_s; rc_l; rc_d; rc_f].
Proof. unfold rc_p, rc_e, rc_s, rc_l, rc_d, rc_f. repeat constructor; cbn; intuition discriminate. Qed.

Lemma str_nodup : NoDup [0%nat; rc_p; rc_s; rc_l; rc_d; rc_f].
Proof. unfold rc_p, rc_s, rc_l, rc_d, rc_f. repeat constructor; cbn; intuition discriminate. Qed.

Definition capd (m : N -> byte) (k k' : nat) (tk tk' : list ty) : Prop :=
  outs (cbuf m k) (cend m k tk) (cbuf m k') (cend m k' tk' - cbuf m k').

(** Locals of the reclaim function through [setl]: its indices are
    numerals, told apart by [discriminate]. *)
Ltac rlv :=
  match goal with
  | |- lv (with_mem ?s ?m) ?k ?v => change (lv s k v); rlv
  | |- lv (setl ?s ?k ?v) ?k _ => eapply lv_setl_same; rlv
  | |- lv (setl ?s ?k ?v) ?i _ => eapply lv_setl_other;
      [rlv | unfold rc_p, rc_e, rc_s, rc_l, rc_d, rc_f, rc_q, rc_g, rc_t, rc_r; discriminate | rlv]
  | |- lv _ _ _ => eassumption
  end.

Lemma triple_dec : forall (k j i' i : nat) (o' o : N), (k = j /\ i' = i /\ o' = o) \/ ~ (k = j /\ i' = i /\ o' = o).
Proof.
  intros. destruct (Nat.eq_dec k j); [destruct (Nat.eq_dec i' i); [destruct (N.eq_dec o' o) |] |].
  - left. auto.
  - right. intros (_ & _ & E). contradiction.
  - right. intros (_ & E & _). contradiction.
  - right. intros (E & _ & _). contradiction.
Qed.

Section Copy.
Variables (M : wmodule) (sts : list (list ty)) (rows : list (list gv)) (m0 : N -> byte)
  (D b L : N) (OP : N -> N -> Prop) (G0 : list val) (pg : N) (zg zt zr : Z).
Local Notation HB := (heap_base (List.length sts)).

Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis Hlen : List.length rows = List.length sts.
Hypothesis HD : HB <= D.
Hypothesis HDb : D <= b.
Hypothesis HbL : b <= L.
Hypothesis HL : L < 2 ^ 32.
Hypothesis Hpg : L <= pg * page_size.
Hypothesis HG1 : nth_error G0 1 = Some (V32 0).
Hypothesis Hsz : forall k tk, nth_error sts k = Some tk -> msize (tab_ty tk) < 2 ^ 32.

(** Every initial capacity lies below the destination or above it. *)
Hypothesis Pos0 : forall k tk, nth_error sts k = Some tk -> cend m0 k tk <= D \/ b <= cbuf m0 k.
Hypothesis CapH0 : forall k tk, nth_error sts k = Some tk ->
  outs tab_base HB (cbuf m0 k) (cend m0 k tk - cbuf m0 k).
(** Where a payload not yet copied may lie: outside the destination. *)
Hypothesis OPout : forall p n, OP p n -> outs D b p n.

Lemma flat_nth' : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true.
Proof. intros k tk Ek. rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In. exact Ek. Qed.

Lemma rows_nth : forall k tk, nth_error sts k = Some tk -> exists rk, nth_error rows k = Some rk.
Proof.
  intros k tk Ek. destruct (nth_error rows k) as [rk|] eqn:Er; [eauto |].
  apply nth_error_None in Er. assert (K : (k < List.length sts)%nat) by (apply nth_error_Some; congruence). lia.
Qed.

Lemma hdr_lt : forall k, (k < List.length sts)%nat -> tab_hdr k + 16 <= HB.
Proof. intros k Hk. unfold heap_base, tab_hdr, tab_base. lia. Qed.

Lemma kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat.
Proof. intros k tk Ek. apply nth_error_Some. congruence. Qed.

(** The payload facts, with the cursor at [d], the flag [f] and the
    fields [dn] already scanned: every payload apart from every capacity,
    and either copied (inside [D, d)) or where [OP] puts it, not yet
    scanned while the flag is 0. *)
Definition pays (dn : nat -> nat -> N -> Prop) (d : N) (f : Z) (m : N -> byte) : Prop :=
  forall k tk rk i o, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
    (i < List.length rk)%nat -> In o (str_offs tk) ->
    (forall k' tk', nth_error sts k' = Some tk' ->
       outs (cbuf m k') (cend m k' tk') (plo m k tk i o) (pln m k tk i o)) /\
    (inside D d (plo m k tk i o) (pln m k tk i o) \/
     OP (plo m k tk i o) (pln m k tk i o) /\ (Z.eqb (wrap I32 f) 0 = true -> ~ dn k i o)).

(** The memory between two copy steps, with the cursor at [d] and the
    flag [f]: every table holds its rows; tables before [j] moved below
    the cursor or kept their capacity (all moved while the flag is 0); the
    capacities pairwise apart; every byte outside the headers, the
    destination and the initial capacities as at the start; the payload
    facts. *)
Definition cM (j : nat) (dn : nat -> nat -> N -> Prop) (d : N) (f : Z) (m : N -> byte) : Prop :=
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF tab_base HB m L k tk rk) /\
  (forall k tk, nth_error sts k = Some tk ->
     ld m (tab_hdr k + 8) 4 = ld m0 (tab_hdr k + 8) 4 /\
     ((k < j)%nat /\ D <= cbuf m k /\ cend m k tk <= d \/
      cbuf m k = cbuf m0 k /\ (Z.eqb (wrap I32 f) 0 = true -> (j <= k)%nat))) /\
  (forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
     capd m k k' tk tk') /\
  (forall x, x < L -> (x < tab_base \/ HB <= x) -> (x < D \/ b <= x) ->
     (forall k tk, nth_error sts k = Some tk -> x < cbuf m0 k \/ cend m0 k tk <= x) -> m x = m0 x) /\
  pays dn d f m.

(** A capacity: moved below the cursor, or initial. *)
Lemma cM_cap : forall j dn d f m k tk, cM j dn d f m -> nth_error sts k = Some tk ->
  (D <= cbuf m k /\ cend m k tk <= d) \/ (cbuf m k = cbuf m0 k /\ cend m k tk = cend m0 k tk).
Proof.
  intros j dn d f m k tk (_ & Hk & _) Ek. destruct (Hk k tk Ek) as [E8 [[_ Mv] | [Kp _]]]; [left; exact Mv |].
  right. split; [exact Kp |]. unfold cend. rewrite Kp, E8. reflexivity.
Qed.

(** Every capacity avoids the headers and the free part [d', b) of the
    destination. *)
Lemma cM_cap_free : forall j dn d f m k tk d', cM j dn d f m -> nth_error sts k = Some tk -> D <= d -> d <= d' ->
  outs tab_base HB (cbuf m k) (cend m k tk - cbuf m k) /\
  (cend m k tk <= d' \/ b <= cbuf m k) /\ outs d' b (cbuf m k) (cend m k tk - cbuf m k).
Proof.
  intros j dn d f m k tk d' I Ek HDd Dd.
  destruct (cM_cap j dn d f m k tk I Ek) as [[Ge Le] | [Eb Ee]].
  - split; [apply outs_above; lia |]. split; [left; lia |].
    apply (outs_below _ _ _ _ d'); [unfold inb; pose proof (cend_ge m k tk); lia | lia].
  - rewrite Eb, Ee. split; [exact (CapH0 k tk Ek) |].
    destruct (Pos0 k tk Ek) as [Le | Ge].
    + split; [left; lia |]. apply (outs_below _ _ _ _ d'); [unfold inb; pose proof (cend_ge m0 k tk); lia | lia].
    + split; [right; exact Ge |]. apply outs_above. exact Ge.
Qed.

(** A payload avoids the free part of the destination. *)
Lemma pay_free : forall p n d d', D <= d -> d <= d' -> (inside D d p n \/ OP p n) -> outs d' b p n.
Proof.
  intros p n d d' Dd Le [[I1 I2] | O] x Lo Hi; [left; lia |].
  destruct (OPout p n O x Lo Hi); [left; lia | right; exact H].
Qed.

(** Every table's footprint avoids the free part of the destination. *)
Lemma cM_foot_gap : forall j dn d f m k tk rk d', cM j dn d f m -> nth_error sts k = Some tk ->
  nth_error rows k = Some rk -> D <= d -> d <= d' -> ctabF d' b m L k tk rk.
Proof.
  intros j dn d f m k tk rk d' I Ek Er Dd Le.
  pose proof I as (V & _ & _ & _ & P).
  apply (ctabF_flat tk d' b tab_base HB m L k rk (flat_nth' k tk Ek) (V k tk rk Ek Er)).
  - exact (proj2 (proj2 (cM_cap_free j dn d f m k tk d' I Ek Dd Le))).
  - intros i o Hi Ho. destruct (P k tk rk i o Ek Er Hi Ho) as [_ G].
    apply (pay_free _ _ d d' Dd Le). destruct G as [G | [G _]]; [left | right]; exact G.
Qed.

(** Every table's footprint avoids every other capacity. *)
Lemma cM_foot_cap : forall j dn d f m k tk rk k' tk', cM j dn d f m -> nth_error sts k = Some tk ->
  nth_error rows k = Some rk -> nth_error sts k' = Some tk' -> k' <> k ->
  ctabF (cbuf m k') (cend m k' tk') m L k tk rk.
Proof.
  intros j dn d f m k tk rk k' tk' I Ek Er Ek' Ne.
  pose proof I as (V & _ & C & _ & P).
  apply (ctabF_flat tk _ _ tab_base HB m L k rk (flat_nth' k tk Ek) (V k tk rk Ek Er)).
  - exact (C k' k tk' tk Ne Ek' Ek).
  - intros i o Hi Ho. exact (proj1 (P k tk rk i o Ek Er Hi Ho) k' tk' Ek').
Qed.

(** Field words of a table, within its capacity. *)
Lemma cM_fld : forall j dn d f m k tk rk i o, cM j dn d f m -> nth_error sts k = Some tk ->
  nth_error rows k = Some rk -> (i < List.length rk)%nat -> In o (str_offs tk) ->
  cbuf m k <= fld m k tk i o /\ fld m k tk i o + 8 <= cend m k tk.
Proof.
  intros j dn d f m k tk rk i o (V & _) Ek Er Hi Ho.
  destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ (V k tk rk Ek Er) Hi Ho) as [_ C].
  split; [unfold fld; lia | exact C].
Qed.

(** Only the flag (to 1), the scanned fields, and the tables moved so far
    (more of them) change. *)
Lemma cM_flag : forall j j' dn dn' d f m, (j <= j')%nat -> cM j dn d f m -> cM j' dn' d 1 m.
Proof.
  intros j j' dn dn' d f m Le (V & Hk & C & Fr & P).
  split; [exact V |]. split; [| split; [exact C | split; [exact Fr |]]].
  - intros k tk Ek. destruct (Hk k tk Ek) as [E8 [[Lt Mk] | [Kk _]]]; split; try exact E8.
    + left. split; [lia | exact Mk].
    + right. split; [exact Kk |]. intros F0. discriminate F0.
  - intros k tk rk i o Ek Er Hi Ho. destruct (P k tk rk i o Ek Er Hi Ho) as [A [G | [G _]]].
    + split; [exact A | left; exact G].
    + split; [exact A |]. right. split; [exact G |]. intros F0. discriminate F0.
Qed.

(** Fewer scanned fields, and a later cursor. *)
Lemma cM_weaken : forall j dn dn' d d' f m, d <= d' ->
  (forall k tk rk i o, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     (i < List.length rk)%nat -> In o (str_offs tk) -> dn' k i o -> dn k i o) ->
  cM j dn d f m -> cM j dn' d' f m.
Proof.
  intros j dn dn' d d' f m Le Sub (V & Hk & C & Fr & P).
  split; [exact V |]. split; [| split; [exact C | split; [exact Fr |]]].
  - intros k tk Ek. destruct (Hk k tk Ek) as [E8 [[Lt Mk] | Kk]]; split; try exact E8; [left | right; exact Kk].
    split; [exact Lt | lia].
  - intros k tk rk i o Ek Er Hi Ho. destruct (P k tk rk i o Ek Er Hi Ho) as [A [[G1 G2] | [G Nd]]].
    + split; [exact A | left; split; lia].
    + split; [exact A |]. right. split; [exact G |]. intros F0 Dn. exact (Nd F0 (Sub k tk rk i o Ek Er Hi Ho Dn)).
Qed.

(** The low-water word of table [jj] to 0: nothing the copy tracks
    changes. *)
Lemma cM_low : forall j dn d f m jj, (jj < List.length sts)%nat -> D <= d -> cM j dn d f m ->
  cM j dn d f (write_bytes m (tab_hdr jj + 12) (le_bytes 4 0%Z)).
Proof.
  intros j dn d f m jj Jn Dd I.
  pose proof I as (V & Hkk & C & Fr & P).
  set (m1 := write_bytes m (tab_hdr jj + 12) (le_bytes 4 0%Z)).
  pose proof (hdr_lt jj Jn) as Jh.
  assert (Jb : tab_base <= tab_hdr jj) by (unfold tab_hdr; lia).
  assert (Out : forall x, (x < tab_base \/ HB <= x) -> m1 x = m x).
  { intros x Hx. apply write4_out. lia. }
  assert (W : forall k o, (k < List.length sts)%nat -> o + 4 <= 12 ->
    ld m1 (tab_hdr k + o) 4 = ld m (tab_hdr k + o) 4).
  { intros k o Hk Ho. apply ld_write4_out. unfold tab_hdr, tab_base.
    destruct (Nat.lt_total k jj) as [Lt | [-> | Gt]]; lia. }
  assert (Cb : forall k, (k < List.length sts)%nat -> cbuf m1 k = cbuf m k).
  { intros k Hk. unfold cbuf, ldN. rewrite <- (N.add_0_r (tab_hdr k)), (W k 0 Hk ltac:(lia)). reflexivity. }
  assert (Ce : forall k tk, (k < List.length sts)%nat -> cend m1 k tk = cend m k tk).
  { intros k tk Hk. unfold cend. rewrite (Cb k Hk), (W k 8 Hk ltac:(lia)). reflexivity. }
  assert (H4 : forall k, (k < List.length sts)%nat -> forall x, tab_hdr k <= x < tab_hdr k + 12 -> m1 x = m x).
  { intros k Hk x Hx. destruct (Nat.eq_dec k jj) as [-> | Ne]; [apply write4_out; lia |].
    apply (hdr_bytes m jj k 0%Z x Ne). lia. }
  split; [| split; [| split; [| split]]].
  - intros k tk rk Ek Er.
    apply (ctabF_write tab_base HB m m1 L k tk rk (flat_nth' k tk Ek)); [| | exact (V k tk rk Ek Er)].
    + intros x _ Hx. exact (Out x Hx).
    + exact (H4 k (kn k tk Ek)).
  - intros k tk Ek. rewrite (W k 8 (kn k tk Ek) ltac:(lia)), (Cb k (kn k tk Ek)), (Ce k tk (kn k tk Ek)).
    exact (Hkk k tk Ek).
  - intros k k' tk tk' Ne Ek Ek'. unfold capd.
    rewrite (Cb k (kn k tk Ek)), (Cb k' (kn k' tk' Ek')), (Ce k tk (kn k tk Ek)), (Ce k' tk' (kn k' tk' Ek')).
    exact (C k k' tk tk' Ne Ek Ek').
  - intros x Lx Hx Gx Cx. rewrite (Out x Hx). exact (Fr x Lx Hx Gx Cx).
  - intros k tk rk i o Ek Er Hi Ho.
    destruct (cM_fld j dn d f m k tk rk i o I Ek Er Hi Ho) as [F1 F2].
    destruct (cM_cap_free j dn d f m k tk d I Ek Dd (N.le_refl d)) as [CH _].
    destruct (pay_same m m1 k tk i o) as [_ [E0 E4]].
    + intros x Hx. apply (H4 k (kn k tk Ek)). lia.
    + intros x Hx. apply Out. destruct (CH x ltac:(lia) ltac:(lia)); [left | right]; lia.
    + rewrite E0, E4.
      destruct (P k tk rk i o Ek Er Hi Ho) as [A G]. split; [| exact G].
      intros k' tk' Ek'. rewrite (Cb k' (kn k' tk' Ek')), (Ce k' tk' (kn k' tk' Ek')). exact (A k' tk' Ek').
Qed.

(** Room for table [j]: its rows at the cursor, its capacity reserved. *)
Lemma cM_move : forall j tj rj dn d f m, nth_error sts j = Some tj -> nth_error rows j = Some rj ->
  D <= d -> cM j dn d f m ->
  let rs := msize (tab_ty tj) in
  let cap := Z.to_N (ld m (tab_hdr j + 8) 4) in
  d + rs * cap <= b ->
  cM (S j) dn (d + rs * cap) f (moved_bytes m j d (cbuf m j) (rs * N.of_nat (List.length rj))) /\
  ld (moved_bytes m j d (cbuf m j) (rs * N.of_nat (List.length rj))) (tab_hdr j + 12) 4 = 0%Z.
Proof.
  intros j tj rj dn d f m Ej Er Dd I rs cap Fit.
  pose proof (kn j tj Ej) as Jn.
  pose proof (hdr_lt j Jn) as Jh.
  assert (Jb : tab_base <= tab_hdr j) by (unfold tab_hdr; lia).
  pose proof I as (V & Hk & C & Fr & P).
  destruct (Hk j tj Ej) as [E8j [[Lt _] | [Kj _]]]; [lia |].
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ (V j tj rj Ej Er)) as [Cnt [CntCap [CeL [HbL' [CbCe C32]]]]].
  destruct (cM_cap_free j dn d f m j tj d I Ej Dd (N.le_refl d)) as [SrcH [_ SrcD]].
  set (n := rs * N.of_nat (List.length rj)).
  assert (Ln : n <= rs * cap) by (unfold n, cap, rs; apply N.mul_le_mono_l; lia).
  assert (Ecap : cend m j tj = cbuf m j + rs * cap) by reflexivity.
  set (src := cbuf m j) in *.
  set (m2 := moved_bytes m j d src n).
  destruct (moved_bytes_header m j d src n ltac:(lia) ltac:(right; lia)) as [H0' [H4' [H8' H12']]].
  fold m2 in H0', H4', H8', H12'.
  assert (Ag : agree_union tab_base HB d b L m m2).
  { intros x Lx Hx1 Hx2. apply moved_bytes_out; lia. }
  assert (Oth : forall k, k <> j -> (k < List.length sts)%nat ->
    forall x, tab_hdr k <= x < tab_hdr k + 16 -> m2 x = m x).
  { intros k Ne Hk' x Hx. apply (moved_hdr_other m j k d src n x Ne Hx).
    right. pose proof (hdr_lt k Hk'). lia. }
  assert (Cb2 : forall k, k <> j -> (k < List.length sts)%nat -> cbuf m2 k = cbuf m k).
  { intros k Ne Hk'. unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (Oth k Ne Hk'). lia. }
  assert (W82 : forall k, (k < List.length sts)%nat -> ld m2 (tab_hdr k + 8) 4 = ld m (tab_hdr k + 8) 4).
  { intros k Hk'. destruct (Nat.eq_dec k j) as [-> | Ne]; [exact H8' |].
    apply ld_ext. intros x Hx. apply (Oth k Ne Hk'). lia. }
  assert (Ce2 : forall k tk, k <> j -> (k < List.length sts)%nat -> cend m2 k tk = cend m k tk).
  { intros k tk Ne Hk'. unfold cend. rewrite (Cb2 k Ne Hk'), (W82 k Hk'). reflexivity. }
  assert (Cbj : cbuf m2 j = d) by exact H0'.
  assert (Cej : cend m2 j tj = d + rs * cap) by (unfold cend; rewrite Cbj, H8'; reflexivity).
  assert (Free : forall k tk, k <> j -> nth_error sts k = Some tk -> outs d b (cbuf m k) (cend m k tk - cbuf m k)).
  { intros k tk Ne Ek. exact (proj2 (proj2 (cM_cap_free j dn d f m k tk d I Ek Dd (N.le_refl d)))). }
  assert (Copy : forall k, k < n -> m2 (d + k) = m (src + k)).
  { intros k Hk'. unfold m2, moved_bytes. rewrite !write4_out by lia. unfold copy_bytes.
    replace ((d <=? d + k) && (d + k <? d + n)) with true
      by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
    f_equal. lia. }
  (* the moved table's field words are its old ones *)
  assert (Words : forall i o, (i < List.length rj)%nat -> In o (str_offs tj) ->
     plo m2 j tj i o = plo m j tj i o /\ pln m2 j tj i o = pln m j tj i o).
  { intros i o Hi Ho. pose proof (str_offs_bound tj o Ho) as Ob. fold (tab_ty tj) rs in Ob.
    pose proof (row_le i (List.length rj) rs Hi) as R.
    assert (Lin : N.of_nat (List.length rj) * rs = n) by (unfold n; lia).
    unfold plo, pln, ldN, fld. rewrite Cbj. fold src rs.
    split; f_equal; apply ld_shift; intros k Hk'.
    - replace (d + N.of_nat i * rs + o + k) with (d + (N.of_nat i * rs + o + k)) by lia.
      rewrite Copy by lia. f_equal. lia.
    - replace (d + N.of_nat i * rs + o + 4 + k) with (d + (N.of_nat i * rs + o + 4 + k)) by lia.
      rewrite Copy by lia. f_equal. lia. }
  split; [| exact H12'].
  split; [| split; [| split; [| split]]].
  - (* every table's rows *)
    intros k tk rk Ek Erk. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      apply (moved_ctabF_gen (List.length sts) j tj rj m L d b d tab_base HB Jn (flat_nth' j tj Ej) HL).
      * lia.
      * lia.
      * exact HbL.
      * fold rs cap. lia.
      * fold rs n. eapply outs_sub; [| | eapply outs_shrink; [| | exact SrcD]]; unfold src, cbuf in *; lia.
      * fold rs n. eapply outs_sub; [| | exact SrcH]; unfold src, cbuf in *; lia.
      * exact (V j tj rj Ej Er).
      * exact (cM_foot_gap j dn d f m j tj rj d I Ej Er Dd (N.le_refl d)).
      * exact (V j tj rj Ej Er).
      * apply outs_above. lia.
    + apply (ctabF_union_both tab_base HB d b m m2 L k tk rk (tab_ty_yfree tk (flat_nth' k tk Ek)) Ag).
      * intros x Hx. apply (Oth k Ne (kn k tk Ek)). lia.
      * exact (V k tk rk Ek Erk).
      * exact (cM_foot_gap j dn d f m k tk rk d I Ek Erk Dd (N.le_refl d)).
  - intros k tk Ek. pose proof (kn k tk Ek) as Hk'. destruct (Hk k tk Ek) as [E8k Mk].
    split; [rewrite (W82 k Hk'); exact E8k |].
    destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. left. rewrite Cbj, Cej. split; [lia |]. split; lia.
    + rewrite (Cb2 k Ne Hk'), (Ce2 k tk Ne Hk').
      destruct Mk as [[Lt Mk] | [Kk F0]]; [left; split; [lia | lia] |].
      right. split; [exact Kk |]. intros Z0. specialize (F0 Z0). lia.
  - intros k k' tk tk' Ne Ek Ek'. unfold capd.
    pose proof (kn k tk Ek) as Ka. pose proof (kn k' tk' Ek') as Kb.
    destruct (Nat.eq_dec k j) as [-> | Nk]; [| destruct (Nat.eq_dec k' j) as [-> | Nk']].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Cbj, Cej.
      rewrite (Cb2 k' (not_eq_sym Ne) Kb), (Ce2 k' tk' (not_eq_sym Ne) Kb).
      eapply outs_shrink; [| | exact (Free k' tk' (not_eq_sym Ne) Ek')]; lia.
    + rewrite Ej in Ek'. injection Ek' as <-. rewrite Cbj, Cej.
      rewrite (Cb2 k Nk Ka), (Ce2 k tk Nk Ka).
      pose proof (cend_ge m k tk) as Ge.
      pose proof (apart_sym d (d + rs * cap) (cbuf m k) (cend m k tk - cbuf m k) ltac:(lia)
        ltac:(eapply outs_shrink; [| | exact (Free k tk Nk Ek)]; lia)) as A.
      replace (cbuf m k + (cend m k tk - cbuf m k)) with (cend m k tk) in A by lia.
      replace (d + rs * cap - d) with (rs * cap) in A |- * by lia. exact A.
    + rewrite (Cb2 k Nk Ka), (Ce2 k tk Nk Ka), (Cb2 k' Nk' Kb), (Ce2 k' tk' Nk' Kb).
      exact (C k k' tk tk' Ne Ek Ek').
  - intros x Lx Hx Gx Cx. assert (E2 : m2 x = m x).
    { apply moved_bytes_out; [pose proof (hdr_lt j Jn); unfold tab_hdr in *; lia | lia]. }
    rewrite E2. exact (Fr x Lx Hx Gx Cx).
  - intros k tk rk i o Ek Erk Hi Ho.
    assert (Same : plo m2 k tk i o = plo m k tk i o /\ pln m2 k tk i o = pln m k tk i o).
    { destruct (Nat.eq_dec k j) as [-> | Ne].
      - rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-. exact (Words i o Hi Ho).
      - destruct (cM_fld j dn d f m k tk rk i o I Ek Erk Hi Ho) as [F1 F2].
        destruct (cM_cap_free j dn d f m k tk d I Ek Dd (N.le_refl d)) as [CH [_ CG]].
        destruct (pay_same m m2 k tk i o) as [_ [E0 E4]]; [| | split; [exact E0 | exact E4]].
        + intros x Hx. apply (Oth k Ne (kn k tk Ek)). lia.
        + intros x Hx. apply moved_bytes_out.
          * destruct (CH x ltac:(lia) ltac:(lia)); unfold tab_hdr in *; lia.
          * destruct (CG x ltac:(lia) ltac:(lia)); lia. }
    destruct Same as [E0 E4]. rewrite E0, E4.
    destruct (P k tk rk i o Ek Erk Hi Ho) as [A G].
    split.
    + intros k' tk' Ek'. destruct (Nat.eq_dec k' j) as [-> | Ne'].
      * rewrite Ej in Ek'. injection Ek' as <-. rewrite Cbj, Cej.
        apply (outs_shrink d b); [lia | lia |].
        apply (pay_free _ _ d d Dd (N.le_refl d)). destruct G as [G | [G _]]; [left | right]; exact G.
      * rewrite (Cb2 k' Ne' (kn k' tk' Ek')), (Ce2 k' tk' Ne' (kn k' tk' Ek')). exact (A k' tk' Ek').
    + destruct G as [[G1 G2] | G]; [left; split; lia | right; exact G].
Qed.

(** String field [o] of table [j]'s row [i] copied to the cursor, its
    pointer patched. *)
Lemma cM_str : forall j tj rj dn d f m i o,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> D <= d ->
  cM (S j) dn d f m -> (i < List.length rj)%nat -> In o (str_offs tj) ->
  let F := fld m j tj i o in
  let n := Z.to_N (ld m (F + 4) 4) in
  d + n <= b ->
  cM (S j) (fun k i' o' => dn k i' o' \/ (k = j /\ i' = i /\ o' = o)) (d + n) f (str_patch m F d (ldN m F) n) /\
  cbuf (str_patch m F d (ldN m F) n) j = cbuf m j.
Proof.
  intros j tj rj dn d f m i o Ej Er Dd I Hi Ho F n Fit.
  pose proof (kn j tj Ej) as Jn.
  pose proof (hdr_lt j Jn) as Jh.
  assert (Jb : tab_base <= tab_hdr j) by (unfold tab_hdr; lia).
  pose proof I as (V & Hk & C & Fr & P).
  destruct (cM_fld (S j) dn d f m j tj rj i o I Ej Er Hi Ho) as [F1 F2]. fold F in F1, F2.
  destruct (cM_cap_free (S j) dn d f m j tj d I Ej Dd (N.le_refl d)) as [CHj [CGj FRj]].
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ (V j tj rj Ej Er)) as [Cnt [CntCap [CeL [HbL' [CbCe C32]]]]].
  assert (HBt : tab_base + 8 <= HB) by (unfold heap_base, tab_hdr, tab_base; lia).
  assert (EF : F = ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tj) + o) by reflexivity.
  set (m' := str_patch m F d (ldN m F) n).
  assert (Rd : d < 2 ^ 32) by lia.
  (* the field's bytes: in the capacity, outside the headers and the gap *)
  assert (FH : forall x, F <= x < F + 8 -> (x < tab_base \/ HB <= x) /\ (x < d \/ b <= x)).
  { intros x Hx. split; [apply CHj; lia |]. destruct (FRj x ltac:(lia) ltac:(lia)); [left | right]; lia. }
  assert (Hd : forall k, (k < List.length sts)%nat -> forall x, tab_hdr k <= x < tab_hdr k + 16 -> m' x = m x).
  { intros k Kk x Hx. pose proof (hdr_lt k Kk). assert (tab_base <= tab_hdr k) by (unfold tab_hdr; lia).
    unfold m'. apply str_patch_out; [| left; lia].
    destruct (N.lt_ge_cases x F) as [Lt | Ge]; [left; exact Lt |]. right.
    destruct (N.lt_ge_cases x (F + 4)) as [Lt' | Ge']; [| exact Ge'].
    destruct (proj1 (FH x ltac:(lia))); lia. }
  assert (Cb : forall k, (k < List.length sts)%nat -> cbuf m' k = cbuf m k).
  { intros k Kk. unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (Hd k Kk). lia. }
  assert (W8 : forall k, (k < List.length sts)%nat -> ld m' (tab_hdr k + 8) 4 = ld m (tab_hdr k + 8) 4).
  { intros k Kk. apply ld_ext. intros x Hx. apply (Hd k Kk). lia. }
  assert (Ce : forall k tk, (k < List.length sts)%nat -> cend m' k tk = cend m k tk).
  { intros k tk Kk. unfold cend. rewrite (Cb k Kk), (W8 k Kk). reflexivity. }
  assert (Ag : agree_union (cbuf m j) (cend m j tj) d b L m m').
  { intros x _ Hx1 Hx2. unfold m'. apply str_patch_out; lia. }
  (* every other field keeps its two words *)
  assert (Oth : forall k tk rk i' o', nth_error sts k = Some tk -> nth_error rows k = Some rk ->
    (i' < List.length rk)%nat -> In o' (str_offs tk) -> ~ (k = j /\ i' = i /\ o' = o) ->
    plo m' k tk i' o' = plo m k tk i' o' /\ pln m' k tk i' o' = pln m k tk i' o').
  { intros k tk rk i' o' Ek Erk Hi' Ho' Ne.
    destruct (cM_fld (S j) dn d f m k tk rk i' o' I Ek Erk Hi' Ho') as [G1 G2].
    destruct (cM_cap_free (S j) dn d f m k tk d I Ek Dd (N.le_refl d)) as [_ [_ FRk]].
    assert (Apart : forall x, fld m k tk i' o' <= x < fld m k tk i' o' + 8 -> x < F \/ F + 4 <= x).
    { intros x Hx. destruct (Nat.eq_dec k j) as [-> | Nk].
      - rewrite Ej in Ek. injection Ek as <-.
        assert (Nio : i <> i' \/ o <> o').
        { destruct (Nat.eq_dec i' i) as [-> | Ni]; [| left; congruence].
          destruct (N.eq_dec o' o) as [-> | No]; [exfalso; apply Ne; auto | right; congruence]. }
        destruct (fld_apart m j tj i i' o o' Ho Ho' Nio) as [A | A]; fold F in A; lia.
      - destruct (N.lt_ge_cases x F) as [Lt | Ge]; [left; exact Lt |].
        destruct (N.lt_ge_cases x (F + 4)) as [Lt' | Ge']; [| right; exact Ge'].
        exfalso. destruct (C k j tk tj Nk Ek Ej x ltac:(lia) ltac:(pose proof (cend_ge m j tj); lia)); lia. }
    destruct (pay_same m m' k tk i' o') as [_ [E0 E4]]; [| | split; [exact E0 | exact E4]].
    - intros x Hx. apply (Hd k (kn k tk Ek)). lia.
    - intros x Hx. unfold m'. apply str_patch_out; [exact (Apart x Hx) |].
      destruct (FRk x ltac:(lia) ltac:(lia)); lia. }
  split; [| exact (Cb j Jn)].
  split; [| split; [| split; [| split]]].
  - (* every table's rows *)
    intros k tk rk Ek Erk. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      assert (Mc : N.of_nat (List.length rj) * msize (tab_ty tj) <= msize (tab_ty tj) * Z.to_N (ld m (tab_hdr j + 8) 4)).
      { rewrite N.mul_comm. apply N.mul_le_mono_l. exact CntCap. }
      refine (ctabF_patch tab_base HB m L j tj rj i o (ldN m (tab_hdr j) + N.of_nat i * msize (tab_ty tj)) d n
        (flat_nth' j tj Ej) (V j tj rj Ej Er) Hi Ho eq_refl eq_refl _ _ _ _ _ _ Rd).
      * rewrite <- EF. destruct (proj1 (FH F ltac:(lia))) as [L1 | L1]; [| right; lia].
        destruct (proj1 (FH (F + 3) ltac:(lia))) as [L2 | L2]; [left; lia | lia].
      * right. lia.
      * unfold cend, cbuf in CGj. destruct CGj as [Le | Le]; [right | left]; lia.
      * intros i' o' x Hi' Ho' a' Hx.
        destruct (P j tj rj i' o' Ej Er Hi' Ho') as [A G].
        assert (Hx' : plo m j tj i' o' <= x < plo m j tj i' o' + pln m j tj i' o') by exact Hx.
        rewrite <- EF. split.
        -- destruct (A j tj Ej x (proj1 Hx') (proj2 Hx')); lia.
        -- destruct G as [[G1 G2] | [G _]]; [left; lia |].
           destruct (OPout _ _ G x (proj1 Hx') (proj2 Hx')); lia.
      * apply outs_above. lia.
      * lia.
    + apply (ctabF_union3 (cbuf m j) (cend m j tj) d b tab_base HB m m' L k tk rk
        (tab_ty_yfree tk (flat_nth' k tk Ek)) Ag).
      * intros x Hx. apply (Hd k (kn k tk Ek)). lia.
      * exact (cM_foot_cap (S j) dn d f m k tk rk j tj I Ek Erk Ej (not_eq_sym Ne)).
      * exact (cM_foot_gap (S j) dn d f m k tk rk d I Ek Erk Dd (N.le_refl d)).
      * exact (V k tk rk Ek Erk).
  - intros k tk Ek. pose proof (kn k tk Ek) as Kk. rewrite (W8 k Kk), (Cb k Kk), (Ce k tk Kk).
    destruct (Hk k tk Ek) as [E8 [[Lt [Ge Le]] | Kp]]; split; try exact E8; [left | right; exact Kp].
    split; [exact Lt | split; lia].
  - intros k k' tk tk' Ne Ek Ek'. unfold capd.
    rewrite (Cb k (kn k tk Ek)), (Cb k' (kn k' tk' Ek')), (Ce k tk (kn k tk Ek)), (Ce k' tk' (kn k' tk' Ek')).
    exact (C k k' tk tk' Ne Ek Ek').
  - intros x Lx Hx Gx Cx.
    assert (E : m' x = m x).
    { unfold m'. apply str_patch_out; [| lia].
      destruct (cM_cap (S j) dn d f m j tj I Ej) as [[Ge Le] | [Eb Ee]]; [lia |].
      destruct (Cx j tj Ej) as [X | X]; rewrite <- Eb in X || rewrite <- Ee in X; lia. }
    rewrite E. exact (Fr x Lx Hx Gx Cx).
  - intros k tk rk i' o' Ek Erk Hi' Ho'.
    destruct (P k tk rk i' o' Ek Erk Hi' Ho') as [A G].
    assert (Caps : forall k' tk', nth_error sts k' = Some tk' ->
      outs (cbuf m' k') (cend m' k' tk') (plo m' k tk i' o') (pln m' k tk i' o') <->
      outs (cbuf m k') (cend m k' tk') (plo m' k tk i' o') (pln m' k tk i' o')).
    { intros k' tk' Ek'. rewrite (Cb k' (kn k' tk' Ek')), (Ce k' tk' (kn k' tk' Ek')). reflexivity. }
    destruct (triple_dec k j i' i o' o) as [[-> [-> ->]] | Ne].
    + rewrite Ej in Ek. injection Ek as <-. rewrite Er in Erk. injection Erk as <-.
      assert (Ef : fld m' j tj i o = F) by (unfold fld, F; rewrite (Cb j Jn); reflexivity).
      assert (Ep : plo m' j tj i o = d) by (unfold plo; rewrite Ef; unfold m'; apply str_patch_pointer; exact Rd).
      assert (En : pln m' j tj i o = n).
      { unfold pln. rewrite Ef. unfold n. f_equal. apply ld_ext. intros x Hx. unfold m'. apply str_patch_out.
        - right. lia.
        - destruct (proj2 (FH x ltac:(lia))); lia. }
      split.
      * intros k' tk' Ek'. apply (proj2 (Caps k' tk' Ek')). rewrite Ep, En.
        destruct (cM_cap_free (S j) dn d f m k' tk' d I Ek' Dd (N.le_refl d)) as [_ [_ Fk]].
        pose proof (apart_sym d b (cbuf m k') (cend m k' tk' - cbuf m k') ltac:(lia) Fk) as Ap.
        pose proof (cend_ge m k' tk').
        replace (cbuf m k' + (cend m k' tk' - cbuf m k')) with (cend m k' tk') in Ap by lia.
        eapply outs_sub; [| | exact Ap]; lia.
      * left. rewrite Ep, En. split; lia.
    + destruct (Oth k tk rk i' o' Ek Erk Hi' Ho' Ne) as [E0 E4].
      split.
      * intros k' tk' Ek'. apply (proj2 (Caps k' tk' Ek')). rewrite E0, E4. exact (A k' tk' Ek').
      * rewrite E0, E4. destruct G as [[G1 G2] | [G Nd]]; [left; split; lia | right; split; [exact G |]].
        intros F0 [Dn | Tr]; [exact (Nd F0 Dn) | exact (Ne Tr)].
Qed.

(** ** The copy's code *)

(** [keep_str] with global 1 at 0: every string is copied when it fits. *)
Lemma kstr_lv : forall o p d b' g s k v zs zl zd zf,
  lv s rc_s (V32 zs) -> lv s rc_l (V32 zl) -> lv s rc_d (V32 zd) -> lv s rc_f (V32 zf) ->
  In k [0%nat; rc_p; rc_e; rc_q; rc_g; rc_t; rc_r] -> lv s k v ->
  lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' g s) k v.
Proof.
  intros o p d b' g s k v zs zl zd zf Ks Kl Kd Kf Hk Kv. pose proof rc_nodup as Nd.
  cbn [In] in Hk. unfold keep_str_state.
  destruct Hk as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]; repeat destruct (Z.leb _ _); rlv.
Qed.

Lemma kstr_facts : forall o p d b' s zs zl zf,
  lv s rc_s (V32 zs) -> lv s rc_l (V32 zl) -> lv s rc_d (V32 d) -> lv s rc_f (V32 zf) ->
  s_globals (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) = s_globals s /\
  mem_pages (s_mem (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s)) = mem_pages (s_mem s) /\
  (exists zs' zl', lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_s (V32 zs') /\
     lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_l (V32 zl')) /\
  ((ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4 <= b' - d)%Z ->
     lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_d
       (V32 (d + ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4)) /\
     lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_f (V32 zf) /\
     mem_bytes (s_mem (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s)) =
       str_patch (mem_bytes (s_mem s)) (Z.to_N p + o) (Z.to_N d)
         (Z.to_N (ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4))
         (Z.to_N (ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4))) /\
  ((b' - d < ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4)%Z ->
     lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_d (V32 d) /\
     lv (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s) rc_f (V32 1) /\
     mem_bytes (s_mem (keep_str_state rc_s rc_l rc_d rc_f o p d b' 0 s)) = mem_bytes (s_mem s)).
Proof.
  intros o p d b' s zs zl zf Ks Kl Kd Kf. pose proof rc_nodup as Nd.
  pose proof (ld4_range (mem_bytes (s_mem s)) (Z.to_N p + o)) as Rq.
  unfold keep_str_state. cbv zeta.
  replace (0 <=? ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4)%Z with true by (symmetry; apply Z.leb_le; lia).
  destruct (Z.leb (ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4) (b' - d)) eqn:E.
  - apply Z.leb_le in E. split; [reflexivity |]. split; [reflexivity |].
    split; [do 2 eexists; split; rlv |].
    split; [intros _; split; [rlv |]; split; [rlv | reflexivity] | intros Lt; lia].
  - apply Z.leb_gt in E. split; [reflexivity |]. split; [reflexivity |].
    split; [do 2 eexists; split; rlv |].
    split; [intros Le; lia | intros _; split; [rlv |]; split; [rlv | reflexivity]].
Qed.

(** One string field of the scanned table's row [i]. *)
Lemma str_step : forall j tj rj dn d f s i o zs zl,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> D <= d <= b ->
  lv s rc_s (V32 zs) -> lv s rc_l (V32 zl) -> lv s rc_d (V32 (Z.of_N d)) -> lv s rc_f (V32 f) ->
  cM (S j) dn d f (mem_bytes (s_mem s)) -> (i < List.length rj)%nat -> In o (str_offs tj) ->
  let s' := keep_str_state rc_s rc_l rc_d rc_f o
    (Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj))) (Z.of_N d) (Z.of_N b) 0 s in
  exists d' f', D <= d' <= b /\ lv s' rc_d (V32 (Z.of_N d')) /\ lv s' rc_f (V32 f') /\
    cbuf (mem_bytes (s_mem s')) j = cbuf (mem_bytes (s_mem s)) j /\
    cM (S j) (fun k i' o' => dn k i' o' \/ (k = j /\ i' = i /\ o' = o)) d' f' (mem_bytes (s_mem s')).
Proof.
  intros j tj rj dn d f s i o zs zl Ej Er Db Ks Kl Kd Kf I Hi Ho. cbv zeta.
  set (p := Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj))).
  destruct (kstr_facts o p (Z.of_N d) (Z.of_N b) s zs zl f Ks Kl Kd Kf) as (_ & _ & _ & Fit & NoFit).
  set (s' := keep_str_state rc_s rc_l rc_d rc_f o p (Z.of_N d) (Z.of_N b) 0 s) in *.
  set (m := mem_bytes (s_mem s)) in *.
  assert (EF : Z.to_N p + o = fld m j tj i o) by (unfold p, fld; rewrite N2Z.id; reflexivity).
  rewrite EF in Fit, NoFit.
  pose proof (ld4_range m (fld m j tj i o + 4)) as Rn.
  destruct (Z.le_gt_cases (ld m (fld m j tj i o + 4) 4) (Z.of_N b - Z.of_N d)) as [Le | Gt].
  - destruct (Fit Le) as (Kd' & Kf' & Me).
    destruct (cM_str j tj rj dn d f m i o Ej Er (proj1 Db) I Hi Ho ltac:(lia)) as [I' Cb'].
    exists (d + Z.to_N (ld m (fld m j tj i o + 4) 4)), f.
    split; [lia |].
    split; [replace (Z.of_N (d + Z.to_N (ld m (fld m j tj i o + 4) 4)))
      with (Z.of_N d + ld m (fld m j tj i o + 4) 4)%Z by lia; exact Kd' |].
    split; [exact Kf' |].
    rewrite Me, N2Z.id. split; [exact Cb' | exact I'].
  - destruct (NoFit Gt) as (Kd' & Kf' & Me).
    exists d, 1%Z. split; [exact Db |]. split; [exact Kd' |]. split; [exact Kf' |].
    rewrite Me. split; [reflexivity |]. exact (cM_flag (S j) (S j) dn _ d f m (le_n _) I).
Qed.

(** The string fields [os] of the scanned table's row [i]. *)
Lemma fields_step : forall os j tj rj dn d f s i zs zl,
  nth_error sts j = Some tj -> nth_error rows j = Some rj -> D <= d <= b ->
  (forall o, In o os -> In o (str_offs tj)) ->
  lv s rc_s (V32 zs) -> lv s rc_l (V32 zl) -> lv s rc_d (V32 (Z.of_N d)) -> lv s rc_f (V32 f) ->
  cM (S j) dn d f (mem_bytes (s_mem s)) -> (i < List.length rj)%nat ->
  let s' := keep_fields_state rc_s rc_l rc_d rc_f os
    (Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj))) (Z.of_N b) 0 s in
  exists d' f' zs' zl', D <= d' <= b /\ lv s' rc_s (V32 zs') /\ lv s' rc_l (V32 zl') /\
    lv s' rc_d (V32 (Z.of_N d')) /\ lv s' rc_f (V32 f') /\
    cbuf (mem_bytes (s_mem s')) j = cbuf (mem_bytes (s_mem s)) j /\
    s_globals s' = s_globals s /\ mem_pages (s_mem s') = mem_pages (s_mem s) /\
    (forall k v, In k [0%nat; rc_p; rc_e; rc_q; rc_g; rc_t; rc_r] -> lv s k v -> lv s' k v) /\
    cM (S j) (fun k i' o' => dn k i' o' \/ (k = j /\ i' = i /\ In o' os)) d' f' (mem_bytes (s_mem s')).
Proof.
  induction os as [|o os IH]; intros j tj rj dn d f s i zs zl Ej Er Db Hos Ks Kl Kd Kf I Hi; cbv zeta;
    cbn [keep_fields_state].
  - exists d, f, zs, zl. split; [exact Db |]. do 4 (split; [assumption |]).
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [auto |].
    apply (cM_weaken (S j) dn _ d d f _ (N.le_refl d)); [| exact I].
    intros k tk rk i' o' _ _ _ _ [Dn | (_ & _ & [])]. exact Dn.
  - rewrite (local32_lv _ _ _ Kd).
    set (p := Z.of_N (cbuf (mem_bytes (s_mem s)) j + N.of_nat i * msize (tab_ty tj))).
    destruct (str_step j tj rj dn d f s i o zs zl Ej Er Db Ks Kl Kd Kf I Hi (Hos o (or_introl eq_refl)))
      as (d1 & f1 & Db1 & Kd1 & Kf1 & Cb1 & I1).
    destruct (kstr_facts o p (Z.of_N d) (Z.of_N b) s zs zl f Ks Kl Kd Kf) as (Gl1 & Pg1 & (zs1 & zl1 & Ks1 & Kl1) & _).
    fold p in Kd1, Kf1, Cb1, I1.
    set (s1 := keep_str_state rc_s rc_l rc_d rc_f o p (Z.of_N d) (Z.of_N b) 0 s) in *.
    destruct (IH j tj rj _ d1 f1 s1 i zs1 zl1 Ej Er Db1 (fun o' H => Hos o' (or_intror H)) Ks1 Kl1 Kd1 Kf1 I1 Hi)
      as (d2 & f2 & zs2 & zl2 & Db2 & Ks2 & Kl2 & Kd2 & Kf2 & Cb2 & Gl2 & Pg2 & Lv2 & I2).
    cbv zeta in Ks2, Kl2, Kd2, Kf2, Cb2, Gl2, Pg2, Lv2, I2.
    rewrite Cb1 in Ks2, Kl2, Kd2, Kf2, Cb2, Gl2, Pg2, Lv2, I2. fold p in Ks2, Kl2, Kd2, Kf2, Cb2, Gl2, Pg2, Lv2, I2.
    exists d2, f2, zs2, zl2. split; [exact Db2 |]. do 4 (split; [assumption |]).
    split; [exact Cb2 |]. split; [rewrite Gl2; exact Gl1 |]. split; [rewrite Pg2; exact Pg1 |].
    split; [intros k v Hk Kv; apply Lv2; [exact Hk | exact (kstr_lv o p _ _ 0 s k v zs zl _ f Ks Kl Kd Kf Hk Kv)] |].
    eapply cM_weaken; [apply N.le_refl | | exact I2].
    intros k tk rk i' o' _ _ _ _ [Dn | (Ek & Ei & [Eo | Ho'])].
    + left. left. exact Dn.
    + left. right. split; [exact Ek |]. split; [exact Ei | symmetry; exact Eo].
    + right. split; [exact Ek |]. split; [exact Ei | exact Ho'].
Qed.

Variable (F : nat).
Local Notation run := (exec F M).

(** Between two tables, the state. *)
Definition cI (j : nat) (s : state) : Prop :=
  s_globals s = G0 /\ mem_pages (s_mem s) = pg /\ lv s 0 (V32 (Z.of_N b)) /\
  (exists zp ze zs zl zq, lv s rc_p (V32 zp) /\ lv s rc_e (V32 ze) /\ lv s rc_s (V32 zs) /\
     lv s rc_l (V32 zl) /\ lv s rc_q (V32 zq)) /\
  lv s rc_g (V32 zg) /\ lv s rc_t (V32 zt) /\ lv s rc_r (V32 zr) /\
  exists d f, D <= d <= b /\ lv s rc_d (V32 (Z.of_N d)) /\ lv s rc_f (V32 f) /\
    cM j (fun k _ _ => (k < j)%nat) d f (mem_bytes (s_mem s)).

(** The scan of table [j], at row [i], its row buffer at [c]. *)
Definition rowK (j : nat) (c : N) (i : nat) (s : state) : Prop :=
  s_globals s = G0 /\ mem_pages (s_mem s) = pg /\ lv s 0 (V32 (Z.of_N b)) /\
  lv s rc_g (V32 zg) /\ lv s rc_t (V32 zt) /\ lv s rc_r (V32 zr) /\ (exists zq, lv s rc_q (V32 zq)) /\
  exists d f, D <= d <= b /\ lv s rc_d (V32 (Z.of_N d)) /\ lv s rc_f (V32 f) /\
    cbuf (mem_bytes (s_mem s)) j = c /\
    cM (S j) (fun k i' _ => (k < j)%nat \/ (k = j /\ (i' < i)%nat)) d f (mem_bytes (s_mem s)).

Lemma rowK_setl : forall j c i s k v w, In k [rc_p; rc_e] -> lv s k w -> rowK j c i s -> rowK j c i (setl s k v).
Proof.
  intros j c i s k v w Hk Kw (Gl & Pg & K0 & Kg & Kt & Kr & [zq Kq] & d & f & Db & Kd & Kf & Cb & I).
  pose proof rc_nodup as Nd. cbn [In] in Hk.
  split; [rewrite setl_globals; exact Gl |]. split; [rewrite setl_mem; exact Pg |].
  destruct Hk as [<- | [<- | []]];
    (split; [rlv |]; split; [rlv |]; split; [rlv |]; split; [rlv |]; split; [exists zq; rlv |];
     exists d, f; split; [exact Db |]; split; [rlv |]; split; [rlv |]; rewrite setl_mem; split; [exact Cb | exact I]).
Qed.

(** [keep_tab] on table [j], its low-water word 0: every row's strings. *)
Lemma scan_wp : forall j tj rj s st rest P d f zp ze zs zl zq,
  nth_error sts j = Some tj -> nth_error rows j = Some rj ->
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> lv s 0 (V32 (Z.of_N b)) ->
  lv s rc_g (V32 zg) -> lv s rc_t (V32 zt) -> lv s rc_r (V32 zr) ->
  lv s rc_p (V32 zp) -> lv s rc_e (V32 ze) -> lv s rc_s (V32 zs) -> lv s rc_l (V32 zl) -> lv s rc_q (V32 zq) ->
  D <= d <= b -> lv s rc_d (V32 (Z.of_N d)) -> lv s rc_f (V32 f) ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = 0%Z ->
  cM (S j) (fun k _ _ => (k < j)%nat) d f (mem_bytes (s_mem s)) ->
  (forall s', cI (S j) s' -> wp M run rest s' st P) ->
  wp M run (keep_tab rc_p rc_e rc_s rc_l rc_d rc_f j tj ++ rest) s st P.
Proof.
  intros j tj rj s st rest P d f zp ze zs zl zq Ej Er Gl Pg K0 Kg Kt Kr Kp Ke Ks Kl Kq Db Kd Kf Lw I Done.
  pose proof rc_nodup as Nd.
  set (m := mem_bytes (s_mem s)) in *.
  pose proof (kn j tj Ej) as Jn. pose proof (hdr_lt j Jn) as Jh.
  pose proof I as (V & _).
  destruct (ctabF_hdr_facts _ _ _ _ _ _ _ (V j tj rj Ej Er)) as [Cnt [CntCap [CeL [HbL' [CbCe C32]]]]].
  assert (Ms : L <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  (* the state the scan finishes in *)
  assert (Fin : forall s' d' f', s_globals s' = G0 -> mem_pages (s_mem s') = pg -> lv s' 0 (V32 (Z.of_N b)) ->
     lv s' rc_g (V32 zg) -> lv s' rc_t (V32 zt) -> lv s' rc_r (V32 zr) ->
     (exists zp ze zs zl zq, lv s' rc_p (V32 zp) /\ lv s' rc_e (V32 ze) /\ lv s' rc_s (V32 zs) /\
       lv s' rc_l (V32 zl) /\ lv s' rc_q (V32 zq)) ->
     D <= d' <= b -> lv s' rc_d (V32 (Z.of_N d')) -> lv s' rc_f (V32 f') ->
     cM (S j) (fun k i' _ => (k < j)%nat \/ (k = j /\ (i' < List.length rj)%nat)) d' f' (mem_bytes (s_mem s')) ->
     cI (S j) s').
  { intros s' d' f' Gl' Pg' K0' Kg' Kt' Kr' Ls Db' Kd' Kf' I'.
    split; [exact Gl' |]. split; [exact Pg' |]. split; [exact K0' |]. split; [exact Ls |].
    split; [exact Kg' |]. split; [exact Kt' |]. split; [exact Kr' |].
    exists d', f'. split; [exact Db' |]. split; [exact Kd' |]. split; [exact Kf' |].
    eapply cM_weaken; [apply N.le_refl | | exact I'].
    intros k tk rk i o Ek Erk Hi Ho Lk. destruct (Nat.eq_dec k j) as [-> | Nk]; [right | left; lia].
    rewrite Er in Erk. injection Erk as <-. split; [reflexivity | exact Hi]. }
  assert (Ls : exists zp ze zs zl zq, lv s rc_p (V32 zp) /\ lv s rc_e (V32 ze) /\ lv s rc_s (V32 zs) /\
    lv s rc_l (V32 zl) /\ lv s rc_q (V32 zq)) by (exists zp, ze, zs, zl, zq; auto).
  destruct (str_offs tj) as [|o0 os] eqn:Eos.
  { (* no string column: nothing to do *)
    apply keep_tab_nostr_wp; [exact Eos |]. apply Done.
    apply (Fin s d f Gl Pg K0 Kg Kt Kr Ls Db Kd Kf).
    eapply cM_weaken; [apply N.le_refl | | exact I].
    intros k tk rk i o Ek Erk Hi Ho [Lk | [-> _]]; [exact Lk |]. rewrite Ej in Ek. injection Ek as <-.
    rewrite Eos in Ho. destruct Ho. }
  destruct (Nat.eq_dec (List.length rj) 0) as [E0 | NE0].
  { (* no rows *)
    apply keep_tab_skip_wp.
    - unfold heap_base, tab_hdr, tab_base in *. lia.
    - unfold heap_base, tab_hdr, tab_base in *. lia.
    - fold m. rewrite Cnt, Lw, E0. lia.
    - apply Done. apply (Fin s d f Gl Pg K0 Kg Kt Kr Ls Db Kd Kf).
      eapply cM_weaken; [apply N.le_refl | | exact I].
      intros k tk rk i o Ek Erk Hi Ho [Lk | [-> Li]]; [exact Lk | lia]. }
  set (rs := msize (tab_ty tj)) in *.
  set (c := cbuf m j) in *.
  assert (Mc : N.of_nat (List.length rj) * rs <= rs * Z.to_N (ld m (tab_hdr j + 8) 4)).
  { rewrite N.mul_comm. apply N.mul_le_mono_l. exact CntCap. }
  assert (Rend : c + N.of_nat (List.length rj) * rs <= L) by (unfold cend in CeL; fold c rs in CeL; lia).
  assert (Ep : ld m (tab_hdr j) 4 = Z.of_N c).
  { unfold c, cbuf, ldN. pose proof (ld4_range m (tab_hdr j)). lia. }
  assert (Rs : Z.of_N (msize (YT (map ty_gty tj))) = Z.of_N rs) by reflexivity.
  apply (keep_tab_wp M rc_p rc_e rc_s rc_l rc_d rc_f j tj (Z.of_N c) 0 (List.length rj) zp ze (Z.of_N b) 0%Z
    (rowK j c) F s st rest P keep_nodup).
  - rewrite Eos. discriminate.
  - lia.
  - split; [exact K0 |]. split; [exact Kp |]. split; [exact Ke |]. split; [rewrite Gl; exact HG1 |].
    exists (Z.of_N d), zs, zl, f. split; [lia |]. auto.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - unfold heap_base, tab_hdr, tab_base in *. lia.
  - exact Ep.
  - exact Cnt.
  - exact Lw.
  - rewrite Rs. pose proof (Hsz j tj Ej). lia.
  - rewrite Rs. lia.
  - lia.
  - lia.
  - intros i s' (Gl' & Pg' & _). unfold mem_size. rewrite Pg'. rewrite Rs.
    replace (Z.of_N c + Z.of_nat (List.length rj) * Z.of_N rs)%Z with (Z.of_N (c + N.of_nat (List.length rj) * rs)) by lia.
    rewrite N2Z.id. lia.
  - intros i s' Ii (Gl' & Pg' & K0' & Kg' & Kt' & Kr' & [zq' Kq'] & d' & f' & Db' & Kd' & Kf' & Cb' & I') Ctl.
    destruct Ctl as (_ & Kp' & Ke' & _ & dz & zs' & zl' & zf' & _ & Kdz & Ks' & Kl' & Kfz).
    rewrite Rs.
    assert (Ep' : (Z.of_N c + Z.of_nat i * Z.of_N rs)%Z =
      Z.of_N (cbuf (mem_bytes (s_mem s')) j + N.of_nat i * msize (tab_ty tj))).
    { rewrite Cb'. fold rs. lia. }
    destruct (fields_step (str_offs tj) j tj rj _ d' f' s' i zs' zl' Ej Er Db' (fun o H => H) Ks' Kl' Kd' Kf' I'
      ltac:(lia)) as (d2 & f2 & zs2 & zl2 & Db2 & Ks2 & Kl2 & Kd2 & Kf2 & Cb2 & Gl2 & Pg2 & Lv2 & I2).
    cbv zeta in Ks2, Kl2, Kd2, Kf2, Cb2, Gl2, Pg2, Lv2, I2.
    rewrite <- Ep' in Ks2, Kl2, Kd2, Kf2, Cb2, Gl2, Pg2, Lv2, I2.
    unfold keep_row_state.
    set (s2 := keep_fields_state rc_s rc_l rc_d rc_f (str_offs tj) (Z.of_N c + Z.of_nat i * Z.of_N rs)%Z
      (Z.of_N b) 0 s') in *.
    assert (Kp2 : lv s2 rc_p (V32 (Z.of_N c + Z.of_nat i * Z.of_N rs))) by (apply Lv2; [cbn; tauto | exact Kp']).
    split; [rewrite setl_globals, Gl2; exact Gl' |]. split; [rewrite setl_mem, Pg2; exact Pg' |].
    split; [apply Lv2 in K0'; [rlv | cbn; tauto] |].
    split; [apply Lv2 in Kg'; [rlv | cbn; tauto] |].
    split; [apply Lv2 in Kt'; [rlv | cbn; tauto] |].
    split; [apply Lv2 in Kr'; [rlv | cbn; tauto] |].
    split; [exists zq'; apply Lv2 in Kq'; [rlv | cbn; tauto] |].
    exists d2, f2. split; [exact Db2 |]. split; [rlv |]. split; [rlv |].
    rewrite setl_mem. split; [rewrite Cb2; exact Cb' |].
    eapply cM_weaken; [apply N.le_refl | | exact I2].
    intros k tk rk i' o' Ek Erk Hi' Ho' [Lk | [-> Li]]; [left; left; exact Lk |].
    destruct (Nat.lt_ge_cases i' i) as [Lt | Ge]; [left; right; split; [reflexivity | exact Lt] |].
    right. rewrite Ej in Ek. injection Ek as <-. split; [reflexivity |]. split; [lia | exact Ho'].
  - unfold keep_tab_init. rewrite Rs.
    eapply rowK_setl; [cbn; tauto | rlv |].
    eapply rowK_setl; [cbn; tauto | rlv |].
    eapply rowK_setl; [cbn; tauto | exact Kp |].
    split; [exact Gl |]. split; [exact Pg |]. split; [exact K0 |]. split; [exact Kg |].
    split; [exact Kt |]. split; [exact Kr |]. split; [exists zq; exact Kq |].
    exists d, f. split; [exact Db |]. split; [exact Kd |]. split; [exact Kf |]. split; [reflexivity |].
    eapply cM_weaken; [apply N.le_refl | | exact I].
    intros k tk rk i o _ _ _ _ [Lk | [_ Li]]; [exact Lk | lia].
  - intros s' (Gl' & Pg' & K0' & Kg' & Kt' & Kr' & [zq' Kq'] & d' & f' & Db' & Kd' & Kf' & Cb' & I') Ctl.
    destruct Ctl as (_ & Kp' & Ke' & _ & dz & zs' & zl' & zf' & _ & Kdz & Ks' & Kl' & Kfz).
    apply Done. apply (Fin s' d' f' Gl' Pg' K0' Kg' Kt' Kr'); [| exact Db' | exact Kd' | exact Kf' | exact I'].
    eexists _, _, _, _, _. split; [exact Kp' |]. split; [exact Ke' |]. split; [exact Ks' |].
    split; [exact Kl' | exact Kq'].
Qed.

(** One table of [copy_all]: its low-water word to 0, [move_tab] in both
    cases, then [keep_tab]. *)
Lemma copy_table_wp : forall j tj rest s st P,
  nth_error sts j = Some tj -> cI j s ->
  (forall s', cI (S j) s' -> wp M run rest s' st P) ->
  wp M run
    ([IConst I32 (Z.of_N (tab_hdr j)); IConst I32 0; IStore I32 None 12] ++
     move_tab rc_p rc_q rc_d rc_f j tj ++ keep_tab rc_p rc_e rc_s rc_l rc_d rc_f j tj ++ rest) s st P.
Proof.
  intros j tj rest s st P Ej I Done.
  pose proof rc_nodup as Nd.
  pose proof (kn j tj Ej) as Jn.
  destruct (rows_nth j tj Ej) as [rj Er].
  destruct I as (Gl & Pg & K0 & (zp & ze & zs & zl & zq & Kp & Ke & Ks & Kl & Kq) & Kg & Kt & Kr &
    d & f & Db & Kd & Kf & I).
  set (m := mem_bytes (s_mem s)) in *.
  assert (Ms : L <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  pose proof (hdr_lt j Jn) as Jh.
  (* the low-water word *)
  cbn [app]. apply wp_cons. cbn [step exec_basic mkval].
  rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; lia).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  apply wp_store32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
  fold m.
  set (m1 := write_bytes m (tab_hdr j + 12) (le_bytes 4 0%Z)).
  set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
  pose proof (cM_low j _ d f m j Jn (proj1 Db) I) as I1. fold m1 in I1.
  pose proof I1 as (V1 & _).
  assert (Lw1 : ld m1 (tab_hdr j + 12) 4 = 0%Z) by (apply ld_write4; lia).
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
    { unfold s2, move_tab_state. repeat destruct (Z.leb _ _); cbn [andb negb]; rlv. }
    cbv zeta in Mem, Cur. fold s2 in Mem, Cur, Flg.
    assert (Em1 : mem_bytes (s_mem s1) = m1) by reflexivity.
    rewrite Em1 in Mem, Cur, Flg.
    assert (Gl2 : s_globals s2 = G0) by (unfold s2; rewrite move_tab_globals; exact Gl).
    assert (Pg2 : mem_pages (s_mem s2) = pg) by (unfold s2; rewrite move_tab_pages; exact Pg).
    assert (Lv2 : forall k v, In k [0%nat; rc_e; rc_s; rc_l; rc_g; rc_t; rc_r] -> lv s k v -> lv s2 k v).
    { intros k v Hin Lk. unfold s2, move_tab_state. cbn [In] in Hin.
      destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]; repeat destruct (Z.leb _ _); rlv. }
    assert (Lv2' : forall k, In k [rc_p; rc_q] -> exists z, lv s2 k (V32 z)).
    { intros k Hin. unfold s2, move_tab_state. cbn [In] in Hin.
      destruct Hin as [<- | [<- | []]]; repeat destruct (Z.leb _ _); eexists; rlv. }
    destruct (Lv2' rc_p ltac:(cbn; tauto)) as [zp2 Kp2]. destruct (Lv2' rc_q ltac:(cbn; tauto)) as [zq2 Kq2].
    assert (K02 : lv s2 0 (V32 (Z.of_N b))) by (apply Lv2; [cbn; tauto | exact K0]).
    assert (Ke2 : lv s2 rc_e (V32 ze)) by (apply Lv2; [cbn; tauto | exact Ke]).
    assert (Ks2 : lv s2 rc_s (V32 zs)) by (apply Lv2; [cbn; tauto | exact Ks]).
    assert (Kl2 : lv s2 rc_l (V32 zl)) by (apply Lv2; [cbn; tauto | exact Kl]).
    assert (Kg2 : lv s2 rc_g (V32 zg)) by (apply Lv2; [cbn; tauto | exact Kg]).
    assert (Kt2 : lv s2 rc_t (V32 zt)) by (apply Lv2; [cbn; tauto | exact Kt]).
    assert (Kr2 : lv s2 rc_r (V32 zr)) by (apply Lv2; [cbn; tauto | exact Kr]).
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
    destruct (Z.leb (Z.of_N (rs * cap)) (Z.of_N b - Z.of_N d)) eqn:Fit; cbn [negb] in Mem, Cur, Flg.
    + (* moved to the cursor *)
      apply Z.leb_le in Fit.
      assert (Em : mem_bytes (s_mem s2) = moved_bytes m1 j d (cbuf m1 j) (rs * N.of_nat (List.length rj))).
      { rewrite Mem. rewrite !N2Z.id. f_equal. rewrite Cnt.
        change (YT (map ty_gty tj)) with (tab_ty tj). fold rs.
        apply N2Z.inj. rewrite Z2N.id by lia. rewrite N2Z.inj_mul, nat_N_Z. lia. }
      destruct (cM_move j tj rj _ d f m1 Ej Er (proj1 Db) I1 ltac:(fold rs cap; lia)) as [I2 Lw2].
      fold rs cap in I2, Lw2. rewrite <- Em in I2, Lw2.
      apply (scan_wp j tj rj s2 st rest P (d + rs * cap) f zp2 ze zs zl zq2 Ej Er Gl2 Pg2 K02 Kg2 Kt2 Kr2
        Kp2 Ke2 Ks2 Kl2 Kq2 ltac:(lia) ltac:(rewrite N2Z.inj_add; exact Cur) Flg Lw2 I2 Done).
    + (* no room: the flag, and the table stays *)
      assert (Em : mem_bytes (s_mem s2) = m1) by exact Mem.
      apply (scan_wp j tj rj s2 st rest P d 1%Z zp2 ze zs zl zq2 Ej Er Gl2 Pg2 K02 Kg2 Kt2 Kr2
        Kp2 Ke2 Ks2 Kl2 Kq2 Db Cur Flg); [rewrite Em; exact Lw1 | | exact Done].
      rewrite Em. exact (cM_flag j (S j) _ _ d f m1 (le_S _ _ (le_n _)) I1).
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
    destruct I as (Gl & Pg & K0 & Ks & Kg & Kt & Kr & d & f & Db & Kd & Kf & V & Hk & C & Fr & Py).
    split; [exact Gl |]. split; [exact Pg |]. split; [exact K0 |]. split; [exact Ks |].
    split; [exact Kg |]. split; [exact Kt |]. split; [exact Kr |].
    exists d, f. split; [exact Db |]. split; [exact Kd |]. split; [exact Kf |].
    split; [exact V |]. split; [| split; [exact C | split; [exact Fr |]]].
    + intros k tk Ek. pose proof (kn k tk Ek) as Kn.
      destruct (Hk k tk Ek) as [E8 [[Lt Mk] | [Kk F0]]]; split; try exact E8.
      * left. split; [exact Kn | exact Mk].
      * right. split; [exact Kk |]. intros Z0. specialize (F0 Z0). lia.
    + intros k tk rk i o Ek Er Hi Ho. destruct (Py k tk rk i o Ek Er Hi Ho) as [A G]. split; [exact A |].
      destruct G as [G | [G Nd]]; [left; exact G | right; split; [exact G |]].
      intros F0 Lk. exact (Nd F0 ltac:(lia)).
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
Timeout 300 Print Assumptions cM_str.
Timeout 300 Print Assumptions ctabF_flat.
