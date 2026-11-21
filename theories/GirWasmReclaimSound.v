(** * The in-module reclaim keeps the carried tables

    [reclaim_sound]: in any module whose function [k] is
    [GirWasmReclaim.reclaim_func T sts], on carried schemas of flat
    columns (integers, booleans, strings, units), a normal return of [k]
    on an instance whose tables satisfy the invariant every step starts
    from ([GirWasmCarriedStep.carried_ready]) leaves the same tables (the
    same rows, table for table) satisfying it again, with both globals at
    the carried region's new top and one i32 result (the function returns
    that top, or 0 when copy 2 did not run; the host reads 0 as "dump and
    load instead", and the theorem holds whatever it returns). [T] is the
    static data's end: above the headers, with every data segment below
    it (what [compile_carried] gives the globals' initial value).

    The function runs [GirWasmReclaimRun.copy_all] twice: first from the
    old carried top up to the arena top (every capacity and every string
    lies below the old top), then, when that copy moved every table and
    every string and its size fits, from [T] up to the old top (copy 1 put
    everything above it). The last copy's cursor (or copy 1's, when copy 2
    did not run or did not finish) becomes the new top. *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot GirWasmFrag
  GirWasmSim GirWasmLoop GirWasmArith GirWasmCarried GirWasmCarriedLayout GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedKeep GirWasmCarriedRowPatch GirWasmCarriedKeepTrack
  GirWasmCarriedStep GirWasmTickOut GirWasmReclaim GirWasmReclaimFuncs GirWasmReclaimRun.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The invariant from the copies' facts *)

Section Ready.
Variables (M : wmodule) (sts : list (list ty)) (rows : list (list gv)).
Local Notation HB := (heap_base (List.length sts)).
Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis Hlen : List.length rows = List.length sts.

Lemma flat_nth'' : forall k tk, nth_error sts k = Some tk -> forallb flat_col tk = true.
Proof. intros k tk Ek. rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In. exact Ek. Qed.

Lemma kn' : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat.
Proof. intros k tk Ek. apply nth_error_Some. congruence. Qed.

Theorem ready_of : forall mm t tail lim,
  HB <= t -> t <= mem_size mm -> t < 2 ^ 32 -> mem_pages mm <= max_pages ->
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF tab_base HB (mem_bytes mm) lim k tk rk) ->
  (forall k tk, nth_error sts k = Some tk -> cend (mem_bytes mm) k tk <= t) ->
  (forall k tk, nth_error sts k = Some tk ->
     outs tab_base HB (cbuf (mem_bytes mm) k) (cend (mem_bytes mm) k tk - cbuf (mem_bytes mm) k)) ->
  (forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
     capd (mem_bytes mm) k k' tk tk') ->
  (forall k tk rk i o, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     (i < List.length rk)%nat -> In o (str_offs tk) ->
     plo (mem_bytes mm) k tk i o + pln (mem_bytes mm) k tk i o <= t /\
     forall k' tk', nth_error sts k' = Some tk' ->
       outs (cbuf (mem_bytes mm) k') (cend (mem_bytes mm) k' tk')
         (plo (mem_bytes mm) k tk i o) (pln (mem_bytes mm) k tk i o)) ->
  caps_apart M sts (mem_bytes mm) ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes mm) t) (wm_data M) ->
  carried_ready M sts rows (V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail) mm.
Proof.
  intros mm t tail lim Ht Hm H32 Hpg V Ce CH CD PY CA Dat.
  set (m := mem_bytes mm) in *.
  assert (Vt : forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
    ctabF tab_base HB m t k tk rk).
  { intros k tk rk Ek Er. apply (ctabF_lim tab_base HB m lim t k tk rk (flat_nth'' k tk Ek) (V k tk rk Ek Er)).
    - pose proof (kn' k tk Ek). unfold heap_base, tab_hdr, tab_base in *. lia.
    - exact (Ce k tk Ek).
    - intros i o Hi Ho. exact (proj1 (PY k tk rk i o Ek Er Hi Ho)). }
  split; [split |].
  - (* cinv *)
    exists t, t, tail. split; [reflexivity |].
    split; [exists (V32 (Z.of_N t) :: tail); split; [reflexivity |]; repeat split; try lia |].
    { assert (16 <= HB) by (unfold heap_base, tab_hdr, tab_base; lia). lia. }
    split; [lia |]. split; [exact Dat |]. split; [exact Hlen |].
    intros k tk rk Ek Er. exact (ctabF_ctab _ _ _ _ _ _ _ (Vt k tk rk Ek Er)).
  - exists t. split; [reflexivity |].
    split; [exact Vt |]. split; [exact CH |]. split.
    + intros i j ti tj Ei Ej Ne. exact (CD i j ti tj Ne Ei Ej).
    + intros i j ti tj l Ei Ej El Ne.
      apply (ctabF_flat tj (cbuf m i) (cend m i ti) tab_base HB m t j l (flat_nth'' j tj Ej) (Vt j tj l Ej El)).
      * exact (CD i j ti tj Ne Ei Ej).
      * intros i' o Hi Ho. exact (proj2 (PY j tj l i' o Ej El Hi Ho) i ti Ei).
  - split; [| exact CA].
    intros k tk rk Ek Er i o x Hi Ho. cbv zeta. intros Hx W.
    destruct (PY k tk rk i o Ek Er Hi Ho) as [_ A].
    destruct (ctabF_pay tab_base HB m t k tk rk i o (Vt k tk rk Ek Er) Hi Ho) as [OH _].
    assert (Hx' : plo m k tk i o <= x < plo m k tk i o + pln m k tk i o).
    { unfold plo, pln, fld, cbuf. rewrite (N.mul_comm (N.of_nat i)). exact Hx. }
    unfold ins_write in W. destruct W as [W | W].
    + pose proof (kn' k tk Ek). destruct (OH x (proj1 Hx') (proj2 Hx')); unfold heap_base, tab_hdr, tab_base in *; lia.
    + fold m in W. destruct (A k tk Ek x (proj1 Hx') (proj2 Hx')); unfold cend, cbuf in *; lia.
Qed.

End Ready.

(** ** The facts a copy needs, and what it leaves *)

Section Finish.
Variables (M : wmodule) (sts : list (list ty)) (rows : list (list gv)) (T : N).
Local Notation HB := (heap_base (List.length sts)).
Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis HT : HB <= T.
Hypothesis DataT : Forall (fun d => HB <= d_offset d /\ d_offset d + N.of_nat (List.length (d_bytes d)) <= T)
  (wm_data M).

Lemma ready_facts : forall hp G tail mm,
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm ->
  HB <= G /\ G <= hp /\ hp <= mem_size mm /\ hp < 2 ^ 32 /\ mem_pages mm <= max_pages /\
  List.length rows = List.length sts /\
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ctabF tab_base HB (mem_bytes mm) G k tk rk) /\
  (forall k tk, nth_error sts k = Some tk -> cend (mem_bytes mm) k tk <= G) /\
  (forall k tk, nth_error sts k = Some tk ->
     outs tab_base HB (cbuf (mem_bytes mm) k) (cend (mem_bytes mm) k tk - cbuf (mem_bytes mm) k)) /\
  (forall k k' tk tk', k <> k' -> nth_error sts k = Some tk -> nth_error sts k' = Some tk' ->
     capd (mem_bytes mm) k k' tk tk') /\
  caps_apart M sts (mem_bytes mm) /\
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes mm) G) (wm_data M) /\
  (forall i j ti tj l, nth_error sts i = Some ti -> nth_error sts j = Some tj ->
     nth_error rows j = Some l -> i <> j ->
     ctabF (cbuf (mem_bytes mm) i) (cend (mem_bytes mm) i ti) (mem_bytes mm) G j tj l) /\
  (forall j tys rs, nth_error sts j = Some tys -> nth_error rows j = Some rs ->
     ins_payloads_out (mem_bytes mm) j tys (List.length rs)).
Proof.
  intros hp G tail mm [[Ci [lim [El Own]]] [Ins CA]].
  destruct Ci as (hp0 & g10 & g' & E & A & [Lb Lg] & Dat & Lr & Tab).
  injection E as E0 E1 E2. apply N2Z.inj in E0, E1. subst hp0 g10 g'.
  cbn in El. injection El as El. apply N2Z.inj in El. subst lim.
  destruct Own as (Cf & CH & CD & Cross).
  destruct A as (g0 & Eg & Hm & H8 & H32 & Hpg).
  split; [exact Lb |]. split; [exact Lg |]. split; [exact Hm |]. split; [exact H32 |]. split; [exact Hpg |].
  split; [exact Lr |]. split; [exact Cf |].
  split.
  { intros k tk Ek. destruct (nth_error rows k) as [rk|] eqn:Er.
    - exact (ctab_buffer_bound _ _ _ _ _ (Tab k tk rk Ek Er)).
    - apply nth_error_None in Er. assert (K : (k < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  split; [exact CH |]. split; [intros k k' tk tk' Ne Ek Ek'; exact (CD k k' tk tk' Ek Ek' Ne) |].
  split; [exact CA |]. split; [exact Dat |]. split; [exact Cross | exact Ins].
Qed.

(** The payload facts of a ready instance, for copy 1 (from the old top
    [G]): every payload lies below [G], apart from every capacity. *)
Lemma pays_ready : forall hp G tail mm,
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm ->
  pays sts rows G (fun p n => p + n <= G) (fun k _ _ => (k < 0)%nat) G 0 (mem_bytes mm).
Proof.
  intros hp G tail mm R k tk rk i o Ek Er Hi Ho.
  destruct (ready_facts hp G tail mm R) as (_ & _ & _ & _ & _ & _ & V0 & _ & _ & _ & _ & _ & Cross & Ins).
  set (m := mem_bytes mm) in *.
  destruct (ctabF_pay tab_base HB m G k tk rk i o (V0 k tk rk Ek Er) Hi Ho) as [_ [Le _]].
  split; [| right; split; [exact Le | intros _ Lt; lia]].
  intros k' tk' Ek'. destruct (Nat.eq_dec k' k) as [-> | Ne].
  - rewrite Ek in Ek'. injection Ek' as <-.
    intros x Lo Hx. pose proof (Ins k tk rk Ek Er i o x Hi Ho) as Nw. cbv zeta in Nw.
    rewrite (N.mul_comm (msize (tab_ty tk)) (N.of_nat i)) in Nw.
    assert (Hx' : ldN m (ldN m (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o) <= x <
      ldN m (ldN m (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o) +
      Z.to_N (ld m (ldN m (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o + 4) 4)) by exact (conj Lo Hx).
    specialize (Nw Hx'). unfold ins_write in Nw. unfold cend, cbuf.
    destruct (N.lt_ge_cases x (ldN m (tab_hdr k))) as [L1 | L1]; [left; exact L1 |].
    destruct (N.lt_ge_cases x (ldN m (tab_hdr k) + msize (tab_ty tk) * Z.to_N (ld m (tab_hdr k + 8) 4))) as [L2 | L2];
      [exfalso; apply Nw; right; lia | right; exact L2].
  - exact (proj1 (ctabF_pay _ _ m G k tk rk i o (Cross k' k tk' tk rk Ek' Ek Er Ne) Hi Ho)).
Qed.

(** The data segments' bytes, kept by a memory that keeps each of them. *)
Lemma data_kept : forall m m' lim0 lim',
  Forall (fun d => forall x, d_offset d <= x < d_offset d + N.of_nat (List.length (d_bytes d)) -> m' x = m x)
    (wm_data M) ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) m lim0) (wm_data M) ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= lim') (wm_data M) ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) m' lim') (wm_data M).
Proof.
  intros m m' lim0 lim' Fr Dat Up.
  rewrite Forall_forall in Fr, Dat, Up |- *. intros d Hd.
  destruct (Dat d Hd) as [_ R]. split; [exact (Up d Hd) |].
  transitivity (read_bytes m (d_offset d) (List.length (d_bytes d))); [| exact R].
  apply read_bytes_ext. intros x Hx. apply (Fr d Hd). lia.
Qed.

Lemma data_below : forall m lim, Forall (fun d => data_ok (d_offset d) (d_bytes d) m lim) (wm_data M) ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= lim) (wm_data M).
Proof. intros m lim H. eapply Forall_impl; [| exact H]. intros d [B _]. exact B. Qed.

Lemma data_T : Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= T) (wm_data M).
Proof. eapply Forall_impl; [| exact DataT]. intros d [_ B]. exact B. Qed.

Lemma caps_above : forall m lim, Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= lim) (wm_data M) ->
  (forall k tk, nth_error sts k = Some tk -> lim <= cbuf m k) -> caps_apart M sts m.
Proof.
  intros m lim B C k tk d Ek Hd. rewrite Forall_forall in B. specialize (B d Hd). specialize (C k tk Ek).
  apply (outs_below _ _ _ _ (cbuf m k)); [unfold inb; lia | lia].
Qed.

(** A data segment's bytes, kept by a copy whose frame they lie in. *)
Lemma data_frame : forall m m' D b L,
  (forall x, x < L -> (x < tab_base \/ HB <= x) -> (x < D \/ b <= x) ->
     (forall k tk, nth_error sts k = Some tk -> x < cbuf m k \/ cend m k tk <= x) -> m' x = m x) ->
  caps_apart M sts m ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= D) (wm_data M) -> D <= L ->
  Forall (fun d => forall x, d_offset d <= x < d_offset d + N.of_nat (List.length (d_bytes d)) -> m' x = m x)
    (wm_data M).
Proof.
  intros m m' D b L Fr CA B DL. rewrite Forall_forall in B, DataT |- *. intros d Hd x Hx.
  destruct (DataT d Hd) as [Off _]. specialize (B d Hd).
  apply Fr; [lia | right; lia | left; lia |].
  intros k tk Ek. destruct (CA k tk d Ek Hd x ltac:(lia) ltac:(lia)); [left | right]; lia.
Qed.

Local Notation dnall := (fun k (_ : nat) (_ : N) => (k < List.length sts)%nat).

(** Copy 1 alone: the region from the old top to its cursor holds what moved. *)
Lemma finish1 : forall hp G tail mm d1 f1 mm2,
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm ->
  cM sts rows (mem_bytes mm) G hp hp (fun p n => p + n <= G) (List.length sts) dnall d1 f1 (mem_bytes mm2) ->
  G <= d1 <= hp -> mem_pages mm2 = mem_pages mm ->
  carried_ready M sts rows (V32 (Z.of_N d1) :: V32 (Z.of_N d1) :: tail) mm2.
Proof.
  intros hp G tail mm d1 f1 mm2 R I Dd Pg.
  destruct (ready_facts hp G tail mm R) as (Lb & Lg & Hm & H32 & Hpg & Lr & V0 & Ce0 & CH0 & CD0 & CA0 & Dat0 & _).
  pose proof I as (V & Hk & C & Fr & Py).
  set (m := mem_bytes mm) in *. set (m2 := mem_bytes mm2) in *.
  assert (Ms : mem_size mm2 = mem_size mm) by (unfold mem_size; rewrite Pg; reflexivity).
  apply (ready_of M sts rows Flat Lr mm2 d1 tail hp); [lia | rewrite Ms; lia | lia | rewrite Pg; exact Hpg | exact V | | | exact C | | |];
    fold m2.
  - intros k tk Ek. destruct (cM_cap _ _ _ _ _ _ _ _ _ _ _ _ k tk I Ek) as [[_ Le] | [_ Ee]]; [exact Le |].
    rewrite Ee. pose proof (Ce0 k tk Ek). lia.
  - intros k tk Ek. destruct (cM_cap _ _ _ _ _ _ _ _ _ _ _ _ k tk I Ek) as [[Ge _] | [Eb Ee]].
    + apply outs_above. lia.
    + rewrite Eb, Ee. exact (CH0 k tk Ek).
  - intros k tk rk i o Ek Er Hi Ho. destruct (Py k tk rk i o Ek Er Hi Ho) as [A [[_ G2] | [G2 _]]];
      (split; [lia | exact A]).
  - intros k tk d Ek Hd. destruct (cM_cap _ _ _ _ _ _ _ _ _ _ _ _ k tk I Ek) as [[Ge _] | [Eb Ee]].
    + pose proof (data_below m G Dat0) as B. rewrite Forall_forall in B. specialize (B d Hd).
      apply (outs_below _ _ _ _ (cbuf m2 k)); [unfold inb; lia | lia].
    + rewrite Eb, Ee. exact (CA0 k tk d Ek Hd).
  - apply (data_kept m m2 G d1); [| exact Dat0 |].
    + exact (data_frame m m2 G hp hp Fr CA0 (data_below m G Dat0) Lg).
    + eapply Forall_impl; [| exact (data_below m G Dat0)]. intros d B. cbv beta in *. lia.
Qed.

(** Copy 1 moved everything, then copy 2: the region from [T] to copy 2's
    cursor holds what copy 2 moved; what it did not move is still where
    copy 1 put it. *)
Lemma finish2 : forall hp G tail mm d1 f1 mm2 d2 f2 mm3,
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm ->
  cM sts rows (mem_bytes mm) G hp hp (fun p n => p + n <= G) (List.length sts) dnall d1 f1 (mem_bytes mm2) ->
  Z.eqb (wrap I32 f1) 0 = true -> G <= d1 <= hp ->
  T <= G -> T <= d2 <= G ->
  cM sts rows (mem_bytes mm2) T G d1 (fun p n => G <= p /\ p + n <= d1) (List.length sts) dnall d2 f2
    (mem_bytes mm3) ->
  mem_pages mm3 = mem_pages mm ->
  let t := if Z.eqb (wrap I32 f2) 0 then d2 else d1 in
  carried_ready M sts rows (V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail) mm3.
Proof.
  intros hp G tail mm d1 f1 mm2 d2 f2 mm3 R I1 F1 D1 TG D2 I2 Pg t.
  destruct (ready_facts hp G tail mm R) as (Lb & Lg & Hm & H32 & Hpg & Lr & V0 & Ce0 & CH0 & CD0 & CA0 & Dat0 & _).
  pose proof I1 as (_ & Hk1 & _ & Fr1 & _).
  pose proof I2 as (V & Hk & C & Fr & Py).
  set (m := mem_bytes mm) in *. set (m2 := mem_bytes mm2) in *. set (m3 := mem_bytes mm3) in *.
  (* after copy 1, every table lies in [G, d1) *)
  assert (Mv1 : forall k tk, nth_error sts k = Some tk -> G <= cbuf m2 k /\ cend m2 k tk <= d1).
  { intros k tk Ek. destruct (Hk1 k tk Ek) as [_ [[_ Mk] | [_ Z0]]]; [exact Mk |].
    specialize (Z0 F1). pose proof (kn' sts k tk Ek). lia. }
  assert (Pos : forall k tk, nth_error sts k = Some tk ->
    T <= cbuf m3 k /\ cend m3 k tk <= (if Z.eqb (wrap I32 f2) 0 then d2 else d1)).
  { intros k tk Ek. destruct (Hk k tk Ek) as [E8 [[_ [Ge Le]] | [Kk Z0]]].
    - split; [exact Ge |]. destruct (Z.eqb (wrap I32 f2) 0); lia.
    - destruct (Mv1 k tk Ek) as [Ge Le].
      assert (Ee : cend m3 k tk = cend m2 k tk) by (unfold cend; rewrite Kk, E8; reflexivity).
      rewrite Kk, Ee.
      destruct (Z.eqb (wrap I32 f2) 0) eqn:E2; [| split; lia].
      specialize (Z0 eq_refl). pose proof (kn' sts k tk Ek). lia. }
  assert (Tt : T <= t /\ t <= hp) by (unfold t; destruct (Z.eqb (wrap I32 f2) 0); lia).
  assert (Ms : mem_size mm3 = mem_size mm) by (unfold mem_size; rewrite Pg; reflexivity).
  apply (ready_of M sts rows Flat Lr mm3 t tail d1); [lia | rewrite Ms; lia | lia | rewrite Pg; exact Hpg | exact V | | | exact C | | |];
    fold m3.
  - intros k tk Ek. exact (proj2 (Pos k tk Ek)).
  - intros k tk Ek. apply outs_above. pose proof (proj1 (Pos k tk Ek)). lia.
  - intros k tk rk i o Ek Er Hi Ho. destruct (Py k tk rk i o Ek Er Hi Ho) as [A G2]. split; [| exact A].
    unfold t. destruct (Z.eqb (wrap I32 f2) 0) eqn:E2.
    + destruct G2 as [[_ G2] | [_ Nd]]; [exact G2 |]. exfalso. exact (Nd eq_refl (kn' sts k tk Ek)).
    + destruct G2 as [[_ G2] | [[_ G2] _]]; lia.
  - apply (caps_above m3 T data_T). intros k tk Ek. exact (proj1 (Pos k tk Ek)).
  - apply (data_kept m m3 G t); [| exact Dat0 |].
    + pose proof (data_frame m m2 G hp hp Fr1 CA0 (data_below m G Dat0) Lg) as K1.
      assert (CA2 : caps_apart M sts m2) by (apply (caps_above m2 G (data_below m G Dat0)); intros k tk Ek; exact (proj1 (Mv1 k tk Ek))).
      pose proof (data_frame m2 m3 T G d1 Fr CA2 data_T ltac:(lia)) as K2.
      rewrite Forall_forall in K1, K2 |- *. intros d Hd x Hx. rewrite (K2 d Hd x Hx). exact (K1 d Hd x Hx).
    + eapply Forall_impl; [| exact data_T]. intros d B. cbv beta in *. lia.
Qed.

End Finish.
(** ** The function's body *)

Lemma lv_with_globals : forall s g k v, lv s k v -> lv (with_globals s g) k v.
Proof. intros. exact H. Qed.

Ltac rlvs :=
  match goal with
  | |- lv (with_globals ?s ?g) ?k ?v => apply lv_with_globals; rlvs
  | |- lv (with_mem ?s ?m) ?k ?v => change (lv s k v); rlvs
  | |- lv (setl ?s ?k ?v) ?k _ => eapply lv_setl_same; rlvs
  | |- lv (setl ?s ?k ?v) ?i _ => eapply lv_setl_other; [rlvs | dk | rlvs]
  | |- lv _ _ _ => eassumption
  end.
Ltac rget v := apply wp_lget' with (w := v); [rlvs |].

Section Body.
Variables (M : wmodule) (sts : list (list ty)) (rows : list (list gv)) (T : N) (F : nat).
Local Notation HB := (heap_base (List.length sts)).
Local Notation run := (exec F M).
Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis Sizes : forallb row_size_ok sts = true.
Hypothesis HT : HB <= T.
Hypothesis HT32 : T < 2 ^ 32.
Hypothesis DataT : Forall (fun d => HB <= d_offset d /\ d_offset d + N.of_nat (List.length (d_bytes d)) <= T)
  (wm_data M).

Lemma sizes_nth : forall k tk, nth_error sts k = Some tk -> msize (tab_ty tk) < 2 ^ 32.
Proof.
  intros k tk Ek. pose proof Sizes as S. rewrite forallb_forall in S.
  specialize (S tk (nth_error_In _ _ Ek)). unfold row_size_ok in S. apply N.ltb_lt in S. exact S.
Qed.

Definition st0 (hp G : N) (tail : list val) (mm : mem) : state :=
  mk_state (repeat (V32 0) 11) (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm.

(** After the call: both globals at the new top [t], the result on the
    stack, and the tables ready for the next step. *)
Definition rc_post (tail : list val) (s : state) (st : list val) : Prop :=
  exists t r, st = [V32 r] /\ s_globals s = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail /\
    carried_ready M sts rows (s_globals s) (s_mem s).

(** The last five instructions: both globals to local [rc_t], [rc_r] returned. *)
Lemma final_wp : forall s hp t r tail,
  s_globals s = V32 (Z.of_N hp) :: V32 0 :: tail ->
  lv s rc_t (V32 (Z.of_N t)) -> lv s rc_r (V32 r) ->
  carried_ready M sts rows (V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail) (s_mem s) ->
  wp M run [ILocalGet rc_t; IGlobalSet 1; ILocalGet rc_t; IGlobalSet 0; ILocalGet rc_r] s [] (rc_post tail).
Proof.
  intros s hp t r tail Gl Kt Kr R.
  rget (V32 (Z.of_N t)). apply wp_cons. cbn [step exec_basic]. rewrite Gl. cbn [set_val typeof vt_eqb].
  rget (V32 (Z.of_N t)). apply wp_cons. cbn [step exec_basic s_globals with_globals]. cbn [set_val typeof vt_eqb].
  rget (V32 r). apply wp_nil. exists t, r. split; [reflexivity |]. cbn [s_globals with_globals s_mem].
  split; [reflexivity | exact R].
Qed.

Theorem reclaim_body_wp : forall hp G tail mm,
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm ->
  wp M run (reclaim_body T sts) (st0 hp G tail mm) [] (rc_post tail).
Proof.
  intros hp G tail mm R.
  pose proof rc_nodup as Nd.
  destruct (ready_facts M sts rows T HT hp G tail mm R)
    as (Lb & Lg & Hm & H32 & Hpg & Lr & V0 & Ce0 & CH0 & CD0 & CA0 & Dat0 & _).
  set (g0 := V32 (Z.of_N hp) :: V32 0 :: tail).
  assert (L0 : forall k, (k < 11)%nat -> lv (st0 hp G tail mm) k (V32 0)).
  { intros k Hk. unfold lv, st0. cbn [s_locals]. apply nth_error_repeat. exact Hk. }
  assert (Lp : lv (st0 hp G tail mm) rc_p (V32 0)) by (apply L0; unfold rc_p; lia).
  assert (Le : lv (st0 hp G tail mm) rc_e (V32 0)) by (apply L0; unfold rc_e; lia).
  assert (Ls : lv (st0 hp G tail mm) rc_s (V32 0)) by (apply L0; unfold rc_s; lia).
  assert (Ll : lv (st0 hp G tail mm) rc_l (V32 0)) by (apply L0; unfold rc_l; lia).
  assert (Ld : lv (st0 hp G tail mm) rc_d (V32 0)) by (apply L0; unfold rc_d; lia).
  assert (Lf : lv (st0 hp G tail mm) rc_f (V32 0)) by (apply L0; unfold rc_f; lia).
  assert (Lq : lv (st0 hp G tail mm) rc_q (V32 0)) by (apply L0; unfold rc_q; lia).
  assert (Lg' : lv (st0 hp G tail mm) rc_g (V32 0)) by (apply L0; unfold rc_g; lia).
  assert (Lt : lv (st0 hp G tail mm) rc_t (V32 0)) by (apply L0; unfold rc_t; lia).
  assert (Lr' : lv (st0 hp G tail mm) rc_r (V32 0)) by (apply L0; unfold rc_r; lia).
  assert (L00 : lv (st0 hp G tail mm) 0 (V32 0)) by (apply L0; lia).
  assert (Ms : hp <= mem_pages mm * page_size) by (unfold mem_size in Hm; exact Hm).
  assert (G32 : G < 2 ^ 32) by lia.
  unfold reclaim_body. cbn [app].
  (* the prologue *)
  apply wp_cons. cbn [step exec_basic st0 s_globals nth_error].
  apply (wp_lset' M run rc_g _ (st0 hp G tail mm) [] _ (V32 (Z.of_N G)) (V32 0) Lg' eq_refl).
  apply wp_cons. cbn [step exec_basic setl with_locals st0 s_globals nth_error].
  eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  apply wp_cons. cbn [step exec_basic setl with_locals st0 s_globals set_val typeof vt_eqb]. fold g0.
  rget (V32 (Z.of_N G)). eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
  match goal with |- wp _ _ _ ?s _ _ => set (s1 := s) end.
  assert (Gl1 : s_globals s1 = g0) by reflexivity.
  assert (Pg1 : mem_pages (s_mem s1) = mem_pages mm) by reflexivity.
  assert (Me1 : mem_bytes (s_mem s1) = mem_bytes mm) by reflexivity.
  (* copy 1: from the old top up to the arena top *)
  unfold copy_all.
  assert (Pos1 : forall k tk, nth_error sts k = Some tk ->
    cend (mem_bytes mm) k tk <= G \/ hp <= cbuf (mem_bytes mm) k).
  { intros k tk Ek. left. exact (Ce0 k tk Ek). }
  assert (OP1 : forall p n, p + n <= G -> outs G hp p n).
  { intros p n Lpn. apply (outs_below _ _ _ _ G); [unfold inb; lia | lia]. }
  apply (copy_tabs_wp M sts rows (mem_bytes mm) G hp hp (fun p n => p + n <= G) g0 (mem_pages mm) (Z.of_N G) 0 0
    Flat Lr Lb Lg (N.le_refl hp) H32 Ms eq_refl sizes_nth Pos1 CH0 OP1 F sts 0 s1 [] _ (rc_post tail) eq_refl).
  { split; [exact Gl1 |]. split; [exact Pg1 |]. split; [unfold s1; rlvs |].
    split; [exists 0%Z, 0%Z, 0%Z, 0%Z, 0%Z; unfold s1; repeat split; rlvs |].
    split; [unfold s1; rlvs |]. split; [unfold s1; rlvs |]. split; [unfold s1; rlvs |].
    exists G, 0%Z. split; [lia |]. split; [unfold s1; rlvs |]. split; [unfold s1; rlvs |].
    rewrite Me1. split; [| split; [| split; [| split]]].
    - intros k tk rk Ek Er. eapply ctabF_mono; [| exact (V0 k tk rk Ek Er)].
      split; [intros x _; reflexivity | exact Lg].
    - intros k tk Ek. split; [reflexivity |]. right. split; [reflexivity |]. intros _. lia.
    - exact CD0.
    - intros x _ _ _ _. reflexivity.
    - exact (pays_ready M sts rows T HT hp G tail mm R). }
  intros s2 (Gl2 & Pg2 & K02 & (zp & ze & zs & zl & zq & Kp & Ke & Ks & Kl & Kq) & Kg2 & Kt & Kr &
    d1 & f1 & Db1 & Kd1 & Kf1 & I1).
  set (m2 := mem_bytes (s_mem s2)) in *.
  assert (Fin1 : carried_ready M sts rows (V32 (Z.of_N d1) :: V32 (Z.of_N d1) :: tail) (s_mem s2)).
  { apply (finish1 M sts rows T Flat HT DataT hp G tail mm d1 f1 (s_mem s2) R I1 Db1). exact Pg2. }
  (* the epilogue *)
  rget (V32 (Z.of_N d1)). eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
  rget (V32 f1). apply wp_cons. cbn [step exec_basic as_t].
  destruct (wrap I32 f1 =? 0)%Z eqn:F1.
  2: { (* copy 1 ran out of room *)
    apply wp_if_false. apply wp_nil. split; [reflexivity |].
    apply (final_wp _ hp d1 0 tail); [cbn [setl with_locals s_globals]; exact Gl2 | rlvs | rlvs | exact Fin1]. }
  apply wp_if_true. unfold copy_back. cbn [app].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap32_small (Z.of_N T)) by lia.
  rget (V32 (Z.of_N G)). apply wp_cons. cbn [step exec_basic as_t eval_rel].
  rewrite (wrap32_small (Z.of_N T)), (wrap32_small (Z.of_N G)) by lia.
  destruct (Z.of_N T <=? Z.of_N G)%Z eqn:TG.
  2: { apply wp_if_false. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
    apply (final_wp _ hp d1 0 tail); [cbn [setl with_locals s_globals]; exact Gl2 | rlvs | rlvs | exact Fin1]. }
  apply Z.leb_le in TG. assert (TG' : T <= G) by lia.
  apply wp_if_true.
  rget (V32 (Z.of_N d1)). rget (V32 (Z.of_N G)). apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small (Z.of_N d1)), (wrap32_small (Z.of_N G)) by lia.
  rewrite wrap_wrap, (wrap32_small (Z.of_N d1 - Z.of_N G)) by lia.
  rget (V32 (Z.of_N G)). apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap32_small (Z.of_N T)) by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small (Z.of_N G)), (wrap32_small (Z.of_N T)) by lia.
  rewrite wrap_wrap, (wrap32_small (Z.of_N G - Z.of_N T)) by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_rel].
  rewrite (wrap32_small (Z.of_N d1 - Z.of_N G)), (wrap32_small (Z.of_N G - Z.of_N T)) by lia.
  destruct (Z.of_N d1 - Z.of_N G <=? Z.of_N G - Z.of_N T)%Z eqn:Fits.
  2: { apply wp_if_false. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
    apply wp_nil. split; [reflexivity |].
    apply (final_wp _ hp d1 0 tail); [cbn [setl with_locals s_globals]; exact Gl2 | rlvs | rlvs | exact Fin1]. }
  apply wp_if_true.
  (* copy 2: from [T] up to the old top *)
  rget (V32 (Z.of_N G)). eapply wp_lset' with (w := V32 (Z.of_N hp)); [rlvs | reflexivity |].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap32_small (Z.of_N T)) by lia.
  eapply wp_lset' with (w := V32 (Z.of_N d1)); [rlvs | reflexivity |].
  match goal with |- wp _ _ _ ?s _ _ => set (s3 := s) end.
  assert (Gl3 : s_globals s3 = g0) by exact Gl2.
  assert (Pg3 : mem_pages (s_mem s3) = mem_pages mm) by exact Pg2.
  assert (Me3 : mem_bytes (s_mem s3) = m2) by reflexivity.
  (* after copy 1 every table lies in [G, d1) *)
  pose proof I1 as (V1 & Hk1 & C1 & Fr1 & Py1).
  assert (Kn : forall k tk, nth_error sts k = Some tk -> (k < List.length sts)%nat)
    by (intros k tk Ek; apply nth_error_Some; congruence).
  assert (Mv1 : forall k tk, nth_error sts k = Some tk -> G <= cbuf m2 k /\ cend m2 k tk <= d1).
  { intros k tk Ek. destruct (Hk1 k tk Ek) as [_ [[_ Mk] | [_ Z0]]]; [exact Mk |].
    specialize (Z0 F1). pose proof (Kn k tk Ek). lia. }
  (* and every string in [G, d1) *)
  assert (Pay1 : forall k tk rk i o, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
    (i < List.length rk)%nat -> In o (str_offs tk) ->
    G <= plo m2 k tk i o /\ plo m2 k tk i o + pln m2 k tk i o <= d1).
  { intros k tk rk i o Ek Er Hi Ho. destruct (Py1 k tk rk i o Ek Er Hi Ho) as [_ [[P1 P2] | [_ Nd']]].
    - split; lia.
    - exfalso. exact (Nd' F1 (Kn k tk Ek)). }
  assert (Pos2 : forall k tk, nth_error sts k = Some tk -> cend m2 k tk <= T \/ G <= cbuf m2 k).
  { intros k tk Ek. right. exact (proj1 (Mv1 k tk Ek)). }
  assert (CH2 : forall k tk, nth_error sts k = Some tk -> outs tab_base HB (cbuf m2 k) (cend m2 k tk - cbuf m2 k)).
  { intros k tk Ek. apply outs_above. pose proof (proj1 (Mv1 k tk Ek)). lia. }
  assert (OP2 : forall p n, G <= p /\ p + n <= d1 -> outs T G p n).
  { intros p n [Gp _]. apply outs_above. exact Gp. }
  unfold copy_all.
  apply (copy_tabs_wp M sts rows m2 T G d1 (fun p n => G <= p /\ p + n <= d1) g0 (mem_pages mm) (Z.of_N G) (Z.of_N d1) 0
    Flat Lr HT TG' (proj1 Db1) ltac:(lia) ltac:(lia) eq_refl sizes_nth Pos2 CH2 OP2 F sts 0 s3 [] _ _ eq_refl).
  { split; [exact Gl3 |]. split; [exact Pg3 |]. split; [unfold s3; rlvs |].
    split; [exists zp, ze, zs, zl, zq; unfold s3; repeat split; rlvs |].
    split; [unfold s3; rlvs |]. split; [unfold s3; rlvs |]. split; [unfold s3; rlvs |].
    exists T, f1. split; [lia |]. split; [unfold s3; rlvs |]. split; [unfold s3; rlvs |].
    rewrite Me3. split; [| split; [| split; [| split]]].
    - intros k tk rk Ek Er. apply (ctabF_lim tab_base HB m2 hp d1 k tk rk (flat_nth'' sts Flat k tk Ek) (V1 k tk rk Ek Er)).
      + pose proof (Kn k tk Ek). unfold heap_base, tab_hdr, tab_base in *. lia.
      + exact (proj2 (Mv1 k tk Ek)).
      + intros i o Hi Ho. exact (proj2 (Pay1 k tk rk i o Ek Er Hi Ho)).
    - intros k tk Ek. split; [reflexivity |]. right. split; [reflexivity |]. intros _. lia.
    - exact C1.
    - intros x _ _ _ _. reflexivity.
    - intros k tk rk i o Ek Er Hi Ho. destruct (Py1 k tk rk i o Ek Er Hi Ho) as [A _].
      split; [exact A |]. right. split; [exact (Pay1 k tk rk i o Ek Er Hi Ho) | intros _ Lk; lia]. }
  intros s4 (Gl4 & Pg4 & K04 & (zp4 & ze4 & zs4 & zl4 & zq4 & Kp4 & Ke4 & Ks4 & Kl4 & Kq4) & Kg4 &
    Kt4 & Kr4 & d2 & f2 & Db2 & Kd2 & Kf2 & I2).
  assert (Fin2 := finish2 M sts rows T Flat HT DataT hp G tail mm d1 f1 (s_mem s2) d2 f2 (s_mem s4) R
    I1 F1 Db1 TG' Db2 I2 Pg4).
  cbv zeta in Fin2.
  rget (V32 f2). apply wp_cons. cbn [step exec_basic as_t].
  destruct (wrap I32 f2 =? 0)%Z eqn:F2; try rewrite F2 in Fin2.
  - apply wp_if_true.
    rget (V32 (Z.of_N d2)). eapply wp_lset' with (w := V32 0); [rlvs | reflexivity |].
    rget (V32 (Z.of_N d2)). eapply wp_lset' with (w := V32 (Z.of_N d1)); [rlvs | reflexivity |].
    apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
    apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
    apply (final_wp _ hp d2 (Z.of_N d2) tail); [cbn [setl with_locals s_globals]; exact Gl4 | rlvs | rlvs | exact Fin2].
  - apply wp_if_false. apply wp_nil. split; [reflexivity |].
    apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |]. apply wp_nil. split; [reflexivity |].
    apply (final_wp _ hp d1 0 tail); [cbn [setl with_locals s_globals]; exact Gl4 | rlvs | rlvs | exact Fin2].
Qed.
End Body.

(** ** The call *)

Theorem reclaim_sound : forall M sts rows T F k g mm s st,
  forallb (forallb flat_col) sts = true -> forallb row_size_ok sts = true ->
  heap_base (List.length sts) <= T -> T < 2 ^ 32 ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d /\
    d_offset d + N.of_nat (List.length (d_bytes d)) <= T) (wm_data M) ->
  nth_error (wm_funcs M) k = Some (reclaim_func T sts) ->
  carried_ready M sts rows g mm ->
  invoke F M k [] g mm = ONormal s st ->
  exists t r tail, st = [V32 r] /\ tl (tl g) = tail /\
    s_globals s = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail /\
    carried_ready M sts rows (s_globals s) (s_mem s).
Proof.
  intros M sts rows T F k g mm s st Flat Sizes HT HT32 DataT Hk R Hi.
  pose proof R as [[(hp & G & tail & Eg & _) _] _]. subst g.
  destruct F as [|F]; [unfold invoke in Hi; cbn [step] in Hi; rewrite Hk in Hi; cbn in Hi; discriminate |].
  unfold invoke in Hi. cbn [step] in Hi. rewrite Hk in Hi.
  cbn [reclaim_func fn_params fn_results fn_body Datatypes.length Nat.leb firstn rev app args_ok skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app reclaim_func s_globals s_mem s_locals] in Hi.
  rewrite exec_S in Hi.
  change (mk_state (map default_val (repeat I32 11)) (V32 (Z.of_N hp) :: V32 (Z.of_N G) :: tail) mm)
    with (st0 hp G tail mm) in Hi.
  pose proof (reclaim_body_wp M sts rows T F Flat Sizes HT HT32 DataT hp G tail mm R) as W.
  unfold wp in W.
  destruct (seq (step M (exec F M)) (reclaim_body T sts) (st0 hp G tail mm) []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |];
    cbn [call_out] in Hi; try discriminate; try (exfalso; exact W).
  destruct W as (t & r & -> & Gl & Rd).
  cbn [Datatypes.length Nat.eqb app] in Hi. injection Hi as <- <-.
  exists t, r, tail. split; [reflexivity |]. split; [reflexivity |]. cbn [s_globals s_mem]. auto.
Qed.

(** The module [add_reclaim] gives: its "reclaim" export keeps the tables. *)
Theorem add_reclaim_sound : forall M sts M' rows F k g mm s st,
  add_reclaim M sts = Some M' ->
  find_export reclaim_name (wm_exports M') = Some (EFunc k) ->
  carried_ready M' sts rows g mm ->
  invoke F M' k [] g mm = ONormal s st ->
  exists t r tail, st = [V32 r] /\ tl (tl g) = tail /\
    s_globals s = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail /\
    carried_ready M' sts rows (s_globals s) (s_mem s).
Proof.
  intros M sts M' rows F k g mm s st Add Ex R Hi.
  unfold add_reclaim in Add. destruct (wm_globals M) as [|g0 gs] eqn:Gm; [discriminate |].
  destruct (forallb (forallb flat_col) sts) eqn:Flat; [| discriminate].
  destruct (forallb row_size_ok sts) eqn:Sizes; [| discriminate].
  destruct (calls_ok M) eqn:Calls; [| discriminate].
  destruct (0 <=? gl_init g0)%Z eqn:I0; [| discriminate].
  destruct (gl_init g0 <? 2 ^ 32)%Z eqn:I32; [| discriminate].
  destruct (N.leb (heap_base (List.length sts)) (Z.to_N (gl_init g0))) eqn:HT; [| discriminate].
  destruct (data_within M (heap_base (List.length sts)) (Z.to_N (gl_init g0))) eqn:Dw; [| discriminate].
  destruct (no_export reclaim_name M) eqn:Ne; [| discriminate].
  cbn [andb] in Add. injection Add as <-.
  apply Z.leb_le in I0. apply Z.ltb_lt in I32. apply N.leb_le in HT.
  unfold no_export in Ne. destruct (find_export reclaim_name (wm_exports M)) eqn:E0; [discriminate |].
  rewrite (find_export_added M reclaim_name _ E0) in Ex. injection Ex as <-.
  apply (reclaim_sound (add_func M reclaim_name (reclaim_func (Z.to_N (gl_init g0)) sts)) sts rows
    (Z.to_N (gl_init g0)) F (List.length (wm_funcs M)) g mm s st Flat Sizes HT ltac:(lia)).
  - cbn [add_func wm_data]. unfold data_within in Dw. rewrite forallb_forall in Dw.
    apply Forall_forall. intros d Hd. specialize (Dw d Hd). apply andb_true_iff in Dw as [A B].
    apply N.leb_le in A, B. split; assumption.
  - exact (nth_added M reclaim_name _).
  - exact R.
  - exact Hi.
Qed.

Timeout 300 Print Assumptions ready_of.
Timeout 300 Print Assumptions finish1.
Timeout 300 Print Assumptions finish2.
Timeout 300 Print Assumptions reclaim_body_wp.
Timeout 300 Print Assumptions reclaim_sound.
Timeout 300 Print Assumptions add_reclaim_sound.
