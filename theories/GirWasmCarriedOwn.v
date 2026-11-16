(** * Ownership of the carried headers and reserved row buffers

    [cinv_owned] strengthens, rather than silently changes, the old [cinv].
    Read-only string payloads may be shared. Reserved row buffers may not:
    even their unused capacity is writable by an insertion. The footprint
    of every other table excludes that entire capacity. The inserting
    table's own payload condition remains explicit in [pins_pre]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot
  GirWasmFootUnion GirWasmCarried GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedCounts GirWasmCarriedLayout GirWasmCarriedFinish
  GirWasmCarriedIns.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition cbuf (m : N -> byte) (j : nat) : N := ldN m (tab_hdr j).
Definition cend (m : N -> byte) (j : nat) (tys : list ty) : N :=
  cbuf m j + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4).

Definition cown (sts : list (list ty)) (rows : list (list gv))
    (m : N -> byte) (lim : N) : Prop :=
  cfoot sts rows m lim /\
  (forall j tys, nth_error sts j = Some tys ->
    outs tab_base (heap_base (List.length sts)) (cbuf m j) (cend m j tys - cbuf m j)) /\
  (forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
    outs (cbuf m i) (cend m i ti) (cbuf m j) (cend m j tj - cbuf m j)) /\
  (forall i j ti tj l, nth_error sts i = Some ti -> nth_error sts j = Some tj ->
    nth_error rows j = Some l -> i <> j ->
    ctabF (cbuf m i) (cend m i ti) m lim j tj l).

Definition cinv_owned (M : wmodule) (sts : list (list ty)) (rows : list (list gv))
    (g : list val) (m : mem) : Prop :=
  cinv M sts rows g m /\ exists lim,
    nth_error g 1 = Some (V32 (Z.of_N lim)) /\ cown sts rows (mem_bytes m) lim.

Lemma ctab_header_bound : forall m lim j tys l,
  ctab m lim j tys l -> tab_hdr j + 12 <= lim.
Proof.
  intros m lim j tys l H. unfold ctab, rflat in H.
  rewrite N2Z.id in H. exact (proj1 (proj2 (proj2 H))).
Qed.

Lemma ctab_buffer_bound : forall m lim j tys l,
  ctab m lim j tys l -> cend m j tys <= lim.
Proof.
  intros m lim j tys l H. unfold ctab, rflat in H.
  rewrite N2Z.id in H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))).
Qed.

Lemma cbuf_same : forall m m' lim j tys l,
  same_below lim m m' -> ctab m lim j tys l -> cbuf m' j = cbuf m j.
Proof.
  intros m m' lim j tys l E T. pose proof (ctab_header_bound _ _ _ _ _ T) as B.
  unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply E. lia.
Qed.

Lemma cend_same : forall m m' lim j tys l,
  same_below lim m m' -> ctab m lim j tys l -> cend m' j tys = cend m j tys.
Proof.
  intros m m' lim j tys l E T. pose proof (ctab_header_bound _ _ _ _ _ T) as B.
  unfold cend. rewrite (cbuf_same _ _ _ _ _ _ E T).
  assert (H : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply E. lia. }
  rewrite H. reflexivity.
Qed.

Lemma cown_mono : forall sts rows m m' lim lim',
  List.length rows = List.length sts -> mono m m' lim lim' ->
  cown sts rows m lim -> cown sts rows m' lim'.
Proof.
  intros sts rows m m' lim lim' L Mo [F [H [B T]]].
  assert (Meta : forall j tys, nth_error sts j = Some tys ->
    cbuf m' j = cbuf m j /\ cend m' j tys = cend m j tys).
  { intros j tys Ej. destruct (nth_error rows j) as [l|] eqn:El.
    - pose proof (ctabF_ctab _ _ _ _ _ _ _ (F j tys l Ej El)) as Ct.
      split; [eapply cbuf_same | eapply cend_same]; eauto; exact (proj1 Mo).
    - apply nth_error_None in El.
      assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  split; [eapply cfoot_mono; eauto |]. split.
  - intros j tys Ej. destruct (Meta j tys Ej) as [E0 E8]. rewrite E0, E8. exact (H _ _ Ej).
  - split.
    + intros i j ti tj Ei Ej Ne. destruct (Meta i ti Ei) as [I0 I8].
      destruct (Meta j tj Ej) as [J0 J8]. rewrite I0, I8, J0, J8. exact (B _ _ _ _ Ei Ej Ne).
    + intros i j ti tj l Ei Ej El Ne. destruct (Meta i ti Ei) as [I0 I8].
      rewrite I0, I8. eapply ctabF_mono; [exact Mo | exact (T _ _ _ _ _ Ei Ej El Ne)].
Qed.

Lemma cinv_owned_write : forall M sts rows hp g1 tail m hp' m',
  cinv_owned M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail) m ->
  same_below g1 (mem_bytes m) (mem_bytes m') ->
  arena (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: tail) m' hp' -> g1 <= hp' ->
  cinv_owned M sts rows (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: tail) m'.
Proof.
  intros M sts rows hp g1 tail m hp' m' [C [lim [E O]]] Sb A B.
  cbn in E. injection E as E. apply N2Z.inj in E. subst lim.
  split; [eapply cinv_write; eauto |]. exists g1. split; [reflexivity |].
  destruct C as (h & g & t & _ & _ & _ & _ & L & _).
  eapply cown_mono; [exact L | split; [exact Sb | lia] | exact O].
Qed.

Lemma cinv_owned_reset : forall M sts rows g m F k s st,
  nth_error (wm_funcs M) k = Some reset_carried -> cinv_owned M sts rows g m ->
  invoke F M k [] g m = ONormal s st -> cinv_owned M sts rows (s_globals s) (s_mem s).
Proof.
  intros M sts rows g m F k s st Hk [C [lim [E O]]] Hi.
  destruct (cinv_reset M sts rows g m F k s st Hk C Hi)
    as (hp & g1 & tail & Eg & _ & Eg' & Em & C').
  split; [exact C' |]. exists lim. rewrite Em, Eg' in *.
  rewrite Eg in E. cbn in E. split; assumption.
Qed.

Corollary cinv_owned_keep_all : forall M sts rows hp g1 tail m,
  arena (V32 (Z.of_N hp) :: V32 g1 :: tail) m hp -> heap_base (List.length sts) <= hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  List.length rows = List.length sts -> cown sts rows (mem_bytes m) hp ->
  cinv_owned M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N hp) :: tail) m.
Proof.
  intros M sts rows hp g1 tail m A B D L O. split.
  - eapply cinv_keep_all; eauto. intros j tys l Ej El.
    exact (ctabF_ctab _ _ _ _ _ _ _ (proj1 O j tys l Ej El)).
  - exists hp. auto.
Qed.

(** The union frame for a header-bearing table: preserve its own header
    explicitly, and use both footprints for its row and string reads. *)
Lemma ctabF_union_write : forall a b c d m m' lim j tys l,
  yfree (tab_ty tys) = true -> agree_union a b c d lim m m' ->
  (forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x) ->
  ctabF a b m lim j tys l -> ctabF c d m lim j tys l -> ctabF a b m' lim j tys l.
Proof.
  intros a b c d m m' lim j tys l Y Ag Hd H J.
  unfold ctabF, fsY in H, J |- *. rewrite N2Z.id in H, J |- *.
  destruct H as [Hp H]. destruct J as [_ J]. split; [exact Hp |]. cbn [hdr] in H, J |- *.
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E4 : ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  rewrite E0, E4, E8. destruct H as [E [Hb [Hcap [Hbuf Harr]]]].
  destruct J as [_ [_ [_ [_ Jarr]]]].
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  eapply arr_zipF; [| exact Harr | exact Jarr]. intros q v Hv Jv.
  eapply rY_union_left; eauto.
Qed.

Lemma tab_ty_yfree : forall tys, forallb flat_col tys = true -> yfree (tab_ty tys) = true.
Proof.
  unfold tab_ty. intros tys H. cbn [yfree].
  rewrite forallb_forall in H |- *. intros t Hin.
  apply in_map_iff in Hin as [u [<- Hu]]. specialize (H u Hu).
  destruct u; try discriminate; reflexivity.
Qed.

(** An insertion in i keeps j's value. This uses the reserved capacity,
    not merely the currently populated rows. *)
Theorem pins_post_other_table : forall sts rows s s' hp i ti old ins j tj l,
  List.length rows = List.length sts -> forallb (forallb flat_col) sts = true ->
  cown sts rows (mem_bytes (s_mem s)) hp ->
  nth_error sts i = Some ti -> nth_error sts j = Some tj -> nth_error rows j = Some l -> i <> j ->
  pins_post s hp i ti old ins s' ->
  exists hp', arena (s_globals s') (s_mem s') hp' /\
    ctab (mem_bytes (s_mem s')) hp' j tj l.
Proof.
  intros sts rows s s' hp i ti old ins j tj l L Flat [F [H [B T]]] Ei Ej El Ne Post.
  cbv zeta in Post. destruct Post as (hp' & A & Grow & _ & _ & Ag & _).
  assert (Ct : ctab (mem_bytes (s_mem s)) hp j tj l) by
    exact (ctabF_ctab _ _ _ _ _ _ _ (F j tj l Ej El)).
  pose proof (ctab_header_bound _ _ _ _ _ Ct) as Hb.
  assert (Jb : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  assert (Ib : (i < List.length sts)%nat) by (apply nth_error_Some; congruence).
  assert (Au : agree_union tab_base (heap_base (List.length sts))
    (cbuf (mem_bytes (s_mem s)) i) (cend (mem_bytes (s_mem s)) i ti) hp
    (mem_bytes (s_mem s)) (mem_bytes (s_mem s'))).
  { intros x Hx Oh Ob. apply Ag; [exact Hx |]. unfold ins_write, cend, cbuf in *.
    unfold heap_base, tab_hdr, tab_base in *. lia. }
  assert (Hd : forall x, tab_hdr j <= x < tab_hdr j + 12 ->
    mem_bytes (s_mem s') x = mem_bytes (s_mem s) x).
  { intros x Hx. apply Ag; [lia |]. unfold ins_write. intros [Wh|Wb].
    - unfold tab_hdr, tab_base in *. lia.
    - pose proof (H i ti Ei x) as Ho. unfold cend, cbuf in Ho.
      specialize (Ho ltac:(lia) ltac:(lia)). unfold heap_base, tab_hdr, tab_base in *. lia. }
  exists hp'. split; [exact A |].
  eapply ctab_mono; [split; [intros x Hx; reflexivity | exact Grow] |].
  apply ctabF_ctab with (a := tab_base) (b := heap_base (List.length sts)).
  eapply ctabF_union_write; [| exact Au | exact Hd | exact (F j tj l Ej El) | exact (T i j ti tj l Ei Ej El Ne)].
  apply tab_ty_yfree. rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In; exact Ej.
Qed.

(** Marking the low-water words does not give up ownership. *)
Lemma cown_counts : forall sts rows m lim (ks : list nat),
  List.length ks = List.length sts -> forallb (forallb flat_col) sts = true ->
  cown sts rows m lim -> cown sts rows (mark_counts 0 (List.length ks) m) lim.
Proof.
  intros sts rows m lim ks L Flat [F [H [B T]]].
  set (m' := mark_counts 0 (List.length ks) m).
  assert (Meta : forall j tys, cbuf m' j = cbuf m j /\ cend m' j tys = cend m j tys).
  { intros j tys.
    assert (Hd : forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x).
    { intros x Hx. apply mark_counts_header with (i := j). exact Hx. }
    assert (E0 : cbuf m' j = cbuf m j).
    { unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
    split; [exact E0 |]. unfold cend. rewrite E0.
    assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
    { apply ld_ext. intros x Hx. apply Hd. lia. }
    rewrite E8. reflexivity. }
  split; [exact (cfoot_counts sts rows m lim ks L Flat F) |]. split.
  - intros j tys Ej. destruct (Meta j tys) as [E0 E8]. rewrite E0, E8. exact (H j tys Ej).
  - split.
    + intros i j ti tj Ei Ej Ne. destruct (Meta i ti) as [I0 I8]. destruct (Meta j tj) as [J0 J8].
      rewrite I0, I8, J0, J8. exact (B i j ti tj Ei Ej Ne).
    + intros i j ti tj l Ei Ej El Ne. destruct (Meta i ti) as [I0 I8]. rewrite I0, I8.
      eapply ctabF_union_write with (c := tab_base) (d := heap_base (List.length sts)).
      * apply tab_ty_yfree. rewrite forallb_forall in Flat. apply Flat. eapply nth_error_In; exact Ej.
      * intros x Hx Ob Oh. apply mark_counts_out. rewrite L. cbn [Nat.add].
        unfold heap_base, tab_hdr, tab_base in *. lia.
      * intros x Hx. apply mark_counts_header with (i := j). exact Hx.
      * exact (T i j ti tj l Ei Ej El Ne).
      * exact (F j tj l Ej El).
Qed.

Lemma cinv_owned_counts : forall M sts rows hp g1 tail s ks,
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  cinv_owned M sts rows (s_globals s) (s_mem s) ->
  forallb (forallb flat_col) sts = true -> List.length ks = List.length sts ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d) (wm_data M) ->
  cinv_owned M sts rows (s_globals (counts_state 0 ks s)) (s_mem (counts_state 0 ks s)).
Proof.
  intros M sts rows hp g1 tail s ks Eg [C [lim [E O]]] Flat L D.
  rewrite Eg in E. cbn in E. injection E as E. apply N2Z.inj in E. subst lim.
  split.
  - exact (proj1 (cinv_counts M sts rows hp g1 tail s ks Eg C (proj1 O) Flat L D)).
  - exists g1. rewrite counts_state_globals, counts_state_mem. split; [rewrite Eg; reflexivity |].
    exact (cown_counts sts rows _ g1 ks L Flat O).
Qed.

Timeout 300 Print Assumptions ctab_header_bound.
Timeout 300 Print Assumptions ctab_buffer_bound.
Timeout 300 Print Assumptions cbuf_same.
Timeout 300 Print Assumptions cend_same.
Timeout 300 Print Assumptions cown_mono.
Timeout 300 Print Assumptions cinv_owned_write.
Timeout 300 Print Assumptions cinv_owned_reset.
Timeout 300 Print Assumptions cinv_owned_keep_all.
Timeout 300 Print Assumptions ctabF_union_write.
Timeout 300 Print Assumptions tab_ty_yfree.
Timeout 300 Print Assumptions pins_post_other_table.
Timeout 300 Print Assumptions cown_counts.
Timeout 300 Print Assumptions cinv_owned_counts.
