(** * What the host may do to a carried instance between calls

    Between two calls into a carried module the host writes the next
    call's input image and moves the arena's top (global 0) past it; it may
    grow the memory. [carried_ready], the invariant every step starts from
    and ends in, only reads bytes below global 1 (the carried region's top:
    the headers, the row buffers and the strings they point to). So any
    write at or above global 1, with any arena top at or above it inside the
    memory, keeps it ([carried_ready_host]).

    This is the frame the step theorem leaves to its caller: [step_pre]
    states [carried_ready] on the memory the step is invoked with, which
    already holds the host's image. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot
  GirWasmCarried GirWasmCarriedLayout GirWasmCarriedScan GirWasmCarriedIns GirWasmCarriedOwn
  GirWasmCarriedStep.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** A table's rows and capacity lie below the limit its [ctab] is stated at. *)
Lemma ctab_rows_bound : forall m lim j tys l,
  ctab m lim j tys l ->
  tab_hdr j + 12 <= lim /\
  ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat (List.length l) <= lim.
Proof.
  intros m lim j tys l H. unfold ctab in H. cbn [rflat] in H.
  destruct H as [_ H]. rewrite N2Z.id in H. cbn [hdr] in H.
  destruct H as (_ & Hb & Cnt & Cap & _). unfold inb in Hb, Cap.
  split; [exact Hb |].
  assert (C : N.of_nat (List.length l) <= Z.to_N (ld m (tab_hdr j + 8) 4)) by lia.
  pose proof (N.mul_le_mono_l _ _ (msize (tab_ty tys)) C). lia.
Qed.

Lemma ins_write_same : forall m m' lim j tys l x,
  same_below lim m m' -> ctab m lim j tys l ->
  (ins_write m' j tys x <-> ins_write m j tys x).
Proof.
  intros m m' lim j tys l x Same T.
  destruct (ctab_rows_bound _ _ _ _ _ T) as [Hb _].
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros i Hi. apply Same. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros i Hi. apply Same. lia. }
  unfold ins_write. rewrite E0, E8. reflexivity.
Qed.

(** Self-payload separation reads the header, the rows' string fields and
    nothing else: all below the limit. *)
Lemma ins_payloads_out_same : forall m m' lim j tys l,
  same_below lim m m' -> ctab m lim j tys l ->
  ins_payloads_out m j tys (List.length l) -> ins_payloads_out m' j tys (List.length l).
Proof.
  intros m m' lim j tys l Same T P i o x Hi Ho.
  destruct (ctab_rows_bound _ _ _ _ _ T) as [Hb Rows].
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Same. lia. }
  rewrite E0. cbv zeta.
  pose proof (str_offs_bound tys o Ho) as Ob.
  change (YT (map ty_gty tys)) with (tab_ty tys) in Ob.
  set (a := ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat i + o).
  assert (Ia : a + 8 <= lim).
  { assert (I1 : N.of_nat i + 1 <= N.of_nat (List.length l)) by lia.
    pose proof (N.mul_le_mono_l _ _ (msize (tab_ty tys)) I1). unfold a. lia. }
  assert (Ea : ldN m' a = ldN m a).
  { unfold ldN. f_equal. apply ld_ext. intros y Hy. apply Same. lia. }
  assert (Eb : ld m' (a + 4) 4 = ld m (a + 4) 4).
  { apply ld_ext. intros y Hy. apply Same. lia. }
  rewrite Ea, Eb. intros Hx W.
  apply (P i o x Hi Ho Hx). exact (proj1 (ins_write_same m m' lim j tys l x Same T) W).
Qed.

Lemma caps_apart_same : forall M sts rows m m' lim,
  same_below lim m m' -> List.length rows = List.length sts ->
  (forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l -> ctab m lim j tys l) ->
  caps_apart M sts m -> caps_apart M sts m'.
Proof.
  intros M sts rows m m' lim Same Len T C j tys d Ej Hd.
  destruct (nth_error rows j) as [l|] eqn:El.
  - rewrite (cbuf_same m m' lim j tys l Same (T j tys l Ej El)),
      (cend_same m m' lim j tys l Same (T j tys l Ej El)).
    exact (C j tys d Ej Hd).
  - apply nth_error_None in El.
    assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia.
Qed.

(** The host's writes at or above global 1, with the arena's top moved
    anywhere at or above it inside the (possibly grown) memory. *)
Theorem carried_ready_host : forall M sts rows hp g1 tail m hp' m',
  carried_ready M sts rows (V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail) m ->
  same_below g1 (mem_bytes m) (mem_bytes m') ->
  arena (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: tail) m' hp' -> g1 <= hp' ->
  carried_ready M sts rows (V32 (Z.of_N hp') :: V32 (Z.of_N g1) :: tail) m'.
Proof.
  intros M sts rows hp g1 tail m hp' m' [Owned [Self Apart]] Same A Le.
  pose proof (proj1 Owned) as (hp0 & g10 & t0 & Eg & _ & _ & _ & Len & Tabs).
  injection Eg as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  split; [exact (cinv_owned_write M sts rows hp g1 tail m hp' m' Owned Same A Le) |].
  split.
  - intros j tys rs Ej Er.
    exact (ins_payloads_out_same _ _ g1 j tys rs Same (Tabs j tys rs Ej Er) (Self j tys rs Ej Er)).
  - exact (caps_apart_same M sts rows _ _ g1 Same Len Tabs Apart).
Qed.

Timeout 300 Print Assumptions carried_ready_host.
