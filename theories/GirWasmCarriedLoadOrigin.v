(** * Loaded strings retain the host image's bytes

    This is the semantic part of the load-copy certificate. In particular,
    a pointer being below the new carried top is not used as a substitute
    for relating its bytes to the original host image. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedScan GirWasmCarriedLoadOwn
  WasmRows WasmMerge WasmMergeV WasmRowOrigin.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma copied_row_string_origin : forall (sts : list (list ty)) tys m0 m mf hp0 hp dst v,
  RowOrigin.good
    (origin := rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys))
    (tab_ty tys) m0 hp0 m dst v ->
  heap_base (List.length sts) <= dst -> dst + msize (tab_ty tys) <= hp ->
  hp0 <= hp -> same_below hp0 m0 m ->
  agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  forall o, In o (str_offs tys) ->
    exists src txt,
      rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys) src v /\
      ldN mf (dst + o) = ldN m0 (src + o) /\
      ld mf (dst + o + 4) 4 = Z.of_nat (String.length txt) /\
      str_at m0 hp0 (ldN mf (dst + o)) txt /\
      str_at mf hp (ldN mf (dst + o)) txt /\
      outs tab_base (heap_base (List.length sts))
        (ldN mf (dst + o)) (N.of_nat (String.length txt)).
Proof.
  intros sts tys m0 m mf hp0 hp dst v [src [R [F Copy]]] D B Le Same Ag o Ho.
  pose proof (str_offs_bound tys o Ho) as Off. fold (tab_ty tys) in Off.
  destruct (row_string_field _ _ _ _ _ _ _ _ F Ho)
    as [txt [[Ib [Str Len]] [_ Payload]]].
  unfold inb in Ib.
  assert (Bytes : forall j, j < 8 -> mf (dst + o + j) = m0 (src + o + j)).
  { intros j Hj. rewrite Ag; [| lia | right; lia].
    rewrite <- !N.add_assoc. apply Copy; lia. }
  assert (E0 : ldN mf (dst + o) = ldN m0 (src + o)).
  { unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Bytes. lia. }
  assert (E4 : ld mf (dst + o + 4) 4 = ld m0 (src + o + 4) 4).
  { apply ld_shift. intros j Hj.
    replace (dst + o + 4 + j) with (dst + o + (4 + j)) by lia.
    replace (src + o + 4 + j) with (src + o + (4 + j)) by lia.
    apply Bytes. lia. }
  exists src, txt. split; [exact F |]. split; [exact E0 |].
  rewrite E0, E4, Len. split; [reflexivity |]. split; [exact Str |].
  split; [| exact Payload]. destruct Str as [Bound Eq]. split.
  - unfold inb in *. lia.
  - rewrite <- Eq. apply read_bytes_ext. intros x Hx.
    rewrite Ag; [apply Same | | apply Payload]; unfold inb in Bound; lia.
Qed.

(** Each loaded string is the very same string at the very same payload
    address in the host snapshot. load_sound commits hp as global 1;
    therefore the second str_at is the required new carried-bound fact. *)
Theorem load_copies_string_origin : forall sts rows m0 m mf hp0 hp p c,
  heap_base (List.length sts) <= hp0 -> hp0 <= hp ->
  same_below hp0 m0 m ->
  agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  load_copies sts rows m0 m hp0 hp p c -> load_headers sts mf p c ->
  forall j tys l i v o,
    nth_error sts j = Some tys -> nth_error rows j = Some l ->
    nth_error l i = Some v -> In o (str_offs tys) ->
    let dst := ldN mf (tab_hdr j) + msize (tab_ty tys) * N.of_nat i in
    exists src txt,
      rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys) src v /\
      ldN mf (dst + o) = ldN m0 (src + o) /\
      ld mf (dst + o + 4) 4 = Z.of_nat (String.length txt) /\
      str_at m0 hp0 (ldN mf (dst + o)) txt /\
      str_at mf hp (ldN mf (dst + o)) txt /\
      outs tab_base (heap_base (List.length sts))
        (ldN mf (dst + o)) (N.of_nat (String.length txt)).
Proof.
  intros sts rows m0 m mf hp0 hp p c Hb Le Same Ag Copies Headers j tys l i v o Ej El Ei Ho.
  destruct (Copies j tys l Ej El) as [R [Start Origin]].
  destruct R as [_ [_ [_ [Ib _]]]]. unfold inb in Ib.
  destruct (Headers j tys Ej) as [E0 _]. cbv zeta. rewrite E0.
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ Origin Ei) as Row.
  replace (N.of_nat i * msize (tab_ty tys)) with (msize (tab_ty tys) * N.of_nat i) in Row by apply N.mul_comm.
  assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
  assert (Mul : msize (tab_ty tys) * N.of_nat i + msize (tab_ty tys) <=
    msize (tab_ty tys) * N.of_nat (List.length l)).
  { rewrite <- N.mul_succ_r. apply N.mul_le_mono_l. lia. }
  exact (copied_row_string_origin sts tys m0 m mf hp0 hp _ v Row
    ltac:(lia) ltac:(lia) Le Same Ag o Ho).
Qed.

Timeout 300 Print Assumptions copied_row_string_origin.
Timeout 300 Print Assumptions load_copies_string_origin.
