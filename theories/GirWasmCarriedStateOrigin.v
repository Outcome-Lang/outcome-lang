(** * Allocation origins for replacement-state tables

    These are companions of the concrete sort and merge calls. A value
    contract alone cannot show that an array's own string payloads avoid
    its row buffer. The companions retain the pre-call memory and top,
    including when PArr subsequently keeps a vector's descriptor. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedLoadOwn GirWasmCarriedLoadCopy
  GirWasmCarriedSuffixTab GirWasmTick GirWasmCarriedScan
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmRowOrigin WasmOrigin GirWasmMem
  WasmSortCall WasmArrList.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** Reading a copied string descriptor recovers the payload's bound in
    the source memory. Padding need not be part of rmem: the descriptor's
    eight bytes are bounded by the string field itself. *)
Lemma copied_row_payload_before : forall tys m0 m hp0 dst v
    (origin : N -> gv -> Prop),
  RowOrigin.good (origin := origin) (tab_ty tys) m0 hp0 m dst v ->
  forall o, In o (str_offs tys) ->
    ldN m (dst + o) + Z.to_N (ld m (dst + o + 4) 4) <= hp0.
Proof.
  intros tys m0 m hp0 dst v origin (src & R & O & Copy) o Ho.
  pose proof (rmem_rY_below (tab_ty tys) hp0 hp0 m0 hp0 src v ltac:(lia) R) as F.
  destruct (row_string_field _ _ _ _ _ _ _ _ F Ho)
    as [txt [[Ib [[Str Eq] Len]] [_ Payload]]].
  pose proof (str_offs_bound tys o Ho) as Off. fold (tab_ty tys) in Off.
  unfold inb in Ib, Str.
  assert (Bytes : forall j, j < 8 -> m (dst + o + j) = m0 (src + o + j)).
  { intros j Hj. rewrite <- !N.add_assoc. apply Copy; lia. }
  assert (E0 : ldN m (dst + o) = ldN m0 (src + o)).
  { unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Bytes; lia. }
  assert (E4 : ld m (dst + o + 4) 4 = ld m0 (src + o + 4) 4).
  { apply ld_shift. intros j Hj.
    replace (dst + o + 4 + j) with (dst + o + (4 + j)) by lia.
    replace (src + o + 4 + j) with (src + o + (4 + j)) by lia.
    apply Bytes; lia. }
  rewrite E0, E4, Len, ZN_nat. exact Str.
Qed.

Lemma copied_array_payloads_out : forall tys m0 m hp0 p c rows
    (origin : N -> gv -> Prop),
  hp0 <= Z.to_N p ->
  elems (RowOrigin.good (origin := origin) (tab_ty tys) m0 hp0 m)
    (msize (tab_ty tys)) (Z.to_N p) rows ->
  arr_payloads_out m tys p c (List.length rows).
Proof.
  intros tys m0 m hp0 p c rows origin Fresh Copies.
  unfold arr_payloads_out. intros i o x Hi Ho. cbv zeta. intros Hx.
  destruct (nth_error rows i) as [v|] eqn:Ev; [| apply nth_error_None in Ev; lia].
  pose proof (elems_nth' _ _ _ _ _ _ Copies Ev) as Copy.
  pose proof (copied_row_payload_before tys m0 m hp0 _ v origin Copy o Ho) as Bound.
  replace (N.of_nat i * msize (tab_ty tys)) with (msize (tab_ty tys) * N.of_nat i) in Bound
    by apply N.mul_comm.
  left; lia.
Qed.

(** A normal result at any fuel equals the sufficiently fueled origin
    theorem's result. Thus callers need no guessed fuel lower bound. *)
Theorem sortrows_normal_origin : forall M ts k s st hp pl rows F sf stf,
  forallb WasmRows.flat_col ts = true ->
  0 < msize (YT ts) -> msize (YT ts) < 2 ^ 31 ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_sortrows ts) ->
  arena (s_globals s) (s_mem s) hp -> (0 <= pl < 2 ^ 32)%Z ->
  cells (rmem (mem_bytes (s_mem s)) hp (YT ts))
    (mem_bytes (s_mem s)) hp (Z.to_N pl) rows ->
  step M (exec F M) (ICall k) s (V32 pl :: st) = ONormal sf stf ->
  exists hp' p cnt,
    s_locals sf = s_locals s /\
    s_globals sf = V32 (Z.of_N hp') :: tl (s_globals s) /\
    stf = V32 cnt :: V32 p :: st /\
    arena (s_globals sf) (s_mem sf) hp' /\ hp <= hp' /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) /\
    rflat (mem_bytes (s_mem sf)) hp' (YV (YT ts)) [V32 p; V32 cnt]
      (GL (sort_dedup Gir.row_cmp rows)) /\
    hp <= Z.to_N p /\
    Z.to_N p + msize (YT ts) * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good
      (origin := list_origin (mem_bytes (s_mem s)) (Z.to_N pl) rows)
      (YT ts) (mem_bytes (s_mem s)) hp (mem_bytes (s_mem sf)))
      (msize (YT ts)) (Z.to_N p) (sort_dedup Gir.row_cmp rows).
Proof.
  intros M ts k [locs gs m] st hp pl rows F sf stf
    Flat Pos Small Str Alloc Fn Ar Ptr Cells Run.
  cbn [s_globals s_locals s_mem] in *.
  destruct Ar as (tail & Egs & Ar). subst gs.
  assert (Arena : arena (V32 (Z.of_N hp) :: tail) m hp) by (exists tail; auto).
  set (fuel := Nat.max F (2 * List.length rows + big + 40)).
  assert (Run' : step M (exec fuel M) (ICall k)
    (mk_state locs (V32 (Z.of_N hp) :: tail) m) (V32 pl :: st) = ONormal sf stf).
  { rewrite (step_mono F fuel) by (unfold fuel; lia || (rewrite Run; discriminate)). exact Run. }
  destruct (sortrows_call_origin M ts k locs tail m hp pl rows st fuel
    Flat Pos Small Str Alloc Fn Arena Ptr Cells ltac:(unfold fuel; lia))
    as [Trap | (m' & hp' & p & cnt & Result & Ar' & Grow & Same & Value & Fresh & Copies)].
  - rewrite Run' in Trap; discriminate.
  - rewrite Run' in Result. injection Result as -> ->.
    exists hp', p, cnt. cbn [s_locals s_globals s_mem tl].
    do 3 (split; [reflexivity |]).
    split; [exact Ar' |]. split; [exact Grow |]. split; [exact Same |].
    split; [exact Value |]. split; [exact Fresh |]. split; [| exact Copies].
    destruct Value as (_ & _ & [Count _] & Bound & _).
    unfold inb in Bound. rewrite Count, ZN_nat. exact Bound.
Qed.

Theorem mergev_normal_origin : forall M minus ts k s st hp pa ca a pb cb b F sf stf,
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_mergev minus ts) ->
  forallb WasmRows.flat_col ts = true ->
  0 < msize (YT ts) -> msize (YT ts) < 2 ^ 32 ->
  arena (s_globals s) (s_mem s) hp ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pa; V32 ca] (GL a) ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pb; V32 cb] (GL b) ->
  step M (exec F M) (ICall k) s (rev ([V32 pa; V32 ca] ++ [V32 pb; V32 cb]) ++ st) =
    ONormal sf stf ->
  exists hp' cnt,
    s_locals sf = s_locals s /\
    s_globals sf = V32 (Z.of_N hp') :: tl (s_globals s) /\
    stf = rev [V32 (Z.of_N hp); V32 cnt] ++ st /\
    arena (s_globals sf) (s_mem sf) hp' /\ hp <= hp' /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) /\
    rflat (mem_bytes (s_mem sf)) hp' (YV (YT ts))
      [V32 (Z.of_N hp); V32 cnt] (GL (gm minus a b)) /\
    hp + msize (YT ts) * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good
      (origin := merge_origin (msize (YT ts)) (Z.to_N pa) a (Z.to_N pb) b)
      (YT ts) (mem_bytes (s_mem s)) hp (mem_bytes (s_mem sf)))
      (msize (YT ts)) hp (gm minus a b).
Proof.
  intros M minus ts k s st hp pa ca a pb cb b F sf stf
    Str Alloc Fn Flat Pos Small Ar A B Run.
  set (fuel := Nat.max F (List.length a + List.length b + N.to_nat hp + 6)).
  assert (Run' : step M (exec fuel M) (ICall k) s
    (rev ([V32 pa; V32 ca] ++ [V32 pb; V32 cb]) ++ st) = ONormal sf stf).
  { rewrite (step_mono F fuel) by (unfold fuel; lia || (rewrite Run; discriminate)). exact Run. }
  destruct (mergev_call_origin M minus ts k s st hp pa ca a pb cb b
    Str Alloc Fn Flat Pos Small Ar A B fuel ltac:(unfold fuel; lia))
    as [Trap | (m' & hp' & cnt & Result & Ar' & Grow & Same & Value & Copies)].
  - rewrite Run' in Trap; discriminate.
  - rewrite Run' in Result. injection Result as -> ->.
    exists hp', cnt. cbn [s_locals s_globals s_mem].
    do 3 (split; [reflexivity |]).
    split; [exact Ar' |]. split; [exact Grow |]. split; [exact Same |].
    split; [exact Value |]. split.
    + destruct Value as (_ & _ & [Count _] & Bound & _).
      unfold inb in Bound. rewrite N2Z.id in Bound. rewrite Count, ZN_nat. exact Bound.
    + apply elems_intro. intros j v Ev.
      destruct (Copies j v Ev) as (src & Origin & R & Bound & Copy).
      exists src. split; [exact R |]. split; [exact Origin |]. intros i Hi _. apply Copy; exact Hi.
Qed.

Timeout 300 Print Assumptions copied_array_payloads_out.
Timeout 300 Print Assumptions sortrows_normal_origin.
Timeout 300 Print Assumptions mergev_normal_origin.
