(** * Argument addresses retained by the row-copy companions *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm
  WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmPairs
  WasmCopy WasmRowOrigin WasmMergeOrigin GirWasmProof.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition array_origin (sz p : N) (l : list gv) (src : N) (v : gv) : Prop :=
  exists j, nth_error l j = Some v /\ src = (p + N.of_nat j * sz)%N.

Fixpoint cell_addr (m : N -> byte) (p : N) (j : nat) : N :=
  match j with O => p | S j' => cell_addr m (ldN m p) j' end.

Definition list_origin (m : N -> byte) (p : N) (l : list gv) (src : N) (v : gv) : Prop :=
  exists j, nth_error l j = Some v /\ src = (cell_addr m p j + payload)%N.

Lemma elems_array_origin : forall sz p l, elems (array_origin sz p l) sz p l.
Proof.
  intros sz p l. apply elems_intro. intros j v E. exists j. auto.
Qed.

Lemma cells_nth_origin : forall R m lim l p j v,
  cells R m lim p l -> nth_error l j = Some v ->
  R (cell_addr m p j + payload)%N v.
Proof.
  intros R m lim l. induction l as [|x l IH]; intros p [|j] v H E;
    cbn [nth_error] in E; try discriminate.
  - injection E as <-. exact (proj1 (proj2 (proj2 H))).
  - destruct H as [_ [_ [_ H]]]. exact (IH _ j v H E).
Qed.

Lemma cells_intro_origin : forall R Q m lim l p,
  cells Q m lim p l ->
  (forall j v, nth_error l j = Some v -> R (cell_addr m p j + payload)%N v) ->
  cells R m lim p l.
Proof.
  intros R Q m lim l. induction l as [|x l IH]; intros p H O; [exact H |].
  destruct H as [Hp [Hi [Hx H]]]. split; [exact Hp |]. split; [exact Hi |].
  split; [exact (O 0%nat x eq_refl) |].
  apply (IH _ H). intros j v E. exact (O (S j) v E).
Qed.

Lemma cells_list_origin : forall R m lim p l, cells R m lim p l ->
  cells (list_origin m p l) m lim p l.
Proof.
  intros R m lim p l H. apply (cells_intro_origin _ R _ _ _ _ H).
  intros j v E. exists j. auto.
Qed.

(** Padding need not be below [hp] in [rmem]. The call companions retain
    equality on all source bytes below [hp]; this includes every field
    read. Full row bounds recover the unconditional byte-copy statement. *)
Lemma good_full_copy : forall origin te m hp m' dst v,
  RowOrigin.good (origin := origin) te m hp m' dst v ->
  (forall src x, origin src x -> (src + msize te <= hp)%N) ->
  exists src, origin src v /\ rmem m hp te src v /\ (src + msize te <= hp)%N /\
    forall i, (i < msize te)%N -> m' (dst + i)%N = m (src + i)%N.
Proof.
  intros origin te m hp m' dst v [src [R [O B]]] H.
  exists src. split; [exact O |]. split; [exact R |].
  pose proof (H _ _ O) as Hb. split; [exact Hb |].
  intros i Hi. apply B; lia.
Qed.

Theorem sortrows_call_origin : forall M ts k locs g' m hp pl l st F,
  forallb flat_col ts = true -> (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) k = Some (f_sortrows ts) ->
  arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
  cells (rmem (mem_bytes m) hp (YT ts)) (mem_bytes m) hp (Z.to_N pl) l ->
  (2 * List.length l + big + 40 <= F)%nat ->
  step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
  exists m' hp' p cnt,
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
    arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\
    same_below hp (mem_bytes m) (mem_bytes m') /\
    rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (sort_dedup row_cmp l)) /\
    (hp <= Z.to_N p)%N /\
    elems (RowOrigin.good (origin := list_origin (mem_bytes m) (Z.to_N pl) l)
      (YT ts) (mem_bytes m) hp (mem_bytes m')) (msize (YT ts)) (Z.to_N p) (sort_dedup row_cmp l).
Proof.
  intros M ts k locs g' m hp pl l st F Hts Hsz Hszb Hstr H0 Hk Har Hpl Hc HF.
  exact (RowOrigin.sortv_run M (YT ts) (cmpb 1 0 2 8 ts) row_cmp Hsz Hszb (msize_YT_mod8 ts)
    (rows_cmp ts Hts M Hstr) (rows_reloc ts Hts)
    good_row GirProof.row_cmp_heq GirProof.row_cmp_hrefl GirProof.row_cmp_hanti GirProof.row_cmp_htrans (rows_good ts Hts)
    k locs g' m hp pl l st F H0 Hk Har Hpl Hc (cells_list_origin _ _ _ _ _ Hc) HF).
Qed.

Theorem sortpairs_call_origin : forall M kts vt k locs g' m hp pl l st F,
  forallb flat_col kts = true -> flat_val vt = true ->
  (0 < msize (YT [YT kts; vt]))%N -> (msize (YT [YT kts; vt]) < 2 ^ 31)%N ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) k = Some (f_sortpairs kts vt) ->
  arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
  cells (rmem (mem_bytes m) hp (YT [YT kts; vt])) (mem_bytes m) hp (Z.to_N pl) l ->
  (2 * List.length l + big + 40 <= F)%nat ->
  step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
  exists m' hp' p cnt,
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
    arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\
    same_below hp (mem_bytes m) (mem_bytes m') /\
    rflat (mem_bytes m') hp' (YV (YT [YT kts; vt])) [V32 p; V32 cnt] (GL (sort_dedup pair_cmp l)) /\
    (hp <= Z.to_N p)%N /\
    elems (RowOrigin.good (origin := list_origin (mem_bytes m) (Z.to_N pl) l)
      (YT [YT kts; vt]) (mem_bytes m) hp (mem_bytes m')) (msize (YT [YT kts; vt]))
      (Z.to_N p) (sort_dedup pair_cmp l).
Proof.
  intros M kts vt k locs g' m hp pl l st F Hkt Hv Hsz Hszb Hstr H0 Hk Har Hpl Hc HF.
  exact (RowOrigin.sortv_run M (YT [YT kts; vt]) (pcmpb 1 0 2 8 kts vt) pair_cmp Hsz Hszb (msize_YT_mod8 _)
    (pairs_cmp kts vt Hkt Hv M Hstr) (pairs_reloc kts vt Hkt Hv)
    good_pair pair_heq pair_hrefl pair_hanti pair_htrans (pairs_good kts vt Hkt Hv)
    k locs g' m hp pl l st F H0 Hk Har Hpl Hc (cells_list_origin _ _ _ _ _ Hc) HF).
Qed.


Definition merge_origin (sz pa : N) (a : list gv) (pb : N) (b : list gv) (src : N) (v : gv) : Prop :=
  array_origin sz pa a src v \/ array_origin sz pb b src v.

Lemma array_origin_bound : forall R sz hp p c l, arr R sz hp p c l ->
  forall src v, array_origin sz p l src v -> (src + sz <= hp)%N.
Proof.
  intros R sz hp p c l [_ [Hb _]] src v [j [E ->]]. unfold inb in Hb.
  assert (Hj : (j < List.length l)%nat) by (apply nth_error_Some; congruence).
  nia.
Qed.

Lemma crow_full_copy : forall origin m hp ts m' dst v,
  MergeOrigin.crow (origin := origin) m hp ts m' dst v ->
  (forall src x, origin src x -> (src + msize (YT ts) <= hp)%N) ->
  exists src, origin src v /\ rmem m hp (YT ts) src v /\ (src + msize (YT ts) <= hp)%N /\
    forall i, (i < msize (YT ts))%N -> m' (dst + i)%N = m (src + i)%N.
Proof.
  intros origin m hp ts m' dst v [src [[R O] B]] H.
  exists src. split; [exact O |]. split; [exact R |].
  pose proof (H _ _ O) as Hb. split; [exact Hb |]. intros i Hi. apply B; lia.
Qed.

Theorem mergev_call_origin : forall M minus ts k s st hp pa ca a pb cb b,
  nth_error (wm_funcs M) 1 = Some f_strcmp -> nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  nth_error (wm_funcs M) k = Some (f_mergev minus ts) ->
  forallb flat_col ts = true -> (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 32)%N ->
  arena (s_globals s) (s_mem s) hp ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pa; V32 ca] (GL a) ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pb; V32 cb] (GL b) ->
  forall F, (List.length a + List.length b + N.to_nat hp + 6 <= F)%nat ->
  step M (exec F M) (ICall k) s (rev ([V32 pa; V32 ca] ++ [V32 pb; V32 cb]) ++ st) = OTrap \/
  exists m' hp' cnt,
    step M (exec F M) (ICall k) s (rev ([V32 pa; V32 ca] ++ [V32 pb; V32 cb]) ++ st) =
      ONormal (mk_state (s_locals s) (V32 (Z.of_N hp') :: tl (s_globals s)) m')
        (rev [V32 (Z.of_N hp); V32 cnt] ++ st) /\
    arena (V32 (Z.of_N hp') :: tl (s_globals s)) m' hp' /\
    (hp <= hp')%N /\ same_below hp (mem_bytes (s_mem s)) (mem_bytes m') /\
    rflat (mem_bytes m') hp' (YV (YT ts)) [V32 (Z.of_N hp); V32 cnt] (GL (gm minus a b)) /\
    forall j v, nth_error (gm minus a b) j = Some v ->
      exists src, merge_origin (msize (YT ts)) (Z.to_N pa) a (Z.to_N pb) b src v /\
        rmem (mem_bytes (s_mem s)) hp (YT ts) src v /\ (src + msize (YT ts) <= hp)%N /\
        forall i, (i < msize (YT ts))%N ->
          mem_bytes m' (hp + N.of_nat j * msize (YT ts) + i)%N = mem_bytes (s_mem s) (src + i)%N.
Proof.
  intros M minus ts k s st hp pa ca a pb cb b Hstr H0 Hk Hts Hsz Hszb Har A B F HF.
  set (O := merge_origin (msize (YT ts)) (Z.to_N pa) a (Z.to_N pb) b).
  assert (Oa : elems O (msize (YT ts)) (Z.to_N pa) a).
  { apply elems_intro. intros j v E. left. exists j. auto. }
  assert (Ob : elems O (msize (YT ts)) (Z.to_N pb) b).
  { apply elems_intro. intros j v E. right. exists j. auto. }
  destruct (MergeOrigin.mergev_run_origin M minus ts k s st hp pa ca a pb cb b
    Hstr H0 Hk Hts Hsz Hszb Har A B Oa Ob F HF)
    as [Et | [m' [hp' [cnt [Eo [Ar [Hh [Sb [Rf Rc]]]]]]]]]; [left; exact Et |].
  right. exists m', hp', cnt. split; [exact Eo |]. split; [exact Ar |].
  split; [exact Hh |]. split; [exact Sb |]. split; [exact Rf |].
  intros j v E. apply (crow_full_copy O _ _ _ _ _ _ (elems_nth' _ _ _ _ _ _ Rc E)).
  intros src x [O1 | O2].
  - exact (array_origin_bound _ _ _ _ _ _ (proj2 (proj2 A)) _ _ O1).
  - exact (array_origin_bound _ _ _ _ _ _ (proj2 (proj2 B)) _ _ O2).
Qed.

Timeout 300 Print Assumptions mergev_call_origin.

Timeout 300 Print Assumptions cells_nth_origin.
Timeout 300 Print Assumptions good_full_copy.
Timeout 300 Print Assumptions sortrows_call_origin.
Timeout 300 Print Assumptions sortpairs_call_origin.
