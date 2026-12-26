(** * In-place insertion from the new rows' place on

    [WasmInsRowsCode.ins_tail]: [ins_find] finds how many old rows lie
    below the first new one ([ins_find_run]); the merge of the rest with
    the new rows ([WasmInsRowsMerge.ins_merge_scratch]) is copied back to
    that place, and the header's low-water word becomes at most it
    ([ins_tail_copy_run], [pins_tail_post]). The rows below keep their
    bytes, which is what [GirWasmCarriedIns.pins_post] asks of the rows
    below the word. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Gir GirFacts GirProof WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedHdr GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedOwn
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmRowOrigin
  WasmInsRows WasmInsRowsCopy WasmInsRowsReloc WasmInsRowsOrigin WasmInsRowsHeader
  WasmInsRowsCode WasmInsRowsFinish WasmInsRowsMerge.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation ld := GirWasm.ld.
Local Notation in_bounds := WasmSub.in_bounds.
Set Default Timeout 20.

(** ** The merge splits at a row all earlier ones are below *)

Lemma gmerge_split : forall cmp k (a b : list gv) y b',
  b = y :: b' -> (k <= List.length a)%nat ->
  (forall i x, (i < k)%nat -> nth_error a i = Some x -> cmp x y = Lt) ->
  gmerge cmp a b = firstn k a ++ gmerge cmp (skipn k a) b.
Proof.
  intros cmp k. induction k as [|k IH]; intros a b y b' Eb Hk Low; [reflexivity |].
  destruct a as [|x a]; [cbn in Hk; lia |]. subst b.
  assert (E : cmp x y = Lt) by exact (Low 0%nat x ltac:(lia) eq_refl).
  assert (Head : gmerge cmp (x :: a) (y :: b') = x :: gmerge cmp a (y :: b')).
  { cbn [gmerge]. rewrite E. reflexivity. }
  rewrite Head. cbn [firstn skipn List.app]. f_equal.
  apply (IH a (y :: b') y b' eq_refl); [cbn in Hk; lia |].
  intros i z Hi Ei. exact (Low (S i) z ltac:(lia) Ei).
Qed.

(** ** The search *)

Section Find.
  Variables (M : wmodule) (ts : list gty).
  Let te := YT ts.
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Ft : forallb flat_col ts = true.
  Hypothesis Sz : (0 < szN)%N.
  Hypothesis Sb : (szN < 2 ^ 31)%N.
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Variables (m : mem) (lim : N) (gs : list val) (old : list gv) (y : gv).
  Variables (base ca pb cb X d ea eb r tot hdr : Z).
  Hypothesis Hm : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Hypothesis Hbase : 0 <= base.
  Hypothesis Hold : base + Z.of_nat (List.length old) * sz <= Z.of_N lim.
  Hypothesis Hlen : 2 * Z.of_nat (List.length old) < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.
  Hypothesis Rold : elems (rmem (mem_bytes m) lim te) szN (Z.to_N base) old.
  Hypothesis Ry : rmem (mem_bytes m) lim te (Z.to_N pb) y.

  (** The row before place [k], when there is one, is below the new row. *)
  Definition below_at (k : nat) : Prop :=
    forall x, (0 < k)%nat -> nth_error old (k - 1) = Some x -> row_cmp x y = Lt.

  Definition fl (pr kt lo hi mid : Z) : list val :=
    SL pr ca pb cb X d ea eb kt r tot hdr lo hi mid base.

  Lemma ins_find_loop_run : forall n lo hi pr kt mid F,
    (hi - lo <= n)%nat -> (lo <= hi)%nat -> (hi <= List.length old)%nat ->
    (n + N.to_nat lim + 2 < F)%nat -> below_at lo ->
    exists lo' pr' kt' hi' mid',
      step M (exec F M) (ILoop None (ins_find_loop sz ts))
        (mk_state (fl pr kt (Z.of_nat lo) (Z.of_nat hi) mid) gs m) [] =
      OBranch 0 (mk_state (fl pr' kt' (Z.of_nat lo') hi' mid') gs m) [] /\
      (lo' <= List.length old)%nat /\ below_at lo'.
  Proof.
    assert (Sz0 : 0 < sz) by (unfold sz; lia).
    assert (Sz32 : sz < 2 ^ 32) by (unfold sz; lia).
    assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
    assert (Wbase : wrap I32 base = base) by (apply wrap_small; nia).
    induction n as [|n IH]; intros lo hi pr kt mid F Hn Hlh Hh HF Hlow;
      (assert (Wl : wrap I32 (Z.of_nat lo) = Z.of_nat lo) by (apply wrap_small; lia));
      (assert (Wh : wrap I32 (Z.of_nat hi) = Z.of_nat hi) by (apply wrap_small; lia)).
    - assert (lo = hi) by lia. subst hi.
      exists lo, pr, kt, (Z.of_nat lo), mid. split; [| split; [lia | exact Hlow]].
      cbn [step]. unfold ins_find_loop, fl, SL. gq. rewrite Z.eqb_refl. gq. reflexivity.
    - destruct (Nat.eq_dec lo hi) as [->|Ne].
      { exists hi, pr, kt, (Z.of_nat hi), mid. split; [| split; [lia | exact Hlow]].
        cbn [step]. unfold ins_find_loop, fl, SL. gq. rewrite Z.eqb_refl. gq. reflexivity. }
      set (md := ((lo + hi) / 2)%nat).
      assert (Hmid : (lo <= md < hi)%nat).
      { unfold md. split; [apply Nat.div_le_lower_bound | apply Nat.Div0.div_lt_upper_bound]; lia. }
      assert (Emd : (Z.of_nat lo + Z.of_nat hi) / 2 = Z.of_nat md).
      { unfold md. rewrite Nat2Z.inj_div, Nat2Z.inj_add. reflexivity. }
      assert (Neq : (Z.of_nat lo =? Z.of_nat hi) = false) by (apply Z.eqb_neq; lia).
      assert (Wlh : wrap I32 (Z.of_nat lo + Z.of_nat hi) = Z.of_nat lo + Z.of_nat hi) by (apply wrap_small; lia).
      assert (Wmd : wrap I32 (Z.of_nat md) = Z.of_nat md) by (apply wrap_small; lia).
      assert (W2 : wrap I32 2 = 2) by reflexivity.
      assert (Bmd : Z.of_nat md * sz + sz <= Z.of_nat (List.length old) * sz) by nia.
      assert (Wms : wrap I32 (Z.of_nat md * sz) = Z.of_nat md * sz) by (apply wrap_small; nia).
      set (pr' := base + Z.of_nat md * sz).
      assert (Wpr : wrap I32 (base + Z.of_nat md * sz) = pr') by (apply wrap_small; unfold pr'; nia).
      destruct (nth_error old md) as [x|] eqn:Ex;
        [| apply nth_error_None in Ex; lia].
      assert (Rx : rmem (mem_bytes m) lim te (Z.to_N pr') x).
      { pose proof (elems_nth' _ _ _ _ _ _ Rold Ex) as R0.
        replace (Z.to_N base + N.of_nat md * szN)%N with (Z.to_N pr') in R0; [exact R0 |].
        unfold pr', sz. clear - Hbase. lia. }
      assert (Pre : seq (step M (exec F M))
          [ILocalGet 12; ILocalGet 13; IRel I32 REq; IBrIf 1;
           ILocalGet 12; ILocalGet 13; IBin I32 BAdd; IConst I32 2; IBin I32 BDivU; ILocalSet 14;
           ILocalGet 15; ILocalGet 14; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0]
          (mk_state (fl pr kt (Z.of_nat lo) (Z.of_nat hi) mid) gs m) [] =
        ONormal (mk_state (fl pr' kt (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat md)) gs m) []).
      { unfold fl, SL. gq. rewrite ?Neq. gq. rewrite ?Emd. gq. reflexivity. }
      destruct (rows_cmp ts Ft M Hstr F m lim (fl pr' kt (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat md)) gs []
        pr' pb x y ltac:(lia) Hm H32 ltac:(unfold pr'; nia) Hpb eq_refl eq_refl
        (ex_intro _ kt eq_refl) Rx Ry) as [z Cmp].
      assert (Wmd1 : wrap I32 (Z.of_nat md + 1) = Z.of_nat (S md)).
      { rewrite Nat2Z.inj_succ. unfold Z.succ. apply wrap_small. lia. }
      assert (Body : seq (step M (exec F M)) (ins_find_loop sz ts)
          (mk_state (fl pr kt (Z.of_nat lo) (Z.of_nat hi) mid) gs m) [] =
        OBranch 0 (mk_state (match row_cmp x y with
          | Lt => fl pr' z (Z.of_nat (S md)) (Z.of_nat hi) (Z.of_nat md)
          | _ => fl pr' z (Z.of_nat lo) (Z.of_nat md) (Z.of_nat md) end) gs m) []).
      { change (ins_find_loop sz ts) with
          ([ILocalGet 12; ILocalGet 13; IRel I32 REq; IBrIf 1;
            ILocalGet 12; ILocalGet 13; IBin I32 BAdd; IConst I32 2; IBin I32 BDivU; ILocalSet 14;
            ILocalGet 15; ILocalGet 14; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 0] ++
           cmpb 1 0 2 8 ts :: [IConst I64 0; IRel I64 RLtS;
            IIf None [ILocalGet 14; IConst I32 1; IBin I32 BAdd; ILocalSet 12] [ILocalGet 14; ILocalSet 13];
            IBr 0]).
        rewrite seq_app, Pre.
        remember [IConst I64 0; IRel I64 RLtS;
            IIf None [ILocalGet 14; IConst I32 1; IBin I32 BAdd; ILocalSet 12] [ILocalGet 14; ILocalSet 13];
            IBr 0] as tail eqn:Et.
        cbn [seq]. rewrite Cmp. subst tail. unfold fl, SL. cbn [upd].
        destruct (row_cmp x y); gq; reflexivity. }
      cbn [step]. rewrite Body.
      destruct F as [|F]; [lia |].
      rewrite exec_S. cbn [seq].
      destruct (row_cmp x y) eqn:Ec.
      + destruct (IH lo md pr' z (Z.of_nat md) F ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlow)
          as (l' & p' & k' & h' & m' & E & R & B).
        rewrite E. exists l', p', k', h', m'. split; [reflexivity | exact (conj R B)].
      + destruct (IH (S md) hi pr' z (Z.of_nat md) F ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (l' & p' & k' & h' & m' & E & R & B).
        { intros w _ Ew. replace (S md - 1)%nat with md in Ew by lia. congruence. }
        rewrite E. exists l', p', k', h', m'. split; [reflexivity | exact (conj R B)].
      + destruct (IH lo md pr' z (Z.of_nat md) F ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlow)
          as (l' & p' & k' & h' & m' & E & R & B).
        rewrite E. exists l', p', k', h', m'. split; [reflexivity | exact (conj R B)].
  Qed.
End Find.

(** The search with its setup: afterwards locals 0 and 1 are the old rows
    from [lo] on, local 12 is [lo] and local 15 their address. *)
Lemma ins_find_run : forall M ts m lim gs old y base pb cb X d ea eb kt r tot hdr eX sg c u F,
  let szN := msize (YT ts) in let sz := Z.of_N szN in let ca := Z.of_nat (List.length old) in
  forallb flat_col ts = true -> (0 < szN)%N -> (szN < 2 ^ 31)%N ->
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N -> 0 <= base -> base + ca * sz <= Z.of_N lim ->
  2 * ca < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
  elems (rmem (mem_bytes m) lim (YT ts)) szN (Z.to_N base) old ->
  rmem (mem_bytes m) lim (YT ts) (Z.to_N pb) y ->
  (List.length old + N.to_nat lim + 2 < F)%nat ->
  exists lo kt' sg' c',
    seq (step M (exec F M)) (ins_find sz ts)
      (mk_state (SL base ca pb cb X d ea eb kt r tot hdr eX sg c u) gs m) [] =
    ONormal (mk_state (SL (base + Z.of_nat lo * sz) (Z.of_nat (List.length old - lo)) pb cb X d ea eb
      kt' r tot hdr (Z.of_nat lo) sg' c' (base + Z.of_nat lo * sz)) gs m) [] /\
    (lo <= List.length old)%nat /\
    (forall x, (0 < lo)%nat -> nth_error old (lo - 1) = Some x -> row_cmp x y = Lt).
Proof.
  intros M ts m lim gs old y base pb cb X d ea eb kt r tot hdr eX sg c u F szN sz ca
    Ft Sz Sb Hstr Hm H32 Hbase Hold Hlen Hpb Rold Ry HF.
  assert (Sz0 : 0 < sz) by (unfold sz; lia).
  assert (Sz32 : sz < 2 ^ 32) by (unfold sz; lia).
  assert (Wca : wrap I32 ca = ca) by (apply wrap_small; unfold ca; lia).
  assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
  assert (Wbase : wrap I32 base = base) by (apply wrap_small; unfold ca in *; nia).
  destruct (ins_find_loop_run M ts Ft Sz Sb Hstr m lim gs old y base ca pb cb X d ea eb r tot hdr
    Hm H32 Hbase Hold Hlen Hpb Rold Ry (List.length old) 0 (List.length old) base kt c F
    ltac:(lia) ltac:(lia) ltac:(lia) HF ltac:(intros x H0; lia))
    as (lo & pr' & kt' & hi' & mid' & Loop & Hlo & Low).
  exists lo, kt', hi', mid'. split; [| split; [exact Hlo | exact Low]].
  assert (Pre : seq (step M (exec F M)) ins_find_pre
      (mk_state (SL base ca pb cb X d ea eb kt r tot hdr eX sg c u) gs m) [] =
    ONormal (mk_state (fl base ca pb cb X d ea eb r tot hdr base kt (Z.of_nat 0) ca c) gs m) []).
  { unfold ins_find_pre, fl, SL. gq. reflexivity. }
  unfold ins_find. rewrite seq_app, Pre. cbn [seq]. rewrite step_block. cbn [seq].
  change (Z.of_N (msize (YT ts))) with sz in Loop. fold ca in Loop. rewrite Loop. cbn [block_out bt_arity Nat.leb firstn List.length List.app].
  assert (Wlo : wrap I32 (Z.of_nat lo) = Z.of_nat lo) by (apply wrap_small; lia).
  assert (Wls : wrap I32 (Z.of_nat lo * sz) = Z.of_nat lo * sz) by (apply wrap_small; unfold ca in *; nia).
  assert (Wpl : wrap I32 (base + Z.of_nat lo * sz) = base + Z.of_nat lo * sz) by (apply wrap_small; unfold ca in *; nia).
  assert (Wsub : wrap I32 (ca - Z.of_nat lo) = Z.of_nat (List.length old - lo)).
  { rewrite Nat2Z.inj_sub by exact Hlo. apply wrap_small. unfold ca. lia. }
  unfold ins_find_post, fl, SL. gq. reflexivity.
Qed.

(** With the old rows sorted, all rows below the place are below the new row. *)
Lemma below_place : forall old y k,
  Forall good_row old -> good_row y -> StronglySorted (fun a b => row_cmp a b = Lt) old ->
  (k <= List.length old)%nat ->
  (forall x, (0 < k)%nat -> nth_error old (k - 1) = Some x -> row_cmp x y = Lt) ->
  forall i x, (i < k)%nat -> nth_error old i = Some x -> row_cmp x y = Lt.
Proof.
  intros old y k Go Gy So Hk Low i x Hi Ei.
  destruct (Nat.eq_dec i (k - 1)) as [->|Ne]; [exact (Low x ltac:(lia) Ei) |].
  destruct (nth_error old (k - 1)) as [z|] eqn:Ez; [| apply nth_error_None in Ez; lia].
  assert (Lt1 : row_cmp x z = Lt).
  { assert (Ord : (i < k - 1)%nat) by lia. clear - So Ei Ez Ord. revert i Ei Ord. generalize dependent (k - 1)%nat.
    induction So as [|a l So IH All]; intros q Ez i Ei Ord; [destruct i; discriminate |].
    destruct q as [|q]; [lia |]. cbn [nth_error] in Ez. destruct i as [|i].
    - injection Ei as <-. rewrite Forall_forall in All. apply All. exact (nth_error_In _ _ Ez).
    - exact (IH q Ez i Ei ltac:(lia)). }
  rewrite Forall_forall in Go.
  exact (row_cmp_htrans x z y (Go _ (nth_error_In _ _ Ei)) (Go _ (nth_error_In _ _ Ez)) Gy
    Lt1 (Low z ltac:(lia) eq_refl)).
Qed.

(** ** The merged table: old rows below the place, then the merged tail *)

Lemma ins_old_good : forall m hp j tys tl ws old ins,
  pins_pre m hp j tys tl ws old ins ->
  elems (RowOrigin.good (origin := ins_origin m j tys tl ws old ins)
    (tab_ty tys) m hp m) (msize (tab_ty tys)) (ldN m (tab_hdr j)) old.
Proof.
  intros m hp j tys tl ws old ins Pre.
  destruct Pre as (Ft & Sz & Tl & Tab & Rest).
  unfold ctab in Tab. cbn [rflat hdr arr] in Tab. rewrite N2Z.id in Tab.
  destruct Tab as (Ptr & Hdr & Hb & Cap & Cb & Count & Rb & Rows).
  apply elems_intro. intros i v E. apply RowOrigin.good_self.
  - exact (elems_nth' _ _ _ _ _ _ Rows E).
  - left. exists i. split; [exact E |]. f_equal. apply N.mul_comm.
Qed.

Lemma tys_flat : forall tys : list ty, forallb GirWasm.flat_col tys = true ->
  forallb WasmRows.flat_col (map ty_gty tys) = true.
Proof.
  induction tys as [|t tys IH]; intros H; [reflexivity |].
  apply andb_true_iff in H as [F1 F2]. cbn [map forallb]. rewrite IH by exact F2.
  destruct t; try discriminate; reflexivity.
Qed.

Local Open Scope N_scope.

(** The table once its rows from [k] on are [src]'s: header words written,
    everything below row [k] as before. *)
Theorem pins_tail_post : forall ls gs m hp j tys tl ws old ins mk top src k low,
  arena (V32 (Z.of_N hp) :: gs) m hp ->
  pins_pre (mem_bytes m) hp j tys tl ws old ins ->
  arena (V32 (Z.of_N top) :: gs) mk top -> hp <= top ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  N.of_nat (List.length old + List.length ins) <= Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4) ->
  (k <= List.length old)%nat ->
  gmerge row_cmp old ins = firstn k old ++ gmerge row_cmp (skipn k old) ins ->
  (0 <= low)%Z -> (low <= ld (mem_bytes m) (tab_hdr j + 12) 4)%Z -> (low <= Z.of_nat k)%Z ->
  elems (RowOrigin.good (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mk)) (msize (tab_ty tys)) src
    (gmerge row_cmp (skipn k old) ins) ->
  let mf := mk_mem (pins_header (copy_bytes (mem_bytes mk)
      (ldN (mem_bytes m) (tab_hdr j) + N.of_nat k * msize (tab_ty tys)) src
      (N.of_nat (List.length (gmerge row_cmp (skipn k old) ins)) * msize (tab_ty tys)))
    j (Z.of_nat (List.length (gmerge row_cmp old ins))) low) (mem_pages mk) in
  pins_post (mk_state ls (V32 (Z.of_N hp) :: gs) m) hp j tys old ins
    (mk_state ls (V32 (Z.of_N top) :: gs) mf) /\
  ins_result_copies (mem_bytes m) (mem_bytes mf) hp j tys tl ws old ins.
Proof.
  intros ls gs m hp j tys tl ws old ins mk top src k low Ar Pre Ar1 Grow Sb Fit Hk Split Low0 LowW LowK Copies mf.
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Rest).
  pose proof (pins_result_length _ _ _ _ _ _ _ _ Pre) as Len.
  pose proof (arena_facts _ _ _ Ar) as [Hm [H8 H32]].
  pose proof (arena_facts _ _ _ Ar1) as [Hm1 [H81 H321]].
  set (p := ldN (mem_bytes m) (tab_hdr j)) in *.
  set (cap := Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4)) in *.
  set (sz := msize (tab_ty tys)) in *.
  set (rows := gmerge row_cmp old ins) in *.
  set (part := gmerge row_cmp (skipn k old) ins) in *.
  set (n := List.length rows) in *.
  set (np := List.length part) in *.
  assert (Lf : List.length (firstn k old) = k) by (apply firstn_length_le; exact Hk).
  assert (Np : (k + np = n)%nat).
  { unfold n, np. rewrite Split, length_app, Lf. reflexivity. }
  assert (Nc : N.of_nat n <= cap) by (rewrite Len; exact Fit).
  pose proof Tab as Tab0. unfold ctab in Tab0. cbn [rflat] in Tab0.
  rewrite N2Z.id in Tab0.
  destruct Tab0 as (Ptr & Hdr & Hbound & Cap & Cbound & Count & Rbound & OldRows).
  fold p cap sz in Cbound, Rbound, OldRows.
  assert (Buffer : p + sz * cap <= hp) by (unfold inb in Cbound; exact Cbound).
  assert (N32 : (0 <= Z.of_nat n < 2 ^ 32)%Z).
  { clear - Sz Nc Buffer H32. assert (Nle : N.of_nat n <= sz * cap) by nia. lia. }
  assert (L32 : (0 <= low < 2 ^ 32)%Z).
  { pose proof (ld_range (mem_bytes m) (tab_hdr j + 12) 4) as R.
    change (2 ^ (8 * Z.of_nat 4))%Z with (2 ^ 32)%Z in R. lia. }
  set (dst := p + N.of_nat k * sz) in *.
  set (mc := copy_bytes (mem_bytes mk) dst src (N.of_nat np * sz)).
  assert (Inside : forall x, dst <= x < dst + N.of_nat np * sz -> p <= x < p + sz * cap).
  { intros x Hx. unfold dst in Hx. clear - Hx Np Nc. nia. }
  assert (Mc : forall x, ~ (dst <= x < dst + N.of_nat np * sz) -> mc x = mem_bytes mk x).
  { intros x Hx. unfold mc, copy_bytes.
    destruct (N.leb_spec dst x) as [HD|HD]; destruct (N.ltb_spec x (dst + N.of_nat np * sz)) as [HE|HE];
      cbn [andb]; try reflexivity. exfalso. lia. }
  assert (HdrSame : forall x, tab_hdr j <= x < tab_hdr j + 16 -> mc x = mem_bytes m x).
  { intros x Hx. rewrite Mc; [apply Sb; lia |]. intros B. apply Inside in B. lia. }
  assert (Ld : forall off, off + 4 <= 16 -> ld mc (tab_hdr j + off) 4 = ld (mem_bytes m) (tab_hdr j + off) 4).
  { intros off Ho. apply ld_ext. intros x Hx. apply HdrSame. change (N.of_nat 4) with 4 in Hx. lia. }
  assert (Pmc : ldN mc (tab_hdr j) = p).
  { unfold ldN, p. rewrite <- (N.add_0_r (tab_hdr j)) at 1. rewrite Ld by lia. now rewrite N.add_0_r. }
  assert (Frame : same_below_except hp (ins_write (mem_bytes m) j tys)
    (mem_bytes m) (pins_header mc j (Z.of_nat n) low)).
  { apply pins_header_frame. intros x Hx Out. rewrite Mc; [apply Sb; exact Hx |].
    intros B. apply Out. right. fold p cap sz. exact (Inside x B). }
  destruct (pins_header_words mc j (Z.of_nat n) low N32 L32) as (Pw & Cw & Kw & Lw).
  rewrite Pmc in Pw. rewrite Ld in Kw by lia.
  assert (Mf : mem_bytes mf = pins_header mc j (Z.of_nat n) low) by reflexivity.
  assert (MfBuf : forall x, p <= x < p + sz * cap -> mem_bytes mf x = mc x).
  { intros x Hx. rewrite Mf. apply (pins_header_buffer (mem_bytes m) mc j tys (Z.of_nat n) low x Disj).
    fold p cap sz. exact Hx. }
  assert (MfLow : forall x, p <= x < p + N.of_nat k * sz -> mem_bytes mf x = mem_bytes m x).
  { intros x Hx. assert (Bk : N.of_nat k * sz <= sz * cap) by (clear - Np Nc; nia).
    rewrite MfBuf by lia. rewrite Mc by (unfold dst; lia). apply Sb. lia. }
  assert (ResultCopies : elems (RowOrigin.good
    (origin := ins_origin (mem_bytes m) j tys tl ws old ins)
    (tab_ty tys) (mem_bytes m) hp (mem_bytes mf)) sz p rows).
  { rewrite Split. apply elems_app.
    - eapply RowOrigin.elems_good_frame.
      + apply elems_intro. intros i v E.
        assert (Ik : (i < k)%nat) by (rewrite <- Lf; apply nth_error_Some; congruence).
        rewrite nth_error_firstn in E. rewrite (proj2 (Nat.ltb_lt i k) Ik) in E.
        exact (elems_nth' _ _ _ _ _ _ (ins_old_good _ _ _ _ _ _ _ _ Pre) E).
      + intros x Hx. rewrite Lf in Hx. exact (MfLow x Hx).
    - rewrite Lf. fold dst. eapply RowOrigin.elems_good_frame.
      + exact (RowOrigin.elems_good_copy (tab_ty tys) (mem_bytes m) hp
          (mem_bytes mk) part src dst (N.of_nat np * sz) Copies eq_refl).
      + intros x Hx. apply MfBuf. apply Inside. exact Hx. }
  assert (Flat : forallb WasmRows.flat_col (map ty_gty tys) = true) by exact (tys_flat tys Ft).
  assert (NewRows : elems (rmem (mem_bytes mf) top (tab_ty tys)) sz p rows).
  { apply elems_intro. intros i v Ei.
    assert (Hi : (i < n)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ ResultCopies Ei) as [s0 [Row [Origin Copy]]].
    apply (rY_rmem (tab_ty tys) hp hp).
    apply (pins_row_relocF hp hp (mem_bytes m) (mem_bytes mf) hp top j tys s0 _ v Flat Grow).
    - rewrite Mf. exact Frame.
    - exact (rmem_rY_below (tab_ty tys) hp hp _ hp s0 v (N.le_refl _) Row).
    - exact (ins_origin_safe _ _ _ _ _ _ _ _ _ _ Pre Origin).
    - exact Copy.
    - fold sz. clear - Hi Nc Buffer Grow. nia.
    - unfold outs. lia. }
  split.
  - exists top. split.
    + apply (arena_pages _ mk); [exact Ar1 | reflexivity].
    + split; [exact Grow |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact Frame |]. split.
      * unfold ctab. cbn [rflat s_mem hdr arr]. rewrite N2Z.id, Mf, Pw, Cw, Kw.
        fold rows n sz p cap.
        split; [exact Ptr |]. split; [exact Hdr |]. split; [unfold inb in *; lia |].
        split; [unfold cap in Nc; lia |]. split; [unfold inb; fold p cap sz; lia |].
        split; [split; [reflexivity | lia] |].
        split; [unfold inb; fold p sz; clear - Nc Buffer Grow; nia |]. exact NewRows.
      * split; [exact (pins_result_sorted _ _ _ _ _ _ _ _ Pre) |].
        cbn [s_mem]. fold cap p sz.
        rewrite (proj2 (N.leb_le _ _) Fit), Mf, Pw, Kw, Lw.
        split; [reflexivity |]. split; [reflexivity |]. split; [lia |].
        intros x Hx. rewrite <- Mf. apply MfLow. clear - Hx Low0 LowK.
        assert (Z.to_N low <= N.of_nat k) by lia. nia.
  - unfold ins_result_copies. rewrite Mf, Pw. exact ResultCopies.
Qed.

(** No new row: the table as it is. *)
Lemma pins_none_post : forall ls gs m hp j tys tl ws old mk top,
  pins_pre (mem_bytes m) hp j tys tl ws old [] ->
  arena (V32 (Z.of_N top) :: gs) mk top -> hp <= top ->
  same_below hp (mem_bytes m) (mem_bytes mk) ->
  pins_post (mk_state ls (V32 (Z.of_N hp) :: gs) m) hp j tys old []
    (mk_state ls (V32 (Z.of_N top) :: gs) mk) /\
  ins_result_copies (mem_bytes m) (mem_bytes mk) hp j tys tl ws old [].
Proof.
  intros ls gs m hp j tys tl ws old mk top Pre Ar1 Grow Sb.
  assert (Same : gmerge row_cmp old [] = old) by (destruct old; reflexivity).
  pose proof Pre as (Ft & Sz & Tl & Tab & Hb & Disj & Input & Payloads & So & Si & Sem & Low & Rest).
  pose proof Tab as Tab0. unfold ctab in Tab0. cbn [rflat hdr arr] in Tab0. rewrite N2Z.id in Tab0.
  destruct Tab0 as (Ptr & Hdr & Hbound & Cap & Cbound & Count & Rbound & OldRows).
  unfold inb in Cbound, Rbound.
  assert (Ld : forall off, off + 4 <= 16 ->
    ld (mem_bytes mk) (tab_hdr j + off) 4 = ld (mem_bytes m) (tab_hdr j + off) 4).
  { intros off Ho. apply ld_ext. intros x Hx. apply Sb. change (N.of_nat 4) with 4 in Hx. lia. }
  assert (P0 : ldN (mem_bytes mk) (tab_hdr j) = ldN (mem_bytes m) (tab_hdr j)).
  { unfold ldN. rewrite <- (N.add_0_r (tab_hdr j)). now rewrite Ld by lia. }
  split.
  - exists top. split; [exact Ar1 |]. split; [exact Grow |]. split; [reflexivity |]. split; [reflexivity |].
    cbn [s_mem]. rewrite Same.
    split; [intros x Hx _; exact (Sb x Hx) |].
    split; [exact (ctab_mono _ _ _ _ _ _ _ (conj Sb Grow) Tab) |].
    split; [exact So |].
    cbn [List.length]. rewrite Nat.add_0_r.
    assert (CapN : N.of_nat (List.length old) <= Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4)) by (clear - Cap; lia).
    rewrite (proj2 (N.leb_le _ _) CapN), P0, !Ld by lia.
    split; [reflexivity |]. split; [reflexivity |]. split; [lia |].
    intros x Hx. apply Sb.
    assert (Z.to_N (ld (mem_bytes m) (tab_hdr j + 12) 4) <= Z.to_N (ld (mem_bytes m) (tab_hdr j + 8) 4)) by lia.
    clear - Hx Cbound H. nia.
  - unfold ins_result_copies. rewrite Same, P0.
    eapply RowOrigin.elems_good_frame; [exact (ins_old_good _ _ _ _ _ _ _ _ Pre) |].
    intros x Hx. apply Sb. clear - Hx Rbound. nia.
Qed.

Local Open Scope Z_scope.

(** ** The copy back and the header *)

Lemma ins_tail_copy_run : forall M F m gs j pa ca pb cb out d ea eb kt r tot lo sg c base sz lw,
  (tab_hdr j + 16 <= mem_size m)%N -> (tab_hdr j < 2 ^ 32)%N ->
  0 <= ca -> 0 <= cb -> 0 <= lo -> lo + ca + cb < 2 ^ 32 -> 0 < sz < 2 ^ 32 ->
  0 <= base < 2 ^ 32 -> 0 <= out < 2 ^ 32 -> 0 <= (ca + cb) * sz < 2 ^ 32 -> 0 <= lw < 2 ^ 32 ->
  let mc := copy_bytes (mem_bytes m) (Z.to_N base) (Z.to_N out) (Z.to_N ((ca + cb) * sz)) in
  ld mc (tab_hdr j + 12) 4 = lw ->
  (Z.to_N base + Z.to_N ((ca + cb) * sz) <= mem_size m)%N ->
  (Z.to_N out + Z.to_N ((ca + cb) * sz) <= mem_size m)%N ->
  seq (step M (exec F M)) (ins_tail_copy sz)
    (mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) lo sg c base) gs m) [] =
  ONormal (mk_state (SL (Z.of_N (tab_hdr j)) (lo + ca + cb) (Z.min lo lw) cb out d ea eb kt r tot
      (Z.of_N (tab_hdr j)) lo sg c base) gs
    (mk_mem (pins_header mc j (lo + ca + cb) (Z.min lo lw)) (mem_pages m)))
    [V32 (Z.of_N (tab_hdr j))].
Proof.
  intros M F m gs j pa ca pb cb out d ea eb kt r tot lo sg c base sz lw
    Hm H32 Ca Cb Lo Sum Sz B O Tot Lw mc Load Bd Bs.
  assert (Wa : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wb : wrap I32 cb = cb) by (apply wrap_small; lia).
  assert (Wl : wrap I32 lo = lo) by (apply wrap_small; lia).
  assert (W : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap_small; lia).
  assert (Ws : wrap I32 (ca + cb) = ca + cb) by (apply wrap_small; lia).
  assert (Wla : wrap I32 (lo + ca) = lo + ca) by (apply wrap_small; lia).
  assert (Wlab : wrap I32 (lo + ca + cb) = lo + ca + cb) by (apply wrap_small; lia).
  assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
  assert (Wtot : wrap I32 ((ca + cb) * sz) = (ca + cb) * sz) by (apply wrap_small; lia).
  assert (Wba : wrap I32 base = base) by (apply wrap_small; lia).
  assert (Wo : wrap I32 out = out) by (apply wrap_small; lia).
  assert (Wlw : wrap I32 lw = lw) by (apply wrap_small; lia).
  assert (B12 : in_bounds (mk_mem mc (mem_pages m)) (tab_hdr j + 12) 4 = true)
    by (apply N.leb_le; unfold mem_size in *; cbn [mem_pages]; lia).
  assert (BD : in_bounds m (Z.to_N base) (Z.to_N ((ca + cb) * sz)) = true) by (apply N.leb_le; exact Bd).
  assert (BS : in_bounds m (Z.to_N out) (Z.to_N ((ca + cb) * sz)) = true) by (apply N.leb_le; exact Bs).
  assert (Split : ins_tail_copy sz =
    [ILocalGet 15; ILocalGet 4;
     ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul; IMemCopy] ++
    [ILocalGet 12; ILocalGet 1; IBin I32 BAdd; ILocalGet 3; IBin I32 BAdd; ILocalSet 1;
     ILocalGet 12; ILocalGet 11; ILoad I32 None 12;
     ILocalGet 12; ILocalGet 11; ILoad I32 None 12; IRel I32 RLtU; ISelect; ILocalSet 2;
     ILocalGet 11; ILocalSet 0] ++ pins_header_code) by reflexivity.
  assert (Copy : seq (step M (exec F M))
      [ILocalGet 15; ILocalGet 4;
       ILocalGet 1; ILocalGet 3; IBin I32 BAdd; IConst I32 sz; IBin I32 BMul; IMemCopy]
      (mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) lo sg c base) gs m) [] =
    ONormal (mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) lo sg c base) gs
      (mk_mem mc (mem_pages m))) []).
  { unfold SL. ig. reflexivity. }
  rewrite Split, seq_app, Copy, seq_app. clearbody mc.
  assert (Words : seq (step M (exec F M))
      [ILocalGet 12; ILocalGet 1; IBin I32 BAdd; ILocalGet 3; IBin I32 BAdd; ILocalSet 1;
       ILocalGet 12; ILocalGet 11; ILoad I32 None 12;
       ILocalGet 12; ILocalGet 11; ILoad I32 None 12; IRel I32 RLtU; ISelect; ILocalSet 2;
       ILocalGet 11; ILocalSet 0]
      (mk_state (SL pa ca pb cb out d ea eb kt r tot (Z.of_N (tab_hdr j)) lo sg c base) gs
        (mk_mem mc (mem_pages m))) [] =
    ONormal (mk_state (SL (Z.of_N (tab_hdr j)) (lo + ca + cb) (Z.min lo lw) cb out d ea eb kt r tot
      (Z.of_N (tab_hdr j)) lo sg c base) gs (mk_mem mc (mem_pages m))) []).
  { assert (Er : eval_rel I32 RLtU lo lw = (lo <? lw)) by reflexivity.
    unfold SL. ig. rewrite Load. ig. rewrite Er.
    destruct (Z.ltb_spec lo lw) as [L|L]; ig;
      [rewrite (Z.min_l lo lw) by lia | rewrite (Z.min_r lo lw) by lia]; reflexivity. }
  rewrite Words. unfold SL.
  exact (pins_header_run M (exec F M) j (lo + ca + cb) (Z.min lo lw)
    [V32 cb; V32 out; V32 d; V32 ea; V32 eb; V32 kt; V64 r; V64 tot;
     V32 (Z.of_N (tab_hdr j)); V32 lo; V32 sg; V32 c; V32 base] gs
    (mk_mem mc (mem_pages m)) [] Hm H32 ltac:(lia) ltac:(lia)).
Qed.

Timeout 300 Print Assumptions gmerge_split.
Timeout 300 Print Assumptions ins_find_run.
Timeout 300 Print Assumptions pins_tail_post.
Timeout 300 Print Assumptions pins_none_post.
Timeout 300 Print Assumptions ins_tail_copy_run.
