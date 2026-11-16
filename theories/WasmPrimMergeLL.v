(** * WasmPrimMergeLL: row merges on rows with list columns, proved

    The generator's step merges a view's carried table with the view's
    sorted new rows ([PMergeRows]/[PMinusRows] on two vectors), and a
    state relation's table with the tick's input rows (a vector and a
    list). For rows with list columns (a [collect] view, rows like
    [(int, list<int>)]) these are the merges of [WasmMergeV] and
    [WasmPrimMergeL] on [WasmRowsList.cmpbL]:

    - [f_mergevvL minus ts]: two vectors, [WasmPrimMergeL.mg]'s code with
      [cmpbL] ([mgL]); parameters (pa, ca, pb, cb) are the merge's locals
      0-3 directly;
    - [f_mergevlL]/[f_mergelvL]: a vector and a list, the list copied to
      an array first ([WasmPrimMergeL.l2a]), then [mgL].

    The run lemmas are [WasmPrimMergeL]'s with [rowsL_cmp] and
    [rowsL_reloc] for the flat comparison and relocation; the footprint
    companions use [WasmPrimArrPtr.copied_array_fsY_ptr].

    This file depends on Stdlib, the language's theories, [WasmSub],
    [GirWasm] and the proved merge kernels. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm GirWasmProof GirWasmFoot
  GirWasmFootCons GirWasmLibFoot WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmCopy
  WasmRowOrigin WasmRowFoot WasmArrList WasmPairs WasmPrimMergeL WasmPrimArrPtr WasmRowsList WasmPrimSortL
  WasmCmpFuel.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition mgL (minus : bool) (ts : list gty) : list instr :=
  mv_pre (Z.of_N (msize (YT ts))) ++
  IBlock None [ILoop None (mvg (Z.of_N (msize (YT ts))) (cmpbL 1 0 2 8 ts) minus)] :: mtail minus ++
  [ILocalGet 4; ILocalGet 5; ILocalGet 4; IBin I32 BSub; IConst I32 (Z.of_N (msize (YT ts))); IBin I32 BDivU].

(** Parameters: 0 pa, 1 ca, 2 pb, 3 cb (the two vectors). *)
Definition f_mergevvL (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32; I32] [I32; I32] [I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32] (mgL minus ts).

(** Parameters: 0 pa, 1 ca (the vector), 2 the list. *)
Definition f_mergevlL (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32] [I32; I32] ml_locals
    ([ILocalGet 0; ILocalSet 11; ILocalGet 1; ILocalSet 12; ILocalGet 2; ILocalSet 0] ++
     l2a (Z.of_N (msize (YT ts))) ++
     [ILocalGet 11; ILocalSet 0; ILocalGet 12; ILocalSet 1; ILocalGet 4; ILocalSet 2] ++ mgL minus ts).

(** Parameters: 0 the list, 1 pb, 2 cb (the vector). *)
Definition f_mergelvL (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32] [I32; I32] ml_locals
    ([ILocalGet 1; ILocalSet 11; ILocalGet 2; ILocalSet 12] ++
     l2a (Z.of_N (msize (YT ts))) ++
     [ILocalGet 4; ILocalSet 0; ILocalGet 3; ILocalSet 1; ILocalGet 11; ILocalSet 2; ILocalGet 12; ILocalSet 3] ++
     mgL minus ts).

(** The instances' gate: the same row type twice, [cmp_col] columns,
    nonempty, below 2^31 bytes. *)
Definition mll_ready (a b : list gty) : bool :=
  gty_eqb (YT a) (YT b) && forallb cmp_col a && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 31)%N.

Lemma mll_ready_spec : forall a b, mll_ready a b = true ->
  b = a /\ forallb cmp_col a = true /\ (0 < msize (YT a))%N /\ (msize (YT a) < 2 ^ 31)%N.
Proof.
  intros a b H. unfold mll_ready in H. repeat rewrite andb_true_iff in H.
  destruct H as [[[E F] P] B]. apply GirWasmProof.gty_eqb_eq in E. injection E as <-.
  apply N.ltb_lt in P, B. auto.
Qed.

(** ** The merge *)

Section MGL.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (ts : list gty) (minus : bool).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hts : forallb cmp_col ts = true.
  Let szN := msize (YT ts).
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.

  Local Notation G := (RowOrigin.good (origin := origin) (YT ts)).

  Lemma mgL_run : forall F g' mk hp m0 hp0 pa a pb b v4 v5 v6 v7 kt r tot Y eX sg c u,
    arena (V32 (Z.of_N hp) :: g') mk hp -> (hp0 <= hp)%N -> same_below hp0 m0 (mem_bytes mk) ->
    0 <= pa -> pa + Z.of_nat (List.length a) * sz <= Z.of_N hp -> elems (G m0 hp0 (mem_bytes mk)) szN (Z.to_N pa) a ->
    0 <= pb -> pb + Z.of_nat (List.length b) * sz <= Z.of_N hp -> elems (G m0 hp0 (mem_bytes mk)) szN (Z.to_N pb) b ->
    (List.length a + List.length b + big + big + 4 < F)%nat ->
    seq (step M (exec F M)) (mgL minus ts)
      (mk_state (SL pa (Z.of_nat (List.length a)) pb (Z.of_nat (List.length b)) v4 v5 v6 v7 kt r tot Y eX sg c u)
        (V32 (Z.of_N hp) :: g') mk) [] = OTrap \/
    exists mk' hp' L',
      seq (step M (exec F M)) (mgL minus ts)
        (mk_state (SL pa (Z.of_nat (List.length a)) pb (Z.of_nat (List.length b)) v4 v5 v6 v7 kt r tot Y eX sg c u)
          (V32 (Z.of_N hp) :: g') mk) [] =
      ONormal (mk_state L' (V32 (Z.of_N hp') :: g') mk')
        [V32 (Z.of_nat (List.length (gm minus a b))); V32 (Z.of_N hp)] /\
      arena (V32 (Z.of_N hp') :: g') mk' hp' /\
      (hp + N.of_nat (List.length (gm minus a b)) * szN <= hp')%N /\
      same_below hp (mem_bytes mk) (mem_bytes mk') /\ same_below hp0 m0 (mem_bytes mk') /\
      elems (G m0 hp0 (mem_bytes mk')) szN hp (gm minus a b).
  Proof.
    intros F g' mk hp m0 hp0 pa a pb b v4 v5 v6 v7 kt r tot Y eX sg c u Har Hh0 Sb0 Pa Ia Ra Pb Ib Rb HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    assert (Bh2 : (cfL (Z.to_N (Z.of_N hp)) < big + big)%nat) by (rewrite N2Z.id; exact (cfL_bounded hp H32)).
    set (ca := Z.of_nat (List.length a)) in *. set (cb := Z.of_nat (List.length b)) in *.
    assert (Hs0 : 0 < sz) by (unfold sz; lia).
    assert (Hs1 : sz < 2 ^ 31) by (unfold sz; lia).
    assert (Ca0 : 0 <= ca) by (unfold ca; lia).
    assert (Cb0 : 0 <= cb) by (unfold cb; lia).
    assert (A0 : 0 <= ca * sz) by nia.
    assert (B0 : 0 <= cb * sz) by nia.
    assert (Cle : ca <= ca * sz) by nia.
    assert (Dle : cb <= cb * sz) by nia.
    remember ((ca + cb) * sz) as tot1 eqn:Etot.
    assert (HL : Z.of_nat (List.length a + List.length b) * sz = tot1) by (rewrite Etot; unfold ca, cb; nia).
    assert (Htot0 : 0 <= tot1) by (rewrite Etot; nia).
    assert (Hla : ca * sz < 2 ^ 32) by lia.
    assert (Hlb : cb * sz < 2 ^ 32) by lia.
    set (ea := pa + ca * sz). set (eb := pb + cb * sz).
    assert (Hea : ea <= Z.of_N hp) by (unfold ea; lia).
    assert (Heb : eb <= Z.of_N hp) by (unfold eb; lia).
    destruct F as [|F]; [lia |].
    unfold mgL. change (Z.of_N (msize (YT ts))) with sz.
    rewrite mv_pre_split, <- !app_assoc, seq_app.
    assert (Wca : wrap I32 ca = ca) by (apply wrap_small; lia).
    assert (Wcb : wrap I32 cb = cb) by (apply wrap_small; lia).
    assert (Wca6 : wrap I64 ca = ca) by (apply w64s; lia).
    assert (Wcb6 : wrap I64 cb = cb) by (apply w64s; lia).
    assert (Wab6 : wrap I64 (ca + cb) = ca + cb) by (apply w64s; lia).
    assert (Wsz6 : wrap I64 sz = sz) by (apply w64s; lia).
    assert (Wt6 : wrap I64 ((ca + cb) * sz) = tot1) by (rewrite Etot; apply w64s; nia).
    assert (Wm6 : wrap I64 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
    destruct (Z.ltb_spec (2 ^ 32 - 1) tot1) as [Big | Small].
    - left.
      assert (HLt : (2 ^ 32 - 1 <? tot1) = true) by (apply Z.ltb_lt; exact Big).
      assert (P1 : seq (step M (exec (S F) M)) (mv_pre1 sz)
                     (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot Y eX sg c u) (V32 (Z.of_N hp) :: g') mk) [] = OTrap).
      { unfold mv_pre1, SL. gw. rewrite ?HLt. gw. reflexivity. }
      rewrite P1. reflexivity.
    - assert (Wt : wrap I32 tot1 = tot1) by (apply wrap_small; lia).
      assert (HLt : (2 ^ 32 - 1 <? tot1) = false) by (apply Z.ltb_ge; exact Small).
      assert (P1 : seq (step M (exec (S F) M)) (mv_pre1 sz)
                     (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot Y eX sg c u) (V32 (Z.of_N hp) :: g') mk) [] =
                   ONormal (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) (V32 (Z.of_N hp) :: g') mk)
                     [V32 tot1]).
      { unfold mv_pre1, SL. gw. rewrite ?HLt. gw. reflexivity. }
      rewrite P1. cbn [List.app seq].
      destruct (alloc_step M (S F) (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) g' mk hp tot1 [] H0
                  ltac:(lia) Har ltac:(lia)) as [Et | [m' [Ea' [Har' Sb']]]].
      + left. rewrite Et. reflexivity.
      + right. rewrite Ea'.
        pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
        set (hp' := (hp + Z.to_N tot1)%N) in *.
        assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
        assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; lia).
        assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; lia).
        assert (Wcs : wrap I32 (ca * sz) = ca * sz) by (apply wrap_small; lia).
        assert (Wds : wrap I32 (cb * sz) = cb * sz) by (apply wrap_small; lia).
        assert (Wea : wrap I32 (pa + ca * sz) = ea) by (apply wrap_small; unfold ea in *; lia).
        assert (Web : wrap I32 (pb + cb * sz) = eb) by (apply wrap_small; unfold eb in *; lia).
        assert (P2 : seq (step M (exec (S F) M)) (mv_pre2 sz)
                       (mk_state (SL pa ca pb cb v4 v5 v6 v7 kt r tot1 Y eX sg c u) (V32 (Z.of_N hp') :: g') m')
                       [V32 (Z.of_N hp)] =
                     ONormal (mk_state (SL pa ca pb cb (Z.of_N hp) (Z.of_N hp) ea eb kt r tot1 Y eX sg c u)
                       (V32 (Z.of_N hp') :: g') m') []).
        { unfold mv_pre2, SL. gw. reflexivity. }
        cbn [seq]. rewrite seq_app, P2. cbn [List.app].
        rewrite app_comm_cons, seq_app.
        set (gs := V32 (Z.of_N hp') :: g').
        assert (Hmem : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz <= Z.of_N (mem_pages m' * page_size)).
        { rewrite HL. unfold mem_size in Hle'. unfold hp' in Hle'. lia. }
        assert (Htop : Z.of_N hp + Z.of_nat (List.length a + List.length b) * sz < 2 ^ 32)
          by (rewrite HL; unfold hp' in H32'; lia).
        assert (Sb1 : same_below hp0 m0 (mem_bytes m')).
        { intros x Hx. rewrite Sb' by lia. apply Sb0. exact Hx. }
        assert (Ra1 : elems (G m0 hp0 (mem_bytes m')) szN (Z.to_N pa) a).
        { apply (RowOrigin.elems_good_frame (YT ts) m0 hp0 (mem_bytes mk)); [exact Ra |].
          intros x Hx. apply Sb'. unfold ca, sz in *. lia. }
        assert (Rb1 : elems (G m0 hp0 (mem_bytes m')) szN (Z.to_N pb) b).
        { apply (RowOrigin.elems_good_frame (YT ts) m0 hp0 (mem_bytes mk)); [exact Rb |].
          intros x Hx. apply Sb'. unfold cb, sz in *. lia. }
        assert (HI : RowOrigin.MINV (origin := origin) (YT ts) row_cmp m0 hp0 minus a b (Z.of_N hp) ea eb (mem_pages m') (mem_bytes m')
                       m' a b [] pa pb).
        { split; [lia |]. split; [reflexivity |]. split; [exact Ra1 |].
          split; [lia |]. split; [reflexivity |]. split; [exact Rb1 |].
          split; [exact I |]. split; [reflexivity |]. split; [cbn [List.length]; lia |].
          split; [exact Sb1 |]. split; [intros x _; reflexivity | reflexivity]. }
        destruct (RowOrigin.mergeg (origin := origin) M (YT ts) (cmpbL 1 0 2 8 ts) row_cmp Hsz Hszb (msize_YT_mod8 ts)
                    (rowsL_cmp ts Hts M Hstr) (rowsL_reloc ts Hts) m0 hp0 minus a b (Z.of_N hp) ea eb
                    (V32 ca) (V32 cb) (V32 (Z.of_N hp)) [V64 tot1; V32 Y; V32 eX; V32 sg; V32 c; V32 u] gs
                    (mem_pages m') (mem_bytes m') ltac:(lia) ltac:(lia) ltac:(lia) Hmem Htop
                    (S F) m' pa pb kt r HI ltac:(lia))
          as [mk2 [pa2 [pb2 [kt2 [r2 [E2 [R2 [S2 [S3 P3]]]]]]]]].
        unfold RowOrigin.mgl in E2. cbn [List.app] in E2. change (Z.of_N (msize (YT ts))) with sz in E2.
        rewrite <- gm_gmc in E2, R2.
        assert (Lg : (List.length (gm minus a b) <= List.length a + List.length b)%nat) by apply gm_length.
        set (k := Z.of_nat (List.length (gm minus a b))) in *.
        assert (Hk0 : 0 <= k * sz <= tot1) by (split; [unfold k; nia | rewrite <- HL; unfold k; nia]).
        assert (Hk32 : 0 <= k < 2 ^ 32) by (unfold k in *; nia).
        assert (Wd : wrap I32 (Z.of_N hp + k * sz) = Z.of_N hp + k * sz) by (apply wrap_small; unfold hp' in *; lia).
        assert (Wo : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
        assert (Wdo : wrap I32 (Z.of_N hp + k * sz - Z.of_N hp) = k * sz)
          by (rewrite Z.add_simpl_l; apply wrap_small; lia).
        assert (Nz : (sz =? 0) = false) by (apply Z.eqb_neq; lia).
        assert (Wks : wrap I32 (k * sz) = k * sz) by (apply wrap_small; lia).
        assert (Wk : wrap I32 (k * sz / sz) = k) by (rewrite Z.div_mul by lia; apply wrap_small; lia).
        exists mk2, hp'. eexists. split.
        * unfold SL. rewrite E2. gw. rewrite ?Nz. gw. rewrite ?Wk. reflexivity.
        * split; [apply (arena_pages _ m'); [exact Har' | exact P3] |].
          split; [unfold hp', k, sz in *; lia |].
          split; [intros x Hx; rewrite <- (Sb' x Hx); apply S3; lia |].
          split; [exact S2 |].
          rewrite N2Z.id in R2. exact R2.
  Qed.
End MGL.

(** ** The calls *)

Section CallL.
  Context {origin : N -> gv -> Prop}.
  Variables (M : wmodule) (ts : list gty) (minus : bool).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Hypothesis Hts : forallb cmp_col ts = true.
  Let szN := msize (YT ts).
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.

  Local Notation G := (RowOrigin.good (origin := origin) (YT ts)).

  Lemma elems_G_rmemL : forall m0 hp0 mk lim l p, same_below hp0 m0 mk -> (hp0 <= lim)%N ->
    elems (G m0 hp0 mk) szN p l -> (p + N.of_nat (List.length l) * szN <= lim)%N ->
    elems (rmem mk lim (YT ts)) szN p l.
  Proof.
    intros m0 hp0 mk lim l. induction l as [|x l IH]; intros p Sb Hl He Hb; [exact I |].
    destruct He as [[src [R [_ B]]] He]. cbn [List.length] in Hb. rewrite Nat2N.inj_succ, N.mul_succ_l in Hb.
    split.
    - apply (rowsL_reloc ts Hts m0 mk hp0 lim src p x Sb Hl R); [| unfold szN in Hb; lia].
      intros j Hj Hh. apply B; assumption.
    - apply IH; [exact Sb | exact Hl | exact He | lia].
  Qed.

  Lemma ml_resultL : forall m hp m1 hp1 mk' hp' res,
    (hp <= hp1)%N -> (hp1 + N.of_nat (List.length res) * szN <= hp')%N -> (hp' < 2 ^ 32)%N ->
    same_below hp (mem_bytes m) (mem_bytes m1) -> same_below hp1 (mem_bytes m1) (mem_bytes mk') ->
    same_below hp (mem_bytes m) (mem_bytes mk') ->
    elems (G (mem_bytes m) hp (mem_bytes mk')) szN hp1 res ->
    rflat (mem_bytes mk') hp' (YV (YT ts)) [V32 (Z.of_N hp1); V32 (Z.of_nat (List.length res))] (GL res).
  Proof.
    intros m hp m1 hp1 mk' hp' res Hh Hend H32 S1 S2 S Re.
    assert (Hs0 : (0 < szN)%N) by exact Hsz.
    cbn [rflat]. split; [lia |]. split; [nia |]. split; [split; [reflexivity | nia] |].
    split; [unfold inb; rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. apply (elems_G_rmemL (mem_bytes m) hp); [exact S | lia | exact Re | exact Hend].
  Qed.

  Lemma vvL_run : forall k locs g' m hp pa a pb b st F,
    nth_error (wm_funcs M) k = Some (f_mergevvL minus ts) ->
    arena (V32 (Z.of_N hp) :: g') m hp ->
    0 <= pa < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pa) (Z.of_nat (List.length a)) a ->
    elems origin szN (Z.to_N pa) a ->
    0 <= pb < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pb) (Z.of_nat (List.length b)) b ->
    elems origin szN (Z.to_N pb) b ->
    (List.length a + List.length b + big + big + 10 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
      (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
        (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus a b)) /\ (hp <= Z.to_N p)%N /\
      elems (G (mem_bytes m) hp (mem_bytes m')) szN (Z.to_N p) (gm minus a b).
  Proof.
    intros k locs g' m hp pa a pb b st F Hk Har Hpa Aa Oa Hpb Ab Ob HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    destruct Aa as [[_ Ca32] [Ia Ea]]. destruct Ab as [[_ Cb32] [Ib Eb]].
    destruct F as [|F]; [lia |].
    unfold f_mergevvL in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    assert (Ra : elems (G (mem_bytes m) hp (mem_bytes m)) szN (Z.to_N pa) a)
      by exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pa) a Ea Oa).
    assert (Rb : elems (G (mem_bytes m) hp (mem_bytes m)) szN (Z.to_N pb) b)
      by exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pb) b Eb Ob).
    destruct (mgL_run (origin := origin) M ts minus Hstr H0 Hts Hsz Hszb F g' m hp (mem_bytes m) hp pa a pb b
                0 0 0 0 0 0 0 0 0 0 0 0
                Har ltac:(lia) ltac:(intros x _; reflexivity) ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Ra
                ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Rb ltac:(lia))
      as [E2 | [mk2 [hp2 [L2 [E2 [Har2 [Hh2 [S2 [S3 R2]]]]]]]]];
      unfold SL in E2; rewrite E2; [left; reflexivity |].
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
    pose proof (arena_facts _ _ _ Har2) as [_ [_ H32'']].
    right. exists mk2, hp2, (Z.of_N hp), (Z.of_nat (List.length (gm minus a b))). split; [reflexivity |].
    split; [exact Har2 |]. split; [unfold szN in *; lia |]. split; [exact S2 |].
    split; [apply (ml_resultL m hp m hp mk2 hp2); try assumption; try (intros x _; reflexivity); unfold szN in *; lia |].
    split; [rewrite N2Z.id; lia |].
    rewrite N2Z.id. exact R2.
  Qed.

  Lemma vlL_run : forall k locs g' m hp pa a pl l st F,
    nth_error (wm_funcs M) k = Some (f_mergevlL minus ts) ->
    arena (V32 (Z.of_N hp) :: g') m hp ->
    0 <= pa < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pa) (Z.of_nat (List.length a)) a ->
    elems origin szN (Z.to_N pa) a ->
    0 <= pl < 2 ^ 32 -> cells (rmem (mem_bytes m) hp (YT ts)) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    (List.length a + List.length l + big + big + 10 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
      (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
        (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus a l)) /\ (hp <= Z.to_N p)%N /\
      elems (G (mem_bytes m) hp (mem_bytes m')) szN (Z.to_N p) (gm minus a l).
  Proof.
    intros k locs g' m hp pa a pl l st F Hk Har Hpa Aa Oa Hpl Hc Ho HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc, Ho.
    destruct Aa as [[_ Ca32] [Ia Ea]].
    destruct F as [|F]; [lia |].
    unfold f_mergevlL, ml_locals in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    gq. rewrite seq_app.
    destruct (l2a_run (origin := origin) M (YT ts) Hsz Hszb (msize_YT_mod8 ts) H0 F g' m hp c0 l
                (Z.of_nat (List.length a)) (Z.of_N c0) 0 0 0 0 0 0 0 pa (Z.of_nat (List.length a)) 0 0
                Har ltac:(lia) Hc Ho ltac:(lia))
      as [E1 | [m1 [hp1 [pa1 [pb1 [kt1 [prev1 [E1 [Har1 [Hh1 [Sb1 [Re1 Hn32]]]]]]]]]]]];
      unfold SL in E1; rewrite E1; [left; reflexivity |].
    gq.
    pose proof (arena_facts _ _ _ Har1) as [Hle1 [_ H32']].
    assert (Ra : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N pa) a).
    { apply (RowOrigin.elems_good_frame (YT ts) (mem_bytes m) hp (mem_bytes m)).
      - exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pa) a Ea Oa).
      - intros x Hx. apply Sb1. unfold inb, szN in *. lia. }
    assert (Rb : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N (Z.of_N hp)) l) by (rewrite N2Z.id; exact Re1).
    destruct (mgL_run (origin := origin) M ts minus Hstr H0 Hts Hsz Hszb F g' m1 hp1 (mem_bytes m) hp pa a (Z.of_N hp) l
                (Z.of_N hp) (Z.of_N hp + Z.of_nat (List.length l) * Z.of_N (msize (YT ts))) 0 0 kt1 0
                (Z.of_nat (List.length l) * Z.of_N (msize (YT ts)) * 1) pa (Z.of_nat (List.length a)) prev1 0 0
                Har1 ltac:(unfold szN in *; lia) Sb1 ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Ra
                ltac:(lia) ltac:(unfold sz, szN in *; lia) Rb ltac:(lia))
      as [E2 | [mk2 [hp2 [L2 [E2 [Har2 [Hh2 [S2 [S3 R2]]]]]]]]];
      unfold SL in E2; rewrite E2; [left; reflexivity |].
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
    pose proof (arena_facts _ _ _ Har2) as [_ [_ H32'']].
    right. exists mk2, hp2, (Z.of_N hp1), (Z.of_nat (List.length (gm minus a l))). split; [reflexivity |].
    assert (S4 : same_below hp (mem_bytes m) (mem_bytes mk2)).
    { intros x Hx. rewrite <- (Sb1 x Hx). apply S2. unfold szN in *. lia. }
    split; [exact Har2 |]. split; [unfold szN in *; lia |]. split; [exact S4 |].
    split; [apply (ml_resultL m hp m1 hp1 mk2 hp2); try assumption; unfold szN in *; lia |].
    split; [rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. exact R2.
  Qed.

  Lemma lvL_run : forall k locs g' m hp pl l pb b st F,
    nth_error (wm_funcs M) k = Some (f_mergelvL minus ts) ->
    arena (V32 (Z.of_N hp) :: g') m hp ->
    0 <= pl < 2 ^ 32 -> cells (rmem (mem_bytes m) hp (YT ts)) (mem_bytes m) hp (Z.to_N pl) l ->
    cells origin (mem_bytes m) hp (Z.to_N pl) l ->
    0 <= pb < 2 ^ 32 -> arr (rmem (mem_bytes m) hp (YT ts)) szN hp (Z.to_N pb) (Z.of_nat (List.length b)) b ->
    elems origin szN (Z.to_N pb) b ->
    (List.length l + List.length b + big + big + 10 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
      (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m)
        (V32 (Z.of_nat (List.length b)) :: V32 pb :: V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus l b)) /\ (hp <= Z.to_N p)%N /\
      elems (G (mem_bytes m) hp (mem_bytes m')) szN (Z.to_N p) (gm minus l b).
  Proof.
    intros k locs g' m hp pl l pb b st F Hk Har Hpl Hc Ho Hpb Ab Ob HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose proof (big_gt hp H32) as Bh.
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc, Ho.
    destruct Ab as [[_ Cb32] [Ib Eb]].
    destruct F as [|F]; [lia |].
    unfold f_mergelvL, ml_locals in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    gq. rewrite seq_app.
    destruct (l2a_run (origin := origin) M (YT ts) Hsz Hszb (msize_YT_mod8 ts) H0 F g' m hp c0 l
                pb (Z.of_nat (List.length b)) 0 0 0 0 0 0 0 pb (Z.of_nat (List.length b)) 0 0
                Har ltac:(lia) Hc Ho ltac:(lia))
      as [E1 | [m1 [hp1 [pa1 [pb1 [kt1 [prev1 [E1 [Har1 [Hh1 [Sb1 [Re1 Hn32]]]]]]]]]]]];
      unfold SL in E1; rewrite E1; [left; reflexivity |].
    gq.
    pose proof (arena_facts _ _ _ Har1) as [Hle1 [_ H32']].
    assert (Rb : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N pb) b).
    { apply (RowOrigin.elems_good_frame (YT ts) (mem_bytes m) hp (mem_bytes m)).
      - exact (elems_good_self (YT ts) (mem_bytes m) hp (Z.to_N pb) b Eb Ob).
      - intros x Hx. apply Sb1. unfold inb, szN in *. lia. }
    assert (Ra : elems (G (mem_bytes m) hp (mem_bytes m1)) szN (Z.to_N (Z.of_N hp)) l) by (rewrite N2Z.id; exact Re1).
    destruct (mgL_run (origin := origin) M ts minus Hstr H0 Hts Hsz Hszb F g' m1 hp1 (mem_bytes m) hp (Z.of_N hp) l pb b
                (Z.of_N hp) (Z.of_N hp + Z.of_nat (List.length l) * Z.of_N (msize (YT ts))) 0 0 kt1 0
                (Z.of_nat (List.length l) * Z.of_N (msize (YT ts)) * 1) pb (Z.of_nat (List.length b)) prev1 0 0
                Har1 ltac:(unfold szN in *; lia) Sb1 ltac:(lia) ltac:(unfold sz, szN in *; lia) Ra
                ltac:(lia) ltac:(unfold inb, sz, szN in *; lia) Rb ltac:(lia))
      as [E2 | [mk2 [hp2 [L2 [E2 [Har2 [Hh2 [S2 [S3 R2]]]]]]]]];
      unfold SL in E2; rewrite E2; [left; reflexivity |].
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
    pose proof (arena_facts _ _ _ Har2) as [_ [_ H32'']].
    right. exists mk2, hp2, (Z.of_N hp1), (Z.of_nat (List.length (gm minus l b))). split; [reflexivity |].
    assert (S4 : same_below hp (mem_bytes m) (mem_bytes mk2)).
    { intros x Hx. rewrite <- (Sb1 x Hx). apply S2. unfold szN in *. lia. }
    split; [exact Har2 |]. split; [unfold szN in *; lia |]. split; [exact S4 |].
    split; [apply (ml_resultL m hp m1 hp1 mk2 hp2); try assumption; unfold szN in *; lia |].
    split; [rewrite N2Z.id; unfold szN in *; lia |].
    rewrite N2Z.id. exact R2.
  Qed.
End CallL.

(** ** The instances *)

(** The fuel of a merge of rows with list columns: the comparison's
    ([WasmRowsList.cfL]) is about twice the limit. *)
Definition mlL_fuel (a b : list gv) : nat := (List.length a + List.length b + big + big + 10)%nat.

Theorem mergevvL_inst : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergevvL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ A1) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YV' _ _ _ _ _ A2) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] [_ Ea]]. subst ca.
  pose proof Ab as [[Cb _] [_ Eb]]. subst cb.
  pose proof (fun F HF => vvL_run (origin := rmem (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
                k locs g' m hp pa a pb b st F Hk Har Pa Aa Ea Pb Ab Eb HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := mlL_fuel a b). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R _]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (gm minus a b)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (mlL_fuel a b).
    destruct (E (mlL_fuel a b) (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem mergevlL_inst : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YL (YT ts)] (YV (YT ts)) (f_mergevlL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ A1) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YL _ _ _ _ _ A2) as [pl [l [-> [-> [Hpl Hc]]]]].
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] [_ Ea]]. subst ca.
  pose proof (fun F HF => vlL_run (origin := rmem (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
                k locs g' m hp pa a pl l st F Hk Har Pa Aa Ea Hpl Hc Hc HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := mlL_fuel a l). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R _]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (gm minus a l)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (mlL_fuel a l).
    destruct (E (mlL_fuel a l) (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem mergelvL_inst : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (mv_prim minus n) [YL (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergelvL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YL _ _ _ _ _ A1) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (rflat_YV' _ _ _ _ _ A2) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Ab as [[Cb _] [_ Eb]]. subst cb.
  pose proof (fun F HF => lvL_run (origin := rmem (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
                k locs g' m hp pl l pb b st F Hk Har Hpl Hc Hc Pb Ab Eb HF) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := mlL_fuel l b). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [R _]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (gm minus l b)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (mlL_fuel l b).
    destruct (E (mlL_fuel l b) (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem mergevvL_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergevvL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  pose proof (proj2 (proj2 (proj2 (proj2 A1)))) as EaF.
  pose proof (proj2 (proj2 (proj2 (proj2 A2)))) as EbF.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] _]. subst ca.
  pose proof Ab as [[Cb _] _]. subst cb.
  cbn [rev List.app].
  apply call_specF_fuel with (N := mlL_fuel a b). intros F HF.
  destruct (vvL_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
              k locs g' m hp pa a pb b st F Hk Har Pa Aa EaF Pb Ab EbF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY_ptr a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
           (cmp_row_ptr ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

Theorem mergevlL_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YL (YT ts)] (YV (YT ts)) (f_mergevlL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A2)) as HcF.
  pose proof (proj2 (proj2 (proj2 (proj2 A1)))) as EaF.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] _]. subst ca.
  cbn [rev List.app].
  apply call_specF_fuel with (N := mlL_fuel a l). intros F HF.
  destruct (vlL_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
              k locs g' m hp pa a pl l st F Hk Har Pa Aa EaF Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY_ptr a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
           (cmp_row_ptr ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

Theorem mergelvL_instF : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (mv_prim minus n) [YL (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergelvL minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  pose proof (proj2 (proj1 A1)) as HcF.
  pose proof (proj2 (proj2 (proj2 (proj2 A2)))) as EbF.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Ab as [[Cb _] _]. subst cb.
  cbn [rev List.app].
  apply call_specF_fuel with (N := mlL_fuel l b). intros F HF.
  destruct (lvL_run (origin := rY a0 b0 (mem_bytes m) hp (YT ts)) M ts minus Hstr H0 Hts Hsz Hszb
              k locs g' m hp pl l pb b st F Hk Har Hpl Hc HcF Pb Ab EbF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY_ptr a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
           (cmp_row_ptr ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

Print Assumptions mergevvL_inst.
Print Assumptions mergevlL_inst.
Print Assumptions mergelvL_inst.
Print Assumptions mergevvL_instF.
Print Assumptions mergevlL_instF.
Print Assumptions mergelvL_instF.
