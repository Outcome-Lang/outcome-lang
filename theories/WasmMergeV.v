(** * WasmMergeV: merging and subtracting sorted row arrays in one pass

    [f_mergev minus ts]: two arrays of records of flat fields [ts]
    ([YV (YT ts)]: (ptr, count) over contiguous rows) to the array of
    [gmerge row_cmp a b] (or [gminus row_cmp a b] when [minus]), in one
    pass: the output is allocated once for [ca + cb] rows (a trap when
    that is 2^32 bytes or more), each output row is a byte copy of an input
    row ([memory.copy]), and when one input ends what remains of the other
    is copied in one [memory.copy].

    Parameters: 0 pa, 1 ca, 2 pb, 3 cb. Locals: 4 out, 5 d (the next output
    row), 6 ea, 7 eb (the inputs' ends), 8 scratch, 9 r (the comparison,
    i64), 10 tot (the output's bytes, i64). Results: out and the number of
    rows written. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition copy_row (sz : Z) (src : nat) : list instr :=
  [ILocalGet 5; ILocalGet src; IConst I32 sz; IMemCopy;
   ILocalGet 5; IConst I32 sz; IBin I32 BAdd; ILocalSet 5].

Definition adv (sz : Z) (k : nat) : list instr := [ILocalGet k; IConst I32 sz; IBin I32 BAdd; ILocalSet k].

Definition mv_body (minus : bool) (ts : list gty) : list instr :=
  let sz := Z.of_N (msize (YT ts)) in
  [ILocalGet 0; ILocalGet 6; IRel I32 REq; IBrIf 1;
   ILocalGet 2; ILocalGet 7; IRel I32 REq; IBrIf 1;
   cmpb 1 0 2 8 ts; ILocalTee 9; IConst I64 0; IRel I64 RLtS;
   IIf None (copy_row sz 0 ++ adv sz 0)
     [ILocalGet 9; IEqz I64;
      IIf None ((if minus then [] else copy_row sz 0) ++ adv sz 0 ++ adv sz 2)
               ((if minus then [] else copy_row sz 2) ++ adv sz 2)];
   IBr 0].

Definition mv_pre (sz : Z) : list instr :=
  [ILocalGet 1; IExtendU; ILocalGet 3; IExtendU; IBin I64 BAdd; IConst I64 sz; IBin I64 BMul; ILocalSet 10;
   ILocalGet 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet 10; IWrap; ICall 0; ILocalTee 4; ILocalSet 5;
   ILocalGet 0; ILocalGet 1; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 6;
   ILocalGet 2; ILocalGet 3; IConst I32 sz; IBin I32 BMul; IBin I32 BAdd; ILocalSet 7].

(** The rest of [a] (for both), then the rest of [b] (merge only); one of
    them is empty. *)
Definition copy_rest (ks ke : nat) : list instr :=
  [ILocalGet 5; ILocalGet ks; ILocalGet ke; ILocalGet ks; IBin I32 BSub; IMemCopy;
   ILocalGet 5; ILocalGet ke; ILocalGet ks; IBin I32 BSub; IBin I32 BAdd; ILocalSet 5].

Definition mv_tail (minus : bool) (sz : Z) : list instr :=
  copy_rest 0 6 ++ (if minus then [] else copy_rest 2 7) ++
  [ILocalGet 4; ILocalGet 5; ILocalGet 4; IBin I32 BSub; IConst I32 sz; IBin I32 BDivU].

Definition f_mergev (minus : bool) (ts : list gty) : func :=
  mk_func [I32; I32; I32; I32] [I32; I32] [I32; I32; I32; I32; I32; I64; I64]
    (mv_pre (Z.of_N (msize (YT ts))) ++ [IBlock None [ILoop None (mv_body minus ts)]] ++
     mv_tail minus (Z.of_N (msize (YT ts)))).

(** ** Rows copied byte for byte *)

(** [v] at [dst] in [mk] is a copy of a row [v] at some [src] of [m0]
    (below [hp]). *)
Definition crow (m0 : N -> byte) (hp : N) (ts : list gty) (mk : N -> byte) (dst : N) (v : gv) : Prop :=
  exists src, rmem m0 hp (YT ts) src v /\
    forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> mk (dst + j)%N = m0 (src + j)%N.

Lemma elems_intro : forall (R : N -> gv -> Prop) sz l p,
  (forall q x, nth_error l q = Some x -> R (p + N.of_nat q * sz)%N x) -> elems R sz p l.
Proof.
  intros R sz. induction l as [|y l IH]; intros p H; cbn [elems]; [exact I |]. split.
  - specialize (H 0%nat y eq_refl). rewrite N.add_0_r in H. exact H.
  - apply IH. intros q x E. specialize (H (S q) x E).
    replace (p + sz + N.of_nat q * sz)%N with (p + N.of_nat (S q) * sz)%N by lia. exact H.
Qed.

Lemma elems_nth' : forall (R : N -> gv -> Prop) sz l p q x, elems R sz p l -> nth_error l q = Some x ->
  R (p + N.of_nat q * sz)%N x.
Proof.
  intros R sz. induction l as [|y l IH]; intros p [|q] x H E; cbn in E; try discriminate.
  - injection E as <-. destruct H as [H _]. rewrite N.add_0_r. exact H.
  - destruct H as [_ H]. specialize (IH _ q x H E).
    replace (p + N.of_nat (S q) * sz)%N with (p + sz + N.of_nat q * sz)%N by lia. exact IH.
Qed.

Lemma elems_snoc : forall (R : N -> gv -> Prop) sz l p x,
  elems R sz p l -> R (p + N.of_nat (List.length l) * sz)%N x -> elems R sz p (l ++ [x]).
Proof.
  intros R sz. induction l as [|y l IH]; intros p x H Hx; cbn [elems List.app List.length] in *.
  - rewrite N.add_0_r in Hx. split; [exact Hx | exact I].
  - destruct H as [Hy H]. split; [exact Hy |]. apply IH; [exact H |].
    replace (p + sz + N.of_nat (List.length l) * sz)%N with (p + N.of_nat (S (List.length l)) * sz)%N by lia.
    exact Hx.
Qed.

Lemma elems_app : forall (R : N -> gv -> Prop) sz l1 l2 p,
  elems R sz p l1 -> elems R sz (p + N.of_nat (List.length l1) * sz)%N l2 -> elems R sz p (l1 ++ l2).
Proof.
  intros R sz. induction l1 as [|y l IH]; intros l2 p H1 H2; cbn [elems List.app List.length] in *.
  - rewrite N.add_0_r in H2. exact H2.
  - destruct H1 as [Hy H1]. split; [exact Hy |]. apply IH; [exact H1 |].
    replace (p + sz + N.of_nat (List.length l) * sz)%N with (p + N.of_nat (S (List.length l)) * sz)%N by lia.
    exact H2.
Qed.

Section Crow.
  Variables (m0 : N -> byte) (hp : N) (ts : list gty).
  Let sz := msize (YT ts).

  Lemma crow_frame : forall mk mk' l p, elems (crow m0 hp ts mk) sz p l ->
    (forall x, (p <= x < p + N.of_nat (List.length l) * sz)%N -> mk' x = mk x) ->
    elems (crow m0 hp ts mk') sz p l.
  Proof.
    intros mk mk' l p H Hf. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ H E) as [src [Hs Hb]].
    exists src. split; [exact Hs |]. intros j Hj Hh. rewrite Hf; [apply Hb; assumption |].
    split; [lia |]. fold sz in Hj. nia.
  Qed.

  (** [n] rows copied from [src] (below [hp]) to [dst]. *)
  Lemma copy_rows : forall mk l src dst,
    elems (rmem m0 hp (YT ts)) sz src l -> (src + N.of_nat (List.length l) * sz <= hp)%N ->
    same_below hp m0 mk ->
    elems (crow m0 hp ts (copy_bytes mk dst src (N.of_nat (List.length l) * sz))) sz dst l.
  Proof.
    intros mk l src dst H Hb Hs. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    exists (src + N.of_nat q * sz)%N. split; [exact (elems_nth' _ _ _ _ _ _ H E) |].
    intros j Hj Hh. unfold copy_bytes.
    replace ((dst <=? dst + N.of_nat q * sz + j)%N && (dst + N.of_nat q * sz + j <? dst + N.of_nat (List.length l) * sz)%N)
      with true.
    - rewrite Hs by lia. f_equal. lia.
    - symmetry. apply andb_true_iff. split; [apply N.leb_le; lia | apply N.ltb_lt]. fold sz in Hj. nia.
  Qed.

  (** At the end: the copies are the rows, laid out below [lim1]. *)
  Lemma crow_final : forall mk lim1 l p, forallb flat_col ts = true ->
    elems (crow m0 hp ts mk) sz p l -> same_below hp m0 mk -> (hp <= lim1)%N ->
    (p + N.of_nat (List.length l) * sz <= lim1)%N ->
    elems (rmem mk lim1 (YT ts)) sz p l.
  Proof.
    intros mk lim1 l p Hts H Hs Hl Hend. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    destruct (elems_nth' _ _ _ _ _ _ H E) as [src [Hr Hb]].
    apply (row_reloc m0 mk hp lim1 Hs Hl ts src _ x Hts Hr); [exact Hb |]. fold sz. nia.
  Qed.
End Crow.

(** ** One step of the pass *)

Lemma copy_one : forall m0 hp ts mk src dst v, rmem m0 hp (YT ts) src v -> (src + msize (YT ts) <= hp)%N ->
  same_below hp m0 mk -> crow m0 hp ts (copy_bytes mk dst src (msize (YT ts))) dst v.
Proof.
  intros m0 hp ts mk src dst v Hr Hb Hs. exists src. split; [exact Hr |].
  intros j Hj Hh. unfold copy_bytes.
  replace ((dst <=? dst + j)%N && (dst + j <? dst + msize (YT ts))%N) with true
    by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  rewrite Hs by lia. f_equal. lia.
Qed.

Lemma pre_snoc : forall m0 hp ts mk outN pre src v, rmem m0 hp (YT ts) src v -> (src + msize (YT ts) <= hp)%N ->
  same_below hp m0 mk -> (hp <= outN)%N ->
  elems (crow m0 hp ts mk) (msize (YT ts)) outN pre ->
  elems (crow m0 hp ts (copy_bytes mk (outN + N.of_nat (List.length pre) * msize (YT ts)) src (msize (YT ts))))
    (msize (YT ts)) outN (pre ++ [v]) /\
  same_below hp m0 (copy_bytes mk (outN + N.of_nat (List.length pre) * msize (YT ts)) src (msize (YT ts))).
Proof.
  intros m0 hp ts mk outN pre src v Hr Hb Hs Ho He. split.
  - apply elems_snoc.
    + apply (crow_frame m0 hp ts mk); [exact He |]. intros x Hx. unfold copy_bytes.
      replace ((outN + N.of_nat (List.length pre) * msize (YT ts) <=? x)%N && _) with false; [reflexivity |].
      symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
    + apply copy_one; assumption.
  - intros x Hx. unfold copy_bytes.
    replace ((outN + N.of_nat (List.length pre) * msize (YT ts) <=? x)%N && _) with false; [apply Hs; exact Hx |].
    symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
Qed.

Lemma tail_copy : forall m0 hp ts mk outN pre src l,
  elems (crow m0 hp ts mk) (msize (YT ts)) outN pre ->
  elems (rmem m0 hp (YT ts)) (msize (YT ts)) src l ->
  (src + N.of_nat (List.length l) * msize (YT ts) <= hp)%N ->
  same_below hp m0 mk -> (hp <= outN)%N ->
  elems (crow m0 hp ts (copy_bytes mk (outN + N.of_nat (List.length pre) * msize (YT ts)) src
                                   (N.of_nat (List.length l) * msize (YT ts)))) (msize (YT ts)) outN (pre ++ l) /\
  same_below hp m0 (copy_bytes mk (outN + N.of_nat (List.length pre) * msize (YT ts)) src
                                   (N.of_nat (List.length l) * msize (YT ts))).
Proof.
  intros m0 hp ts mk outN pre src l Hp Hl Hb Hs Ho. split.
  - apply elems_app.
    + apply (crow_frame m0 hp ts mk); [exact Hp |]. intros x Hx. unfold copy_bytes.
      replace ((outN + N.of_nat (List.length pre) * msize (YT ts) <=? x)%N && _) with false; [reflexivity |].
      symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
    + apply copy_rows; assumption.
  - intros x Hx. unfold copy_bytes.
    replace ((outN + N.of_nat (List.length pre) * msize (YT ts) <=? x)%N && _) with false; [apply Hs; exact Hx |].
    symmetry. apply andb_false_iff. left. apply N.leb_gt. lia.
Qed.

Section Pass.
  Variables (M : wmodule) (minus : bool) (ts : list gty).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis Hts : forallb flat_col ts = true.
  Let szN := msize (YT ts).
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 32)%N.
  Variables (m0 : N -> byte) (hp : N) (a b : list gv) (ca cb out ea eb tot : Z) (gs : list val) (pg : N).
  Hypothesis Hhp : (hp < 2 ^ 32)%N.
  Hypothesis Hea : ea <= Z.of_N hp.
  Hypothesis Heb : eb <= Z.of_N hp.
  Hypothesis Hout : Z.of_N hp <= out.
  Hypothesis Hmem : out + Z.of_nat (List.length a + List.length b) * sz <= Z.of_N (pg * page_size).
  Hypothesis Htop : out + Z.of_nat (List.length a + List.length b) * sz < 2 ^ 32.
  Hypothesis Hhpm : (hp <= pg * page_size)%N.

  Definition mvl (pa pb d kt r : Z) : list val :=
    [V32 pa; V32 ca; V32 pb; V32 cb; V32 out; V32 d; V32 ea; V32 eb; V32 kt; V64 r; V64 tot].

  Definition INV (mk : mem) (ar br pre : list gv) (pa pb : Z) : Prop :=
    0 <= pa /\ pa + Z.of_nat (List.length ar) * sz = ea /\ elems (rmem m0 hp (YT ts)) szN (Z.to_N pa) ar /\
    0 <= pb /\ pb + Z.of_nat (List.length br) * sz = eb /\ elems (rmem m0 hp (YT ts)) szN (Z.to_N pb) br /\
    elems (crow m0 hp ts (mem_bytes mk)) szN (Z.to_N out) pre /\
    pre ++ gm minus ar br = gm minus a b /\
    (List.length pre + List.length ar + List.length br <= List.length a + List.length b)%nat /\
    same_below hp m0 (mem_bytes mk) /\ mem_pages mk = pg.
  Lemma rel_eq : forall t x y, eval_rel t REq x y = (x =? y). Proof. reflexivity. Qed.


  Ltac gv := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app Z.eqb upd andb with_mem
         Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0, ?rel_eq;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : (_ =? _) = false |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma inb_true : forall mk x n, mem_pages mk = pg -> (x + n <= pg * page_size)%N -> in_bounds mk x n = true.
  Proof. intros mk x n P H. unfold in_bounds, mem_size. rewrite P. apply N.leb_le. exact H. Qed.

  Ltac fin_copy d pre v :=
    replace (out + Z.of_nat (List.length (pre ++ [v])) * sz) with (d + sz)
      by (unfold d; rewrite length_app; cbn [List.length]; lia);
    replace (Z.to_N d) with (Z.to_N out + N.of_nat (List.length pre) * szN)%N by (unfold d, sz; lia);
    replace (Z.to_N sz) with szN by (unfold sz; lia); reflexivity.

  Lemma iter : forall mk x ar y br pre pa pb kt r F,
    INV mk (x :: ar) (y :: br) pre pa pb -> (N.to_nat hp + 2 <= F)%nat ->
    exists mk' ar' br' pre' pa' pb' kt' r',
      seq (step M (exec F M)) (mv_body minus ts)
        (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      OBranch 0 (mk_state (mvl pa' pb' (out + Z.of_nat (List.length pre') * sz) kt' r') gs mk') [] /\
      INV mk' ar' br' pre' pa' pb' /\ (List.length ar' + List.length br' < List.length (x :: ar) + List.length (y :: br))%nat.
  Proof.
    intros mk x ar y br pre pa pb kt r F
      [Pa [Ea [Ra [Pb [Eb [Rb [Rp [Eg [Ln [Sb Pg]]]]]]]]]] HF.
    cbn [List.length elems] in Ea, Eb, Ra, Rb, Ln.
    destruct Ra as [Rx Ra]. destruct Rb as [Ry Rb].
    set (d := out + Z.of_nat (List.length pre) * sz).
    assert (Hd1 : d + sz <= out + Z.of_nat (List.length a + List.length b) * sz) by (unfold d; nia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; nia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; nia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; nia).
    assert (Web : wrap I32 eb = eb) by (apply wrap_small; nia).
    assert (Wd : wrap I32 d = d) by (apply wrap_small; unfold d in *; nia).
    assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; unfold d in *; nia).
    assert (Wpa1 : wrap I32 (pa + sz) = pa + sz) by (apply wrap_small; nia).
    assert (Wpb1 : wrap I32 (pb + sz) = pb + sz) by (apply wrap_small; nia).
    assert (Wd1 : wrap I32 (d + sz) = d + sz) by (apply wrap_small; unfold d in *; nia).
    assert (Na : (pa =? ea) = false) by (apply Z.eqb_neq; nia).
    assert (Nb : (pb =? eb) = false) by (apply Z.eqb_neq; nia).
    assert (Ia : in_bounds mk (Z.to_N pa) (Z.to_N sz) = true) by (apply inb_true; [exact Pg | unfold sz; nia]).
    assert (Ib : in_bounds mk (Z.to_N pb) (Z.to_N sz) = true) by (apply inb_true; [exact Pg | unfold sz; nia]).
    assert (Id : in_bounds mk (Z.to_N d) (Z.to_N sz) = true) by (apply inb_true; [exact Pg | unfold sz, d in *; nia]).
    destruct x as [| | | | xs | | | | | |]; cbn [rmem] in Rx; try contradiction.
    destruct y as [| | | | ys | | | | | |]; cbn [rmem] in Ry; try contradiction.
    assert (Mo : GirWasmProof.mono m0 (mem_bytes mk) hp hp) by (split; [exact Sb | lia]).
    assert (Rx' : flds (rmem (mem_bytes mk) hp) ts (Z.to_N pa) 0 xs)
      by (exact (GirWasmProof.rmem_mono (YT ts) _ _ _ _ _ (GT xs) Mo Rx)).
    assert (Ry' : flds (rmem (mem_bytes mk) hp) ts (Z.to_N pb) 0 ys)
      by (exact (GirWasmProof.rmem_mono (YT ts) _ _ _ _ _ (GT ys) Mo Ry)).
    destruct F as [|F1]; [lia |].
    assert (Hlok : lok 0 2 8 pa pb (mvl pa pb d kt r)) by (split; [reflexivity | split; [reflexivity | eexists; reflexivity]]).
    destruct (cmpb_spec M 1 0 2 8 F1 Hstr ltac:(lia) ltac:(lia) pa pb mk gs hp ltac:(nia) ltac:(nia)
                ltac:(unfold mem_size; rewrite Pg; exact Hhpm) Hhp ltac:(lia) ts _ xs ys [] Hlok Hts Rx' Ry')
      as [u [w [z [Du [Dw E]]]]].
    pose proof (gm_cons minus (GT xs) ar (GT ys) br) as G. rewrite (row_cmp_decs xs ys u w Du Dw) in G.
    unfold mvl in E |- *. unfold mv_body, adv, copy_row. change (Z.of_N (msize (YT ts))) with sz. gv. rewrite E. gv. rewrite rel_lt_c.
    destruct (vals_cmp u w) eqn:Ec.
    - (* equal *)
      gv. rewrite eqz_c. gv.
      destruct minus eqn:Em; gv.
      + exists mk, ar, br, pre, (pa + sz), (pb + sz), z, (wrap I64 (cmp_int Eq)).
        split; [reflexivity |]. split; [| cbn [List.length]; lia].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp |]. split; [try rewrite Em; rewrite <- Eg, G; reflexivity |]. split; [lia |]. auto.
      + gv.
        destruct (pre_snoc m0 hp ts (mem_bytes mk) (Z.to_N out) pre (Z.to_N pa) (GT xs) Rx ltac:(fold szN; nia)
                    Sb ltac:(lia) Rp) as [Rp2 Sb2].
        eexists _, ar, br, (pre ++ [GT xs]), (pa + sz), (pb + sz), z, (wrap I64 (cmp_int Eq)).
        split; [fin_copy d pre (GT xs) |].
        split; [| cbn [List.length]; lia].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
        split; [rewrite length_app; cbn [List.length]; lia |]. split; [exact Sb2 | exact Pg].
    - (* less *)
      gv.
      destruct (pre_snoc m0 hp ts (mem_bytes mk) (Z.to_N out) pre (Z.to_N pa) (GT xs) Rx ltac:(fold szN; nia)
                  Sb ltac:(lia) Rp) as [Rp2 Sb2].
      eexists _, ar, (GT ys :: br), (pre ++ [GT xs]), (pa + sz), pb, z, (wrap I64 (cmp_int Lt)).
      split; [fin_copy d pre (GT xs) |].
      split; [| cbn [List.length]; lia].
      split; [lia |]. split; [lia |].
      split; [replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra |].
      split; [exact Pb |]. split; [cbn [List.length]; lia |].
      split; [cbn [elems]; split; [exact Ry | exact Rb] |].
      split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
      split; [rewrite length_app; cbn [List.length] in *; lia |]. split; [exact Sb2 | exact Pg].
    - (* greater *)
      gv. rewrite eqz_c. gv.
      destruct minus eqn:Em; gv.
      + exists mk, (GT xs :: ar), br, pre, pa, (pb + sz), z, (wrap I64 (cmp_int Gt)).
        split; [reflexivity |]. split; [| cbn [List.length]; lia].
        split; [exact Pa |]. split; [cbn [List.length]; lia |].
        split; [cbn [elems]; split; [exact Rx | exact Ra] |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp |]. split; [try rewrite Em; rewrite <- Eg, G; reflexivity |]. split; [cbn [List.length] in *; lia |]. auto.
      + gv.
        destruct (pre_snoc m0 hp ts (mem_bytes mk) (Z.to_N out) pre (Z.to_N pb) (GT ys) Ry ltac:(fold szN; nia)
                    Sb ltac:(lia) Rp) as [Rp2 Sb2].
        eexists _, (GT xs :: ar), br, (pre ++ [GT ys]), pa, (pb + sz), z, (wrap I64 (cmp_int Gt)).
        split; [fin_copy d pre (GT ys) |].
        split; [| cbn [List.length]; lia].
        split; [exact Pa |]. split; [cbn [List.length]; lia |].
        split; [cbn [elems]; split; [exact Rx | exact Ra] |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
        split; [rewrite length_app; cbn [List.length] in *; lia |]. split; [exact Sb2 | exact Pg].
  Qed.

  Lemma exit_a : forall F mk br pre pa pb kt r, INV mk [] br pre pa pb ->
    seq (step M (exec F M)) (mv_body minus ts) (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
    OBranch 1 (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [].
  Proof.
    intros F mk br pre pa pb kt r [Pa [Ea _]]. cbn [List.length Z.of_nat] in Ea.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; lia).
    unfold mvl, mv_body. gv. rewrite (proj2 (Z.eqb_eq pa ea) ltac:(lia)). gv. reflexivity.
  Qed.

  Lemma exit_b : forall F mk x ar pre pa pb kt r, INV mk (x :: ar) [] pre pa pb ->
    seq (step M (exec F M)) (mv_body minus ts) (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
    OBranch 1 (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [].
  Proof.
    intros F mk x ar pre pa pb kt r [Pa [Ea [_ [Pb [Eb _]]]]]. cbn [List.length Z.of_nat] in Ea, Eb.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; nia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; nia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; nia).
    assert (Web : wrap I32 eb = eb) by (apply wrap_small; nia).
    assert (Na : (pa =? ea) = false) by (apply Z.eqb_neq; nia).
    unfold mvl, mv_body. gv. rewrite (proj2 (Z.eqb_eq pb eb) ltac:(lia)). gv. reflexivity.
  Qed.

  Lemma pass_loop : forall n mk ar br pre pa pb kt r F, INV mk ar br pre pa pb ->
    (List.length ar + List.length br <= n)%nat -> (n + N.to_nat hp + 3 <= F)%nat ->
    exists mk' ar' br' pre' pa' pb' kt' r',
      step M (exec F M) (ILoop None (mv_body minus ts))
        (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      OBranch 0 (mk_state (mvl pa' pb' (out + Z.of_nat (List.length pre') * sz) kt' r') gs mk') [] /\
      INV mk' ar' br' pre' pa' pb' /\ (ar' = [] \/ br' = []).
  Proof.
    induction n as [|n IH]; intros mk ar br pre pa pb kt r F HI Hn HF.
    - destruct ar; [| cbn in Hn; lia]. cbn [step]. rewrite (exit_a F mk _ pre pa pb kt r HI).
      exists mk, [], br, pre, pa, pb, kt, r. auto.
    - destruct ar as [|x ar].
      + cbn [step]. rewrite (exit_a F mk _ pre pa pb kt r HI). exists mk, [], br, pre, pa, pb, kt, r. auto.
      + destruct br as [|y br].
        * cbn [step]. rewrite (exit_b F mk x ar pre pa pb kt r HI). exists mk, (x :: ar), [], pre, pa, pb, kt, r. auto.
        * destruct (iter mk x ar y br pre pa pb kt r F HI ltac:(lia))
            as [mk1 [ar1 [br1 [pre1 [pa1 [pb1 [kt1 [r1 [E [HI1 Hlt]]]]]]]]]].
          cbn [step]. rewrite E. destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
          destruct (IH mk1 ar1 br1 pre1 pa1 pb1 kt1 r1 F0 HI1 ltac:(cbn [List.length] in *; lia) ltac:(lia))
            as [mk2 [ar2 [br2 [pre2 [pa2 [pb2 [kt2 [r2 [E2 R2]]]]]]]]].
          rewrite E2. exists mk2, ar2, br2, pre2, pa2, pb2, kt2, r2. auto.
  Qed.

  Lemma gm_tail : forall ar br, (ar = [] \/ br = []) -> gm minus ar br = ar ++ (if minus then [] else br).
  Proof.
    intros ar br [-> | ->].
    - rewrite gm_nil_l. reflexivity.
    - destruct ar as [|x ar]; [rewrite gm_nil_l; destruct minus; reflexivity |].
      rewrite gm_nil_r. destruct minus; rewrite ?app_nil_r; reflexivity.
  Qed.

  Lemma pass_tail : forall F mk ar br pre pa pb kt r, INV mk ar br pre pa pb -> (ar = [] \/ br = []) ->
    exists mk' L', seq (step M (exec F M)) (mv_tail minus sz)
        (mk_state (mvl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      ONormal (mk_state L' gs mk') [V32 (Z.of_nat (List.length (gm minus a b))); V32 out] /\
      elems (crow m0 hp ts (mem_bytes mk')) szN (Z.to_N out) (gm minus a b) /\
      same_below hp m0 (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    intros F mk ar br pre pa pb kt r [Pa [Ea [Ra [Pb [Eb [Rb [Rp [Eg [Ln [Sb Pg]]]]]]]]]] Hor.
    rewrite gm_tail in Eg by exact Hor.
    set (d := out + Z.of_nat (List.length pre) * sz).
    set (na := Z.of_nat (List.length ar) * sz).
    set (nb := Z.of_nat (List.length br) * sz).
    assert (Hla : (List.length pre + List.length ar <= List.length a + List.length b)%nat) by lia.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; unfold na in *; nia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; nia).
    assert (Wd : wrap I32 d = d) by (apply wrap_small; unfold d; nia).
    assert (Wsa : wrap I32 (ea - pa) = ea - pa) by (apply wrap_small; nia).
    assert (Wda : wrap I32 (d + (ea - pa)) = d + (ea - pa)) by (apply wrap_small; unfold d; nia).
    assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; unfold sz; lia).
    assert (Wout : wrap I32 out = out) by (apply wrap_small; nia).
    assert (Nz : (sz =? 0) = false) by (apply Z.eqb_neq; unfold sz; lia).
    assert (Ia1 : in_bounds mk (Z.to_N d) (Z.to_N (ea - pa)) = true)
      by (apply inb_true; [exact Pg | unfold d; nia]).
    assert (Ia2 : in_bounds mk (Z.to_N pa) (Z.to_N (ea - pa)) = true) by (apply inb_true; [exact Pg | nia]).
    destruct (tail_copy m0 hp ts (mem_bytes mk) (Z.to_N out) pre (Z.to_N pa) ar Rp Ra ltac:(fold szN; nia) Sb
                ltac:(lia)) as [Rp1 Sb1].
    replace (N.of_nat (List.length ar) * msize (YT ts))%N with (Z.to_N (ea - pa)) in Rp1, Sb1 by (unfold sz in *; nia).
    replace (Z.to_N out + N.of_nat (List.length pre) * msize (YT ts))%N with (Z.to_N d) in Rp1, Sb1
      by (unfold d, sz in *; nia).
    set (mk1 := mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N pa) (Z.to_N (ea - pa))) (mem_pages mk)).
    assert (P1 : mem_pages mk1 = pg) by exact Pg.
    unfold mvl, mv_tail, copy_rest. destruct minus eqn:Em.
    - gv. fold mk1.
      assert (Wdd : wrap I32 (d + (ea - pa) - out) = d + (ea - pa) - out) by (apply wrap_small; unfold d; nia).
      gv.
      exists mk1. eexists. split.
      + replace (d + (ea - pa) - out) with (Z.of_nat (List.length (pre ++ ar)) * sz)
          by (unfold d; rewrite length_app; nia).
        rewrite Z.div_mul by (unfold sz; lia). cbn [with_locals with_mem s_locals s_globals s_mem].
        rewrite wrap_small by (rewrite length_app in *; unfold sz in *; nia). rewrite <- Eg, app_nil_r. reflexivity.
      + rewrite <- Eg, app_nil_r. split; [exact Rp1 | split; [exact Sb1 | exact P1]].
    - assert (Hlb : (List.length pre + List.length ar + List.length br <= List.length a + List.length b)%nat) by lia.
      set (d1 := d + (ea - pa)).
      assert (Wd1x : wrap I32 d1 = d1) by (unfold d1; exact Wda).
      assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; unfold nb in *; nia).
      assert (Web : wrap I32 eb = eb) by (apply wrap_small; nia).
      assert (Wsb : wrap I32 (eb - pb) = eb - pb) by (apply wrap_small; nia).
      assert (Wdb : wrap I32 (d1 + (eb - pb)) = d1 + (eb - pb)) by (apply wrap_small; unfold d1, d; nia).
      assert (Wdd : wrap I32 (d1 + (eb - pb) - out) = d1 + (eb - pb) - out) by (apply wrap_small; unfold d1, d; nia).
      assert (Ib1 : in_bounds mk1 (Z.to_N d1) (Z.to_N (eb - pb)) = true)
        by (apply inb_true; [exact P1 | unfold d1, d; nia]).
      assert (Ib2 : in_bounds mk1 (Z.to_N pb) (Z.to_N (eb - pb)) = true) by (apply inb_true; [exact P1 | nia]).
      destruct (tail_copy m0 hp ts (mem_bytes mk1) (Z.to_N out) (pre ++ ar) (Z.to_N pb) br Rp1 Rb
                  ltac:(fold szN; nia) Sb1 ltac:(lia)) as [Rp2 Sb2].
      replace (N.of_nat (List.length br) * msize (YT ts))%N with (Z.to_N (eb - pb)) in Rp2, Sb2
        by (unfold sz in *; nia).
      replace (Z.to_N out + N.of_nat (List.length (pre ++ ar)) * msize (YT ts))%N with (Z.to_N d1) in Rp2, Sb2
        by (unfold d1, d, sz in *; rewrite length_app; nia).
      gv. fold mk1. fold d1. gv.
      eexists _, _. split.
      + replace (d1 + (eb - pb) - out) with (Z.of_nat (List.length (pre ++ ar ++ br)) * sz)
          by (unfold d1, d; rewrite !length_app; nia).
        rewrite Z.div_mul by (unfold sz; lia). cbn [with_locals with_mem s_locals s_globals s_mem].
        rewrite wrap_small by (rewrite !length_app in *; unfold sz in *; nia). rewrite <- Eg, app_assoc. reflexivity.
      + rewrite <- Eg, app_assoc. split; [exact Rp2 | split; [exact Sb2 | exact P1]].
  Qed.
End Pass.
