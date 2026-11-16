(** * WasmSortV: sorting a list of records into an array, deduplicated

    [f_sortv te cmpi]: a GIR list of [te] values ([YL te], list cells) to
    the array ([YV te]) of [sort_dedup cmp] of it, where the comparison
    block [cmpi] computes [cmp] (rows: [WasmRows.cmpb] and [row_cmp];
    pairs: key columns, then the value, and [pair_cmp]).

    - One pass over the cells counts them and checks strict sortedness.
    - One allocation: [n] rows when sorted, else [2 n] rows (X, then Y).
    - One pass copies the cells' elements into X ([memory.copy]); when the
      input was strictly sorted, X is the result.
    - Otherwise a natural merge sort: each pass scans X for two maximal
      strictly ascending runs, merges them into Y (the merge step of
      [WasmMergeV], which drops an element equal to one already taken),
      and so on; a run left alone is copied. When a pass wrote one
      segment, Y is the result; otherwise Y is copied back to X (one
      [memory.copy]) and the next pass starts. Each pass at least halves
      the number of descents, so there are at most [log2 n + 1] passes.

    The proof is generic in the element type, its comparison block and
    its comparison function ([Section Gen]); rows and pairs instantiate
    it. *)

From Stdlib Require Import ZArith NArith List Bool String Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmMergeV WasmCopy
  WasmCmpFuel.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.


(** ** The model: natural merge passes *)

Section Model.
  Variable cmp : gv -> gv -> comparison.
  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.

  Local Notation lt' := (fun a b => cmp a b = Lt).

  (** How many elements after [x] continue a strictly ascending run. *)
  Fixpoint runlen (x : gv) (l : list gv) : nat :=
    match l with
    | [] => O
    | y :: r => match cmp x y with Lt => S (runlen y r) | _ => O end
    end.

  (** Descents: adjacent pairs not strictly ascending. *)
  Fixpoint desc (l : list gv) : nat :=
    match l with
    | x :: ((y :: _) as r) => (match cmp x y with Lt => 0 | _ => 1 end + desc r)%nat
    | _ => O
    end.

  (** One pass: merge the first two runs, then the rest; a last run alone
      is kept. The second component counts the segments written. *)
  Fixpoint pass_f (fuel : nat) (l : list gv) : list gv * nat :=
    match fuel with
    | O => ([], O)
    | S f =>
        match l with
        | [] => ([], O)
        | x :: r =>
            match skipn (runlen x r) r with
            | [] => (l, 1%nat)
            | y :: r2 =>
                let (res, s) := pass_f f (skipn (runlen y r2) r2) in
                (gmerge cmp (x :: firstn (runlen x r) r) (y :: firstn (runlen y r2) r2) ++ res, S s)
            end
        end
    end.

  Lemma runlen_le : forall x r, (runlen x r <= List.length r)%nat.
  Proof.
    intros x r. revert x. induction r as [|y r IH]; intros x; cbn; [lia |].
    destruct (cmp x y); try lia. specialize (IH y). lia.
  Qed.

  Lemma run_sorted : forall x r, gsorted cmp (x :: firstn (runlen x r) r) = true.
  Proof.
    intros x r. revert x. induction r as [|y r IH]; intros x; cbn; [reflexivity |].
    destruct (cmp x y) eqn:E; try reflexivity. cbn. rewrite E. apply IH.
  Qed.

  Lemma desc_run : forall x r, desc (x :: r) =
    match skipn (runlen x r) r with [] => O | r' => S (desc r') end.
  Proof.
    intros x r. revert x. induction r as [|y r IH]; intros x; [reflexivity |].
    cbn [runlen]. change (desc (x :: y :: r)) with (match cmp x y with Lt => 0 | _ => 1 end + desc (y :: r))%nat.
    destruct (cmp x y); cbn [skipn]; try reflexivity. rewrite IH. reflexivity.
  Qed.

  Lemma desc_gsorted : forall l, gsorted cmp l = true -> desc l = O.
  Proof.
    intros l. induction l as [|x l IH]; [reflexivity |]. destruct l as [|y l]; [reflexivity |].
    intros H. cbn in H |- *. destruct (cmp x y); try discriminate. cbn. apply IH, H.
  Qed.

  Lemma desc_app : forall a b, (desc (a ++ b) <= desc a + 1 + desc b)%nat.
  Proof.
    induction a as [|x a IH]; intros b; [cbn; lia |].
    destruct a as [|y a].
    - destruct b as [|z b]; cbn; [lia |]. destruct (cmp x z); lia.
    - change ((x :: y :: a) ++ b) with (x :: y :: (a ++ b)).
      change (desc (x :: y :: a ++ b)) with (match cmp x y with Lt => 0 | _ => 1 end + desc (y :: a ++ b))%nat.
      change (desc (x :: y :: a)) with (match cmp x y with Lt => 0 | _ => 1 end + desc (y :: a))%nat.
      specialize (IH b). change ((y :: a) ++ b) with (y :: a ++ b) in IH. lia.
  Qed.

  Lemma gsorted_true' : forall l, StronglySorted lt' l -> gsorted cmp l = true.
  Proof.
    intros l S. induction S as [| x l S IH F]; [reflexivity |]. destruct l as [|y l]; [reflexivity |].
    cbn. inversion F as [| ? ? Fy _]; subst. rewrite Fy. exact IH.
  Qed.


  Lemma skipn_cons_len : forall {A} k (l : list A) y r2, skipn k l = y :: r2 -> (S (List.length r2) + k <= List.length l)%nat.
  Proof.
    intros A k l y r2 E. assert (E2 : List.length (skipn k l) = S (List.length r2)) by (rewrite E; reflexivity).
    rewrite length_skipn in E2. lia.
  Qed.

  Lemma pass_f_fuel : forall f1 f2 l, (List.length l <= f1)%nat -> (List.length l <= f2)%nat -> pass_f f1 l = pass_f f2 l.
  Proof.
    induction f1 as [|f1 IH]; intros f2 l H1 H2.
    - destruct l; [destruct f2; reflexivity | cbn in H1; lia].
    - destruct f2 as [|f2]; [destruct l; [reflexivity | cbn in H2; lia] |].
      destruct l as [|x r]; [reflexivity |]. cbn [pass_f].
      destruct (skipn (runlen x r) r) as [|y r2] eqn:Es; [reflexivity |].
      pose proof (skipn_cons_len _ _ _ _ Es) as Ly.
      rewrite (IH f2); [reflexivity | |]; rewrite length_skipn; cbn in H1, H2; lia.
  Qed.

  Lemma gmerge_len : forall A B, (List.length (gmerge cmp A B) <= List.length A + List.length B)%nat.
  Proof.
    induction A as [|a A IHA]; intros B; [cbn; lia |].
    induction B as [|b B IHB]; [rewrite gmerge_nil_r; cbn; lia |].
    rewrite gmerge_cons_cons. destruct (cmp a b); cbn [List.length];
      [specialize (IHA B) | specialize (IHA (b :: B)) |]; cbn [List.length] in *; lia.
  Qed.

  (** The facts about one pass, with enough fuel. *)
  Lemma pass_f_ok : forall f l, (List.length l <= f)%nat -> Forall P l ->
    let (res, s) := pass_f f l in
    Forall P res /\ (forall z, In z res <-> In z l) /\
    (2 * s <= desc l + 2)%nat /\ (l <> [] -> (1 <= s)%nat) /\ (1 <= s -> desc res + 1 <= s)%nat /\
    (s = 1%nat -> StronglySorted lt' res) /\ (List.length res <= List.length l)%nat.
  Proof.
    induction f as [|f IH]; intros l Hl Pl;
      (destruct l as [|x r]; [cbn; split; [constructor |]; split; [tauto |]; split; [lia |];
         split; [intros H; exfalso; apply H; reflexivity |]; split; [lia |]; split; [intros E; discriminate E | lia] |]).
    - cbn in Hl. lia.
    - cbn [pass_f]. pose proof (run_sorted x r) as Sx.
      assert (Px : Forall P (x :: firstn (runlen x r) r)).
      { rewrite <- (firstn_skipn (runlen x r) r) in Pl. inversion Pl; subst. constructor; [assumption |].
        apply Forall_app in H2. tauto. }
      destruct (skipn (runlen x r) r) as [|y r2] eqn:Es.
      + cbv beta iota. assert (Dx : desc (x :: r) = O) by (rewrite desc_run, Es; reflexivity). rewrite Dx.
        assert (Er : firstn (runlen x r) r = r)
          by (pose proof (firstn_skipn (runlen x r) r) as FS; rewrite Es, app_nil_r in FS; exact FS).
        rewrite Er in Sx.
        split; [exact Pl |]. split; [tauto |]. split; [lia |]. split; [lia |].
        split; [lia |].
        split; [| lia]. intros _. apply (gsorted_ok cmp P Htrans); assumption.
      + assert (Dx : desc (x :: r) = S (desc (y :: r2))) by (rewrite desc_run, Es; reflexivity). rewrite Dx.
        pose proof (run_sorted y r2) as Sy.
        assert (Hr : r = firstn (runlen x r) r ++ y :: firstn (runlen y r2) r2 ++ skipn (runlen y r2) r2)
          by (rewrite firstn_skipn, <- Es, firstn_skipn; reflexivity).
        assert (Pr : Forall P r) by (inversion Pl; assumption).
        rewrite Hr in Pr. apply Forall_app in Pr as [Pa Pr]. inversion Pr as [| ? ? Py Pr']; subst.
        apply Forall_app in Pr' as [Pb Pc].
        assert (Py' : Forall P (y :: firstn (runlen y r2) r2)) by (constructor; assumption).
        pose proof (skipn_cons_len _ _ _ _ Es) as Lr.
        assert (LL : List.length r = (List.length (firstn (runlen x r) r) +
                        S (List.length (firstn (runlen y r2) r2) + List.length (skipn (runlen y r2) r2)))%nat)
          by (rewrite Hr at 1; rewrite !length_app; cbn [List.length]; rewrite !length_app; reflexivity).
        specialize (IH (skipn (runlen y r2) r2) ltac:(rewrite length_skipn; cbn in Hl; lia) Pc).
        destruct (pass_f f (skipn (runlen y r2) r2)) as [res s] eqn:Ep.
        destruct IH as [Pres [Ires [S2 [S1 [Dres [Sres Lres]]]]]]. cbv beta iota.
        assert (Z0 : skipn (runlen y r2) r2 = [] -> res = [] /\ s = O)
          by (intros E; rewrite E in Ep; destruct f; cbn in Ep; injection Ep as <- <-; auto).
        set (A := x :: firstn (runlen x r) r) in *. set (B := y :: firstn (runlen y r2) r2) in *.
        assert (SA : StronglySorted lt' A) by (apply (gsorted_ok cmp P Htrans); assumption).
        assert (SB : StronglySorted lt' B) by (apply (gsorted_ok cmp P Htrans); assumption).
        assert (Smg : StronglySorted lt' (gmerge cmp A B)) by (apply (gmerge_sorted cmp P Heq Hanti Htrans); assumption).
        assert (Dmg : desc (gmerge cmp A B) = O) by (apply desc_gsorted, gsorted_true', Smg).
        assert (Img : forall z, In z (gmerge cmp A B) <-> In z A \/ In z B) by (apply (gmerge_in cmp P Heq); assumption).
        assert (Pmg : Forall P (gmerge cmp A B)).
        { apply Forall_forall. intros z Hz. apply Img in Hz as [Hz | Hz]; rewrite Forall_forall in Px, Py'; auto. }
        pose proof (gmerge_len A B) as Lmg.
        assert (LA : List.length A = S (List.length (firstn (runlen x r) r))) by reflexivity.
        assert (LB : List.length B = S (List.length (firstn (runlen y r2) r2))) by reflexivity.
        split; [apply Forall_app; split; assumption |].
        split.
        { intros z. rewrite in_app_iff, Img, Ires. cbn [In]. rewrite Hr at 1. unfold A, B.
          cbn [In]. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. tauto. }
        rewrite desc_run.
        destruct (skipn (runlen y r2) r2) as [|w c] eqn:Ec.
        * destruct (Z0 eq_refl) as [-> ->]. rewrite app_nil_r.
          split; [lia |]. split; [lia |]. split; [rewrite Dmg; lia |]. split; [intros _; exact Smg |].
          cbn [List.length] in *. lia.
        * specialize (S1 ltac:(discriminate)).
          split; [lia |]. split; [lia |].
          split; [intros _; pose proof (desc_app (gmerge cmp A B) res) as DA; rewrite Dmg in DA; lia |].
          split; [intros E1; lia |].
          rewrite length_app. cbn [List.length] in *. lia.
  Qed.

  (** Two strictly sorted lists of the same elements are equal. *)
  Lemma ss_unique : forall a b, Forall P a -> Forall P b -> StronglySorted lt' a -> StronglySorted lt' b ->
    (forall z, In z a <-> In z b) -> a = b.
  Proof.
    induction a as [|x a IH]; intros b Pa Pb Sa Sb I.
    - destruct b as [|y b]; [reflexivity |]. exfalso. apply (proj2 (I y)). left. reflexivity.
    - destruct b as [|y b]; [exfalso; apply (proj1 (I x)); left; reflexivity |].
      inversion Pa as [| ? ? Px Pa']; subst. inversion Pb as [| ? ? Py Pb']; subst.
      inversion Sa as [| ? ? Sa' Fa]; subst. inversion Sb as [| ? ? Sb' Fb]; subst.
      rewrite Forall_forall in Fa, Fb.
      assert (Exy : x = y).
      { destruct (proj1 (I x) (or_introl eq_refl)) as [-> | Hx]; [reflexivity |].
        destruct (proj2 (I y) (or_introl eq_refl)) as [<- | Hy]; [reflexivity |].
        specialize (Fa y Hy). specialize (Fb x Hx). cbn in Fa, Fb.
        pose proof (Htrans x y x Px Py Px Fa Fb) as L. rewrite Hrefl in L by exact Px. discriminate. }
      subst y. f_equal. apply IH; try assumption.
      intros z. split; intros Hz.
      + destruct (proj1 (I z) (or_intror Hz)) as [<- | H]; [| exact H].
        specialize (Fa x Hz). cbn in Fa. rewrite Hrefl in Fa by exact Px. discriminate.
      + destruct (proj2 (I z) (or_intror Hz)) as [<- | H]; [| exact H].
        specialize (Fb x Hz). cbn in Fb. rewrite Hrefl in Fb by exact Px. discriminate.
  Qed.

  Lemma sort_dedup_eq : forall l r, Forall P l -> Forall P r -> StronglySorted lt' r ->
    (forall z, In z r <-> In z l) -> r = sort_dedup cmp l.
  Proof.
    intros l r Pl Pr Sr Ir. destruct (sort_dedup_ok cmp P Heq Hrefl Hanti Htrans l Pl) as [S I].
    apply ss_unique; try assumption.
    - apply Forall_forall. intros z Hz. apply I in Hz. rewrite Forall_forall in Pl. auto.
    - intros z. rewrite Ir, I. tauto.
  Qed.
  Lemma desc_le : forall l, (desc l <= List.length l)%nat.
  Proof.
    induction l as [|x l IH]; [cbn; lia |]. destruct l as [|y l]; [cbn; lia |].
    change (desc (x :: y :: l)) with (match cmp x y with Lt => 0 | _ => 1 end + desc (y :: l))%nat.
    cbn [List.length] in *. destruct (cmp x y); lia.
  Qed.
End Model.

(** ** The code

    Locals: 0 pa (the parameter: the list), 1 p (the pass's cursor; first
    the list), 2 pb, 3 n, 4 X, 5 d (the next output row), 6 ea / q,
    7 eb / e, 8 kt (comparison scratch), 9 r (i64), 10 tot (i64), 11 Y,
    12 eX (the end of X's rows), 13 segs / prev, 14 c (the cell cursor),
    15 unsorted. The comparison block reads the rows at locals 0 and 2 and
    may change local 8. *)

Definition mtail (minus : bool) : list instr := copy_rest 0 6 ++ (if minus then [] else copy_rest 2 7).

Section Code.
  Variables (sz : Z) (cmpi : instr).

  (** The merge step ([WasmMergeV.mv_body] on any comparison block). *)
  Definition mvg (minus : bool) : list instr :=
    [ILocalGet 0; ILocalGet 6; IRel I32 REq; IBrIf 1;
     ILocalGet 2; ILocalGet 7; IRel I32 REq; IBrIf 1;
     cmpi; ILocalTee 9; IConst I64 0; IRel I64 RLtS;
     IIf None (copy_row sz 0 ++ adv sz 0)
       [ILocalGet 9; IEqz I64;
        IIf None ((if minus then [] else copy_row sz 0) ++ adv sz 0 ++ adv sz 2)
                 ((if minus then [] else copy_row sz 2) ++ adv sz 2)];
     IBr 0].

  (** Extend the run ending before local [k] while it ascends strictly. *)
  Definition scan (k : nat) : list instr :=
    [ILocalGet k; ILocalGet 12; IRel I32 REq; IBrIf 1;
     ILocalGet k; IConst I32 sz; IBin I32 BSub; ILocalSet 0;
     ILocalGet k; ILocalSet 2;
     cmpi; IConst I64 0; IRel I64 RLtS; IEqz I32; IBrIf 1;
     ILocalGet k; IConst I32 sz; IBin I32 BAdd; ILocalSet k;
     IBr 0].

  (** The loops inside blocks, as constants (so that symbolic evaluation
      stops at them and their lemmas apply). *)
  Definition scanblk (k : nat) : instr := IBlock None [ILoop None (scan k)].
  Definition mergeblk (minus : bool) : instr := IBlock None [ILoop None (mvg minus)].

  Definition pass_a1 : list instr :=
    [ILocalGet 1; ILocalGet 12; IRel I32 REq; IBrIf 1;
     ILocalGet 1; IConst I32 sz; IBin I32 BAdd; ILocalSet 6].
  Definition pass_a2 : list instr :=
    [ILocalGet 6; ILocalGet 12; IRel I32 REq;
     IIf None (copy_rest 1 12 ++ [ILocalGet 13; IConst I32 1; IBin I32 BAdd; ILocalSet 13; IBr 2]) [];
     ILocalGet 6; IConst I32 sz; IBin I32 BAdd; ILocalSet 7].
  Definition pass_a3 : list instr := [ILocalGet 1; ILocalSet 0; ILocalGet 6; ILocalSet 2].
  Definition pass_b2 : list instr :=
    [ILocalGet 13; IConst I32 1; IBin I32 BAdd; ILocalSet 13; ILocalGet 7; ILocalSet 1; IBr 0].

  Definition pass_body : list instr :=
    pass_a1 ++ scanblk 6 :: pass_a2 ++ scanblk 7 :: pass_a3 ++ mergeblk false :: mtail false ++ pass_b2.

  Definition passblk : instr := IBlock None [ILoop None pass_body].

  Definition outer_body : list instr :=
    [ILocalGet 4; ILocalSet 1; ILocalGet 11; ILocalSet 5; IConst I32 0; ILocalSet 13;
     passblk;
     ILocalGet 5; ILocalGet 11; IBin I32 BSub; IConst I32 sz; IBin I32 BDivU; ILocalSet 3;
     ILocalGet 13; IConst I32 1; IRel I32 REq; IBrIf 1;
     ILocalGet 4; ILocalGet 11; ILocalGet 5; ILocalGet 11; IBin I32 BSub; IMemCopy;
     ILocalGet 4; ILocalGet 5; ILocalGet 11; IBin I32 BSub; IBin I32 BAdd; ILocalSet 12;
     IBr 0].

  Definition ph1_body : list instr :=
    [ILocalGet 14; IEqz I32; IBrIf 1;
     ILocalGet 3; IConst I32 (2 ^ 32 - 1); IRel I32 REq; IIf None [IUnreachable] [];
     ILocalGet 3;
     IIf None [ILocalGet 13; IConst I32 8; IBin I32 BAdd; ILocalSet 0;
               ILocalGet 14; IConst I32 8; IBin I32 BAdd; ILocalSet 2;
               cmpi; IConst I64 0; IRel I64 RLtS; IEqz I32;
               IIf None [IConst I32 1; ILocalSet 15] []] [];
     ILocalGet 14; ILocalSet 13;
     ILocalGet 14; ILoad I32 None 0; ILocalSet 14;
     ILocalGet 3; IConst I32 1; IBin I32 BAdd; ILocalSet 3;
     IBr 0].

  Definition ph_alloc : list instr :=
    [ILocalGet 3; IExtendU; IConst I64 sz; IBin I64 BMul;
     ILocalGet 15; IExtendU; IConst I64 1; IBin I64 BAdd; IBin I64 BMul; ILocalSet 10;
     ILocalGet 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
     ILocalGet 10; IWrap; ICall 0; ILocalTee 4; ILocalSet 5].

  Definition ph2_body : list instr :=
    [ILocalGet 14; IEqz I32; IBrIf 1] ++ copy_row_w sz 5 14 8 ++
    [ILocalGet 5; IConst I32 sz; IBin I32 BAdd; ILocalSet 5;
     ILocalGet 14; ILoad I32 None 0; ILocalSet 14;
     IBr 0].

  Definition ph1blk : instr := IBlock None [ILoop None ph1_body].
  Definition ph2blk : instr := IBlock None [ILoop None ph2_body].
  Definition ph3blk : instr := IBlock None [ILoop None outer_body].

  Definition ph3 : list instr :=
    [ILocalGet 5; ILocalTee 11; ILocalSet 12;
     ph3blk;
     ILocalGet 11; ILocalSet 4].

  Definition sort_body : list instr :=
    [ILocalGet 0; ILocalSet 1; ILocalGet 0; ILocalSet 14; ph1blk] ++
    ph_alloc ++
    [ILocalGet 1; ILocalSet 14; ph2blk;
     ILocalGet 15; IIf None ph3 [];
     ILocalGet 4; ILocalGet 3].
End Code.

Definition f_sortv (te : gty) (cmpi : instr) : func :=
  mk_func [I32] [I32; I32] [I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32]
    (sort_body (Z.of_N (msize te)) cmpi).

Lemma copy_bytes_below : forall mk d s n x, (x < d)%N -> copy_bytes mk d s n x = mk x.
Proof.
  intros mk d s n x H. unfold copy_bytes.
  replace ((d <=? x)%N && _) with false by (symmetry; apply andb_false_iff; left; apply N.leb_gt; lia). reflexivity.
Qed.

Lemma copy_bytes_above : forall mk d s n x, (d + n <= x)%N -> copy_bytes mk d s n x = mk x.
Proof.
  intros mk d s n x H. unfold copy_bytes.
  replace (_ && (x <? d + n)%N) with false by (symmetry; apply andb_false_iff; right; apply N.ltb_ge; lia).
  reflexivity.
Qed.

Lemma same_below_copy : forall lim m mk d s n, same_below lim m mk -> (lim <= d)%N ->
  same_below lim m (copy_bytes mk d s n).
Proof. intros lim m mk d s n H Hd x Hx. rewrite copy_bytes_below by lia. apply H, Hx. Qed.


(** ** Rows that are copies of rows at the call *)

Section Good.
  Variables (te : gty) (m0 : N -> byte) (hp0 : N).
  Let szN := msize te.

  (** [v] at [dst] in [mk]: a byte copy of a [te] value [v] laid out
      below [hp0] in the memory [m0] of the call. *)
  Definition good (mk : N -> byte) (dst : N) (v : gv) : Prop :=
    exists src, rmem m0 hp0 te src v /\
      forall j, (j < szN)%N -> (src + j < hp0)%N -> mk (dst + j)%N = m0 (src + j)%N.

  Lemma good_copy : forall mk mk' src dst v, good mk src v ->
    (forall j, (j < szN)%N -> mk' (dst + j)%N = mk (src + j)%N) -> good mk' dst v.
  Proof.
    intros mk mk' src dst v [s0 [R B]] H. exists s0. split; [exact R |].
    intros j Hj Hh. rewrite H by exact Hj. apply B; assumption.
  Qed.

  Lemma elems_good_frame : forall mk mk' l p, elems (good mk) szN p l ->
    (forall x, (p <= x < p + N.of_nat (List.length l) * szN)%N -> mk' x = mk x) ->
    elems (good mk') szN p l.
  Proof.
    intros mk mk' l p H Hf. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    apply (good_copy mk mk' _ _ x (elems_nth' _ _ _ _ _ _ H E)). intros j Hj. apply Hf. nia.
  Qed.

  Lemma elems_good_copy : forall mk l src dst n, elems (good mk) szN src l ->
    n = (N.of_nat (List.length l) * szN)%N ->
    elems (good (copy_bytes mk dst src n)) szN dst l.
  Proof.
    intros mk l src dst n H ->. apply elems_intro. intros q x E.
    assert (Hq : (q < List.length l)%nat) by (apply nth_error_Some; congruence).
    apply (good_copy mk _ (src + N.of_nat q * szN)%N _ x (elems_nth' _ _ _ _ _ _ H E)). intros j Hj.
    unfold copy_bytes.
    replace ((dst <=? dst + N.of_nat q * szN + j)%N && (dst + N.of_nat q * szN + j <? dst + N.of_nat (List.length l) * szN)%N)
      with true by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; nia).
    f_equal. lia.
  Qed.

  (** The elements of the cells: copies of themselves. *)
  Lemma good_self : forall p v, rmem m0 hp0 te p v -> good m0 p v.
  Proof. intros p v H. exists p. split; [exact H | reflexivity]. Qed.
End Good.

(** ** The merge step on any element type *)

Definition gmc (cmp : gv -> gv -> comparison) (minus : bool) : list gv -> list gv -> list gv :=
  if minus then gminus cmp else gmerge cmp.

Lemma gmc_nil_l : forall cmp minus b, gmc cmp minus [] b = if minus then [] else b.
Proof. intros cmp [] b; reflexivity. Qed.

Lemma gmc_nil_r : forall cmp minus x a, gmc cmp minus (x :: a) [] = x :: a.
Proof. intros cmp [] x a; reflexivity. Qed.

Lemma gmc_cons : forall cmp minus x a y b, gmc cmp minus (x :: a) (y :: b) =
  match cmp x y with
  | Lt => x :: gmc cmp minus a (y :: b)
  | Eq => if minus then gmc cmp minus a b else x :: gmc cmp minus a b
  | Gt => if minus then gmc cmp minus (x :: a) b else y :: gmc cmp minus (x :: a) b
  end.
Proof. intros cmp [] x a y b; cbn; destruct (cmp x y); reflexivity. Qed.

Lemma gmc_tail : forall cmp minus ar br, (ar = [] \/ br = []) -> gmc cmp minus ar br = ar ++ (if minus then [] else br).
Proof.
  intros cmp minus ar br [-> | ->].
  - rewrite gmc_nil_l. reflexivity.
  - destruct ar as [|x ar]; [rewrite gmc_nil_l; destruct minus; reflexivity |].
    rewrite gmc_nil_r. destruct minus; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma copy_bytes_in : forall f d s n j, (j < n)%N -> copy_bytes f d s n (d + j)%N = f (s + j)%N.
Proof.
  intros f d s n j H. unfold copy_bytes.
  replace ((d <=? d + j)%N && (d + j <? d + n)%N) with true
    by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  f_equal. lia.
Qed.

Lemma inb_pages : forall mk pg x n, mem_pages mk = pg -> (x + n <= pg * page_size)%N -> in_bounds mk x n = true.
Proof. intros mk pg x n P H. unfold in_bounds, mem_size. rewrite P. apply N.leb_le. exact H. Qed.


Ltac gw := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app Z.eqb upd andb with_mem
       Nat.eqb Nat.leb Datatypes.length firstn mem_bytes mem_pages];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0, ?rel_lt_c, ?eqz_c;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : (_ =? _) = false |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

Section MergeG.
  Variables (M : wmodule) (te : gty) (cmpi : instr) (cmp : gv -> gv -> comparison).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  (** The comparison's fuel: [cf lim + 1] ([N.to_nat] for flat rows; more
      when a list column's elements hold strings). *)
  Context {cf : N -> nat} `{Hcfm : cf_mono cf}.
  Hypothesis Hcmp : forall F m lim L gs st pa pb x y, (cf lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
    exists z, step M (exec F M) cmpi (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (cmp x y))) :: st).
  Hypothesis Hreloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp te src v -> (forall j, (j < szN)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + szN <= lim1)%N -> rmem m1 lim1 te dst v.
  Variables (m0 : N -> byte) (hp0 : N).

  Lemma good_rmem : forall mk lim dst v, same_below hp0 m0 mk -> good te m0 hp0 mk dst v ->
    (hp0 <= lim)%N -> (dst + szN <= lim)%N -> rmem mk lim te dst v.
  Proof.
    intros mk lim dst v Hs [src [R B]] H1 H2. apply (Hreloc m0 mk hp0 lim src dst v Hs H1 R); [| exact H2].
    intros j Hj Hh. apply B; assumption.
  Qed.

  Variables (minus : bool) (a b : list gv) (out ea eb : Z) (v1 v3 v4 : val) (rest gs : list val) (pg : N) (mS : N -> byte).
  Hypothesis Hea : ea <= out.
  Hypothesis Heb : eb <= out.
  Hypothesis Hh0 : Z.of_N hp0 <= out.
  Hypothesis Hmem : out + Z.of_nat (List.length a + List.length b) * sz <= Z.of_N (pg * page_size).
  Hypothesis Htop : out + Z.of_nat (List.length a + List.length b) * sz < 2 ^ 32.

  Definition mgl (pa pb d kt r : Z) : list val :=
    [V32 pa; v1; V32 pb; v3; v4; V32 d; V32 ea; V32 eb; V32 kt; V64 r] ++ rest.

  Definition MINV (mk : mem) (ar br pre : list gv) (pa pb : Z) : Prop :=
    0 <= pa /\ pa + Z.of_nat (List.length ar) * sz = ea /\ elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pa) ar /\
    0 <= pb /\ pb + Z.of_nat (List.length br) * sz = eb /\ elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pb) br /\
    elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N out) pre /\
    pre ++ gmc cmp minus ar br = gmc cmp minus a b /\
    (List.length pre + List.length ar + List.length br <= List.length a + List.length b)%nat /\
    same_below hp0 m0 (mem_bytes mk) /\ same_below (Z.to_N out) mS (mem_bytes mk) /\ mem_pages mk = pg.

  (** Copying row [v] from [src] to the next output row. *)
  Lemma push_row : forall mk ar br pre pa pb src v,
    0 <= pa -> pa + Z.of_nat (List.length ar) * sz <= out -> elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pa) ar ->
    0 <= pb -> pb + Z.of_nat (List.length br) * sz <= out -> elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pb) br ->
    elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N out) pre ->
    good te m0 hp0 (mem_bytes mk) src v ->
    same_below hp0 m0 (mem_bytes mk) -> same_below (Z.to_N out) mS (mem_bytes mk) ->
    let mk' := copy_bytes (mem_bytes mk) (Z.to_N out + N.of_nat (List.length pre) * szN) src szN in
    elems (good te m0 hp0 mk') szN (Z.to_N pa) ar /\ elems (good te m0 hp0 mk') szN (Z.to_N pb) br /\
    elems (good te m0 hp0 mk') szN (Z.to_N out) (pre ++ [v]) /\
    same_below hp0 m0 mk' /\ same_below (Z.to_N out) mS mk'.
  Proof.
    intros mk ar br pre pa pb src v Pa Ea Ra Pb Eb Rb Rp Gv S0 S1 mk'. unfold sz in *; unfold szN in *.
    split; [apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact Ra |]; intros x Hx; apply copy_bytes_below; nia |].
    split; [apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact Rb |]; intros x Hx; apply copy_bytes_below; nia |].
    split; [| split; apply same_below_copy; try assumption; lia].
    apply elems_snoc.
    - apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact Rp |]. intros x Hx. apply copy_bytes_below. lia.
    - apply (good_copy te m0 hp0 (mem_bytes mk) mk' src _ v Gv). intros j Hj. apply copy_bytes_in. exact Hj.
  Qed.

  Lemma push_row_w : forall mk ar br pre pa pb src v (mk'' : N -> byte),
    0 <= pa -> pa + Z.of_nat (List.length ar) * sz <= out -> elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pa) ar ->
    0 <= pb -> pb + Z.of_nat (List.length br) * sz <= out -> elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N pb) br ->
    elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N out) pre ->
    good te m0 hp0 (mem_bytes mk) src v ->
    same_below hp0 m0 (mem_bytes mk) -> same_below (Z.to_N out) mS (mem_bytes mk) ->
    (forall x, mk'' x = copy_bytes (mem_bytes mk) (Z.to_N out + N.of_nat (List.length pre) * szN) src szN x) ->
    elems (good te m0 hp0 mk'') szN (Z.to_N pa) ar /\ elems (good te m0 hp0 mk'') szN (Z.to_N pb) br /\
    elems (good te m0 hp0 mk'') szN (Z.to_N out) (pre ++ [v]) /\
    same_below hp0 m0 mk'' /\ same_below (Z.to_N out) mS mk''.
  Proof.
    intros mk ar br pre pa pb src v mk'' Pa Ea Ra Pb Eb Rb Rp Gv S0 S1 Hx.
    destruct (push_row mk ar br pre pa pb src v Pa Ea Ra Pb Eb Rb Rp Gv S0 S1) as [A1 [A2 [A3 [A4 A5]]]].
    split; [apply (elems_good_frame te m0 hp0 _ mk'' _ _ A1); intros x _; apply Hx |].
    split; [apply (elems_good_frame te m0 hp0 _ mk'' _ _ A2); intros x _; apply Hx |].
    split; [apply (elems_good_frame te m0 hp0 _ mk'' _ _ A3); intros x _; apply Hx |].
    split; intros x Hl; rewrite Hx; [apply A4 | apply A5]; exact Hl.
  Qed.

  Lemma szg_mod8 : sz mod 8 = 0.
  Proof. unfold sz. change 8 with (Z.of_N 8). rewrite <- N2Z.inj_mod, Hm8. reflexivity. Qed.

  Lemma cwg_eq : forall mk (pre : list gv) src, 0 <= src -> src + sz <= out ->
    forall x, mem_bytes (cwm mk (Z.to_N out + N.of_nat (List.length pre) * szN) (Z.to_N src) (Z.to_nat (sz / 8)) 0) x =
              copy_bytes (mem_bytes mk) (Z.to_N out + N.of_nat (List.length pre) * szN) (Z.to_N src) szN x.
  Proof.
    intros mk pre src H0 H1 x. rewrite cwm_row; [| unfold sz; lia | exact szg_mod8 | unfold sz in *; right; nia].
    f_equal; unfold sz; lia.
  Qed.

  Ltac cpyg srcl dv sv :=
    rewrite ?seq_app; try unfold with_locals; try unfold with_mem; cbn [s_locals s_globals s_mem];
    rewrite (copy_row_w_eq M _ 5 srcl sz 0 _ gs _ [] dv sv)
      by (first [reflexivity | exact szg_mod8 | unfold sz in *; lia | unfold dv, sz in *; nia]);
    rewrite ?N.add_0_r; gw.

  Ltac fin_copy d pre v :=
    replace (out + Z.of_nat (List.length (pre ++ [v])) * sz) with (d + sz)
      by (unfold d; rewrite length_app; cbn [List.length]; lia);
    replace (Z.to_N d) with (Z.to_N out + N.of_nat (List.length pre) * szN)%N by (unfold d, sz; lia);
    replace (Z.to_N sz) with szN by (unfold sz; lia); reflexivity.

  Lemma iterg : forall mk x ar y br pre pa pb kt r F,
    MINV mk (x :: ar) (y :: br) pre pa pb -> (cf (Z.to_N out) + 1 < F)%nat ->
    exists mk' ar' br' pre' pa' pb' kt' r',
      seq (step M (exec F M)) (mvg sz cmpi minus)
        (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      OBranch 0 (mk_state (mgl pa' pb' (out + Z.of_nat (List.length pre') * sz) kt' r') gs mk') [] /\
      MINV mk' ar' br' pre' pa' pb' /\ (List.length ar' + List.length br' < List.length (x :: ar) + List.length (y :: br))%nat.
  Proof.
    intros mk x ar y br pre pa pb kt r F
      [Pa [Ea [Ra [Pb [Eb [Rb [Rp [Eg [Ln [Sb [Sf Pg]]]]]]]]]]] HF.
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
    assert (Ia : in_bounds mk (Z.to_N pa) (Z.to_N sz) = true) by (apply (inb_pages _ pg); [exact Pg | unfold sz; nia]).
    assert (Ib : in_bounds mk (Z.to_N pb) (Z.to_N sz) = true) by (apply (inb_pages _ pg); [exact Pg | unfold sz; nia]).
    (* Linear once d >= 0: the products are the ones Hd1, Hmem and Htop
       bound. Unfolding d for nia here took 20 to 60 s. *)
    assert (Szp : 0 < sz) by (unfold sz; lia).
    assert (D0 : 0 <= d) by (unfold d; pose proof (Zle_0_nat (List.length pre)); nia).
    assert (Id : in_bounds mk (Z.to_N d) (Z.to_N sz) = true)
      by (apply (inb_pages _ pg); [exact Pg | clear - Hd1 Hmem Szp D0; lia]).
    assert (Bd : (Z.to_N d + Z.to_N sz <= mem_size mk)%N) by (apply N.leb_le; exact Id).
    assert (Ba : (Z.to_N pa + 0 + Z.to_N sz <= mem_size mk)%N) by (rewrite N.add_0_r; apply N.leb_le; exact Ia).
    assert (Bb : (Z.to_N pb + 0 + Z.to_N sz <= mem_size mk)%N) by (rewrite N.add_0_r; apply N.leb_le; exact Ib).
    assert (Rd : 0 <= d < 2 ^ 32) by (clear - Hd1 Htop Szp D0; lia).
    assert (Rx' : rmem (mem_bytes mk) (Z.to_N out) te (Z.to_N pa) x)
      by (apply good_rmem; [exact Sb | exact Rx | lia | unfold sz in *; nia]).
    assert (Ry' : rmem (mem_bytes mk) (Z.to_N out) te (Z.to_N pb) y)
      by (apply good_rmem; [exact Sb | exact Ry | lia | unfold sz in *; nia]).
    assert (Hlim : (Z.to_N out <= mem_size mk)%N) by (unfold mem_size; rewrite Pg; nia).
    destruct (Hcmp F mk (Z.to_N out) (mgl pa pb d kt r) gs [] pa pb x y HF Hlim ltac:(nia) ltac:(nia) ltac:(nia)
                eq_refl eq_refl ltac:(eexists; reflexivity) Rx' Ry') as [z E].
    pose proof (gmc_cons cmp minus x ar y br) as G.
    unfold mgl in E |- *. cbn [List.app] in E |- *. unfold mvg, adv, copy_row. gw. rewrite E. gw.
    destruct (cmp x y) eqn:Ec.
    - (* equal *)
      gw. destruct minus eqn:Em; gw.
      + exists mk, ar, br, pre, (pa + sz), (pb + sz), z, (wrap I64 (cmp_int Eq)).
        split; [reflexivity |]. split; [| cbn [List.length]; lia].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp |]. split; [try rewrite Em; rewrite <- Eg, G; reflexivity |]. split; [lia |]. auto.
      + cpyg 0%nat d pa.
        destruct (push_row_w mk ar br pre (pa + sz) (pb + sz) (Z.to_N pa) x _ ltac:(lia) ltac:(lia)
                    ltac:(replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra)
                    ltac:(lia) ltac:(lia)
                    ltac:(replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb)
                    Rp Rx Sb Sf (cwg_eq mk pre pa ltac:(lia) ltac:(lia))) as [Ra2 [Rb2 [Rp2 [Sb2 Sf2]]]].
        eexists _, ar, br, (pre ++ [x]), (pa + sz), (pb + sz), z, (wrap I64 (cmp_int Eq)).
        split; [fin_copy d pre x |].
        split; [| cbn [List.length]; lia].
        split; [lia |]. split; [lia |]. split; [exact Ra2 |].
        split; [lia |]. split; [lia |]. split; [exact Rb2 |].
        split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
        split; [rewrite length_app; cbn [List.length]; lia |]. split; [exact Sb2 | split; [exact Sf2 | exact (eq_trans (cwm_pages _ _ _ _ _) Pg)]].
    - (* less *)
      gw. cpyg 0%nat d pa.
      destruct (push_row_w mk ar (y :: br) pre (pa + sz) pb (Z.to_N pa) x _ ltac:(lia) ltac:(lia)
                  ltac:(replace (Z.to_N (pa + sz)) with (Z.to_N pa + szN)%N by (unfold sz; lia); exact Ra)
                  ltac:(lia) ltac:(cbn [List.length]; lia) ltac:(cbn [elems]; split; [exact Ry | exact Rb])
                  Rp Rx Sb Sf (cwg_eq mk pre pa ltac:(lia) ltac:(lia))) as [Ra2 [Rb2 [Rp2 [Sb2 Sf2]]]].
      eexists _, ar, (y :: br), (pre ++ [x]), (pa + sz), pb, z, (wrap I64 (cmp_int Lt)).
      split; [fin_copy d pre x |].
      split; [| cbn [List.length]; lia].
      split; [lia |]. split; [lia |]. split; [exact Ra2 |].
      split; [exact Pb |]. split; [cbn [List.length]; lia |]. split; [exact Rb2 |].
      split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
      split; [rewrite length_app; cbn [List.length] in *; lia |]. split; [exact Sb2 | split; [exact Sf2 | exact (eq_trans (cwm_pages _ _ _ _ _) Pg)]].
    - (* greater *)
      gw. destruct minus eqn:Em; gw.
      + exists mk, (x :: ar), br, pre, pa, (pb + sz), z, (wrap I64 (cmp_int Gt)).
        split; [reflexivity |]. split; [| cbn [List.length]; lia].
        split; [exact Pa |]. split; [cbn [List.length]; lia |].
        split; [cbn [elems]; split; [exact Rx | exact Ra] |].
        split; [lia |]. split; [lia |].
        split; [replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb |].
        split; [exact Rp |]. split; [try rewrite Em; rewrite <- Eg, G; reflexivity |]. split; [cbn [List.length] in *; lia |]. auto.
      + cpyg 2%nat d pb.
        destruct (push_row_w mk (x :: ar) br pre pa (pb + sz) (Z.to_N pb) y _ ltac:(lia) ltac:(cbn [List.length]; lia)
                    ltac:(cbn [elems]; split; [exact Rx | exact Ra]) ltac:(lia) ltac:(lia)
                    ltac:(replace (Z.to_N (pb + sz)) with (Z.to_N pb + szN)%N by (unfold sz; lia); exact Rb)
                    Rp Ry Sb Sf (cwg_eq mk pre pb ltac:(lia) ltac:(lia))) as [Ra2 [Rb2 [Rp2 [Sb2 Sf2]]]].
        eexists _, (x :: ar), br, (pre ++ [y]), pa, (pb + sz), z, (wrap I64 (cmp_int Gt)).
        split; [fin_copy d pre y |].
        split; [| cbn [List.length]; lia].
        split; [exact Pa |]. split; [cbn [List.length]; lia |]. split; [exact Ra2 |].
        split; [lia |]. split; [lia |]. split; [exact Rb2 |].
        split; [exact Rp2 |]. split; [try rewrite Em; rewrite <- Eg, G, <- app_assoc; reflexivity |].
        split; [rewrite length_app; cbn [List.length] in *; lia |]. split; [exact Sb2 | split; [exact Sf2 | exact (eq_trans (cwm_pages _ _ _ _ _) Pg)]].
  Qed.

  Lemma exitg_a : forall F mk br pre pa pb kt r, MINV mk [] br pre pa pb ->
    seq (step M (exec F M)) (mvg sz cmpi minus) (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
    OBranch 1 (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [].
  Proof.
    intros F mk br pre pa pb kt r [Pa [Ea _]]. cbn [List.length Z.of_nat] in Ea.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; lia).
    unfold mgl, mvg. cbn [List.app]. gw. rewrite (proj2 (Z.eqb_eq pa ea) ltac:(lia)). gw. reflexivity.
  Qed.

  Lemma exitg_b : forall F mk x ar pre pa pb kt r, MINV mk (x :: ar) [] pre pa pb ->
    seq (step M (exec F M)) (mvg sz cmpi minus) (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
    OBranch 1 (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [].
  Proof.
    intros F mk x ar pre pa pb kt r [Pa [Ea [_ [Pb [Eb _]]]]]. cbn [List.length Z.of_nat] in Ea, Eb.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; nia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; nia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; nia).
    assert (Web : wrap I32 eb = eb) by (apply wrap_small; nia).
    assert (Na : (pa =? ea) = false) by (apply Z.eqb_neq; nia).
    unfold mgl, mvg. cbn [List.app]. gw. rewrite (proj2 (Z.eqb_eq pb eb) ltac:(lia)). gw. reflexivity.
  Qed.

  Lemma loopg : forall n mk ar br pre pa pb kt r F, MINV mk ar br pre pa pb ->
    (List.length ar + List.length br <= n)%nat -> (n + cf (Z.to_N out) + 1 < F)%nat ->
    exists mk' ar' br' pre' pa' pb' kt' r',
      step M (exec F M) (ILoop None (mvg sz cmpi minus))
        (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      OBranch 0 (mk_state (mgl pa' pb' (out + Z.of_nat (List.length pre') * sz) kt' r') gs mk') [] /\
      MINV mk' ar' br' pre' pa' pb' /\ (ar' = [] \/ br' = []).
  Proof.
    induction n as [|n IH]; intros mk ar br pre pa pb kt r F HI Hn HF.
    - destruct ar; [| cbn in Hn; lia]. cbn [step]. rewrite (exitg_a F mk _ pre pa pb kt r HI).
      exists mk, [], br, pre, pa, pb, kt, r. auto.
    - destruct ar as [|x ar].
      + cbn [step]. rewrite (exitg_a F mk _ pre pa pb kt r HI). exists mk, [], br, pre, pa, pb, kt, r. auto.
      + destruct br as [|y br].
        * cbn [step]. rewrite (exitg_b F mk x ar pre pa pb kt r HI). exists mk, (x :: ar), [], pre, pa, pb, kt, r. auto.
        * destruct (iterg mk x ar y br pre pa pb kt r F HI ltac:(lia))
            as [mk1 [ar1 [br1 [pre1 [pa1 [pb1 [kt1 [r1 [E [HI1 Hlt]]]]]]]]]].
          cbn [step]. rewrite E. destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
          destruct (IH mk1 ar1 br1 pre1 pa1 pb1 kt1 r1 F0 HI1 ltac:(cbn [List.length] in *; lia) ltac:(lia))
            as [mk2 [ar2 [br2 [pre2 [pa2 [pb2 [kt2 [r2 [E2 R2]]]]]]]]].
          rewrite E2. exists mk2, ar2, br2, pre2, pa2, pb2, kt2, r2. auto.
  Qed.

  Lemma app_copy : forall mk outN pre src l, elems (good te m0 hp0 mk) szN outN pre -> elems (good te m0 hp0 mk) szN src l ->
    elems (good te m0 hp0 (copy_bytes mk (outN + N.of_nat (List.length pre) * szN) src (N.of_nat (List.length l) * szN)))
      szN outN (pre ++ l).
  Proof.
    intros mk outN pre src l Hp Hl. apply elems_app.
    - apply (elems_good_frame te m0 hp0 mk); [exact Hp |]. intros x Hx. apply copy_bytes_below. lia.
    - apply (elems_good_copy te m0 hp0 mk l src); [exact Hl | reflexivity].
  Qed.

  Lemma tailg : forall F mk ar br pre pa pb kt r, MINV mk ar br pre pa pb -> (ar = [] \/ br = []) ->
    exists mk', seq (step M (exec F M)) (mtail minus)
        (mk_state (mgl pa pb (out + Z.of_nat (List.length pre) * sz) kt r) gs mk) [] =
      ONormal (mk_state (mgl pa pb (out + Z.of_nat (List.length (gmc cmp minus a b)) * sz) kt r) gs mk') [] /\
      elems (good te m0 hp0 (mem_bytes mk')) szN (Z.to_N out) (gmc cmp minus a b) /\
      same_below hp0 m0 (mem_bytes mk') /\ same_below (Z.to_N out) mS (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    intros F mk ar br pre pa pb kt r [Pa [Ea [Ra [Pb [Eb [Rb [Rp [Eg [Ln [Sb [Sf Pg]]]]]]]]]]] Hor.
    rewrite gmc_tail in Eg by exact Hor.
    set (d := out + Z.of_nat (List.length pre) * sz).
    assert (Hla : (List.length pre + List.length ar <= List.length a + List.length b)%nat) by lia.
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; nia).
    assert (Wea : wrap I32 ea = ea) by (apply wrap_small; nia).
    assert (Wd : wrap I32 d = d) by (apply wrap_small; unfold d; nia).
    assert (Wsa : wrap I32 (ea - pa) = ea - pa) by (apply wrap_small; nia).
    assert (Wda : wrap I32 (d + (ea - pa)) = d + (ea - pa)) by (apply wrap_small; unfold d; nia).
    assert (Ia1 : in_bounds mk (Z.to_N d) (Z.to_N (ea - pa)) = true)
      by (apply (inb_pages _ pg); [exact Pg | unfold d; nia]).
    assert (Ia2 : in_bounds mk (Z.to_N pa) (Z.to_N (ea - pa)) = true) by (apply (inb_pages _ pg); [exact Pg | nia]).
    pose proof (app_copy (mem_bytes mk) (Z.to_N out) pre (Z.to_N pa) ar Rp Ra) as Rp1.
    replace (N.of_nat (List.length ar) * szN)%N with (Z.to_N (ea - pa)) in Rp1 by (unfold sz in *; nia).
    replace (Z.to_N out + N.of_nat (List.length pre) * szN)%N with (Z.to_N d) in Rp1 by (unfold d, sz in *; nia).
    set (mk1 := mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N pa) (Z.to_N (ea - pa))) (mem_pages mk)).
    assert (P1 : mem_pages mk1 = pg) by exact Pg.
    assert (Sb1 : same_below hp0 m0 (mem_bytes mk1)) by (apply same_below_copy; [exact Sb | unfold d; lia]).
    assert (Sf1 : same_below (Z.to_N out) mS (mem_bytes mk1)) by (apply same_below_copy; [exact Sf | unfold d; nia]).
    unfold mgl, mtail, copy_rest. cbn [List.app]. destruct minus eqn:Em.
    - try rewrite Em in Eg. cbv iota in Eg. rewrite app_nil_r in Eg.
      gw. fold mk1. exists mk1. split.
      + replace (d + (ea - pa)) with (out + Z.of_nat (List.length (pre ++ ar)) * sz)
          by (unfold d; rewrite length_app; nia).
        rewrite Eg. reflexivity.
      + rewrite <- Eg. split; [exact Rp1 | split; [exact Sb1 | split; [exact Sf1 | exact P1]]].
    - try rewrite Em in Eg. cbv iota in Eg. set (d1 := d + (ea - pa)).
      assert (Wd1x : wrap I32 d1 = d1) by (unfold d1; exact Wda).
      assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; nia).
      assert (Web : wrap I32 eb = eb) by (apply wrap_small; nia).
      assert (Wsb : wrap I32 (eb - pb) = eb - pb) by (apply wrap_small; nia).
      assert (Wdb : wrap I32 (d1 + (eb - pb)) = d1 + (eb - pb)) by (apply wrap_small; unfold d1, d; nia).
      assert (Ib1 : in_bounds mk1 (Z.to_N d1) (Z.to_N (eb - pb)) = true)
        by (apply (inb_pages _ pg); [exact P1 | unfold d1, d; nia]).
      assert (Ib2 : in_bounds mk1 (Z.to_N pb) (Z.to_N (eb - pb)) = true) by (apply (inb_pages _ pg); [exact P1 | nia]).
      assert (Rb1 : elems (good te m0 hp0 (mem_bytes mk1)) szN (Z.to_N pb) br).
      { apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact Rb |]. intros x Hx. cbn [mem_bytes mk1].
        apply copy_bytes_below. unfold d, sz in *. nia. }
      pose proof (app_copy (mem_bytes mk1) (Z.to_N out) (pre ++ ar) (Z.to_N pb) br Rp1 Rb1) as Rp2.
      replace (N.of_nat (List.length br) * szN)%N with (Z.to_N (eb - pb)) in Rp2 by (unfold sz in *; nia).
      replace (Z.to_N out + N.of_nat (List.length (pre ++ ar)) * szN)%N with (Z.to_N d1) in Rp2
        by (unfold d1, d, sz in *; rewrite length_app; nia).
      gw. fold mk1. fold d1. gw.
      eexists. split.
      + replace (d1 + (eb - pb)) with (out + Z.of_nat (List.length (pre ++ ar ++ br)) * sz)
          by (unfold d1, d; rewrite !length_app; nia).
        rewrite Eg. reflexivity.
      + rewrite <- Eg. rewrite <- app_assoc in Rp2. split; [exact Rp2 |].
        split; [apply same_below_copy; [exact Sb1 | unfold d1, d; nia] |].
        split; [apply same_below_copy; [exact Sf1 | unfold d1, d; nia] | exact P1].
  Qed.

  (** The whole merge: the loop, then the tails. *)
  Lemma mergeg : forall F mk pa pb kt r, MINV mk a b [] pa pb ->
    (List.length a + List.length b + cf (Z.to_N out) + 2 < F)%nat ->
    exists mk' pa' pb' kt' r',
      seq (step M (exec F M)) (IBlock None [ILoop None (mvg sz cmpi minus)] :: mtail minus)
        (mk_state (mgl pa pb out kt r) gs mk) [] =
      ONormal (mk_state (mgl pa' pb' (out + Z.of_nat (List.length (gmc cmp minus a b)) * sz) kt' r') gs mk') [] /\
      elems (good te m0 hp0 (mem_bytes mk')) szN (Z.to_N out) (gmc cmp minus a b) /\
      same_below hp0 m0 (mem_bytes mk') /\ same_below (Z.to_N out) mS (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    intros F mk pa pb kt r HI HF.
    destruct (loopg (List.length a + List.length b) mk a b [] pa pb kt r F HI ltac:(lia) ltac:(lia))
      as [mk1 [ar1 [br1 [pre1 [pa1 [pb1 [kt1 [r1 [E1 [HI1 Hor]]]]]]]]]].
    cbn [List.length Z.of_nat] in E1. rewrite Z.mul_0_l, Z.add_0_r in E1.
    cbn [seq]. rewrite step_block, seq1, E1. cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app].
    destruct (tailg F mk1 ar1 br1 pre1 pa1 pb1 kt1 r1 HI1 Hor) as [mk2 [E2 R2]].
    rewrite E2. exists mk2, pa1, pb1, kt1, r1. auto.
  Qed.
End MergeG.

Lemma elems_split : forall (R : N -> gv -> Prop) sz l1 l2 p, elems R sz p (l1 ++ l2) ->
  elems R sz p l1 /\ elems R sz (p + N.of_nat (List.length l1) * sz)%N l2.
Proof.
  intros R sz. induction l1 as [|y l IH]; intros l2 p H; cbn [elems List.app List.length] in *.
  - rewrite N.add_0_r. split; [exact I | exact H].
  - destruct H as [Hy H]. destruct (IH l2 _ H) as [H1 H2]. split; [split; assumption |].
    replace (p + N.of_nat (S (List.length l)) * sz)%N with (p + sz + N.of_nat (List.length l) * sz)%N by lia. exact H2.
Qed.

Definition SL (pa p pb n X d ea eb kt r tot Y eX sg c u : Z) : list val :=
  [V32 pa; V32 p; V32 pb; V32 n; V32 X; V32 d; V32 ea; V32 eb; V32 kt; V64 r; V64 tot;
   V32 Y; V32 eX; V32 sg; V32 c; V32 u].

Lemma lt_eqz_c : forall c, (bool_val (eval_rel I64 RLtS (wrap I64 (cmp_int c)) (wrap I64 0))) =
  V32 (match c with Lt => 1 | _ => 0 end).
Proof. intros []; reflexivity. Qed.


Lemma app_copy2 : forall te m0 hp0 mk outN pre src l,
  elems (good te m0 hp0 mk) (msize te) outN pre -> elems (good te m0 hp0 mk) (msize te) src l ->
  elems (good te m0 hp0 (copy_bytes mk (outN + N.of_nat (List.length pre) * msize te) src (N.of_nat (List.length l) * msize te)))
    (msize te) outN (pre ++ l).
Proof.
  intros te m0 hp0 mk outN pre src l Hp Hl. apply elems_app.
  - apply (elems_good_frame te m0 hp0 mk); [exact Hp |]. intros x Hx. apply copy_bytes_below. destruct Hx as [_ Hx]. exact Hx.
  - apply (elems_good_copy te m0 hp0 mk l src); [exact Hl | reflexivity].
Qed.

Section SortG.
  Variables (M : wmodule) (te : gty) (cmpi : instr) (cmp : gv -> gv -> comparison).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  (** The comparison's fuel: [cf lim + 1] ([N.to_nat] for flat rows; more
      when a list column's elements hold strings). *)
  Context {cf : N -> nat} `{Hcfm : cf_mono cf}.
  Hypothesis Hcmp : forall F m lim L gs st pa pb x y, (cf lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
    exists z, step M (exec F M) cmpi (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (cmp x y))) :: st).
  Hypothesis Hreloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp te src v -> (forall j, (j < szN)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + szN <= lim1)%N -> rmem m1 lim1 te dst v.
  Variables (m0 : N -> byte) (hp0 : N) (gs : list val) (pg T : N).
  Hypothesis HT : (T <= pg * page_size)%N.
  Hypothesis HT32 : (T < 2 ^ 32)%N.
  Hypothesis Hh0T : (hp0 <= T)%N.

  Let G mk := good te m0 hp0 mk.

  (** Two adjacent rows of X compared by the block, from locals 0 and 2. *)
  Lemma cmp_adj : forall F mk X pre x y rest L,
    elems (G (mem_bytes mk)) szN (Z.to_N X) (pre ++ x :: y :: rest) -> same_below hp0 m0 (mem_bytes mk) ->
    mem_pages mk = pg -> Z.of_N hp0 <= X -> X + Z.of_nat (List.length (pre ++ x :: y :: rest)) * sz <= Z.of_N T ->
    (cf T + 1 < F)%nat ->
    nth_error L 0 = Some (V32 (X + Z.of_nat (List.length pre) * sz)) ->
    nth_error L 2 = Some (V32 (X + Z.of_nat (S (List.length pre)) * sz)) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    exists z, step M (exec F M) cmpi (mk_state L gs mk) [] =
      ONormal (mk_state (upd L 8 (V32 z)) gs mk) [V64 (wrap I64 (cmp_int (cmp x y)))].
  Proof.
    intros F mk X pre x y rest L He Sb Pg HX Ht HF L0 L2 L8.
    rewrite length_app in Ht. cbn [List.length] in Ht.
    destruct (elems_split _ _ pre (x :: y :: rest) _ He) as [_ [Rx [Ry _]]].
    assert (Hpre : (0 <= Z.of_nat (List.length pre) * sz)) by (unfold sz; nia).
    apply (Hcmp F mk T L gs [] (X + Z.of_nat (List.length pre) * sz) (X + Z.of_nat (S (List.length pre)) * sz) x y HF ltac:(unfold mem_size; rewrite Pg; exact HT) HT32
             ltac:(unfold sz in *; nia) ltac:(unfold sz in *; nia) L0 L2 L8).
    - apply (good_rmem te Hreloc m0 hp0); [exact Sb | | exact Hh0T | unfold sz in *; nia].
      replace (Z.to_N (X + Z.of_nat (List.length pre) * sz)) with (Z.to_N X + N.of_nat (List.length pre) * szN)%N
        by (unfold sz in *; nia). exact Rx.
    - apply (good_rmem te Hreloc m0 hp0); [exact Sb | | exact Hh0T | unfold sz in *; nia].
      replace (Z.to_N (X + Z.of_nat (S (List.length pre)) * sz)) with (Z.to_N X + N.of_nat (List.length pre) * szN + szN)%N
        by (unfold sz in *; nia). exact Ry.
  Qed.

  Ltac gs6 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app Z.eqb upd andb with_mem
         Nat.eqb Nat.leb Datatypes.length firstn mem_bytes mem_pages];
    try unfold with_locals, with_mem; cbn [s_locals s_globals s_mem mem_bytes mem_pages];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0, ?lt_eqz_c, ?rel_lt_c, ?rel_eq;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : (_ =? _) = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  (** The run scan, cursor in local 6. *)
  Lemma scan6_loop : forall rr F mk pre x X pa p pb n d eb kt r tot Y sg c u,
    elems (G (mem_bytes mk)) szN (Z.to_N X) (pre ++ x :: rr) -> same_below hp0 m0 (mem_bytes mk) ->
    mem_pages mk = pg -> Z.of_N hp0 <= X -> X + Z.of_nat (List.length (pre ++ x :: rr)) * sz <= Z.of_N T ->
    (List.length rr + cf T < F)%nat ->
    exists pa' pb' kt',
      step M (exec F M) (ILoop None (scan sz cmpi 6))
        (mk_state (SL pa p pb n X d (X + Z.of_nat (S (List.length pre)) * sz) eb kt r tot Y
                     (X + Z.of_nat (List.length (pre ++ x :: rr)) * sz) sg c u) gs mk) [] =
      OBranch 0 (mk_state (SL pa' p pb' n X d (X + Z.of_nat (S (List.length pre) + runlen cmp x rr) * sz) eb kt' r tot Y
                     (X + Z.of_nat (List.length (pre ++ x :: rr)) * sz) sg c u) gs mk) [].
  Proof.
    induction rr as [|y rr IH]; intros F mk pre x X pa p pb n d eb kt r tot Y sg c u He Sb Pg HX Ht HF.
    - set (q := X + Z.of_nat (S (List.length pre)) * sz).
      assert (Eqe : X + Z.of_nat (List.length (pre ++ [x])) * sz = q)
        by (unfold q; rewrite length_app; cbn [List.length]; f_equal; f_equal; lia).
      rewrite Eqe. cbn [runlen]. rewrite Nat.add_0_r. fold q.
      assert (Wq : wrap I32 q = q) by (apply wrap_small; unfold q, sz in *; rewrite Eqe in Ht; nia).
      assert (Qq : (q =? q) = true) by (apply Z.eqb_refl).
      exists pa, pb, kt. unfold SL. cbn [step]. unfold scan. gs6. reflexivity.
    - set (q := X + Z.of_nat (S (List.length pre)) * sz) in *.
      set (eX := X + Z.of_nat (List.length (pre ++ x :: y :: rr)) * sz) in *.
      assert (Lq : q + sz <= eX) by (unfold q, eX; rewrite length_app; cbn [List.length]; unfold sz in *; nia).
      assert (Hq0 : Z.of_N hp0 + sz <= q) by (unfold q; unfold sz in *; nia).
      assert (Wq : wrap I32 q = q) by (apply wrap_small; unfold sz in *; lia).
      assert (WeX : wrap I32 eX = eX) by (apply wrap_small; unfold sz in *; lia).
      assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Wq1 : wrap I32 (q - sz) = q - sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Wq2 : wrap I32 (q + sz) = q + sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Nq : (q =? eX) = false) by (apply Z.eqb_neq; unfold sz in *; lia).
      destruct (cmp_adj F mk X pre x y rr (SL (q - sz) p q n X d q eb kt r tot Y eX sg c u) He Sb Pg HX Ht ltac:(cbn [List.length] in HF; lia)
                  ltac:(cbn; f_equal; f_equal; unfold q; lia) eq_refl ltac:(eexists; reflexivity)) as [z E].
      unfold SL in E |- *. cbn [upd] in E.
      cbn [step]. unfold scan. gs6. unfold with_locals; cbn [s_locals s_globals s_mem]. rewrite E. gs6.
      destruct (cmp x y) eqn:Ec; gs6.
      + cbn [runlen]. rewrite Ec. rewrite Nat.add_0_r. eexists _, _, _. reflexivity.
      + destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
        destruct (IH F0 mk (pre ++ [x]) y X (q - sz) p q n d eb z r tot Y sg c u
                    ltac:(rewrite <- app_assoc; exact He) Sb Pg HX ltac:(rewrite <- app_assoc; exact Ht) ltac:(cbn [List.length] in HF; lia))
          as [pa' [pb' [kt' E2]]].
        rewrite <- app_assoc in E2. cbn [List.app] in E2. unfold SL in E2.
        replace (X + Z.of_nat (S (List.length (pre ++ [x]))) * sz) with (q + sz) in E2
          by (unfold q; rewrite length_app; cbn [List.length]; lia).
        fold eX in E2. unfold scan in E2. rewrite E2. cbn [runlen]. rewrite Ec.
        replace (S (List.length pre) + S (runlen cmp y rr))%nat with (S (List.length (pre ++ [x])) + runlen cmp y rr)%nat
          by (rewrite length_app; cbn [List.length]; lia).
        eexists _, _, _. reflexivity.
      + cbn [runlen]. rewrite Ec. rewrite Nat.add_0_r. eexists _, _, _. reflexivity.
  Qed.
  (** The run scan, cursor in local 7. *)
  Lemma scan7_loop : forall rr F mk pre x X pa p pb n d ea kt r tot Y sg c u,
    elems (G (mem_bytes mk)) szN (Z.to_N X) (pre ++ x :: rr) -> same_below hp0 m0 (mem_bytes mk) ->
    mem_pages mk = pg -> Z.of_N hp0 <= X -> X + Z.of_nat (List.length (pre ++ x :: rr)) * sz <= Z.of_N T ->
    (List.length rr + cf T < F)%nat ->
    exists pa' pb' kt',
      step M (exec F M) (ILoop None (scan sz cmpi 7))
        (mk_state (SL pa p pb n X d ea (X + Z.of_nat (S (List.length pre)) * sz) kt r tot Y
                     (X + Z.of_nat (List.length (pre ++ x :: rr)) * sz) sg c u) gs mk) [] =
      OBranch 0 (mk_state (SL pa' p pb' n X d ea (X + Z.of_nat (S (List.length pre) + runlen cmp x rr) * sz) kt' r tot Y
                     (X + Z.of_nat (List.length (pre ++ x :: rr)) * sz) sg c u) gs mk) [].
  Proof.
    induction rr as [|y rr IH]; intros F mk pre x X pa p pb n d ea kt r tot Y sg c u He Sb Pg HX Ht HF.
    - set (q := X + Z.of_nat (S (List.length pre)) * sz).
      assert (Eqe : X + Z.of_nat (List.length (pre ++ [x])) * sz = q)
        by (unfold q; rewrite length_app; cbn [List.length]; f_equal; f_equal; lia).
      rewrite Eqe. cbn [runlen]. rewrite Nat.add_0_r. fold q.
      assert (Wq : wrap I32 q = q) by (apply wrap_small; unfold q, sz in *; rewrite Eqe in Ht; nia).
      assert (Qq : (q =? q) = true) by (apply Z.eqb_refl).
      exists pa, pb, kt. unfold SL. cbn [step]. unfold scan. gs6. reflexivity.
    - set (q := X + Z.of_nat (S (List.length pre)) * sz) in *.
      set (eX := X + Z.of_nat (List.length (pre ++ x :: y :: rr)) * sz) in *.
      assert (Lq : q + sz <= eX) by (unfold q, eX; rewrite length_app; cbn [List.length]; unfold sz in *; nia).
      assert (Hq0 : Z.of_N hp0 + sz <= q) by (unfold q; unfold sz in *; nia).
      assert (Wq : wrap I32 q = q) by (apply wrap_small; unfold sz in *; lia).
      assert (WeX : wrap I32 eX = eX) by (apply wrap_small; unfold sz in *; lia).
      assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Wq1 : wrap I32 (q - sz) = q - sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Wq2 : wrap I32 (q + sz) = q + sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Nq : (q =? eX) = false) by (apply Z.eqb_neq; unfold sz in *; lia).
      destruct (cmp_adj F mk X pre x y rr (SL (q - sz) p q n X d ea q kt r tot Y eX sg c u) He Sb Pg HX Ht ltac:(cbn [List.length] in HF; lia)
                  ltac:(cbn; f_equal; f_equal; unfold q; lia) eq_refl ltac:(eexists; reflexivity)) as [z E].
      unfold SL in E |- *. cbn [upd] in E.
      cbn [step]. unfold scan. gs6. unfold with_locals; cbn [s_locals s_globals s_mem]. rewrite E. gs6.
      destruct (cmp x y) eqn:Ec; gs6.
      + cbn [runlen]. rewrite Ec. rewrite Nat.add_0_r. eexists _, _, _. reflexivity.
      + destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
        destruct (IH F0 mk (pre ++ [x]) y X (q - sz) p q n d ea z r tot Y sg c u
                    ltac:(rewrite <- app_assoc; exact He) Sb Pg HX ltac:(rewrite <- app_assoc; exact Ht) ltac:(cbn [List.length] in HF; lia))
          as [pa' [pb' [kt' E2]]].
        rewrite <- app_assoc in E2. cbn [List.app] in E2. unfold SL in E2.
        replace (X + Z.of_nat (S (List.length (pre ++ [x]))) * sz) with (q + sz) in E2
          by (unfold q; rewrite length_app; cbn [List.length]; lia).
        fold eX in E2. unfold scan in E2. rewrite E2. cbn [runlen]. rewrite Ec.
        replace (S (List.length pre) + S (runlen cmp y rr))%nat with (S (List.length (pre ++ [x])) + runlen cmp y rr)%nat
          by (rewrite length_app; cbn [List.length]; lia).
        eexists _, _, _. reflexivity.
      + cbn [runlen]. rewrite Ec. rewrite Nat.add_0_r. eexists _, _, _. reflexivity.
  Qed.

  Lemma scan6_blk : forall rr F mk pre x X pa p pb n d eb kt r tot Y sg c u q eX,
    q = X + Z.of_nat (S (List.length pre)) * sz -> eX = X + Z.of_nat (List.length (pre ++ x :: rr)) * sz ->
    elems (G (mem_bytes mk)) szN (Z.to_N X) (pre ++ x :: rr) -> same_below hp0 m0 (mem_bytes mk) ->
    mem_pages mk = pg -> Z.of_N hp0 <= X -> eX <= Z.of_N T ->
    (List.length rr + cf T < F)%nat ->
    exists pa' pb' kt',
      step M (exec F M) (scanblk sz cmpi 6) (mk_state (SL pa p pb n X d q eb kt r tot Y eX sg c u) gs mk) [] =
      ONormal (mk_state (SL pa' p pb' n X d (X + Z.of_nat (S (List.length pre) + runlen cmp x rr) * sz) eb kt' r tot Y
                     eX sg c u) gs mk) [].
  Proof.
    intros rr F mk pre x X pa p pb n d eb kt r tot Y sg c u q eX -> -> He Sb Pg HX Ht HF.
    destruct (scan6_loop rr F mk pre x X pa p pb n d eb kt r tot Y sg c u He Sb Pg HX Ht HF) as [pa' [pb' [kt' E]]].
    exists pa', pb', kt'. unfold scanblk. rewrite step_block, seq1, E. reflexivity.
  Qed.

  Lemma scan7_blk : forall rr F mk pre x X pa p pb n d ea kt r tot Y sg c u q eX,
    q = X + Z.of_nat (S (List.length pre)) * sz -> eX = X + Z.of_nat (List.length (pre ++ x :: rr)) * sz ->
    elems (G (mem_bytes mk)) szN (Z.to_N X) (pre ++ x :: rr) -> same_below hp0 m0 (mem_bytes mk) ->
    mem_pages mk = pg -> Z.of_N hp0 <= X -> eX <= Z.of_N T ->
    (List.length rr + cf T < F)%nat ->
    exists pa' pb' kt',
      step M (exec F M) (scanblk sz cmpi 7) (mk_state (SL pa p pb n X d ea q kt r tot Y eX sg c u) gs mk) [] =
      ONormal (mk_state (SL pa' p pb' n X d ea (X + Z.of_nat (S (List.length pre) + runlen cmp x rr) * sz) kt' r tot Y
                     eX sg c u) gs mk) [].
  Proof.
    intros rr F mk pre x X pa p pb n d ea kt r tot Y sg c u q eX -> -> He Sb Pg HX Ht HF.
    destruct (scan7_loop rr F mk pre x X pa p pb n d ea kt r tot Y sg c u He Sb Pg HX Ht HF) as [pa' [pb' [kt' E]]].
    exists pa', pb', kt'. unfold scanblk. rewrite step_block, seq1, E. reflexivity.
  Qed.

  (** Offsets of [k] rows, kept opaque to [lia]. *)
  Definition ofs (k : nat) : Z := Z.of_nat k * sz.
  Lemma ofs_eq : forall k, Z.of_nat k * sz = ofs k. Proof. reflexivity. Qed.
  Lemma ofs_add : forall a b, ofs (a + b) = ofs a + ofs b.
  Proof. intros a b. unfold ofs. rewrite Nat2Z.inj_add. ring. Qed.
  Lemma ofs_S : forall a, ofs (S a) = ofs a + sz.
  Proof. intros a. unfold ofs. rewrite Nat2Z.inj_succ. ring. Qed.
  Lemma ofs_0 : ofs 0 = 0. Proof. reflexivity. Qed.
  Lemma ofs_nn : forall a, 0 <= ofs a.
  Proof. intros a. unfold ofs. apply Z.mul_nonneg_nonneg; [lia | unfold sz; lia]. Qed.
  Lemma ofs_mono : forall a b, (a <= b)%nat -> ofs a <= ofs b.
  Proof. intros a b H. unfold ofs. apply Z.mul_le_mono_nonneg_r; [unfold sz; lia | lia]. Qed.
  Lemma ofs_NZ : forall k, Z.of_N (N.of_nat k * szN) = ofs k.
  Proof. intros k. unfold ofs, sz. rewrite N2Z.inj_mul, nat_N_Z. reflexivity. Qed.
  Lemma sz_pos : 1 <= sz < 2 ^ 31. Proof. unfold sz. lia. Qed.
  Lemma ofs_ge : forall k, Z.of_nat k <= ofs k.
  Proof. intros k. unfold ofs. pose proof sz_pos. rewrite <- (Z.mul_1_r (Z.of_nat k)) at 1. apply Z.mul_le_mono_nonneg_l; lia. Qed.

  Ltac zfacts :=
    repeat match goal with
      | |- context [ofs ?k] => lazymatch goal with _ : 0 <= ofs k |- _ => fail | _ => pose proof (ofs_nn k) end
      | H : context [ofs ?k] |- _ => lazymatch goal with _ : 0 <= ofs k |- _ => fail | _ => pose proof (ofs_nn k) end
      | H : context [(N.of_nat ?k * ?w)%N] |- _ =>
          lazymatch goal with _ : Z.of_N (N.of_nat k * _) = ofs k |- _ => fail | _ => pose proof (ofs_NZ k) end
      | |- context [(N.of_nat ?k * ?w)%N] =>
          lazymatch goal with _ : Z.of_N (N.of_nat k * _) = ofs k |- _ => fail | _ => pose proof (ofs_NZ k) end
    end.
  Ltac zl := pose proof sz_pos; zfacts; repeat progress (rewrite ?ofs_add, ?ofs_S, ?ofs_0 in *); zfacts; unfold szN in *; lia.

  (** ** One pass *)

  Lemma pass_nil : forall F mk pa pb n X d ea eb kt r tot Y eX sg c u p,
    p = eX -> 0 <= p < 2 ^ 32 ->
    step M (exec F M) (ILoop None (pass_body sz cmpi))
      (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [] =
    OBranch 0 (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [].
  Proof.
    intros F mk pa pb n X d ea eb kt r tot Y eX sg c u p -> Hp.
    assert (W : wrap I32 eX = eX) by (apply wrap_small; lia).
    assert (Q : (eX =? eX) = true) by apply Z.eqb_refl.
    cbn [step]. unfold pass_body, pass_a1, SL. cbn [List.app]. gs6. reflexivity.
  Qed.

  Lemma pass_loop : forall k rem F mk dn outp X Y nmax pa pb n ea eb kt r tot sg c u p d eX,
    (List.length rem <= k)%nat ->
    elems (G (mem_bytes mk)) szN (Z.to_N X) (dn ++ rem) ->
    elems (G (mem_bytes mk)) szN (Z.to_N Y) outp ->
    same_below hp0 m0 (mem_bytes mk) -> mem_pages mk = pg ->
    Z.of_N hp0 <= X -> (List.length (dn ++ rem) <= nmax)%nat -> Y = X + Z.of_nat nmax * sz ->
    Y + Z.of_nat nmax * sz <= Z.of_N T -> (List.length outp <= List.length dn)%nat ->
    0 <= sg <= Z.of_nat (List.length dn) ->
    (k + cf T + 5 < F)%nat ->
    p = X + Z.of_nat (List.length dn) * sz -> d = Y + Z.of_nat (List.length outp) * sz ->
    eX = X + Z.of_nat (List.length (dn ++ rem)) * sz ->
    exists mk' pa' p' pb' ea' eb' kt' r' d' sg',
      step M (exec F M) (ILoop None (pass_body sz cmpi))
        (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [] =
      OBranch 0 (mk_state (SL pa' p' pb' n X d' ea' eb' kt' r' tot Y eX sg' c u) gs mk') [] /\
      d' = Y + Z.of_nat (List.length (outp ++ fst (pass_f cmp (List.length rem) rem))) * sz /\
      sg' = sg + Z.of_nat (snd (pass_f cmp (List.length rem) rem)) /\
      elems (G (mem_bytes mk')) szN (Z.to_N X) (dn ++ rem) /\
      elems (G (mem_bytes mk')) szN (Z.to_N Y) (outp ++ fst (pass_f cmp (List.length rem) rem)) /\
      same_below hp0 m0 (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    induction k as [|k IH]; intros rem F mk dn outp X Y nmax pa pb n ea eb kt r tot sg c u p d eX
      Hk He Ho Sb Pg HX Hn HY HYT Hl Hsg HF Ep Ed EeX;
      (destruct rem as [|x rr];
       [rewrite app_nil_r in *;
        exists mk, pa, p, pb, ea, eb, kt, r, d, sg;
        split; [apply pass_nil; [subst p eX; reflexivity | subst p; rewrite !ofs_eq in *; pose proof (ofs_mono _ _ Hn); zl] |];
        cbn [List.length pass_f fst snd]; rewrite ?app_nil_r, ?Z.add_0_r; repeat split; auto |]).
    { cbn [List.length] in Hk. lia. }
    rewrite length_app in Hn. cbn [List.length] in Hn, Hk.
    rewrite !ofs_eq in Ep, Ed, EeX, HY, HYT |- *.
    rewrite length_app in EeX. cbn [List.length] in EeX.
    pose proof (ofs_mono _ _ Hn) as F1. pose proof (ofs_mono _ _ Hl) as F2.
    pose proof (runlen_le cmp x rr) as Lk1.
    set (k1 := runlen cmp x rr) in *.
    assert (HT0 : Z.of_N T < 2 ^ 32) by lia.
    assert (Lp : p + ofs (S (List.length rr)) = eX) by (subst p eX; zl).
    assert (Wp1 : wrap I32 (p + sz) = p + sz) by (apply wrap_small; subst p; zl).
    assert (Wp : wrap I32 p = p) by (apply wrap_small; subst p; zl).
    assert (WeX : wrap I32 eX = eX) by (apply wrap_small; subst eX; zl).
    assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; zl).
    assert (Np : (p =? eX) = false) by (apply Z.eqb_neq; subst p eX; zl).
    pose proof (ofs_ge (List.length dn)) as Gdn.
    pose proof (ofs_mono (List.length dn) nmax ltac:(lia)) as Fdn.
    assert (Wsg0 : wrap I32 sg = sg) by (apply wrap_small; subst p; zl).
    assert (Wsg : wrap I32 (sg + 1) = sg + 1) by (apply wrap_small; zl).
    destruct (elems_split _ _ dn (x :: rr) _ He) as [Edn Erem].
    replace (Z.to_N X + N.of_nat (List.length dn) * szN)%N with (Z.to_N p) in Erem by (subst p; zl).
    (* first part of the body *)
    cbn [step]. unfold pass_body.
    rewrite seq_app.
    assert (A1 : seq (step M (exec F M)) (pass_a1 sz) (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [] =
                 ONormal (mk_state (SL pa p pb n X d (p + sz) eb kt r tot Y eX sg c u) gs mk) []).
    { unfold pass_a1, SL. gs6. reflexivity. }
    rewrite A1. cbn [seq].
    destruct (scan6_blk rr F mk dn x X pa p pb n d eb kt r tot Y sg c u (p + sz) eX
                ltac:(rewrite ?ofs_eq; subst p; zl) ltac:(rewrite ?ofs_eq, length_app; cbn [List.length]; exact EeX)
                He Sb Pg HX ltac:(subst eX; zl) ltac:(lia)) as [pa1 [pb1 [kt1 S6]]].
    rewrite ofs_eq in S6. rewrite S6. cbn [seq]. change (runlen cmp x rr) with k1.
    set (q1 := X + ofs (S (List.length dn) + k1)) in *.
    assert (Hq1 : q1 = p + ofs (S k1)) by (unfold q1; subst p; zl).
    assert (Hq1e : q1 <= eX) by (rewrite Hq1, <- Lp; pose proof (ofs_mono (S k1) (S (List.length rr)) ltac:(lia)); zl).
    assert (Wq1 : wrap I32 q1 = q1) by (apply wrap_small; rewrite Hq1; subst p eX; zl).
    rewrite seq_app.
    destruct (skipn k1 rr) as [|y r2] eqn:Es.
    - (* the last run, copied alone *)
      assert (Ek : k1 = List.length rr) by (assert (H0 : List.length (skipn k1 rr) = O) by (rewrite Es; reflexivity); rewrite length_skipn in H0; lia).
      assert (Qq : (q1 =? eX) = true) by (apply Z.eqb_eq; rewrite Hq1, Ek; exact Lp).
      set (L := (eX - p)).
      assert (EL : L = ofs (S (List.length rr))) by (unfold L; rewrite <- Lp; ring).
      assert (WL : wrap I32 L = L) by (apply wrap_small; rewrite EL; subst p eX; zl).
      assert (WL' : wrap I32 (eX - p) = L) by exact WL.
      assert (Wd : wrap I32 d = d) by (apply wrap_small; subst d eX; zl).
      assert (WdL : wrap I32 (d + L) = d + L) by (apply wrap_small; rewrite EL; subst d eX; zl).
      assert (Ib1 : in_bounds mk (Z.to_N d) (Z.to_N L) = true)
        by (apply (inb_pages _ pg); [exact Pg | rewrite EL; subst d eX; zl]).
      assert (Ib2 : in_bounds mk (Z.to_N p) (Z.to_N L) = true)
        by (apply (inb_pages _ pg); [exact Pg | rewrite EL; subst p eX; zl]).
      assert (A2 : seq (step M (exec F M)) (pass_a2 sz) (mk_state (SL pa1 p pb1 n X d q1 eb kt1 r tot Y eX sg c u) gs mk) [] =
        OBranch 1 (mk_state (SL pa1 p pb1 n X (d + L) q1 eb kt1 r tot Y eX (sg + 1) c u) gs
                    (mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N p) (Z.to_N L)) (mem_pages mk))) []).
      { unfold pass_a2, copy_rest, SL. gs6. reflexivity. }
      rewrite A2. cbn [block_out bt_arity].
      set (mk1 := mk_mem (copy_bytes (mem_bytes mk) (Z.to_N d) (Z.to_N p) (Z.to_N L)) (mem_pages mk)).
      assert (Pr : pass_f cmp (List.length (x :: rr)) (x :: rr) = (x :: rr, 1%nat))
        by (cbn [List.length pass_f]; change (runlen cmp x rr) with k1; rewrite Es; reflexivity).
      rewrite Pr. cbn [fst snd].
      exists mk1, pa1, p, pb1, q1, eb, kt1, r, (d + L), (sg + 1).
      split; [reflexivity |].
      split; [rewrite ?ofs_eq, length_app; cbn [List.length]; rewrite EL; subst d; zl |].
      split; [lia |].
      assert (Fr : forall z, (z < Z.to_N d)%N -> mem_bytes mk1 z = mem_bytes mk z)
        by (intros z Hz; apply copy_bytes_below; exact Hz).
      split; [apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact He |]; intros z Hz; apply Fr;
              rewrite length_app in Hz; cbn [List.length] in Hz; subst d eX; zl |].
      split.
      { pose proof (app_copy2 te m0 hp0 (mem_bytes mk) (Z.to_N Y) outp (Z.to_N p) (x :: rr) Ho Erem) as R.
        replace (Z.to_N Y + N.of_nat (List.length outp) * msize te)%N with (Z.to_N d) in R by (subst d; zl).
        replace (N.of_nat (List.length (x :: rr)) * msize te)%N with (Z.to_N L) in R by (rewrite EL; cbn [List.length]; zl).
        exact R. }
      split; [apply same_below_copy; [exact Sb | subst d; zl] | exact Pg].
    - (* two runs, merged *)
      pose proof (skipn_cons_len _ _ _ _ Es) as Lr2.
      set (A := x :: firstn k1 rr).
      assert (EA : List.length A = S k1) by (unfold A; cbn [List.length]; rewrite length_firstn; lia).
      assert (Hrr : rr = firstn k1 rr ++ y :: r2) by (rewrite <- Es, firstn_skipn; reflexivity).
      assert (Hq1x : q1 + sz <= eX)
        by (rewrite Hq1, <- Lp; pose proof (ofs_mono (S (S k1)) (S (List.length rr)) ltac:(lia)); zl).
      assert (Nq : (q1 =? eX) = false) by (apply Z.eqb_neq; zl).
      assert (Wq2 : wrap I32 (q1 + sz) = q1 + sz) by (apply wrap_small; subst eX; zl).
      assert (A2 : seq (step M (exec F M)) (pass_a2 sz) (mk_state (SL pa1 p pb1 n X d q1 eb kt1 r tot Y eX sg c u) gs mk) [] =
        ONormal (mk_state (SL pa1 p pb1 n X d q1 (q1 + sz) kt1 r tot Y eX sg c u) gs mk) []).
      { unfold pass_a2, SL. gs6. reflexivity. }
      rewrite A2. cbn [seq].
      set (pre2 := dn ++ A).
      assert (Hl2 : dn ++ x :: rr = pre2 ++ y :: r2)
        by (unfold pre2, A; rewrite Hrr at 1; rewrite <- app_assoc; reflexivity).
      assert (He2 : elems (G (mem_bytes mk)) szN (Z.to_N X) (pre2 ++ y :: r2)) by (rewrite <- Hl2; exact He).
      assert (Lpre2 : List.length pre2 = (List.length dn + S k1)%nat) by (unfold pre2; rewrite length_app, EA; reflexivity).
      assert (LL2 : List.length (pre2 ++ y :: r2) = (List.length dn + S (List.length rr))%nat)
        by (rewrite <- Hl2, length_app; reflexivity).
      destruct (scan7_blk r2 F mk pre2 y X pa1 p pb1 n d q1 kt1 r tot Y sg c u (q1 + sz) eX
                  ltac:(rewrite ?ofs_eq, Lpre2, Hq1; subst p; zl) ltac:(rewrite ?ofs_eq, LL2; exact EeX)
                  He2 Sb Pg HX ltac:(subst eX; zl) ltac:(lia)) as [pa2 [pb2 [kt2 S7]]].
      rewrite ofs_eq in S7. rewrite S7. cbn [seq].
      pose proof (runlen_le cmp y r2) as Lk2.
      set (k2 := runlen cmp y r2) in *.
      set (e1 := X + ofs (S (List.length pre2) + k2)) in *.
      set (B := y :: firstn k2 r2).
      assert (EB : List.length B = S k2) by (unfold B; cbn [List.length]; rewrite length_firstn; lia).
      set (rest2 := skipn k2 r2).
      assert (Lrest2 : List.length rest2 = (List.length r2 - k2)%nat) by (unfold rest2; apply length_skipn).
      assert (Hl3 : dn ++ x :: rr = dn ++ A ++ B ++ rest2)
        by (rewrite Hl2; unfold pre2, B, rest2; rewrite <- app_assoc; cbn [List.app]; rewrite firstn_skipn; reflexivity).
      assert (LL3 : List.length (dn ++ x :: rr) = (List.length dn + S k1 + S k2 + List.length rest2)%nat)
        by (rewrite Hl3, !length_app, EA, EB; lia).
      assert (He3 : elems (G (mem_bytes mk)) szN (Z.to_N X) (dn ++ A ++ B ++ rest2)) by (rewrite <- Hl3; exact He).
      destruct (elems_split _ _ dn (A ++ B ++ rest2) _ He3) as [_ HAB].
      destruct (elems_split _ _ A (B ++ rest2) _ HAB) as [HA HBr].
      destruct (elems_split _ _ B rest2 _ HBr) as [HB _].
      replace (Z.to_N X + N.of_nat (List.length dn) * szN)%N with (Z.to_N p) in HA by (subst p; zl).
      replace (Z.to_N X + N.of_nat (List.length dn) * szN + N.of_nat (List.length A) * szN)%N with (Z.to_N q1) in HB
        by (rewrite EA, Hq1; subst p; zl).
      assert (Hpq : p + ofs (List.length A) = q1) by (rewrite EA, Hq1; reflexivity).
      assert (Hqe : q1 + ofs (List.length B) = e1) by (rewrite EB; unfold e1; rewrite Lpre2, Hq1; subst p; zl).
      assert (EeX3 : eX = X + ofs (List.length dn + S k1 + S k2 + List.length rest2)) by (rewrite <- LL3, length_app; exact EeX).
      assert (Hn3 : (List.length dn + S k1 + S k2 + List.length rest2 <= nmax)%nat) by lia.
      pose proof (ofs_mono _ _ Hn3) as F4.
      assert (HdY : Y <= d) by (subst d; zl).
      assert (HeY : eX <= Y) by (rewrite EeX3, HY; zl).
      assert (Hle1 : e1 <= eX) by (rewrite <- Hqe, Hq1, EeX3; subst p; rewrite EB; zl).
      assert (HI : MINV te cmp m0 hp0 false A B d q1 e1 pg (mem_bytes mk) mk A B [] p q1).
      { split; [subst p; zl |]. split; [rewrite ?ofs_eq; exact Hpq |]. split; [exact HA |].
        split; [rewrite Hq1; subst p; zl |]. split; [rewrite ?ofs_eq; exact Hqe |]. split; [exact HB |].
        split; [exact I |]. split; [reflexivity |]. split; [cbn [List.length]; lia |].
        split; [exact Sb |]. split; [intros z Hz; reflexivity | exact Pg]. }
      rewrite seq_app.
      assert (A3 : seq (step M (exec F M)) pass_a3 (mk_state (SL pa2 p pb2 n X d q1 e1 kt2 r tot Y eX sg c u) gs mk) [] =
                   ONormal (mk_state (SL p p q1 n X d q1 e1 kt2 r tot Y eX sg c u) gs mk) []).
      { unfold pass_a3, SL. gs6. reflexivity. }
      rewrite A3. cbv iota beta.
      change (mergeblk sz cmpi false :: mtail false ++ pass_b2)
        with ((IBlock None [ILoop None (mvg sz cmpi false)] :: mtail false) ++ pass_b2).
      rewrite seq_app.
      destruct (mergeg M te cmpi cmp Hsz Hszb Hm8 Hcmp Hreloc m0 hp0 false A B d q1 e1 (V32 p) (V32 n) (V32 X)
                  [V64 tot; V32 Y; V32 eX; V32 sg; V32 c; V32 u] gs pg (mem_bytes mk)
                  ltac:(lia) ltac:(lia) ltac:(subst d; zl) ltac:(rewrite ?ofs_eq, EA, EB; subst d; zl)
                  ltac:(rewrite ?ofs_eq, EA, EB; subst d; zl)
                  F mk p q1 kt2 r HI ltac:(rewrite EA, EB;
                    pose proof (cf_mono_le (Z.to_N d) T ltac:(subst d; zl)); subst d; lia))
        as [mk2 [pa3 [pb3 [kt3 [r3 [E3 [R3 [Sb3 [Sf3 Pg3]]]]]]]]].
      unfold mgl in E3. cbn [List.app] in E3. change (Z.of_N (msize te)) with sz in E3. rewrite ofs_eq in E3. unfold SL in E3 |- *. rewrite E3. cbn [seq].
      set (d2 := d + ofs (List.length (gmc cmp false A B))) in *.
      assert (Lmg : (List.length (gmc cmp false A B) <= List.length A + List.length B)%nat) by apply gmerge_len.
      rewrite EA, EB in Lmg.
      pose proof (ofs_mono _ _ Lmg) as F3.
      assert (Wd2 : wrap I32 d2 = d2) by (apply wrap_small; unfold d2; subst d; zl).
      assert (We1 : wrap I32 e1 = e1) by (apply wrap_small; rewrite <- Hqe, Hq1; subst p; zl).
      unfold pass_b2. gs6.
      assert (L4 : (pre2 ++ B) ++ rest2 = dn ++ x :: rr) by (rewrite Hl3; unfold pre2; rewrite <- !app_assoc; reflexivity).
      assert (H1 : elems (G (mem_bytes mk2)) szN (Z.to_N X) ((pre2 ++ B) ++ rest2)).
      { rewrite L4. apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact He |]. intros z Hz. apply Sf3.
        rewrite LL3 in Hz. subst d. zl. }
      assert (H2 : elems (G (mem_bytes mk2)) szN (Z.to_N Y) (outp ++ gmc cmp false A B)).
      { apply elems_app.
        - apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact Ho |]. intros z Hz. apply Sf3. subst d. zl.
        - replace (Z.to_N Y + N.of_nat (List.length outp) * szN)%N with (Z.to_N d) by (subst d; zl). exact R3. }
      assert (H3 : (List.length ((pre2 ++ B) ++ rest2) <= nmax)%nat) by (rewrite L4, length_app; cbn [List.length]; lia).
      assert (H4 : (List.length (outp ++ gmc cmp false A B) <= List.length (pre2 ++ B))%nat)
        by (rewrite !length_app, Lpre2, EB; lia).
      assert (H5 : 0 <= sg + 1 <= Z.of_nat (List.length (pre2 ++ B))) by (rewrite length_app, Lpre2, EB; lia).
      assert (H6 : e1 = X + Z.of_nat (List.length (pre2 ++ B)) * sz)
        by (rewrite ?ofs_eq; unfold e1; rewrite length_app, EB; f_equal; f_equal; lia).
      assert (H7 : d2 = Y + Z.of_nat (List.length (outp ++ gmc cmp false A B)) * sz)
        by (rewrite ?ofs_eq; unfold d2; subst d; rewrite length_app; zl).
      assert (H8 : eX = X + Z.of_nat (List.length ((pre2 ++ B) ++ rest2)) * sz)
        by (rewrite ?ofs_eq, L4, LL3; exact EeX3).
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH rest2 F0 mk2 (pre2 ++ B) (outp ++ gmc cmp false A B) X Y nmax pa3 pb3 n q1 e1 kt3 r3 tot (sg + 1) c u
                  e1 d2 eX ltac:(lia)
                  H1 H2 Sb3 Pg3 HX H3 ltac:(rewrite ?ofs_eq; exact HY) ltac:(rewrite ?ofs_eq; exact HYT) H4 H5 ltac:(lia) H6 H7 H8)
        as [mk' [pa' [p' [pb' [ea' [eb' [kt' [r' [d' [sg' [E5 [Ed' [Es' [RX [RY [Sb' Pg']]]]]]]]]]]]]]]].
      unfold pass_body, SL, pass_b2, mergeblk in E5. rewrite E5.
      assert (Pr : pass_f cmp (S (List.length rr)) (x :: rr) =
                   (gmc cmp false A B ++ fst (pass_f cmp (List.length rest2) rest2), S (snd (pass_f cmp (List.length rest2) rest2)))).
      { cbn [List.length pass_f]. change (runlen cmp x rr) with k1. rewrite Es. change (runlen cmp y r2) with k2.
        change (skipn k2 r2) with rest2.
        rewrite (pass_f_fuel cmp (List.length rr) (List.length rest2) rest2) by lia.
        destruct (pass_f cmp (List.length rest2) rest2); reflexivity. }
      exists mk', pa', p', pb', ea', eb', kt', r', d', sg'. split; [reflexivity |].
      rewrite Pr. cbn [fst snd].
      split; [rewrite Ed', ofs_eq, app_assoc; reflexivity |].
      split; [rewrite Es'; lia |].
      split; [rewrite <- L4; exact RX |].
      split; [rewrite app_assoc; exact RY |]. auto.
  Qed.

  (** ** The passes until one segment *)

  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.

  Lemma outer_loop : forall k lX F mk X Y nmax pa p pb n d ea eb kt r tot sg c u eX,
    (desc cmp lX < k)%nat -> lX <> [] -> Forall P lX ->
    elems (G (mem_bytes mk)) szN (Z.to_N X) lX -> same_below hp0 m0 (mem_bytes mk) -> mem_pages mk = pg ->
    Z.of_N hp0 <= X -> (List.length lX <= nmax)%nat -> Y = X + Z.of_nat nmax * sz ->
    Y + Z.of_nat nmax * sz <= Z.of_N T -> eX = X + Z.of_nat (List.length lX) * sz ->
    (k + List.length lX + cf T + 10 < F)%nat ->
    exists mk' R pa' p' pb' d' ea' eb' kt' r' eX',
      step M (exec F M) (ILoop None (outer_body sz cmpi))
        (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [] =
      OBranch 0 (mk_state (SL pa' p' pb' (Z.of_nat (List.length R)) X d' ea' eb' kt' r' tot Y eX' 1 c u) gs mk') [] /\
      elems (G (mem_bytes mk')) szN (Z.to_N Y) R /\ StronglySorted (fun a b => cmp a b = Lt) R /\ Forall P R /\
      (forall z, In z R <-> In z lX) /\ (List.length R <= nmax)%nat /\
      same_below hp0 m0 (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    induction k as [|k IH]; intros lX F mk X Y nmax pa p pb n d ea eb kt r tot sg c u eX
      Hk Hne Pl He Sb Pg HX Hn HY HYT EeX HF; [lia |].
    rewrite !ofs_eq in HY, HYT, EeX.
    pose proof (ofs_mono _ _ Hn) as F1.
    assert (WX : wrap I32 X = X) by (apply wrap_small; zl).
    assert (WY : wrap I32 Y = Y) by (apply wrap_small; zl).
    assert (W0 : wrap I32 0 = 0) by reflexivity.
    assert (A1 : seq (step M (exec F M)) [ILocalGet 4; ILocalSet 1; ILocalGet 11; ILocalSet 5; IConst I32 0; ILocalSet 13]
                   (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c u) gs mk) [] =
                 ONormal (mk_state (SL pa X pb n X Y ea eb kt r tot Y eX 0 c u) gs mk) []).
    { unfold SL. gs6. reflexivity. }
    destruct (pass_loop (List.length lX) lX F mk [] [] X Y nmax pa pb n ea eb kt r tot 0 c u X Y eX
                ltac:(lia) He ltac:(exact I) Sb Pg HX ltac:(exact Hn) ltac:(rewrite ofs_eq; exact HY)
                ltac:(rewrite ofs_eq; exact HYT) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia)
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(rewrite ofs_eq; exact EeX))
      as [mk1 [pa1 [p1 [pb1 [ea1 [eb1 [kt1 [r1 [d1 [sg1 [E1 [Ed1 [Es1 [RX1 [RY1 [Sb1 Pg1]]]]]]]]]]]]]]]].
    cbn [List.app] in Ed1, RY1.
    pose proof (pass_f_ok cmp P Heq Hanti Htrans (List.length lX) lX ltac:(lia) Pl) as Ok.
    destruct (pass_f cmp (List.length lX) lX) as [res s] eqn:Ep. cbn [fst snd] in Ed1, Es1, RY1.
    destruct Ok as [Pres [Ires [S2 [S1 [Dres [Sres Lres]]]]]].
    specialize (S1 Hne).
    rewrite ofs_eq in Ed1.
    assert (Wd1 : wrap I32 (d1 - Y) = ofs (List.length res))
      by (rewrite wrap_small by (subst d1; pose proof (ofs_mono _ _ Lres); zl); subst d1; zl).
    assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; zl).
    assert (Nsz : (sz =? 0) = false) by (apply Z.eqb_neq; zl).
    assert (Dv : ofs (List.length res) / sz = Z.of_nat (List.length res)) by (unfold ofs; apply Z.div_mul; zl).
    assert (Wn : wrap I32 (Z.of_nat (List.length res)) = Z.of_nat (List.length res))
      by (apply wrap_small; pose proof (ofs_ge (List.length res)); pose proof (ofs_mono _ _ Lres); zl).
    assert (Ws1 : wrap I32 sg1 = sg1) by (apply wrap_small; rewrite Es1; pose proof (desc_le cmp lX); pose proof (ofs_ge (List.length lX)); zl).
    assert (Wd1x : wrap I32 d1 = d1) by (apply wrap_small; subst d1; pose proof (ofs_mono _ _ Lres); zl).
    cbn [step]. unfold outer_body.
    change (ILocalGet 4 :: ILocalSet 1 :: ILocalGet 11 :: ILocalSet 5 :: IConst I32 0 :: ILocalSet 13 :: passblk sz cmpi :: ?rest)
      with ([ILocalGet 4; ILocalSet 1; ILocalGet 11; ILocalSet 5; IConst I32 0; ILocalSet 13] ++ passblk sz cmpi :: rest).
    rewrite seq_app, A1. cbn [seq].
    unfold passblk. rewrite step_block, seq1, E1. cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app].
    unfold SL. gs6. rewrite ?Wd1, ?Dv. gs6.
    destruct (Nat.eq_dec s 1) as [E | NE].
    - subst s. assert (Es1' : sg1 = 1) by lia. rewrite Es1'. gs6.
      exists mk1, res, pa1, p1, pb1, d1, ea1, eb1, kt1, r1, eX.
      split; [reflexivity |].
      split; [exact RY1 |]. split; [apply Sres; reflexivity |]. split; [exact Pres |].
      split; [exact Ires |]. split; [lia |]. auto.
    - assert (Ns : (sg1 =? 1) = false) by (apply Z.eqb_neq; lia).
      assert (Hs2 : (2 <= s)%nat) by lia.
      pose proof (ofs_mono _ _ Lres) as F2.
      assert (WXr : wrap I32 (X + ofs (List.length res)) = X + ofs (List.length res)) by (apply wrap_small; zl).
      assert (Ib1 : in_bounds mk1 (Z.to_N X) (Z.to_N (ofs (List.length res))) = true)
        by (apply (inb_pages _ pg); [exact Pg1 | zl]).
      assert (Ib2 : in_bounds mk1 (Z.to_N Y) (Z.to_N (ofs (List.length res))) = true)
        by (apply (inb_pages _ pg); [exact Pg1 | zl]).
      gs6.
      set (mk2 := mk_mem (copy_bytes (mem_bytes mk1) (Z.to_N X) (Z.to_N Y) (Z.to_N (ofs (List.length res)))) (mem_pages mk1)).
      assert (Hne2 : res <> []).
      { destruct lX as [|x0 l0]; [contradiction |]. intros E0. subst res.
        destruct (proj2 (Ires x0) (or_introl eq_refl)). }
      assert (He2 : elems (G (mem_bytes mk2)) szN (Z.to_N X) res).
      { apply (elems_good_copy te m0 hp0 (mem_bytes mk1) res (Z.to_N Y) (Z.to_N X)); [exact RY1 |]. zl. }
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH res F0 mk2 X Y nmax pa1 p1 pb1 (Z.of_nat (List.length res)) d1 ea1 eb1 kt1 r1 tot sg1 c u
                  (X + ofs (List.length res)) ltac:(lia) Hne2 Pres He2
                  ltac:(apply same_below_copy; [exact Sb1 | lia]) Pg1 HX ltac:(lia)
                  ltac:(rewrite ofs_eq; exact HY) ltac:(rewrite ofs_eq; exact HYT) ltac:(rewrite ofs_eq; reflexivity)
                  ltac:(lia))
        as [mk' [R [pa' [p' [pb' [d' [ea' [eb' [kt' [r' [eX' [E2 [RY [SR [PR [IR [LR [Sb' Pg']]]]]]]]]]]]]]]]]].
      unfold outer_body, passblk, SL in E2. rewrite E2.
      exists mk', R, pa', p', pb', d', ea', eb', kt', r', eX'. split; [reflexivity |].
      split; [exact RY |]. split; [exact SR |]. split; [exact PR |].
      split; [intros z; rewrite IR, Ires; tauto |]. auto.
  Qed.
End SortG.
