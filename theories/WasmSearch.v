(** * WasmSearch: the binary searches [PBsearch] and [PRBsearch], bridged

    One instance function per (row type, key type): parameters the table
    [(p, n)] and the key's flat values, locals [lo], [hi], [mid] (i32),
    [x] (the row's address) and a scratch i32 for string comparisons.
    The halving ([bs_loop]) is generic in where [lo], [hi], [mid] live
    and in the row test [bcode], which may change scratch locals; the row
    test is inline ([WasmRows.cmpb] for a whole key row, [kcmpb] here for a
    first column against a key held in locals), since an instance cannot
    call another instance.

    The search is [Gir.gbs] itself (on [gv] rows), so the result is
    [prim_sem]'s: [gbs bs_fuel] never runs out on a table of fewer than
    [2^32] rows ([gbs_some], after [bs_fuel_eq]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The search never runs out *)

Lemma div2_bounds : forall n, (2 * Nat.div2 n <= n <= 2 * Nat.div2 n + 1)%nat.
Proof.
  intros n. pose proof (Nat.div2_odd n) as E. destruct (Nat.odd n); cbn [Nat.b2n] in E; lia.
Qed.

Lemma gbs_some : forall below t f lo hi, (lo <= hi <= List.length t)%nat ->
  Z.of_nat (hi - lo) < 2 ^ Z.of_nat f ->
  exists r, gbs (S f) below t lo hi = Some r /\ (lo <= r <= hi)%nat.
Proof.
  intros below t. induction f as [|f IH]; intros lo hi Hlh Hf.
  - cbn [Z.of_nat Z.pow] in Hf. change (2 ^ 0) with 1 in Hf.
    cbn [gbs]. destruct (Nat.ltb_spec lo hi); [lia |]. exists lo. split; [reflexivity | lia].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hf by lia.
    cbn [gbs]. fold (gbs (S f) below t).
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| exists lo; split; [reflexivity | lia]].
    pose proof (div2_bounds (lo + hi)) as D.
    set (md := Nat.div2 (lo + hi)) in *.
    destruct (nth_error t md) as [x|] eqn:Ex.
    2: { apply nth_error_None in Ex. lia. }
    destruct (below x).
    + destruct (IH (S md) hi) as [r [E R]]; [lia | lia |]. exists r. split; [exact E | lia].
    + destruct (IH lo md) as [r [E R]]; [lia | lia |]. exists r. split; [exact E | lia].
Qed.

Lemma gbs_bound : forall below t f lo hi r, (lo <= hi)%nat -> gbs f below t lo hi = Some r -> (lo <= r <= hi)%nat.
Proof.
  intros below t. induction f as [|f IH]; intros lo hi r Hlh Hr; cbn [gbs] in Hr; [discriminate |].
  destruct (Nat.ltb_spec lo hi) as [L|L]; [| injection Hr as <-; lia].
  pose proof (div2_bounds (lo + hi)) as D.
  destruct (nth_error t (Nat.div2 (lo + hi))); [| discriminate].
  destruct (below g); apply IH in Hr; lia.
Qed.

Lemma gbs_fuel_some : forall below t, Z.of_nat (List.length t) < 2 ^ 32 ->
  exists r, gbs bs_fuel below t 0 (List.length t) = Some r /\ (r <= List.length t)%nat.
Proof.
  intros below t H. rewrite bs_fuel_eq.
  assert (P : 2 ^ 32 <= 2 ^ Z.of_nat 63) by (apply Z.pow_le_mono_r; lia).
  destruct (gbs_some below t 63 0 (List.length t)) as [r [E R]]; [lia | rewrite Nat.sub_0_r; lia |].
  exists r. split; [exact E | lia].
Qed.

Lemma bs_result_small : forall r, Z.of_nat r < 2 ^ 32 -> bs_result (Some r) = Some (GI (Z.of_nat r)).
Proof.
  intros r H. cbn [bs_result].
  replace (in_range (Z.of_nat r)) with true; [reflexivity |].
  symmetry. unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

(** ** Elements of an array *)

Lemma elems_nth : forall (R : N -> gv -> Prop) sz l p i x, elems R sz p l -> nth_error l i = Some x ->
  R (p + N.of_nat i * sz)%N x.
Proof.
  intros R sz. induction l as [|y l IH]; intros p [|i] x H E; cbn in E; try discriminate.
  - injection E as <-. destruct H as [H _]. rewrite N.add_0_r. exact H.
  - destruct H as [_ H]. specialize (IH _ i x H E).
    replace (p + N.of_nat (S i) * sz)%N with (p + sz + N.of_nat i * sz)%N by lia. exact IH.
Qed.

(** ** The halving, generic in the locals and the row test *)

Definition bs_pre (klo khi kmid : nat) : list instr := [
  ILocalGet klo; ILocalGet khi; IRel I32 RLtU; IEqz I32; IBrIf 1;
  ILocalGet klo; ILocalGet khi; ILocalGet klo; IBin I32 BSub; IConst I32 1; IBin I32 BShrU;
  IBin I32 BAdd; ILocalSet kmid].

Definition bs_post (klo khi kmid : nat) : list instr := [
  IIf None [ILocalGet kmid; IConst I32 1; IBin I32 BAdd; ILocalSet klo] [ILocalGet kmid; ILocalSet khi];
  IBr 0].

Definition bs_loop (bcode : list instr) (klo khi kmid : nat) : list instr :=
  bs_pre klo khi kmid ++ bcode ++ bs_post klo khi kmid.

Section Loop.
  Variables (M : wmodule) (bcode : list instr) (below : gv -> bool) (t : list gv).
  Variables (gs : list val) (m : mem) (G : nat) (klo khi kmid : nat).
  Variable Inv : list val -> Prop.
  Hypothesis Hlen : Z.of_nat (List.length t) < 2 ^ 32.
  Hypothesis Hd1 : klo <> khi.
  Hypothesis Hd2 : klo <> kmid.
  Hypothesis Hd3 : khi <> kmid.
  Hypothesis Hinv : forall L k z, Inv L -> (k = klo \/ k = khi \/ k = kmid) -> Inv (upd L k (V32 z)).

  Definition LS (L : list val) (lo hi mid : nat) : Prop :=
    Inv L /\ nth_error L klo = Some (V32 (Z.of_nat lo)) /\ nth_error L khi = Some (V32 (Z.of_nat hi)) /\
    nth_error L kmid = Some (V32 (Z.of_nat mid)).

  Hypothesis Hb : forall F L lo hi mid x, (G + 2 <= F)%nat -> LS L lo hi mid -> nth_error t mid = Some x ->
    exists L', seq (step M (exec F M)) bcode (mk_state L gs m) [] =
               ONormal (mk_state L' gs m) [V32 (if below x then 1 else 0)] /\ LS L' lo hi mid.

  Lemma wrap_nat : forall x, (x <= List.length t)%nat -> wrap I32 (Z.of_nat x) = Z.of_nat x.
  Proof. intros x Hx. apply wrap_small. lia. Qed.

  Lemma LS_set : forall L lo hi mid k z, LS L lo hi mid -> (k = klo \/ k = khi \/ k = kmid) ->
    Inv (upd L k (V32 z)) /\
    nth_error (upd L k (V32 z)) klo = (if Nat.eqb k klo then Some (V32 z) else Some (V32 (Z.of_nat lo))) /\
    nth_error (upd L k (V32 z)) khi = (if Nat.eqb k khi then Some (V32 z) else Some (V32 (Z.of_nat hi))) /\
    nth_error (upd L k (V32 z)) kmid = (if Nat.eqb k kmid then Some (V32 z) else Some (V32 (Z.of_nat mid))).
  Proof.
    intros L lo hi mid k z [I [A [B C]]] Hk. split; [apply Hinv; assumption |].
    split; [| split];
      match goal with |- nth_error _ ?j = (if Nat.eqb k ?j then _ else _) =>
        destruct (Nat.eqb_spec k j) as [->|NE];
        [eapply nth_upd_eq; eassumption | rewrite nth_upd_ne by congruence; assumption] end.
  Qed.

  Ltac go := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end)).

  Lemma loop_spec : forall f lo hi mid F L r, LS L lo hi mid -> (lo <= hi <= List.length t)%nat ->
    gbs f below t lo hi = Some r -> (f + G + 2 <= F)%nat ->
    exists L' hi' mid', step M (exec F M) (ILoop None (bs_loop bcode klo khi kmid)) (mk_state L gs m) [] =
                        OBranch 0 (mk_state L' gs m) [] /\ LS L' r hi' mid'.
  Proof.
    induction f as [|f IH]; intros lo hi mid F L r HL Hlh Hr HF; [discriminate |].
    cbn [gbs] in Hr.
    pose proof HL as [I0 [A0 [B0 C0]]].
    cbn [step]. unfold bs_loop. rewrite seq_app.
    remember (seq (step M (exec F M)) (bcode ++ bs_post klo khi kmid)) as REST eqn:HREST.
    unfold bs_pre.
    pose proof (wrap_nat lo ltac:(lia)) as Wl. pose proof (wrap_nat hi ltac:(lia)) as Wh.
    go.
    destruct (Nat.ltb_spec lo hi) as [Llh|Llh].
    2: { injection Hr as <-.
         rewrite (proj2 (Z.ltb_ge (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go.
         exists L, hi, mid. split; [reflexivity | exact HL]. }
    rewrite (proj2 (Z.ltb_lt (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go.
    change (1 mod width I32) with 1.
    assert (Wd : wrap I32 (Z.of_nat hi - Z.of_nat lo) = Z.of_nat hi - Z.of_nat lo)
      by (apply wrap_small; lia).
    rewrite Wd, Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    assert (Wh2 : wrap I32 ((Z.of_nat hi - Z.of_nat lo) / 2) = (Z.of_nat hi - Z.of_nat lo) / 2).
    { apply wrap_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite Wh2, mid_eq by lia. set (md := Nat.div2 (lo + hi)) in *.
    assert (Hmid : (lo <= md < hi)%nat) by (pose proof (div2_bounds (lo + hi)); unfold md; lia).
    rewrite (wrap_nat md) by lia.
    rewrite (set_val_upd L kmid _ (V32 (Z.of_nat mid)) C0) by reflexivity.
    destruct (nth_error t md) as [x|] eqn:Ex; [| discriminate].
    assert (HL1 : LS (upd L kmid (V32 (Z.of_nat md))) lo hi md).
    { destruct (LS_set L lo hi mid kmid (Z.of_nat md) HL ltac:(tauto)) as [I1 [A1 [B1 C1]]].
      rewrite (proj2 (Nat.eqb_neq kmid klo) ltac:(congruence)) in A1.
      rewrite (proj2 (Nat.eqb_neq kmid khi) ltac:(congruence)) in B1.
      rewrite Nat.eqb_refl in C1. split; [exact I1 | split; [exact A1 | split; assumption]]. }
    subst REST. unfold with_locals. cbn [s_globals s_mem]. rewrite seq_app.
    destruct (Hb F _ lo hi md x ltac:(lia) HL1 Ex) as [L2 [B HL2]]. rewrite B.
    pose proof HL2 as [I2 [A2 [B2 C2]]].
    unfold bs_post. go.
    destruct (below x); go.
    - rewrite (wrap_nat md) by lia.
      assert (W1 : wrap I32 (Z.of_nat md + 1) = Z.of_nat (S md)) by
        (rewrite <- (wrap_nat (S md)) by lia; f_equal; lia).
      rewrite W1. rewrite (set_val_upd L2 klo _ (V32 (Z.of_nat lo)) A2) by reflexivity.
      unfold with_locals. cbn [s_globals s_mem].
      assert (HL3 : LS (upd L2 klo (V32 (Z.of_nat (S md)))) (S md) hi md).
      { destruct (LS_set L2 lo hi md klo (Z.of_nat (S md)) HL2 ltac:(tauto)) as [I3 [A3 [B3 C3]]].
        rewrite Nat.eqb_refl in A3.
        rewrite (proj2 (Nat.eqb_neq klo khi) ltac:(congruence)) in B3.
        rewrite (proj2 (Nat.eqb_neq klo kmid) ltac:(congruence)) in C3.
        split; [exact I3 | split; [exact A3 | split; assumption]]. }
      cbn [block_out bt_arity Datatypes.length Nat.eqb List.app].
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH (S md) hi md F0 _ r HL3) as [L' [h [v [E HL']]]]; try lia; [exact Hr |].
      unfold bs_loop, bs_pre, bs_post in E. cbn [List.app] in E.
      rewrite E. exists L', h, v. split; [reflexivity | exact HL'].
    - try rewrite (wrap_nat md) by lia.
      rewrite (set_val_upd L2 khi _ (V32 (Z.of_nat hi)) B2) by reflexivity.
      unfold with_locals. cbn [s_globals s_mem].
      assert (HL3 : LS (upd L2 khi (V32 (Z.of_nat md))) lo md md).
      { destruct (LS_set L2 lo hi md khi (Z.of_nat md) HL2 ltac:(tauto)) as [I3 [A3 [B3 C3]]].
        rewrite Nat.eqb_refl in B3.
        rewrite (proj2 (Nat.eqb_neq khi klo) ltac:(congruence)) in A3.
        rewrite (proj2 (Nat.eqb_neq khi kmid) ltac:(congruence)) in C3.
        split; [exact I3 | split; [exact A3 | split; assumption]]. }
      cbn [block_out bt_arity Datatypes.length Nat.eqb List.app].
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH lo md md F0 _ r HL3) as [L' [h [v [E HL']]]]; try lia; [exact Hr |].
      unfold bs_loop, bs_pre, bs_post in E. cbn [List.app] in E.
      rewrite E. exists L', h, v. split; [reflexivity | exact HL'].
  Qed.
End Loop.

(** ** The search function: parameters [pre] (the table first), locals
    [lo], [hi], [mid], [x], scratch after them *)

Lemma nth_app_len : forall (pre r : list val) i, nth_error (pre ++ r) (List.length pre + i) = nth_error r i.
Proof. intros pre r i. rewrite nth_error_app2 by lia. f_equal. lia. Qed.

Lemma upd_app_len : forall pre r i v, upd (pre ++ r) (List.length pre + i) v = pre ++ upd r i v.
Proof. induction pre as [|a pre IH]; intros r i v; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma args_ok_len : forall ts vs, args_ok ts vs = true -> List.length ts = List.length vs.
Proof.
  induction ts as [|a ts IH]; intros [|v vs] H; cbn in H |- *; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [_ H]. rewrite (IH vs H). reflexivity.
Qed.

Definition bs_body (np : nat) (test : list instr) : list instr :=
  [ILocalGet 1; ILocalSet (np + 1); IBlock None [ILoop None (bs_loop test (np + 0) (np + 1) (np + 2))];
   ILocalGet (np + 0); IExtendU].

Definition bs_locals : list vt := [I32; I32; I32; I32; I32].

Section Call.
  Variables (M : wmodule) (test : list instr) (below : gv -> bool) (t : list gv).
  Variables (gs : list val) (m : mem) (G : nat) (pre : list val) (ps : list vt).
  Hypothesis Hlen : Z.of_nat (List.length t) < 2 ^ 32.
  Hypothesis Hpre1 : nth_error pre 1 = Some (V32 (Z.of_nat (List.length t))).
  Hypothesis Hargs : args_ok ps pre = true.

  Definition sloc (lo hi mid a z : Z) : list val := pre ++ [V32 lo; V32 hi; V32 mid; V32 a; V32 z].

  Hypothesis Hb : forall F lo hi mid a z xr, (G + 2 <= F)%nat -> nth_error t mid = Some xr ->
    exists a' z', seq (step M (exec F M)) test (mk_state (sloc (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a z) gs m) [] =
      ONormal (mk_state (sloc (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a' z') gs m) [V32 (if below xr then 1 else 0)].

  Definition SInv (L : list val) : Prop := exists lo hi mid a z, L = sloc lo hi mid a z.

  Lemma sinv_upd : forall L k z, SInv L ->
    (k = List.length pre + 0 \/ k = List.length pre + 1 \/ k = List.length pre + 2)%nat -> SInv (upd L k (V32 z)).
  Proof.
    intros L k z [lo [hi [mid [a [w ->]]]]] [-> | [-> | ->]]; unfold sloc; rewrite upd_app_len; cbn [upd].
    - exists z, hi, mid, a, w. reflexivity.
    - exists lo, z, mid, a, w. reflexivity.
    - exists lo, hi, z, a, w. reflexivity.
  Qed.

  Lemma hb_ls : forall F L lo hi mid x, (G + 2 <= F)%nat ->
    LS (List.length pre + 0) (List.length pre + 1) (List.length pre + 2) SInv L lo hi mid ->
    nth_error t mid = Some x ->
    exists L', seq (step M (exec F M)) test (mk_state L gs m) [] =
               ONormal (mk_state L' gs m) [V32 (if below x then 1 else 0)] /\
               LS (List.length pre + 0) (List.length pre + 1) (List.length pre + 2) SInv L' lo hi mid.
  Proof.
    intros F L lo hi mid x HF [[lo' [hi' [mid' [a [z ->]]]]] [A [B C]]] Ex.
    unfold sloc in A, B, C. rewrite nth_app_len in A, B, C. cbn [nth_error] in A, B, C.
    injection A as ->. injection B as ->. injection C as ->.
    destruct (Hb F lo hi mid a z x HF Ex) as [a' [z' E]]. rewrite E.
    exists (sloc (Z.of_nat lo) (Z.of_nat hi) (Z.of_nat mid) a' z'). split; [reflexivity |].
    split; [eexists _, _, _, _, _; reflexivity |].
    unfold sloc. rewrite !nth_app_len. cbn [nth_error]. auto.
  Qed.

  Theorem bs_call : forall k F f r s st,
    nth_error (wm_funcs M) k = Some (mk_func ps [I64] bs_locals (bs_body (List.length pre) test)) ->
    s_mem s = m -> s_globals s = gs ->
    gbs f below t 0 (List.length t) = Some r -> (f + G + 3 <= F)%nat ->
    step M (exec (S F) M) (ICall k) s (rev pre ++ st) = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros k F f r [locs gs' m'] st Hk Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    pose proof (args_ok_len _ _ Hargs) as Hl.
    cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body].
    rewrite length_app, length_rev, Hl.
    replace (Nat.leb (List.length pre) (List.length pre + List.length st)) with true
      by (symmetry; apply Nat.leb_le; lia).
    rewrite firstn_app, length_rev, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite length_rev; lia).
    rewrite rev_involutive, Hargs.
    rewrite skipn_app, length_rev, Nat.sub_diag, skipn_O, skipn_all2 by (rewrite length_rev; lia).
    rewrite exec_S. unfold call_locals, bs_locals. cbn [map default_val mkval fn_locals fn_body].
    change (wrap I32 0) with 0.
    set (L0 := pre ++ [V32 0; V32 (Z.of_nat (List.length t)); V32 0; V32 0; V32 0]).
    assert (S1 : seq (step M (exec F M)) [ILocalGet 1; ILocalSet (List.length pre + 1)]
                   (mk_state (pre ++ [V32 0; V32 0; V32 0; V32 0; V32 0]) gs m) [] = ONormal (mk_state L0 gs m) []).
    { cbn [seq step exec_basic s_locals].
      rewrite nth_error_app1 by (apply nth_error_Some; congruence). rewrite Hpre1.
      cbn [s_locals]. rewrite (set_val_upd _ _ _ (V32 0)) by first [rewrite nth_app_len; reflexivity | reflexivity].
      cbn [s_locals s_globals s_mem with_locals]. rewrite upd_app_len. reflexivity. }
    destruct (loop_spec M test below t gs m G (List.length pre + 0) (List.length pre + 1) (List.length pre + 2)
                SInv Hlen ltac:(lia) ltac:(lia) ltac:(lia) sinv_upd hb_ls f 0 (List.length t) 0 F L0 r)
      as [L' [h [v [E HL']]]].
    - split; [exists 0, (Z.of_nat (List.length t)), 0, 0, 0; reflexivity |].
      unfold L0. rewrite !nth_app_len. cbn [nth_error Z.of_nat]. auto.
    - lia.
    - exact Hr.
    - lia.
    - unfold bs_body.
      change (seq ?e (?a :: ?b :: ?r) ?s ?st) with (seq e ([a; b] ++ r) s st).
      cbn [s_globals s_mem]. rewrite seq_app, S1. cbn [seq]. rewrite step_block, seq1, E.
      destruct HL' as [_ [A _]].
      cbn [block_out bt_arity Nat.leb firstn List.app seq step exec_basic s_locals].
      rewrite A.
      pose proof (gbs_bound below t f 0 (List.length t) r ltac:(lia) Hr) as Rr.
      cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem].
      rewrite wrap_small by lia. reflexivity.
  Qed.
End Call.

(** ** A column against a key held in locals *)

Definition flat_key (t : gty) : bool := match t with YI | YB | YS => true | _ => false end.

(** Pushes [value_cmp] of the column of type [t] at offset [o] of the row
    at local [ka] and the key in locals [kk] (and [kk + 1] for a string),
    as an i64; [kt] is scratch. *)
Definition kcol (kstr ka kk kt : nat) (t : gty) (o : N) : list instr :=
  match t with
  | YI =>
      [ILocalGet ka; ILoad I64 None o; ILocalGet kk; IRel I64 RLtS;
       IIf None [IConst I64 (-1); IBr 1] [];
       ILocalGet ka; ILoad I64 None o; ILocalGet kk; IRel I64 RGtS;
       IIf None [IConst I64 1; IBr 1] []]
  | YB =>
      [ILocalGet ka; ILoad I32 None o; ILocalGet kk; IRel I32 RLtU;
       IIf None [IConst I64 (-1); IBr 1] [];
       ILocalGet ka; ILoad I32 None o; ILocalGet kk; IRel I32 RGtU;
       IIf None [IConst I64 1; IBr 1] []]
  | YS =>
      [ILocalGet ka; ILoad I32 None o; ILocalGet ka; ILoad I32 None (o + 4);
       ILocalGet kk; ILocalGet (S kk);
       ICall kstr; ILocalTee kt; IIf None [ILocalGet kt; IExtendS; IBr 1] []]
  | _ => []
  end.

Definition kcmpb (kstr ka kk kt : nat) (t : gty) (o : N) : instr :=
  IBlock (Some I64) (kcol kstr ka kk kt t o ++ [IConst I64 0]).

Section KCmp.
  Variables (M : wmodule) (kstr ka kk kt : nat) (F : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Variables (pa : Z) (m : mem) (gs : list val) (lim : N).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hlim : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Hypothesis HF : (N.to_nat lim < F)%nat.

  Ltac gc := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals
         mkval s_locals s_mem s_globals List.app Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
         Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?Nof8, ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?wrap_le4;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Ltac gk := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals
         mkval s_locals s_mem s_globals List.app Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
         Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?Nof8, ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?wrap_le4;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Theorem kcmpb_spec : forall t o L x ws k st, flat_key t = true ->
    nth_error L ka = Some (V32 pa) -> (exists x0, nth_error L kt = Some (V32 x0)) ->
    (forall i w, nth_error ws i = Some w -> nth_error L (kk + i) = Some w) ->
    rmem (mem_bytes m) lim t (Z.to_N pa + o) x -> rflat (mem_bytes m) lim t ws k ->
    exists u w z, dec x = Some u /\ dec k = Some w /\
      step M (exec (S F) M) (kcmpb kstr ka kk kt t o) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (value_cmp u w))) :: st).
  Proof.
    intros t o L x ws k st Ht A [x0 C] K Hx Hk.
    assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
    destruct t; try discriminate; destruct x; try contradiction.
    - (* bool *)
      destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hk; try contradiction. subst z.
      pose proof (K 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Bx Lx]. unfold GirWasm.ld in Lx.
      apply (inb_bounds m) in Bx; [| exact Hlim].
      exists (VBool b), (VBool b0), x0. split; [reflexivity | split; [reflexivity |]].
      rewrite (upd_same L kt (V32 x0) C).
      unfold kcmpb, kcol. cbn [step]. gc.
      destruct b, b0; gc; reflexivity.
    - (* int *)
      destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hk; try contradiction.
      destruct Hk as [Rk ->].
      pose proof (K 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Rx [Bx Lx]]. unfold GirWasm.ld in Lx.
      apply (inb_bounds m) in Bx; [| exact Hlim].
      apply in_range_63 in Rx, Rk.
      exists (VInt n), (VInt n0), x0. split; [reflexivity | split; [reflexivity |]].
      rewrite (upd_same L kt (V32 x0) C).
      unfold kcmpb, kcol. cbn [step]. gc. rewrite !signed_wrap64 by assumption. cbn [value_cmp].
      destruct (Z.ltb_spec n n0) as [Lt12|Ge12]; gc.
      + rewrite (proj2 (Z.compare_lt_iff _ _) Lt12). reflexivity.
      + rewrite !signed_wrap64 by assumption.
        destruct (Z.ltb_spec n0 n) as [Lt21|Ge21]; gc.
        * rewrite (proj2 (Z.compare_gt_iff _ _) Lt21). reflexivity.
        * replace (n ?= n0) with Eq by (symmetry; apply Z.compare_eq_iff; lia). reflexivity.
    - (* string *)
      destruct ws as [|[sp|z] [|[sl|z'] [|]]]; destruct k; cbn [rflat] in Hk; try contradiction.
      destruct Hk as [Psp [-> Sk]].
      pose proof (K 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      pose proof (K 1%nat _ eq_refl) as K1. rewrite Nat.add_1_r in K1.
      destruct Hx as [Bx [Sx Nx]].
      assert (Ba1 : in_bounds m (Z.to_N pa + o) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      assert (Ba2 : in_bounds m (Z.to_N pa + (o + 4)) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      clear Bx.
      pose proof (str_at_bytes m lim _ s Hlim H32 Sx) as Ex.
      pose proof (str_at_bytes m lim _ s0 Hlim H32 Sk) as Ey.
      unfold ldN in Ex. rewrite Z2N.id in Ex by apply ld_nonneg. rewrite Z2N.id in Ey by lia.
      assert (Lx : (String.length s < F)%nat).
      { destruct Sx as [I _]. unfold inb in I. lia. }
      rewrite <- N.add_assoc in Nx. unfold GirWasm.ld in Nx, Ex.
      exists (VStr s), (VStr s0).
      set (pre := [ILocalGet ka; ILoad I32 None o; ILocalGet ka; ILoad I32 None (o + 4);
                   ILocalGet kk; ILocalGet (S kk)]).
      assert (Hpre : forall G, seq (step M (exec G M)) pre (mk_state L gs m) [] =
        ONormal (mk_state L gs m) [V32 (Z.of_nat (String.length s0)); V32 sp;
                                   V32 (Z.of_nat (String.length s)); V32 (le_Z (read_bytes (mem_bytes m) (Z.to_N pa + o) 4))]).
      { intros G. unfold pre. gk. reflexivity. }
      unfold kcmpb, kcol. cbn [step].
      change (ILocalGet ka :: ILoad I32 None o :: ILocalGet ka :: ILoad I32 None (o + 4) :: ILocalGet kk
              :: ILocalGet (S kk) :: ?r) with (pre ++ r).
      rewrite <- app_assoc, seq_app.
      rewrite Hpre. cbn [seq List.app].
      rewrite (strcmp_str M F kstr (mk_state L gs m) [] _ _ s s0 Hstr Ex Ey ltac:(lia)).
      unfold cmp_val. cbn [step exec_basic s_locals].
      rewrite (set_val_upd L kt _ (V32 x0) C) by reflexivity.
      cbn [seq step exec_basic with_locals s_locals s_globals s_mem block_out bt_arity].
      rewrite wrap_wrap.
      rewrite (nth_upd_eq L kt _ (V32 x0) C).
      cbn [value_cmp]. destruct (str_cmp s s0); eexists; (split; [reflexivity | split; [reflexivity |]]);
        cbn; reflexivity.
  Qed.
End KCmp.

(** ** The row tests *)

Ltac gk0 := repeat (progress (
  cbn [seq step exec_basic as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app Nat.eqb Nat.leb
       Datatypes.length firstn]; rewrite ?wrap_wrap;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end)).

(** Row [mid]'s address into local [kx]. *)
Definition raddr_set (rs : Z) (kmid kx : nat) : list instr :=
  [ILocalGet 0; ILocalGet kmid; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet kx].

Lemma raddr_spec : forall M G L gs m p rs mid kmid kx x0,
  nth_error L 0 = Some (V32 p) -> nth_error L kmid = Some (V32 (Z.of_nat mid)) -> nth_error L kx = Some (V32 x0) ->
  0 <= p -> 0 <= rs -> Z.of_nat mid < 2 ^ 32 -> p + Z.of_nat mid * rs + rs < 2 ^ 32 ->
  seq (step M (exec G M)) (raddr_set rs kmid kx) (mk_state L gs m) [] =
  ONormal (mk_state (upd L kx (V32 (p + Z.of_nat mid * rs))) gs m) [].
Proof.
  intros M G L gs m p rs mid kmid kx x0 H0 Hm Hx Hp Hrs Hmid Hfit.
  assert (W0 : wrap I32 p = p) by (apply wrap_small; nia).
  assert (W4 : wrap I32 (Z.of_nat mid) = Z.of_nat mid) by (apply wrap_small; lia).
  assert (W1 : wrap I32 rs = rs) by (apply wrap_small; nia).
  assert (W2 : wrap I32 (Z.of_nat mid * rs) = Z.of_nat mid * rs) by (apply wrap_small; nia).
  assert (W3 : wrap I32 (p + Z.of_nat mid * rs) = p + Z.of_nat mid * rs) by (apply wrap_small; nia).
  unfold raddr_set. gk0.
  rewrite (set_val_upd L kx _ (V32 x0) Hx) by reflexivity. gk0. reflexivity.
Qed.

Lemma rel_le_c : forall c, eval_rel I64 RLeS (wrap I64 (cmp_int c)) (wrap I64 0) = match c with Gt => false | _ => true end.
Proof. intros []; reflexivity. Qed.

Definition rbs_test (np : nat) (ts : list gty) : list instr :=
  raddr_set (Z.of_N (msize (YT ts))) (np + 2) (np + 3) ++ [cmpb 1 (np + 3) 2 (np + 4) ts; IConst I64 0; IRel I64 RLtS].

Definition pbs_test (np : nat) (t0 : gty) (rs : Z) (upper : bool) : list instr :=
  raddr_set rs (np + 2) (np + 3) ++
  [kcmpb 1 (np + 3) 2 (np + 4) t0 (up (galign t0) 0); IConst I64 0; IRel I64 (if upper then RLeS else RLtS)].

Lemma rbs_hb : forall M F L gs m hp p pk mid a z np ts xs y,
  nth_error (wm_funcs M) 1 = Some f_strcmp -> forallb flat_col ts = true ->
  (hp <= mem_size m)%N -> (hp < 2 ^ 32)%N -> (N.to_nat hp + 3 <= F)%nat -> (3 <= np)%nat ->
  nth_error L 0 = Some (V32 p) -> nth_error L 2 = Some (V32 pk) ->
  nth_error L (np + 2) = Some (V32 (Z.of_nat mid)) ->
  nth_error L (np + 3) = Some (V32 a) -> nth_error L (np + 4) = Some (V32 z) ->
  0 <= p -> Z.of_nat mid < 2 ^ 32 -> p + Z.of_nat mid * Z.of_N (msize (YT ts)) + Z.of_N (msize (YT ts)) <= Z.of_N hp ->
  0 <= pk < 2 ^ 32 ->
  flds (rmem (mem_bytes m) hp) ts (Z.to_N (p + Z.of_nat mid * Z.of_N (msize (YT ts)))) 0 xs ->
  flds (rmem (mem_bytes m) hp) ts (Z.to_N pk) 0 y ->
  exists a' z', seq (step M (exec F M)) (rbs_test np ts) (mk_state L gs m) [] =
    ONormal (mk_state (upd (upd L (np + 3) (V32 a')) (np + 4) (V32 z')) gs m)
      [V32 (if row_below (GT y) (GT xs) then 1 else 0)].
Proof.
  intros M F L gs m hp p pk mid a z np ts xs y Hstr Hts Hlim H32 HF Hnp H0 H2 Hm Ha Hz Hp Hmid Hfit Hpk Fx Fy.
  unfold rbs_test. rewrite seq_app.
  set (rs := Z.of_N (msize (YT ts))) in *.
  set (pa := p + Z.of_nat mid * rs) in *.
  rewrite (raddr_spec M F L gs m p rs mid (np + 2) (np + 3) a H0 Hm Ha Hp ltac:(unfold rs; lia) Hmid ltac:(lia)).
  fold pa. cbn [seq].
  destruct F as [|F1]; [lia |].
  assert (Hlok : lok (np + 3) 2 (np + 4) pa pk (upd L (np + 3) (V32 pa))).
  { split; [eapply nth_upd_eq; exact Ha |]. split; [rewrite nth_upd_ne by lia; exact H2 |].
    exists z. rewrite nth_upd_ne by lia. exact Hz. }
  destruct (cmpb_spec M 1 (np + 3) 2 (np + 4) F1 Hstr ltac:(lia) ltac:(lia) pa pk m gs hp
              ltac:(unfold pa, rs in *; nia) Hpk Hlim H32 ltac:(lia) ts _ xs y [] Hlok Hts Fx Fy)
    as [u [w [z' [Du [Dw E]]]]].
  rewrite E. exists pa, z'.
  cbn [seq step exec_basic mkval as_t bool_val].
  unfold row_below. rewrite (row_cmp_decs xs y u w Du Dw).
  destruct (vals_cmp u w); reflexivity.
Qed.

Lemma rflat_key_len : forall m lim t ws k, flat_key t = true -> rflat m lim t ws k -> List.length ws = nflat t.
Proof.
  intros m lim t ws k Ht H. destruct t; try discriminate;
    destruct ws as [|[] [|[] [|]]]; destruct k; cbn [rflat] in H; try contradiction; reflexivity.
Qed.

Lemma pbs_hb : forall M F L gs m hp p mid a z np t0 rs upper ws k x0 xs,
  nth_error (wm_funcs M) 1 = Some f_strcmp -> flat_key t0 = true ->
  (hp <= mem_size m)%N -> (hp < 2 ^ 32)%N -> (N.to_nat hp + 3 <= F)%nat ->
  nth_error L 0 = Some (V32 p) -> nth_error L (np + 2) = Some (V32 (Z.of_nat mid)) ->
  nth_error L (np + 3) = Some (V32 a) -> nth_error L (np + 4) = Some (V32 z) ->
  (forall i w, nth_error ws i = Some w -> nth_error L (2 + i) = Some w) -> (2 + List.length ws <= np)%nat ->
  0 <= p -> 0 <= rs -> Z.of_nat mid < 2 ^ 32 -> p + Z.of_nat mid * rs + rs <= Z.of_N hp ->
  rmem (mem_bytes m) hp t0 (Z.to_N (p + Z.of_nat mid * rs) + up (galign t0) 0) x0 ->
  rflat (mem_bytes m) hp t0 ws k ->
  exists a' z', seq (step M (exec F M)) (pbs_test np t0 rs upper) (mk_state L gs m) [] =
    ONormal (mk_state (upd (upd L (np + 3) (V32 a')) (np + 4) (V32 z')) gs m)
      [V32 (if first_below upper k (GT (x0 :: xs)) then 1 else 0)].
Proof.
  intros M F L gs m hp p mid a z np t0 rs upper ws k x0 xs Hstr Ht Hlim H32 HF H0 Hm Ha Hz Hk Hnp Hp Hrs Hmid Hfit Hx Hkey.
  set (pa := p + Z.of_nat mid * rs) in *.
  unfold pbs_test. rewrite seq_app.
  rewrite (raddr_spec M F L gs m p rs mid (np + 2) (np + 3) a H0 Hm Ha Hp Hrs Hmid ltac:(lia)).
  fold pa. cbn [seq].
  destruct F as [|F1]; [lia |].
  assert (Hpa : 0 <= pa < 2 ^ 32) by (unfold pa in *; nia).
  destruct (kcmpb_spec M 1 (np + 3) 2 (np + 4) F1 Hstr pa m gs hp Hpa Hlim H32 ltac:(lia) t0 _
              (upd L (np + 3) (V32 pa)) x0 ws k [] Ht ltac:(eapply nth_upd_eq; exact Ha)
              ltac:(exists z; rewrite nth_upd_ne by lia; exact Hz)
              ltac:(intros i w Ew; rewrite nth_upd_ne;
                    [apply Hk; exact Ew | assert (i < List.length ws)%nat by (apply nth_error_Some; congruence); lia])
              Hx Hkey)
    as [u [w [z' [Du [Dw E]]]]].
  rewrite E. exists pa, z'.
  cbn [seq step exec_basic mkval as_t bool_val first_below].
  rewrite Du, Dw.
  destruct upper, (value_cmp u w); reflexivity.
Qed.

(** ** The instance functions *)

(** [PRBsearch] on a table of records [ts] and a key record: parameters
    0 p, 1 n, 2 key; locals 3 lo, 4 hi, 5 mid, 6 x, 7 scratch. *)
Definition f_rbs (ts : list gty) : func :=
  mk_func [I32; I32; I32] [I64] bs_locals (bs_body 3 (rbs_test 3 ts)).

(** [PBsearch] on a table of rows [rowt] by its first column [t0]:
    parameters 0 p, 1 n, then the key's flat values; then [lo], [hi],
    [mid], [x], scratch. *)
Definition f_pbs (rowt t0 : gty) (upper : bool) : func :=
  mk_func ([I32; I32] ++ flat t0) [I64] bs_locals
    (bs_body (2 + nflat t0) (pbs_test (2 + nflat t0) t0 (Z.of_N (msize rowt)) upper)).

Lemma rflat_key_args : forall m lim t ws k, flat_key t = true -> rflat m lim t ws k -> args_ok (flat t) ws = true.
Proof.
  intros m lim t ws k Ht H. destruct t; try discriminate;
    destruct ws as [|[] [|[] [|]]]; destruct k; cbn [rflat] in H; try contradiction; reflexivity.
Qed.

Lemma in_range_small : forall z, 0 <= z < 2 ^ 32 -> in_range z = true.
Proof. intros z H. unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. Qed.

Lemma row_addr : forall p mid sz, 0 <= p ->
  Z.to_N (p + Z.of_nat mid * Z.of_N sz) = (Z.to_N p + N.of_nat mid * sz)%N.
Proof. intros p mid sz Hp. lia. Qed.
