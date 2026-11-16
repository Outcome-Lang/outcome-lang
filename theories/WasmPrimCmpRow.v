(** * WasmPrimCmpRow: [PCmp] on two pairs, by the row comparison

    [Gir.prim_sem PCmp] on two pairs [GT [x; y]] compares the decoded
    pairs with [value_cmp] (first components, then second ones); the row
    comparison [PRowCmp] compares the decoded fields with [vals_cmp], the
    same order on two fields ([pcmp_rowcmp]). So the proved row
    comparison of [WasmPrimSortL] ([f_rowcmpL]: integer and string
    columns, strings through the library's [f_strcmp]) is an instance of
    [PCmp] on two-column rows ([cmp_pair_inst], [cmp_pair_instF]). The
    fused report step compares [(int, str)] pairs with it. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub GirWasm GirWasmLibFoot WasmBridge WasmRowsList WasmPrimSortL.
From OC Require WasmPrims.
Import ListNotations.

Local Open Scope Z_scope.

Lemma pcmp_rowcmp : forall n x1 y1 x2 y2,
  prim_sem PCmp [GT [x1; y1]; GT [x2; y2]] = prim_sem (PRowCmp n) [GT [x1; y1]; GT [x2; y2]].
Proof.
  intros n x1 y1 x2 y2. cbn [prim_sem]. unfold decs. cbn [dec map all_some].
  destruct (dec x1), (dec y1), (dec x2), (dec y2); try reflexivity.
  cbn [value_cmp vals_cmp]. destruct (value_cmp v v1), (value_cmp v0 v2); reflexivity.
Qed.

Lemma rflat_pair_shape : forall m lim ta tb ws v, rflat m lim (YT [ta; tb]) ws v -> exists x y, v = GT [x; y].
Proof.
  intros m lim ta tb ws v H. destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [_ H]. destruct l as [|x [|y [|w l]]]; cbn [flds] in H; try tauto. eauto.
Qed.

Theorem cmp_pair_inst : forall L ta tb, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  forallb cmp_col [ta; tb] = true -> inst_ok GirWasm.alloc L PCmp [YT [ta; tb]; YT [ta; tb]] YI (f_rowcmpL [ta; tb]).
Proof.
  intros L ta tb Hl Hc. destruct (rowcmpL_inst L [ta; tb] [] Hl Hc) as [P1 [P2 P3]].
  split; [exact P1 | split; [exact P2 |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [Ew [Ev [A1 A2]]]]]]]. subst vs.
  destruct (rflat_pair_shape _ _ _ _ _ _ A1) as [x1 [y1 ->]]. destruct (rflat_pair_shape _ _ _ _ _ _ A2) as [x2 [y2 ->]].
  rewrite (pcmp_rowcmp []). subst ws. exact (P3 M k s st hp _ _ Hpre Hk Har Hargs).
Qed.

Theorem cmp_pair_instF : forall L ta tb, inst_okF GirWasm.alloc L PCmp [YT [ta; tb]; YT [ta; tb]] YI (f_rowcmpL [ta; tb]).
Proof. intros L ta tb. apply inst_okF_scalar. reflexivity. Qed.

Print Assumptions cmp_pair_inst.
Print Assumptions cmp_pair_instF.
