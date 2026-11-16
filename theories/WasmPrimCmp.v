(** * WasmPrimCmp: [PCmp] on two integers

    [(a > b) - (a < b)] (signed), extended to i64: [Gir.prim_sem PCmp] on
    two [GI] values, [cmp_int (Z.compare a b)]. The fused todo step
    compares integers with it ([OL_WASM_DIAG=1] listed it as the proved
    library's one missing instance there, beside the in-place insertion
    that [OL_WASM_LIB=proved_ins] adds). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Gir WasmSub GirWasm WasmPrims WasmBridge WasmShow GirWasmLibFoot.
Import ListNotations.

Local Open Scope Z_scope.

Definition f_cmp_ii : func :=
  mk_func [I64; I64] [I64] []
    [ILocalGet 0; ILocalGet 1; IRel I64 RGtS; ILocalGet 0; ILocalGet 1; IRel I64 RLtS; IBin I32 BSub; IExtendS].

Lemma wrap_bool : forall c : bool, wrap I32 (if c then 1 else 0) = if c then 1 else 0.
Proof. intros []; reflexivity. Qed.

Lemma cmp_ii_val : forall a b,
  wrap I64 (signed I32 (wrap I32 ((if b <? a then 1 else 0) - (if a <? b then 1 else 0)))) =
  wrap I64 (cmp_int (Z.compare a b)).
Proof.
  intros a b. destruct (Z.compare_spec a b) as [E|L|G].
  - subst. rewrite Z.ltb_irrefl. reflexivity.
  - replace (b <? a) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - replace (b <? a) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Theorem cmp_ii_inst : forall L, inst_ok GirWasm.alloc L PCmp [YI; YI] YI f_cmp_ii.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YI _ _ _ _ A1) as [a [-> [-> Ra]]].
  destruct (rflat_YI _ _ _ _ A2) as [b [-> [-> Rb]]].
  pose proof (in_range_62 a Ra). pose proof (in_range_62 b Rb).
  change (prim_sem PCmp [GI a; GI b]) with (Some (GI (cmp_int (Z.compare a b)))).
  assert (Sa : signed I64 (wrap I64 a) = a) by (apply signed_wrap64; lia).
  assert (Sb : signed I64 (wrap I64 b) = b) by (apply signed_wrap64; lia).
  assert (E : forall F, (1 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ([V64 (wrap I64 a)] ++ [V64 (wrap I64 b)]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V64 (wrap I64 (cmp_int (Z.compare a b))) :: st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_cmp_ii in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite exec_S.
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin WasmSub.bool_val mkval s_locals s_globals s_mem].
    rewrite ?wrap_wrap, ?Sa, ?Sb, ?wrap_bool, ?cmp_ii_val.
    cbn [call_out Datatypes.length Nat.eqb List.app s_locals s_globals s_mem]. reflexivity. }
  split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
    cbn [call_spec]. exists (GI (cmp_int (Z.compare a b))), hp, [V64 (wrap I64 (cmp_int (Z.compare a b)))].
    cbn [s_locals s_globals s_mem rev List.app].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity |].
    cbn [rflat]. split; [destruct (Z.compare a b); reflexivity | reflexivity].
  - intros v _. exists 1%nat. rewrite E by lia. discriminate.
Qed.

Theorem cmp_ii_instF : forall L, inst_okF GirWasm.alloc L PCmp [YI; YI] YI f_cmp_ii.
Proof. intros L. apply inst_okF_scalar. reflexivity. Qed.

Print Assumptions cmp_ii_inst.
Print Assumptions cmp_ii_instF.
