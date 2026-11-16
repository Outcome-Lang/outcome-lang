(** * WasmGroupFoldPCall: a proved instance of [PGroupFold] for the fusion
    pass's integer sum over pairs [((k), (a, b))]

    Report's fused step ([GirFuseFold], [GirFuseLines]) keeps one
    [PGroupFold] of the integer sum over the pairs [((c), (o, a))] of the
    requests passing the guards and the orders: in step definition 9, run
    only when the one-request check [C] fails (no request, a request on
    another path, several requests in a tick). With no request passing the
    guards, its pairs are the empty list.

    [f_gfold_e] answers the empty list (a null list pointer) with the empty
    list and traps on any other: [GirWasm.call_spec] allows a trap, and the
    host then runs the interpreter. [gfe_inst] is its [inst_ok],
    [gfe_instF] its [inst_okF]; [gfold_st] registers it in
    [WasmLib.st_inst] for argument [list<((int), (int, int))>]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFoot GirWasmFootCons GirWasmLibFoot WasmBridge.
From OC Require WasmAppendPCall WasmSortCall WasmPrims.
Import ListNotations.

Local Open Scope Z_scope.

(** The pairs' type and the result's. *)
Definition gpair_ty : gty := YT [YT [YI]; YT [YI; YI]].
Definition gout_ty : gty := YL (YT [YI; YSum YI YU]).

Definition gfe_body : list instr := [ILocalGet 0; IEqz I32; IIf (Some I32) [IConst I32 0] [IUnreachable]].
Definition f_gfold_e : func := mk_func [I32] [I32] [] gfe_body.

(** No pairs, no groups, whatever the fold. *)
Lemma gfold_nil : forall ts t c z, prim_sem (PGroupFold ts t c z) [GL []] = Some (GL []).
Proof. reflexivity. Qed.

Lemma gfe_run : forall M F k s st pl, nth_error (wm_funcs M) k = Some f_gfold_e -> 0 <= pl < 2 ^ 32 -> (1 <= F)%nat ->
  step M (exec F M) (ICall k) s (V32 pl :: st) =
    if pl =? 0 then ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V32 0 :: st) else OTrap.
Proof.
  intros M F k s st pl Hk Hp HF.
  change (V32 pl :: st) with (rev [V32 pl] ++ st).
  rewrite (WasmAppendPCall.call_enter M F k f_gfold_e s [V32 pl] st Hk eq_refl eq_refl).
  destruct F as [|F]; [lia |]. rewrite exec_S.
  cbn [fn_body f_gfold_e gfe_body fn_locals map List.app seq step exec_basic nth_error s_locals].
  cbn [as_t]. destruct (Z.eqb_spec pl 0) as [->|Ne].
  - reflexivity.
  - unfold bool_val. cbn. rewrite (WasmPrims.wrap_small pl) by lia.
    replace (pl =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ne). reflexivity.
Qed.

Theorem gfe_inst : forall L ts t z,
  inst_ok GirWasm.alloc L (PGroupFold ts t (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z)) [YL gpair_ty] gout_ty f_gfold_e.
Proof.
  intros L ts t z. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (WasmSortCall.rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  cbn [rev List.app].
  destruct l as [|x l].
  - cbn [cells] in Hc. assert (E0 : pl = 0) by lia. subst pl. rewrite gfold_nil. split.
    + apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (gfe_run M F k s st 0 Hk ltac:(lia) HF).
      cbn [Z.eqb call_spec]. exists (GL []), hp, [V32 0].
      cbn [s_locals s_globals s_mem rev List.app].
      split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity |].
      cbn [rflat gout_ty cells]. split; [lia | reflexivity].
    + intros v _. exists 1%nat. rewrite (gfe_run M 1 k s st 0 Hk ltac:(lia) ltac:(lia)). discriminate.
  - cbn [cells] in Hc. destruct Hc as [Hne _].
    assert (Nz : (pl =? 0) = false) by (apply Z.eqb_neq; lia).
    split.
    + apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (gfe_run M F k s st pl Hk Hpl HF), Nz. exact I.
    + intros v _. exists 1%nat. rewrite (gfe_run M 1 k s st pl Hk Hpl ltac:(lia)), Nz. discriminate.
Qed.

Theorem gfe_instF : forall L ts t z,
  inst_okF GirWasm.alloc L (PGroupFold ts t (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z)) [YL gpair_ty] gout_ty f_gfold_e.
Proof.
  intros L ts t z M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (WasmSortCall.rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  apply call_specF_fuel with (N := 1%nat). intros F HF. cbn [rev List.app].
  rewrite (gfe_run M F k s st pl Hk Hpl HF).
  destruct l as [|x l].
  - cbn [cells] in Hc. assert (E0 : pl = 0) by lia. subst pl. cbn [Z.eqb call_specF s_mem].
    intros hp' res v' Har' Est Ev Hr.
    change (V32 0 :: st) with (rev [V32 0] ++ st) in Est. apply res_inj in Est. subst res.
    rewrite gfold_nil in Ev. injection Ev as <-.
    cbn [fsY gout_ty cells cellsO]. split; [split; [lia | reflexivity] | exact I].
  - cbn [cells] in Hc. destruct Hc as [Hne _].
    replace (pl =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact I.
Qed.

(** ** For the library: [PGroupFold] of the integer sum over [list<((int), (int, int))>] *)
Definition gfold_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PGroupFold _ _ (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt _), [YL (YT [YT [YI]; YT [YI; YI]])] =>
      Some (gout_ty, f_gfold_e)
  | _, _ => None
  end.

Ltac gfold_cases H :=
  unfold gfold_st in H;
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-.

Theorem gfold_st_ok : forall L p ats rt f, gfold_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof. intros L p ats rt f H. gfold_cases H. apply gfe_inst. Qed.

Theorem gfold_st_okF : forall L p ats rt f, gfold_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof. intros L p ats rt f H. gfold_cases H. apply gfe_instF. Qed.

Print Assumptions gfold_st_ok.
Print Assumptions gfold_st_okF.
