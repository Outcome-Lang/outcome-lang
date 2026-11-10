(** * WasmPrimToList: [PToList] on arrays, proved ([inst_ok] and [inst_okF])

    The generator's carried step reads a carried table as a list
    ([XPrim PToList [XGlob c]]); the compiler views the table's header as
    an array ([cprim]: [reads_tables PToList], so the instance is asked at
    [YA te], never at [YRef]). An array ([YA te]) and a vector ([YV te])
    have the same representation, (ptr, count) over contiguous elements:
    the instance is the identity on the two words, as [PArr] on [YV te]
    ([WasmLib.arr_id_inst]) in the other direction. [f_tolist] is
    [WasmLib.f_arr_id] (the same function; this file comes before
    [WasmLib], which uses it at that name).

    This file depends on Stdlib, [WasmSub], [GirWasm], [WasmBridge],
    [GirWasmFoot] and [GirWasmLibFoot]. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmBridge GirWasmFoot GirWasmLibFoot.
Import ListNotations.

Local Open Scope Z_scope.

Definition f_tolist : func := mk_func [I32; I32] [I32; I32] [] [ILocalGet 0; ILocalGet 1].

Ltac tl_enter Hk :=
  cbn [step]; rewrite Hk;
  cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem];
  change (wrap I32 0) with 0; rewrite ?exec_S.

Ltac tl_done :=
  cbn [seq call_out Datatypes.length Nat.eqb List.app skipn s_locals s_globals s_mem]; reflexivity.

Lemma tl_spec_same : forall s st hp rt v res,
  arena (s_globals s) (s_mem s) hp -> rflat (mem_bytes (s_mem s)) hp rt res v ->
  call_spec (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) s st hp rt (Some v).
Proof.
  intros s st hp rt v res Har Hr. cbn [call_spec]. exists v, hp, res.
  cbn [s_locals s_globals s_mem].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity | exact Hr].
Qed.

(** An array's two words, and its value: [GA l] or a carried table's
    [GRef loc l]; [PToList] gives [GL l] for both. *)
Lemma rflat_YA_tolist : forall m lim te ws v, rflat m lim (YA te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ prim_sem PToList [v] = Some (GL l) /\
    rflat m lim (YV te) [V32 p; V32 c] (GL l).
Proof.
  intros m lim te ws v H.
  destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction;
    exists p, c, l; (split; [reflexivity | split; [reflexivity | exact H]]).
Qed.

Lemma fsY_YA_tolist : forall a b m lim te ws v, fsY a b m lim (YA te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ prim_sem PToList [v] = Some (GL l) /\
    fsY a b m lim (YV te) [V32 p; V32 c] (GL l).
Proof.
  intros a b m lim te ws v H.
  destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [fsY] in H; try contradiction;
    exists p, c, l; (split; [reflexivity | split; [reflexivity | exact H]]).
Qed.

Lemma tolist_step : forall M k s p c st F, (1 <= F)%nat ->
  nth_error (wm_funcs M) k = Some f_tolist ->
  step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st).
Proof.
  intros M k s p c st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_tolist in Hk. tl_enter Hk. cbn [seq step exec_basic nth_error s_locals]. tl_done.
Qed.

Theorem tolist_inst : forall L te, inst_ok GirWasm.alloc L PToList [YA te] (YV te) f_tolist.
Proof.
  intros L te. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YA_tolist _ _ _ _ _ A1) as [p [c [l [-> [Ep R]]]]].
  rewrite Ep. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (tolist_step M k s p c st F HF Hk).
    exact (tl_spec_same s st hp (YV te) _ [V32 p; V32 c] Har R).
  - intros v _. exists 1%nat. rewrite (tolist_step M k s p c st 1 (le_n _) Hk). discriminate.
Qed.

Theorem tolist_instF : forall L te, inst_okF GirWasm.alloc L PToList [YA te] (YV te) f_tolist.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_YA_tolist _ _ _ _ _ _ _ A1) as [p [c [l [-> [Ep R]]]]].
  rewrite Ep.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (tolist_step M k s p c st F HF Hk).
  apply (call_specF_same s st hp); [exact Har | exact R].
Qed.

Print Assumptions tolist_inst.
Print Assumptions tolist_instF.
