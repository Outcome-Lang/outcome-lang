(** * WasmLibStFoot: the footprint obligation for [WasmLib.proved_lib_st]

    [proved_lib_st] answers [proved_inst] first, then [st_inst] (the
    instances the generator's carried step needs for state relations:
    [PToList] on arrays, typed empty sorts, the untyped empty list under
    [PArr] and the row merges, and the merges of a row vector with a row list). Its footprint
    obligation [lib_okF] is [WasmLibFoot.proved_lib_okF] for the first and
    the companions in [WasmPrimToList], [WasmPrimNil], [WasmPrimMergeL] for
    the second. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmLibFoot WasmLib WasmLibFoot.
From OC Require Import WasmMergeV WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimArrPtr.
From OC Require Import WasmRowsList WasmPrimSortL WasmPrimMergeLL WasmPrimJoinNil.
From OC Require WasmAppendP WasmAppendPCall WasmPrimCmp WasmTabFoldPCall WasmPrimCmpRow WasmGroupFoldPCall WasmClosureInst WasmPrimTabEq WasmLookupInst.
From OC Require WasmPrimListEq WasmPrimChars WasmPrimLower WasmPrimSortW WasmPrimCmpStr.
Import ListNotations.

Theorem st_inst_okF : forall p ats rt f, st_inst p ats = Some (rt, f) ->
  inst_okF GirWasm.alloc proved_lib_st p ats rt f.
Proof.
  intros p ats rt f H. unfold st_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  try exact (WasmTabFoldPCall.tabfold_st_okF _ _ _ _ _ H);
  try exact (WasmGroupFoldPCall.gfold_st_okF proved_lib_st _ _ _ _ eq_refl H);
  try exact (WasmPrimTabEq.tabeq_st_okF proved_lib_st _ _ _ _ H);
  try exact (WasmLookupInst.lookup_st_okF proved_lib_st _ _ _ _ eq_refl H);
  try exact (WasmPrimListEq.listeq_st_okF proved_lib_st _ _ _ _ H);
  injection H as <- <-;
  repeat match goal with E : ml_ready _ _ = true |- _ => apply ml_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : arr_ptr_ready _ = true |- _ => apply arr_ptr_ready_spec in E as [? [? [? ?]]] end;
  repeat match goal with E : mll_ready _ _ = true |- _ => apply mll_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : sortl_ready _ = true |- _ => apply sortl_ready_spec in E as [? [? ?]] end;
  repeat match goal with E : cmp_row _ _ = true |- _ => apply cmp_row_eq in E as [-> ?] end;
  first [ apply tolist_instF | apply nil_sort_instF | apply nil_arr_instF | apply joinnil_instF
        | apply arr_ptr_instF; assumption
        | apply (nil_l_instF _ false) | apply (nil_l_instF _ true)
        | apply (nil_r_instF _ false) | apply (nil_r_instF _ true)
        | apply (nil_ll_instF _ false) | apply (nil_ll_instF _ true)
        | apply (nil_rl_instF _ false) | apply (nil_rl_instF _ true)
        | apply (mergevl_instF _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevl_instF _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_instF _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_instF _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergevlL_instF _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevlL_instF _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergelvL_instF _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergelvL_instF _ true); [reflexivity | assumption | assumption | assumption]
        | apply sortrowsL_instF; [reflexivity | assumption | assumption | assumption]
        | apply (mergevvL_instF _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevvL_instF _ true); [reflexivity | assumption | assumption | assumption]
        | apply rowcmpL_instF
        | apply roweqL_instF
        | apply WasmAppendPCall.append_instF; assumption
        | apply WasmPrimCmp.cmp_ii_instF
        | apply WasmPrimCmpRow.cmp_pair_instF
        | apply WasmClosureInst.closure_instF_arr | apply WasmClosureInst.closure_instF_ref
        | apply WasmPrimChars.chars_instF | apply WasmPrimLower.lower_instF
        | apply inst_okF_scalar; reflexivity
        | apply WasmPrimCmpStr.cmp_ss_instF
        | apply WasmPrimSortW.sortw_instF; [reflexivity | assumption] ].
Qed.

Theorem proved_lib_st_okF : lib_okF GirWasm.alloc proved_lib_st.
Proof.
  intros p ats rt f H. cbn [pl_inst proved_lib_st] in H. unfold proved_inst_st in H.
  destruct (proved_inst p ats) as [[rt' f'] |] eqn:E.
  - injection H as <- <-.
    apply (inst_okF_funcs GirWasm.alloc proved_lib proved_lib_st); [reflexivity |].
    exact (proved_lib_okF p ats rt' f' E).
  - exact (st_inst_okF p ats rt f H).
Qed.

Print Assumptions st_inst_okF.
Print Assumptions proved_lib_st_okF.
