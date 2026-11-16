(** * WasmPrimSortL: [PSortRows], [PRowCmp], [PRowEq] on rows with list columns, proved

    A view with a [collect] column has rows like [(int, list<int>)]; the
    generator's step sorts them ([PSortRows]) and the plans compare them.
    [WasmSortCall.f_sortrows] and [WasmLib.f_rowcmp_g]/[f_roweq_g] compare
    flat columns only ([WasmRows.cmpb]); the functions here are the same
    code with [WasmRowsList.cmpbL], which also compares list columns of
    [lelem] elements (integers, booleans, strings, units and right-nested
    tuples of them), so the same kernel proofs apply
    ([WasmSortCall.sortv_run], [WasmRowOrigin.RowOrigin.sortv_run]) with
    [rowsL_cmp] as the comparison hypothesis, [cfL] as the comparison
    fuel (a list of strings calls the string comparison inside the cell
    loop, about twice a flat row's fuel; see [WasmCmpFuel]) and [rowsL_reloc] as the
    relocation (a list field's pointer is copied, its cells stay below
    the arena top the call starts with). The footprint companions use
    [WasmPrimArrPtr.copied_array_fsY_ptr] for the sorted copy.

    This file depends on Stdlib, the language's theories, [WasmSub],
    [GirWasm] and the proved sort kernels. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge
  WasmMergeV WasmSortV WasmSortCall WasmCopy WasmPairs WasmRowsList WasmCmpFuel.
From OC Require Import GirWasmFoot GirWasmLibFoot WasmRowOrigin WasmRowFoot WasmPrimArrPtr.
From OC Require GirWasmProof GirProof.
Import ListNotations.

Local Open Scope Z_scope.

Lemma cmp_col_ptr : forall t, cmp_col t = true -> ptr_tree t = true.
Proof. intros t H. destruct t; try discriminate H; reflexivity. Qed.

Lemma cmp_row_ptr : forall ts, forallb cmp_col ts = true -> ptr_tree (YT ts) = true.
Proof.
  intros ts H. cbn [ptr_tree]. apply forallb_forall. intros t Ht.
  apply cmp_col_ptr. exact (proj1 (forallb_forall _ _) H t Ht).
Qed.

(** ** The comparison fuel of rows with list columns ([WasmRowsList.cfL]) *)

Global Instance cf_mono_cfL : cf_mono cfL.
Proof. intros a b H. unfold cfL. lia. Qed.

(** Not an instance ([WasmCmpFuel]): the calls below pass it by name. *)
Lemma cfL_bounded : cf_bounded cfL (big + big).
Proof. intros l H. pose proof (big_gt l H). unfold cfL. lia. Qed.

(** ** [PSortRows] *)

Definition f_sortrowsL (ts : list gty) : func := f_sortv (YT ts) (cmpbL 1 0 2 8 ts).

Definition sortl_ready (ts : list gty) : bool :=
  forallb cmp_col ts && (0 <? msize (YT ts))%N && (msize (YT ts) <? 2 ^ 31)%N.

Lemma sortl_ready_spec : forall ts, sortl_ready ts = true ->
  forallb cmp_col ts = true /\ (0 < msize (YT ts))%N /\ (msize (YT ts) < 2 ^ 31)%N.
Proof.
  intros ts H. unfold sortl_ready in H. repeat rewrite andb_true_iff in H.
  destruct H as [[C P] B]. apply N.ltb_lt in P, B. auto.
Qed.

Theorem sortrowsL_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (PSortRows n) [YL (YT ts)] (YV (YT ts)) (f_sortrowsL ts).
Proof.
  intros L ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  assert (Hps : prim_sem (PSortRows n) [GL l] = Some (GL (sort_dedup row_cmp l))) by reflexivity.
  rewrite Hps.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  assert (E : forall F, (2 * List.length l + (big + big) + 40 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (sort_dedup row_cmp l))).
  { intros F HF.
    exact (sortv_run (Hcfb := cfL_bounded) M (YT ts) (cmpbL 1 0 2 8 ts) row_cmp Hsz Hszb (msize_YT_mod8 ts) (rowsL_cmp ts Hts M Hstr)
             (rowsL_reloc ts Hts)
             good_row GirProof.row_cmp_heq GirProof.row_cmp_hrefl GirProof.row_cmp_hanti GirProof.row_cmp_htrans
             (rowsL_good ts Hts) k locs g' m hp pl l st F H0 Hk Har Hpl Hc HF). }
  cbn [rev List.app].
  split.
  - apply call_spec_fuel with (N := (2 * List.length l + (big + big) + 40)%nat). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb R]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (sort_dedup row_cmp l)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (2 * List.length l + (big + big) + 40)%nat.
    destruct (E _ (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem sortrowsL_instF : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb cmp_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okF GirWasm.alloc L (PSortRows n) [YL (YT ts)] (YV (YT ts)) (f_sortrowsL ts).
Proof.
  intros L ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A))
    as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A)) as HcF.
  change (prim_sem (PSortRows n) [GL l]) with (Some (GL (sort_dedup row_cmp l))).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  cbn [rev List.app].
  apply call_specF_fuel with (N := (2 * List.length l + (big + big) + 40)%nat). intros F HF.
  destruct (RowOrigin.sortv_run (Hcfb := cfL_bounded) (origin := rY a0 b0 (mem_bytes m) hp (YT ts))
      M (YT ts) (cmpbL 1 0 2 8 ts) row_cmp Hsz Hszb (WasmCopy.msize_YT_mod8 _)
      (rowsL_cmp ts Hts M Hstr) (rowsL_reloc ts Hts)
       good_row GirProof.row_cmp_heq GirProof.row_cmp_hrefl GirProof.row_cmp_hanti GirProof.row_cmp_htrans
       (rowsL_good ts Hts)
      k locs g' m hp pl l st F H0 Hk Har Hpl Hc HcF HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsY_ptr a0 b0 (mem_bytes m) (mem_bytes m') hp hp' (YT ts) p cnt _
    (cmp_row_ptr ts Hts) Hb Hp Hh Sb Rf Rc).
Qed.

(** ** [PRowCmp] and [PRowEq] *)

Definition f_rowcmpL (ts : list gty) : func := mk_func [I32; I32] [I64] [I32] [cmpbL 1 0 1 2 ts].
Definition f_roweqL (ts : list gty) : func := mk_func [I32; I32] [I32] [I32] [cmpbL 1 0 1 2 ts; IEqz I64].

Ltac enter_callL Hk :=
  cbn [step]; rewrite Hk;
  cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem];
  change (wrap I32 0) with 0; rewrite ?exec_S.

Ltac call_doneL :=
  cbn [seq call_out Datatypes.length Nat.eqb List.app skipn s_locals s_globals s_mem]; reflexivity.

Lemma call_spec_sameL : forall s st hp rt v res,
  arena (s_globals s) (s_mem s) hp -> rflat (mem_bytes (s_mem s)) hp rt res v ->
  call_spec (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) s st hp rt (Some v).
Proof.
  intros s st hp rt v res Har Hr. cbn [call_spec]. exists v, hp, res.
  cbn [s_locals s_globals s_mem].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity | exact Hr].
Qed.

Section RowCallL.
  Variables (L : prim_lib) (ts : list gty).
  Hypothesis Hl : nth_error (pl_funcs L) 0 = Some f_strcmp.
  Hypothesis Hts : forallb cmp_col ts = true.

  Lemma rowL_call : forall (iseq : bool) M k s st hp pa pb x y,
    lib_prefix GirWasm.alloc L M ->
    nth_error (wm_funcs M) k = Some (if iseq then f_roweqL ts else f_rowcmpL ts) ->
    arena (s_globals s) (s_mem s) hp ->
    0 <= pa < 2 ^ 32 -> flds (rmem (mem_bytes (s_mem s)) hp) ts (Z.to_N pa) 0 x ->
    0 <= pb < 2 ^ 32 -> flds (rmem (mem_bytes (s_mem s)) hp) ts (Z.to_N pb) 0 y ->
    exists u w, decs x = Some u /\ decs y = Some w /\
      forall F, (cfL hp + 3 <= F)%nat ->
      step M (exec F M) (ICall k) s (V32 pb :: V32 pa :: st) =
      ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
        ((if iseq then V32 (if vals_eqb u w then 1 else 0) else V64 (wrap I64 (cmp_int (vals_cmp u w)))) :: st).
  Proof.
    intros iseq M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy.
    pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
    pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    assert (Hlok : lok 0 1 2 pa pb [V32 pa; V32 pb; V32 0])
      by (split; [reflexivity | split; [reflexivity | eexists; reflexivity]]).
    destruct (cmpbL_spec M 1 0 1 2 (cfL hp + 1) Hstr ltac:(lia) ltac:(lia) ltac:(lia) pa pb m gs hp Pa Pb Hle H32
                ltac:(lia) ts _ x y [] Hlok Hts Fx Fy) as [u [w [z0 [Du [Dw _]]]]].
    exists u, w. split; [exact Du | split; [exact Dw |]].
    intros F HF. destruct F as [|[|F]]; try lia.
    destruct (cmpbL_spec M 1 0 1 2 F Hstr ltac:(lia) ltac:(lia) ltac:(lia) pa pb m gs hp Pa Pb Hle H32
                ltac:(lia) ts _ x y [] Hlok Hts Fx Fy) as [u' [w' [z [Du' [Dw' E]]]]].
    rewrite Du in Du'. rewrite Dw in Dw'. injection Du' as <-. injection Dw' as <-.
    destruct iseq; unfold f_roweqL, f_rowcmpL in Hk; enter_callL Hk; cbn [seq]; rewrite E.
    - cbn [seq step exec_basic as_t]. rewrite vals_eqb_cmp.
      destruct (vals_cmp u w); call_doneL.
    - call_doneL.
  Qed.
End RowCallL.

Theorem rowcmpL_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  inst_ok GirWasm.alloc L (PRowCmp n) [YT ts; YT ts] YI (f_rowcmpL ts).
Proof.
  intros L ts n Hl Hts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YT _ _ _ _ _ A1) as [pa [x [-> [-> [Pa Fx]]]]].
  destruct (rflat_YT _ _ _ _ _ A2) as [pb [y [-> [-> [Pb Fy]]]]].
  destruct (rowL_call L ts Hl Hts false M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy) as [u [w [Du [Dw E]]]].
  cbn [rev List.app].
  change (prim_sem (PRowCmp n) [GT x; GT y])
    with (match decs x, decs y with Some u, Some w => Some (GI (cmp_int (vals_cmp u w))) | _, _ => None end).
  rewrite Du, Dw. split.
  - apply call_spec_fuel with (N := (cfL hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_sameL s st hp YI _ [V64 (wrap I64 (cmp_int (vals_cmp u w)))] Har).
    cbn [rflat]. split; [apply cmp_int_range | reflexivity].
  - intros v _. exists (cfL hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

Theorem roweqL_inst : forall L ts, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  inst_ok GirWasm.alloc L PRowEq [YT ts; YT ts] YB (f_roweqL ts).
Proof.
  intros L ts Hl Hts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YT _ _ _ _ _ A1) as [pa [x [-> [-> [Pa Fx]]]]].
  destruct (rflat_YT _ _ _ _ _ A2) as [pb [y [-> [-> [Pb Fy]]]]].
  destruct (rowL_call L ts Hl Hts true M k s st hp pa pb x y Hpre Hk Har Pa Fx Pb Fy) as [u [w [Du [Dw E]]]].
  cbn [rev List.app].
  change (prim_sem PRowEq [GT x; GT y])
    with (match decs x, decs y with Some u, Some w => Some (GB (vals_eqb u w)) | _, _ => None end).
  rewrite Du, Dw. split.
  - apply call_spec_fuel with (N := (cfL hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_sameL s st hp YB _ [V32 (if vals_eqb u w then 1 else 0)] Har).
    cbn [rflat]. reflexivity.
  - intros v _. exists (cfL hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

Theorem rowcmpL_instF : forall L ts n, inst_okF GirWasm.alloc L (PRowCmp n) [YT ts; YT ts] YI (f_rowcmpL ts).
Proof. intros. apply inst_okF_scalar. reflexivity. Qed.

Theorem roweqL_instF : forall L ts, inst_okF GirWasm.alloc L PRowEq [YT ts; YT ts] YB (f_roweqL ts).
Proof. intros. apply inst_okF_scalar. reflexivity. Qed.

Print Assumptions sortrowsL_inst.
Print Assumptions sortrowsL_instF.
Print Assumptions rowcmpL_inst.
Print Assumptions roweqL_inst.
Print Assumptions rowcmpL_instF.
Print Assumptions roweqL_instF.
