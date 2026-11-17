(** * WasmGroupFoldPCall: [WasmGroupFoldP.f_gfold_p] meets [GirWasm.inst_ok]
    and [GirWasmLibFoot.inst_okF] for [PGroupFold] of the fusion pass's
    integer sum over pairs [((k), (a, b))]

    Report's fused step ([GirFuseFold], [GirFuseLines]) keeps one
    [PGroupFold] of the integer sum over the pairs [((c), (o, a))] of the
    requests passing the guards and the orders: in step definition 9, run
    only when the one-request check fails (no request, a request on
    another path, several requests in a tick).

    The call ([gfold_call]): the sort inline ([WasmGroupFoldPSort.gsort_body]),
    its rows ([WasmGroupFoldP.elems_pg], strictly increasing by
    [GirFacts.sort_dedup_ok]), then no rows ([gf_empty]: the empty list)
    or the scan ([gf_main]); its result is [prim_sem]'s
    ([WasmGroupFoldPV.gfold_pairs]). A trap only where the arena cannot
    grow or the cells' bytes pass 2^32. [gfold_inst] is the
    [inst_ok], [gfold_instF] the [inst_okF]; [gfold_st] registers the
    instance in [WasmLib.st_inst] for [list<((int), (int, int))>]. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFoot GirWasmFootCons GirWasmLibFoot WasmBridge.
From OC Require Import WasmTabFoldPV WasmTabFoldPEmit WasmSortV WasmGroupFoldPV WasmGroupFoldPSort WasmGroupFoldP.
From OC Require WasmAppendPCall WasmSortCall WasmPrims WasmTabFoldPCall GirFacts.
Import ListNotations.

Local Open Scope Z_scope.

(** The result's type. *)
Definition gout_ty : gty := YL (YT [YI; YSum YI YU]).

Lemma gf_locals_eq : forall pl, [V32 pl] ++ map default_val gf_locals = SL pl 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0.
Proof. reflexivity. Qed.

Lemma cellsok_nil : forall a b m lim, cellsok a b m lim 0 [].
Proof. intros a b m lim. split; [lia |]. split; reflexivity. Qed.

Theorem gfold_call : forall L ts t z M k s st hp ws vs a b,
  nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some (f_gfold_p z) ->
  arena (s_globals s) (s_mem s) hp -> rflats (mem_bytes (s_mem s)) hp [YL gpair_ty] ws vs -> (b <= hp)%N ->
  exists N, forall F, (N <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ws ++ st) = OTrap \/
    exists g' m' hp' out v, step M (exec F M) (ICall k) s (rev ws ++ st) = ONormal (mk_state (s_locals s) g' m') (V32 out :: st) /\
      prim_sem (PGroupFold ts t cadd0 (VInt z)) vs = Some v /\
      arena g' m' hp' /\ (hp <= hp')%N /\ tl g' = tl (s_globals s) /\ same_below hp (mem_bytes (s_mem s)) (mem_bytes m') /\
      fsY a b (mem_bytes m') hp' gout_ty [V32 out] v.
Proof.
  intros L ts t z M k s st hp ws vs a b Hl Hpre Hk Har Hargs Hb.
  pose proof (lib_prefix_alloc L M Hpre) as Halloc.
  pose proof (lib_prefix_funcs L M 0 WasmPrims.f_strcmp Hpre Hl) as Hstr.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (WasmSortCall.rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct s as [ls gs m]. cbn [s_locals s_globals s_mem] in *.
  pose proof Har as [g0 [Eg [Hle [H8 [H32 Hpg]]]]]. subst gs.
  exists (2 * length l + WasmSortCall.big + 40)%nat. intros F HF.
  cbn [rev List.app].
  change (V32 pl :: st) with (rev [V32 pl] ++ st).
  rewrite (WasmAppendPCall.call_enter M F k _ _ [V32 pl] st Hk eq_refl eq_refl).
  destruct F as [|F']; [lia |]. rewrite exec_S. cbn [fn_body f_gfold_p fn_locals fn_results s_globals s_mem].
  rewrite gf_locals_eq, seq_app.
  destruct (gsort_body M g0 m hp pl l F' Halloc Hstr Har Hpl Hc ltac:(lia))
    as [Et | [m' [hp' [p [cnt [v0 [v1 [v2 [v3 [v4 [v5 [v6 [v7 [v8 [v9 [v10 [v11 [v12 [v13 [v14 [v15 [E1 [Har' [Hle' [Sb' Rf]]]]]]]]]]]]]]]]]]]]]]]]].
  { cbv zeta in Et. rewrite Et. left. reflexivity. }
  cbv zeta in E1. rewrite E1. cbv iota.
  (* the sorted rows *)
  cbn [rflat] in Rf. destruct Rf as [Hp [Hcnt [[Ec Ec32] [Il El]]]].
  rewrite gpair_size in El, Il.
  destruct (elems_pg _ _ _ _ El) as [T [Hs [Hok HR]]]. rewrite Z2N.id in HR by lia.
  pose proof (cells_is_pg _ _ _ _ Hc) as Pl.
  destruct (GirFacts.sort_dedup_ok pair_cmp is_pg pg_heq pg_refl pg_anti pg_trans l Pl) as [SSd _].
  rewrite Hs in SSd. pose proof (SS_pg T SSd) as SS.
  pose proof (gfold_pairs ts t z l T Hs Hok SS) as Hsem.
  unfold inb in Il. rewrite Hs, length_map in Ec, Il. subst cnt.
  assert (Hbig : (length T < WasmSortCall.big)%nat).
  { pose proof (WasmSortCall.big_gt (N.of_nat (length T)) ltac:(lia)) as B. rewrite Nat2N.id in B. exact B. }
  destruct T as [|r0 T'] eqn:ET.
  - (* no rows: the empty list *)
    cbn [length Z.of_nat].
    rewrite (gf_empty M (exec F' M) (V32 (Z.of_N hp') :: g0) m' z v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p Hp).
    right. cbn [call_out length Nat.leb List.app firstn s_locals s_globals s_mem].
    exists (V32 (Z.of_N hp') :: g0), m', hp', 0, (GL []).
    split; [reflexivity |]. split; [exact Hsem |].
    split; [exact Har' |]. split; [exact Hle' |]. split; [reflexivity |]. split; [exact Sb' |].
    apply WasmTabFoldPCall.cellsok_fsY. apply cellsok_nil.
  - rewrite <- ET in *.
    destruct (gf_main M F' z g0 m' hp' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p T a b Halloc Har' HR Hok
                ltac:(rewrite ET; discriminate) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Et | [L' [g2 [mf [outp [hp2 [E2 [Har2 [Hle2 [Htl2 [Sb2 [r1 [Er1 Cs2]]]]]]]]]]]]].
    { cbv zeta in Et. rewrite Et. left. reflexivity. }
    cbv zeta in E2. rewrite E2.
    right. cbn [call_out length Nat.eqb List.app s_locals s_globals s_mem].
    rewrite ET in Er1. injection Er1 as <-. rewrite ET in Cs2. cbn [skipn] in Cs2.
    exists g2, mf, hp2, outp, (GL (gfinal z r0 T')).
    split; [reflexivity |]. split; [exact Hsem |].
    split; [exact Har2 |]. split; [lia |]. split; [cbn [tl]; exact Htl2 |].
    split; [intros x Hx; rewrite Sb2 by lia; apply Sb'; exact Hx |].
    apply WasmTabFoldPCall.cellsok_fsY. exact Cs2.
Qed.

Theorem gfold_inst : forall L ts t z, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  inst_ok GirWasm.alloc L (PGroupFold ts t (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z)) [YL gpair_ty] gout_ty (f_gfold_p z).
Proof.
  intros L ts t z Hl. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (gfold_call L ts t z M k s st hp ws vs 0%N 0%N Hl Hpre Hk Har Hargs (N.le_0_l hp)) as [N C].
  split.
  - apply call_spec_fuel with (N := N). intros F HF.
    destruct (C F HF) as [Et | [g' [m' [hp' [out [v [Eo [Ep [Har' [Hle' [Htl' [Hsb' Fs]]]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. unfold cadd0 in Ep. rewrite Ep. cbn [call_spec]. exists v, hp', [V32 out].
    cbn [s_locals s_globals s_mem rev List.app].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact Htl' |].
    split; [exact Har' |]. split; [exact Hle' |]. split; [exact Hsb' |]. exact (fsY_rflat _ _ _ _ _ _ _ Fs).
  - intros v _. exists N. destruct (C N (le_n N)) as [Et | [? [? [? [? [? [Eo _]]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem gfold_instF : forall L ts t z, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  inst_okF GirWasm.alloc L (PGroupFold ts t (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z)) [YL gpair_ty] gout_ty (f_gfold_p z).
Proof.
  intros L ts t z Hl M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct (gfold_call L ts t z M k s st hp ws vs a b Hl Hpre Hk Har Hargs Hb) as [N C].
  apply call_specF_fuel with (N := N). intros F HF.
  destruct (C F HF) as [Et | [g' [m' [hp' [out [v [Eo [Ep [Har' [Hle' [Htl' [Hsb' Fs]]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v' Har2 Est Ev Hr.
  rewrite (arena_hp_uniq _ _ _ _ Har2 Har').
  change (V32 out :: st) with (rev [V32 out] ++ st) in Est. apply res_inj in Est. subst res.
  unfold cadd0 in Ep. rewrite Ep in Ev. injection Ev as <-. exact Fs.
Qed.

(** ** For the library: [PGroupFold] of the integer sum over [list<((int), (int, int))>] *)
Definition gfold_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PGroupFold _ _ (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z), [YL (YT [YT [YI]; YT [YI; YI]])] =>
      Some (gout_ty, f_gfold_p z)
  | _, _ => None
  end.

Ltac gfold_cases H :=
  unfold gfold_st in H;
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-.

Theorem gfold_st_ok : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  gfold_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof. intros L p ats rt f Hl H. gfold_cases H. apply gfold_inst. exact Hl. Qed.

Theorem gfold_st_okF : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  gfold_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof. intros L p ats rt f Hl H. gfold_cases H. apply gfold_instF. exact Hl. Qed.

Print Assumptions gfold_st_ok.
Print Assumptions gfold_st_okF.
