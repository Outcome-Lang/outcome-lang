(** * [lib_okR] for the whole proved stateful library (#257 item a)

    [proved_lib_st_okR : lib_okR alloc proved_lib_st]: every instance of
    [WasmLib.proved_lib_st] meets the row-relocatable footprint obligation
    ([GirWasmRLibFoot.inst_okR]). By [proved_inst_st]'s cases, as
    [WasmLibStFoot.proved_lib_st_okF]:
    - a scalar result: [inst_okR_scalar];
    - arguments where [fsR] is [fsY] ([WasmLibRFoot.transparent]):
      [inst_okR_of_F] with the instance's [inst_okF] from
      [proved_lib_st_okF]; the transparency side conditions come from the
      instances' gates ([inline_tree], [flat_val], [cmp_col] columns have
      no array inside; a vector merge of rows with list columns is reached
      only when some column is not flat, so its rows are not flat rows:
      [ml_nonflat], [vv_nonflat]);
    - the instances that hand back an argument and the copying merges:
      [WasmLibStRFoot];
    - [PArr] of a list of [ptr_tree] rows ([arr_ptr_instR]): the rows are
      copied into a fresh array, each a relocated copy ([rR_ptr_reloc],
      the [rR] version of [WasmPrimArrPtr.rY_ptr_reloc]);
    - the string builder and the table group fold, whose call lemmas read
      their arguments only through [rflat] ([append_instR],
      [tabfold_instR]);
    - the closure: its result, an array of string-free rows, is [fsR] by
      its representation ([inst_okR_rflat_only], [rflat_only_arr]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmSim GirWasmFoot
  GirWasmFootCons GirWasmLibFoot GirWasmRFoot GirWasmRFootCons GirWasmRLibFoot WasmLibRFoot
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmSortCall WasmCopy WasmRowOrigin WasmRowFoot
  WasmArrList WasmPrimArrPtr WasmPairs WasmRowsList WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL
  WasmLib WasmLibFoot WasmLibStFoot WasmLibStRFoot.
From OC Require WasmAppendP WasmAppendPCall WasmTabFoldPV WasmTabFoldPCall WasmGroupFoldPCall WasmPrimTabEq WasmLookupInst
  WasmClosureInst WasmClosure2.
From OC Require WasmPrimListEq WasmPrimChars WasmPrimLower WasmPrimSortW WasmPrimCmpStr.
Import ListNotations.
Set Default Timeout 60.

(** ** [PArr] of a list of [ptr_tree] rows *)

Section RelocateR.
  Local Open Scope N_scope.
  Variables (a b : N) (m0 m1 : N -> byte) (hp lim1 : N).
  Hypothesis Hsame : same_below hp m0 m1.
  Hypothesis Hlim : (hp <= lim1)%N.

  Lemma fields_relocR : forall ts,
    Forall (fun t => forall src dst v,
      rR a b m0 hp t src v ->
      (forall j, j < msize t -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + msize t <= lim1 -> b <= dst -> rR a b m1 lim1 t dst v) ts ->
    forall off src dst l,
      flds (rR a b m0 hp) ts src off l ->
      (forall j, off <= j < fend ts off -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
      dst + fend ts off <= lim1 -> b <= dst ->
      flds (rR a b m1 lim1) ts dst off l.
  Proof.
    intros ts HI. induction HI as [|t ts Ht HI IH]; intros off src dst l H Hb Hd Ho;
      destruct l as [|x l]; cbn [flds] in *; try contradiction; try exact I.
    destruct H as [Hx Hl]. cbn [fend fold_left] in Hb, Hd.
    fold (fend ts (up (galign t) off + msize t)) in Hb, Hd.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as Fe.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    split.
    - apply (Ht (src + up (galign t) off) (dst + up (galign t) off) x Hx); [| lia | lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; lia.
    - apply (IH _ src dst l Hl); [| exact Hd | exact Ho]. intros j Hj Hh. apply Hb; lia.
  Qed.

  Theorem rR_ptr_reloc : forall t, ptr_tree t = true ->
    forall src dst v, rR a b m0 hp t src v ->
    (forall j, (j < msize t)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize t <= lim1)%N -> (b <= dst)%N -> rR a b m1 lim1 t dst v.
  Proof.
    intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
      intros Ht src dst v H Hb Hd Ho; cbn [ptr_tree] in Ht; try discriminate;
      destruct v; cbn [rR] in H |- *; try contradiction; try exact I.
    - destruct H as [Hr O]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YB src dst (GB b0) eq_refl Hr Hb Hd).
      + apply outs_above. exact Ho.
    - destruct H as [Hr O]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YI src dst (GI n) eq_refl Hr Hb Hd).
      + apply outs_above. exact Ho.
    - destruct H as [Hr [O Os]]. split.
      + exact (field_reloc m0 m1 hp lim1 Hsame Hlim YS src dst (GS s) eq_refl Hr Hb Hd).
      + split; [apply outs_above; exact Ho |].
        assert (Ep : ldN m1 dst = ldN m0 src).
        { pose proof (proj1 Hr) as Ib. unfold inb in Ib.
          unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn [msize] in *; lia. }
        rewrite Ep. exact Os.
    - pose proof (msize_YT_fend ts) as Hsz.
      apply (fields_relocR ts) with (src := src) (off := 0).
      + apply Forall_forall. intros t Hin.
        pose proof (proj1 (Forall_forall _ _) IHts t Hin) as IH.
        apply IH. exact (proj1 (forallb_forall _ _) Ht t Hin).
      + exact H.
      + intros j Hj Hh. apply Hb; lia.
      + lia.
      + exact Ho.
    - destruct H as [[Ib Hs] [O Os]].
      assert (Ep : ldN m1 dst = ldN m0 src).
      { unfold inb in Ib. unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn [msize] in *; lia. }
      assert (Hm : mono m0 m1 hp lim1) by (split; [exact Hsame | exact Hlim]).
      rewrite Ep. split; [split |].
      + unfold inb. cbn [msize] in Hd. lia.
      + exact (sumb_mono _ _ _ _ m0 m1 hp lim1 _ _ Hm (fun q x Hx => rR_mono ta a b m0 m1 hp lim1 q x Hm Hx)
                 (fun q x Hx => rR_mono tb a b m0 m1 hp lim1 q x Hm Hx) Hs).
      + split; [apply outs_above; exact Ho | exact Os].
    - destruct H as [[Ib Hs] [O Os]].
      assert (Ep : ldN m1 dst = ldN m0 src).
      { unfold inb in Ib. unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn [msize] in *; lia. }
      assert (Hm : mono m0 m1 hp lim1) by (split; [exact Hsame | exact Hlim]).
      rewrite Ep. split; [split |].
      + unfold inb. cbn [msize] in Hd. lia.
      + exact (sumb_mono _ _ _ _ m0 m1 hp lim1 _ _ Hm (fun q x Hx => rR_mono ta a b m0 m1 hp lim1 q x Hm Hx)
                 (fun q x Hx => rR_mono tb a b m0 m1 hp lim1 q x Hm Hx) Hs).
      + split; [apply outs_above; exact Ho | exact Os].
    - destruct H as [[Ib Hc] [O Oc]].
      assert (Ep : ldN m1 dst = ldN m0 src).
      { unfold inb in Ib. unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn [msize] in *; lia. }
      assert (Hm : mono m0 m1 hp lim1) by (split; [exact Hsame | exact Hlim]).
      rewrite Ep. split; [split |].
      + unfold inb. cbn [msize] in Hd. lia.
      + exact (cells_mono _ _ m0 m1 hp lim1 Hm (fun q x Hx => rR_mono te a b m0 m1 hp lim1 q x Hm Hx) l _ Hc).
      + split; [apply outs_above; exact Ho |].
        exact (cellsO_mono _ _ a b m0 m1 hp lim1 Hm (fun _ _ H => H) _ l _ Hc Oc).
  Qed.
End RelocateR.

(** A fresh vector of relocated copies of [rR] rows. *)
Lemma copied_array_fsR_ptr : forall a b m0 m1 hp hp' t p c l,
  ptr_tree t = true -> (b <= hp)%N -> (hp <= Z.to_N p)%N -> (hp <= hp')%N ->
  same_below hp m0 m1 ->
  rflat m1 hp' (YV t) [V32 p; V32 c] (GL l) ->
  elems (RowOrigin.good (origin := rR a b m0 hp t) t m0 hp m1) (msize t) (Z.to_N p) l ->
  fsR a b m1 hp' (YV t) [V32 p; V32 c] (GL l).
Proof.
  intros a b m0 m1 hp hp' t p c l Ht Hb Hp Hh Sb [Pa [Pc [Hc [Ib E]]]] Rc.
  split; [exact Pa |]. split; [exact Pc |]. split; [exact Hc |]. split; [exact Ib |].
  apply WasmMergeV.elems_intro. intros j v En.
  assert (Hj : (j < List.length l)%nat) by (apply nth_error_Some; congruence).
  destruct (WasmMergeV.elems_nth' _ _ _ _ _ _ Rc En) as [src [R [O B]]].
  apply relt_of_rR.
  apply (rR_ptr_reloc a b m0 m1 hp hp' Sb Hh t Ht src _ v O B).
  - unfold inb in Ib. nia.
  - nia.
Qed.

Theorem arr_ptr_instR : forall L te,
  ptr_tree te = true -> (0 < msize te)%N -> (msize te < 2 ^ 31)%N -> (msize te mod 8 = 0)%N ->
  inst_okR GirWasm.alloc L PArr [YL te] (YA te) (f_arr_list te).
Proof.
  intros L te Ht Hsz Hszb Hm8 M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A))
    as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A)) as HcR.
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]].
  cbn [s_globals s_mem s_locals] in *. subst g.
  cbn [rev List.app].
  apply call_specR_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
  destruct (arr_ptr_run (origin := rR a b (mem_bytes m) hp te)
    M te Ht Hsz Hszb Hm8 k locs g' m hp pl l st F H0 Hk Har Hpl Hc HcR HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  change (fsR a b (mem_bytes m') hp' (YV te) [V32 p; V32 cnt] (GL l)).
  exact (copied_array_fsR_ptr a b (mem_bytes m) (mem_bytes m') hp hp' te p cnt l
    Ht Hb Hp Hh Sb Rf Rc).
Qed.

(** ** Instances whose call lemmas read the arguments through [rflat] *)

Theorem append_instR : forall L ps ats f, WasmAppendP.f_append_p ps ats = Some f ->
  inst_okR GirWasm.alloc L (PAppend ps) (YS :: ats) YS f.
Proof.
  intros L ps ats f Hf M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsRs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct vs as [|v0 args]; [cbn [fsRs] in Hfs; contradiction |].
  cbn [fsRs] in Hfs. destruct Hfs as [F1 _]. change (List.length (flat YS)) with 2%nat in F1.
  destruct (firstn 2 ws) as [|[accp|] [|[accl|] [|]]] eqn:Ew; destruct v0; cbn [fsR] in F1; try contradiction.
  rename s0 into acc. destruct F1 as [[Pa [El Sa]] Oa]. subst accl.
  pose proof Har as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  destruct (WasmAppendPCall.append_call L ps ats f M k s st hp ws acc args Hf Hpre Hk Har Hargs) as [out [Er C]].
  change (prim_sem (PAppend ps) (GS acc :: args))
    with (match render args ps with Some x => Some (GS (acc ++ x)) | None => None end).
  rewrite Er.
  apply call_specR_fuel with (N := (N.to_nat hp + 25)%nat). intros F HF.
  destruct (C F HF) as [Et | [base [d' [m' [Eo [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 [Q7 [Q8 Q9]]]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  change (V32 (Z.of_nat (String.length (acc ++ out))) :: V32 base :: st)
    with (rev [V32 base; V32 (Z.of_nat (String.length (acc ++ out)))] ++ st) in Est.
  apply res_inj in Est. subst res. injection Ev as <-.
  cbn [fsR]. split; [exact Hr |].
  intros x X1 X2. destruct Q9 as [Ge | [Ew2 Eh]].
  - right. lia.
  - rewrite Ew in Ew2. injection Ew2 as Eb. subst.
    destruct (N.ltb_spec x (Z.to_N base + N.of_nat (String.length acc))) as [Lx|Lx].
    + apply Oa; lia.
    + right. lia.
Qed.

Theorem tabfold_instR : forall L z kc v1 v2 byref, WasmTabFoldPV.tfp_ok kc v1 v2 = true ->
  inst_okR GirWasm.alloc L (PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2)
    [WasmTabFoldPCall.tabty byref] (YL (YT [YI; YSum YI YU])) (WasmTabFoldP.f_tabfold_p z kc v2 byref).
Proof.
  intros L z kc v1 v2 byref Hch M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsRs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct (WasmTabFoldPCall.tabfold_call L z kc v1 v2 byref M k s st hp ws vs a b Hch Hpre Hk Har Hargs Hb)
    as [N C].
  apply call_specR_fuel with (N := N). intros F HF.
  destruct (C F HF) as [Et | [g' [m' [hp' [out [v [Eo [Ep [Har' [Hle' [Htl' [Hsb' Fs]]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v' Har2 Est Ev Hr.
  rewrite (arena_hp_uniq _ _ _ _ Har2 Har').
  change (V32 out :: st) with (rev [V32 out] ++ st) in Est. apply res_inj in Est. subst res.
  unfold WasmTabFoldPCall.cadd' in Ep. rewrite Ep in Ev. injection Ev as <-.
  exact (fsY_fsR _ _ _ _ _ _ _ Fs).
Qed.

Theorem tabfold_st_okR : forall L p ats rt f, WasmTabFoldPCall.tabfold_st p ats = Some (rt, f) ->
  inst_okR GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. WasmTabFoldPCall.tabfold_cases H.
  - apply (tabfold_instR L _ _ _ _ false); assumption.
  - apply (tabfold_instR L _ _ _ _ true); assumption.
Qed.

(** ** Transparency from the instances' gates *)

Lemma tr_flat_col : forall t, WasmRows.flat_col t = true -> tr_in t = true.
Proof. intros t H. destruct t; try discriminate; reflexivity. Qed.

Lemma tr_all_flat_col : forall ts, forallb WasmRows.flat_col ts = true -> forallb tr_in ts = true.
Proof.
  intros ts H. apply forallb_forall. intros t Ht. apply tr_flat_col. exact (proj1 (forallb_forall _ _) H t Ht).
Qed.

Lemma tr_inline : forall t, inline_tree t = true -> tr_in t = true.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros H; cbn [inline_tree tr_in] in *; try discriminate; try reflexivity.
  apply forallb_forall. intros x Hx.
  exact (proj1 (Forall_forall _ _) IHts x Hx (proj1 (forallb_forall _ _) H x Hx)).
Qed.

Lemma tr_flat_val : forall t, flat_val t = true -> tr_in t = true.
Proof.
  fix IH 1. intros t H. destruct t as [| | | | | ts | | | | | | ]; cbn [flat_val] in H; try discriminate; try reflexivity.
  destruct ts as [|x [|y [|z ts]]]; try discriminate.
  apply andb_true_iff in H as [Hx Hy]. cbn [tr_in forallb].
  rewrite (tr_flat_col _ Hx), (IH _ Hy). reflexivity.
Qed.

Lemma tr_cmp_col : forall t, cmp_col t = true -> tr_in t = true.
Proof.
  intros t H. destruct t; cbn [cmp_col] in H; try (apply tr_flat_col; exact H).
  cbn [tr_in]. exact (tr_flat_val _ H).
Qed.

Lemma tr_all_cmp_col : forall ts, forallb cmp_col ts = true -> forallb tr_in ts = true.
Proof.
  intros ts H. apply forallb_forall. intros t Ht. apply tr_cmp_col. exact (proj1 (forallb_forall _ _) H t Ht).
Qed.

Lemma flat_fld_col : forall ts, forallb GirWasmRFoot.flat_fld ts = forallb WasmRows.flat_col ts.
Proof. induction ts as [|t ts IH]; [reflexivity |]. cbn [forallb]. rewrite IH. destruct t; reflexivity. Qed.

Lemma transparent_YL : forall te, tr_in te = true -> transparent (YL te) = true.
Proof. intros te H. exact H. Qed.

Lemma transparent_YV_rows : forall ts, forallb WasmRows.flat_col ts = false -> forallb tr_in ts = true ->
  transparent (YV (YT ts)) = true.
Proof.
  intros ts F T. unfold transparent. cbn [GirWasmRFoot.flat_row tr_in]. rewrite flat_fld_col, F, T. reflexivity.
Qed.

(** A row merge of rows small enough for [mll_ready] that [ml_ready]
    refused has a column that is not flat. *)
Lemma ml_nonflat : forall a, ml_ready a a = false -> (0 < msize (YT a))%N -> (msize (YT a) < 2 ^ 31)%N ->
  forallb WasmRows.flat_col a = false.
Proof.
  intros a Hml P B. unfold ml_ready in Hml.
  assert (E : gty_eqb (YT a) (YT a) = true) by apply GirWasmProof.gty_eqb_refl.
  apply N.ltb_lt in P, B. rewrite E, P, B in Hml. rewrite andb_true_r, andb_true_r in Hml. exact Hml.
Qed.

(** A vector merge that [proved_inst] refused has a column that is not
    flat, when its rows are small enough for [st_inst]. *)
Lemma vv_nonflat : forall (minus : bool) (n : list ty) a,
  proved_inst (if minus then PMinusRows n else PMergeRows n) [YV (YT a); YV (YT a)] = None ->
  (0 < msize (YT a))%N -> (msize (YT a) < 2 ^ 31)%N -> forallb WasmRows.flat_col a = false.
Proof.
  intros minus n a H P B.
  destruct (forallb WasmRows.flat_col a) eqn:F; [exfalso | reflexivity].
  assert (Fr : WasmLib.flat_row a a = true).
  { unfold WasmLib.flat_row. rewrite F, andb_true_r. apply GirWasmProof.gty_eqb_refl. }
  apply N.ltb_lt in P. assert (B' : (msize (YT a) <? 2 ^ 32)%N = true) by (apply N.ltb_lt; lia).
  destruct minus; cbn [proved_inst] in H; rewrite Fr, P, B' in H; discriminate.
Qed.

Theorem gfold_st_okR : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some WasmPrims.f_strcmp ->
  WasmGroupFoldPCall.gfold_st p ats = Some (rt, f) -> inst_okR GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f Hl H.
  pose proof (WasmGroupFoldPCall.gfold_st_okF L p ats rt f Hl H) as HF.
  WasmGroupFoldPCall.gfold_cases H. apply inst_okR_of_F; [reflexivity | exact HF].
Qed.

Theorem tabeq_st_okR : forall L p ats rt f, WasmPrimTabEq.tabeq_st p ats = Some (rt, f) ->
  inst_okR GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. unfold WasmPrimTabEq.tabeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-; apply inst_okR_scalar; reflexivity.
Qed.

(** [PBin OEq] on lists against the untyped empty list ([WasmPrimListEq]): a boolean. *)
Theorem listeq_st_okR : forall L p ats rt f, WasmPrimListEq.listeq_st p ats = Some (rt, f) ->
  inst_okR GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. rewrite (WasmPrimListEq.listeq_st_rt p ats rt f H). apply inst_okR_scalar. reflexivity.
Qed.


(** [PSortRows] on rows typed below the head's schema ([WasmPrimSortW]):
    the arguments widen to the schema ([fsR_join]), where the sort of rows
    with list columns is [inst_okR] by [inst_okR_of_F]. *)
Theorem inst_okR_widen1 : forall alloc L p t t' rt f, sub t t' = true -> flat t = flat t' ->
  inst_okR alloc L p [t'] rt f -> inst_okR alloc L p [t] rt f.
Proof.
  intros alloc L p t t' rt f S Fl H M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v [-> A]].
  apply (H M k s st hp ws [v] a b Hpre Hk Har Hb).
  assert (Lw : List.length ws = List.length (flat t')) by (rewrite <- Fl; exact (GirWasmSim.rflat_length _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A))).
  cbn [fsRs]. rewrite firstn_all2, skipn_all2 by lia.
  split; [exact (GirWasmRFootSim.fsR_join _ _ _ _ _ _ _ _ _ (GirWasmProof.sub_join _ _ S) A) | reflexivity].
Qed.

Theorem sortw_instR : forall L ts n a, nth_error (pl_funcs L) 0 = Some f_strcmp -> WasmPrimSortW.sortw_ready ts a = true ->
  inst_okR GirWasm.alloc L (PSortRows n) [YL (YT a)] (YV (YT (map ty_gty ts))) (f_sortrowsL (map ty_gty ts)).
Proof.
  intros L ts n a Hl Hr. destruct (WasmPrimSortW.sortw_ready_spec ts a Hr) as [S [C [P [B _]]]].
  apply (inst_okR_widen1 _ _ _ _ (YL (YT (map ty_gty ts)))); [exact S | reflexivity |].
  apply inst_okR_of_F.
  - cbn [forallb transparent tr_in GirWasmRFoot.flat_row negb andb]. rewrite (tr_all_cmp_col _ C). reflexivity.
  - apply sortrowsL_instF; assumption.
Qed.

(** ** The libraries *)

Ltac tr_solve :=
  repeat match goal with
  | E : forallb WasmRows.flat_col ?a = true |- context [forallb tr_in ?a] => rewrite (tr_all_flat_col a E)
  | E : forallb cmp_col ?a = true |- context [forallb tr_in ?a] => rewrite (tr_all_cmp_col a E)
  | E : flat_val ?v = true |- context [tr_in ?v] => rewrite (tr_flat_val v E)
  | E : inline_tree ?v = true |- context [tr_in ?v] => rewrite (tr_inline v E)
  end;
  reflexivity.

Ltac of_F HF := apply inst_okR_of_F; [cbn [forallb transparent tr_in GirWasmRFoot.flat_row GirWasmRFoot.flat_fld negb andb]; tr_solve | exact HF].

Theorem proved_lib_okR_st : forall p ats rt f, proved_inst p ats = Some (rt, f) ->
  inst_okR GirWasm.alloc proved_lib_st p ats rt f.
Proof.
  intros p ats rt f H.
  assert (HF : inst_okF GirWasm.alloc proved_lib_st p ats rt f).
  { apply (inst_okF_funcs GirWasm.alloc proved_lib proved_lib_st); [reflexivity |].
    exact (proved_lib_okF p ats rt f H). }
  unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  repeat match goal with E : _ && _ = true |- _ => apply andb_true_iff in E as [? ?] end;
  repeat match goal with E : gty_eqb _ _ = true |- _ => apply GirWasmProof.gty_eqb_eq in E; subst end;
  repeat match goal with E : WasmLib.flat_row _ _ = true |- _ => apply flat_row_eq in E as [-> ?] end;
  repeat match goal with E : arr_list_ready _ = true |- _ => apply arr_list_ready_spec in E as [? [? [? ?]]] end;
  repeat match goal with E : (_ <? _)%N = true |- _ => apply N.ltb_lt in E end;
  first [ apply inst_okR_scalar; reflexivity
        | apply arr_id_instR
        | apply (mergev_instR _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergev_instR _ true); [reflexivity | assumption | assumption | assumption]
        | of_F HF ].
Qed.

Theorem st_inst_okR : forall p ats rt f, proved_inst p ats = None -> st_inst p ats = Some (rt, f) ->
  inst_okR GirWasm.alloc proved_lib_st p ats rt f.
Proof.
  intros p ats rt f N0 H.
  assert (HF : inst_okF GirWasm.alloc proved_lib_st p ats rt f) by exact (st_inst_okF p ats rt f H).
  unfold st_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  try exact (tabfold_st_okR _ _ _ _ _ H);
  try exact (gfold_st_okR proved_lib_st _ _ _ _ eq_refl H);
  try exact (tabeq_st_okR _ _ _ _ _ H);
  try exact (WasmLookupInst.lookup_st_okR proved_lib_st _ _ _ _ eq_refl H);
  try exact (listeq_st_okR _ _ _ _ _ H);
  injection H as <- <-;
  repeat match goal with E : ml_ready _ _ = true |- _ => apply ml_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : arr_ptr_ready _ = true |- _ => apply arr_ptr_ready_spec in E as [? [? [? ?]]] end;
  repeat match goal with E : mll_ready _ _ = true |- _ => apply mll_ready_spec in E as [-> [? [? ?]]] end;
  repeat match goal with E : sortl_ready _ = true |- _ => apply sortl_ready_spec in E as [? [? ?]] end;
  repeat match goal with E : cmp_row _ _ = true |- _ => apply cmp_row_eq in E as [-> ?] end;
  first [ apply inst_okR_scalar; reflexivity
        | apply tolist_instR
        | apply arr_ptr_instR; assumption
        | apply (nil_l_instR _ false) | apply (nil_l_instR _ true)
        | apply (nil_r_instR _ false) | apply (nil_r_instR _ true)
        | apply (nil_ll_instR _ false) | apply (nil_ll_instR _ true)
        | apply (nil_rl_instR _ false) | apply (nil_rl_instR _ true)
        | apply (mergevl_instR _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergevl_instR _ true); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_instR _ false); [reflexivity | assumption | assumption | assumption]
        | apply (mergelv_instR _ true); [reflexivity | assumption | assumption | assumption]
        | apply append_instR; assumption
        | apply sortw_instR; [reflexivity | assumption]
        | apply inst_okR_rflat_only; apply rflat_only_arr; reflexivity
        | (apply inst_okR_of_F; [| exact HF];
           cbn [forallb transparent tr_in GirWasmRFoot.flat_row GirWasmRFoot.flat_fld negb andb];
           first [ tr_solve
                 | rewrite flat_fld_col;
                   match goal with E : ml_ready ?a ?a = false |- _ =>
                     rewrite (ml_nonflat a E ltac:(assumption) ltac:(assumption)) end;
                   cbn [negb andb]; tr_solve
                 | rewrite flat_fld_col;
                   match goal with
                   | E : proved_inst (PMergeRows ?n) [YV (YT ?a); YV (YT ?a)] = None |- _ =>
                       rewrite (vv_nonflat false n a E ltac:(assumption) ltac:(assumption))
                   | E : proved_inst (PMinusRows ?n) [YV (YT ?a); YV (YT ?a)] = None |- _ =>
                       rewrite (vv_nonflat true n a E ltac:(assumption) ltac:(assumption))
                   end;
                   cbn [negb andb]; tr_solve ]) ].
Qed.

Theorem proved_lib_st_okR : lib_okR GirWasm.alloc proved_lib_st.
Proof.
  intros p ats rt f H. cbn [pl_inst proved_lib_st] in H. unfold proved_inst_st in H.
  destruct (proved_inst p ats) as [[rt' f'] |] eqn:E.
  - injection H as <- <-. exact (proved_lib_okR_st p ats rt' f' E).
  - exact (st_inst_okR p ats rt f E H).
Qed.

Timeout 300 Print Assumptions arr_ptr_instR.
Timeout 300 Print Assumptions append_instR.
Timeout 300 Print Assumptions tabfold_instR.
Timeout 300 Print Assumptions gfold_st_okR.
Timeout 300 Print Assumptions tabeq_st_okR.
Timeout 300 Print Assumptions listeq_st_okR.
Timeout 300 Print Assumptions sortw_instR.
Timeout 300 Print Assumptions proved_lib_st_okR.
