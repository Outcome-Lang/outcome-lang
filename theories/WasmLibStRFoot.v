(** * [lib_okR] for the instances that hand back an argument, and the
    copying merges (#257 item c)

    The identity-like instances ([f_arr_id], [f_tolist], [f_nil_*]) as
    their [fsY] proofs, with [fsR]. The merges of vectors of flat rows
    ([f_mergev], [f_mergevl], [f_mergelv]): their run lemmas take any
    origin predicate for the source rows; with [relt] (for flat rows
    [rrow]: the row anywhere, its payloads outside) the result's rows are
    byte copies whose payloads are the sources' ([rrow_copy]), and the
    result's rows are themselves exempt, so the result is [fsR]
    ([copied_array_fsR]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmSim GirWasmFoot
  GirWasmFootCons GirWasmLibFoot GirWasmRFoot GirWasmRFootCons GirWasmRLibFoot WasmLibRFoot
  WasmPrims WasmBridge WasmSortCall WasmRows WasmMerge WasmMergeV WasmRowOrigin WasmRowFoot WasmMergeOrigin
  WasmLib WasmLibFoot WasmPrimToList WasmPrimNil WasmPrimMergeL.
Import ListNotations.
Local Open Scope N_scope.

(** ** Instances that hand back an argument *)

Theorem arr_id_instR : forall L te, inst_okR GirWasm.alloc L PArr [YV te] (YA te) f_arr_id.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (rflat_YV _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> [-> _]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_arr_id in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
  apply (call_specR_same s st hp); [exact Har |]. exact A1.
Qed.

Theorem tolist_instR : forall L te, inst_okR GirWasm.alloc L PToList [YA te] (YV te) f_tolist.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  assert (T : exists p c l, ws = [V32 p; V32 c] /\ prim_sem PToList [v1] = Some (GL l) /\
    fsR a b (mem_bytes (s_mem s)) hp (YV te) [V32 p; V32 c] (GL l)).
  { destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v1; cbn [fsR] in A1; try contradiction;
      exists p, c, l; (split; [reflexivity | split; [reflexivity | exact A1]]). }
  destruct T as [p [c [l [-> [Ep R]]]]]. rewrite Ep.
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite (tolist_step M k s p c st F HF Hk).
  apply (call_specR_same s st hp); [exact Har | exact R].
Qed.

Lemma fsR_nil_L : forall a b m lim t, fsR a b m lim (YL t) [V32 0%Z] (GL []).
Proof. intros a b m lim t. cbn [fsR cells cellsO]. split; [split; [lia | reflexivity] | exact I]. Qed.

Theorem nil_l_instR : forall L minus n t,
  inst_okR GirWasm.alloc L (mv_prim minus n) [YL YBot; YV t] (YV t) (f_nil_l minus).
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsR_nil _ _ _ _ _ _ A1) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A2)) as [p [c [l [-> ->]]]].
  rewrite nil_l_sem.
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite (nil_l_step M k s p c st F minus HF Hk).
  apply (call_specR_same s st hp); [exact Har |].
  destruct minus; [apply fsR_empty_V | exact A2].
Qed.

Theorem nil_r_instR : forall L minus n t,
  inst_okR GirWasm.alloc L (mv_prim minus n) [YV t; YL YBot] (YV t) f_nil_r.
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsR_nil _ _ _ _ _ _ A2) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> ->]]]].
  rewrite nil_r_sem.
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite (nil_r_step M k s p c st F HF Hk).
  apply (call_specR_same s st hp); [exact Har | exact A1].
Qed.

Theorem nil_rl_instR : forall L minus n t,
  inst_okR GirWasm.alloc L (mv_prim minus n) [YL t; YL YBot] (YL t) f_nil_rl.
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsR_nil _ _ _ _ _ _ A2) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A1)) as [p [l [-> ->]]].
  rewrite nil_r_sem.
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite (nil_rl_step M k s p st F HF Hk).
  apply (call_specR_same s st hp); [exact Har | exact A1].
Qed.

Theorem nil_ll_instR : forall L minus n t,
  inst_okR GirWasm.alloc L (mv_prim minus n) [YL YBot; YL t] (YL t) (f_nil_ll minus).
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsR_nil _ _ _ _ _ _ A1) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A2)) as [p [l [-> ->]]].
  rewrite nil_l_sem.
  apply call_specR_fuel with (N := 1%nat). intros F HF. rewrite (nil_ll_step M k s p st F minus HF Hk).
  apply (call_specR_same s st hp); [exact Har |].
  destruct minus; [apply fsR_nil_L | exact A2].
Qed.

(** ** Copies of exempt rows *)

Section RowCopy.
  Variables (a b : N) (m0 m1 : N -> byte) (hp lim : N).
  Hypothesis Same : same_below hp m0 m1.
  Hypothesis Bound : hp <= lim.

  Lemma rrow_copy_fields : forall ts off src dst l, forallb WasmRows.flat_col ts = true ->
    flds (fun t q v => rmem m0 hp t q v /\ sfld a b m0 t q v) ts src off l ->
    (forall j, off <= j < fend ts off -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
    dst + fend ts off <= lim ->
    flds (fun t q v => rmem m1 lim t q v /\ sfld a b m1 t q v) ts dst off l.
  Proof.
    induction ts as [|t ts IH]; intros off src dst l Fl R Copy B; destruct l as [|v l]; cbn [flds] in *;
      try contradiction; try exact I.
    cbn [forallb] in Fl. apply andb_true_iff in Fl as [Ft Fl].
    destruct R as [[Rv Sv] Rl]. cbn [fend fold_left] in Copy, B.
    fold (fend ts (up (galign t) off + msize t)) in Copy, B.
    pose proof (fend_ge ts (up (galign t) off + msize t)) as End.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    assert (C' : forall j, j < msize t -> src + up (galign t) off + j < hp ->
      m1 (dst + up (galign t) off + j) = m0 (src + up (galign t) off + j)).
    { intros j Hj Hh. rewrite <- !N.add_assoc. apply Copy; lia. }
    split; [split |].
    - exact (field_reloc m0 m1 hp lim Same Bound t _ _ v Ft Rv C' ltac:(lia)).
    - destruct t; destruct v; cbn [sfld rmem] in *; try exact I.
      destruct Rv as [Ib _]. unfold inb in Ib.
      assert (E : ldN m1 (dst + up (galign YS) off) = ldN m0 (src + up (galign YS) off)).
      { unfold ldN. f_equal. apply ld_shift. intros j Hj. apply C'; cbn [msize] in *; lia. }
      rewrite E. exact Sv.
    - apply (IH _ src dst l Fl Rl); [| exact B]. intros j Hj Hh. apply Copy; lia.
  Qed.

  Lemma rrow_copy : forall ts src dst v, forallb WasmRows.flat_col ts = true ->
    rrow a b m0 hp (YT ts) src v ->
    (forall j, j < msize (YT ts) -> src + j < hp -> m1 (dst + j) = m0 (src + j)) ->
    dst + msize (YT ts) <= lim -> rrow a b m1 lim (YT ts) dst v.
  Proof.
    intros ts src dst v Fl R Copy B. destruct v; cbn [rrow] in *; try contradiction.
    pose proof (msize_YT_fend ts) as Sz.
    apply (rrow_copy_fields ts 0 src dst l Fl R); [| lia]. intros j Hj Hh. apply Copy; lia.
  Qed.
End RowCopy.

Lemma flat_col_flat_row : forall ts, forallb WasmRows.flat_col ts = true -> GirWasmRFoot.flat_row (YT ts) = true.
Proof.
  intros ts H. cbn [GirWasmRFoot.flat_row]. induction ts as [|t ts IH]; [reflexivity |]. cbn [forallb] in *.
  apply andb_true_iff in H as [H1 H2]. rewrite (IH H2), andb_true_r. destruct t; try discriminate; reflexivity.
Qed.

(** A fresh vector of byte copies of exempt rows. *)
Lemma copied_array_fsR : forall a b m0 m1 hp hp' ts p c l, forallb WasmRows.flat_col ts = true ->
  b <= hp -> hp <= Z.to_N p -> hp <= hp' -> same_below hp m0 m1 ->
  rflat m1 hp' (YV (YT ts)) [V32 p; V32 c] (GL l) ->
  elems (RowOrigin.good (origin := relt a b m0 hp (YT ts) (rR a b m0 hp (YT ts))) (YT ts) m0 hp m1)
    (msize (YT ts)) (Z.to_N p) l ->
  fsR a b m1 hp' (YV (YT ts)) [V32 p; V32 c] (GL l).
Proof.
  intros a b m0 m1 hp hp' ts p c l Fl Hb Hp Hh Sb [Pa [Pc [Hc [Ib E]]]] Rc.
  split; [exact Pa |]. split; [exact Pc |]. split; [exact Hc |]. split; [exact Ib |].
  apply WasmMergeV.elems_intro. intros j v En.
  assert (Hj : (j < List.length l)%nat) by (apply nth_error_Some; congruence).
  destruct (WasmMergeV.elems_nth' _ _ _ _ _ _ Rc En) as [src [R [O B]]].
  unfold relt in O |- *. rewrite (flat_col_flat_row _ Fl) in O |- *.
  apply (rrow_copy a b m0 m1 hp hp' Sb Hh ts src _ v Fl O B).
  unfold inb in Ib. nia.
Qed.

Timeout 300 Print Assumptions copied_array_fsR.

(** ** The copying merges *)

Theorem mergev_instR : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  forallb WasmRows.flat_col ts = true -> (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 32)%N ->
  inst_okR GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergev minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A B]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A)) as [pa [ca [a [-> [-> Ra]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ B)) as [pb [cb [b [-> [-> Rb]]]]].
  pose proof (fsR_rflat _ _ _ _ _ _ _ A) as Ar.
  pose proof (fsR_rflat _ _ _ _ _ _ _ B) as Br.
  pose proof (proj2 (proj2 (proj2 (proj2 A)))) as Ea.
  pose proof (proj2 (proj2 (proj2 (proj2 B)))) as Eb.
  assert (Ep : prim_sem (mv_prim minus n) [GL a; GL b] = Some (GL (gm minus a b)))
    by (destruct minus; reflexivity).
  rewrite Ep.
  apply call_specR_fuel with (N := (List.length a + List.length b + N.to_nat hp + 6)%nat). intros F HF.
  destruct (MergeOrigin.mergev_run_origin
    (origin := relt a0 b0 (mem_bytes (s_mem s)) hp (YT ts) (rR a0 b0 (mem_bytes (s_mem s)) hp (YT ts)))
    M minus ts k s st hp pa ca a pb cb b Hstr H0 Hk Hts Hsz Hszb Har Ar Br Ea Eb F HF)
    as [Et | [m' [hp' [cnt [Eo [Har' [Hh [Sb [Rf Rc]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 (Z.of_N hp); V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Har') as Eh. subst hp2.
  apply (copied_array_fsR a0 b0 (mem_bytes (s_mem s)) (mem_bytes m') hp hp' ts (Z.of_N hp) cnt _);
    try assumption; try (rewrite N2Z.id; lia).
  rewrite N2Z.id. eapply GirWasmProof.elems_mono; [| exact Rc].
  intros dst x [src [[R O] C]]. exists src. split; [exact R |]. split; assumption.
Qed.

Theorem mergevl_instR : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb WasmRows.flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okR GirWasm.alloc L (mv_prim minus n) [YV (YT ts); YL (YT ts)] (YV (YT ts)) (f_mergevl minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A1)) as [pa [ca [a [-> [-> [Pa Aa]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A2)) as [pl [l [-> [-> [Hpl Hc]]]]].
  pose proof (proj2 (proj1 A2)) as HcR.
  pose proof (proj2 (proj2 (proj2 (proj2 A1)))) as EaR.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Aa as [[Ca _] _]. subst ca.
  cbn [rev List.app].
  assert (HcO : cells (relt a0 b0 (mem_bytes m) hp (YT ts) (rR a0 b0 (mem_bytes m) hp (YT ts))) (mem_bytes m) hp (Z.to_N pl) l)
    by (eapply cells_mono; [apply mono_refl | intros q x Hx; exact (relt_of_rR _ _ _ _ _ _ _ Hx) | exact HcR]).
  apply call_specR_fuel with (N := ml_fuel a l). intros F HF.
  destruct (vl_run (origin := relt a0 b0 (mem_bytes m) hp (YT ts) (rR a0 b0 (mem_bytes m) hp (YT ts)))
              M ts minus Hstr H0 Hts Hsz Hszb k locs g' m hp pa a pl l st F Hk Har Pa Aa EaR Hpl Hc
              HcO HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsR a0 b0 (mem_bytes m) (mem_bytes m') hp hp' ts p cnt _ Hts Hb Hp Hh Sb Rf Rc).
Qed.

Theorem mergelv_instR : forall L minus ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb WasmRows.flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_okR GirWasm.alloc L (mv_prim minus n) [YL (YT ts); YV (YT ts)] (YV (YT ts)) (f_mergelv minus ts).
Proof.
  intros L minus ts n Hl Hts Hsz Hszb M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (fsRs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YL _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A1)) as [pl [l [-> [-> [Hpl Hc]]]]].
  destruct (rflat_YV' _ _ _ _ _ (fsR_rflat _ _ _ _ _ _ _ A2)) as [pb [cb [b [-> [-> [Pb Ab]]]]]].
  pose proof (proj2 (proj1 A1)) as HcR.
  pose proof (proj2 (proj2 (proj2 (proj2 A2)))) as EbR.
  rewrite ml_sem.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  pose proof Ab as [[Cb _] _]. subst cb.
  cbn [rev List.app].
  assert (HcO : cells (relt a0 b0 (mem_bytes m) hp (YT ts) (rR a0 b0 (mem_bytes m) hp (YT ts))) (mem_bytes m) hp (Z.to_N pl) l)
    by (eapply cells_mono; [apply mono_refl | intros q x Hx; exact (relt_of_rR _ _ _ _ _ _ _ Hx) | exact HcR]).
  apply call_specR_fuel with (N := ml_fuel l b). intros F HF.
  destruct (lv_run (origin := relt a0 b0 (mem_bytes m) hp (YT ts) (rR a0 b0 (mem_bytes m) hp (YT ts)))
              M ts minus Hstr H0 Hts Hsz Hszb k locs g' m hp pl l pb b st F Hk Har Hpl Hc
              HcO Pb Ab EbR HF)
    as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb [Rf [Hp Rc]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specR s_globals s_mem]. intros hp2 res v Har2 Est Ev Hr.
  assert (Er : res = [V32 p; V32 cnt]).
  { apply (res_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. injection Ev as <-.
  pose proof (arena_hp_uniq _ _ _ _ Har2 Ar) as Eh. subst hp2.
  exact (copied_array_fsR a0 b0 (mem_bytes m) (mem_bytes m') hp hp' ts p cnt _ Hts Hb Hp Hh Sb Rf Rc).
Qed.

Timeout 300 Print Assumptions arr_id_instR.
Timeout 300 Print Assumptions tolist_instR.
Timeout 300 Print Assumptions nil_l_instR.
Timeout 300 Print Assumptions nil_ll_instR.
Timeout 300 Print Assumptions mergev_instR.
Timeout 300 Print Assumptions mergevl_instR.
Timeout 300 Print Assumptions mergelv_instR.
