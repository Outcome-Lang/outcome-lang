(** * WasmTabFoldPCall: [WasmTabFoldP.f_tabfold_p] meets [GirWasm.inst_ok] and
    [GirWasmLibFoot.inst_okF] for [PGroupFoldT]

    The slots' setup ([setup_run]: one allocation, zeroed), then the
    function body ([body_run]: the order check, the density test, the
    scan, the emit; a trap where the keys are not dense), then the call
    for a table view or a carried table ([tabfold_call]) and the two
    library obligations ([tabfold_inst], [tabfold_instF]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmFoot GirWasmFootCons GirWasmLibFoot WasmBridge.
From OC Require Import WasmTabFold WasmTabFoldDense WasmTabFoldPV WasmTabFoldP WasmTabFoldPCheck WasmTabFoldPScan WasmTabFoldPEmit.
From OC Require GirWasmAlloc WasmAppendPCall WasmRows.
Import ListNotations.

Local Open Scope Z_scope.

Lemma ld_zero4 : forall f a, (forall i, (a <= i < a + 4)%N -> f i = x00) -> ld f a 4 = 0.
Proof.
  intros f a H. rewrite (ld_ext f (fun _ => x00) a 4) by (intros i Hi; apply H; cbn in Hi; lia). reflexivity.
Qed.

Lemma setup_run : forall M F g m hp ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj mn mx vend vprev,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> arena g m hp ->
  in_range mn = true -> in_range mx = true -> mn <= mx -> mx - mn < 2 ^ 27 -> (1 <= F)%nat ->
  let o := seq (step M (exec F M)) tfd_setup
    (mk_state (TL ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj (wrap I64 mn) (wrap I64 mx) vend vprev) g m) [] in
  o = OTrap \/
  exists g1 m1, o = ONormal (mk_state (TL ptr n vi (mx - mn + 1) (Z.of_N hp) 0 vr vk vh vs vx vout vmem vj
                                          (wrap I64 mn) (wrap I64 mx) vend vprev) g1 m1) [] /\
    arena g1 m1 (hp + Z.to_N (16 * (mx - mn + 1))) /\ tl g1 = tl g /\
    (forall x, (x < hp)%N -> mem_bytes m1 x = mem_bytes m x) /\
    (forall j, (j < Z.to_nat (mx - mn + 1))%nat -> ld (mem_bytes m1) (Z.to_N (Z.of_N hp + Z.of_nat j * 16) + 8) 4 = 0).
Proof.
  intros M F g m hp ptr n vi vcap vT vm vr vk vh vs vx vout vmem vj mn mx vend vprev Halloc Har Hmn Hmx Hle Hsp HF o.
  pose proof (in_range_b _ Hmn). pose proof (in_range_b _ Hmx).
  pose proof Har as [g' [Eg [Hle0 [H8 [H32 Hpg]]]]].
  unfold o, tfd_setup. remember (ICall 0) as CALL eqn:HC.
  tf_red. subst CALL.
  match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 ?W]] =>
    pose proof (GirWasmAlloc.alloc_spec M F s1 W [] hp Halloc ltac:(exact Har) ltac:(lia)) as AS;
    pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] Halloc ltac:(lia)) as AF;
    destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s' st' | | | |] eqn:EA end;
    try contradiction; [| left; reflexivity].
  destruct AS as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
  destruct s' as [l' gl' m1]. cbn [s_locals s_globals s_mem] in *. subst st' l'.
  pose proof Har' as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
  tf_red.
  replace (in_bounds m1 (Z.to_N (Z.of_N hp)) (Z.to_N ((mx - mn + 1) * 16))) with true
    by (symmetry; unfold in_bounds; apply N.leb_le; lia).
  tf_red. right. do 2 eexists. split; [tf_fin |].
  split; [| split; [exact Htl | split]].
  - exists g2. split; [rewrite Eg2; do 3 f_equal; lia |]. unfold mem_size in *. cbn [mem_pages]. repeat split; lia.
  - intros x Hx. cbn [mem_bytes]. unfold fill_bytes.
    destruct (N.leb_spec (Z.to_N (Z.of_N hp)) x); [lia |]. cbn [andb]. apply Hsame. lia.
  - intros j Hj. cbn [mem_bytes]. apply ld_zero4. intros i Hi. unfold fill_bytes.
    destruct (N.leb_spec (Z.to_N (Z.of_N hp)) i); destruct (N.ltb_spec i (Z.to_N (Z.of_N hp) + Z.to_N ((mx - mn + 1) * 16)));
      cbn [andb]; try lia. reflexivity.
Qed.

Lemma arena_pages : forall g m m' h, arena g m h -> mem_pages m' = mem_pages m -> arena g m' h.
Proof. intros g m m' h [g' [E [H1 [H2 [H3 H4]]]]] P. exists g'. unfold mem_size in *. rewrite P. repeat split; assumption. Qed.

(** The function body from its parameters (the rows' address and count). *)
Lemma body_run : forall M F z kc v1 v2 R ptr g m hp a b,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> tfp_ok kc v1 v2 = true ->
  arena g m hp -> rows_at (mem_bytes m) ptr R -> Forall rok R -> 0 <= ptr ->
  ptr + 24 * Z.of_nat (length R) <= Z.of_N hp -> (b <= hp)%N -> (4 * length R + 20 <= F)%nat ->
  let o := seq (step M (exec F M)) (tfp_body z kc v2)
    (mk_state (TL ptr (Z.of_nat (length R)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) g m) [] in
  o = OTrap \/
  exists L g' m' out hp' lo cap, o = ONormal (mk_state L g' m') [V32 out] /\
    arena g' m' hp' /\ (hp <= hp')%N /\ tl g' = tl g /\ same_below hp (mem_bytes m) (mem_bytes m') /\
    Sorted rlt R /\ (forall r, In r R -> lo <= key kc r < lo + Z.of_nat cap) /\
    cellsok a b (mem_bytes m') hp' out (map (sres kc v2 z R) (keys kc lo cap R)).
Proof.
  intros M F z kc v1 v2 R ptr g m hp a b Halloc Hch Har HR Hok Hp Hrows Hb HF o.
  assert (Hkc : (kc < 3)%nat) by (unfold tfp_ok in Hch; destruct kc as [|[|[|]]]; try lia; destruct v1 as [|[|]]; discriminate).
  assert (Hv2 : (v2 < 3)%nat) by (unfold tfp_ok in Hch; destruct kc as [|[|[|]]]; destruct v1 as [|[|]]; destruct v2 as [|[|[|]]]; try lia; discriminate).
  pose proof Har as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  unfold o, tfp_body. rewrite seq_app.
  remember (tfd_setup ++ tfd_scan z kc v2 ++ tfd_emit) as THEN eqn:HTHEN.
  destruct (Nat.eq_dec (length R) 0) as [E0|Ne0].
  - apply length_zero_iff_nil in E0. subst R. cbn [length Z.of_nat] in *.
    rewrite tfd_check_eq. unfold tfd_cond. tf_red. right.
    exists (TL ptr 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0), g, m, 0, hp, 0, 0%nat.
    split; [tf_fin |]. split; [exact Har |]. split; [lia |]. split; [reflexivity |]. split; [intros x _; reflexivity |].
    split; [constructor |]. split; [intros r [] |].
    split; [lia |]. split; reflexivity.
  - assert (Hne : R <> []) by (intros E; subst R; contradiction).
    assert (Hsz : ptr + 24 * Z.of_nat (length R) <= Z.of_N (mem_size m)) by lia.
    destruct (chk_run M kc R ptr m g Hkc HR Hok Hp Hsz ltac:(lia) F 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 Hne ltac:(lia))
      as [Et | [Hs [vk' [vx' [vj' [vp' [mn [mx [Rmn [Rmx [Hk Eo]]]]]]]]]]].
    { rewrite Et. left. reflexivity. }
    rewrite Eo. cbv iota beta. rewrite seq_app.
    destruct R as [|r0 R'] eqn:ER; [contradiction |]. rewrite <- ER in *.
    assert (Hmm : mn <= mx) by (pose proof (Hk r0 ltac:(rewrite ER; left; reflexivity)); lia).
    rewrite (cond_run M (exec F M) ptr (Z.of_nat (length R)) 0 0 0 0 (ptr + 24 * Z.of_nat (length R)) vk' 0 0 vx' 0 0 vj'
               mn mx (ptr + 24 * Z.of_nat (length R)) vp' g m [] ltac:(lia) Rmn Rmx Hmm).
    destruct ((Z.of_nat (length R) <? 16777216) && (mx - mn <? Z.of_nat (length R) * 4 + 16)) eqn:C.
    2: { tf_red. left. reflexivity. }
    apply andb_true_iff in C as [C1 C2]. apply Z.ltb_lt in C1, C2.
    pose proof (in_range_b _ Rmn). pose proof (in_range_b _ Rmx).
    subst THEN. tf_red. rewrite !seq_app.
    destruct (setup_run M F g m hp ptr (Z.of_nat (length R)) 0 0 0 0 (ptr + 24 * Z.of_nat (length R)) vk' 0 0 vx' 0 0 vj'
                mn mx (ptr + 24 * Z.of_nat (length R)) vp' Halloc Har Rmn Rmx Hmm ltac:(lia) ltac:(lia))
      as [Et | [g1 [m1 [Eo1 [Har1 [Htl1 [Hsb1 Hz1]]]]]]].
    { rewrite Et. left. reflexivity. }
    rewrite Eo1. cbv iota beta.
    set (cap := Z.to_nat (mx - mn + 1)) in *.
    assert (Ecap : mx - mn + 1 = Z.of_nat cap) by (unfold cap; lia).
    rewrite Ecap in Har1 |- *.
    pose proof Har1 as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
    assert (HR1 : rows_at (mem_bytes m1) ptr R).
    { intros i r E j Hj. rewrite <- (HR i r E j Hj). apply ld_ext. intros x Hx. apply Hsb1. pose proof (nth_lt R i r E). lia. }
    assert (Hkeys : forall r, In r R -> mn <= key kc r < mn + Z.of_nat cap) by (intros r Hr; pose proof (Hk r Hr); lia).
    destruct (scan_run M kc v2 z R ptr mn (Z.of_N hp) cap g1 m1 Hkc Hv2 HR1 Hok Hp ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Rmn Hkeys F 0 (ptr + 24 * Z.of_nat (length R)) vk' 0 0 vx' 0 0 vj' (wrap I64 mx) vp'
                ltac:(intros j Hj; apply Hz1; exact Hj) ltac:(lia))
      as [vh2 [vs2 [vx2 [mf [E2 [Pg2 [Sb2 Sl2]]]]]]].
    rewrite seq_app, E2. cbv iota beta.
    pose proof (keys_len_le kc mn cap R Hkeys) as KL.
    assert (Har2 : arena g1 mf (Z.to_N (Z.of_N hp + 16 * Z.of_nat cap))).
    { apply (arena_pages g1 m1); [| exact Pg2]. replace (Z.to_N (Z.of_N hp + 16 * Z.of_nat cap)) with (hp + Z.to_N (16 * Z.of_nat cap))%N by lia.
      exact Har1. }
    destruct (emit_run M F kc v2 z R mn (Z.of_N hp) cap g1 mf (Z.of_N hp + 16 * Z.of_nat cap) a b ptr (Z.of_nat (length R)) 0 ptr vk' vh2
                vs2 vx2 0 0 vj' (wrap I64 mx) (ptr + 24 * Z.of_nat (length R)) vp' Halloc Har2 Hok Hkc Rmn ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(intros j Hj; exact (Sl2 j Hj)) ltac:(lia))
      as [Et | [L3 [g3 [m3 [out [E3 [Har3 [Htl3 [Sb3 Cs3]]]]]]]]].
    { rewrite Et. left. reflexivity. }
    rewrite E3. tf_red. right.
    exists L3, g3, m3, out, (Z.to_N (Z.of_N hp + 16 * Z.of_nat cap + 40 * Z.of_nat (length (keys kc mn cap R)))), mn, cap.
    split; [reflexivity |]. split; [exact Har3 |]. split; [lia |]. split; [congruence |].
    split; [| split; [exact Hs | split; [exact Hkeys | exact Cs3]]].
    intros x Hx. rewrite Sb3 by lia. rewrite Sb2 by lia. apply Hsb1. exact Hx.
Qed.


(** ** The arguments *)

Lemma rmem_row3 : forall m lim a x, rmem m lim (YT [YI; YI; YI]) a x ->
  exists r, x = row3 r /\ rok r /\ forall j, (j < 3)%nat ->
    ld m (a + N.of_nat (8 * j)) 8 = wrap I64 (fld r j) /\ inb lim (a + N.of_nat (8 * j)) 8.
Proof.
  intros m lim a x H.
  destruct x as [| | | | l | | | | | |]; cbn [rmem] in H; try contradiction.
  destruct l as [|x0 [|x1 [|x2 [|x3 l]]]]; cbn [flds] in H; try tauto.
  destruct H as [H0 [H1 [H2 H3]]].
  destruct x0; cbn [rmem] in H0; try contradiction. destruct x1; cbn [rmem] in H1; try contradiction.
  destruct x2; cbn [rmem] in H2; try contradiction.
  exists (n, n0, n1). unfold row3, rok, f0, f1, f2. cbn [fst snd]. split; [reflexivity |].
  destruct H0 as [R0 [I0 L0]]. destruct H1 as [R1 [I1 L1]]. destruct H2 as [R2 [I2 L2]].
  split; [repeat split; assumption |].
  intros [|[|[|j]]] Hj; cbn [fld f0 f1 f2 fst snd]; try lia.
  - exact (conj L0 I0).
  - exact (conj L1 I1).
  - exact (conj L2 I2).
Qed.

Lemma elems_rows : forall m lim l p, elems (rmem m lim (YT [YI; YI; YI])) 24 p l ->
  exists R, l = map row3 R /\ Forall rok R /\ rows_at m (Z.of_N p) R.
Proof.
  intros m lim. induction l as [|x l IH]; intros p H.
  - exists []. split; [reflexivity |]. split; [constructor |]. intros i r E. destruct i; discriminate.
  - destruct H as [Hx Hl]. destruct (rmem_row3 m lim p x Hx) as [r [-> [Rr Lr]]].
    destruct (IH (p + 24)%N Hl) as [R [-> [Ok Ra]]].
    exists (r :: R). split; [reflexivity |]. split; [constructor; assumption |].
    intros [|i] r' E j Hj; cbn [nth_error] in E.
    + injection E as <-. rewrite <- (proj1 (Lr j Hj)). f_equal. lia.
    + rewrite <- (Ra i r' E j Hj). f_equal. lia.
Qed.

Lemma cellsok_fsY : forall a b m lim out l, cellsok a b m lim out l -> fsY a b m lim (YL (YT [YI; YSum YI YU])) [V32 out] (GL l).
Proof. intros a b m lim out l [H1 [H2 H3]]. cbn [fsY]. split; [split |]; assumption. Qed.

(** ** The call *)

Definition tabty (byref : bool) : gty := if byref then YRef (YT [YI; YI; YI]) else YA (YT [YI; YI; YI]).

Definition cadd' : ctree := CBin OAdd (CVar 1) (CSnd (CVar 0)).

Theorem tabfold_call : forall L z kc v1 v2 byref M k s st hp ws vs a b,
  tfp_ok kc v1 v2 = true -> lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some (f_tabfold_p z kc v2 byref) ->
  arena (s_globals s) (s_mem s) hp -> rflats (mem_bytes (s_mem s)) hp [tabty byref] ws vs -> (b <= hp)%N ->
  exists N, forall F, (N <= F)%nat ->
    step M (exec F M) (ICall k) s (rev ws ++ st) = OTrap \/
    exists g' m' hp' out v, step M (exec F M) (ICall k) s (rev ws ++ st) = ONormal (mk_state (s_locals s) g' m') (V32 out :: st) /\
      prim_sem (PGroupFoldT cadd' (VInt z) 3 kc v1 v2) vs = Some v /\
      arena g' m' hp' /\ (hp <= hp')%N /\ tl g' = tl (s_globals s) /\ same_below hp (mem_bytes (s_mem s)) (mem_bytes m') /\
      fsY a b (mem_bytes m') hp' (YL (YT [YI; YSum YI YU])) [V32 out] v.
Proof.
  intros L z kc v1 v2 byref M k s st hp ws vs a b Hch Hpre Hk Har Hargs Hb.
  pose proof (WasmBridge.lib_prefix_alloc L M Hpre) as Halloc.
  destruct (rflats1 _ _ _ _ _ Hargs) as [tg [-> Hr]].
  pose proof Har as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  destruct s as [ls gs m]. cbn [s_locals s_globals s_mem] in *.
  assert (Hsem : forall tg' R lo cap, tab_rows tg' = Some (map row3 R) -> Z.of_nat (length R) < 2 ^ 32 -> Sorted rlt R ->
            (forall r, In r R -> lo <= key kc r < lo + Z.of_nat cap) ->
            prim_sem (PGroupFoldT cadd' (VInt z) 3 kc v1 v2) [tg'] = Some (GL (map (sres kc v2 z R) (keys kc lo cap R)))).
  { intros tg' R lo cap T Hn S K. unfold cadd'. apply (tfp_sem kc v1 v2 z Hch tg' R lo cap T); [| exact S | exact K].
    unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. }
  destruct byref; cbn [tabty rflat] in Hr.
  - (* a carried table: its header *)
    destruct ws as [|[p|p] [|]]; destruct tg; try contradiction.
    destruct Hr as [Hp Hh]. cbn [hdr] in Hh. change (msize (YT [YI; YI; YI])) with 24%N in Hh.
    destruct Hh as [Eh [Ih [Hcap [Icap [[Ec Ec32] [Il El]]]]]].
    destruct (elems_rows _ _ _ _ El) as [R [-> [Hok HR]]]. rewrite length_map in *.
    set (ptr := ld (mem_bytes m) (Z.to_N p) 4) in *.
    assert (Pz : Z.of_N (ldN (mem_bytes m) (Z.to_N p)) = ptr) by (unfold ldN, ptr; rewrite Z2N.id; [reflexivity | apply WasmRows.ld_nonneg]).
    rewrite Pz in HR. unfold ldN in Il. fold ptr in Il.
    assert (Lp : ld (mem_bytes m) (Z.to_N p + 0) 4 = ptr) by (rewrite N.add_0_r; reflexivity).
    unfold inb in Ih, Il.
    assert (P0 : 0 <= ptr) by apply WasmRows.ld_nonneg.
    exists (4 * length R + 22)%nat. intros F HF.
    rewrite (WasmAppendPCall.call_enter M F k _ _ [V32 p] st Hk eq_refl eq_refl).
    destruct F as [|F']; [lia |]. rewrite exec_S. cbn [fn_body f_tabfold_p s_globals s_mem]. rewrite seq_app.
    match goal with |- context [mk_state (?A ++ ?B) gs m] =>
      replace (A ++ B) with (TL p 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) by reflexivity end.
    unfold tfp_pro. tf_red.
    match goal with |- context [seq (step M (exec F' M)) (tfp_body z kc v2) (mk_state ?Lc gs m) []] =>
      replace Lc with (TL ptr (Z.of_nat (length R)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) by reflexivity end.
    destruct (body_run M F' z kc v1 v2 R ptr gs m hp a b Halloc Hch Har HR Hok P0 ltac:(lia) Hb ltac:(lia))
      as [Et | [L' [g' [m' [out [hp' [lo [cap [Eo [Har' [Hle' [Htl' [Hsb' [Hs' [Hk' Cs']]]]]]]]]]]]]]].
    + cbv zeta in Et. rewrite Et. left. reflexivity.
    + cbv zeta in Eo. rewrite Eo. right. cbn [call_out length Nat.eqb List.app s_locals s_globals s_mem].
      exists g', m', hp', out, (GL (map (sres kc v2 z R) (keys kc lo cap R))).
      split; [reflexivity |]. split; [apply Hsem; [reflexivity | lia | exact Hs' | exact Hk'] |].
      split; [exact Har' |]. split; [exact Hle' |]. split; [exact Htl' |]. split; [exact Hsb' |].
      apply cellsok_fsY. exact Cs'.
  - (* a table view: (rows, count) *)
    destruct ws as [|[p|p] [|[c|c] [|]]]; try (destruct tg; contradiction).
    assert (Hr' : (0 <= p < 2 ^ 32) /\ (0 <= c < 2 ^ 32) /\
                  exists l, tab_rows tg = Some l /\ arr (rmem (mem_bytes m) hp (YT [YI; YI; YI])) 24 hp (Z.to_N p) c l).
    { destruct tg; try contradiction;
        (destruct Hr as [H1 [H2 H3]]; split; [exact H1 | split; [exact H2 | eexists; split; [reflexivity | exact H3]]]). }
    clear Hr. destruct Hr' as [Hp [Hc [l [Tl [[Ec Ec32] [Il El]]]]]].
    destruct (elems_rows _ _ _ _ El) as [R [-> [Hok HR]]]. rewrite length_map in *.
    rewrite Z2N.id in HR by lia. unfold inb in Il.
    exists (4 * length R + 22)%nat. intros F HF.
    rewrite (WasmAppendPCall.call_enter M F k _ _ [V32 p; V32 c] st Hk eq_refl eq_refl).
    destruct F as [|F']; [lia |]. rewrite exec_S. cbn [fn_body f_tabfold_p s_globals s_mem].
    match goal with |- context [mk_state (?A ++ ?B) gs m] =>
      replace (A ++ B) with (TL p c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) by reflexivity end.
    subst c.
    destruct (body_run M F' z kc v1 v2 R p gs m hp a b Halloc Hch Har HR Hok ltac:(lia) ltac:(lia) Hb ltac:(lia))
      as [Et | [L' [g' [m' [out [hp' [lo [cap [Eo [Har' [Hle' [Htl' [Hsb' [Hs' [Hk' Cs']]]]]]]]]]]]]]].
    + cbv zeta in Et. rewrite Et. left. reflexivity.
    + cbv zeta in Eo. rewrite Eo. right. cbn [call_out length Nat.eqb List.app s_locals s_globals s_mem].
      exists g', m', hp', out, (GL (map (sres kc v2 z R) (keys kc lo cap R))).
      split; [reflexivity |]. split; [apply Hsem; [exact Tl | lia | exact Hs' | exact Hk'] |].
      split; [exact Har' |]. split; [exact Hle' |]. split; [exact Htl' |]. split; [exact Hsb' |].
      apply cellsok_fsY. exact Cs'.
Qed.

Theorem tabfold_inst : forall L z kc v1 v2 byref, tfp_ok kc v1 v2 = true ->
  inst_ok GirWasm.alloc L (PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2) [tabty byref]
    (YL (YT [YI; YSum YI YU])) (f_tabfold_p z kc v2 byref).
Proof.
  intros L z kc v1 v2 byref Hch.
  split; [destruct byref; reflexivity | split; [destruct byref; reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (tabfold_call L z kc v1 v2 byref M k s st hp ws vs 0%N 0%N Hch Hpre Hk Har Hargs (N.le_0_l hp)) as [N C].
  split.
  - apply call_spec_fuel with (N := N). intros F HF.
    destruct (C F HF) as [Et | [g' [m' [hp' [out [v [Eo [Ep [Har' [Hle' [Htl' [Hsb' Fs]]]]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. unfold cadd' in Ep. rewrite Ep. cbn [call_spec]. exists v, hp', [V32 out].
    cbn [s_locals s_globals s_mem rev List.app].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [exact Htl' |].
    split; [exact Har' |]. split; [exact Hle' |]. split; [exact Hsb' |]. exact (fsY_rflat _ _ _ _ _ _ _ Fs).
  - intros v _. exists N. destruct (C N (le_n N)) as [Et | [? [? [? [? [? [Eo _]]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Theorem tabfold_instF : forall L z kc v1 v2 byref, tfp_ok kc v1 v2 = true ->
  inst_okF GirWasm.alloc L (PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2) [tabty byref]
    (YL (YT [YI; YSum YI YU])) (f_tabfold_p z kc v2 byref).
Proof.
  intros L z kc v1 v2 byref Hch M k s st hp ws vs a b Hpre Hk Har Hb Hfs.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hfs) as Hargs.
  destruct (tabfold_call L z kc v1 v2 byref M k s st hp ws vs a b Hch Hpre Hk Har Hargs Hb) as [N C].
  apply call_specF_fuel with (N := N). intros F HF.
  destruct (C F HF) as [Et | [g' [m' [hp' [out [v [Eo [Ep [Har' [Hle' [Htl' [Hsb' Fs]]]]]]]]]]]]; [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v' Har2 Est Ev Hr.
  rewrite (arena_hp_uniq _ _ _ _ Har2 Har').
  change (V32 out :: st) with (rev [V32 out] ++ st) in Est. apply res_inj in Est. subst res.
  unfold cadd' in Ep. rewrite Ep in Ev. injection Ev as <-. exact Fs.
Qed.

(** ** For the library: [PGroupFoldT] of the integer sum over a table of three integer
    fields, its value fields the other two in order ([tfp_ok]). *)
Definition tabfold_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2, [YA (YT [YI; YI; YI])] =>
      if tfp_ok kc v1 v2 then Some (YL (YT [YI; YSum YI YU]), f_tabfold_p z kc v2 false) else None
  | PGroupFoldT (CBin OAdd (CVar 1) (CSnd (CVar 0))) (VInt z) 3 kc v1 v2, [YRef (YT [YI; YI; YI])] =>
      if tfp_ok kc v1 v2 then Some (YL (YT [YI; YSum YI YU]), f_tabfold_p z kc v2 true) else None
  | _, _ => None
  end.

Ltac tabfold_cases H :=
  unfold tabfold_st in H;
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-.

Theorem tabfold_st_ok : forall L p ats rt f, tabfold_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. tabfold_cases H.
  - apply (tabfold_inst L _ _ _ _ false); assumption.
  - apply (tabfold_inst L _ _ _ _ true); assumption.
Qed.

Theorem tabfold_st_okF : forall L p ats rt f, tabfold_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. tabfold_cases H.
  - apply (tabfold_instF L _ _ _ _ false); assumption.
  - apply (tabfold_instF L _ _ _ _ true); assumption.
Qed.

Print Assumptions tabfold_inst.
Print Assumptions tabfold_instF.
Print Assumptions tabfold_st_ok.
Print Assumptions tabfold_st_okF.
