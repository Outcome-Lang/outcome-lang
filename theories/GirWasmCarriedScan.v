(** * The string-field fold and the low-water row loop of [keep_tab]

    The loop rule asks for preservation by explicit [keep_str_state]
    transitions, not for correctness of the Wasm body as a hypothesis.
    Its client can track values, footprints, and the retained bound. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Static Gir WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmSim
  GirWasmMem GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmTickOut
  GirWasmCarriedHdr GirWasmCarriedKeep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition local32 (s : state) (k : nat) : Z :=
  match nth_error (s_locals s) k with Some (V32 z) => z | _ => 0 end.

Lemma local32_lv : forall s k z, lv s k (V32 z) -> local32 s k = z.
Proof. intros s k z H. unfold local32. rewrite H. reflexivity. Qed.

Fixpoint keep_fields_state (ks kl kd kf : nat) (os : list N)
    (p b g1 : Z) (s : state) : state :=
  match os with
  | [] => s
  | o :: os' => keep_fields_state ks kl kd kf os' p b g1
      (keep_str_state ks kl kd kf o p (local32 s kd) b g1 s)
  end.

Definition keep_ctrl (kp ke ks kl kd kf : nat) (p e b g1 : Z) (s : state) : Prop :=
  lv s 0 (V32 b) /\ lv s kp (V32 p) /\ lv s ke (V32 e) /\
  nth_error (s_globals s) 1 = Some (V32 g1) /\
  exists d zs zl zf, 0 <= d <= b /\ lv s kd (V32 d) /\
    lv s ks (V32 zs) /\ lv s kl (V32 zl) /\ lv s kf (V32 zf).

Lemma keep_str_ctrl : forall kp ke ks kl kd kf o p e b g1 s,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf p e b g1 s ->
  keep_ctrl kp ke ks kl kd kf p e b g1
    (keep_str_state ks kl kd kf o p (local32 s kd) b g1 s).
Proof.
  intros kp ke ks kl kd kf o p e b g1 s Nd [K0 [Kp [Ke [G [d [zs [zl [zf [Db [Kd [Ks [Kl Kf]]]]]]]]]]]].
  rewrite (local32_lv _ _ _ Kd).
  unfold keep_ctrl, keep_str_state.
  set (q := ld (mem_bytes (s_mem s)) (Z.to_N p + o) 4).
  set (n := ld (mem_bytes (s_mem s)) (Z.to_N p + o + 4) 4).
  assert (Rn : 0 <= n) by (unfold n; pose proof (ld4_range (mem_bytes (s_mem s)) (Z.to_N p + o + 4)); lia).
  destruct (g1 <=? q) eqn:Eq; [destruct (n <=? b - d) eqn:En |].
  - apply Z.leb_le in En.
    split; [klvs |]. split; [klvs |]. split; [klvs |]. split; [exact G |].
    exists (d + n), q, n, zf. split; [lia |]. repeat split; klvs.
  - split; [klvs |]. split; [klvs |]. split; [klvs |]. split; [exact G |].
    exists d, q, n, 1. split; [exact Db |]. repeat split; klvs.
  - split; [klvs |]. split; [klvs |]. split; [klvs |]. split; [exact G |].
    exists d, q, zl, zf. split; [exact Db |]. repeat split; klvs.
Qed.

Lemma keep_fields_ctrl : forall os kp ke ks kl kd kf p e b g1 s,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf p e b g1 s ->
  keep_ctrl kp ke ks kl kd kf p e b g1 (keep_fields_state ks kl kd kf os p b g1 s).
Proof.
  induction os as [|o os IH]; intros; [exact H0 |]. cbn [keep_fields_state].
  apply IH; [exact H |]. eapply keep_str_ctrl; eauto.
Qed.

Lemma keep_fields_pages : forall os ks kl kd kf p b g1 s,
  mem_pages (s_mem (keep_fields_state ks kl kd kf os p b g1 s)) = mem_pages (s_mem s).
Proof. induction os; intros; cbn [keep_fields_state]; [reflexivity |]. rewrite IHos. apply keep_str_pages. Qed.

Lemma keep_fields_globals : forall os ks kl kd kf p b g1 s,
  s_globals (keep_fields_state ks kl kd kf os p b g1 s) = s_globals s.
Proof. induction os; intros; cbn [keep_fields_state]; [reflexivity |]. rewrite IHos. apply keep_str_globals. Qed.

Lemma keep_fields_wp : forall os M run kp ke ks kl kd kf p e b g1 s st rest P,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf p e b g1 s ->
  0 <= p < 2 ^ 32 -> 0 <= g1 < 2 ^ 32 -> b < 2 ^ 32 ->
  (forall o, In o os -> (Z.to_N p + o + 8 <= mem_size (s_mem s))%N) ->
  wp M run rest (keep_fields_state ks kl kd kf os p b g1 s) st P ->
  wp M run (flat_map (keep_str kp ks kl kd kf) os ++ rest) s st P.
Proof.
  induction os as [|o os IH]; intros M run kp ke ks kl kd kf p e b g1 s st rest P Nd C Rp Rg Rb Hb W;
    [exact W |]. cbn [flat_map]. rewrite <- app_assoc.
  pose proof C as [K0 [Kp [Ke [G [d [zs [zl [zf [Db [Kd [Ks [Kl Kf]]]]]]]]]]]].
  cbn [keep_fields_state] in W. rewrite (local32_lv _ _ _ Kd) in W.
  assert (Nd' : NoDup [0%nat; kp; ks; kl; kd; kf]).
  { exact (NoDup_remove_1 [0%nat; kp] [ks; kl; kd; kf] ke Nd). }
  eapply keep_str_wp; [exact Nd' | exact K0 | exact Kp | exact Ks | exact Kl | exact Kd | exact Kf |
    exact G | exact Rp | exact Rg | exact Db | exact Rb | apply Hb; left; reflexivity |].
  eapply IH; [exact Nd | | exact Rp | exact Rg | exact Rb | | exact W].
  - rewrite <- (local32_lv _ _ _ Kd). eapply keep_str_ctrl; eauto.
  - intros x Hx. unfold mem_size. rewrite keep_str_pages. apply Hb. right; exact Hx.
Qed.

Lemma keep_ctrl_setp : forall kp ke ks kl kd kf p e b g1 s p',
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf p e b g1 s ->
  keep_ctrl kp ke ks kl kd kf p' e b g1 (setl s kp (V32 p')).
Proof.
  intros kp ke ks kl kd kf p e b g1 s p' Nd [K0 [Kp [Ke [G [d [zs [zl [zf [Db [Kd [Ks [Kl Kf]]]]]]]]]]]].
  unfold keep_ctrl. split; [klvs |]. split; [klvs |]. split; [klvs |]. split; [exact G |].
  exists d, zs, zl, zf. split; [exact Db |]. repeat split; klvs.
Qed.

(** A row's string offsets are all within its padded record size. *)
Lemma offsets_field_end : forall ts off i t o,
  nth_error ts i = Some t -> nth_error (offsets off ts) i = Some o ->
  (o + msize t <= fend ts off)%N.
Proof.
  induction ts as [|t ts IH]; intros off [|i] u o Et Eo; try discriminate;
    cbn [nth_error offsets] in Et, Eo.
  - injection Et as <-. injection Eo as <-. unfold fend. cbn [fold_left]. apply fend_ge.
  - exact (IH _ _ _ _ Et Eo).
Qed.

Lemma str_offs_bound : forall tys o, In o (str_offs tys) ->
  (o + 8 <= msize (YT (map ty_gty tys)))%N.
Proof.
  intros tys o H. unfold str_offs in H. apply in_map_iff in H as [[t q] [E H]]. cbn in E. subst q.
  apply filter_In in H as [H F]. destruct t; try discriminate.
  apply In_nth_error in H as [i Hi].
  apply nth_error_combine2 in Hi as [Et Eo].
  assert (Em : nth_error (map ty_gty tys) i = Some YS).
  { rewrite nth_error_map, Et. reflexivity. }
  pose proof (offsets_field_end _ _ _ _ _ Em Eo) as B.
  pose proof (up_ge 8 (fend (map ty_gty tys) 0) ltac:(discriminate)) as U.
  cbn [msize] in B |- *. unfold fend in *. lia.
Qed.

Definition keep_row_state (kp ks kl kd kf : nat) (os : list N) (p rs b g1 : Z) (s : state) : state :=
  setl (keep_fields_state ks kl kd kf os p b g1 s) kp (V32 (p + rs)).

(** The pointer loop, starting at any low-water index. K is a value/layout
    invariant; its only transition obligation concerns the explicit row
    transformation above. No hypothesis about executing the loop occurs. *)
Theorem keep_scan_wp : forall M kp ke ks kl kd kf os base rs b g1 lo count
    (K : nat -> state -> Prop) F s st rest P,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] ->
  (lo <= count)%nat -> 0 <= base -> 0 < rs < 2 ^ 32 -> base + Z.of_nat count * rs < 2 ^ 32 ->
  0 <= g1 < 2 ^ 32 -> b < 2 ^ 32 ->
  (forall o, In o os -> Z.of_N o + 8 <= rs) ->
  (forall i s', K i s' -> (Z.to_N (base + Z.of_nat count * rs) <= mem_size (s_mem s'))%N) ->
  (forall i s', (lo <= i < count)%nat -> K i s' ->
    keep_ctrl kp ke ks kl kd kf (base + Z.of_nat i * rs) (base + Z.of_nat count * rs) b g1 s' ->
    K (S i) (keep_row_state kp ks kl kd kf os (base + Z.of_nat i * rs) rs b g1 s')) ->
  K lo s -> keep_ctrl kp ke ks kl kd kf (base + Z.of_nat lo * rs) (base + Z.of_nat count * rs) b g1 s ->
  (forall s', K count s' -> keep_ctrl kp ke ks kl kd kf (base + Z.of_nat count * rs)
      (base + Z.of_nat count * rs) b g1 s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M)
    (loop ([ILocalGet kp; ILocalGet ke; IRel I32 RGeU; IBrIf 1] ++
      flat_map (keep_str kp ks kl kd kf) os ++
      [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp; IBr 0]) :: rest) s st P.
Proof.
  intros M kp ke ks kl kd kf os base rs b g1 lo count K F s st rest P
    Nd Llo Rbase [Rrs Rrs32] Rend Rg Rb Off Mem Next Init Ctrl Done.
  set (endp := base + Z.of_nat count * rs) in *.
  assert (Bounds : forall i, (i <= count)%nat -> 0 <= base + Z.of_nat i * rs <= endp).
  { intros i Hi. unfold endp. pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat i) (Z.of_nat count) rs ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_nonneg_nonneg (Z.of_nat i) rs ltac:(lia) ltac:(lia)). lia. }
  assert (Step : forall i, base + Z.of_nat (S i) * rs = base + Z.of_nat i * rs + rs).
  { intros. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite Z.mul_add_distr_r. lia. }
  assert (Code : [ILocalGet kp; ILocalGet ke; IRel I32 RGeU; IBrIf 1] ++
      flat_map (keep_str kp ks kl kd kf) os ++
      [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp; IBr 0] =
    [ILocalGet kp; ILocalGet ke; IRel I32 RGeU] ++ IBrIf 1 ::
      (flat_map (keep_str kp ks kl kd kf) os ++ [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp]) ++ [IBr 0]).
  { cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite Code. apply (wp_guarded_loop M [ILocalGet kp; ILocalGet ke; IRel I32 RGeU]
    (flat_map (keep_str kp ks kl kd kf) os ++ [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp])
    (fun i s' => (lo <= i <= count)%nat /\ K i s' /\
      keep_ctrl kp ke ks kl kd kf (base + Z.of_nat i * rs) endp b g1 s')
    (fun s' => K count s' /\ keep_ctrl kp ke ks kl kd kf endp endp b g1 s') count F lo s st rest P).
  - intros F' i s' [Hi [Ki Ci]]. pose proof (Bounds i ltac:(lia)) as Pi.
    pose proof Ci as Orig. destruct Ci as [K0 [Kp [Ke Cr]]].
    apply wp_lget' with (w := V32 (base + Z.of_nat i * rs)); [exact Kp |].
    apply wp_lget' with (w := V32 endp); [exact Ke |]. apply wp_cons.
    cbn [step exec_basic as_t eval_rel]. rewrite !wrap32_small by lia.
    apply wp_nil. eexists. split; [reflexivity |].
    destruct (Z.leb endp (base + Z.of_nat i * rs)) eqn:End.
    + rewrite if_wrap1. apply Z.leb_le in End.
      assert (Ei : i = count).
      { unfold endp in End. destruct (Nat.eq_dec i count); [assumption |].
        assert (Mul : Z.of_nat i * rs < Z.of_nat count * rs).
        { apply (proj1 (Z.mul_lt_mono_pos_r rs (Z.of_nat i) (Z.of_nat count) Rrs)); lia. }
        lia. }
      subst i. split; [exact Ki | exact Orig].
    + rewrite if_wrap0. apply Z.leb_gt in End.
      assert (Ilt : (i < count)%nat).
      { destruct (Nat.eq_dec i count) as [Ei|Ei]; [subst i; unfold endp in End; lia | lia]. }
      split; [exact Ilt |].
      eapply keep_fields_wp; [exact Nd | exact Orig | lia | exact Rg | exact Rb | |].
      * intros o Ho. specialize (Off o Ho). pose proof (Mem i s' Ki) as Ms.
        assert (Is : (S i <= count)%nat) by lia.
        pose proof (Bounds (S i) Is) as Ps. rewrite Step in Ps. lia.
      * set (s2 := keep_fields_state ks kl kd kf os (base + Z.of_nat i * rs) b g1 s').
        assert (C2 : keep_ctrl kp ke ks kl kd kf (base + Z.of_nat i * rs) endp b g1 s2).
        { apply keep_fields_ctrl; [exact Nd | exact Orig]. }
        pose proof (proj1 (proj2 C2)) as P2.
        apply wp_lget' with (w := V32 (base + Z.of_nat i * rs)); [exact P2 |].
        apply wp_cons. cbn [step exec_basic mkval]. rewrite wrap32_small by lia.
        apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
        rewrite (wrap32_small (base + Z.of_nat i * rs)) by lia.
        rewrite (wrap32_small rs) by lia.
        rewrite wrap_wrap.
        rewrite !wrap32_small by
          (pose proof (Bounds (S i) ltac:(lia)) as Ps; rewrite Step in Ps; lia).
        apply wp_lset' with (w := V32 (base + Z.of_nat i * rs)); [exact P2 | reflexivity |].
        apply wp_nil. split; [lia |]. split.
        -- apply Next; [lia | exact Ki | exact Orig].
        -- rewrite Step. apply keep_ctrl_setp with (p := base + Z.of_nat i * rs); assumption.
  - split; [lia |]. split; assumption.
  - intros s' [Kf Cf]. apply Done; assumption.
Qed.

Timeout 300 Print Assumptions local32_lv.
Timeout 300 Print Assumptions keep_str_ctrl.
Timeout 300 Print Assumptions keep_fields_ctrl.
Timeout 300 Print Assumptions keep_fields_pages.
Timeout 300 Print Assumptions keep_fields_globals.
Timeout 300 Print Assumptions keep_fields_wp.
Timeout 300 Print Assumptions keep_ctrl_setp.
Timeout 300 Print Assumptions offsets_field_end.
Timeout 300 Print Assumptions str_offs_bound.
Timeout 300 Print Assumptions keep_scan_wp.
