(** * Entry and exit branches of the carried string scan *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFrag
  GirWasmMem GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmTickOut
  GirWasmCarriedHdr GirWasmCarriedKeep GirWasmCarriedScan.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition keep_tab_init (kp ke : nat) (p rs : Z) (lo count : nat) (s : state) : state :=
  setl (setl (setl s kp (V32 p)) ke (V32 (p + Z.of_nat count * rs)))
    kp (V32 (p + Z.of_nat lo * rs)).

Lemma keep_ctrl_sete : forall kp ke ks kl kd kf p e b g1 s e',
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf p e b g1 s ->
  keep_ctrl kp ke ks kl kd kf p e' b g1 (setl s ke (V32 e')).
Proof.
  intros kp ke ks kl kd kf p e b g1 s e' Nd [K0 [Kp [Ke [G [d [zs [zl [zf [Db [Kd [Ks [Kl Kf]]]]]]]]]]]].
  unfold keep_ctrl. split; [klvs |]. split; [klvs |]. split; [klvs |]. split; [exact G |].
  exists d, zs, zl, zf. split; [exact Db |]. repeat split; klvs.
Qed.

Lemma keep_tab_init_ctrl : forall kp ke ks kl kd kf zp ze p rs lo count b g1 s,
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] -> keep_ctrl kp ke ks kl kd kf zp ze b g1 s ->
  keep_ctrl kp ke ks kl kd kf (p + Z.of_nat lo * rs) (p + Z.of_nat count * rs) b g1
    (keep_tab_init kp ke p rs lo count s).
Proof.
  intros. unfold keep_tab_init. eapply keep_ctrl_setp; [exact H |].
  eapply keep_ctrl_sete; [exact H |]. eapply keep_ctrl_setp; eauto.
Qed.

Lemma keep_tab_nostr_wp : forall M run kp ke ks kl kd kf j tys s st rest P,
  str_offs tys = [] -> wp M run rest s st P ->
  wp M run (keep_tab kp ke ks kl kd kf j tys ++ rest) s st P.
Proof. intros. unfold keep_tab. rewrite H. exact H0. Qed.

Lemma keep_tab_skip_wp : forall M run kp ke ks kl kd kf j tys s st rest P,
  (tab_hdr j < 2 ^ 32)%N -> (tab_hdr j + 16 <= mem_size (s_mem s))%N ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 <= ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 ->
  wp M run rest s st P -> wp M run (keep_tab kp ke ks kl kd kf j tys ++ rest) s st P.
Proof.
  intros M run kp ke ks kl kd kf j tys s st rest P Rh Hb C W.
  unfold keep_tab. destruct (str_offs tys) as [|o os]; [exact W |]. cbn [app].
  assert (Eh : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap32_small; lia).
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id.
  apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite !wrap32_small by apply ld4_range.
  assert (E : (ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 <?
    ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4) = false) by (apply Z.ltb_ge; exact C).
  rewrite E. apply wp_if_false. apply wp_nil. split; [reflexivity | exact W].
Qed.

(** Active scan: [lo < count]. The other two lemmas cover the empty
    string-offset list and low-water >= count. The representation invariant
    K is preserved by the explicit row transformation, just as in the inner
    loop rule. The initial pointer/end setup is part of this theorem. *)
Theorem keep_tab_wp : forall M kp ke ks kl kd kf j tys p lo count zp ze b g1
    (K : nat -> state -> Prop) F s st rest P,
  let rs := Z.of_N (msize (YT (map ty_gty tys))) in
  NoDup [0%nat; kp; ke; ks; kl; kd; kf] ->
  str_offs tys <> [] -> (lo < count)%nat ->
  keep_ctrl kp ke ks kl kd kf zp ze b g1 s ->
  (tab_hdr j < 2 ^ 32)%N -> (tab_hdr j + 16 <= mem_size (s_mem s))%N ->
  ld (mem_bytes (s_mem s)) (tab_hdr j) 4 = p ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 = Z.of_nat count ->
  ld (mem_bytes (s_mem s)) (tab_hdr j + 12) 4 = Z.of_nat lo ->
  rs < 2 ^ 32 -> p + Z.of_nat count * rs < 2 ^ 32 ->
  0 <= g1 < 2 ^ 32 -> b < 2 ^ 32 ->
  (forall i s', K i s' -> (Z.to_N (p + Z.of_nat count * rs) <= mem_size (s_mem s'))%N) ->
  (forall i s', (lo <= i < count)%nat -> K i s' ->
    keep_ctrl kp ke ks kl kd kf (p + Z.of_nat i * rs) (p + Z.of_nat count * rs) b g1 s' ->
    K (S i) (keep_row_state kp ks kl kd kf (str_offs tys) (p + Z.of_nat i * rs) rs b g1 s')) ->
  K lo (keep_tab_init kp ke p rs lo count s) ->
  (forall s', K count s' -> keep_ctrl kp ke ks kl kd kf (p + Z.of_nat count * rs)
      (p + Z.of_nat count * rs) b g1 s' -> wp M (exec F M) rest s' st P) ->
  wp M (exec F M) (keep_tab kp ke ks kl kd kf j tys ++ rest) s st P.
Proof.
  intros M kp ke ks kl kd kf j tys p lo count zp ze b g1 K F s st rest P rs
    Nd Os Llo Ctrl Rh Hb Ep Ec El Rs32 Re Rg Rb Mem Next Init Done.
  assert (Rp : 0 <= p < 2 ^ 32) by (rewrite <- Ep; apply ld4_range).
  assert (Rc : 0 <= Z.of_nat count < 2 ^ 32) by (rewrite <- Ec; apply ld4_range).
  assert (Rl : 0 <= Z.of_nat lo < 2 ^ 32) by (rewrite <- El; apply ld4_range).
  assert (Off : forall o, In o (str_offs tys) -> Z.of_N o + 8 <= rs).
  { intros o Ho. pose proof (str_offs_bound tys o Ho). unfold rs. lia. }
  assert (Rrs : 0 < rs).
  { destruct (str_offs tys) as [|o os] eqn:E; [contradiction |]. specialize (Off o (or_introl eq_refl)). lia. }
  assert (Prod : 0 <= Z.of_nat lo * rs <= Z.of_nat count * rs).
  { split; [apply Z.mul_nonneg_nonneg; lia |]. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (Pc : 0 <= Z.of_nat count * rs) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof Ctrl as [K0 [Kp [Ke Ctail]]].
  assert (Eh : wrap I32 (Z.of_N (tab_hdr j)) = Z.of_N (tab_hdr j)) by (apply wrap32_small; lia).
  unfold keep_tab. fold rs. destruct (str_offs tys) as [|o os] eqn:Eos; [contradiction |].
  cbn [app]. apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, El.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, Ec.
  apply wp_cons. cbn [step exec_basic as_t eval_rel]. rewrite !wrap32_small by lia.
  assert (Elt : (Z.of_nat lo <? Z.of_nat count) = true) by (apply Z.ltb_lt; lia).
  rewrite Elt. apply wp_if_true.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id; lia |]. rewrite N2Z.id, N.add_0_r, Ep.
  eapply wp_lset' with (w := V32 zp); [exact Kp | reflexivity |].
  kget (V32 p). apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id, setl_mem; lia |]. rewrite N2Z.id, setl_mem, Ec.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite wrap32_small by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small (Z.of_nat count)) by lia. rewrite (wrap32_small rs) by lia.
  rewrite wrap_wrap, wrap32_small by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small p) by lia. rewrite (wrap32_small (Z.of_nat count * rs)) by lia.
  rewrite wrap_wrap, wrap32_small by lia.
  eapply wp_lset' with (w := V32 ze); [klvs | reflexivity |].
  kget (V32 p). apply wp_cons. cbn [step exec_basic mkval]. rewrite Eh.
  apply wp_load32; [lia | rewrite N2Z.id, !setl_mem; lia |]. rewrite N2Z.id, !setl_mem, El.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite wrap32_small by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small (Z.of_nat lo)) by lia. rewrite (wrap32_small rs) by lia.
  rewrite wrap_wrap, wrap32_small by lia.
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  rewrite (wrap32_small p) by lia. rewrite (wrap32_small (Z.of_nat lo * rs)) by lia.
  rewrite wrap_wrap, wrap32_small by lia.
  eapply wp_lset' with (w := V32 p); [klvs | reflexivity |].
  match goal with |- wp _ _ _ _ _ ?Q => change (wp M (exec F M)
    [loop ([ILocalGet kp; ILocalGet ke; IRel I32 RGeU; IBrIf 1] ++
      flat_map (keep_str kp ks kl kd kf) (o :: os) ++
      [ILocalGet kp; IConst I32 rs; IBin I32 BAdd; ILocalSet kp; IBr 0])]
    (keep_tab_init kp ke p rs lo count s) [] Q) end.
  eapply keep_scan_wp with (base := p) (lo := lo) (count := count) (K := K) (b := b) (g1 := g1);
    [exact Nd | lia | lia | lia | exact Re | exact Rg | exact Rb | exact Off |
    exact Mem | exact Next | exact Init | |].
  - eapply keep_tab_init_ctrl; eauto.
  - intros s' Ki Ci. apply wp_nil. split; [reflexivity |]. apply Done; assumption.
Qed.

Timeout 300 Print Assumptions keep_ctrl_sete.
Timeout 300 Print Assumptions keep_tab_init_ctrl.
Timeout 300 Print Assumptions keep_tab_nostr_wp.
Timeout 300 Print Assumptions keep_tab_skip_wp.
Timeout 300 Print Assumptions keep_tab_wp.
