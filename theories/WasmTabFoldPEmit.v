(** * WasmTabFoldPEmit: the output list of [WasmTabFoldP] ([tfd_emit])

    The slots read from the greatest key down; per nonempty slot a cell of
    40 bytes from one allocation, written at increasing addresses, each
    heading the list built so far: [next] at 0, the key at 8, the sum
    block's address at 16, the block at 24 (tag, then the sum at 32). The
    list is [sres] over the keys in increasing order, laid out as
    [fsY] of [YL (YT [YI; YSum YI YU])] (every read at or above the
    allocation). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot.
From OC Require Import WasmTabFold WasmTabFoldDense WasmTabFoldPV WasmTabFoldP WasmTabFoldPCheck WasmTabFoldPScan.
From OC Require GirWasmAlloc.
Import ListNotations.

Local Open Scope Z_scope.

Definition emit_body : list instr :=
  [ILocalGet li; IEqz I32; IBrIf 1;
   ILocalGet li; IConst I32 1; IBin I32 BSub; ILocalSet li;
   ILocalGet lT; ILocalGet li; IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILocalSet ls;
   ILocalGet ls; ILoad I32 None 8; ILocalTee lh; IEqz I32; IBrIf 0;
   ILocalGet lmem; ILocalGet lh; IConst I32 1; IRel I32 RNe; IStore I32 None 24;
   ILocalGet lmem; ILocalGet ls; ILoad I64 None 0; IStore I64 None 32;
   ILocalGet lmem; ILocalGet lout; IStore I32 None 0;
   ILocalGet lmem; ILocalGet lmin; ILocalGet li; IExtendU; IBin I64 BAdd; IStore I64 None 8;
   ILocalGet lmem; ILocalGet lmem; IConst I32 24; IBin I32 BAdd; IStore I32 None 16;
   ILocalGet lmem; ILocalSet lout;
   ILocalGet lmem; IConst I32 40; IBin I32 BAdd; ILocalSet lmem;
   IBr 0].

Lemma tfd_emit_eq : tfd_emit =
  [ILocalGet lm; IConst I32 40; IBin I32 BMul; ICall 0; ILocalSet lmem;
   IConst I32 0; ILocalSet lout;
   ILocalGet lcap; ILocalSet li;
   IBlock None [ILoop None emit_body];
   ILocalGet lout].
Proof. reflexivity. Qed.

(** The keys among [mn + j .. mn + cap - 1]. *)
Definition kfrom (kc : nat) (R : list r3) (mn : Z) (cap j : nat) : list Z := filter (hask kc R) (zrange mn j (cap - j)).

Lemma kfrom_S : forall kc R mn cap j, (j < cap)%nat ->
  kfrom kc R mn cap j = if hask kc R (mn + Z.of_nat j) then (mn + Z.of_nat j) :: kfrom kc R mn cap (S j) else kfrom kc R mn cap (S j).
Proof.
  intros kc R mn cap j Hj. unfold kfrom, zrange. replace (cap - j)%nat with (S (cap - S j)) by lia.
  cbn [seq map filter]. reflexivity.
Qed.

Lemma sst_hask : forall z kc v2 R K, sst z kc v2 R K = None <-> hask kc R K = false.
Proof.
  intros z kc v2 R K. pose proof (krows_nil_hask kc R K) as E. unfold sst.
  destruct (krows kc R K); destruct (hask kc R K); cbn in E; split; intros H; congruence.
Qed.

Lemma hask_range : forall kc R K, Forall rok R -> (kc < 3)%nat -> hask kc R K = true -> in_range K = true.
Proof.
  intros kc R K Hok Hkc H. apply hask_in in H as [r [Hr <-]].
  destruct (proj1 (Forall_forall _ _) Hok r Hr) as [R0 [R1 R2]]. unfold key. destruct kc as [|[|[|]]]; cbn [fld]; assumption || lia.
Qed.

Lemma kfrom_mono : forall kc R mn cap j, (j <= cap)%nat -> (length (kfrom kc R mn cap j) <= length (kfrom kc R mn cap 0))%nat.
Proof.
  intros kc R mn cap j Hj. induction j as [|j IH]; [lia |].
  pose proof (kfrom_S kc R mn cap j ltac:(lia)) as E.
  assert (L : (length (kfrom kc R mn cap (S j)) <= length (kfrom kc R mn cap j))%nat)
    by (rewrite E; destruct (hask kc R (mn + Z.of_nat j)); cbn [length]; lia).
  specialize (IH ltac:(lia)). lia.
Qed.

Lemma kfrom_cap : forall kc R mn cap, (length (kfrom kc R mn cap 0) <= cap)%nat.
Proof.
  intros kc R mn cap. unfold kfrom. rewrite Nat.sub_0_r.
  etransitivity; [apply filter_length_le |]. unfold zrange. rewrite length_map, length_seq. lia.
Qed.

Section Emit.
  Variables (M : wmodule) (kc v2 : nat) (z : Z) (R : list r3) (ptr mn T mem0 : Z) (cap : nat) (g : list val) (me : mem).
  Variables (a b : N).
  Hypothesis Hok : Forall rok R.
  Hypothesis Hkc : (kc < 3)%nat.
  Hypothesis Hmn : in_range mn = true.
  Hypothesis HT : 0 <= T.
  Hypothesis HTm : T + 16 * Z.of_nat cap <= mem0.
  Hypothesis Hm32 : mem0 + 40 * Z.of_nat (length (kfrom kc R mn cap 0)) < 2 ^ 32.
  Hypothesis Hms : mem0 + 40 * Z.of_nat (length (kfrom kc R mn cap 0)) <= Z.of_N (mem_size me).
  Hypothesis Hb : (b <= Z.to_N mem0)%N.
  Hypothesis Hslots : forall j, (j < cap)%nat -> slot_ok (mem_bytes me) T j (sst z kc v2 R (mn + Z.of_nat j)).

  Definition cellsok (m : N -> byte) (lim : N) (p : Z) (l : list gv) : Prop :=
    (0 <= p < 2 ^ 32) /\ cells (rY a b m lim (YT [YI; YSum YI YU])) m lim (Z.to_N p) l /\
    cellsO (fun _ _ => True) a b m (Z.to_N p) l.

  Definition emit_inv (mi : mem) (j : nat) (out mem : Z) : Prop :=
    mem_pages mi = mem_pages me /\ (forall x, (x < Z.to_N mem0)%N -> mem_bytes mi x = mem_bytes me x) /\
    mem = mem0 + 40 * Z.of_nat (length (kfrom kc R mn cap j)) /\
    cellsok (mem_bytes mi) (Z.to_N mem) out (map (sres kc v2 z R) (kfrom kc R mn cap j)).

  Lemma outs_above : forall p k, (b <= p)%N -> outs a b p k.
  Proof. intros p k H x H1 H2. right. lia. Qed.

  Definition sblk (sv : option Z) : gv := match sv with Some v => GInl (GI v) | None => GInr GU end.

  Lemma cell_cons : forall m m' c out l K sv,
    cellsok m (Z.to_N c) out l ->
    (forall x, (x < Z.to_N c)%N -> m' x = m x) ->
    ld m' (Z.to_N c + 0) 4 = out -> ld m' (Z.to_N c + 8) 8 = wrap I64 K -> ld m' (Z.to_N c + 16) 4 = c + 24 ->
    match sv with
    | Some v => ld m' (Z.to_N c + 24) 4 = 0 /\ ld m' (Z.to_N c + 32) 8 = wrap I64 v /\ in_range v = true
    | None => ld m' (Z.to_N c + 24) 4 = 1
    end ->
    in_range K = true -> 0 < c -> c + 40 < 2 ^ 32 -> (b <= Z.to_N c)%N ->
    cellsok m' (Z.to_N (c + 40)) c (GT [GI K; sblk sv] :: l).
  Proof.
    unfold cellsok. intros m m' c out l K sv [Po [Ce Co]] Same L0 L8 L16 Lt RK Hc0 Hc32 Hbc.
    rewrite N.add_0_r in L0.
    assert (Mo : mono m m' (Z.to_N c) (Z.to_N (c + 40))) by (split; [intros x Hx; apply Same; exact Hx | lia]).
    assert (Ln : ldN m' (Z.to_N c) = Z.to_N out) by (unfold ldN; rewrite L0; reflexivity).
    split; [lia |]. split.
    - cbn [cells]. split; [lia |]. split; [unfold inb, payload; lia |]. split.
      + assert (Lq : ldN m' (Z.to_N c + 8 + 8) = (Z.to_N c + 24)%N)
          by (unfold ldN; replace (Z.to_N c + 8 + 8)%N with (Z.to_N c + 16)%N by lia; rewrite L16; lia).
        assert (KY : (in_range K = true /\ inb (Z.to_N (c + 40)) (Z.to_N c + 8) 8 /\ ld m' (Z.to_N c + 8) 8 = wrap I64 K) /\
                     outs a b (Z.to_N c + 8) 8)
          by (split; [split; [exact RK | split; [unfold inb; lia | exact L8]] | apply outs_above; lia]).
        assert (U8 : GirWasm.up (galign (YSum YI YU)) (0 + msize YI)%N = 8%N) by reflexivity.
        assert (U0 : GirWasm.up (galign YI) 0%N = 0%N) by reflexivity.
        destruct sv as [v|]; cbn [rY flds sblk]; unfold payload;
          rewrite ?U0, ?U8, ?N.add_0_r;
          (split; [exact KY | split; [| exact I]]).
        * rewrite Lq. destruct Lt as [T0 [T1 Rv]].
          split; [split; [unfold inb; lia |] | split; apply outs_above; lia].
          unfold sumb. cbn [rY]. unfold payload. split; [unfold inb; lia |]. split; [exact T0 |].
          replace (Z.to_N c + 24 + 8)%N with (Z.to_N c + 32)%N by lia.
          split; [| apply outs_above; lia]. split; [exact Rv |]. split; [unfold inb; lia | exact T1].
        * rewrite Lq. split; [split; [unfold inb; lia |] | split; apply outs_above; lia].
          unfold sumb. cbn [rY]. unfold payload. split; [unfold inb; lia |]. split; [exact Lt | exact I].
      + rewrite Ln. apply (cells_mono (rY a b m (Z.to_N c) (YT [YI; YSum YI YU])) (rY a b m' (Z.to_N (c + 40)) (YT [YI; YSum YI YU]))
                             m m' (Z.to_N c) (Z.to_N (c + 40)) Mo); [| exact Ce].
        intros q x H. exact (rY_mono _ _ _ _ _ _ _ _ _ Mo H).
    - cbn [cellsO]. split; [apply outs_above; lia |]. split; [exact I |]. rewrite Ln.
      exact (cellsO_mono (fun _ _ => True) (fun _ _ => True) a b m m' (Z.to_N c) (Z.to_N (c + 40)) Mo (fun _ _ H => H) _ l (Z.to_N out) Ce Co).
  Qed.

  Lemma emit_iter : forall run j ptr' n vcap vm vr vk vh vs vx out mem vj vmx vend vprev mi,
    (j < cap)%nat -> emit_inv mi (S j) out mem ->
    exists vh' vs' mi' out' mem', seq (step M run) emit_body
      (mk_state (TL ptr' n (Z.of_nat (S j)) vcap T vm vr vk vh vs vx out mem vj (wrap I64 mn) vmx vend vprev) g mi) [] =
      OBranch 0 (mk_state (TL ptr' n (Z.of_nat j) vcap T vm vr vk vh' vs' vx out' mem' vj (wrap I64 mn) vmx vend vprev) g mi') [] /\
      emit_inv mi' j out' mem'.
  Proof.
    intros run j ptr' n vcap vm vr vk vh vs vx out mem vj vmx vend vprev mi Hj [Pg [Sb [Em Cs]]].
    pose proof (Hslots j Hj) as S0.
    assert (Sm : forall x, (Z.to_N (T + Z.of_nat j * 16) <= x < Z.to_N (T + Z.of_nat j * 16) + 12)%N -> mem_bytes mi x = mem_bytes me x)
      by (intros x Hx; apply Sb; lia).
    pose proof (slot_frame T (mem_bytes me) (mem_bytes mi) j _ Sm S0) as S1. clear S0.
    pose proof (kfrom_S kc R mn cap j Hj) as Kf.
    pose proof (kfrom_mono kc R mn cap j ltac:(lia)) as Kj. pose proof (kfrom_cap kc R mn cap) as Kc.
    pose proof (in_range_b _ Hmn) as Bmn.
    assert (Hsz : (mem_size mi = mem_size me)%N) by (unfold mem_size; rewrite Pg; reflexivity).
    destruct (sst z kc v2 R (mn + Z.of_nat j)) as [st|] eqn:Es.
    - (* a key: a cell *)
      assert (Hh : hask kc R (mn + Z.of_nat j) = true).
      { destruct (hask kc R (mn + Z.of_nat j)) eqn:E; [reflexivity |]. apply (proj2 (sst_hask z kc v2 R _)) in E. congruence. }
      rewrite Hh in Kf. rewrite Kf in Kj. cbn [length] in Kj.
      pose proof (hask_range kc R _ Hok Hkc Hh) as RK. pose proof (in_range_b _ RK).
      assert (Hm0 : 0 < mem0) by lia.
      assert (Bm : mem0 <= mem /\ mem + 40 <= mem0 + 40 * Z.of_nat (length (kfrom kc R mn cap 0))) by lia.
      assert (Bm2 : mem + 40 <= Z.of_N (mem_size mi)) by (rewrite Hsz; lia).
      assert (Wout : forall f x, (x < Z.to_N mem0)%N ->
        write_bytes (write_bytes (write_bytes (write_bytes (write_bytes f
          (Z.to_N mem + 24) (le_bytes 4 0)) (Z.to_N mem + 32) (le_bytes 8 0)) (Z.to_N mem + 0) (le_bytes 4 0))
          (Z.to_N mem + 8) (le_bytes 8 0)) (Z.to_N mem + 16) (le_bytes 4 0) x = f x)
        by (intros f x Hx; rewrite !write_out_le by lia; reflexivity).
      clear Wout.
      destruct Cs as [Co0 Cs'].
      assert (Esf : forall v, Some v = Some (sfold z (kvals kc v2 R (mn + Z.of_nat j))) ->
                    sres kc v2 z R (mn + Z.of_nat j) = GT [GI (mn + Z.of_nat j); sblk v]).
      { intros v E. injection E as E. unfold sres. rewrite <- E. destruct v; reflexivity. }
      assert (Est : Some st = Some (sfold z (kvals kc v2 R (mn + Z.of_nat j)))).
      { rewrite <- Es. unfold sst. destruct (krows kc R (mn + Z.of_nat j)) eqn:Ek; [| reflexivity].
        exfalso. pose proof (krows_nil_hask kc R (mn + Z.of_nat j)) as X. rewrite Ek, Hh in X. discriminate. }
      destruct st as [s|].
      + cbn [slot_ok] in S1. replace (Z.of_nat j) with (Z.of_nat (S j) - 1) in S1 by lia. destruct S1 as [F1 F0].
        pose proof (sfold_range z _ s (eq_sym (f_equal (fun o => match o with Some x => x | None => Some 0 end) Est))) as Rs.
        unfold emit_body. tf_red.
        replace (Z.of_nat (S j) - 1) with (Z.of_nat j) by lia.
        do 5 eexists. split; [tf_fin |].
        split; [exact Pg |]. split.
        { intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. apply Sb. exact Hx. }
        split; [rewrite Kf; cbn [length]; lia |].
        rewrite Kf. cbn [map]. rewrite (Esf (Some s) Est).
        apply (cell_cons (mem_bytes mi) _ mem out); try lia.
        * split; [exact Co0 | exact Cs'].
        * intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
        * cbn [mem_bytes]. tf_ld. first [reflexivity | apply wrap32_id; lia].
        * cbn [mem_bytes]. tf_ld. reflexivity.
        * cbn [mem_bytes]. tf_ld. reflexivity.
        * cbn [mem_bytes]. tf_ld. split; [reflexivity |]. split; [reflexivity | exact Rs].
        * exact RK.
      + cbn [slot_ok] in S1. replace (Z.of_nat j) with (Z.of_nat (S j) - 1) in S1 by lia.
        unfold emit_body. tf_red.
        replace (Z.of_nat (S j) - 1) with (Z.of_nat j) by lia.
        do 5 eexists. split; [tf_fin |].
        split; [exact Pg |]. split.
        { intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. apply Sb. exact Hx. }
        split; [rewrite Kf; cbn [length]; lia |].
        rewrite Kf. cbn [map]. rewrite (Esf None Est).
        apply (cell_cons (mem_bytes mi) _ mem out); try lia.
        * split; [exact Co0 | exact Cs'].
        * intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
        * cbn [mem_bytes]. tf_ld. first [reflexivity | apply wrap32_id; lia].
        * cbn [mem_bytes]. tf_ld. reflexivity.
        * cbn [mem_bytes]. tf_ld. reflexivity.
        * cbn [mem_bytes]. tf_ld. reflexivity.
        * exact RK.
    - (* no row has the key: skipped *)
      assert (Hh : hask kc R (mn + Z.of_nat j) = false) by (apply sst_hask with (z := z) (v2 := v2); exact Es).
      rewrite Hh in Kf.
      cbn [slot_ok] in S1. replace (Z.of_nat j) with (Z.of_nat (S j) - 1) in S1 by lia.
      destruct Cs as [Co0 Cs'].
      unfold emit_body. tf_red.
      do 5 eexists. split; [tf_fin |].
      split; [exact Pg |]. split; [exact Sb |]. rewrite Kf. split; [exact Em |]. split; [exact Co0 | exact Cs'].
  Qed.

  Lemma emit_loop : forall j ptr' n vcap vm vr vk vh vs vx out mem vj vmx vend vprev mi F,
    (j <= cap)%nat -> emit_inv mi j out mem -> (j < F)%nat ->
    exists vh' vs' mf outf memf, step M (exec F M) (ILoop None emit_body)
      (mk_state (TL ptr' n (Z.of_nat j) vcap T vm vr vk vh vs vx out mem vj (wrap I64 mn) vmx vend vprev) g mi) [] =
      OBranch 0 (mk_state (TL ptr' n 0 vcap T vm vr vk vh' vs' vx outf memf vj (wrap I64 mn) vmx vend vprev) g mf) [] /\
      emit_inv mf 0 outf memf.
  Proof.
    induction j as [|j IH]; intros ptr' n vcap vm vr vk vh vs vx out mem vj vmx vend vprev mi F Hj Inv HF.
    - exists vh, vs, mi, out, mem. split; [| exact Inv]. cbn [step]. unfold emit_body at 1. tf_red. reflexivity.
    - destruct (emit_iter (exec F M) j ptr' n vcap vm vr vk vh vs vx out mem vj vmx vend vprev mi ltac:(lia) Inv)
        as [vh1 [vs1 [m1 [o1 [e1 [E1 Inv1]]]]]].
      cbn [step]. rewrite E1. destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH ptr' n vcap vm vr vk vh1 vs1 vx o1 e1 vj vmx vend vprev m1 F ltac:(lia) Inv1 ltac:(lia))
        as [vh2 [vs2 [m2 [o2 [e2 [E2 Inv2]]]]]].
      exists vh2, vs2, m2, o2, e2. rewrite E2. split; [reflexivity | exact Inv2].
  Qed.
End Emit.

Lemma kfrom_keys : forall kc R mn cap, kfrom kc R mn cap 0 = keys kc mn cap R.
Proof. intros kc R mn cap. unfold kfrom, keys. rewrite Nat.sub_0_r. reflexivity. Qed.

Lemma kfrom_end : forall kc R mn cap, kfrom kc R mn cap cap = [].
Proof. intros kc R mn cap. unfold kfrom, zrange. rewrite Nat.sub_diag. reflexivity. Qed.

(** The whole emit: the allocation, then the loop; a trap if the allocation fails. *)
Lemma emit_run : forall M F kc v2 z R mn T cap g1 ms hp1 a b ptr' n vi vr vk vh vs vx vout vmem vj vmx vend vprev,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  arena g1 ms (Z.to_N hp1) -> Forall rok R -> (kc < 3)%nat -> in_range mn = true -> 0 <= T ->
  T + 16 * Z.of_nat cap <= hp1 -> 40 * Z.of_nat (length (keys kc mn cap R)) < 2 ^ 31 -> (b <= Z.to_N hp1)%N ->
  (forall j, (j < cap)%nat -> slot_ok (mem_bytes ms) T j (sst z kc v2 R (mn + Z.of_nat j))) ->
  (cap < F)%nat ->
  let o := seq (step M (exec F M)) tfd_emit
    (mk_state (TL ptr' n vi (Z.of_nat cap) T (Z.of_nat (length (keys kc mn cap R))) vr vk vh vs vx vout vmem vj
                  (wrap I64 mn) vmx vend vprev) g1 ms) [] in
  o = OTrap \/
  exists L g2 mf outf, o = ONormal (mk_state L g2 mf) [V32 outf] /\
    arena g2 mf (Z.to_N (hp1 + 40 * Z.of_nat (length (keys kc mn cap R)))) /\ tl g2 = tl g1 /\
    (forall x, (x < Z.to_N hp1)%N -> mem_bytes mf x = mem_bytes ms x) /\
    cellsok a b (mem_bytes mf) (Z.to_N (hp1 + 40 * Z.of_nat (length (keys kc mn cap R)))) outf
      (map (sres kc v2 z R) (keys kc mn cap R)).
Proof.
  intros M F kc v2 z R mn T cap g1 ms hp1 a b ptr' n vi vr vk vh vs vx vout vmem vj vmx vend vprev
    Halloc Har Hok Hkc Hmn HT HTm H32 Hb Hsl HF o.
  pose proof (kfrom_cap kc R mn cap) as Kc. rewrite kfrom_keys in Kc.
  set (lm := length (keys kc mn cap R)) in *.
  pose proof Har as [g' [Eg [Hle [H8 [Hh32 Hpg]]]]].
  unfold o. rewrite tfd_emit_eq. remember (ICall 0) as CALL eqn:HC. remember (ILoop None emit_body) as LOOP eqn:HL.
  tf_red. subst CALL.
  match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 ?W]] =>
    pose proof (GirWasmAlloc.alloc_spec M F s1 W [] (Z.to_N hp1) Halloc ltac:(exact Har) ltac:(lia)) as AS;
    pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] Halloc ltac:(lia)) as AF;
    destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s' st' | | | |] eqn:EA end;
    try contradiction; [| left; reflexivity].
  destruct AS as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
  destruct s' as [l' gl' me]. cbn [s_locals s_globals s_mem] in *. subst st' l'.
  match type of Har' with arena _ _ ?x => replace x with (Z.to_N (hp1 + 40 * Z.of_nat lm)) in Har' by lia end.
  tf_red.
  assert (Hs2 : forall j, (j < cap)%nat -> slot_ok (mem_bytes me) T j (sst z kc v2 R (mn + Z.of_nat j))).
  { intros j Hj. apply (slot_frame T (mem_bytes ms)); [| apply Hsl; exact Hj]. intros x Hx. apply Hsame. lia. }
  assert (Inv : emit_inv kc v2 z R mn hp1 cap me a b me cap 0 hp1).
  { split; [reflexivity |]. split; [intros; reflexivity |]. split; [rewrite kfrom_end; cbn; lia |].
    rewrite kfrom_end. cbn [map]. split; [lia |]. split; reflexivity. }
  pose proof Har' as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
  destruct (emit_loop M kc v2 z R mn T hp1 cap gl' me a b Hok Hkc Hmn HT HTm ltac:(rewrite kfrom_keys; fold lm; lia)
              ltac:(rewrite kfrom_keys; fold lm; lia) Hb Hs2 cap ptr' n (Z.of_nat cap) (Z.of_nat lm) vr vk vh vs vx 0 hp1
              vj vmx vend vprev me F (le_n cap) Inv HF) as [vh' [vs' [mf [outf [memf [E [Pg' [Sb' [Em' Cs']]]]]]]]].
  rewrite <- HL in E.
  match goal with |- context [step M (exec F M) LOOP (mk_state ?L gl' me) []] =>
    replace L with (TL ptr' n (Z.of_nat cap) (Z.of_nat cap) T (Z.of_nat lm) vr vk vh vs vx 0 hp1 vj (wrap I64 mn) vmx vend vprev)
      by tf_fin end.
  rewrite E. tf_red. right.
  do 4 eexists. split; [reflexivity |].
  rewrite kfrom_keys in Em', Cs'. fold lm in Em', Cs'. subst memf.
  split; [| split; [exact Htl | split]].
  - exists g2. split; [exact Eg2 |]. unfold mem_size in *. rewrite Pg'. repeat split; assumption || lia.
  - intros x Hx. rewrite Sb' by exact Hx. apply Hsame. lia.
  - exact Cs'.
Qed.


