(** * WasmTabFoldPScan: the backward scan of [WasmTabFoldP] ([tfd_scan])

    A slot per key value [mn + j] ([j < cap]), 16 bytes at [T + 16 j]:
    the sum, then a flag word (0 no row yet, 1 summing, 2 failed). After
    the rows [i .. n-1] (the scan goes from the last row down), slot [j]
    holds [sst] of those rows and key [mn + j]: nothing, or [sfold] of the
    key's [v2] fields (table order, the last row first), and the group
    count is the number of keys seen ([keys]). *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmTabFold WasmTabFoldDense WasmTabFoldPV WasmTabFoldP WasmTabFoldPCheck.
From OC Require GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Definition scan_body (z : Z) (kc v2 : nat) : list instr :=
  let z0 := if in_range z then z else 0 in
  let f0 := if in_range z then 1 else 2 in
  [ILocalGet lrow; ILocalGet 0; IRel I32 RLeU; IBrIf 1;
   ILocalGet lrow; IConst I32 24; IBin I32 BSub; ILocalSet lrow;
   ILocalGet lT; ILocalGet lrow; ILoad I64 None (N.of_nat (8 * kc)); ILocalGet lmin; IBin I64 BSub; IWrap;
   IConst I32 4; IBin I32 BShl; IBin I32 BAdd; ILocalTee ls;
   ILoad I32 None 8; ILocalTee lh; IEqz I32;
   IIf None
     [ILocalGet ls; IConst I64 z0; IStore I64 None 0;
      ILocalGet ls; IConst I32 f0; IStore I32 None 8;
      IConst I32 f0; ILocalSet lh;
      ILocalGet lm; IConst I32 1; IBin I32 BAdd; ILocalSet lm]
     [];
   ILocalGet lh; IConst I32 1; IRel I32 REq;
   IIf None
     [ILocalGet ls; ILoad I64 None 0; ILocalGet lrow; ILoad I64 None (N.of_nat (8 * v2)); IBin I64 BAdd;
      ILocalTee lx; IConst I64 (2 ^ 62); IBin I64 BAdd; IConst I64 63; IBin I64 BShrU; IEqz I64;
      IIf None [ILocalGet ls; ILocalGet lx; IStore I64 None 0]
        [ILocalGet ls; IConst I32 2; IStore I32 None 8]]
     [];
   IBr 0].

Lemma tfd_scan_eq : forall z kc v2,
  tfd_scan z kc v2 = [ILocalGet lend; ILocalSet lrow; IBlock None [ILoop None (scan_body z kc v2)]].
Proof. reflexivity. Qed.

(** A slot's state after some rows. *)
Definition sst (z : Z) (kc v2 : nat) (rows : list r3) (K : Z) : option (option Z) :=
  match krows kc rows K with [] => None | _ => Some (sfold z (kvals kc v2 rows K)) end.

Definition slot_ok (m : N -> byte) (T : Z) (j : nat) (st : option (option Z)) : Prop :=
  match st with
  | None => ld m (Z.to_N (T + Z.of_nat j * 16) + 8) 4 = 0
  | Some (Some s) => ld m (Z.to_N (T + Z.of_nat j * 16) + 8) 4 = 1 /\ ld m (Z.to_N (T + Z.of_nat j * 16) + 0) 8 = wrap I64 s
  | Some None => ld m (Z.to_N (T + Z.of_nat j * 16) + 8) 4 = 2
  end.

Lemma skipn_nth_cons : forall {A} (l : list A) i x, nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
Proof.
  induction l as [|y l IH]; intros [|i] x E; cbn [nth_error skipn] in *; try discriminate.
  - injection E as ->. reflexivity.
  - apply IH. exact E.
Qed.

Lemma sst_same : forall z kc v2 r rest K, key kc r = K ->
  sst z kc v2 (r :: rest) K =
    Some (match sfold z (kvals kc v2 rest K) with
          | Some a => if in_range (a + vb v2 r) then Some (a + vb v2 r) else None
          | None => None end).
Proof. intros z kc v2 r rest K H. unfold sst, kvals, krows. cbn [filter]. rewrite (proj2 (Z.eqb_eq _ _) H). reflexivity. Qed.

Lemma sst_other : forall z kc v2 r rest K, key kc r <> K -> sst z kc v2 (r :: rest) K = sst z kc v2 rest K.
Proof. intros z kc v2 r rest K H. unfold sst, kvals, krows. cbn [filter]. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma sfold_range : forall z bs a, sfold z bs = Some a -> in_range a = true.
Proof.
  intros z. induction bs as [|b bs IH]; intros a H; cbn [sfold] in H.
  - destruct (in_range z) eqn:E; [injection H as <-; exact E | discriminate].
  - destruct (sfold z bs) as [c|]; [| discriminate]. destruct (in_range (c + b)) eqn:E; [injection H as <-; exact E | discriminate].
Qed.

(** ** The number of groups *)

Lemma krows_nil_hask : forall kc rest K,
  match krows kc rest K with [] => 1%nat | _ => 0%nat end = if hask kc rest K then 0%nat else 1%nat.
Proof.
  intros kc rest K. unfold krows, hask. induction rest as [|x rest IH]; [reflexivity |].
  cbn [filter existsb]. destruct (key kc x =? K); [reflexivity | exact IH].
Qed.

Lemma filter_or_len : forall (h : Z -> bool) K0 l, NoDup l -> In K0 l ->
  length (filter (fun K => (K0 =? K) || h K) l) = (length (filter h l) + if h K0 then 0 else 1)%nat.
Proof.
  intros h K0 l. induction l as [|x l IH]; intros Nd Hin; [destruct Hin |].
  inversion Nd as [| ? ? Nx Nl]; subst. cbn [filter].
  destruct (Z.eqb_spec K0 x) as [<- | Ne].
  - cbn [orb length].
    assert (E : filter (fun K => (K0 =? K) || h K) l = filter h l).
    { apply filter_ext_in. intros y Hy. destruct (Z.eqb_spec K0 y); [subst; contradiction | reflexivity]. }
    rewrite E. destruct (h K0); cbn [length]; lia.
  - cbn [orb]. destruct Hin as [-> | Hin]; [contradiction |].
    pose proof (IH Nl Hin) as E. destruct (h x); cbn [length]; rewrite ?E; lia.
Qed.

Lemma zrange_nodup : forall lo s cap, NoDup (zrange lo s cap).
Proof.
  intros lo s cap. unfold zrange. apply FinFun.Injective_map_NoDup; [| apply seq_NoDup].
  intros a b E. lia.
Qed.

Lemma keys_cons_len : forall kc lo cap r rest, lo <= key kc r < lo + Z.of_nat cap ->
  length (keys kc lo cap (r :: rest)) =
    (length (keys kc lo cap rest) + match krows kc rest (key kc r) with [] => 1 | _ => 0 end)%nat.
Proof.
  intros kc lo cap r rest Hk. rewrite krows_nil_hask. unfold keys.
  replace (filter (hask kc (r :: rest)) (zrange lo 0 cap)) with
    (filter (fun K => (key kc r =? K) || hask kc rest K) (zrange lo 0 cap)) by reflexivity.
  apply filter_or_len; [apply zrange_nodup | apply zrange_in; cbn [Nat.add]; lia].
Qed.

Lemma keys_len_le : forall kc lo cap rows, (forall r, In r rows -> lo <= key kc r < lo + Z.of_nat cap) ->
  (length (keys kc lo cap rows) <= length rows)%nat.
Proof.
  intros kc lo cap. induction rows as [|r rows IH]; intros H.
  - unfold keys. assert (E : forall l, filter (hask kc []) l = []) by (induction l as [|x l IHl]; [reflexivity | exact IHl]).
    rewrite E. cbn. lia.
  - rewrite keys_cons_len by (apply H; left; reflexivity).
    specialize (IH (fun r' Hr' => H r' (or_intror Hr'))). cbn [length].
    destruct (krows kc rows (key kc r)); lia.
Qed.

Lemma slot_frame : forall T m m' j st,
    (forall x, (Z.to_N (T + Z.of_nat j * 16) <= x < Z.to_N (T + Z.of_nat j * 16) + 12)%N -> m' x = m x) ->
    slot_ok m T j st -> slot_ok m' T j st.
  Proof.
    intros T m m' j st H S.
    assert (L8 : ld m' (Z.to_N (T + Z.of_nat j * 16) + 8) 4 = ld m (Z.to_N (T + Z.of_nat j * 16) + 8) 4)
      by (apply GirWasmProof.ld_ext; intros x Hx; apply H; cbn [N.of_nat Pos.of_succ_nat] in Hx; lia).
    assert (L0 : ld m' (Z.to_N (T + Z.of_nat j * 16) + 0) 8 = ld m (Z.to_N (T + Z.of_nat j * 16) + 0) 8)
      by (apply GirWasmProof.ld_ext; intros x Hx; apply H; cbn [N.of_nat Pos.of_succ_nat] in Hx; lia).
    destruct st as [[s|]|]; cbn [slot_ok] in *; rewrite ?L8, ?L0; exact S.
  Qed.

Lemma In_skipn_ : forall {A} (l : list A) i x, In x (skipn i l) -> In x l.
Proof.
  intros A l. induction l as [|y l IH]; intros [|i] x H; cbn [skipn In] in H.
  - contradiction.
  - contradiction.
  - exact H.
  - right. exact (IH i x H).
Qed.

Section Scan.
  Variables (M : wmodule) (kc v2 : nat) (z : Z) (R : list r3) (ptr mn mx T : Z) (cap : nat) (g : list val) (m0 : mem).
  Hypothesis Hkc : (kc < 3)%nat.
  Hypothesis Hv2 : (v2 < 3)%nat.
  Hypothesis HR0 : rows_at (mem_bytes m0) ptr R.
  Hypothesis Hok : Forall rok R.
  Hypothesis Hp : 0 <= ptr.
  Hypothesis Hrows : ptr + 24 * Z.of_nat (length R) <= T.
  Hypothesis HT : 0 <= T.
  Hypothesis HTs : T + 16 * Z.of_nat cap <= Z.of_N (mem_size m0).
  Hypothesis HT32 : T + 16 * Z.of_nat cap < 2 ^ 32.
  Hypothesis Hmn : in_range mn = true.
  Hypothesis Hkeys : forall r, In r R -> mn <= key kc r < mn + Z.of_nat cap.
  Hypothesis Hn : Z.of_nat (length R) < 2 ^ 24.

  Definition scan_inv (mi : mem) (i : nat) : Prop :=
    mem_pages mi = mem_pages m0 /\ (forall x, (x < Z.to_N T)%N -> mem_bytes mi x = mem_bytes m0 x) /\
    forall j, (j < cap)%nat -> slot_ok (mem_bytes mi) T j (sst z kc v2 (skipn i R) (mn + Z.of_nat j)).


  Lemma inv_step : forall mi mi' i r st',
    nth_error R i = Some r -> scan_inv mi (S i) -> mem_pages mi' = mem_pages mi ->
    (forall x, (x < Z.to_N (T + (key kc r - mn) * 16) \/ Z.to_N (T + (key kc r - mn) * 16) + 12 <= x)%N ->
       mem_bytes mi' x = mem_bytes mi x) ->
    slot_ok (mem_bytes mi') T (Z.to_nat (key kc r - mn)) st' ->
    st' = sst z kc v2 (skipn i R) (key kc r) ->
    scan_inv mi' i.
  Proof.
    intros mi mi' i r st' Er [Pg [Sb Sl]] Pg' Hout Hsl Est.
    pose proof (Hkeys r (nth_error_In R i Er)) as Kr.
    split; [congruence |]. split.
    - intros x Hx. rewrite Hout by lia. apply Sb. exact Hx.
    - intros j Hj. destruct (Nat.eq_dec j (Z.to_nat (key kc r - mn))) as [->|Ne].
      + replace (mn + Z.of_nat (Z.to_nat (key kc r - mn))) with (key kc r) by lia. rewrite <- Est. exact Hsl.
      + rewrite (skipn_nth_cons R i r Er). rewrite sst_other by lia.
        apply (slot_frame T (mem_bytes mi)); [| apply Sl; exact Hj].
        intros x Hx. apply Hout. lia.
  Qed.

  Lemma scan_iter : forall run i r vi vm vk vh vs vx vout vmem vj vmx vend vprev mi,
    nth_error R i = Some r -> scan_inv mi (S i) -> 0 <= vm < 2 ^ 31 ->
    exists vh' vs' vx' mi', seq (step M run) (scan_body z kc v2)
      (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T vm (ptr + 24 * Z.of_nat (S i)) vk vh vs vx vout vmem vj
                    (wrap I64 mn) vmx vend vprev) g mi) [] =
      OBranch 0 (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T
                    (vm + match krows kc (skipn (S i) R) (key kc r) with [] => 1 | _ => 0 end)
                    (ptr + 24 * Z.of_nat i) vk vh' vs' vx' vout vmem vj (wrap I64 mn) vmx vend vprev) g mi') [] /\
      scan_inv mi' i.
  Proof.
    intros run i r vi vm vk vh vs vx vout vmem vj vmx vend vprev mi Er Inv Hvm.
    pose proof Inv as [Pg [Sb Sl]].
    pose proof (nth_lt R i r Er) as Hi.
    pose proof (Hkeys r (nth_error_In R i Er)) as Kr.
    destruct (proj1 (Forall_forall _ _) Hok r (nth_error_In R i Er)) as [R0 [R1 R2]].
    assert (Rk : in_range (key kc r) = true) by (unfold key; destruct kc as [|[|[|]]]; cbn [fld]; assumption || lia).
    assert (Rv : in_range (fld r v2) = true) by (destruct v2 as [|[|[|]]]; cbn [fld]; assumption || lia).
    pose proof (in_range_b _ Rk). pose proof (in_range_b _ Rv). pose proof (in_range_b _ Hmn).
    assert (HRi : rows_at (mem_bytes mi) ptr R).
    { intros i' r' E' j Hj. rewrite <- (HR0 i' r' E' j Hj). apply GirWasmProof.ld_ext. intros x Hx.
      apply Sb. pose proof (nth_lt R i' r' E'). lia. }
    pose proof (row_ld _ _ _ i r kc (ptr + 24 * Z.of_nat (S i) - 24) _ HRi Er Hkc Hp ltac:(lia) eq_refl) as Lk.
    pose proof (row_ld _ _ _ i r v2 (ptr + 24 * Z.of_nat (S i) - 24) _ HRi Er Hv2 Hp ltac:(lia) eq_refl) as Lv.
    set (j := Z.to_nat (key kc r - mn)).
    assert (Ej : Z.of_nat j = key kc r - mn) by (unfold j; lia).
    assert (Hj : (j < cap)%nat) by lia.
    pose proof (Sl j Hj) as S0. replace (mn + Z.of_nat j) with (key kc r) in S0 by lia.
    unfold sst in S0. set (rest := skipn (S i) R) in *.
    destruct (krows kc rest (key kc r)) as [|x xs] eqn:Ek.
    - (* the key's first row (from the end): flag 0 *)
      cbn [slot_ok] in S0. rewrite Ej in S0. unfold key in *.
      destruct (in_range z) eqn:Hz.
      + pose proof (in_range_b z Hz).
        unfold scan_body. cbv zeta. rewrite Hz. tf_red.
        destruct (in_range (z + fld r v2)) eqn:Hzb; tf_red.
        * do 4 eexists. split; [tf_fin |].
          apply (inv_step mi _ i r (Some (Some (z + fld r v2))) Er Inv); [reflexivity | | |].
          -- intros x0 Hx0. unfold key in Hx0. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
          -- cbn [slot_ok mem_bytes]. unfold key. fold j. rewrite Ej. tf_ld. split; reflexivity.
          -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
             unfold kvals, key. rewrite Ek. cbn [map sfold]. unfold vb. rewrite Hz, Hzb. reflexivity.
        * do 4 eexists. split; [tf_fin |].
          apply (inv_step mi _ i r (Some None) Er Inv); [reflexivity | | |].
          -- intros x0 Hx0. unfold key in Hx0. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
          -- cbn [slot_ok mem_bytes]. unfold key. fold j. rewrite Ej. tf_ld. reflexivity.
          -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
             unfold kvals, key. rewrite Ek. cbn [map sfold]. unfold vb. rewrite Hz, Hzb. reflexivity.
      + unfold scan_body. cbv zeta. rewrite Hz. tf_red.
        do 4 eexists. split; [tf_fin |].
        apply (inv_step mi _ i r (Some None) Er Inv); [reflexivity | | |].
        -- intros x0 Hx0. unfold key in Hx0. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
        -- cbn [slot_ok mem_bytes]. unfold key. fold j. rewrite Ej. tf_ld. reflexivity.
        -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
           unfold kvals, key. rewrite Ek. cbn [map sfold]. rewrite Hz. reflexivity.
    - (* a later row of the key *)
      cbn [slot_ok] in S0. destruct (sfold z (kvals kc v2 rest (key kc r))) as [a|] eqn:Ef.
      + cbn [slot_ok] in S0. destruct S0 as [S1 S2]. rewrite Ej in S1, S2. unfold key in *.
        pose proof (in_range_b a (sfold_range _ _ _ Ef)).
        unfold scan_body. cbv zeta. tf_red.
        destruct (in_range (a + fld r v2)) eqn:Hab; tf_red.
        * do 4 eexists. split; [tf_fin |].
          apply (inv_step mi _ i r (Some (Some (a + fld r v2))) Er Inv); [reflexivity | | |].
          -- intros x0 Hx0. unfold key in Hx0. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
          -- cbn [slot_ok mem_bytes]. unfold key. fold j. rewrite Ej. tf_ld. split; [exact S1 | reflexivity].
          -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
             unfold key, vb. rewrite Ef, Hab. reflexivity.
        * do 4 eexists. split; [tf_fin |].
          apply (inv_step mi _ i r (Some None) Er Inv); [reflexivity | | |].
          -- intros x0 Hx0. unfold key in Hx0. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
          -- cbn [slot_ok mem_bytes]. unfold key. fold j. rewrite Ej. tf_ld. reflexivity.
          -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
             unfold key, vb. rewrite Ef, Hab. reflexivity.
      + cbn [slot_ok] in S0. rewrite Ej in S0. unfold key in *.
        unfold scan_body. cbv zeta. tf_red.
        do 4 eexists. split; [tf_fin |].
        apply (inv_step mi mi i r (Some None) Er Inv); [reflexivity | | |].
        -- intros x0 Hx0. reflexivity.
        -- cbn [slot_ok]. unfold key. fold j. rewrite Ej. exact S0.
        -- rewrite (skipn_nth_cons R i r Er). fold rest. rewrite sst_same by reflexivity.
           unfold key. rewrite Ef. reflexivity.
  Qed.
  Lemma skipn_keys : forall i r, In r (skipn i R) -> mn <= key kc r < mn + Z.of_nat cap.
  Proof. intros i r H. apply Hkeys. exact (In_skipn_ R i r H). Qed.

  Lemma scan_loop : forall i vi vm vk vh vs vx vout vmem vj vmx vend vprev mi F,
    (i <= length R)%nat -> scan_inv mi i -> vm = Z.of_nat (length (keys kc mn cap (skipn i R))) -> (i < F)%nat ->
    exists vh' vs' vx' mf, step M (exec F M) (ILoop None (scan_body z kc v2))
      (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T vm (ptr + 24 * Z.of_nat i) vk vh vs vx vout vmem vj
                    (wrap I64 mn) vmx vend vprev) g mi) [] =
      OBranch 0 (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T (Z.of_nat (length (keys kc mn cap R))) ptr
                    vk vh' vs' vx' vout vmem vj (wrap I64 mn) vmx vend vprev) g mf) [] /\
      scan_inv mf 0.
  Proof.
    induction i as [|i IH]; intros vi vm vk vh vs vx vout vmem vj vmx vend vprev mi F Hi Inv Hvm HF.
    - exists vh, vs, vx, mi. split; [| exact Inv].
      cbn [step]. unfold scan_body at 1. tf_red. subst vm. cbn [skipn]. tf_fin.
    - destruct (nth_error R i) as [r|] eqn:Er; [| exfalso; apply nth_error_None in Er; lia].
      assert (Bv : (length (keys kc mn cap (skipn (S i) R)) <= length (skipn (S i) R))%nat)
        by (apply keys_len_le; apply skipn_keys).
      rewrite length_skipn in Bv.
      destruct (scan_iter (exec F M) i r vi vm vk vh vs vx vout vmem vj vmx vend vprev mi Er Inv ltac:(lia))
        as [vh1 [vs1 [vx1 [m1 [E1 Inv1]]]]].
      cbn [step]. rewrite E1. destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      assert (Hc : vm + match krows kc (skipn (S i) R) (key kc r) with [] => 1 | _ => 0 end =
                   Z.of_nat (length (keys kc mn cap (skipn i R)))).
      { rewrite (skipn_nth_cons R i r Er), keys_cons_len by (apply Hkeys; exact (nth_error_In R i Er)).
        subst vm. destruct (krows kc (skipn (S i) R) (key kc r)); lia. }
      rewrite Hc.
      destruct (IH vi _ vk vh1 vs1 vx1 vout vmem vj vmx vend vprev m1 F ltac:(lia) Inv1 eq_refl ltac:(lia))
        as [vh2 [vs2 [vx2 [m2 [E2 Inv2]]]]].
      exists vh2, vs2, vx2, m2. rewrite E2. split; [reflexivity | exact Inv2].
  Qed.

  (** The whole scan, from the zeroed slots. *)
  Lemma scan_run : forall F vi vr vk vh vs vx vout vmem vj vmx vprev,
    (forall j, (j < cap)%nat -> ld (mem_bytes m0) (Z.to_N (T + Z.of_nat j * 16) + 8) 4 = 0) ->
    (length R < F)%nat ->
    exists vh' vs' vx' mf, seq (step M (exec F M)) (tfd_scan z kc v2)
      (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T 0 vr vk vh vs vx vout vmem vj
                    (wrap I64 mn) vmx (ptr + 24 * Z.of_nat (length R)) vprev) g m0) [] =
      ONormal (mk_state (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T (Z.of_nat (length (keys kc mn cap R))) ptr
                    vk vh' vs' vx' vout vmem vj (wrap I64 mn) vmx (ptr + 24 * Z.of_nat (length R)) vprev) g mf) [] /\
      scan_inv mf 0.
  Proof.
    intros F vi vr vk vh vs vx vout vmem vj vmx vprev H0 HF.
    assert (Inv : scan_inv m0 (length R)).
    { split; [reflexivity |]. split; [intros; reflexivity |].
      intros j Hj. rewrite skipn_all. unfold sst, krows. cbn [filter slot_ok]. exact (H0 j Hj). }
    rewrite tfd_scan_eq. remember (ILoop None (scan_body z kc v2)) as LOOP eqn:HL.
    tf_red.
    destruct (scan_loop (length R) vi 0 vk vh vs vx vout vmem vj vmx (ptr + 24 * Z.of_nat (length R)) vprev m0 F
                ltac:(lia) Inv) as [vh' [vs' [vx' [mf [E Inv']]]]].
    { rewrite skipn_all. unfold keys. assert (E : forall l, filter (hask kc []) l = []) by (induction l as [|x l IHl]; [reflexivity | exact IHl]).
      rewrite E. reflexivity. }
    { lia. }
    rewrite <- HL in E.
    exists vh', vs', vx', mf. split; [| exact Inv'].
    match goal with |- context [step M (exec F M) LOOP (mk_state ?L g m0) []] =>
      replace L with (TL ptr (Z.of_nat (length R)) vi (Z.of_nat cap) T 0 (ptr + 24 * Z.of_nat (length R)) vk vh vs vx vout vmem vj
                    (wrap I64 mn) vmx (ptr + 24 * Z.of_nat (length R)) vprev) by tf_fin end.
    rewrite E. tf_red. reflexivity.
  Qed.
End Scan.
