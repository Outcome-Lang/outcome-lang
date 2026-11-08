(** * Carried state: writing the tables' headers ([tabs_out])

    [tabs_out kr kf j ts offs] takes the result record at local [kr]: for
    each component [i] (type [t], at offset [off]) it writes table
    [j + i]'s header. An array ([YA]) gives its (ptr, count, count); the
    carried table itself ([YRef]) must be at its own header (else a trap),
    which it leaves alone. Local [kf] is a flag ([tabs_out]'s own, unused
    by the proofs).

    [tabs_out_wp]: when every record slot it reads lies outside the headers
    it writes, the code ends with the memory changed only in those headers,
    each holding what [tabs_eff] says. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmCodec GirWasmTick Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmArith.
Import ListNotations.

Local Open Scope Z_scope.

(** What [tabs_out] leaves in memory [m'] (from [m]): component [i] at
    offset [off] of the record at [p] into header [j + i]. *)
Fixpoint tabs_eff (m m' : N -> byte) (p : N) (j : nat) (ts : list gty) (offs : list N) : Prop :=
  match ts, offs with
  | [], _ => True
  | t :: ts', off :: offs' =>
      match t with
      | YA _ => ld m' (tab_hdr j) 4 = ld m (p + off) 4 /\ ld m' (tab_hdr j + 4) 4 = ld m (p + off + 4) 4 /\
                ld m' (tab_hdr j + 8) 4 = ld m (p + off + 4) 4
      | YRef _ => ld m (p + off) 4 = Z.of_N (tab_hdr j) /\ (forall x, (tab_hdr j <= x < tab_hdr j + 16)%N -> m' x = m x)
      | _ => False
      end /\ tabs_eff m m' p (S j) ts' offs'
  | _, _ => False
  end.

(** The slots the code reads: 8 bytes at each array's offset, 4 at each
    table's. *)
Definition slot_size (t : gty) : N := match t with YA _ => 8 | _ => 4 end.

Lemma tab_hdr_S : forall j, tab_hdr (S j) = (tab_hdr j + 16)%N.
Proof. intros j. unfold tab_hdr, tab_base. lia. Qed.

Lemma tab_hdr_le : forall i j, (i <= j)%nat -> (tab_hdr i <= tab_hdr j)%N.
Proof. intros i j H. unfold tab_hdr, tab_base. lia. Qed.

Lemma lset_nth_same : forall ls k v, nth_error ls k = Some v -> lset ls k [v] = ls.
Proof.
  intros ls k v H. unfold lset. rewrite <- (firstn_skipn k ls) at 3. rewrite (skipn_nth_error ls k v H).
  cbn [length app]. replace (k + 1)%nat with (S k) by lia. reflexivity.
Qed.

Lemma lset_twice : forall ls k a b, (k < length ls)%nat -> lset (lset ls k [a]) k [b] = lset ls k [b].
Proof.
  intros ls k a b Hk. assert (Hk2 : (k < length (lset ls k [a]))%nat) by (rewrite lset1_length; exact Hk).
  apply nth_error_ext. intros i. destruct (Nat.eq_dec i k) as [-> | D].
  - rewrite (nth_error_lset1_same _ _ _ Hk2), (nth_error_lset1_same _ _ _ Hk). reflexivity.
  - rewrite (nth_error_lset1_other _ _ _ _ Hk2 D), !(nth_error_lset1_other _ _ _ _ Hk D). reflexivity.
Qed.

(** [tabs_eff] read against another starting memory that agrees on the
    slots and from the first header on. *)
Lemma tabs_eff_base : forall m0 m1 m2 p ts offs j, tabs_eff m1 m2 p j ts offs ->
  (forall i t off y, nth_error ts i = Some t -> nth_error offs i = Some off -> (p + off <= y < p + off + slot_size t)%N -> m1 y = m0 y) ->
  (forall x, (tab_hdr j <= x)%N -> m1 x = m0 x) ->
  tabs_eff m0 m2 p j ts offs.
Proof.
  intros m0 m1 m2 p. induction ts as [|t ts IH]; intros offs j H Hs Hh; [exact I |].
  destruct offs as [|off offs]; [destruct H |]. cbn [tabs_eff] in H |- *. destruct H as [H0 Hr]. split.
  - destruct t; try exact H0.
    + destruct H0 as [E0 [E4 E8]]. rewrite !(ld_ext m1 m0) in E0, E4, E8.
      * auto.
      * intros y Hy. apply (Hs 0%nat (YA t) off y eq_refl eq_refl). cbn [slot_size]. lia.
      * intros y Hy. apply (Hs 0%nat (YA t) off y eq_refl eq_refl). cbn [slot_size]. lia.
      * intros y Hy. apply (Hs 0%nat (YA t) off y eq_refl eq_refl). cbn [slot_size]. lia.
    + destruct H0 as [E0 U]. split.
      * rewrite <- E0. apply ld_ext. intros y Hy. symmetry. apply (Hs 0%nat (YRef t) off y eq_refl eq_refl). cbn [slot_size]. lia.
      * intros x Hx. rewrite U by exact Hx. apply Hh. lia.
  - apply IH; [exact Hr | |].
    + intros i t' off' y E1 E2 Hy. exact (Hs (S i) t' off' y E1 E2 Hy).
    + intros x Hx. apply Hh. rewrite tab_hdr_S in Hx. lia.
Qed.

Lemma wrap32_ld : forall m a, wrap I32 (ld m a 4) = ld m a 4.
Proof. intros m a. apply wrap_small. rewrite modulus32. apply ld4_range. Qed.

(** One word from the record into a header. *)
Lemma wp_copy4 : forall M run kr pz o h d rest s st P,
  lv s kr (V32 pz) -> 0 <= pz < 2 ^ 32 -> (Z.to_N pz + o + 4 <= mem_size (s_mem s))%N ->
  (h + d + 4 <= mem_size (s_mem s))%N -> Z.of_N h < 2 ^ 32 ->
  wp M run rest (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (h + d) (le_bytes 4 (ld (mem_bytes (s_mem s)) (Z.to_N pz + o) 4)))
                                    (mem_pages (s_mem s)))) st P ->
  wp M run (IConst I32 (Z.of_N h) :: ILocalGet kr :: ILoad I32 None o :: IStore I32 None d :: rest) s st P.
Proof.
  intros M run kr pz o h d rest s st P Kr Rp B1 B2 Hh W.
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap_small I32) by (rewrite modulus32; lia).
  apply wp_lget with (w := V32 pz); [exact Kr |].
  apply wp_load32; [exact Rp | exact B1 |].
  apply wp_store32; [lia | rewrite N2Z.id; exact B2 |].
  rewrite N2Z.id, wrap32_ld. exact W.
Qed.

(** The flag: [kf] or'ed with the value on the stack. *)
Lemma wp_flag' : forall M run kf zf x rest s st (P : state -> list val -> Prop),
  lv s kf (V32 zf) -> (forall z, wp M run rest (setl s kf (V32 z)) st P) ->
  wp M run (ILocalGet kf :: IBin I32 BOr :: ILocalSet kf :: rest) s (V32 x :: st) P.
Proof.
  intros M run kf zf x rest s st P Kf HP.
  apply wp_lget with (w := V32 zf); [exact Kf |].
  apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
  eapply (wp_lset' M run kf rest s st P _ (V32 zf) Kf); [reflexivity |]. apply HP.
Qed.

Lemma ld_write4_out : forall m a z b, (b + 4 <= a \/ a + 4 <= b)%N -> ld (write_bytes m a (le_bytes 4 z)) b 4 = ld m b 4.
Proof. intros m a z b H. apply ld_write_out. rewrite le_bytes_length. cbn. lia. Qed.

Lemma ld_write4 : forall m a z, 0 <= z < 2 ^ 32 -> ld (write_bytes m a (le_bytes 4 z)) a 4 = z.
Proof. intros m a z H. rewrite ld_write. rewrite Z.mod_small; [reflexivity | cbn; lia]. Qed.

Lemma write4_out : forall m a z x, (x < a \/ a + 4 <= x)%N -> write_bytes m a (le_bytes 4 z) x = m x.
Proof.
  intros m a z x H. pose proof (read_write_out m a (le_bytes 4 z) x 1) as R.
  rewrite le_bytes_length in R. cbn in R. specialize (R ltac:(lia)). injection R as R. exact R.
Qed.

Ltac msz := unfold mem_size in *; cbn [s_mem with_mem mem_pages] in *; lia.

(** An array component: its (ptr, count, count) into header [j]. *)
Lemma mem_with : forall s f p, mem_bytes (s_mem (with_mem s (mk_mem f p))) = f.
Proof. reflexivity. Qed.

Lemma pages_with : forall s f p, mem_pages (s_mem (with_mem s (mk_mem f p))) = p.
Proof. reflexivity. Qed.

Lemma tab_out_arr_wp : forall M run kr kf j te off rest s st P pz zf,
  lv s kr (V32 pz) -> lv s kf (V32 zf) -> 0 <= pz < 2 ^ 32 ->
  (Z.to_N pz + off + 8 <= mem_size (s_mem s))%N -> (tab_hdr j + 12 <= mem_size (s_mem s))%N -> Z.of_N (tab_hdr j) < 2 ^ 32 ->
  (Z.to_N pz + off + 8 <= tab_hdr j \/ tab_hdr j + 12 <= Z.to_N pz + off)%N ->
  (forall m' z, (forall x, (x < tab_hdr j \/ tab_hdr j + 12 <= x)%N -> m' x = mem_bytes (s_mem s) x) ->
     ld m' (tab_hdr j) 4 = ld (mem_bytes (s_mem s)) (Z.to_N pz + off) 4 ->
     ld m' (tab_hdr j + 4) 4 = ld (mem_bytes (s_mem s)) (Z.to_N pz + off + 4) 4 ->
     ld m' (tab_hdr j + 8) 4 = ld (mem_bytes (s_mem s)) (Z.to_N pz + off + 4) 4 ->
     wp M run rest (setl (with_mem s (mk_mem m' (mem_pages (s_mem s)))) kf (V32 z)) st P) ->
  forall code, tab_out kr kf j (YA te) off = Some code -> wp M run (code ++ rest) s st P.
Proof.
  intros M run kr kf j te off rest s st P pz zf Kr Kf Rp B1 B2 Hh D HP code Ec.
  cbv beta iota zeta delta [tab_out] in Ec. injection Ec as <-. cbn [app].
  apply (wp_copy4 M run kr pz off (tab_hdr j) 0 _ s st P Kr Rp ltac:(lia) ltac:(lia) Hh).
  apply (wp_copy4 M run kr pz (off + 4) (tab_hdr j) 4 _ _ st P); [exact Kr | exact Rp | msz | msz | exact Hh |].
  rewrite ?mem_with, ?pages_with.
  rewrite (ld_write4_out _ _ _ (Z.to_N pz + (off + 4))) by lia.
  apply (wp_copy4 M run kr pz (off + 4) (tab_hdr j) 8 _ _ st P); [exact Kr | exact Rp | msz | msz | exact Hh |].
  rewrite ?mem_with, ?pages_with.
  rewrite (ld_write4_out _ _ _ (Z.to_N pz + (off + 4))) by lia.
  rewrite (ld_write4_out _ _ _ (Z.to_N pz + (off + 4))) by lia.
  apply wp_cons. cbn [step exec_basic mkval].
  apply (wp_flag' M run kf zf _ rest _ st P); [exact Kf |].
  intros z. rewrite ?mem_with, ?pages_with. apply HP.
  - intros x Hx. rewrite !write4_out by lia. reflexivity.
  - rewrite !(ld_write4_out _ _ _ (tab_hdr j)) by lia. rewrite N.add_0_r. apply ld_write4, ld4_range.
  - rewrite (ld_write4_out _ _ _ (tab_hdr j + 4)) by lia.
    replace (Z.to_N pz + (off + 4))%N with (Z.to_N pz + off + 4)%N by lia. apply ld_write4, ld4_range.
  - replace (Z.to_N pz + (off + 4))%N with (Z.to_N pz + off + 4)%N by lia. apply ld_write4, ld4_range.
Qed.

(** The carried table itself: its header's address checked (else a trap). *)
Lemma tab_out_ref_wp : forall M run kr kf j te off rest s st P pz zf g1,
  lv s kr (V32 pz) -> lv s kf (V32 zf) -> 0 <= pz < 2 ^ 32 ->
  (Z.to_N pz + off + 4 <= mem_size (s_mem s))%N -> (tab_hdr j + 4 <= mem_size (s_mem s))%N -> Z.of_N (tab_hdr j) < 2 ^ 32 ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  (ld (mem_bytes (s_mem s)) (Z.to_N pz + off) 4 = Z.of_N (tab_hdr j) ->
   forall z, wp M run rest (setl s kf (V32 z)) st P) ->
  forall code, tab_out kr kf j (YRef te) off = Some code -> wp M run (code ++ rest) s st P.
Proof.
  intros M run kr kf j te off rest s st P pz zf g1 Kr Kf Rp B1 B2 Hh G1 HP code Ec.
  cbv beta iota zeta delta [tab_out] in Ec. injection Ec as <-. cbn [app].
  apply wp_lget with (w := V32 pz); [exact Kr |].
  apply wp_load32; [exact Rp | exact B1 |].
  apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap_small I32 (Z.of_N (tab_hdr j))) by (rewrite modulus32; lia).
  apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
  rewrite wrap32_ld, (wrap_small I32 (Z.of_N (tab_hdr j))) by (rewrite modulus32; lia).
  destruct (Z.eqb_spec (ld (mem_bytes (s_mem s)) (Z.to_N pz + off) 4) (Z.of_N (tab_hdr j))) as [E | E]; cbn [negb].
  - apply wp_if. rewrite if_wrap0. apply wp_nil. split; [reflexivity |].
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (wrap_small I32 (Z.of_N (tab_hdr j))) by (rewrite modulus32; lia).
    apply wp_load32; [lia | rewrite N2Z.id; lia |].
    apply wp_cons. cbn [step exec_basic]. rewrite G1.
    apply wp_cons. cbn [step exec_basic as_t eval_rel bool_val].
    apply (wp_flag' M run kf zf _ rest s st P Kf). apply HP. exact E.
  - apply wp_if. replace (wrap I32 1 =? 0) with false by reflexivity. apply wp_trap.
Qed.

Lemma tabs_out_wp : forall M run kr kf ts offs j rest s st P pz zf g1 code,
  tabs_out kr kf j ts offs = Some code ->
  lv s kr (V32 pz) -> lv s kf (V32 zf) -> kr <> kf -> 0 <= pz < 2 ^ 32 ->
  (tab_hdr (j + length ts) <= mem_size (s_mem s))%N -> Z.of_N (tab_hdr (j + length ts)) < 2 ^ 32 ->
  nth_error (s_globals s) 1 = Some (V32 g1) ->
  (forall i t off, nth_error ts i = Some t -> nth_error offs i = Some off ->
     (Z.to_N pz + off + slot_size t <= mem_size (s_mem s))%N /\
     (Z.to_N pz + off + slot_size t <= tab_hdr j \/ tab_hdr (j + length ts) <= Z.to_N pz + off)%N) ->
  (forall s', s_globals s' = s_globals s -> mem_pages (s_mem s') = mem_pages (s_mem s) ->
     (exists z, s_locals s' = lset (s_locals s) kf [V32 z]) ->
     (forall x, (x < tab_hdr j \/ tab_hdr (j + length ts) <= x)%N -> mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) ->
     tabs_eff (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) (Z.to_N pz) j ts offs ->
     wp M run rest s' st P) ->
  wp M run (code ++ rest) s st P.
Proof.
  intros M run kr kf. induction ts as [|t ts IH]; intros offs j rest s st P pz zf g1 code Ec Kr Kf Dk Rp Bm Bh G1 Hs HP.
  - cbn in Ec. injection Ec as <-. cbn [app]. apply HP; try reflexivity; try exact I; try (intros; reflexivity).
    exists zf. symmetry. apply lset_nth_same. exact Kf.
  - destruct offs as [|off offs]; [cbn in Ec; discriminate |].
    cbn [tabs_out] in Ec.
    destruct (tab_out kr kf j t off) as [a|] eqn:Ea; [| discriminate].
    destruct (tabs_out kr kf (S j) ts offs) as [b|] eqn:Eb; [| discriminate].
    injection Ec as <-. rewrite <- app_assoc.
    cbn [length] in Bm, Bh, Hs, HP.
    assert (Hj : (tab_hdr j + 16 <= tab_hdr (j + S (length ts)))%N) by (unfold tab_hdr, tab_base; lia).
    destruct (Hs 0%nat t off eq_refl eq_refl) as [S0 D0].
    assert (Hs' : forall i t' off', nth_error ts i = Some t' -> nth_error offs i = Some off' ->
              (Z.to_N pz + off' + slot_size t' <= mem_size (s_mem s))%N /\
              (Z.to_N pz + off' + slot_size t' <= tab_hdr (S j) \/ tab_hdr (S j + length ts) <= Z.to_N pz + off')%N).
    { intros i t' off' E1 E2. destruct (Hs (S i) t' off' E1 E2) as [B D]. split; [exact B |].
      replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. rewrite tab_hdr_S. lia. }
    destruct t as [| | | | | ts0 | a0 b0 | t0 | te | t1 | te | tys0]; cbn in Ea; try discriminate.
    + (* an array *)
      cbn [slot_size] in S0, D0.
      apply (tab_out_arr_wp M run kr kf j te off _ s st P pz zf Kr Kf Rp ltac:(lia) ltac:(lia) ltac:(unfold tab_hdr, tab_base in *; lia)
               ltac:(lia)); [| exact Ea].
      intros m' z Agr L0 L4 L8.
      set (s1 := setl (with_mem s (mk_mem m' (mem_pages (s_mem s)))) kf (V32 z)).
      assert (Kf' : lv (with_mem s (mk_mem m' (mem_pages (s_mem s)))) kf (V32 zf)) by exact Kf.
      assert (Mem1 : mem_bytes (s_mem s1) = m') by reflexivity.
      apply (IH offs (S j) rest s1 st P pz z g1 b Eb).
      * unfold s1, lv. rewrite setl_ne with (w := V32 zf) by (try exact Kf'; auto). exact Kr.
      * eapply lv_setl_same. exact Kf'.
      * exact Dk.
      * exact Rp.
      * replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. unfold s1. rewrite setl_mem. exact Bm.
      * replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. exact Bh.
      * unfold s1. rewrite setl_globals. exact G1.
      * intros i t' off' E1 E2. destruct (Hs' i t' off' E1 E2) as [B D]. split; [unfold s1; rewrite setl_mem; exact B | exact D].
      * intros s' Gl Pg [z' Lz] Ag Te. apply HP.
        { rewrite Gl. unfold s1. rewrite setl_globals. reflexivity. }
        { rewrite Pg. unfold s1. rewrite setl_mem. reflexivity. }
        { exists z'. rewrite Lz. unfold s1, setl. cbn [s_locals with_locals with_mem].
          rewrite lset_twice by (eapply lv_length; exact Kf). reflexivity. }
        { intros x Hx. rewrite Ag by (rewrite tab_hdr_S; replace (S j + length ts)%nat with (j + S (length ts))%nat by lia; lia).
          rewrite Mem1. apply Agr. lia. }
        { cbn [tabs_eff]. split.
          - rewrite Mem1 in Te.
            assert (Ae : forall q, (q + 4 <= tab_hdr (S j))%N -> ld (mem_bytes (s_mem s')) q 4 = ld m' q 4).
            { intros q Ha. apply ld_ext. intros y Hy. apply Ag. left. lia. }
            rewrite !Ae by (rewrite tab_hdr_S; lia). split; [exact L0 |]. split; [exact L4 | exact L8].
          - rewrite Mem1 in Te. apply (tabs_eff_base _ m' _ _ _ _ _ Te).
            + intros i t' off' y E1 E2 Hy. apply Agr. destruct (Hs (S i) t' off' E1 E2) as [_ D]. lia.
            + intros x Hx. apply Agr. rewrite tab_hdr_S in Hx. lia. }
    + (* the carried table *)
      cbn [slot_size] in S0, D0.
      apply (tab_out_ref_wp M run kr kf j te off _ s st P pz zf g1 Kr Kf Rp ltac:(lia) ltac:(lia)
               ltac:(unfold tab_hdr, tab_base in *; lia) G1); [| exact Ea].
      intros E z.
      set (s1 := setl s kf (V32 z)).
      apply (IH offs (S j) rest s1 st P pz z g1 b Eb).
      * unfold s1, lv. rewrite setl_ne with (w := V32 zf) by (try exact Kf; auto). exact Kr.
      * eapply lv_setl_same. exact Kf.
      * exact Dk.
      * exact Rp.
      * unfold s1. rewrite setl_mem. replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. exact Bm.
      * replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. exact Bh.
      * unfold s1. rewrite setl_globals. exact G1.
      * intros i t' off' E1 E2. destruct (Hs' i t' off' E1 E2) as [B D]. split; [unfold s1; rewrite setl_mem; exact B | exact D].
      * intros s' Gl Pg [z' Lz] Ag Te. unfold s1 in *. rewrite setl_mem in Ag, Te, Pg. rewrite setl_globals in Gl. apply HP.
        { exact Gl. }
        { exact Pg. }
        { exists z'. rewrite Lz. unfold setl. cbn [s_locals with_locals].
          rewrite lset_twice by (eapply lv_length; exact Kf). reflexivity. }
        { intros x Hx. apply Ag. rewrite tab_hdr_S. replace (S j + length ts)%nat with (j + S (length ts))%nat by lia. lia. }
        { cbn [tabs_eff]. split; [split; [exact E |] | exact Te].
          intros x Hx. apply Ag. rewrite tab_hdr_S. lia. }
Qed.
