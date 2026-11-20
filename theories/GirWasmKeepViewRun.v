(** * The keep-view epilogue run ([GirWasmKeepView.cstep_v])

    [cstep_v]'s epilogue first decides every array result's low-water word
    ([keep_lows]): the count when the header's row pointer is the one
    saved at the step's start and its count is at most the word, else 0;
    then it runs [cstep]'s keep on the result types with no array left
    ([map no_ya tgs]: no further reset).

    [lows_wp]: the decisions only write those words ([lows_mem]).
    [keep_view_wp]: from [cstep]'s keep boundary (the facts
    [GirWasmCarriedKeepRun.keep_all_wp] takes, at the suffix's memory
    [m0]) and, for an array result on its own step-start rows, the
    step-start fact [lwfY] (the strings of its rows start below global 1
    or end there), the whole epilogue gives [keep_all_wp]'s postcondition
    [tabI] at [lows_mem m0]: the same keep run, on tables whose low-water
    words were decided first. [lows_mem m0] agrees with [m0] but on those
    words ([lows_out]), so the facts [keep_results] reads from [tabI]
    carry over. On flat schemas, as [keep_all_wp]. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Static Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmFoot
  GirWasmFootUnion GirWasmTick GirWasmCarried GirWasmCarriedLayout GirWasmCarriedFoot GirWasmCarriedHdr
  GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedKeep GirWasmCarriedMove GirWasmCarriedLoadOwn
  GirWasmCarriedScan GirWasmFootUnion3 GirWasmCarriedRowPatch GirWasmSim GirWasmCarriedKeepMem
  GirWasmCarriedKeepTrack GirWasmLoop GirWasmLoopSim GirWasmArith GirWasmTickOut GirWasmFrag
  GirWasmCarriedTab GirWasmCarriedKeepRun GirWasmCarriedCounts GirWasmKeepView.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The decided words *)

(** Table [j]'s decided low-water word, from its header in [m] and its
    saved row pointer [sp]. *)
Definition lowv (sp : Z) (m : N -> byte) (j : nat) : Z :=
  if Z.eqb (ld m (tab_hdr j) 4) sp && Z.leb (ld m (tab_hdr j + 4) 4) (ld m (tab_hdr j + 12) 4)
  then ld m (tab_hdr j + 4) 4 else 0%Z.

(** The memory after [keep_lows j kps tgs]: each array result's word
    written, in order; [P k] is table [k]'s saved pointer. *)
Fixpoint lows_mem (P : nat -> Z) (m : N -> byte) (j : nat) (tgs : list gty) : N -> byte :=
  match tgs with
  | t :: tgs' =>
      lows_mem P (if isYA t then write_bytes m (tab_hdr j + 12) (le_bytes 4 (lowv (P j) m j)) else m) (S j) tgs'
  | [] => m
  end.

Lemma lowv_range : forall sp m j, (0 <= lowv sp m j < 2 ^ 32)%Z.
Proof.
  intros sp m j. unfold lowv. destruct (_ && _); [apply ld4_range | lia].
Qed.

Lemma hdr_w12_apart : forall j k x, tab_hdr k <= x < tab_hdr k + 12 \/ (k <> j /\ tab_hdr k <= x < tab_hdr k + 16) ->
  x < tab_hdr j + 12 \/ tab_hdr j + 12 + 4 <= x.
Proof.
  intros j k x [H | [Ne H]].
  - destruct (Nat.lt_ge_cases k j) as [Lt | Ge].
    + pose proof (tab_hdr_le (S k) j ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
    + destruct (Nat.eq_dec k j) as [-> | Ne]; [lia |].
      pose proof (tab_hdr_le (S j) k ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
  - destruct (Nat.lt_ge_cases k j) as [Lt | Ge].
    + pose proof (tab_hdr_le (S k) j ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
    + pose proof (tab_hdr_le (S j) k ltac:(lia)) as L. rewrite tab_hdr_S in L. lia.
Qed.

(** Where [lows_mem] differs from [m]: only the fourth words of the
    headers [j], [j + 1], ... *)
Definition w12 (j n : nat) (x : N) : Prop :=
  exists k, (j <= k < j + n)%nat /\ tab_hdr k + 12 <= x < tab_hdr k + 16.

Lemma lows_out : forall P tgs j m x, ~ w12 j (List.length tgs) x -> lows_mem P m j tgs x = m x.
Proof.
  intros P. induction tgs as [|t tgs IH]; intros j m x Hx; [reflexivity |].
  cbn [lows_mem]. rewrite IH.
  - destruct (isYA t); [| reflexivity]. apply write4_out.
    destruct (N.lt_ge_cases x (tab_hdr j + 12)) as [L | G]; [left; exact L |].
    destruct (N.lt_ge_cases x (tab_hdr j + 12 + 4)) as [L | G2]; [| right; exact G2].
    exfalso. apply Hx. exists j. cbn [List.length]. split; [lia | lia].
  - intros [k [Hk Hx']]. apply Hx. exists k. cbn [List.length]. split; [lia | exact Hx'].
Qed.

(** The headers' first three words are kept. *)
Lemma lows_hdr : forall P tgs j m k x, tab_hdr k <= x < tab_hdr k + 12 -> lows_mem P m j tgs x = m x.
Proof.
  intros P tgs j m k x Hx. apply lows_out. intros [k' [_ Hk']].
  destruct (hdr_w12_apart k' k x (or_introl Hx)); lia.
Qed.

(** A header outside the written range is kept whole. *)
Lemma lows_hdr_out : forall P tgs j m k x, (k < j \/ j + List.length tgs <= k)%nat ->
  tab_hdr k <= x < tab_hdr k + 16 -> lows_mem P m j tgs x = m x.
Proof.
  intros P tgs j m k x Hk Hx. apply lows_out. intros [k' [Hk' Hx']].
  assert (Ne : k <> k') by lia.
  destruct (hdr_w12_apart k' k x (or_intror (conj Ne Hx))); lia.
Qed.

(** The word of an array result in the range is its decision on [m] (the
    decisions before it wrote other headers' fourth words only). *)
Lemma lows_word : forall P tgs j m k t, nth_error tgs (k - j) = Some t -> (j <= k)%nat ->
  ld (lows_mem P m j tgs) (tab_hdr k + 12) 4 =
  if isYA t then lowv (P k) m k else ld m (tab_hdr k + 12) 4.
Proof.
  intros P. induction tgs as [|t0 tgs IH]; intros j m k t Ek Hk.
  - destruct (k - j)%nat; discriminate.
  - cbn [lows_mem]. destruct (Nat.eq_dec k j) as [-> | Ne].
    + rewrite Nat.sub_diag in Ek. injection Ek as <-.
      assert (Keep : forall m', ld (lows_mem P m' (S j) tgs) (tab_hdr j + 12) 4 = ld m' (tab_hdr j + 12) 4).
      { intros m'. apply ld_ext. intros x Hx. apply (lows_hdr_out P tgs (S j) m' j x); [lia | lia]. }
      rewrite Keep. destruct (isYA t0); [| reflexivity]. apply ld_write4. apply lowv_range.
    + assert (Ek' : nth_error tgs (k - S j) = Some t).
      { replace (k - j)%nat with (S (k - S j)) in Ek by lia. exact Ek. }
      rewrite (IH (S j) _ k t Ek' ltac:(lia)).
      assert (Same : forall z, (forall x, tab_hdr k <= x < tab_hdr k + 16 ->
        (if isYA t0 then write_bytes m (tab_hdr j + 12) (le_bytes 4 z) else m) x = m x)).
      { intros z x Hx. destruct (isYA t0); [| reflexivity]. apply write4_out.
        destruct (hdr_w12_apart j k x (or_intror (conj Ne Hx))); lia. }
      assert (Ld : forall a, tab_hdr k <= a -> a + 4 <= tab_hdr k + 16 ->
        ld (if isYA t0 then write_bytes m (tab_hdr j + 12) (le_bytes 4 (lowv (P j) m j)) else m) a 4 = ld m a 4).
      { intros a L1 L2. apply ld_ext. intros x Hx. apply Same. lia. }
      destruct (isYA t); [| apply Ld; lia].
      unfold lowv. rewrite !Ld by lia. reflexivity.
Qed.

(** ** The decisions' code *)

Section Lows.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (P : nat -> Z).
  Hypothesis HP : forall k, (0 <= P k < 2 ^ 32)%Z.

  Lemma keep_low_wp : forall j kp0 rest s st Q,
    tab_hdr j + 16 <= mem_size (s_mem s) -> tab_hdr j + 16 < 2 ^ 32 -> lv s kp0 (V32 (P j)) ->
    wp M run rest (with_mem s (mk_mem (write_bytes (mem_bytes (s_mem s)) (tab_hdr j + 12)
      (le_bytes 4 (lowv (P j) (mem_bytes (s_mem s)) j))) (mem_pages (s_mem s)))) st Q ->
    wp M run (keep_low j kp0 ++ rest) s st Q.
  Proof.
    intros j kp0 rest s st Q Hm H32 Kp W.
    set (m := mem_bytes (s_mem s)) in *.
    assert (Rj : (0 <= Z.of_N (tab_hdr j) < 2 ^ 32)%Z) by lia.
    unfold keep_low. cbn [app].
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
    apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id, N.add_0_r.
    apply (wp_lget' M run kp0 _ s _ Q (V32 (P j)) Kp).
    apply wp_cons. cbn [step exec_basic as_t eval_rel].
    rewrite !(GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; first [apply HP | apply ld4_range]).
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
    apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
    apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
    apply wp_cons. cbn [step exec_basic as_t eval_rel].
    rewrite !(GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; apply ld4_range).
    apply wp_cons. cbn [step exec_basic as_t eval_bin bool_val mkval].
    fold m in W |- *.
    set (pz := ld m (tab_hdr j) 4) in *. set (cz := ld m (tab_hdr j + 4) 4) in *.
    set (wz := ld m (tab_hdr j + 12) 4) in *.
    assert (Ew : lowv (P j) m j = if Z.eqb pz (P j) && Z.leb cz wz then cz else 0%Z) by reflexivity.
    rewrite Ew in W.
    assert (Cr : (0 <= cz < 2 ^ 32)%Z) by apply ld4_range.
    destruct (Z.eqb pz (P j)) eqn:Ep; destruct (Z.ltb_spec wz cz) as [Lt | Ge]; cbn [negb Z.lor].
    - (* the same rows, more of them: 0 *)
      replace (cz <=? wz)%Z with false in W by (symmetry; apply Z.leb_gt; lia). cbn [andb] in W.
      apply wp_if. cbn [Z.eqb wrap modulus width]. change (1 mod 2 ^ 32)%Z with 1%Z. cbn [Z.eqb].
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
      apply wp_store32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
      apply wp_nil. split; [reflexivity | exact W].
    - (* the saved rows, no more of them: the count *)
      replace (cz <=? wz)%Z with true in W by (symmetry; apply Z.leb_le; lia). cbn [andb] in W.
      apply wp_if. change (wrap I32 0 =? 0)%Z with true.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
      apply wp_store32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
      rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Cr).
      apply wp_nil. split; [reflexivity | exact W].
    - (* other rows: 0 *)
      cbn [andb] in W.
      apply wp_if. cbn [Z.lor]. change (wrap I32 1 =? 0)%Z with false.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
      apply wp_store32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
      apply wp_nil. split; [reflexivity | exact W].
    - cbn [andb] in W.
      apply wp_if. cbn [Z.lor]. change (wrap I32 1 =? 0)%Z with false.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
      apply wp_store32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id. change (wrap I32 0) with 0%Z.
      apply wp_nil. split; [reflexivity | exact W].
  Qed.
End Lows.

Section LowsRun.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (P : nat -> Z).
  Hypothesis HP : forall k, (0 <= P k < 2 ^ 32)%Z.

  Lemma keep_lows_wp : forall tgs j kps rest s st Q,
    List.length kps = List.length tgs ->
    (forall i kp0, nth_error kps i = Some kp0 -> lv s kp0 (V32 (P (j + i)%nat))) ->
    tab_hdr (j + List.length tgs) <= mem_size (s_mem s) -> tab_hdr (j + List.length tgs) < 2 ^ 32 ->
    wp M run rest (with_mem s (mk_mem (lows_mem P (mem_bytes (s_mem s)) j tgs) (mem_pages (s_mem s)))) st Q ->
    wp M run (keep_lows j kps tgs ++ rest) s st Q.
  Proof.
    induction tgs as [|t tgs IH]; intros j kps rest s st Q Lk Kv Hm H32 W.
    - destruct kps; [| discriminate]. cbn [keep_lows app lows_mem] in *.
      destruct s as [l g [mb pg]]. exact W.
    - destruct kps as [|kp0 kps]; [discriminate |]. injection Lk as Lk.
      cbn [keep_lows]. rewrite <- app_assoc.
      assert (Hj : tab_hdr j + 16 <= tab_hdr (j + List.length (t :: tgs))).
      { rewrite <- tab_hdr_S. apply tab_hdr_le. cbn [List.length]. lia. }
      assert (K0 : lv s kp0 (V32 (P j))).
      { replace (P j) with (P (j + 0)%nat) by (rewrite Nat.add_0_r; reflexivity). exact (Kv 0%nat kp0 eq_refl). }
      assert (Kv' : forall s', s_locals s' = s_locals s ->
        forall i kp1, nth_error kps i = Some kp1 -> lv s' kp1 (V32 (P (S j + i)%nat))).
      { intros s' El i kp1 Ei. unfold lv. rewrite El.
        replace (S j + i)%nat with (j + S i)%nat by lia. exact (Kv (S i) kp1 Ei). }
      assert (Hb : forall s', mem_size (s_mem s') = mem_size (s_mem s) ->
        tab_hdr (S j + List.length tgs) <= mem_size (s_mem s') /\ tab_hdr (S j + List.length tgs) < 2 ^ 32).
      { intros s' Es. rewrite Es. replace (S j + List.length tgs)%nat with (j + List.length (t :: tgs))%nat
          by (cbn [List.length]; lia). split; assumption. }
      destruct t; cbn [app isYA lows_mem] in *;
        try (destruct (Hb s eq_refl) as [B1 B2]; exact (IH (S j) kps rest s st Q Lk (Kv' s eq_refl) B1 B2 W)).
      apply (keep_low_wp M run P HP j kp0 _ s st Q ltac:(lia) ltac:(lia) K0).
      set (s1 := with_mem s _).
      destruct (Hb s1 eq_refl) as [B1 B2].
      exact (IH (S j) kps rest s1 st Q Lk (Kv' s1 eq_refl) B1 B2 W).
  Qed.
End LowsRun.

(** ** Facts the decisions keep *)

Lemma ctab_count : forall m lim j tys l, ctab m lim j tys l -> ld m (tab_hdr j + 4) 4 = Z.of_nat (List.length l).
Proof.
  intros m lim j tys l H. unfold ctab in H. cbn [rflat hdr] in H.
  destruct H as [_ [_ [_ [_ [_ [[Ec _] _]]]]]]. rewrite N2Z.id in Ec. exact Ec.
Qed.

Lemma deep_keeps_flat : forall j kf sts, forallb (forallb flat_col) sts = true -> deep_keeps j kf sts = [].
Proof.
  intros j kf sts. revert j. induction sts as [|tys sts IH]; intros j H; [reflexivity |].
  cbn [forallb] in H. apply andb_true_iff in H as [H1 H2]. cbn [deep_keeps]. rewrite H1, IH by exact H2. reflexivity.
Qed.

Lemma isYA_no_ya : forall t, isYA (no_ya t) = false.
Proof. intros []; reflexivity. Qed.

Section View.
Variables (M : wmodule) (sts : list (list ty)) (tgs : list gty) (rows : list (list gv))
  (outtys : list (list ty)) (rd : list (list (list value))) (hp h g1 b : N) (m0 : N -> byte).
Variables (P : nat -> Z) (kps : list nat).
Local Notation HB := (heap_base (List.length sts)).
Local Notation m1 := (lows_mem P m0 0 tgs).

Hypothesis Flat : forallb (forallb flat_col) sts = true.
Hypothesis G1hp : g1 <= hp.
Hypothesis HBg1 : HB <= g1.
Hypothesis Bnds : g1 <= b /\ b <= hp /\ hp < 2 ^ 32.
Hypothesis Pos : forall k tk, nth_error sts k = Some tk -> cend m0 k tk <= g1 \/ b <= cbuf m0 k.
Hypothesis CapH0 : forall k tk, nth_error sts k = Some tk ->
  outs tab_base HB (cbuf m0 k) (cend m0 k tk - cbuf m0 k).
Hypothesis CapD0 : forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
  outs (cbuf m0 i) (cend m0 i ti) (cbuf m0 j) (cend m0 j tj - cbuf m0 j).
Variables (kp ke ks kl kd kf kq : nat).
Hypothesis Nd : NoDup [0%nat; kp; ke; ks; kl; kd; kf; kq].
Variables (G0 : list val) (pg : N).
Hypothesis HG1 : nth_error G0 1 = Some (V32 (Z.of_N g1)).
Hypothesis Hpg : hp <= pg * page_size.
Hypothesis Hsz : forall k tk, nth_error sts k = Some tk -> msize (tab_ty tk) < 2 ^ 32.
Hypothesis Hlen : List.length rows = List.length sts.
Hypothesis Hlen' : List.length tgs = List.length sts.
Hypothesis HP : forall k, (0 <= P k < 2 ^ 32)%Z.
Hypothesis Hkps : List.length kps = List.length tgs.

(** An array result on its own step-start rows (its header's row pointer
    is the saved one, its count at most the low-water word): their strings
    start below global 1 or end there. *)
Definition lwfY (m : N -> byte) (k : nat) (tk : list ty) (n : nat) (tg : gty) : Prop :=
  isYA tg = true -> ld m (tab_hdr k) 4 = P k -> (Z.of_nat n <= ld m (tab_hdr k + 12) 4)%Z ->
  cbuf m k < g1 -> forall i o, (i < n)%nat -> In o (str_offs tk) ->
    pstart m k tk i o < g1 \/ pend m k tk i o <= g1.

Lemma w12_heads : forall x, x < tab_base \/ HB <= x -> ~ w12 0 (List.length tgs) x.
Proof.
  intros x Hx [k [Hk Hx']]. rewrite Hlen' in Hk.
  pose proof (tab_hdr_le (S k) (List.length sts) ltac:(lia)) as L. rewrite tab_hdr_S in L.
  unfold heap_base, tab_hdr, tab_base in *. lia.
Qed.

Lemma m1_agree : agree_union tab_base HB tab_base HB hp m0 m1.
Proof. intros x _ Hx _. apply lows_out. apply w12_heads. exact Hx. Qed.

Lemma m1_hdr : forall k x, tab_hdr k <= x < tab_hdr k + 12 -> m1 x = m0 x.
Proof. intros k x Hx. exact (lows_hdr P tgs 0 m0 k x Hx). Qed.

Lemma m1_cbuf : forall k, cbuf m1 k = cbuf m0 k.
Proof. intros k. unfold cbuf, ldN. f_equal. apply ld_ext. intros x Hx. apply (m1_hdr k). lia. Qed.

Lemma m1_cend : forall k tk, cend m1 k tk = cend m0 k tk.
Proof.
  intros k tk. unfold cend. rewrite m1_cbuf. f_equal. f_equal. f_equal.
  apply ld_ext. intros x Hx. apply (m1_hdr k). lia.
Qed.

(** Switching the capacities' memory: they are the same in [m1]. *)
Lemma tabF_m1 : forall lo st m j tj rj, tabF sts hp g1 b m0 lo st m j tj rj -> tabF sts hp g1 b m1 lo st m j tj rj.
Proof.
  intros lo st m j tj rj (A & B & C & D). split; [exact A |]. split; [exact B |]. split; [exact C |].
  intros k tk Ek Nk. rewrite m1_cbuf, m1_cend. exact (D k tk Ek Nk).
Qed.

Lemma outsF_m1 : forall m, outsF sts outtys rd hp h g1 b m0 m -> outsF sts outtys rd hp h g1 b m1 m.
Proof.
  intros m [Len O]. split; [exact Len |]. intros i ts rs Et Er.
  destruct (O i ts rs Et Er) as (Ib & Oh & Og & Oc & l & Fh & Fg & Fc & Eu).
  split; [exact Ib |]. split; [exact Oh |]. split; [exact Og |].
  split; [intros k tk Ek; rewrite m1_cbuf, m1_cend; exact (Oc k tk Ek) |].
  exists l. split; [exact Fh |]. split; [exact Fg |].
  split; [intros k tk Ek; rewrite m1_cbuf, m1_cend; exact (Fc k tk Ek) | exact Eu].
Qed.

Lemma dataF_m1 : forall m, dataF M sts g1 m0 m -> dataF M sts g1 m1 m.
Proof.
  intros m D. eapply Forall_impl; [| exact D]. intros d [A [B C]].
  split; [exact A |]. split; [exact B |]. intros k tk Ek. rewrite m1_cbuf, m1_cend. exact (C k tk Ek).
Qed.

(** A table's ownership facts across the decisions. *)
Lemma own_m1 : forall st lo k tk rk, nth_error sts k = Some tk ->
  ownF sts hp g1 b m0 st lo m0 k tk rk -> ownF sts hp g1 b m1 st lo m1 k tk rk.
Proof.
  intros st lo k tk rk Ek [[Hh [Hg [Hu Hc]]] Pl].
  assert (Fl : forallb flat_col tk = true) by exact (proj1 (forallb_forall _ sts) Flat tk (nth_error_In _ _ Ek)).
  assert (Y : yfree (tab_ty tk) = true) by exact (tab_ty_yfree tk Fl).
  pose proof m1_agree as Ag.
  assert (Hd : forall x, tab_hdr k <= x < tab_hdr k + 12 -> m1 x = m0 x) by (intros x Hx; exact (m1_hdr k x Hx)).
  split; [apply tabF_m1; split |].
  - exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hh).
  - split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hg) |].
    split; [exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh Hu) |].
    intros k' tk' Ek' Nk. exact (ctabF_union3 _ _ _ _ _ _ _ _ _ _ _ _ Y Ag Hd Hh Hh (Hc k' tk' Ek' Nk)).
  - apply (payloads_transfer m0 m1 k tk (List.length rk) Hd); [| exact Pl].
    intros i o Hi Ho. exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh Ag Hi Ho).
Qed.

(** A table's string fields, through the decisions. *)
Lemma fields_m1 : forall st lo k tk rk, ownF sts hp g1 b m0 st lo m0 k tk rk ->
  forall i o, (i < List.length rk)%nat -> In o (str_offs tk) ->
    ld m1 (fld m1 k tk i o) 4 = ld m0 (fld m0 k tk i o) 4 /\
    ld m1 (fld m1 k tk i o + 4) 4 = ld m0 (fld m0 k tk i o + 4) 4.
Proof.
  intros st lo k tk rk [[Hh _] _] i o Hi Ho.
  assert (Ef : fld m1 k tk i o = fld m0 k tk i o) by (unfold fld; rewrite m1_cbuf; reflexivity).
  rewrite Ef. exact (ctabF_fields_same _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh m1_agree Hi Ho).
Qed.

Lemma pse_m1 : forall st lo k tk rk, ownF sts hp g1 b m0 st lo m0 k tk rk ->
  forall i o, (i < List.length rk)%nat -> In o (str_offs tk) ->
    pstart m1 k tk i o = pstart m0 k tk i o /\ pend m1 k tk i o = pend m0 k tk i o.
Proof.
  intros st lo k tk rk Own i o Hi Ho. destruct (fields_m1 st lo k tk rk Own i o Hi Ho) as [F0 F4].
  unfold pstart, pend, ldN. rewrite F0, F4. split; reflexivity.
Qed.

(** The low-water facts the keep needs, on result types with no array
    left: an array result's decided word is 0, or its count when it is on
    its own step-start rows ([lwfY]). *)
Lemma lw_m1 : forall k tk rk tg, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
  nth_error tgs k = Some tg -> ownF sts hp g1 b m0 g1 g1 m0 k tk rk ->
  lwf1x g1 b m0 k tk (List.length rk) -> lwf2 g1 m0 k tk (List.length rk) tg ->
  lwfY m0 k tk (List.length rk) tg ->
  lwf1x g1 b m1 k tk (List.length rk) /\ lwf2 g1 m1 k tk (List.length rk) (no_ya tg).
Proof.
  intros k tk rk tg Ek Er Eg Own L1 L2 LY.
  split; [exact (lwf1x_words g1 b m0 m1 k tk _ (fields_m1 g1 g1 k tk rk Own) (m1_cbuf k) (m1_cend k tk) L1) |].
  intros _.
  assert (Eg' : nth_error tgs (k - 0) = Some tg) by (rewrite Nat.sub_0_r; exact Eg).
  pose proof (lows_word P tgs 0 m0 k tg Eg' ltac:(lia)) as Ew.
  pose proof (pse_m1 g1 g1 k tk rk Own) as Pse.
  destruct (isYA tg) eqn:Ya.
  - (* an array result: its decided word *)
    unfold lowv in Ew.
    pose proof (ctab_count _ _ _ _ _ (ctabF_ctab _ _ _ _ _ _ _ (proj1 (proj1 Own)))) as Ec.
    destruct (Z.eqb (ld m0 (tab_hdr k) 4) (P k) && Z.leb (ld m0 (tab_hdr k + 4) 4) (ld m0 (tab_hdr k + 12) 4)) eqn:Cnd.
    + exists (List.length rk). split; [rewrite Ew; exact Ec |]. split; [lia |].
      apply andb_true_iff in Cnd as [C1 C2]. apply Z.eqb_eq in C1. apply Z.leb_le in C2. rewrite Ec in C2.
      intros Cb i o Hi Ho. rewrite m1_cbuf in Cb.
      destruct (Pse i o Hi Ho) as [-> ->]. exact (LY Ya C1 C2 Cb i o Hi Ho).
    + exists 0%nat. split; [rewrite Ew; reflexivity |]. split; [lia |]. intros _ i o Hi. lia.
  - destruct (L2 Ya) as [lo [El [Le Lb]]].
    exists lo. split; [rewrite Ew; exact El |]. split; [exact Le |].
    intros Cb i o Hi Ho. rewrite m1_cbuf in Cb.
    destruct (Pse i o ltac:(lia) Ho) as [-> ->]. exact (Lb Cb i o Hi Ho).
Qed.

(** The keep-view epilogue from [cstep]'s keep boundary: [keep_all_wp]'s
    postcondition, on the result types with no array left, at the
    memory after the decisions. *)
Theorem keep_view_wp : forall F s zp ze zs zl zq zd zf,
  s_globals s = G0 -> mem_pages (s_mem s) = pg -> mem_bytes (s_mem s) = m0 ->
  lv s 0 (V32 (Z.of_N b)) -> lv s kp (V32 zp) -> lv s ke (V32 ze) -> lv s ks (V32 zs) ->
  lv s kl (V32 zl) -> lv s kq (V32 zq) -> lv s kd (V32 zd) -> lv s kf (V32 zf) ->
  (forall i kp0, nth_error kps i = Some kp0 -> lv s kp0 (V32 (P i))) ->
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk -> ownF sts hp g1 b m0 g1 g1 m0 k tk rk) ->
  (forall k tk rk tg, nth_error sts k = Some tk -> nth_error rows k = Some rk -> nth_error tgs k = Some tg ->
     lwf1x g1 b m0 k tk (List.length rk) /\ lwf2 g1 m0 k tk (List.length rk) tg /\ lwfY m0 k tk (List.length rk) tg) ->
  outsF sts outtys rd hp h g1 b m0 m0 -> dataF M sts g1 m0 m0 ->
  wp M (exec F M)
    (keep_lows 0 kps tgs ++
     [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
      IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
      ILocalGet kf; IEqz I32;
      IIf None (deep_keeps 0 kf sts ++ keep_tabs kp ke ks kl kd kf kq 0 (map no_ya tgs) sts) []]) s []
    (fun s' st' => st' = [] /\
       tabI M sts (map no_ya tgs) rows outtys rd hp h g1 b m1 kp ke ks kl kd kf kq G0 pg (List.length sts) s').
Proof.
  intros F s zp ze zs zl zq zd zf Gl Pg Em K0 Kp Ke Ks Kl Kq Kd Kf Kv Own Lw Os Ds.
  destruct Bnds as (Gb & Bh & U32).
  rewrite (deep_keeps_flat 0 kf sts Flat), app_nil_l.
  assert (Ms : hp <= mem_size (s_mem s)) by (unfold mem_size; rewrite Pg; exact Hpg).
  assert (Th : tab_hdr (0 + List.length tgs) <= HB).
  { rewrite Hlen'. cbn [Nat.add]. unfold heap_base. lia. }
  apply (keep_lows_wp M (exec F M) P HP tgs 0 kps _ s [] _ Hkps
    ltac:(intros i kp0 E; exact (Kv i kp0 E)) ltac:(lia) ltac:(lia)).
  rewrite Em.
  set (s1 := with_mem s (mk_mem m1 (mem_pages (s_mem s)))).
  assert (Pos1 : forall k tk, nth_error sts k = Some tk -> cend m1 k tk <= g1 \/ b <= cbuf m1 k).
  { intros k tk Ek. rewrite m1_cbuf, m1_cend. exact (Pos k tk Ek). }
  assert (CapH1 : forall k tk, nth_error sts k = Some tk -> outs tab_base HB (cbuf m1 k) (cend m1 k tk - cbuf m1 k)).
  { intros k tk Ek. rewrite m1_cbuf, m1_cend. exact (CapH0 k tk Ek). }
  assert (CapD1 : forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
    outs (cbuf m1 i) (cend m1 i ti) (cbuf m1 j) (cend m1 j tj - cbuf m1 j)).
  { intros i j ti tj Ei Ej Nij. rewrite !m1_cbuf, !m1_cend. exact (CapD0 i j ti tj Ei Ej Nij). }
  assert (Lt1 : List.length (map no_ya tgs) = List.length sts) by (rewrite length_map; exact Hlen').
  apply (keep_all_wp M sts (map no_ya tgs) rows outtys rd hp h g1 b m1 Flat G1hp HBg1 (conj Gb (conj Bh U32))
    Pos1 CapH1 CapD1 kp ke ks kl kd kf kq Nd G0 pg HG1 Hpg Hsz Hlen Lt1 F s1 zp ze zs zl zq zd zf).
  - unfold s1. cbn [with_mem s_globals]. exact Gl.
  - unfold s1. cbn [with_mem s_mem mem_pages]. exact Pg.
  - reflexivity.
  - exact K0.
  - exact Kp.
  - exact Ke.
  - exact Ks.
  - exact Kl.
  - exact Kq.
  - exact Kd.
  - exact Kf.
  - intros k tk rk Ek Er. exact (own_m1 g1 g1 k tk rk Ek (Own k tk rk Ek Er)).
  - intros k tk rk tg' Ek Er Eg'. rewrite nth_error_map in Eg'.
    destruct (nth_error tgs k) as [tg|] eqn:Eg; [| discriminate]. injection Eg' as <-.
    destruct (Lw k tk rk tg Ek Er Eg) as [L1 [L2 LY]].
    exact (lw_m1 k tk rk tg Ek Er Eg (Own k tk rk Ek Er) L1 L2 LY).
  - apply outsF_m1.
    exact (outsF_step sts outtys rd hp h g1 b m0 (tab_base, HB) (tab_base, HB) 0 g1 m0 m1 (N.le_refl _)
      (or_introl eq_refl) (or_introl eq_refl) m1_agree Os).
  - apply dataF_m1.
    exact (dataF_step M sts hp g1 b m0 (tab_base, HB) (tab_base, HB) 0 g1 m0 m1 (N.le_refl _) G1hp
      (or_introl eq_refl) (or_introl eq_refl) m1_agree Ds).
Qed.
End View.

Print Assumptions keep_low_wp.
Print Assumptions keep_view_wp.

(** ** The prologue: counts and saved row pointers *)

(** [counts_pro_v]'s state: [counts_pro]'s ([GirWasmCarriedCounts]), and
    each table's row pointer at the step's start in its [kps] local. *)
Fixpoint counts_state_v (j : nat) (ks kps : list nat) (s : state) : state :=
  match ks, kps with
  | k :: ks', kp0 :: kps' =>
      counts_state_v (S j) ks' kps'
        (setl (count_state j k s) kp0 (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j) 4)))
  | _, _ => s
  end.

Lemma counts_pro_v_wp : forall ks kps j M run rest s st Q,
  List.length kps = List.length ks -> NoDup (ks ++ kps) ->
  (tab_hdr (j + List.length ks) <= mem_size (s_mem s))%N ->
  (tab_hdr (j + List.length ks) < 2 ^ 32)%N ->
  (forall k, In k (ks ++ kps) -> exists z, lv s k (V32 z)) ->
  wp M run rest (counts_state_v j ks kps s) st Q ->
  wp M run (counts_pro_v j ks kps ++ rest) s st Q.
Proof.
  induction ks as [|k ks IH]; intros kps j M run rest s st Q Lk Nd Hb H32 Hks W.
  - destruct kps; [exact W | discriminate].
  - destruct kps as [|kp0 kps]; [discriminate |]. injection Lk as Lk.
    destruct (Hks k (or_introl eq_refl)) as [z K].
    destruct (Hks kp0 (or_intror (in_or_app ks (kp0 :: kps) kp0 (or_intror (in_eq kp0 kps))))) as [z0 K0].
    assert (Nk : ~ In k (ks ++ kp0 :: kps)) by (inversion Nd; assumption).
    assert (Nd1 : NoDup (ks ++ kp0 :: kps)) by (inversion Nd; assumption).
    assert (Np : ~ In kp0 (ks ++ kps)).
    { intros I. apply (NoDup_remove_2 ks kps kp0 Nd1). exact I. }
    assert (Nd2 : NoDup (ks ++ kps)) by exact (NoDup_remove_1 ks kps kp0 Nd1).
    assert (Ne : kp0 <> k) by (intros ->; apply Nk; apply in_or_app; right; left; reflexivity).
    assert (Hj : (tab_hdr j + 16 <= mem_size (s_mem s))%N).
    { unfold tab_hdr, tab_base in *. cbn [List.length] in Hb. lia. }
    assert (Rj : (0 <= Z.of_N (tab_hdr j) < 2 ^ 32)%Z).
    { unfold tab_hdr, tab_base in *. cbn [List.length] in H32. lia. }
    cbn [counts_pro_v app].
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
    apply wp_load32; [exact Rj | rewrite N2Z.id; lia |]. rewrite N2Z.id.
    apply (wp_lset' M run k _ s st Q (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4)) (V32 z) K eq_refl).
    apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
    apply wp_lget with (w := V32 (ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4)).
    + eapply lv_setl_same. exact K.
    + apply wp_store32; [exact Rj | rewrite N2Z.id, setl_mem; lia |].
      rewrite N2Z.id, wrap32_ld, setl_mem.
      change (wp M run (IConst I32 (Z.of_N (tab_hdr j)) :: ILoad I32 None 0 :: ILocalSet kp0 :: counts_pro_v (S j) ks kps ++ rest) (count_state j k s) st Q).
      cbn [counts_state_v] in W.
      assert (Ld0 : ld (mem_bytes (s_mem (count_state j k s))) (tab_hdr j) 4 = ld (mem_bytes (s_mem s)) (tab_hdr j) 4).
      { apply ld_ext. intros x Hx. cbn [count_state with_mem s_mem mem_bytes]. apply mark_count_out. lia. }
      assert (L1 : forall i u, i <> k -> lv s i u -> lv (count_state j k s) i u).
      { intros i u Ni Li. exact (lv_setl_other s k _ (V32 z) i u K Ni Li). }
      assert (Ms1 : mem_size (s_mem (count_state j k s)) = mem_size (s_mem s)) by reflexivity.
      revert W Ld0 L1 Ms1. generalize (count_state j k s) as s1. intros s1 W Ld0 L1 Ms1.
      apply wp_cons. cbn [step exec_basic mkval]. rewrite (GirWasmAlloc.wrap_small I32) by (rewrite GirWasmAlloc.modulus32; exact Rj).
      apply wp_load32; [exact Rj | rewrite N2Z.id, Ms1; lia |]. rewrite N2Z.id, N.add_0_r, Ld0.
      apply (wp_lset' M run kp0 _ s1 st Q (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j) 4)) (V32 z0) (L1 kp0 _ Ne K0) eq_refl).
      apply (IH kps (S j) M run rest _ st Q Lk Nd2).
      * rewrite setl_mem, Ms1.
        replace (S j + List.length ks)%nat with (j + List.length (k :: ks))%nat by (cbn [List.length]; lia). exact Hb.
      * replace (S j + List.length ks)%nat with (j + List.length (k :: ks))%nat by (cbn [List.length]; lia). exact H32.
      * intros i Hi.
        assert (Nik : i <> k) by (intros ->; apply Nk; apply in_or_app;
          apply in_app_or in Hi; destruct Hi as [Hi | Hi]; [left; exact Hi | right; right; exact Hi]).
        assert (Nip : i <> kp0) by (intros ->; apply Np; exact Hi).
        assert (Hi' : In i (k :: ks ++ kp0 :: kps)).
        { right. apply in_or_app. apply in_app_or in Hi. destruct Hi as [Hi | Hi]; [left; exact Hi | right; right; exact Hi]. }
        destruct (Hks i Hi') as [u Lu]. exists u.
        exact (lv_setl_other s1 kp0 _ (V32 z0) i _ (L1 kp0 _ Ne K0) Nip (L1 i _ Nik Lu)).
      * exact W.
Qed.

Lemma counts_state_v_mem : forall ks kps j s, List.length kps = List.length ks ->
  mem_bytes (s_mem (counts_state_v j ks kps s)) = mark_counts j (List.length ks) (mem_bytes (s_mem s)).
Proof.
  induction ks as [|k ks IH]; intros [|kp0 kps] j s Lk; try discriminate; [reflexivity |].
  injection Lk as Lk. cbn [counts_state_v List.length mark_counts]. rewrite IH by exact Lk.
  rewrite setl_mem. reflexivity.
Qed.

Lemma counts_state_v_globals : forall ks kps j s, s_globals (counts_state_v j ks kps s) = s_globals s.
Proof.
  induction ks as [|k ks IH]; intros [|kp0 kps] j s; try reflexivity.
  cbn [counts_state_v]. rewrite IH, setl_globals. unfold count_state, with_mem. cbn [s_globals]. apply setl_globals.
Qed.

(** Each saved local holds its table's row pointer at the start. *)
Lemma counts_state_v_saved : forall ks kps j s, List.length kps = List.length ks -> NoDup (ks ++ kps) ->
  (forall k, In k (ks ++ kps) -> exists z, lv s k (V32 z)) ->
  forall i kp0, nth_error kps i = Some kp0 ->
    lv (counts_state_v j ks kps s) kp0 (V32 (ld (mem_bytes (s_mem s)) (tab_hdr (j + i)) 4)).
Proof.
  induction ks as [|k ks IH]; intros [|kp1 kps] j s Lk Nd Hks i kp0 Ei; try discriminate;
    [destruct i; discriminate |].
  injection Lk as Lk. cbn [counts_state_v].
  assert (Nk : ~ In k (ks ++ kp1 :: kps)) by (inversion Nd; assumption).
  assert (Nd1 : NoDup (ks ++ kp1 :: kps)) by (inversion Nd; assumption).
  assert (Np : ~ In kp1 (ks ++ kps)) by (intros I; apply (NoDup_remove_2 ks kps kp1 Nd1); exact I).
  assert (Nd2 : NoDup (ks ++ kps)) by exact (NoDup_remove_1 ks kps kp1 Nd1).
  assert (Ne : kp1 <> k) by (intros ->; apply Nk; apply in_or_app; right; left; reflexivity).
  destruct (Hks k (or_introl eq_refl)) as [z K].
  destruct (Hks kp1 (or_intror (in_or_app ks (kp1 :: kps) kp1 (or_intror (in_eq kp1 kps))))) as [z1 K1].
  set (s1 := setl (count_state j k s) kp1 (V32 (ld (mem_bytes (s_mem s)) (tab_hdr j) 4))).
  assert (Lc : forall i' u, i' <> k -> lv s i' u -> lv (count_state j k s) i' u).
  { intros i' u Ni Li. exact (lv_setl_other s k _ (V32 z) i' u K Ni Li). }
  assert (Lks : forall k', In k' (ks ++ kps) -> exists z', lv s1 k' (V32 z')).
  { intros k' Hk'.
    assert (Nik : k' <> k) by (intros ->; apply Nk; apply in_or_app;
      apply in_app_or in Hk'; destruct Hk' as [H | H]; [left; exact H | right; right; exact H]).
    assert (Nip : k' <> kp1) by (intros ->; apply Np; exact Hk').
    assert (Hk'' : In k' (k :: ks ++ kp1 :: kps)).
    { right. apply in_or_app. apply in_app_or in Hk'. destruct Hk' as [H | H]; [left; exact H | right; right; exact H]. }
    destruct (Hks k' Hk'') as [u Lu]. exists u.
    exact (lv_setl_other _ kp1 _ (V32 z1) k' _ (Lc kp1 _ Ne K1) Nip (Lc k' _ Nik Lu)). }
  destruct i as [|i].
  - injection Ei as <-. rewrite Nat.add_0_r.
    (* the later saves and counts do not write kp1 *)
    assert (Keep : forall ks' kps' j' s', NoDup (ks' ++ kps') -> ~ In kp1 (ks' ++ kps') ->
      List.length kps' = List.length ks' -> forall v, lv s' kp1 v ->
      (forall k', In k' (ks' ++ kps') -> exists z', lv s' k' (V32 z')) ->
      lv (counts_state_v j' ks' kps' s') kp1 v).
    { induction ks' as [|k' ks' IH']; intros [|kp' kps'] j' s' Nd' Ni' Lk' v Lv Hk';
        try discriminate; [exact Lv |].
      injection Lk' as Lk'. cbn [counts_state_v].
      assert (N1 : NoDup (ks' ++ kp' :: kps')) by (inversion Nd'; assumption).
      assert (N2 : NoDup (ks' ++ kps')) by exact (NoDup_remove_1 ks' kps' kp' N1).
      assert (Nkk : ~ In k' (ks' ++ kp' :: kps')) by (inversion Nd'; assumption).
      assert (Nkp : ~ In kp' (ks' ++ kps')) by (intros I; apply (NoDup_remove_2 ks' kps' kp' N1); exact I).
      assert (Nek : kp' <> k') by (intros ->; apply Nkk; apply in_or_app; right; left; reflexivity).
      assert (N1k : kp1 <> k') by (intros ->; apply Ni'; left; reflexivity).
      assert (N1p : kp1 <> kp') by (intros ->; apply Ni'; right; apply in_or_app; right; left; reflexivity).
      destruct (Hk' k' (or_introl eq_refl)) as [zk Kk].
      destruct (Hk' kp' (or_intror (in_or_app ks' (kp' :: kps') kp' (or_intror (in_eq kp' kps'))))) as [zp Kp'].
      assert (Lc' : forall i' u, i' <> k' -> lv s' i' u -> lv (count_state j' k' s') i' u).
      { intros i' u Ni Li. exact (lv_setl_other s' k' _ (V32 zk) i' u Kk Ni Li). }
      apply IH'; [exact N2 | | exact Lk' | |].
      - intros I. apply Ni'. right. apply in_or_app. apply in_app_or in I.
        destruct I as [I | I]; [left; exact I | right; right; exact I].
      - exact (lv_setl_other _ kp' _ (V32 zp) kp1 v (Lc' kp' _ Nek Kp') N1p (Lc' kp1 v N1k Lv)).
      - intros k'' Hk''.
        assert (Nik : k'' <> k') by (intros ->; apply Nkk; apply in_or_app;
          apply in_app_or in Hk''; destruct Hk'' as [H | H]; [left; exact H | right; right; exact H]).
        assert (Nip : k'' <> kp') by (intros ->; apply Nkp; exact Hk'').
        assert (H3 : In k'' (k' :: ks' ++ kp' :: kps')).
        { right. apply in_or_app. apply in_app_or in Hk''. destruct Hk'' as [H | H]; [left; exact H | right; right; exact H]. }
        destruct (Hk' k'' H3) as [u Lu]. exists u.
        exact (lv_setl_other _ kp' _ (V32 zp) k'' _ (Lc' kp' _ Nek Kp') Nip (Lc' k'' _ Nik Lu)). }
    apply (Keep ks kps (S j) s1 Nd2 Np Lk); [| exact Lks].
    exact (lv_setl_same _ kp1 _ (V32 z1) (Lc kp1 _ Ne K1)).
  - cbn [nth_error] in Ei.
    replace (j + S i)%nat with (S j + i)%nat by lia.
    assert (Mem : ld (mem_bytes (s_mem s1)) (tab_hdr (S j + i)) 4 = ld (mem_bytes (s_mem s)) (tab_hdr (S j + i)) 4).
    { apply ld_ext. intros x Hx. unfold s1, count_state. rewrite setl_mem. cbn [with_mem s_mem mem_bytes].
      apply mark_count_header with (i := (S j + i)%nat). lia. }
    rewrite <- Mem. exact (IH kps (S j) s1 Lk Nd2 Lks i kp0 Ei).
Qed.

Print Assumptions counts_pro_v_wp.
Print Assumptions counts_state_v_saved.
