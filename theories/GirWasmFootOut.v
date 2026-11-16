(** * The output invariant with footprints for two regions.
    This companion leaves the tick invariants and theorem statements intact.
    Each completed output retains both row footprints in its universal
    frame, alongside the existing decoding guarantee. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmMem
  GirWasmFoot GirWasmFootUnion GirWasmTick.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** The descriptor is read normally; the rows exclude both regions. *)
Definition out_atF (a b c d : N) (m : N -> byte) (lim p : N)
    (ts : list ty) (rows : list (list value)) : Prop :=
  inb lim p 8 /\ exists l,
    fsY2 a b c d m lim (YV (YRaw ts)) [V32 (ld m p 4); V32 (ld m (p + 4) 4)] (GL l) /\
    all_some (map unrow l) = Some rows.

Lemma out_atF_out_at : forall a b c d m lim p ts rows,
  out_atF a b c d m lim p ts rows -> out_at m lim p ts rows.
Proof.
  intros a b c d m lim p ts rows [Hb [l [[H _] Er]]].
  pose proof (fsY_rflat _ _ _ _ _ _ _ H) as R.
  destruct R as [_ [_ [[Ec _] [Hin Hel]]]].
  split; [exact Hb |]. exists l. auto.
Qed.

Lemma out_atF_union_write : forall a b c d lim m m' p ts rows,
  agree_union a b c d lim m m' ->
  (forall x, p <= x < p + 8 -> m' x = m x) ->
  out_atF a b c d m lim p ts rows -> out_atF a b c d m' lim p ts rows.
Proof.
  intros a b c d lim m m' p ts rows Ag Hd [Hb [l [H Er]]].
  assert (E1 : ld m' p 4 = ld m p 4) by (apply ld_ext; intros i Hi; apply Hd; lia).
  assert (E2 : ld m' (p + 4) 4 = ld m (p + 4) 4) by (apply ld_ext; intros i Hi; apply Hd; lia).
  split; [exact Hb |]. exists l. split; [| exact Er].
  rewrite E1, E2. eapply fsY_union; [reflexivity | exact Ag | exact H].
Qed.

Definition oinvF (a0 b0 a1 b1 : N) (m0 : N -> byte) (hp0 h : N) (n : nat) (pre : list (list ty)) (rd : list (list (list value)))
    (s : state) (hp : N) : Prop :=
  arena (s_globals s) (s_mem s) hp /\ (hp0 <= h)%N /\ (h + 8 * N.of_nat n <= hp)%N /\
  same_below hp0 m0 (mem_bytes (s_mem s)) /\ List.length rd = List.length pre /\ (List.length pre <= n)%nat /\
  forall i ts rows, nth_error pre i = Some ts -> nth_error rd i = Some rows ->
    exists q c L, (q + c <= hp)%N /\ (q + c <= hp0 \/ h + 8 * N.of_nat n <= q)%N /\
      (h + 8 * N.of_nat n <= L)%N /\ (L <= hp)%N /\
      forall m' lim, (L <= lim)%N ->
        (forall x, (x < hp0 \/ (h + 8 * N.of_nat i <= x < h + 8 * N.of_nat i + 8) \/ (q <= x < q + c))%N ->
           m' x = mem_bytes (s_mem s) x) ->
        out_atF a0 b0 a1 b1 m' lim (h + 8 * N.of_nat i) ts rows.

(** Writes at or above the top, or into the slots not done yet, keep it. *)
Lemma oinvF_frame : forall a0 b0 a1 b1 m0 hp0 h n pre rd s hp s' hp',
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s hp -> arena (s_globals s') (s_mem s') hp' -> (hp <= hp')%N ->
  (forall x, (x < hp)%N -> ~ (h + 8 * N.of_nat (List.length pre) <= x < h + 8 * N.of_nat n)%N ->
     mem_bytes (s_mem s') x = mem_bytes (s_mem s) x) ->
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s' hp'.
Proof.
  intros a0 b0 a1 b1 m0 hp0 h n pre rd s hp s' hp' [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]] A' Le Hk.
  split; [exact A' |]. split; [exact H1 |]. split; [lia |].
  split; [intros x Hx; rewrite Hk by lia; apply Sb, Hx |].
  split; [exact Lr |]. split; [exact Lp |].
  intros i ts rows Ei Er. assert (Hi : (i < List.length pre)%nat) by (apply nth_error_Some; congruence).
  destruct (Ho i ts rows Ei Er) as [q [c [L [Q1 [Q2 [Q3 [Q4 Q5]]]]]]].
  exists q, c, L. split; [lia |]. split; [exact Q2 |]. split; [exact Q3 |]. split; [lia |].
  intros m' lim HL Hm. apply Q5; [exact HL |]. intros x Hx. rewrite Hm by exact Hx. apply Hk; lia.
Qed.

(** One more output done. *)
Lemma oinvF_snoc : forall a0 b0 a1 b1 m0 hp0 h n pre rd s hp ts rows q c L,
  oinvF a0 b0 a1 b1 m0 hp0 h n pre rd s hp -> (List.length pre < n)%nat ->
  (q + c <= hp)%N -> (q + c <= hp0 \/ h + 8 * N.of_nat n <= q)%N ->
  (h + 8 * N.of_nat n <= L)%N -> (L <= hp)%N ->
  (forall m' lim, (L <= lim)%N ->
     (forall x, (x < hp0 \/ (h + 8 * N.of_nat (List.length pre) <= x < h + 8 * N.of_nat (List.length pre) + 8) \/ (q <= x < q + c))%N ->
        m' x = mem_bytes (s_mem s) x) ->
     out_atF a0 b0 a1 b1 m' lim (h + 8 * N.of_nat (List.length pre)) ts rows) ->
  oinvF a0 b0 a1 b1 m0 hp0 h n (pre ++ [ts]) (rd ++ [rows]) s hp.
Proof.
  intros a0 b0 a1 b1 m0 hp0 h n pre rd s hp ts rows q c L [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]] Lt Q1 Q2 Q3 Q4 Q5.
  split; [exact A |]. split; [exact H1 |]. split; [exact H2 |]. split; [exact Sb |].
  split; [rewrite !length_app; cbn; lia |]. split; [rewrite length_app; cbn; lia |].
  intros i ts' rows' Ei Er. destruct (Nat.lt_ge_cases i (List.length pre)) as [Li | Li].
  - rewrite nth_error_app1 in Ei by exact Li. rewrite nth_error_app1 in Er by lia. exact (Ho i ts' rows' Ei Er).
  - rewrite nth_error_app2 in Ei by exact Li. rewrite nth_error_app2 in Er by lia. rewrite Lr in Er.
    assert (Hl1 : (i - List.length pre < List.length [ts])%nat) by (apply nth_error_Some; congruence).
    cbn [List.length] in Hl1. assert (Ei' : i = List.length pre) by lia. subst i.
    rewrite Nat.sub_diag in Ei, Er. cbn in Ei, Er. injection Ei as <-. injection Er as <-.
    exists q, c, L. auto.
Qed.

Lemma oinvF_oinv : forall a b c d m0 hp0 h n pre rd s hp,
  oinvF a b c d m0 hp0 h n pre rd s hp -> oinv m0 hp0 h n pre rd s hp.
Proof.
  intros a b c d m0 hp0 h n pre rd s hp [A [H1 [H2 [Sb [Lr [Lp Ho]]]]]].
  split; [exact A |]. split; [exact H1 |]. split; [exact H2 |]. split; [exact Sb |].
  split; [exact Lr |]. split; [exact Lp |].
  intros i ts rows Ei Er. destruct (Ho i ts rows Ei Er) as [q [k [L [Q1 [Q2 [Q3 [Q4 Q5]]]]]]].
  exists q, k, L. split; [exact Q1 |]. split; [exact Q2 |]. split; [exact Q3 |]. split; [exact Q4 |].
  intros m' lim HL Hm. eapply out_atF_out_at. exact (Q5 m' lim HL Hm).
Qed.

Lemma oinvF_empty : forall a b c d m0 hp0 h n s hp,
  arena (s_globals s) (s_mem s) hp -> hp0 <= h -> h + 8 * N.of_nat n <= hp ->
  same_below hp0 m0 (mem_bytes (s_mem s)) ->
  oinvF a b c d m0 hp0 h n [] [] s hp.
Proof.
  intros a b c d m0 hp0 h n s hp A H1 H2 Sb.
  split; [exact A |]. split; [exact H1 |]. split; [exact H2 |]. split; [exact Sb |].
  split; [reflexivity |]. split; [apply Nat.le_0_l |]. intros i ts rows Ei. destruct i; discriminate.
Qed.

Lemma oinvF_output : forall a b c d m0 hp0 h n pre rd s hp i ts rows,
  oinvF a b c d m0 hp0 h n pre rd s hp ->
  nth_error pre i = Some ts -> nth_error rd i = Some rows ->
  out_atF a b c d (mem_bytes (s_mem s)) hp (h + 8 * N.of_nat i) ts rows.
Proof.
  intros a b c d m0 hp0 h n pre rd s hp i ts rows [_ [_ [_ [_ [_ [_ Ho]]]]]] Ei Er.
  destruct (Ho i ts rows Ei Er) as [q [k [L [_ [_ [_ [HL H]]]]]]].
  apply H; [exact HL | intros; reflexivity].
Qed.

Timeout 300 Print Assumptions out_atF_out_at.
Timeout 300 Print Assumptions out_atF_union_write.
Timeout 300 Print Assumptions oinvF_frame.
Timeout 300 Print Assumptions oinvF_snoc.
Timeout 300 Print Assumptions oinvF_oinv.
Timeout 300 Print Assumptions oinvF_empty.
Timeout 300 Print Assumptions oinvF_output.
