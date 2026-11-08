(** * The allocator's specification

    [GirWasm.alloc] (function 0 of every compiled module) called on [n]
    with the arena top [hp]: it returns [hp], the top becomes [hp + n], the
    caller's locals and every global but the top are kept, every byte below
    the old memory size (so every byte below [hp]) is kept, and the memory
    only grows; or it traps (the top would reach 2^32, or the memory could
    not grow: a bail). With any fuel it does not run out of fuel. For the
    compiler's proof and for the primitives ([WasmPrims]), which allocate
    through it. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub GirWasm.
Import ListNotations.

Local Open Scope Z_scope.

Lemma wrap_small : forall t z, 0 <= z < modulus t -> wrap t z = z.
Proof. intros t z H. unfold wrap. apply Z.mod_small. exact H. Qed.

Lemma modulus32 : modulus I32 = 2 ^ 32.
Proof. reflexivity. Qed.

Lemma modulus64 : modulus I64 = 2 ^ 64.
Proof. reflexivity. Qed.

Lemma alloc_call : forall M F ls g m n st,
  nth_error (wm_funcs M) 0 = Some alloc ->
  step M (exec F M) (ICall 0) (mk_state ls g m) (V32 n :: st) =
  call_out (mk_state ls g m) 1 st (exec F M alloc_body (mk_state [V32 n; V64 0; V64 0] g m) []).
Proof.
  intros M F ls g m n st Hf. cbn [step]. rewrite Hf. cbn. reflexivity.
Qed.

Lemma alloc_spec : forall M F s n st hp,
  nth_error (wm_funcs M) 0 = Some alloc ->
  arena (s_globals s) (s_mem s) hp -> 0 <= n < 2 ^ 32 ->
  match step M (exec F M) (ICall 0) s (V32 n :: st) with
  | ONormal s' st' =>
      st' = V32 (Z.of_N hp) :: st /\ s_locals s' = s_locals s /\
      arena (s_globals s') (s_mem s') (hp + Z.to_N n) /\ tl (s_globals s') = tl (s_globals s) /\
      same_below (mem_size (s_mem s)) (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
      (mem_size (s_mem s) <= mem_size (s_mem s'))%N
  | OTrap | OOutOfFuel => True
  | _ => False
  end.
Proof.
  intros M F [ls gs m] n st hp Hf [g' [Eg [Hle [H8 [H32 Hpg]]]]] Hn. cbn [s_globals s_mem s_locals] in *. subst gs.
  rewrite alloc_call by exact Hf.
  destruct F as [|F]; [exact I |]. rewrite exec_S. unfold alloc_body.
  assert (Ehp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus32; lia).
  assert (En : wrap I32 n = n) by (apply wrap_small; rewrite modulus32; lia).
  assert (Ehp' : wrap I64 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; rewrite modulus64; lia).
  assert (En' : wrap I64 n = n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Ea : wrap I64 (Z.of_N hp + n) = Z.of_N hp + n) by (apply wrap_small; rewrite modulus64; lia).
  assert (Epg : wrap I32 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m))
    by (apply wrap_small; rewrite modulus32; unfold max_pages in Hpg; lia).
  assert (Epg' : wrap I64 (Z.of_N (mem_pages m)) = Z.of_N (mem_pages m))
    by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  assert (Es : wrap I64 (Z.of_N (mem_pages m) * 65536) = Z.of_N (mem_pages m) * 65536)
    by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  cbn. rewrite ?Ehp, ?En, ?Ehp', ?En', ?Ea, ?Ea, ?Ea.
  destruct (4294967295 <? Z.of_N hp + n) eqn:E1; [exact I |].
  cbn. rewrite ?Epg, ?Epg', ?Es, ?Ea.
  destruct (Z.of_N (mem_pages m) * 65536 <? Z.of_N hp + n) eqn:E2.
  2: { cbn. rewrite ?Ehp.
       assert (Ew : wrap I32 (Z.of_N hp + n) = Z.of_N hp + n)
         by (apply wrap_small; rewrite modulus32; apply Z.ltb_ge in E1; lia).
       rewrite Ew. apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
       split; [reflexivity |]. split; [reflexivity |]. split.
       - exists g'. split; [f_equal; f_equal; lia |].
         unfold mem_size, page_size in *. repeat split; lia.
       - split; [reflexivity |]. split; [intros x _; reflexivity | lia]. }
  apply Z.ltb_lt in E2. apply Z.ltb_ge in E1.
  set (X := Z.of_N hp + n - Z.of_N (mem_pages m) * 65536) in *.
  assert (EX : wrap I64 X = X) by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  assert (EX' : wrap I64 (X + 65535) = X + 65535) by (apply wrap_small; rewrite modulus64; unfold max_pages in Hpg; lia).
  set (K := (X + 65535) / 65536) in *.
  assert (HK : 0 <= K < 2 ^ 32) by (unfold K; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (HK' : X <= 65536 * K)
    by (unfold K; pose proof (Z.div_mod (X + 65535) 65536 ltac:(lia)); pose proof (Z.mod_pos_bound (X + 65535) 65536 ltac:(lia)); lia).
  assert (EK : wrap I32 K = K) by (apply wrap_small; rewrite modulus32; lia).
  assert (EK64 : wrap I64 K = K) by (apply wrap_small; rewrite modulus64; lia).
  cbn. repeat rewrite EX. repeat rewrite EX'. fold K. repeat rewrite EK64. repeat rewrite EK.
  destruct ((mem_pages m + Z.to_N K <=? mem_limit M)%N) eqn:E3.
  2: { cbn. exact I. }
  cbn. rewrite Epg.
  replace (Z.of_N (mem_pages m) =? 4294967295) with false by (symmetry; apply Z.eqb_neq; unfold max_pages in Hpg; lia).
  cbn. rewrite ?Ehp.
  assert (Ew : wrap I32 (Z.of_N hp + n) = Z.of_N hp + n) by (apply wrap_small; rewrite modulus32; lia).
  rewrite Ew. apply N.leb_le in E3.
  assert (Hlim : (mem_limit M <= max_pages)%N)
    by (unfold mem_limit; destruct (wm_mem_max M); [apply N.le_min_r | apply N.le_refl]).
  split; [reflexivity |]. split; [reflexivity |]. split.
  - exists g'. split; [f_equal; f_equal; lia |].
    unfold mem_size, page_size, grow_mem in *. cbn [mem_pages]. repeat split; lia.
  - split; [reflexivity |]. split.
    + intros x Hx. unfold grow_mem. cbn [mem_bytes]. replace ((x <? mem_size m)%N) with true by (symmetry; apply N.ltb_lt; exact Hx). reflexivity.
    + unfold mem_size, grow_mem. cbn [mem_pages]. lia.
Qed.

(** ** Code with no loop and no call does not run out of fuel *)

Fixpoint straight (i : instr) : bool :=
  match i with
  | IBlock _ b | ILoop _ b => match i with ILoop _ _ => false | _ => forallb straight b end
  | IIf _ a b => forallb straight a && forallb straight b
  | ICall _ => false
  | _ => true
  end.

Lemma exec_basic_fuel : forall M i s st, exec_basic M i s st <> OOutOfFuel.
Proof.
  intros M i s st. unfold exec_basic, exec_load, exec_store.
  destruct i; destruct st as [|v st]; try discriminate;
    repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x
    end; discriminate.
Qed.

Lemma seq_fuel_of : forall M run l,
  Forall (fun i => forall s st, straight i = true -> step M run i s st <> OOutOfFuel) l ->
  forallb straight l = true -> forall s st, seq (step M run) l s st <> OOutOfFuel.
Proof.
  intros M run l Hl. induction Hl as [|j r Hj Hr IHr]; intros Hs s st; cbn [seq]; [discriminate |].
  cbn [forallb] in Hs. apply andb_true_iff in Hs as [Hs1 Hs2].
  specialize (Hj s st Hs1). destruct (step M run j s st); try discriminate; auto.
Qed.

Lemma block_out_fuel : forall n st o, o <> OOutOfFuel -> block_out n st o <> OOutOfFuel.
Proof.
  intros n st o H. destruct o as [s1 st1 | k s1 st1 | s1 st1 | |]; cbn; try discriminate; try congruence.
  - destruct (Nat.eqb _ _); discriminate.
  - destruct k; [destruct (Nat.leb _ _) |]; discriminate.
Qed.

Lemma call_out_oof : forall c n r o, call_out c n r o = OOutOfFuel -> o = OOutOfFuel.
Proof.
  intros c n r o H. destruct o as [s1 st1 | k s1 st1 | s1 st1 | |]; cbn in H; try discriminate; auto.
  - destruct (Nat.eqb _ _); discriminate.
  - destruct k; [destruct (Nat.leb _ _) |]; discriminate.
  - destruct (Nat.leb _ _); discriminate.
Qed.

Lemma straight_fuel : forall M run i s st, straight i = true -> step M run i s st <> OOutOfFuel.
Proof.
  intros M run i. induction i as [bt body IH | bt body IH | bt a b IHa IHb | i Hn1 Hn2 Hn3] using instr_ind';
    intros s st Hs.
  - cbn [step straight] in *. apply block_out_fuel. apply seq_fuel_of; assumption.
  - discriminate.
  - cbn [straight] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    cbn [step]. destruct st as [|[c|c] st]; try discriminate. destruct (wrap I32 c =? 0).
    + apply block_out_fuel. apply seq_fuel_of; assumption.
    + apply block_out_fuel. apply seq_fuel_of; assumption.
  - destruct i; try (exfalso; eapply Hn1; reflexivity); try (exfalso; eapply Hn2; reflexivity);
      try (exfalso; eapply Hn3; reflexivity); try discriminate; apply exec_basic_fuel.
Qed.

Lemma seq_straight_fuel : forall M run l s st, forallb straight l = true -> seq (step M run) l s st <> OOutOfFuel.
Proof.
  intros M run l. induction l as [|i l IH]; intros s st H; cbn [seq]; [discriminate |].
  cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  pose proof (straight_fuel M run i s st H1). destruct (step M run i s st); auto.
Qed.

(** It does not run out of fuel. *)
Lemma alloc_fuel : forall M F s n st,
  nth_error (wm_funcs M) 0 = Some alloc -> F <> O ->
  step M (exec F M) (ICall 0) s (V32 n :: st) <> OOutOfFuel.
Proof.
  intros M F [ls g m] n st Hf HF. rewrite alloc_call by exact Hf.
  destruct F as [|F]; [congruence |]. rewrite exec_S.
  pose proof (seq_straight_fuel M (exec F M) alloc_body (mk_state [V32 n; V64 0; V64 0] g m) [] eq_refl) as H.
  intros E. apply call_out_oof in E. exact (H E).
Qed.
