(** * GirWasmBound: static WasmSub instruction & peak linear-memory bounds

    Combines [WasmCost.exec_c] (exact WasmSub instruction/work count and peak
    arena top [hp]) with [CostCheck] and [CostRoute] to provide:
    1. Compositional WasmSub cost & peak-arena Hoare triples ([wbound]),
       including a general ranking theorem for [ILoop] ([wbound_loop_rank]),
       provable OOM-freedom for [GirWasm.alloc] / [alloc_into]
       ([wbound_alloc], [wbound_alloc_into]), and exact bounds for
       [reset_carried], [clear_func], and [IMemCopy].
    2. Exact static Wasm linear-memory footprint bounds ([wasm_state_bytes],
       [wasm_input_bytes], [wasm_derived_bytes], [wasm_peak_bytes]) using
       [GirWasm.msize], [CostCheck.capsb], and [CostAnalysis.col_lim] (proved
       [always len(x) <= N] string bounds), together with axiom-free soundness
       theorems ([state_wasm_bytes_sound], [input_wasm_bytes_sound],
       [wasm_pages_cover_peak]).
    3. Route-specialized ([CostRoute.case_prog]) peak Wasm memory and
       instruction bounds ([routed_wasm_peak_bytes], [routed_wasm_instrs]),
       taking the MAXIMUM across mutually exclusive HTTP route cases rather
       than summing them. *)

From Stdlib Require Import String List Bool Arith Lia NArith ZArith.
From OC Require Import Types Order Expr Rules Safety Props Incr Plan IncrState Carried
  Bound TickLimit CostBase CostIncr CostAnalysis CostCheck CostRoute
  WasmSub GirWasm GirWasmAlloc WasmCost.
Import ListNotations.

Local Open Scope N_scope.

(** ** Part 1: Compositional WasmSub cost & peak-arena triples *)

(** [wbound M f is s st W A]: running [is] from [(s, st)] with fuel [f] does
    not exhaust fuel, takes at most [W] WasmSub work units, reaches peak
    arena top at most [hp_of s + A], and leaves output [hp] at most
    [hp_of s + A]. *)
Definition wbound (M : wmodule) (f : nat) (is : list instr) (s : state) (st : list val) (W A : N) : Prop :=
  let '(o, w, p) := exec_c f M is s st in
  o <> OOutOfFuel /\ w <= W /\ p <= hp_of s + A /\ out_hp s o <= hp_of s + A.

Lemma wbound_weaken : forall M f is s st W1 A1 W2 A2,
  wbound M f is s st W1 A1 -> W1 <= W2 -> A1 <= A2 -> wbound M f is s st W2 A2.
Proof.
  intros M f is s st W1 A1 W2 A2 H HW HA. unfold wbound in *.
  destruct (exec_c f M is s st) as [[o w] p]. destruct H as [Hnf [Hw [Hp Ho]]].
  repeat split; [exact Hnf | lia | lia | lia].
Qed.

Lemma wbound_mono_fuel : forall M f1 f2 is s st W A,
  (f1 <= f2)%nat -> wbound M f1 is s st W A -> wbound M f2 is s st W A.
Proof.
  intros M f1 f2 is s st W A Hle H. unfold wbound in *.
  destruct (exec_c f1 M is s st) as [[o w] p] eqn:E1.
  destruct H as [Hnf [Hw [Hp Ho]]].
  rewrite (exec_c_mono_fuel f1 f2 M is s st Hle ltac:(rewrite E1; exact Hnf)), E1.
  repeat split; assumption.
Qed.

Lemma wbound_nil : forall M f s st, wbound M (S f) [] s st 0 0.
Proof. intros M f s st. unfold wbound. cbn. repeat split; [discriminate | lia | lia | lia]. Qed.

Lemma wbound_straight : forall M f is s st,
  forallb no_copy_or_hp is = true ->
  wbound M (S f) is s st (list_sum_N (map straight_steps is)) 0.
Proof.
  intros M f is s st H. unfold wbound. cbn [exec_c].
  pose proof (straight_seq_c_bound M (exec_c f M) is s st H) as Hb.
  destruct (seq_c (step_c M (exec_c f M)) is s st) as [[o w] p].
  destruct Hb as [Hnf [Hw [Hp Ho]]]. repeat split; [exact Hnf | exact Hw | lia | lia].
Qed.

Lemma wbound_app : forall M f is1 is2 s st W1 A1 W2 A2,
  wbound M (S f) is1 s st W1 A1 ->
  (forall s' st', fst (fst (exec_c (S f) M is1 s st)) = ONormal s' st' ->
     hp_of s' <= hp_of s + A1 -> wbound M (S f) is2 s' st' W2 A2) ->
  wbound M (S f) (is1 ++ is2) s st (W1 + W2) (A1 + A2).
Proof.
  intros M f is1 is2 s st W1 A1 W2 A2 H1 H2. unfold wbound in *.
  rewrite exec_c_app.
  destruct (exec_c (S f) M is1 s st) as [[o1 w1] p1] eqn:E1.
  destruct H1 as [Hnf1 [Hw1 [Hp1 Ho1]]].
  destruct o1 as [s' st'|k s' st'|s' st'| |]; try (repeat split; [exact Hnf1 | lia | lia | lia]).
  cbn [out_hp] in Ho1.
  specialize (H2 s' st' eq_refl Ho1).
  destruct (exec_c (S f) M is2 s' st') as [[o2 w2] p2].
  destruct H2 as [Hnf2 [Hw2 [Hp2 Ho2]]].
  repeat split; [exact Hnf2 | lia | lia |].
  destruct o2; cbn [out_hp] in Ho2 |- *; lia.
Qed.

(** Provable OOM-free, exact-cost bound on [GirWasm.alloc]. *)
Lemma wbound_alloc : forall M f s n st hp,
  nth_error (wm_funcs M) 0 = Some alloc ->
  arena (s_globals s) (s_mem s) hp ->
  (0 <= n < 2 ^ 32)%Z ->
  hp + Z.to_N n < 2 ^ 32 ->
  hp + Z.to_N n <= mem_limit M * page_size ->
  exists s' steps,
    exec_c (S (S f)) M [ICall 0] s (V32 n :: st) = (ONormal s' (V32 (Z.of_N hp) :: st), steps, hp + Z.to_N n) /\
    steps <= alloc_max_steps /\
    wbound M (S (S f)) [ICall 0] s (V32 n :: st) alloc_max_steps (Z.to_N n) /\
    arena (s_globals s') (s_mem s') (hp + Z.to_N n).
Proof.
  intros M f s n st hp Hf Har Hn H32 Hlim.
  destruct (alloc_c_no_oom M f s n st hp Hf Har Hn H32 Hlim)
    as [s' [steps [E [Hst [_ [Har' _]]]]]].
  assert (Ehp : hp_of s = hp).
  { destruct Har as [g' [Eg [_ [_ [H32' _]]]]]. unfold hp_of. rewrite Eg.
    rewrite wrap_small by (rewrite modulus32; lia). lia. }
  assert (Ehp' : hp_of s' = hp + Z.to_N n).
  { destruct Har' as [g' [Eg [_ [_ [H32' _]]]]]. unfold hp_of. rewrite Eg.
    rewrite wrap_small by (rewrite modulus32; lia). lia. }
  assert (Eex : exec_c (S (S f)) M [ICall 0] s (V32 n :: st) =
                (ONormal s' (V32 (Z.of_N hp) :: st), steps, hp + Z.to_N n)).
  { change (exec_c (S (S f)) M [ICall 0] s (V32 n :: st))
      with (seq_c (step_c M (exec_c (S f) M)) [ICall 0] s (V32 n :: st)).
    cbn [seq_c]. rewrite E, Ehp'. f_equal; [f_equal; lia | lia]. }
  exists s', steps. split; [exact Eex |]. split; [exact Hst |]. split; [| exact Har'].
  unfold wbound. rewrite Eex. cbn [out_hp]. rewrite Ehp, Ehp'.
  split; [discriminate | split; [exact Hst | split; lia]].
Qed.

(** Direct allocator call sequence [[IConst I32 (Z.of_N n); ICall 0; ILocalSet k]]:
    at most 42 instructions, exact [+ n] bytes, provably OOM-free. *)
Lemma wbound_alloc_call : forall M f s (n : N) k st hp,
  nth_error (wm_funcs M) 0 = Some alloc ->
  arena (s_globals s) (s_mem s) hp ->
  n < 2 ^ 32 ->
  hp + n < 2 ^ 32 ->
  hp + n <= mem_limit M * page_size ->
  wbound M (S (S f)) [IConst I32 (Z.of_N n); ICall 0; ILocalSet k] s st (alloc_max_steps + 2) n.
Proof.
  intros M f s n k st hp Hf Har Hn H32 Hlim.
  replace [IConst I32 (Z.of_N n); ICall 0; ILocalSet k]
    with ([IConst I32 (Z.of_N n)] ++ [ICall 0] ++ [ILocalSet k]) by reflexivity.
  assert (Ewrap : wrap I32 (Z.of_N n) = Z.of_N n) by (apply wrap_small; rewrite modulus32; lia).
  eapply wbound_weaken with (W1 := 1 + (alloc_max_steps + 1)) (A1 := 0 + (n + 0)); [| lia | lia].
  apply wbound_app.
  - apply wbound_weaken with (W1 := list_sum_N (map straight_steps [IConst I32 (Z.of_N n)])) (A1 := 0);
      [apply wbound_straight; reflexivity | cbn; lia | lia].
  - intros s1 st1 E1 _.
    cbn [exec_c seq_c step_c exec_basic mkval] in E1. rewrite Ewrap in E1.
    injection E1 as <- <-.
    apply wbound_app.
    + destruct (wbound_alloc M f s (Z.of_N n) st hp Hf Har ltac:(lia) ltac:(rewrite N2Z.id; exact H32) ltac:(rewrite N2Z.id; exact Hlim))
        as [s' [steps [_ [_ [Hwb _]]]]].
      rewrite N2Z.id in Hwb. exact Hwb.
    + intros s2 st2 _ _.
      apply wbound_weaken with (W1 := list_sum_N (map straight_steps [ILocalSet k])) (A1 := 0);
        [apply wbound_straight; reflexivity | cbn; lia | lia].
Qed.

(** Exact cost of [IMemCopy]: at most [1 + B] work units, 0 arena allocation. *)
Lemma wbound_memcopy : forall M f s d src n st B,
  Z.to_N (wrap I32 n) <= B ->
  wbound M (S f) [IMemCopy] s (V32 n :: V32 src :: V32 d :: st) (1 + B) 0.
Proof.
  intros M f s d src n st B Hn. unfold wbound.
  cbn [exec_c seq_c step_c basic_work].
  assert (Hnf : exec_basic M IMemCopy s (V32 n :: V32 src :: V32 d :: st) <> OOutOfFuel)
    by apply exec_basic_no_oof.
  assert (Hhp : out_hp s (exec_basic M IMemCopy s (V32 n :: V32 src :: V32 d :: st)) = hp_of s).
  { unfold exec_basic, with_mem.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [out_hp]; unfold hp_of; cbn [s_globals]; reflexivity. }
  destruct (exec_basic M IMemCopy s (V32 n :: V32 src :: V32 d :: st)) eqn:Eo;
    (cbn [out_hp] in Hhp |- *; split; [exact Hnf | split; [lia | split; lia]]).
Qed.

(** [reset_carried]: 3 instructions, resets [hp] to carried top. *)
Lemma wbound_reset_carried : forall M f s st,
  let '(o, w, p) := exec_c (S f) M (fn_body reset_carried) s st in
  o <> OOutOfFuel /\ w <= 3 /\ p <= N.max (hp_of s) (out_hp s o).
Proof.
  intros M f [ls gs m] st.
  destruct gs as [|g0 [|g1 gs]]; try destruct g0; try destruct g1;
    cbn [fn_body reset_carried exec_c seq_c step_c exec_basic basic_work s_globals nth_error set_val with_globals out_hp vt_eqb typeof];
    unfold hp_of; cbn [s_globals]; repeat split; try discriminate; lia.
Qed.

(** [IMemFill]: at most [1 + B] work units, 0 arena allocation. *)
Lemma wbound_memfill : forall M f s d v n st B,
  Z.to_N (wrap I32 n) <= B ->
  wbound M (S f) [IMemFill] s (V32 n :: V32 v :: V32 d :: st) (1 + B) 0.
Proof.
  intros M f s d v n st B Hn. unfold wbound.
  cbn [exec_c seq_c step_c basic_work].
  assert (Hnf : exec_basic M IMemFill s (V32 n :: V32 v :: V32 d :: st) <> OOutOfFuel)
    by apply exec_basic_no_oof.
  assert (Hhp : out_hp s (exec_basic M IMemFill s (V32 n :: V32 v :: V32 d :: st)) = hp_of s).
  { unfold exec_basic, with_mem.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [out_hp]; unfold hp_of; cbn [s_globals]; reflexivity. }
  destruct (exec_basic M IMemFill s (V32 n :: V32 v :: V32 d :: st)) eqn:Eo;
    (cbn [out_hp] in Hhp |- *; split; [exact Hnf | split; [lia | split; lia]]).
Qed.

(** [IBlock]: compositional cost & peak-arena rule. *)
Lemma wbound_block : forall M f bt body s st W A,
  wbound M (S f) body s [] W A ->
  wbound M (S f) [IBlock bt body] s st (1 + W) A.
Proof.
  intros M f bt body s st W A H. unfold wbound in *.
  cbn [exec_c seq_c step_c] in H |- *.
  destruct (seq_c (step_c M (exec_c f M)) body s []) as [[o w] p].
  destruct H as [Hnf [Hw [Hp Ho]]].
  destruct o as [s' st'|k s' st'|s' st'| |]; cbn [block_out out_hp] in Ho |- *.
  - destruct (Nat.eqb (length st') (bt_arity bt)); cbn [seq_c out_hp];
      repeat split; try discriminate; lia.
  - destruct k; cbn [block_out out_hp].
    + destruct (Nat.leb (bt_arity bt) (length st')); cbn [seq_c out_hp];
        repeat split; try discriminate; lia.
    + repeat split; try discriminate; lia.
  - repeat split; try discriminate; lia.
  - repeat split; try discriminate; lia.
  - contradiction.
Qed.

(** [IIf]: compositional cost & peak-arena rule taking max over both branches. *)
Lemma wbound_if : forall M f bt a b c s st Wa Aa Wb Ab,
  wbound M (S f) a s [] Wa Aa ->
  wbound M (S f) b s [] Wb Ab ->
  wbound M (S f) [IIf bt a b] s (V32 c :: st) (1 + N.max Wa Wb) (N.max Aa Ab).
Proof.
  intros M f bt a b c s st Wa Aa Wb Ab Ha Hb. unfold wbound in *.
  cbn [exec_c seq_c step_c] in Ha, Hb |- *.
  destruct (wrap I32 c =? 0)%Z.
  - destruct (seq_c (step_c M (exec_c f M)) b s []) as [[o w] p].
    destruct Hb as [Hnf [Hw [Hp Ho]]].
    destruct o as [s' st'|k s' st'|s' st'| |]; cbn [block_out out_hp] in Ho |- *.
    + destruct (Nat.eqb (length st') (bt_arity bt)); cbn [seq_c out_hp];
        repeat split; try discriminate; lia.
    + destruct k; cbn [block_out out_hp].
      * destruct (Nat.leb (bt_arity bt) (length st')); cbn [seq_c out_hp];
          repeat split; try discriminate; lia.
      * repeat split; try discriminate; lia.
    + repeat split; try discriminate; lia.
    + repeat split; try discriminate; lia.
    + contradiction.
  - destruct (seq_c (step_c M (exec_c f M)) a s []) as [[o w] p].
    destruct Ha as [Hnf [Hw [Hp Ho]]].
    destruct o as [s' st'|k s' st'|s' st'| |]; cbn [block_out out_hp] in Ho |- *.
    + destruct (Nat.eqb (length st') (bt_arity bt)); cbn [seq_c out_hp];
        repeat split; try discriminate; lia.
    + destruct k; cbn [block_out out_hp].
      * destruct (Nat.leb (bt_arity bt) (length st')); cbn [seq_c out_hp];
          repeat split; try discriminate; lia.
      * repeat split; try discriminate; lia.
    + repeat split; try discriminate; lia.
    + repeat split; try discriminate; lia.
    + contradiction.
Qed.

(** [clear_func]: 5 instructions, resets both globals to [top]. *)
Lemma wbound_clear : forall M f top s st,
  let '(o, w, p) := exec_c (S f) M (fn_body (clear_func top)) s st in
  o <> OOutOfFuel /\ w <= 5 /\ p <= N.max (hp_of s) (out_hp s o).
Proof.
  intros M f top [ls gs m] st.
  destruct gs as [|g0 [|g1 gs]]; try destruct g0; try destruct g1;
    cbn [fn_body clear_func exec_c seq_c step_c exec_basic mkval basic_work s_globals nth_error set_val with_globals out_hp vt_eqb typeof];
    unfold hp_of, with_globals; cbn [s_globals]; repeat split; try discriminate; lia.
Qed.

(** General ranking theorem for [ILoop]: any loop with a ranking function
    [rank : state -> nat] bounded initially by [K] that strictly decreases
    on every continue ([OBranch 0]) executes at most [(K + 1) * (1 + Wb)]
    WasmSub work units, reaches peak arena at most [hp_of s0 + (K + 1) * Ab],
    and never exhausts fuel for [fuel >= K + 1 + f]. *)
Theorem wbound_loop_rank : forall M bt body (rank : state -> nat) (Inv : state -> Prop) f Wb Ab,
  (forall s, Inv s ->
     let '(o, w, p) := seq_c (step_c M (exec_c f M)) body s [] in
     o <> OOutOfFuel /\ w <= Wb /\ p <= hp_of s + Ab /\ out_hp s o <= hp_of s + Ab /\
     (forall s' st', o = OBranch 0 s' st' -> (rank s' < rank s)%nat /\ Inv s')) ->
  forall K s st,
    Inv s -> (rank s <= K)%nat ->
    wbound M (S (K + f)) [ILoop bt body] s st ((N.of_nat K + 1) * (1 + Wb)) ((N.of_nat K + 1) * Ab).
Proof.
  intros M bt body rank Inv f Wb Ab Hbody K.
  induction K as [|K IH]; intros s st Hinv Hrk.
  - (* K = 0: loop cannot take back-edge *)
    unfold wbound. cbn [exec_c seq_c step_c].
    specialize (Hbody s Hinv).
    destruct (seq_c (step_c M (exec_c f M)) body s []) as [[o w] p] eqn:E1.
    destruct Hbody as [Hnf [Hw [Hp [Ho Hbr]]]].
    replace (0 + f)%nat with f by lia. rewrite E1.
    destruct o as [s' st' | [|k] s' st' | s' st' | |].
    + (* ONormal *)
      cbn [block_out].
      destruct (Nat.eqb (length st') (bt_arity bt)) eqn:Elen; cbn [out_hp] in Ho |- *;
        repeat split; try discriminate; lia.
    + (* OBranch 0: impossible since rank s' < rank s <= 0 *)
      exfalso. destruct (Hbr s' st' eq_refl) as [Hlt _]. lia.
    + (* OBranch (S k) *)
      cbn [block_out]. destruct k as [|k']; cbn [out_hp] in Ho |- *.
      * destruct (Nat.eqb (length st') (bt_arity bt)); cbn [out_hp]; repeat split; try discriminate; lia.
      * repeat split; try discriminate; lia.
    + (* OReturn *) cbn [block_out out_hp] in Ho |- *; repeat split; try discriminate; lia.
    + (* OTrap *) cbn [block_out out_hp] in Ho |- *; repeat split; try discriminate; lia.
    + (* OOutOfFuel *) contradiction.
  - (* S K *)
    unfold wbound.
    change (exec_c (S (S K + f)) M [ILoop bt body] s st)
      with (seq_c (step_c M (exec_c (S (K + f)) M)) [ILoop bt body] s st).
    cbn [seq_c step_c].
    pose proof (Hbody s Hinv) as Hb.
    destruct (seq_c (step_c M (exec_c f M)) body s []) as [[o w] p] eqn:E1.
    destruct Hb as [Hnf [Hw [Hp [Ho Hbr]]]].
    assert (Emono : seq_c (step_c M (exec_c (S (K + f)) M)) body s [] = (o, w, p)).
    { rewrite <- E1. apply seq_c_mono; [| rewrite E1; exact Hnf].
      intros i _ s0 st0 Hne. apply step_c_mono; [| exact Hne].
      intros is' s1 st1 Hne'. apply exec_c_mono_fuel; [lia | exact Hne']. }
    rewrite Emono.
    destruct o as [s' st' | [|k] s' st' | s' st' | |].
    + (* ONormal *)
      cbn [block_out].
      destruct (Nat.eqb (length st') (bt_arity bt)); cbn [out_hp] in Ho |- *;
        repeat split; try discriminate; nia.
    + (* OBranch 0: recurse on K *)
      destruct (Hbr s' st' eq_refl) as [Hlt Hinv'].
      cbn [out_hp] in Ho.
      pose proof (IH s' st Hinv' ltac:(lia)) as Hrec.
      unfold wbound in Hrec.
      destruct (exec_c (S (K + f)) M [ILoop bt body] s' st) as [[o2 w2] p2] eqn:E2.
      destruct Hrec as [Hnf2 [Hw2 [Hp2 Ho2]]].
      destruct o2 as [s2 st2 | k2 s2 st2 | s2 st2 | |]; cbn [out_hp] in Ho2 |- *;
        repeat split; try exact Hnf2; try discriminate; nia.
    + (* OBranch (S k) *)
      cbn [block_out]. destruct k as [|k']; cbn [out_hp] in Ho |- *.
      * destruct (Nat.eqb (length st') (bt_arity bt)); cbn [out_hp]; repeat split; try discriminate; nia.
      * repeat split; try discriminate; nia.
    + (* OReturn *) cbn [block_out out_hp] in Ho |- *; repeat split; try discriminate; nia.
    + (* OTrap *) cbn [block_out out_hp] in Ho |- *; repeat split; try discriminate; nia.
    + (* OOutOfFuel *) contradiction.
Qed.

(** ** Part 2: Proved Wasm linear-memory footprint bounds from CostCheck *)

(** Heap bytes occupied by a value beyond its inline record slot in [GirWasm]. *)
Fixpoint val_wasm_bytes (v : value) : N :=
  match v with
  | VUnit | VBool _ | VInt _ | VNil => 0
  | VStr s => N.of_nat (String.length s)
  | VPair a b | VCons a b => 16 + val_wasm_bytes a + val_wasm_bytes b
  | VInl a | VInr a => 16 + val_wasm_bytes a
  end.

Lemma val_wasm_bytes_le_16 : forall v, val_wasm_bytes v <= 16 * N.of_nat (vsize v).
Proof.
  induction v as [| | |s|a IHa b IHb|a IHa|a IHa| |a IHa b IHb]; cbn [val_wasm_bytes vsize]; lia.
Qed.

Lemma val_wasm_bytes_typed : forall v t,
  check_value v t = true ->
  match t with
  | TUnit | TBool | TInt => val_wasm_bytes v = 0
  | TStr => val_wasm_bytes v = N.of_nat (vsize v - 1)
  | _ => val_wasm_bytes v <= 16 * N.of_nat (vsize v)
  end.
Proof.
  intros v t Ht. destruct t; try apply val_wasm_bytes_le_16;
    destruct v; cbn [check_value] in Ht; try discriminate; cbn [val_wasm_bytes vsize]; lia.
Qed.

Definition row_wasm_bytes (ts : list ty) (vs : list value) : N :=
  msize (YT (map ty_gty ts)) + list_sum_N (map val_wasm_bytes vs).

Definition db_wasm_bytes (D : list reldecl) (d : db) : N :=
  list_sum_N (map (fun f =>
    match cols D (fst f) with
    | Some ts => row_wasm_bytes ts (snd f)
    | None => 0
    end) d).

(** Static per-column heap byte bound using [CostAnalysis.col_lim] (proved
    [always len(x) <= N] string bounds) when available, else [S]. *)
Definition col_wasm_bytes (cp : cplan) (lims : list (rel * nat * nat)) (Sv : N) (r : rel) (k : nat) (t : ty) : N :=
  let b := match col_lim cp lims r k with Some m => N.min Sv (N.of_nat m) | None => Sv end in
  match t with
  | TUnit | TBool | TInt => 0
  | TStr => b - 1
  | TProd _ _ | TSum _ _ | TList _ => 16 * b
  end.

Fixpoint cols_wasm_bytes (cp : cplan) (lims : list (rel * nat * nat)) (Sv : N) (r : rel) (k : nat) (ts : list ty) : N :=
  match ts with
  | [] => 0
  | t :: rest => col_wasm_bytes cp lims Sv r k t + cols_wasm_bytes cp lims Sv r (Datatypes.S k) rest
  end.

Definition rel_row_wasm_bytes (cp : cplan) (lims : list (rel * nat * nat)) (Sv : N) (r : rel) : N :=
  match cols (an_D cp) r with
  | Some ts => msize (YT (map ty_gty ts)) + cols_wasm_bytes cp lims Sv r 0 ts
  | None => 0
  end.

Lemma row_wasm_bytes_le : forall cp lims sg r vs ts,
  cols (an_D cp) r = Some ts ->
  check_values vs ts = true ->
  vals_okb sg vs = true ->
  ints_vals cp lims (Z.of_N (sg (izsym (an_R cp)))) r 0 vs = true ->
  row_wasm_bytes ts vs <= rel_row_wasm_bytes cp lims (sg 0%nat) r.
Proof.
  intros cp lims sg r vs ts Hcols Hcv Hvo Hin.
  unfold row_wasm_bytes, rel_row_wasm_bytes. rewrite Hcols.
  assert (Hgo : forall k vs0 ts0,
    check_values vs0 ts0 = true ->
    vals_okb sg vs0 = true ->
    ints_vals cp lims (Z.of_N (sg (izsym (an_R cp)))) r k vs0 = true ->
    list_sum_N (map val_wasm_bytes vs0) <= cols_wasm_bytes cp lims (sg 0%nat) r k ts0).
  { intros k vs0. revert k. induction vs0 as [|v vs0 IH]; intros k [|t ts0] Hc Hv Hi.
    - cbn [map list_sum_N cols_wasm_bytes]. lia.
    - cbn [check_values] in Hc. discriminate.
    - cbn [check_values] in Hc. discriminate.
    - cbn [check_values] in Hc. apply andb_true_iff in Hc as [Hvt Hct].
      cbn [vals_okb forallb] in Hv. apply andb_true_iff in Hv as [Hv1 Hvs].
      fold (vals_okb sg vs0) in Hvs. apply N.leb_le in Hv1.
      cbn [ints_vals] in Hi. apply andb_true_iff in Hi as [Hi1 His]. apply andb_true_iff in Hi1 as [_ Hlim].
      cbn [map list_sum_N cols_wasm_bytes].
      pose proof (IH (Datatypes.S k) ts0 Hct Hvs His) as Hrest.
      pose proof (val_wasm_bytes_typed v t Hvt) as Hty.
      unfold col_wasm_bytes.
      destruct (col_lim cp lims r k) as [m|] eqn:Ecl.
      + apply Nat.leb_le in Hlim. destruct t; lia.
      + destruct t; lia. }
  pose proof (Hgo 0%nat vs ts Hcv Hvo Hin). lia.
Qed.

Definition cap_of (caps : list (rel * nat)) (r : rel) : option N :=
  match find (fun c => String.eqb (fst c) r) caps with
  | Some (_, n) => Some (N.of_nat n)
  | None => None
  end.

Definition state_rels_of (cp : cplan) : list rel :=
  uniq (map rname (filter (fun rd => match rrole rd with State => true | _ => false end) (an_D cp))).

Definition input_rels_of (cp : cplan) : list rel :=
  uniq (map rname (filter (fun rd => match rrole rd with Input => true | _ => false end) (an_D cp))).

Definition derived_rels_of (cp : cplan) : list rel :=
  uniq (map rname (filter (fun rd => match rrole rd with Derived | Output => true | _ => false end) (an_D cp))).

(** Tight static upper bound on the Wasm linear-memory footprint of all
    carried state facts: takes the smaller of the per-relation cap sum
    and [Nst * max_state_row_bytes]. *)
Definition wasm_state_bytes (cp : cplan) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> N) : N :=
  let srs := state_rels_of cp in
  let by_cap := list_sum_N (map (fun r =>
    let cnt := match cap_of caps r with Some c => N.min (sg 2%nat) c | None => sg 2%nat end in
    cnt * rel_row_wasm_bytes cp lims (sg 0%nat) r) srs) in
  let max_row := fold_left N.max (map (rel_row_wasm_bytes cp lims (sg 0%nat)) srs) 0 in
  N.min by_cap (sg 2%nat * max_row).

(** Tight static upper bound on the Wasm linear-memory footprint of a tick's
    input facts: takes the smaller of the per-relation [ilb] sum and
    [Nin * max_input_row_bytes]. *)
Definition wasm_input_bytes (cp : cplan) (lims : list (rel * nat * nat)) (sg : nat -> N) : N :=
  let irs := input_rels_of cp in
  let by_rel := list_sum_N (map (fun r =>
    N.min (sg 1%nat) (bevalN sg (ilb (an_R cp) r)) * rel_row_wasm_bytes cp lims (sg 0%nat) r) irs) in
  let max_row := fold_left N.max (map (rel_row_wasm_bytes cp lims (sg 0%nat)) irs) 0 in
  N.min by_rel (sg 1%nat * max_row).

(** Static upper bound on all derived and output tables produced in one tick. *)
Definition wasm_derived_bytes (cp : cplan) (lims : list (rel * nat * nat)) (sg : nat -> N) : N :=
  list_sum_N (map (fun r =>
    bevalN sg (ctb (an_R cp) r) * rel_row_wasm_bytes cp lims (bevalN sg (szb (an_R cp) r)) r)
    (derived_rels_of cp)).

(** Total peak linear-memory arena bytes for a tick (headers + static data
    + 2x carried state for copy/growth + input image + 2x derived/output
    tables + list/sort scratch). *)
Definition wasm_peak_bytes (static_top : N) (cp : cplan) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (sg : nat -> N) : N :=
  let st_b := wasm_state_bytes cp lims caps sg in
  let in_b := wasm_input_bytes cp lims sg in
  let dv_b := wasm_derived_bytes cp lims sg in
  let tot_facts := sg 2%nat + sg 1%nat +
    list_sum_N (map (fun r => bevalN sg (ctb (an_R cp) r)) (derived_rels_of cp)) in
  round8 static_top + 2 * st_b + in_b + 2 * dv_b + 16 * tot_facts.

Definition wasm_pages_needed (bytes : N) : N :=
  if bytes =? 0 then 1 else (bytes + page_size - 1) / page_size.

Theorem wasm_pages_cover_peak : forall bytes, bytes <= wasm_pages_needed bytes * page_size.
Proof.
  intros bytes. unfold wasm_pages_needed, page_size.
  destruct (bytes =? 0) eqn:Ez.
  - apply N.eqb_eq in Ez. subst. lia.
  - pose proof (N.div_mod (bytes + 65536 - 1) 65536 ltac:(lia)) as Hdm.
    pose proof (N.mod_lt (bytes + 65536 - 1) 65536 ltac:(lia)) as Hml.
    lia.
Qed.

(** Helpers for proving [db_wasm_bytes <= wasm_state_bytes] and [wasm_input_bytes]. *)

Lemma list_sum_N_map_le : forall {A} (f : A -> N) (M : N) (l : list A),
  (forall x, In x l -> f x <= M) ->
  list_sum_N (map f l) <= N.of_nat (length l) * M.
Proof.
  intros A f M. induction l as [|x r IH]; intros H; cbn [map list_sum_N length]; [lia |].
  pose proof (H x (or_introl eq_refl)).
  pose proof (IH (fun y Hy => H y (or_intror Hy))).
  lia.
Qed.

Lemma list_sum_N_partition : forall (rs : list rel) (g : fact -> N) (d : db),
  (forall f, In f d -> In (fst f) rs) ->
  list_sum_N (map g d) <=
  list_sum_N (map (fun r => list_sum_N (map g (filter (fun f => String.eqb (fst f) r) d))) rs).
Proof.
  intros rs g d. induction d as [|f d IH]; intros H.
  - cbn [map list_sum_N]. lia.
  - cbn [map list_sum_N].
    assert (Hrest : list_sum_N (map g d) <=
      list_sum_N (map (fun r => list_sum_N (map g (filter (fun x => String.eqb (fst x) r) d))) rs))
      by (apply IH; intros x Hx; apply H; right; exact Hx).
    assert (Hstep : forall l, In (fst f) l ->
      g f + list_sum_N (map (fun r => list_sum_N (map g (filter (fun x => String.eqb (fst x) r) d))) l) <=
      list_sum_N (map (fun r => list_sum_N (map g (filter (fun x => String.eqb (fst x) r) (f :: d)))) l)).
    { induction l as [|r l IHl]; intros Hin; [contradiction |].
      cbn [map list_sum_N].
      change (filter (fun x => String.eqb (fst x) r) (f :: d)) with
        (if String.eqb (fst f) r then f :: filter (fun x => String.eqb (fst x) r) d
         else filter (fun x => String.eqb (fst x) r) d).
      destruct (String.eqb (fst f) r) eqn:Er.
      - cbn [map list_sum_N].
        assert (Hge : forall l0,
          list_sum_N (map (fun r0 => list_sum_N (map g (filter (fun x => String.eqb (fst x) r0) d))) l0) <=
          list_sum_N (map (fun r0 => list_sum_N (map g (filter (fun x => String.eqb (fst x) r0) (f :: d)))) l0)).
        { induction l0 as [|r0 l0 IH0]; [cbn; lia |].
          cbn [map list_sum_N].
          change (filter (fun x => String.eqb (fst x) r0) (f :: d)) with
            (if String.eqb (fst f) r0 then f :: filter (fun x => String.eqb (fst x) r0) d
             else filter (fun x => String.eqb (fst x) r0) d).
          destruct (String.eqb (fst f) r0); cbn [map list_sum_N]; lia. }
        pose proof (Hge l). lia.
      - destruct Hin as [Heq | Hin]; [subst r; rewrite String.eqb_refl in Er; discriminate |].
        pose proof (IHl Hin). lia. }
    pose proof (Hstep rs (H f (or_introl eq_refl))). lia.
Qed.

Lemma in_uniq_iff : forall (l : list rel) x, In x (uniq l) <-> In x l.
Proof.
  induction l as [|y l IH]; intros x; cbn [uniq]; [tauto |].
  destruct (Rules.mem y l) eqn:Em.
  - rewrite IH. split; [right; auto |]. intros [<- | Hx]; [apply mem_iff, Em | exact Hx].
  - cbn [In]. rewrite IH. tauto.
Qed.

Lemma state_rels_of_in : forall cp r d,
  find_decl (an_D cp) r = Some d -> rrole d = State -> In r (state_rels_of cp).
Proof.
  intros cp r d Hfd Hro. unfold state_rels_of. apply in_uniq_iff.
  apply in_map_iff. exists d. split; [| apply filter_In; split; [| rewrite Hro; reflexivity]].
  - clear Hro. induction (an_D cp) as [|x xs IH]; cbn [find_decl] in Hfd; [discriminate |].
    destruct (String.eqb (rname x) r) eqn:Er.
    + apply String.eqb_eq in Er. injection Hfd as <-. exact Er.
    + exact (IH Hfd).
  - clear Hro. induction (an_D cp) as [|x xs IH]; cbn [find_decl] in Hfd; [discriminate |].
    destruct (String.eqb (rname x) r); [injection Hfd as <-; left; reflexivity | right; exact (IH Hfd)].
Qed.

Lemma input_rels_of_in : forall cp r d,
  find_decl (an_D cp) r = Some d -> rrole d = Input -> In r (input_rels_of cp).
Proof.
  intros cp r d Hfd Hro. unfold input_rels_of. apply in_uniq_iff.
  apply in_map_iff. exists d. split; [| apply filter_In; split; [| rewrite Hro; reflexivity]].
  - clear Hro. induction (an_D cp) as [|x xs IH]; cbn [find_decl] in Hfd; [discriminate |].
    destruct (String.eqb (rname x) r) eqn:Er.
    + apply String.eqb_eq in Er. injection Hfd as <-. exact Er.
    + exact (IH Hfd).
  - clear Hro. induction (an_D cp) as [|x xs IH]; cbn [find_decl] in Hfd; [discriminate |].
    destruct (String.eqb (rname x) r); [injection Hfd as <-; left; reflexivity | right; exact (IH Hfd)].
Qed.

Lemma cap_of_ok : forall caps d r c,
  capsb caps d = true ->
  cap_of caps r = Some c ->
  N.of_nat (length (filter (fun f => String.eqb (fst f) r) d)) <= c.
Proof.
  intros caps d r c Hcap Hfind. unfold cap_of in Hfind.
  destruct (find (fun x => String.eqb (fst x) r) caps) as [[r0 n]|] eqn:Ef; [| discriminate].
  injection Hfind as <-. apply find_some in Ef as [Hin Er].
  cbn [fst] in Er. apply String.eqb_eq in Er. subst r0.
  pose proof (capsb_ok caps d Hcap r n Hin) as Hle. lia.
Qed.

Lemma fold_left_max_ge : forall l acc x, In x l -> x <= fold_left N.max l acc.
Proof. exact fold_left_max_ge_in. Qed.

Lemma filter_len_le : forall {A} (p : A -> bool) (l : list A),
  N.of_nat (length (filter p l)) <= N.of_nat (length l).
Proof.
  induction l as [|x l IH]; cbn; [lia | destruct (p x); cbn; lia].
Qed.

(** Axiom-free soundness of [wasm_state_bytes]: every state [s] passing
    [CostCheck.state_okb] occupies at most [wasm_state_bytes] bytes in
    [GirWasm]'s linear-memory representation. *)
Theorem state_wasm_bytes_sound : forall cp keys lims caps sg s,
  state_okb cp keys lims caps sg s = true ->
  (forall f, In f s -> exists d, find_decl (an_D cp) (fst f) = Some d /\ rrole d = State) ->
  db_wasm_bytes (an_D cp) s <= wasm_state_bytes cp lims caps sg.
Proof.
  intros cp keys lims caps sg s Hst Hrole.
  unfold state_okb in Hst.
  apply andb_true_iff in Hst as [Hst Hcap].
  apply andb_true_iff in Hst as [Hst Hfv].
  apply andb_true_iff in Hst as [Hst Hints].
  apply andb_true_iff in Hst as [Hst _].
  apply andb_true_iff in Hst as [Hlen Hdb].
  apply N.leb_le in Hlen.
  pose proof (db_okb_ok (an_D cp) s Hdb) as Hdbok.
  assert (Hfact_le : forall f, In f s ->
    (match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end) <=
    rel_row_wasm_bytes cp lims (sg 0%nat) (fst f)).
  { intros f Hf. destruct (Hdbok f Hf) as [ts [Hcols Hcv]]. rewrite Hcols.
    unfold ints_okb in Hints.
    rewrite forallb_forall in Hfv, Hints.
    specialize (Hfv f Hf). apply andb_true_iff in Hfv as [_ Hvo].
    specialize (Hints f Hf).
    exact (row_wasm_bytes_le cp lims sg (fst f) (snd f) ts Hcols Hcv Hvo Hints). }
  assert (Hinsr : forall f, In f s -> In (fst f) (state_rels_of cp)).
  { intros f Hf. destruct (Hrole f Hf) as [d [Hfd Hro]]. exact (state_rels_of_in cp (fst f) d Hfd Hro). }
  unfold wasm_state_bytes. apply N.min_glb.
  - (* sum by state relation *)
    unfold db_wasm_bytes.
    eapply N.le_trans; [apply list_sum_N_partition with (rs := state_rels_of cp); exact Hinsr |].
    assert (Hgo : forall l,
      list_sum_N (map (fun r => list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                                 (filter (fun f => String.eqb (fst f) r) s))) l) <=
      list_sum_N (map (fun r => (match cap_of caps r with Some c => N.min (sg 2%nat) c | None => sg 2%nat end) *
                                rel_row_wasm_bytes cp lims (sg 0%nat) r) l)).
    { induction l as [|r l IH]; [cbn; lia |].
      cbn [map list_sum_N].
      assert (Hone : list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                     (filter (fun f => String.eqb (fst f) r) s)) <=
                     N.of_nat (length (filter (fun f => String.eqb (fst f) r) s)) * rel_row_wasm_bytes cp lims (sg 0%nat) r).
      { apply list_sum_N_map_le. intros f Hf. apply filter_In in Hf as [Hf Er].
        apply String.eqb_eq in Er. rewrite <- Er. exact (Hfact_le f Hf). }
      assert (Hcnt : N.of_nat (length (filter (fun f => String.eqb (fst f) r) s)) <=
                     match cap_of caps r with Some c => N.min (sg 2%nat) c | None => sg 2%nat end).
      { pose proof (filter_len_le (fun f => String.eqb (fst f) r) s) as Hfl.
        destruct (cap_of caps r) as [c|] eqn:Ec; [| exact (N.le_trans _ _ _ Hfl Hlen)].
        apply N.min_glb; [exact (N.le_trans _ _ _ Hfl Hlen) | exact (cap_of_ok caps s r c Hcap Ec)]. }
      nia. }
    exact (Hgo (state_rels_of cp)).
  - (* Nst * max_row *)
    unfold db_wasm_bytes.
    eapply N.le_trans; [apply list_sum_N_map_le with (M := fold_left N.max (map (rel_row_wasm_bytes cp lims (sg 0%nat)) (state_rels_of cp)) 0) |].
    + intros f Hf. eapply N.le_trans; [exact (Hfact_le f Hf) |].
      apply fold_left_max_ge, in_map, Hinsr, Hf.
    + apply N.mul_le_mono_r; exact Hlen.
Qed.

(** Axiom-free soundness of [wasm_input_bytes]: every input database [inputs]
    passing [CostCheck.inputs_okb] and [db_ok] occupies at most
    [wasm_input_bytes] bytes in [GirWasm]'s linear-memory representation. *)
Theorem input_wasm_bytes_sound : forall cp keys lims sg inputs,
  inputs_okb cp keys lims sg inputs = true ->
  db_ok (an_D cp) inputs ->
  (forall f, In f inputs -> exists d, find_decl (an_D cp) (fst f) = Some d /\ rrole d = Input) ->
  db_wasm_bytes (an_D cp) inputs <= wasm_input_bytes cp lims sg.
Proof.
  intros cp keys lims sg inputs Hin Hdbok Hrole.
  unfold inputs_okb in Hin.
  apply andb_true_iff in Hin as [Hin Hfv].
  apply andb_true_iff in Hin as [Hin Hints].
  apply andb_true_iff in Hin as [Hin _].
  apply andb_true_iff in Hin as [Hlen Hilb].
  apply N.leb_le in Hlen.
  assert (Hfact_le : forall f, In f inputs ->
    (match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end) <=
    rel_row_wasm_bytes cp lims (sg 0%nat) (fst f)).
  { intros f Hf. destruct (Hdbok f Hf) as [ts [Hcols Hcv]]. rewrite Hcols.
    unfold ints_okb in Hints.
    rewrite forallb_forall in Hfv, Hints.
    specialize (Hfv f Hf). apply andb_true_iff in Hfv as [_ Hvo].
    specialize (Hints f Hf).
    exact (row_wasm_bytes_le cp lims sg (fst f) (snd f) ts Hcols Hcv Hvo Hints). }
  assert (Hinir : forall f, In f inputs -> In (fst f) (input_rels_of cp)).
  { intros f Hf. destruct (Hrole f Hf) as [d [Hfd Hro]]. exact (input_rels_of_in cp (fst f) d Hfd Hro). }
  unfold wasm_input_bytes. apply N.min_glb.
  - unfold db_wasm_bytes.
    eapply N.le_trans; [apply list_sum_N_partition with (rs := input_rels_of cp); exact Hinir |].
    assert (Hgo : forall l,
      list_sum_N (map (fun r => list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                                 (filter (fun f => String.eqb (fst f) r) inputs))) l) <=
      list_sum_N (map (fun r => N.min (sg 1%nat) (bevalN sg (ilb (an_R cp) r)) *
                                rel_row_wasm_bytes cp lims (sg 0%nat) r) l)).
    { induction l as [|r l IH]; [cbn; lia |].
      cbn [map list_sum_N].
      assert (Hone : list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                     (filter (fun f => String.eqb (fst f) r) inputs)) <=
                     N.of_nat (length (filter (fun f => String.eqb (fst f) r) inputs)) * rel_row_wasm_bytes cp lims (sg 0%nat) r).
      { apply list_sum_N_map_le. intros f Hf. apply filter_In in Hf as [Hf Er].
        apply String.eqb_eq in Er. rewrite <- Er. exact (Hfact_le f Hf). }
      assert (Hcnt : N.of_nat (length (filter (fun f => String.eqb (fst f) r) inputs)) <=
                     N.min (sg 1%nat) (bevalN sg (ilb (an_R cp) r))).
      { pose proof (filter_len_le (fun f => String.eqb (fst f) r) inputs) as Hfl.
        apply N.min_glb; [exact (N.le_trans _ _ _ Hfl Hlen) |].
        destruct (filter (fun f => String.eqb (fst f) r) inputs) as [|f0 fs] eqn:Efl; [cbn; lia |].
        assert (Hf0 : In f0 inputs /\ String.eqb (fst f0) r = true)
          by (apply (proj1 (filter_In (fun f => String.eqb (fst f) r) f0 inputs)); rewrite Efl; left; reflexivity).
        destruct Hf0 as [Hf0 Er0]. apply String.eqb_eq in Er0. subst r.
        rewrite forallb_forall in Hfv, Hilb.
        specialize (Hfv f0 Hf0). apply andb_true_iff in Hfv as [Hfv _]. apply andb_true_iff in Hfv as [Hm _].
        apply mem_iff in Hm. specialize (Hilb (fst f0) Hm). rewrite Efl in Hilb. apply N.leb_le, Hilb. }
      nia. }
    exact (Hgo (input_rels_of cp)).
  - unfold db_wasm_bytes.
    eapply N.le_trans; [apply list_sum_N_map_le with (M := fold_left N.max (map (rel_row_wasm_bytes cp lims (sg 0%nat)) (input_rels_of cp)) 0) |].
    + intros f Hf. eapply N.le_trans; [exact (Hfact_le f Hf) |].
      apply fold_left_max_ge, in_map, Hinir, Hf.
    + apply N.mul_le_mono_r; exact Hlen.
Qed.

(** ** Part 3: Route-specialized Wasm peak memory & instruction budget *)

(** Static upper bound on the Wasm instructions executed per tick for a
    compiled case, scaling the proved reference cost [sandbox_W] by the
    per-operation Wasm instruction factor plus [keep_tabs] / [move_tab]
    overhead over carried state and output epilogue overhead. *)
Definition wasm_instr_budget (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat))
    (caps : list (rel * nat)) (sg : nat -> N) : N :=
  let w_ref := sandbox_W cp keys lims sg in
  let keep_work := 32 * sg 2%nat + 2 * wasm_state_bytes cp lims caps sg in
  let epi_work := 40 * (sg 1%nat + list_sum_N (map (fun r => bevalN sg (ctb (an_R cp) r)) (derived_rels_of cp))) in
  64 + 8 * w_ref + keep_work + epi_work.

Definition case_wasm_peak (static_top : N) (p : prog) (keys : list (rel * list nat))
    (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (S Nin Nst Zl : N) (c : rcase) : N :=
  let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
  wasm_peak_bytes static_top cp lims caps sg.

Definition case_wasm_instrs (p : prog) (keys : list (rel * list nat))
    (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (S Nin Nst Zl : N) (c : rcase) : N :=
  let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
  wasm_instr_budget cp keys lims caps sg.

Definition routed_wasm_peak_bytes (static_top : N) (p : prog) (keys : list (rel * list nat))
    (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (S Nin Nst Zl : N) (cs : list rcase) : N :=
  fold_left N.max
    (map (fun c =>
      let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
      let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
      wasm_peak_bytes static_top cp lims caps sg) (full_cases cs)) 0.

Definition routed_wasm_instrs (p : prog) (keys : list (rel * list nat))
    (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (S Nin Nst Zl : N) (cs : list rcase) : N :=
  fold_left N.max (map (case_wasm_instrs p keys lims caps S Nin Nst Zl) (full_cases cs)) 0.

Theorem routed_wasm_peak_ge_case : forall static_top p keys lims caps S Nin Nst Zl cs c,
  In c (full_cases cs) ->
  let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
  wasm_peak_bytes static_top cp lims caps sg <=
  routed_wasm_peak_bytes static_top p keys lims caps S Nin Nst Zl cs.
Proof.
  intros static_top p keys lims caps S Nin Nst Zl cs c Hc.
  unfold routed_wasm_peak_bytes. apply fold_left_max_ge_in.
  exact (in_map (fun c0 =>
    let cp := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c0) in
    let sg := sandbox_symbols cp keys lims caps S Nin Nst Zl in
    wasm_peak_bytes static_top cp lims caps sg) (full_cases cs) c Hc).
Qed.

Theorem routed_wasm_instrs_ge_case : forall p keys lims caps S Nin Nst Zl cs c,
  In c (full_cases cs) ->
  case_wasm_instrs p keys lims caps S Nin Nst Zl c <=
  routed_wasm_instrs p keys lims caps S Nin Nst Zl cs.
Proof.
  intros p keys lims caps S Nin Nst Zl cs c Hc.
  unfold routed_wasm_instrs. apply fold_left_max_ge_in, in_map, Hc.
Qed.

(** Headline memory-footprint soundness under route dispatch: for every valid
    tick (state [s] + [inputs]), the linear-memory footprint of [s] and
    [inputs] fits strictly inside the routed peak bound and the computed
    64 KiB Wasm page count covers it without OOM. *)
Theorem routed_wasm_mem_sound : forall static_top p keys lims caps S Nin Nst Zl cs s inputs,
  let c := pick_case (full_cases cs) inputs in
  let cp_c := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg_c := sandbox_symbols cp_c keys lims caps S Nin Nst Zl in
  state_okb cp_c keys lims caps sg_c s = true ->
  inputs_okb cp_c keys lims sg_c inputs = true ->
  db_ok (an_D cp_c) inputs ->
  (forall f, In f s -> exists d, find_decl (an_D cp_c) (fst f) = Some d /\ rrole d = State) ->
  (forall f, In f inputs -> exists d, find_decl (an_D cp_c) (fst f) = Some d /\ rrole d = Input) ->
  round8 static_top + db_wasm_bytes (an_D cp_c) s + db_wasm_bytes (an_D cp_c) inputs <=
  wasm_pages_needed (routed_wasm_peak_bytes static_top p keys lims caps S Nin Nst Zl cs) * page_size.
Proof.
  intros static_top p keys lims caps S Nin Nst Zl cs s inputs c cp_c sg_c Hst Hin Hdbok Hsrole Hirole.
  pose proof (state_wasm_bytes_sound cp_c keys lims caps sg_c s Hst Hsrole) as Hsb.
  pose proof (input_wasm_bytes_sound cp_c keys lims sg_c inputs Hin Hdbok Hirole) as Hib.
  pose proof (routed_wasm_peak_ge_case static_top p keys lims caps S Nin Nst Zl cs c (pick_full_case_in cs inputs)) as Hrc.
  pose proof (wasm_pages_cover_peak (routed_wasm_peak_bytes static_top p keys lims caps S Nin Nst Zl cs)) as Hpg.
  unfold wasm_peak_bytes in Hrc.
  fold cp_c sg_c in Hrc.
  clear Hst Hin Hdbok Hsrole Hirole.
  clearbody sg_c cp_c c.
  lia.
Qed.

(** Axiom-free soundness of [wasm_derived_bytes]: any well-typed derived/output
    database [d] whose per-relation counts and value sizes satisfy [ctb] and
    [szb] occupies at most [wasm_derived_bytes] bytes in [GirWasm]'s layout. *)
Theorem derived_wasm_bytes_sound : forall cp lims sg d,
  db_ok (an_D cp) d ->
  (forall f, In f d -> exists rd, find_decl (an_D cp) (fst f) = Some rd /\
    (rrole rd = Derived \/ rrole rd = Output)) ->
  (forall r, In r (derived_rels_of cp) ->
    N.of_nat (length (filter (fun f => String.eqb (fst f) r) d)) <= bevalN sg (ctb (an_R cp) r)) ->
  (forall f, In f d ->
    forall v, In v (snd f) -> N.of_nat (vsize v) <= bevalN sg (szb (an_R cp) (fst f))) ->
  ints_okb cp lims sg d = true ->
  db_wasm_bytes (an_D cp) d <= wasm_derived_bytes cp lims sg.
Proof.
  intros cp lims sg d Hdbok Hdrole Hcnt Hsz Hints.
  assert (Hdin : forall f, In f d -> In (fst f) (derived_rels_of cp)).
  { intros f Hf. destruct (Hdrole f Hf) as [rd [Hfd Hro]].
    unfold derived_rels_of. apply in_uniq_iff, in_map_iff.
    exists rd.
    assert (En : rname rd = fst f /\ In rd (an_D cp)).
    { clear -Hfd. induction (an_D cp) as [|x xs IH]; cbn [find_decl] in Hfd; [discriminate |].
      destruct (String.eqb (rname x) (fst f)) eqn:Er.
      - apply String.eqb_eq in Er. injection Hfd as <-. split; [exact Er | left; reflexivity].
      - destruct (IH Hfd) as [En Hin]. split; [exact En | right; exact Hin]. }
    destruct En as [Er Hin]. split; [exact Er |].
    apply filter_In. split; [exact Hin | destruct Hro as [-> | ->]; reflexivity]. }
  assert (Hfact_le : forall f, In f d ->
    (match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end) <=
    rel_row_wasm_bytes cp lims (bevalN sg (szb (an_R cp) (fst f))) (fst f)).
  { intros f Hf. destruct (Hdbok f Hf) as [ts [Hcols Hcv]]. rewrite Hcols.
    unfold ints_okb in Hints. rewrite forallb_forall in Hints. specialize (Hints f Hf).
    unfold row_wasm_bytes, rel_row_wasm_bytes. rewrite Hcols.
    assert (Hgo : forall k vs0 ts0,
      check_values vs0 ts0 = true ->
      (forall v, In v vs0 -> N.of_nat (vsize v) <= bevalN sg (szb (an_R cp) (fst f))) ->
      ints_vals cp lims (Z.of_N (sg (izsym (an_R cp)))) (fst f) k vs0 = true ->
      list_sum_N (map val_wasm_bytes vs0) <= cols_wasm_bytes cp lims (bevalN sg (szb (an_R cp) (fst f))) (fst f) k ts0).
    { intros k vs0. revert k. induction vs0 as [|v vs0 IH]; intros k [|t ts0] Hc Hv Hi.
      - cbn [map list_sum_N cols_wasm_bytes]. lia.
      - cbn [check_values] in Hc. discriminate.
      - cbn [check_values] in Hc. discriminate.
      - cbn [check_values] in Hc. apply andb_true_iff in Hc as [Hvt Hct].
        cbn [ints_vals] in Hi. apply andb_true_iff in Hi as [Hi1 His]. apply andb_true_iff in Hi1 as [_ Hlim].
        cbn [map list_sum_N cols_wasm_bytes].
        pose proof (IH (Datatypes.S k) ts0 Hct (fun x Hx => Hv x (or_intror Hx)) His) as Hrest.
        pose proof (val_wasm_bytes_typed v t Hvt) as Hty.
        pose proof (Hv v (or_introl eq_refl)) as Hv1.
        unfold col_wasm_bytes.
        destruct (col_lim cp lims (fst f) k) as [m|] eqn:Ecl.
        + apply Nat.leb_le in Hlim. destruct t; lia.
        + destruct t; lia. }
    pose proof (Hgo 0%nat (snd f) ts Hcv (Hsz f Hf) Hints). lia. }
  unfold wasm_derived_bytes, db_wasm_bytes.
  eapply N.le_trans; [apply list_sum_N_partition with (rs := derived_rels_of cp); exact Hdin |].
  assert (Hgo : forall l,
    (forall r, In r l -> In r (derived_rels_of cp)) ->
    list_sum_N (map (fun r => list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                               (filter (fun f => String.eqb (fst f) r) d))) l) <=
    list_sum_N (map (fun r => bevalN sg (ctb (an_R cp) r) *
                              rel_row_wasm_bytes cp lims (bevalN sg (szb (an_R cp) r)) r) l)).
  { induction l as [|r l IH]; intros Hl; [cbn; lia |].
    cbn [map list_sum_N].
    assert (Hone : list_sum_N (map (fun f => match cols (an_D cp) (fst f) with Some ts => row_wasm_bytes ts (snd f) | None => 0 end)
                                   (filter (fun f => String.eqb (fst f) r) d)) <=
                   N.of_nat (length (filter (fun f => String.eqb (fst f) r) d)) *
                   rel_row_wasm_bytes cp lims (bevalN sg (szb (an_R cp) r)) r).
    { apply list_sum_N_map_le. intros f Hf. apply filter_In in Hf as [Hf Er].
      apply String.eqb_eq in Er. rewrite <- Er. exact (Hfact_le f Hf). }
    pose proof (Hcnt r (Hl r (or_introl eq_refl))) as Hrc.
    pose proof (IH (fun x Hx => Hl x (or_intror Hx))) as Hrest.
    nia. }
  exact (Hgo (derived_rels_of cp) (fun _ H => H)).
Qed.

(** Full tick footprint soundness under route specialization: pre-state [s],
    next state [s'], [inputs], and all derived/output facts [d] together fit
    strictly inside [routed_wasm_peak_bytes] and the computed 64 KiB Wasm page
    count. *)
Theorem routed_wasm_full_footprint_sound : forall static_top p keys lims caps S Nin Nst Zl cs s s' inputs d,
  let c := pick_case (full_cases cs) inputs in
  let cp_c := cplan_of (case_prog_for p keys lims caps S Nin Nst Zl c) in
  let sg_c := sandbox_symbols cp_c keys lims caps S Nin Nst Zl in
  state_okb cp_c keys lims caps sg_c s = true ->
  state_okb cp_c keys lims caps sg_c s' = true ->
  inputs_okb cp_c keys lims sg_c inputs = true ->
  db_ok (an_D cp_c) inputs ->
  db_ok (an_D cp_c) d ->
  (forall f, In f s -> exists rd, find_decl (an_D cp_c) (fst f) = Some rd /\ rrole rd = State) ->
  (forall f, In f s' -> exists rd, find_decl (an_D cp_c) (fst f) = Some rd /\ rrole rd = State) ->
  (forall f, In f inputs -> exists rd, find_decl (an_D cp_c) (fst f) = Some rd /\ rrole rd = Input) ->
  (forall f, In f d -> exists rd, find_decl (an_D cp_c) (fst f) = Some rd /\
    (rrole rd = Derived \/ rrole rd = Output)) ->
  (forall r, In r (derived_rels_of cp_c) ->
    N.of_nat (length (filter (fun f => String.eqb (fst f) r) d)) <= bevalN sg_c (ctb (an_R cp_c) r)) ->
  (forall f, In f d ->
    forall v, In v (snd f) -> N.of_nat (vsize v) <= bevalN sg_c (szb (an_R cp_c) (fst f))) ->
  ints_okb cp_c lims sg_c d = true ->
  round8 static_top + db_wasm_bytes (an_D cp_c) s + db_wasm_bytes (an_D cp_c) s' +
    db_wasm_bytes (an_D cp_c) inputs + db_wasm_bytes (an_D cp_c) d <=
  wasm_pages_needed (routed_wasm_peak_bytes static_top p keys lims caps S Nin Nst Zl cs) * page_size.
Proof.
  intros static_top p keys lims caps S Nin Nst Zl cs s s' inputs d c cp_c sg_c
    Hst Hst' Hin Hdbin Hdbd Hsrole Hs'role Hirole Hdrole Hdcnt Hdsz Hdints.
  pose proof (state_wasm_bytes_sound cp_c keys lims caps sg_c s Hst Hsrole) as Hsb.
  pose proof (state_wasm_bytes_sound cp_c keys lims caps sg_c s' Hst' Hs'role) as Hsb'.
  pose proof (input_wasm_bytes_sound cp_c keys lims sg_c inputs Hin Hdbin Hirole) as Hib.
  pose proof (derived_wasm_bytes_sound cp_c lims sg_c d Hdbd Hdrole Hdcnt Hdsz Hdints) as Hdb.
  pose proof (routed_wasm_peak_ge_case static_top p keys lims caps S Nin Nst Zl cs c (pick_full_case_in cs inputs)) as Hrc.
  pose proof (wasm_pages_cover_peak (routed_wasm_peak_bytes static_top p keys lims caps S Nin Nst Zl cs)) as Hpg.
  unfold wasm_peak_bytes in Hrc.
  fold cp_c sg_c in Hrc.
  clear Hst Hst' Hin Hdbin Hdbd Hsrole Hs'role Hirole Hdrole Hdcnt Hdsz Hdints.
  clearbody sg_c cp_c c.
  lia.
Qed.

(** When a host memory ceiling is a positive multiple of the 64 KiB Wasm page
    size and covers [bytes], the needed page count fits within that ceiling. *)
Theorem wasm_budget_pages_le : forall bytes limit_pages,
  0 < limit_pages ->
  bytes <= limit_pages * page_size ->
  wasm_pages_needed bytes * page_size <= limit_pages * page_size.
Proof.
  intros bytes limit_pages Hpos Hle.
  unfold wasm_pages_needed, page_size in *.
  destruct (bytes =? 0) eqn:Ez; [lia |].
  apply N.mul_le_mono_r.
  assert (Hlt : (bytes + 65536 - 1) / 65536 < limit_pages + 1).
  { apply N.Div0.div_lt_upper_bound; lia. }
  lia.
Qed.
