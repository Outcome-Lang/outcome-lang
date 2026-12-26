(** * WasmLookupStr: the lookup function's body for a string key

    A comparison is a call, so the search keeps whether the row it last
    moved [hi] to has the key; no comparison is made twice. *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmSearch.
From OC Require Import Lookup WasmLookup WasmLookupRun.
Import ListNotations.
Local Open Scope Z_scope.

(** Row [mid]'s address in [np + 3], its comparison with the key in
    [np + 4]; pushes whether it is below. *)
Definition str_test (np : nat) (rs : Z) : list instr :=
  raddr_set rs (np + 2) (np + 3) ++
  [ILocalGet (np + 3); ILoad I32 None 0; ILocalGet (np + 3); ILoad I32 None 4; ILocalGet 2; ILocalGet 3;
   ICall 1; ILocalTee (np + 4); IConst I32 0; IRel I32 RLtS].

Definition str_post (np : nat) : list instr :=
  [IIf None [ILocalGet (np + 2); IConst I32 1; IBin I32 BAdd; ILocalSet (np + 0)]
            [ILocalGet (np + 2); ILocalSet (np + 1); ILocalGet (np + 4); ILocalSet (np + 5)]; IBr 0].

Definition str_loop (np : nat) (rs : Z) : list instr :=
  bs_pre (np + 0) (np + 1) (np + 2) ++ str_test np rs ++ str_post np.

(** [lo], [hi], [mid] in 0, 1, 2; in 5, zero when row [hi] has the key. *)
Definition find_str (np : nat) (rs : Z) : list instr :=
  [ILocalGet 1; ILocalSet (np + 1); IConst I32 1; ILocalSet (np + 5)] ++
  [IBlock None [ILoop None (str_loop np rs)]] ++
  [ILocalGet 0; ILocalGet (np + 0); IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet (np + 0);
   IConst I32 0; ILocalSet (np + 4)].

Definition tail_str (np : nat) (rs : Z) : list instr :=
  [ILocalGet (np + 5); IEqz I32] ++
  [IIf None ([ILocalGet 0; ILocalGet 1; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet (np + 5)] ++
             count_code np rs (keq YS (np + 3))) []] ++
  [ILocalGet (np + 0); ILocalGet (np + 4)].

Section Str.
  Variables (M : wmodule) (k : gv) (t : list gv) (ws : list val).
  Variables (gs : list val) (m : mem) (G : nat) (p rs : Z).
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.
  Let lt := row_sat (first_below false k) t.
  Let eq := row_sat (key_is k) t.

  Let pre := V32 p :: V32 (Z.of_nat (List.length t)) :: ws.
  Let np := List.length pre.
  Let row (i : nat) : Z := p + Z.of_nat i * rs.
  Notation fr := (frm pre).

  Hypothesis Tstr : forall F lo hi q c e i x, (G <= F)%nat -> nth_error t i = Some x ->
    exists z, 0 <= z < 2 ^ 32 /\ (z = 0 <-> key_is k x = true) /\
    seq (step M (exec F M)) (str_test np rs) (mk_state (fr lo hi (Z.of_nat i) q c e) gs m) [] =
    ONormal (mk_state (fr lo hi (Z.of_nat i) (row i) z e) gs m) [V32 (if first_below false k x then 1 else 0)].
  Hypothesis Teqq : forall F bs l h c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) (keq YS (np + 3)) (mk_state (fr bs l h (row i) c e) gs m) st =
    ONormal (mk_state (fr bs l h (row i) c e) gs m) (V32 (if key_is k x then 1 else 0) :: st).

  Lemma sr_nth : forall bs l h q c e i, nth_error (fr bs l h q c e) (np + i) = nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i.
  Proof. intros. apply frm_nth. Qed.
  Lemma sr_set : forall bs l h q c e i v w, nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i = Some w -> typeof w = typeof v ->
    set_val (fr bs l h q c e) (np + i) v = Some (pre ++ upd [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i v).
  Proof. intros. eapply frm_set; eassumption. Qed.
  Lemma sr_0 : forall bs l h q c e, nth_error (fr bs l h q c e) 0 = Some (V32 p).
  Proof. reflexivity. Qed.
  Lemma sr_1 : forall bs l h q c e, nth_error (fr bs l h q c e) 1 = Some (V32 (Z.of_nat (List.length t))).
  Proof. reflexivity. Qed.
  Lemma s_nat : forall i, (i <= List.length t)%nat -> wrap I32 (Z.of_nat i) = Z.of_nat i.
  Proof. intros i Hi. apply wrap_small. nia. Qed.
  Lemma s_mul : forall i, (i <= List.length t)%nat -> wrap I32 (Z.of_nat i * wrap I32 rs) = Z.of_nat i * rs.
  Proof.
    intros i Hi. destruct (Nat.eq_dec i 0) as [->|NZ]; [reflexivity |].
    rewrite (wrap_small rs) by nia. apply wrap_small. nia.
  Qed.

  Ltac go := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    repeat match goal with |- context [pre ++ [V32 ?a1; V32 ?a2; V32 ?a3; V32 ?a4; V32 ?a5; V32 ?a6]] =>
      change (pre ++ [V32 a1; V32 a2; V32 a3; V32 a4; V32 a5; V32 a6]) with (fr a1 a2 a3 a4 a5 a6) end;
    rewrite ?sr_0, ?sr_1, ?wrap_wrap, ?wrap1, ?wrap0; try (rewrite sr_nth; cbn [nth_error]);
    try (erewrite sr_set by reflexivity; cbn [upd]);
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  (** What local 5 says of row [hi]. *)
  Definition flag (hi : nat) (e : Z) : Prop :=
    0 <= e < 2 ^ 32 /\ (e = 0 <-> eq hi = true).

  Lemma str_loop_ok : forall d lo hi F mid q c e, (hi - lo <= d)%nat -> (lo <= hi)%nat -> (hi <= List.length t)%nat ->
    flag hi e -> (d + G + 2 <= F)%nat ->
    let a := lk_search d lt lo hi in exists mid' q' c' e', flag a e' /\
      step M (exec F M) (ILoop None (str_loop np rs)) (mk_state (fr (Z.of_nat lo) (Z.of_nat hi) mid q c e) gs m) [] =
      OBranch 0 (mk_state (fr (Z.of_nat a) (Z.of_nat a) mid' q' c' e') gs m) [].
  Proof.
    induction d as [|d IH]; intros lo hi F mid q c e Hd Hlo Hhi HE HF; cbn zeta; cbn [lk_search];
      pose proof (s_nat lo ltac:(lia)) as Wl; pose proof (s_nat hi Hhi) as Wh;
      cbn [step]; unfold str_loop; rewrite seq_app;
      remember (seq (step M (exec F M)) (str_test np rs ++ str_post np)) as REST eqn:HREST; unfold bs_pre; go.
    - assert (hi = lo) by lia. subst hi. rewrite ?Z.ltb_irrefl. go.
      exists mid, q, c, e. split; [exact HE | reflexivity].
    - destruct (Z.ltb_spec (Z.of_nat lo) (Z.of_nat hi)) as [L|L]; go.
      2: { assert (hi = lo) by lia. subst hi. rewrite Nat.ltb_irrefl. exists mid, q, c, e. split; [exact HE |]. reflexivity. }
      replace (Nat.ltb lo hi) with true by (symmetry; apply Nat.ltb_lt; lia).
      change (1 mod width I32) with 1.
      assert (Wd : wrap I32 (Z.of_nat hi - Z.of_nat lo) = Z.of_nat hi - Z.of_nat lo) by (apply wrap_small; nia).
      rewrite Wd, Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
      assert (Wh2 : wrap I32 ((Z.of_nat hi - Z.of_nat lo) / 2) = (Z.of_nat hi - Z.of_nat lo) / 2).
      { apply wrap_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
      rewrite Wh2, mid_eq by lia. set (md := Nat.div2 (lo + hi)) in *.
      assert (Hmid : (lo <= md < hi)%nat) by (pose proof (div2_bounds (lo + hi)); unfold md; lia).
      pose proof (s_nat md ltac:(lia)) as Wm. go.
      destruct (nth_error t md) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      subst REST. unfold with_locals. cbn [s_globals s_mem]. rewrite seq_app.
      destruct (Tstr F (Z.of_nat lo) (Z.of_nat hi) q c e md x ltac:(lia) Ex) as [z [Rz [Ez E]]]. rewrite E. clear E.
      replace (lt md) with (first_below false k x) by (unfold lt, row_sat; rewrite Ex; reflexivity). unfold str_post.
      destruct F as [|F0]; [lia |]. assert (Wz : wrap I32 z = z) by (apply wrap_small; exact Rz).
      destruct (first_below false k x) eqn:Bx; go.
      + assert (W1 : wrap I32 (Z.of_nat md + 1) = Z.of_nat (S md)) by (rewrite wrap_small by nia; lia).
        rewrite W1. go. rewrite exec_S, seq1.
        apply (IH (S md) hi F0 (Z.of_nat md) (row md) z e); try assumption; lia.
      + rewrite exec_S, seq1.
        apply (IH lo md F0 (Z.of_nat md) (row md) z z); try lia. split; [exact Rz |]. rewrite Ez.
        unfold eq, row_sat. rewrite Ex. reflexivity.
  Qed.

  Theorem find_str_ok : forall F, (List.length t + G + 3 <= F)%nat ->
    let a := lk_search (List.length t) lt 0 (List.length t) in exists h q e, flag a e /\ seq (step M (exec F M)) (find_str np rs) (mk_state (fr 0 0 0 0 0 0) gs m) [] =
      ONormal (mk_state (fr (row a) (Z.of_nat a) h q 0 e) gs m) [].
  Proof.
    intros F HF. cbn zeta.
    assert (HE : flag (List.length t) 1).
    { split; [lia |]. split; [discriminate |]. intros Z. apply row_sat_some in Z. lia. }
    pose proof (lk_search_bounds lt (List.length t) 0 (List.length t) ltac:(lia)) as Hab.
    destruct (str_loop_ok (List.length t) 0 (List.length t) F 0 0 0 1 ltac:(lia) ltac:(lia) ltac:(lia) HE ltac:(lia))
      as [h [q [c [e [HE' E]]]]]. cbn [Z.of_nat] in E.
    set (a := lk_search (List.length t) lt 0 (List.length t)) in *. clearbody a.
    assert (W0 : wrap I32 p = p) by (apply wrap_small; nia).
    pose proof (s_nat (List.length t) ltac:(lia)) as Wn. pose proof (s_nat a ltac:(lia)) as Wa.
    pose proof (s_mul a ltac:(lia)) as Wm.
    assert (Wm2 : wrap I32 (Z.of_nat a * rs) = Z.of_nat a * rs) by (apply wrap_small; nia).
    assert (Wr : wrap I32 (p + Z.of_nat a * rs) = row a) by (rewrite wrap_small by nia; reflexivity).
    assert (Wr2 : wrap I32 (row a) = row a) by exact Wr.
    assert (S1 : seq (step M (exec F M)) [ILocalGet 1; ILocalSet (np + 1); IConst I32 1; ILocalSet (np + 5)]
      (mk_state (fr 0 0 0 0 0 0) gs m) [] = ONormal (mk_state (fr 0 (Z.of_nat (List.length t)) 0 0 0 1) gs m) []) by (go; reflexivity).
    unfold find_str. rewrite seq_app, S1, seq_app, seq1, step_block, seq1, E. exists h, q, e. split; [exact HE' |].
    go. reflexivity.
  Qed.

  Theorem tail_str_ok : forall a F l h q e, (a <= List.length t)%nat -> flag a e -> (List.length t + G + 11 <= F)%nat ->
    exists L', seq (step M (exec F M)) (tail_str np rs) (mk_state (fr (row a) l h q 0 e) gs m) [] =
      ONormal (mk_state L' gs m) [V32 (Z.of_nat (if eq a then lk_run 7 eq (List.length t) a 0 else 0)); V32 (row a)].
  Proof.
    intros a F l h q e Hal [Re Ee] HF.
    assert (W0 : wrap I32 p = p) by (apply wrap_small; nia).
    assert (We : wrap I32 e = e) by (apply wrap_small; exact Re).
    pose proof (s_nat (List.length t) ltac:(lia)) as Wn. pose proof (s_mul (List.length t) ltac:(lia)) as Wm.
    assert (Wm2 : wrap I32 (Z.of_nat (List.length t) * rs) = Z.of_nat (List.length t) * rs) by (apply wrap_small; nia).
    assert (Wr : wrap I32 (p + Z.of_nat (List.length t) * rs) = row (List.length t)) by (rewrite wrap_small by nia; reflexivity).
    assert (Wr2 : wrap I32 (row (List.length t)) = row (List.length t)) by exact Wr.
    assert (S1 : seq (step M (exec F M)) [ILocalGet (np + 5); IEqz I32] (mk_state (fr (row a) l h q 0 e) gs m) [] =
      ONormal (mk_state (fr (row a) l h q 0 e) gs m) [V32 (if eq a then 1 else 0)]).
    { go. destruct (eq a).
      - replace e with 0 by (symmetry; apply Ee; reflexivity). reflexivity.
      - replace (e =? 0) with false; [reflexivity |]. symmetry. apply Z.eqb_neq. intros Z. apply Ee in Z. discriminate. }
    assert (S2 : seq (step M (exec F M)) [ILocalGet 0; ILocalGet 1; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet (np + 5)]
      (mk_state (fr (row a) l h q 0 e) gs m) [] = ONormal (mk_state (fr (row a) l h q 0 (row (List.length t))) gs m) []) by (go; reflexivity).
    unfold tail_str. rewrite seq_app, S1, seq_app, seq1. clear S1.
    destruct (eq a) eqn:K.
    - apply row_sat_some in K.
      destruct (count_ok M (keq YS (np + 3)) k t pre gs m G a p rs Hp Hrs Hfit K Teqq F l h q [] HF)
        as [l' [h' [q' [e' E]]]].
      fold np in E. change (p + Z.of_nat a * rs) with (row a) in E.
      change (p + Z.of_nat (List.length t) * rs) with (row (List.length t)) in E. fold eq in E.
      cbn [step]. rewrite wrap1. cbn [Z.eqb]. rewrite seq_app, S2, E. eexists. go. reflexivity.
    - eexists. go. reflexivity.
  Qed.
End Str.

Print Assumptions find_str_ok.
Print Assumptions tail_str_ok.
