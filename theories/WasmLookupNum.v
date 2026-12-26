(** * WasmLookupNum: the lookup function's body for a number or boolean key *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmSearch.
From OC Require Import Lookup WasmLookup WasmLookupRun.
Import ListNotations.
Local Open Scope Z_scope.

(** [base] := the first row not below the key. *)
Definition find_num (np : nat) (rs : Z) (t0 : gty) : list instr :=
  [ILocalGet 0; ILocalSet (np + 0); ILocalGet 1; ILocalSet (np + 1)] ++
  [IBlock None [ILoop None (halve_body (np + 0) (np + 1) (np + 2) (np + 3) rs (klt t0 (np + 3)))]] ++
  [ILocalGet (np + 1);
   IIf None (klt t0 (np + 0) ++ [IIf None [ILocalGet (np + 0); IConst I32 rs; IBin I32 BAdd; ILocalSet (np + 0)] []]) []].

(** The rows from [base] with the key: [base] and their number. *)
Definition tail_num (np : nat) (rs : Z) (t0 : gty) : list instr :=
  [ILocalGet 0; ILocalGet 1; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet (np + 5);
   ILocalGet (np + 0); ILocalGet (np + 5); IRel I32 RLtU] ++
  [IIf None (keq t0 (np + 0) ++ [IIf None (count_code np rs (keq t0 (np + 3))) []]) []] ++
  [ILocalGet (np + 0); ILocalGet (np + 4)].

Section Num.
  Variables (M : wmodule) (t0 : gty) (k : gv) (t : list gv) (ws : list val).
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

  (** The key tests on a row's address in [q] or in [base]. *)
  Hypothesis Tltq : forall F bs l h c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) (klt t0 (np + 3)) (mk_state (fr bs l h (row i) c e) gs m) st =
    ONormal (mk_state (fr bs l h (row i) c e) gs m) (V32 (if first_below false k x then 1 else 0) :: st).
  Hypothesis Tltb : forall F l h q c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) (klt t0 (np + 0)) (mk_state (fr (row i) l h q c e) gs m) st =
    ONormal (mk_state (fr (row i) l h q c e) gs m) (V32 (if first_below false k x then 1 else 0) :: st).
  Hypothesis Teqq : forall F bs l h c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) (keq t0 (np + 3)) (mk_state (fr bs l h (row i) c e) gs m) st =
    ONormal (mk_state (fr bs l h (row i) c e) gs m) (V32 (if key_is k x then 1 else 0) :: st).
  Hypothesis Teqb : forall F l h q c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) (keq t0 (np + 0)) (mk_state (fr (row i) l h q c e) gs m) st =
    ONormal (mk_state (fr (row i) l h q c e) gs m) (V32 (if key_is k x then 1 else 0) :: st).

  Lemma fr_nth : forall bs l h q c e i, nth_error (fr bs l h q c e) (np + i) = nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i.
  Proof. intros. apply frm_nth. Qed.

  Lemma fr_set : forall bs l h q c e i v w, nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i = Some w -> typeof w = typeof v ->
    set_val (fr bs l h q c e) (np + i) v = Some (pre ++ upd [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i v).
  Proof. intros. eapply frm_set; eassumption. Qed.

  Lemma fr_0 : forall bs l h q c e, nth_error (fr bs l h q c e) 0 = Some (V32 p).
  Proof. reflexivity. Qed.
  Lemma fr_1 : forall bs l h q c e, nth_error (fr bs l h q c e) 1 = Some (V32 (Z.of_nat (List.length t))).
  Proof. reflexivity. Qed.

  Lemma w_row : forall i, (i <= List.length t)%nat -> wrap I32 (row i) = row i.
  Proof. intros i Hi. apply wrap_small. unfold row. nia. Qed.
  Lemma w_nat : forall i, (i <= List.length t)%nat -> wrap I32 (Z.of_nat i) = Z.of_nat i.
  Proof. intros i Hi. apply wrap_small. nia. Qed.
  Lemma w_rs : (0 < List.length t)%nat -> wrap I32 rs = rs.
  Proof. intros H. apply wrap_small. nia. Qed.

  Ltac go := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    repeat match goal with |- context [pre ++ [V32 ?a1; V32 ?a2; V32 ?a3; V32 ?a4; V32 ?a5; V32 ?a6]] =>
      change (pre ++ [V32 a1; V32 a2; V32 a3; V32 a4; V32 a5; V32 a6]) with (fr a1 a2 a3 a4 a5 a6) end;
    rewrite ?fr_0, ?fr_1, ?wrap_wrap, ?wrap1, ?wrap0; try (rewrite fr_nth; cbn [nth_error]);
    try (erewrite fr_set by reflexivity; cbn [upd]);
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  Theorem find_ok : forall F, (List.length t + G + 3 <= F)%nat ->
    exists l h q, seq (step M (exec F M)) (find_num np rs t0) (mk_state (fr 0 0 0 0 0 0) gs m) [] =
      ONormal (mk_state (fr (row (lk_first lt (List.length t))) l h q 0 0) gs m) [].
  Proof.
    intros F HF.
    set (Inv := fun L => exists bs l h q, L = fr bs l h q 0 0).
    assert (HI : forall L i z, Inv L -> In i [np + 0; np + 1; np + 2; np + 3]%nat -> Inv (upd L i (V32 z))).
    { intros L i z [b1 [l1 [h1 [q1 ->]]]] Hi. unfold frm, np in *. cbn [In] in Hi.
      destruct Hi as [<- | [<- | [<- | [<- | []]]]]; rewrite upd_app_len; cbn [upd]; do 4 eexists; reflexivity. }
    assert (Tst : forall F L st i x, (G <= F)%nat -> (0 <= i)%nat -> Inv L ->
      nth_error L (np + 3) = Some (V32 (p + Z.of_nat i * rs)) -> nth_error t i = Some x ->
      seq (step M (exec F M)) (klt t0 (np + 3)) (mk_state L gs m) st =
      ONormal (mk_state L gs m) (V32 (if first_below false k x then 1 else 0) :: st)).
    { intros F' L st i x HF' _ [b1 [l1 [h1 [q1 ->]]]] Eq Ex. rewrite fr_nth in Eq. cbn [nth_error] in Eq. injection Eq as ->.
      apply (Tltq F' b1 l1 h1 0 0 st i x HF' Ex). }
    destruct (halve_spec M (klt t0 (np + 3)) (first_below false k) t gs m G 0 (np + 0) (np + 1) (np + 2) (np + 3) p rs Inv Hp Hrs Hfit
                ltac:(repeat constructor; cbn; lia) HI Tst (List.length t) (List.length t) 0 F (fr (row 0) (Z.of_nat (List.length t)) 0 0 0 0))
      as [L' [E [I' [B' [N' _]]]]]; try lia.
    { split; [do 4 eexists; reflexivity |]. rewrite !fr_nth. cbn [nth_error]. repeat split; eexists; reflexivity. }
    destruct I' as [b1 [l1 [h1 [q1 ->]]]]. rewrite !fr_nth in B', N'. cbn [nth_error] in B', N'.
    injection B' as ->. injection N' as ->. fold lt in E |- *.
    pose proof (lk_halve_bounds lt (List.length t) (List.length t) 0 (le_n _)) as [R1 [R2 [R3 [R4 R5]]]].
    unfold lk_first. cbn zeta. destruct (lk_halve (List.length t) lt 0 (List.length t)) as [lo' n']. cbn [fst snd] in *.
    change (p + Z.of_nat lo' * rs) with (row lo') in *.
    assert (W0 : wrap I32 p = p) by (apply wrap_small; nia).
    pose proof (w_nat (List.length t) ltac:(lia)) as Wn.
    assert (S1 : seq (step M (exec F M)) [ILocalGet 0; ILocalSet (np + 0); ILocalGet 1; ILocalSet (np + 1)]
      (mk_state (fr 0 0 0 0 0 0) gs m) [] = ONormal (mk_state (fr (row 0) (Z.of_nat (List.length t)) 0 0 0 0) gs m) []).
    { go. unfold row. rewrite Z.add_0_r. reflexivity. }
    unfold find_num. rewrite seq_app, S1, seq_app, seq1, step_block, seq1, E. cbn [block_out].
    destruct n' as [|[|n']]; [| | lia].
    - specialize (R2 eq_refl). pose proof (w_row lo' ltac:(lia)) as Wl. exists 0, h1, q1. cbn [Nat.eqb]. go. reflexivity.
    - destruct (nth_error t lo') as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      replace (lt lo') with (first_below false k x) by (unfold lt, row_sat; rewrite Ex; reflexivity).
      assert (Wr := w_rs ltac:(lia)). pose proof (w_row lo' ltac:(lia)) as Wl.
      change (Z.of_nat 1) with 1. exists 1, h1, q1. cbn [Nat.eqb].
      cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq step exec_basic s_locals].
      rewrite fr_nth. cbn [nth_error]. rewrite wrap1. cbn [Z.eqb].
      rewrite seq_app, (Tltb F 1 h1 q1 0 0 [] lo' x ltac:(lia) Ex), seq1.
      destruct (first_below false k x).
      + assert (Wa : wrap I32 (row lo' + rs) = row (S lo')) by (unfold row; rewrite wrap_small by nia; nia).
        pose proof (w_row (S lo') ltac:(lia)) as Wa2. go. reflexivity.
      + go. reflexivity.
  Qed.

  Theorem tail_ok : forall a F l h q, (a <= List.length t)%nat -> (List.length t + G + 11 <= F)%nat ->
    exists L', seq (step M (exec F M)) (tail_num np rs t0) (mk_state (fr (row a) l h q 0 0) gs m) [] =
      ONormal (mk_state L' gs m) [V32 (Z.of_nat (if eq a then lk_run 7 eq (List.length t) a 0 else 0)); V32 (row a)].
  Proof.
    intros a F l h q Hal HF.
    assert (W0 : wrap I32 p = p) by (apply wrap_small; nia).
    pose proof (w_nat (List.length t) ltac:(lia)) as Wn. pose proof (w_row a ltac:(lia)) as Wa.
    pose proof (w_row (List.length t) ltac:(lia)) as We.
    assert (Wm : wrap I32 (wrap I32 (Z.of_nat (List.length t)) * wrap I32 rs) = Z.of_nat (List.length t) * rs).
    { destruct (Nat.eq_dec (List.length t) 0) as [Z0|NZ]; [rewrite Z0; reflexivity |].
      rewrite Wn, (w_rs ltac:(lia)). apply wrap_small. nia. }
    assert (S1 : seq (step M (exec F M))
      [ILocalGet 0; ILocalGet 1; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalSet (np + 5);
       ILocalGet (np + 0); ILocalGet (np + 5); IRel I32 RLtU] (mk_state (fr (row a) l h q 0 0) gs m) [] =
      ONormal (mk_state (fr (row a) l h q 0 (row (List.length t))) gs m) [V32 (if Nat.ltb a (List.length t) then 1 else 0)]).
    { rewrite Wn in Wm.
      assert (Wm2 : wrap I32 (Z.of_nat (List.length t) * rs) = Z.of_nat (List.length t) * rs) by (apply wrap_small; nia).
      assert (We2 : wrap I32 (p + Z.of_nat (List.length t) * rs) = row (List.length t)) by exact We.
      go.
      destruct (Nat.ltb_spec a (List.length t)) as [L|L].
      - replace (row a <? row (List.length t)) with true by (symmetry; apply Z.ltb_lt; unfold row; nia). reflexivity.
      - replace (row a <? row (List.length t)) with false by (symmetry; apply Z.ltb_ge; unfold row; nia). reflexivity. }
    unfold tail_num. rewrite seq_app, S1, seq_app, seq1. clear S1.
    destruct (Nat.ltb_spec a (List.length t)) as [L|L].
    2: { replace (eq a) with false by (symmetry; unfold eq, row_sat; rewrite (proj2 (nth_error_None t a)) by lia; reflexivity).
         eexists. go. reflexivity. }
    destruct (nth_error t a) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    cbn [step]. rewrite wrap1. cbn [Z.eqb].
    rewrite seq_app, (Teqb F l h q 0 (row (List.length t)) [] a x ltac:(lia) Ex), seq1.
    replace (eq a) with (key_is k x) by (unfold eq, row_sat; rewrite Ex; reflexivity).
    destruct (key_is k x).
    - destruct (count_ok M (keq t0 (np + 3)) k t pre gs m G a p rs Hp Hrs Hfit L Teqq F l h q [] HF)
        as [l' [h' [q' [e' E]]]].
      fold np in E. change (p + Z.of_nat a * rs) with (row a) in E.
      change (p + Z.of_nat (List.length t) * rs) with (row (List.length t)) in E. fold eq in E.
      cbn [step]. rewrite wrap1. cbn [Z.eqb]. rewrite E. eexists. go. reflexivity.
    - eexists. go. reflexivity.
  Qed.
End Num.

Print Assumptions find_ok.
Print Assumptions tail_ok.
