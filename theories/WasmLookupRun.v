(** * WasmLookupRun: the lookup's code around its loops ([WasmLookup]) *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmSearch.
From OC Require Import Lookup WasmLookup.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The rows with the key, counted

    Locals after the parameters [pre]: 0 [base], 1 [len], 2 [half], 3 [q],
    4 [cnt], 5 [endp]. From the first row with the key (at [base]), one by
    one up to [few]; then, from the last one seen, by halving. *)
Definition few : Z := 8.

Definition step_code (np : nat) (rs : Z) (test : list instr) : list instr :=
  [ILocalGet (np + 4); IConst I32 1; IBin I32 BAdd; ILocalSet (np + 4);
   ILocalGet (np + 3); IConst I32 rs; IBin I32 BAdd; ILocalTee (np + 3); ILocalGet (np + 5); IRel I32 RGeU; IBrIf 1] ++
  test ++ [IEqz I32; IBrIf 1; ILocalGet (np + 4); IConst I32 few; IRel I32 RLtU; IBrIf 0].

Definition long_code (np : nat) (rs : Z) (test : list instr) : list instr :=
  [ILocalGet (np + 5); ILocalGet (np + 3); IBin I32 BSub; IConst I32 rs; IBin I32 BDivU; ILocalSet (np + 1);
   ILocalGet (np + 0); ILocalSet (np + 5); ILocalGet (np + 3); ILocalSet (np + 0)] ++
  [IBlock None [ILoop None (halve_body (np + 0) (np + 1) (np + 2) (np + 3) rs test)]] ++
  [ILocalGet (np + 0); ILocalGet (np + 5); IBin I32 BSub; IConst I32 rs; IBin I32 BDivU; IConst I32 1; IBin I32 BAdd;
   ILocalSet (np + 4); ILocalGet (np + 5); ILocalSet (np + 0)].

Definition count_code (np : nat) (rs : Z) (test : list instr) : list instr :=
  [ILocalGet (np + 0); ILocalSet (np + 3); IBlock None [ILoop None (step_code np rs test ++ long_code np rs test)]].

Section Count.
  Variables (M : wmodule) (test : list instr) (k : gv) (t : list gv) (pre : list val).
  Variables (gs : list val) (m : mem) (G a : nat) (p rs : Z).
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.
  Hypothesis Ha : (a < List.length t)%nat.
  Let eq := row_sat (key_is k) t.

  Definition frm (bs l h q c e : Z) : list val := pre ++ [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e].
  Let np := List.length pre.
  Let row (i : nat) : Z := p + Z.of_nat i * rs.

  Hypothesis Htest : forall F bs l h c e st i x, (G <= F)%nat -> nth_error t i = Some x ->
    seq (step M (exec F M)) test (mk_state (frm bs l h (row i) c e) gs m) st =
    ONormal (mk_state (frm bs l h (row i) c e) gs m) (V32 (if key_is k x then 1 else 0) :: st).

  Lemma frm_nth : forall bs l h q c e i, nth_error (frm bs l h q c e) (np + i) = nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i.
  Proof. intros. unfold frm, np. apply nth_app_len. Qed.

  Lemma frm_set : forall bs l h q c e i v w, nth_error [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i = Some w -> typeof w = typeof v ->
    set_val (frm bs l h q c e) (np + i) v = Some (pre ++ upd [V32 bs; V32 l; V32 h; V32 q; V32 c; V32 e] i v).
  Proof.
    intros bs l h q c e i v w E T. rewrite (set_val_upd _ (np + i) v w) by (rewrite ?frm_nth; assumption).
    unfold frm, np. rewrite upd_app_len. reflexivity.
  Qed.

  Ltac go := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?frm_nth, ?wrap_wrap, ?wrap1, ?wrap0; cbn [nth_error];
    try (erewrite frm_set by reflexivity; cbn [upd]; fold (frm));
    repeat match goal with |- context [pre ++ [V32 ?a1; V32 ?a2; V32 ?a3; V32 ?a4; V32 ?a5; V32 ?a6]] =>
      change (pre ++ [V32 a1; V32 a2; V32 a3; V32 a4; V32 a5; V32 a6]) with (frm a1 a2 a3 a4 a5 a6) end;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  (** One step: the next row, and whether to stop there. *)
  Lemma step_ok : forall F c l h, (G <= F)%nat -> (S c <= List.length t - a)%nat ->
    seq (step M (exec F M)) (step_code np rs test) (mk_state (frm (row a) l h (row (a + c)) (Z.of_nat c) (row (List.length t))) gs m) [] =
    (let s := mk_state (frm (row a) l h (row (a + S c)) (Z.of_nat (S c)) (row (List.length t))) gs m in
     if eq (a + S c) then (if Z.of_nat (S c) <? few then OBranch 0 s [] else ONormal s []) else OBranch 1 s []).
  Proof.
    intros F c l h HF Hc.
    assert (W1 : wrap I32 (Z.of_nat c + 1) = Z.of_nat (S c)) by (rewrite wrap_small by nia; lia).
    assert (Wr : wrap I32 rs = rs) by (apply wrap_small; nia).
    assert (Wq : wrap I32 (row (a + c) + rs) = row (a + S c)) by (unfold row; rewrite wrap_small by nia; nia).
    assert (We : wrap I32 (row (List.length t)) = row (List.length t)) by (apply wrap_small; unfold row; nia).
    assert (Wq' : wrap I32 (row (a + S c)) = row (a + S c)) by (apply wrap_small; unfold row; nia).
    assert (Wc : wrap I32 (Z.of_nat (S c)) = Z.of_nat (S c)) by (apply wrap_small; nia).
    assert (Wc0 : wrap I32 (Z.of_nat c) = Z.of_nat c) by (apply wrap_small; nia).
    assert (Wq0 : wrap I32 (row (a + c)) = row (a + c)) by (apply wrap_small; unfold row; nia).
    unfold step_code. rewrite seq_app.
    remember (seq (step M (exec F M)) (test ++ [IEqz I32; IBrIf 1; ILocalGet (np + 4); IConst I32 few; IRel I32 RLtU; IBrIf 0])) as REST eqn:HREST.
    go.
    destruct (Z.leb_spec (row (List.length t)) (row (a + S c))) as [Ge|Lt].
    { replace (eq (a + S c)) with false; [go; reflexivity |].
      symmetry. unfold eq, row_sat. rewrite (proj2 (nth_error_None t (a + S c))); [reflexivity | unfold row in Ge; nia]. }
    go. destruct (nth_error t (a + S c)) as [x|] eqn:Ex.
    2: { apply nth_error_None in Ex. unfold row in Lt. nia. }
    subst REST. rewrite seq_app. unfold with_locals. cbn [s_globals s_mem]. rewrite (Htest F _ _ _ _ _ [] (a + S c) x HF Ex).
    replace (eq (a + S c)) with (key_is k x) by (unfold eq, row_sat; rewrite Ex; reflexivity).
    destruct (key_is k x); go; [| reflexivity].
    unfold few. change (wrap I32 8) with 8. destruct (Z.of_nat (S c) <? 8); go; reflexivity.
  Qed.

  Lemma rows_between : forall i j, (i <= j <= List.length t)%nat -> wrap I32 (row j - row i) / rs = Z.of_nat (j - i).
  Proof.
    intros i j H. rewrite wrap_small by (unfold row; nia).
    replace (row j - row i) with (Z.of_nat (j - i) * rs) by (unfold row; nia). apply Z.div_mul. lia.
  Qed.

  Lemma halve_from : forall s0 F h q c e, (a <= s0 < List.length t)%nat -> (List.length t + G + 3 <= F)%nat ->
    let lo' := fst (lk_halve (List.length t - s0) eq s0 (List.length t - s0)) in
    exists l' h' q', step M (exec F M) (IBlock None [ILoop None (halve_body (np + 0) (np + 1) (np + 2) (np + 3) rs test)])
      (mk_state (frm (row s0) (Z.of_nat (List.length t - s0)) h q c e) gs m) [] =
      ONormal (mk_state (frm (row lo') l' h' q' c e) gs m) [].
  Proof.
    intros s0 F h q c e Hs HF. cbn zeta.
    set (Inv := fun L => exists bs l h q, L = frm bs l h q c e).
    assert (HI : forall L i z, Inv L -> In i [np + 0; np + 1; np + 2; np + 3]%nat -> Inv (upd L i (V32 z))).
    { intros L i z [b1 [l1 [h1 [q1 ->]]]] Hi. unfold frm, np in *. cbn [In] in Hi.
      destruct Hi as [<- | [<- | [<- | [<- | []]]]]; rewrite upd_app_len; cbn [upd]; do 4 eexists; reflexivity. }
    assert (Tst : forall F L st i x, (G <= F)%nat -> (s0 <= i)%nat -> Inv L ->
      nth_error L (np + 3) = Some (V32 (p + Z.of_nat i * rs)) -> nth_error t i = Some x ->
      seq (step M (exec F M)) test (mk_state L gs m) st =
      ONormal (mk_state L gs m) (V32 (if key_is k x then 1 else 0) :: st)).
    { intros F' L st i x HF' Hi [b1 [l1 [h1 [q1 ->]]]] Eq Ex. rewrite frm_nth in Eq. cbn [nth_error] in Eq. injection Eq as ->.
      change (p + Z.of_nat i * rs) with (row i). exact (Htest F' b1 l1 h1 c e st i x HF' Ex). }
    destruct (halve_spec M test (key_is k) t gs m G s0 (np + 0) (np + 1) (np + 2) (np + 3) p rs Inv Hp Hrs Hfit
                ltac:(repeat constructor; cbn; lia) HI Tst (List.length t - s0) (List.length t - s0) s0 F
                (frm (row s0) (Z.of_nat (List.length t - s0)) h q c e))
      as [L' [E [I' [B' [N' _]]]]]; try lia.
    { split; [do 4 eexists; reflexivity |]. rewrite !frm_nth. cbn [nth_error]. repeat split; eexists; reflexivity. }
    destruct I' as [b1 [l1 [h1 [q1 ->]]]]. rewrite !frm_nth in B', N'. cbn [nth_error] in B', N'.
    injection B' as ->. injection N' as ->. do 3 eexists. rewrite step_block, seq1, E. reflexivity.
  Qed.

  Lemma long_ok : forall s0 F l h c, (a <= s0 < List.length t)%nat -> (List.length t + G + 3 <= F)%nat ->
    let lo' := fst (lk_halve (List.length t - s0) eq s0 (List.length t - s0)) in
    exists l' h' q' e', seq (step M (exec F M)) (long_code np rs test)
      (mk_state (frm (row a) l h (row s0) c (row (List.length t))) gs m) [] =
      ONormal (mk_state (frm (row a) l' h' q' (Z.of_nat (S (lo' - a))) e') gs m) [].
  Proof.
    intros s0 F l h c Hs HF. destruct (halve_from s0 F h (row s0) c (row a) Hs HF) as [l' [h' [q' E]]].
    destruct (lk_halve_bounds eq (List.length t - s0) (List.length t - s0) s0 (le_n _)) as [R1 [R2 [R3 [R4 _]]]].
    cbn zeta in *. set (lo' := fst (lk_halve (List.length t - s0) eq s0 (List.length t - s0))) in *. clearbody lo'.
    assert (R5 : (lo' < List.length t)%nat).
    { destruct (snd (lk_halve (List.length t - s0) eq s0 (List.length t - s0))) as [|n]; [specialize (R2 eq_refl) |]; lia. }
    assert (Wr : wrap I32 rs = rs) by (apply wrap_small; nia).
    assert (Wrow : forall i, (i <= List.length t)%nat -> wrap I32 (row i) = row i) by (intros i Hi; apply wrap_small; unfold row; nia).
    assert (W1 : wrap I32 (row s0) = row s0) by (apply Wrow; lia).
    assert (W2 : wrap I32 (row a) = row a) by (apply Wrow; lia).
    assert (W3 : wrap I32 (row (List.length t)) = row (List.length t)) by (apply Wrow; lia).
    assert (W4 : wrap I32 (row lo') = row lo') by (apply Wrow; lia).
    assert (W5 : wrap I32 (Z.of_nat (lo' - a) + 1) = Z.of_nat (S (lo' - a))) by (rewrite wrap_small by nia; lia).
    assert (W6 : wrap I32 (Z.of_nat (List.length t - s0)) = Z.of_nat (List.length t - s0)) by (apply wrap_small; nia).
    assert (W7 : wrap I32 (Z.of_nat (lo' - a)) = Z.of_nat (lo' - a)) by (apply wrap_small; nia).
    assert (Zr : (rs =? 0) = false) by (apply Z.eqb_neq; lia).
    unfold long_code. rewrite seq_app.
    match goal with |- context [match seq _ ?u (mk_state _ _ _) [] with _ => _ end] =>
      assert (E1 : seq (step M (exec F M)) u (mk_state (frm (row a) l h (row s0) c (row (List.length t))) gs m) [] =
        ONormal (mk_state (frm (row s0) (Z.of_nat (List.length t - s0)) h (row s0) c (row a)) gs m) []) end.
    { go. rewrite Zr, (rows_between s0 (List.length t)) by lia. go. reflexivity. }
    rewrite E1, seq_app, seq1, E. clear E E1.
    exists l', h', q', (row a). go. rewrite Zr, (rows_between a lo') by lia. go. reflexivity.
  Qed.

  Lemma count_loop : forall d c F l h, (c + d = 7)%nat -> (a + c < List.length t)%nat -> (d + List.length t + G + 4 <= F)%nat ->
    exists l' h' q' e', let s := mk_state (frm (row a) l' h' q' (Z.of_nat (lk_run d eq (List.length t) a c)) e') gs m in
      let r := step M (exec F M) (ILoop None (step_code np rs test ++ long_code np rs test))
        (mk_state (frm (row a) l h (row (a + c)) (Z.of_nat c) (row (List.length t))) gs m) [] in
      r = OBranch 0 s [] \/ r = ONormal s [].
  Proof.
    induction d as [|d IH]; intros c F l h Hcd Hc HF; cbn zeta; cbn [step lk_run]; rewrite seq_app, (step_ok F c l h) by lia; cbn zeta;
      (destruct (eq (a + S c)) eqn:Q;
       [apply row_sat_some in Q
       | exists l, h, (row (a + S c)), (row (List.length t)); left; reflexivity]).
    - replace (Z.of_nat (S c) <? few) with false by (symmetry; apply Z.ltb_ge; unfold few; lia).
      destruct (long_ok (a + S c) F l h (Z.of_nat (S c)) ltac:(lia) ltac:(lia)) as [l' [h' [q' [e' E]]]]. cbn zeta in E.
      rewrite E. exists l', h', q', e'. right. reflexivity.
    - replace (Z.of_nat (S c) <? few) with true by (symmetry; apply Z.ltb_lt; unfold few; lia).
      cbn [block_out]. destruct F as [|F0]; [lia |]. rewrite exec_S, seq1.
      destruct (IH (S c) F0 l h ltac:(lia) Q ltac:(lia)) as [l' [h' [q' [e' E]]]]. cbn zeta in E.
      exists l', h', q', e'. exact E.
  Qed.

  Theorem count_ok : forall F l h q st, (List.length t + G + 11 <= F)%nat ->
    exists l' h' q' e', seq (step M (exec F M)) (count_code np rs test)
      (mk_state (frm (row a) l h q 0 (row (List.length t))) gs m) st =
      ONormal (mk_state (frm (row a) l' h' q' (Z.of_nat (lk_run 7 eq (List.length t) a 0)) e') gs m) st.
  Proof.
    intros F l h q st HF.
    destruct (count_loop 7 0 F l h eq_refl ltac:(lia) ltac:(lia)) as [l' [h' [q' [e' E]]]]. cbn zeta in E.
    rewrite Nat.add_0_r in E. cbn [Z.of_nat] in E. exists l', h', q', e'.
    assert (S1 : seq (step M (exec F M)) [ILocalGet (np + 0); ILocalSet (np + 3)]
      (mk_state (frm (row a) l h q 0 (row (List.length t))) gs m) st =
      ONormal (mk_state (frm (row a) l h (row a) 0 (row (List.length t))) gs m) st) by (go; reflexivity).
    unfold count_code. match goal with |- context [IBlock None ?bd] => change (seq ?e (?x :: ?y :: ?r) ?s ?st) with (seq e ([x; y] ++ r) s st) end.
    rewrite seq_app, S1, seq1, step_block, seq1. destruct E as [E|E]; rewrite E; reflexivity.
  Qed.
End Count.

