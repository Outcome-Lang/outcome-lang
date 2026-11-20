(** * WasmPrimTabEq: [PTabEq], whether two tables hold the same rows

    [Gir.prim_sem (PTabEq _)] on two tables is [GB (tabs_eqb x y)]: as many
    rows, each pair [Eq] by [row_cmp]. [GirSkip.head_flag] asks it of a
    stratum's recomputed head and the cached one (an unchanged head does not
    flag its readers, so changes stop cascading); its arguments are array
    views ([YA], [GirWasm.view_args] coerces carried tables).

    Instances:
    - [f_tabeq_rows ts], rows of [cmp_col] columns ([WasmRowsList.cmp_row]:
      flat columns, and lists of flat values or right-nested pairs of
      them): unequal counts answer 0; the same rows pointer answers 1 at
      once (two views of the same rows: a skipped stratum's head against its
      cache, which [head_flag] compares on every tick, so it costs O(1));
      otherwise a loop over the rows, each pair by the inline comparison
      block [cmpbL] (on flat rows the code of [WasmRows.cmpb],
      [ccolsL_flat]), answering 0 at the first pair that differs.
    - [f_tabeq_counts], when one argument is an array of the empty type
      ([YA YBot], which has no rows): the counts decide.

    The same pointer: the comparison block run twice from one state on the
    same row address has one outcome, so its value for the two decoded rows
    is its value for one row against itself, [Eq] ([same_addr_row]).

    Proved: [tabeq_rows_inst], [tabeq_counts_inst_l]/[_r] ([inst_ok]), and
    for [WasmLib.st_inst]'s entry [tabeq_st]: [tabeq_st_ok] and
    [tabeq_st_okF] (the result is a boolean, [inst_okF_scalar]). The code is
    the unproved instance [runtime/wasmrt/girwasm.ml] had (it replaces it). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm GirWasmLibFoot WasmBridge WasmRows WasmRowsList.
From OC Require WasmSearch.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code

    Parameters 0 pa, 1 na, 2 pb, 3 nb; locals 4 the row index, 5 and 6
    the rows' addresses, 7 the comparison's scratch. *)

Definition tq_addr (rs : Z) (base : nat) : list instr :=
  [ILocalGet base; ILocalGet 4; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd].

Definition tq_test : list instr := [ILocalGet 4; ILocalGet 1; IRel I32 RGeU; IBrIf 1].

Definition tq_rows (rs : Z) : list instr := tq_addr rs 0 ++ [ILocalSet 5] ++ tq_addr rs 2 ++ [ILocalSet 6].

Definition tq_post : list instr :=
  [IEqz I64; IEqz I32; IIf None [IConst I32 0; IReturn] [];
   ILocalGet 4; IConst I32 1; IBin I32 BAdd; ILocalSet 4; IBr 0].

Definition tq_body (ts : list gty) : list instr :=
  tq_test ++ tq_rows (Z.of_N (msize (YT ts))) ++ cmpbL 1 5 6 7 ts :: tq_post.

Definition tq_head : list instr :=
  [ILocalGet 1; ILocalGet 3; IRel I32 RNe; IIf None [IConst I32 0; IReturn] [];
   ILocalGet 0; ILocalGet 2; IRel I32 REq; IIf None [IConst I32 1; IReturn] [];
   IConst I32 0; ILocalSet 4].

Definition f_tabeq_rows (ts : list gty) : func :=
  mk_func [I32; I32; I32; I32] [I32] [I32; I32; I32; I32]
    (tq_head ++ [IBlock None [ILoop None (tq_body ts)]; IConst I32 1]).

Definition f_tabeq_counts : func :=
  mk_func [I32; I32; I32; I32] [I32] [] [ILocalGet 1; ILocalGet 3; IRel I32 REq].

(** The library entry ([WasmLib.st_inst] answers [PTabEq] by it). *)
Definition tabeq_st (p : prim) (ats : list gty) : option (gty * func) :=
  match p, ats with
  | PTabEq _, [YA YBot; YA _] => Some (YB, f_tabeq_counts)
  | PTabEq _, [YA _; YA YBot] => Some (YB, f_tabeq_counts)
  | PTabEq _, [YA (YT a); YA (YT b)] => if cmp_row a b then Some (YB, f_tabeq_rows a) else None
  | _, _ => None
  end.

(** ** Facts on the values *)

Lemma tabs_eqb_len : forall x y, tabs_eqb x y = true -> length x = length y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; cbn in H; try discriminate; [reflexivity |].
  destruct (row_cmp a b); try discriminate. cbn. f_equal. exact (IH y H).
Qed.

Lemma tabs_eqb_nil_l : forall y, tabs_eqb [] y = match y with [] => true | _ => false end.
Proof. intros [|b y]; reflexivity. Qed.

Lemma tabs_eqb_nil_r : forall x, tabs_eqb x [] = match x with [] => true | _ => false end.
Proof. intros [|a x]; reflexivity. Qed.

Lemma tabeq_sem : forall n v1 v2 l1 l2,
  (v1 = GA l1 \/ exists loc, v1 = GRef loc l1) -> (v2 = GA l2 \/ exists loc, v2 = GRef loc l2) ->
  prim_sem (PTabEq n) [v1; v2] = Some (GB (tabs_eqb l1 l2)).
Proof. intros n v1 v2 l1 l2 [-> | [? ->]] [-> | [? ->]]; reflexivity. Qed.

Lemma cmp_int_wrap_eq : forall c, wrap I64 (cmp_int c) = 0 -> c = Eq.
Proof. intros [] H; [reflexivity | vm_compute in H; discriminate H | vm_compute in H; discriminate H]. Qed.

(** ** Rows at the same address *)

Section Same.
  Variables (M : wmodule) (m : mem) (gs : list val) (hp : N) (ts : list gty).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis Hts : forallb cmp_col ts = true.
  Hypothesis Hle : (hp <= mem_size m)%N.
  Hypothesis H32 : (hp < 2 ^ 32)%N.

  (** Two rows laid out at one address compare [Eq]: the comparison block
      on the same address twice, from the same state, is one run, whose
      value for the pair is its value for one row against itself. *)
  Lemma same_addr_row : forall q x y, 0 <= q < 2 ^ 32 ->
    flds (rmem (mem_bytes m) hp) ts (Z.to_N q) 0 x -> flds (rmem (mem_bytes m) hp) ts (Z.to_N q) 0 y ->
    row_cmp (GT x) (GT y) = Eq.
  Proof.
    intros q x y Hq Fx Fy.
    assert (Hlok : lok 0 1 2 q q [V32 q; V32 q; V32 0])
      by (split; [reflexivity | split; [reflexivity | eexists; reflexivity]]).
    destruct (cmpbL_spec M 1 0 1 2 (cfL hp + 1) Hstr ltac:(lia) ltac:(lia) ltac:(lia) q q m gs hp Hq Hq Hle H32
                ltac:(lia) ts _ x y [] Hlok Hts Fx Fy) as [u [w [z [Du [Dw E1]]]]].
    destruct (cmpbL_spec M 1 0 1 2 (cfL hp + 1) Hstr ltac:(lia) ltac:(lia) ltac:(lia) q q m gs hp Hq Hq Hle H32
                ltac:(lia) ts _ x x [] Hlok Hts Fx Fx) as [u' [u'' [z' [Du' [Du'' E2]]]]].
    rewrite Du in Du', Du''. injection Du' as <-. injection Du'' as <-.
    assert (Ez : wrap I64 (cmp_int (vals_cmp u w)) = wrap I64 (cmp_int (vals_cmp u u))) by congruence.
    rewrite vals_cmp_refl' in Ez. change (wrap I64 (cmp_int Eq)) with 0 in Ez.
    unfold row_cmp. rewrite Du, Dw. exact (cmp_int_wrap_eq _ Ez).
  Qed.

  Lemma same_addr_tabs : forall l1 l2 p, length l1 = length l2 ->
    (p + msize (YT ts) * N.of_nat (length l1) <= hp)%N ->
    elems (rmem (mem_bytes m) hp (YT ts)) (msize (YT ts)) p l1 ->
    elems (rmem (mem_bytes m) hp (YT ts)) (msize (YT ts)) p l2 -> tabs_eqb l1 l2 = true.
  Proof.
    induction l1 as [|a l1 IH]; intros [|b l2] p Hl Hb E1 E2; cbn [length] in Hl, Hb; try discriminate;
      [reflexivity |].
    destruct E1 as [Ra E1]. destruct E2 as [Rb E2].
    destruct a; cbn [rmem] in Ra; try contradiction. destruct b; cbn [rmem] in Rb; try contradiction.
    assert (Hp : 0 <= Z.of_N p < 2 ^ 32) by lia.
    rewrite <- (N2Z.id p) in Ra, Rb.
    cbn [tabs_eqb]. rewrite (same_addr_row (Z.of_N p) l l0 Hp Ra Rb).
    apply (IH l2 (p + msize (YT ts))%N); [lia | lia | exact E1 | exact E2].
  Qed.
End Same.

(** ** The loop *)

Lemma w64_0 : wrap I64 0 = 0. Proof. reflexivity. Qed.
Lemma w64_1 : wrap I64 1 = 1. Proof. reflexivity. Qed.
Lemma w64_m1 : wrap I64 (-1) = 18446744073709551615. Proof. reflexivity. Qed.
Lemma w64_big : wrap I64 18446744073709551615 = 18446744073709551615. Proof. reflexivity. Qed.

Ltac tq_go := repeat (progress (
  cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb upd
       block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app cmp_int Z.eqb Pos.eqb
       Nat.eqb Nat.leb Datatypes.length firstn tq_test tq_rows tq_addr tq_post];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0, ?w64_0, ?w64_1, ?w64_m1, ?w64_big;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end)).

Lemma step_loop0 : forall M run bt body s st,
  step M run (ILoop bt body) s st =
  match seq (step M run) body s [] with
  | OBranch O s' _ => run [ILoop bt body] s' st
  | o => block_out (bt_arity bt) st o
  end.
Proof. reflexivity. Qed.

Section Loop.
  Variables (M : wmodule) (m : mem) (gs : list val) (hp : N) (ts : list gty).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis Hts : forallb cmp_col ts = true.
  Hypothesis Hle : (hp <= mem_size m)%N.
  Hypothesis H32 : (hp < 2 ^ 32)%N.
  Variables (pa pb : Z) (l1 l2 : list gv).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.
  Hypothesis Hlen : length l1 = length l2.
  Hypothesis Hn : Z.of_nat (length l1) < 2 ^ 32.
  Hypothesis Hb1 : (Z.to_N pa + msize (YT ts) * N.of_nat (length l1) <= hp)%N.
  Hypothesis Hb2 : (Z.to_N pb + msize (YT ts) * N.of_nat (length l2) <= hp)%N.
  Hypothesis E1 : elems (rmem (mem_bytes m) hp (YT ts)) (msize (YT ts)) (Z.to_N pa) l1.
  Hypothesis E2 : elems (rmem (mem_bytes m) hp (YT ts)) (msize (YT ts)) (Z.to_N pb) l2.

  Local Notation n := (Z.of_nat (length l1)).
  Local Notation rs := (Z.of_N (msize (YT ts))).

  Definition tql (i : nat) (a b z : Z) : list val :=
    [V32 pa; V32 n; V32 pb; V32 n; V32 (Z.of_nat i); V32 a; V32 b; V32 z].

  Lemma tq_test_spec : forall F i a b z, (i <= length l1)%nat ->
    seq (step M (exec F M)) tq_test (mk_state (tql i a b z) gs m) [] =
    if n <=? Z.of_nat i then OBranch 1 (mk_state (tql i a b z) gs m) [] else ONormal (mk_state (tql i a b z) gs m) [].
  Proof.
    intros F i a b z Hi. unfold tql.
    assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
    assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
    tq_go. destruct (n <=? Z.of_nat i); reflexivity.
  Qed.

  Lemma tq_rows_spec : forall F i a b z, (i < length l1)%nat ->
    seq (step M (exec F M)) (tq_rows rs) (mk_state (tql i a b z) gs m) [] =
    ONormal (mk_state (tql i (pa + Z.of_nat i * rs) (pb + Z.of_nat i * rs) z) gs m) [].
  Proof.
    intros F i a b z Hi. unfold tql.
    assert (B1 : pa + rs * n <= Z.of_N hp) by lia.
    assert (B2 : pb + rs * n <= Z.of_N hp) by (rewrite Hlen in Hb1 |- *; lia).
    assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
    assert (Wrs : wrap I32 rs = rs) by (apply wrap_small; nia).
    assert (Wm : wrap I32 (Z.of_nat i * rs) = Z.of_nat i * rs) by (apply wrap_small; nia).
    assert (Wpa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wpb : wrap I32 pb = pb) by (apply wrap_small; lia).
    assert (Wa : wrap I32 (pa + Z.of_nat i * rs) = pa + Z.of_nat i * rs) by (apply wrap_small; nia).
    assert (Wb : wrap I32 (pb + Z.of_nat i * rs) = pb + Z.of_nat i * rs) by (apply wrap_small; nia).
    tq_go. reflexivity.
  Qed.

  (** One pass of the body on row [i]: on to row [i + 1] when the rows
      compare [Eq], else the answer 0. *)
  Lemma tq_body_row : forall F i a b z x y, (i < length l1)%nat -> (cfL hp < F)%nat ->
    nth_error l1 i = Some x -> nth_error l2 i = Some y ->
    exists ra rb z',
      seq (step M (exec (S F) M)) (tq_body ts) (mk_state (tql i a b z) gs m) [] =
      match row_cmp x y with
      | Eq => OBranch 0 (mk_state (tql (S i) ra rb z') gs m) []
      | _ => OReturn (mk_state (tql i ra rb z') gs m) [V32 0]
      end.
  Proof.
    intros F i a b z x y Hi HF Ex Ey.
    exists (pa + Z.of_nat i * rs), (pb + Z.of_nat i * rs).
    assert (Hi2 : (i < length l2)%nat) by lia.
    pose proof (WasmSearch.elems_nth _ _ _ _ _ _ E1 Ex) as Rx.
    pose proof (WasmSearch.elems_nth _ _ _ _ _ _ E2 Ey) as Ry.
    destruct x; cbn [rmem] in Rx; try contradiction. destruct y; cbn [rmem] in Ry; try contradiction.
    assert (B1 : pa + rs * n <= Z.of_N hp) by lia.
    assert (B2 : pb + rs * n <= Z.of_N hp) by (rewrite Hlen in Hb1 |- *; lia).
    assert (Ra : 0 <= pa + Z.of_nat i * rs < 2 ^ 32) by nia.
    assert (Rb : 0 <= pb + Z.of_nat i * rs < 2 ^ 32) by nia.
    rewrite <- (WasmSearch.row_addr pa i _ ltac:(lia)) in Rx.
    rewrite <- (WasmSearch.row_addr pb i _ ltac:(lia)) in Ry.
    set (L := tql i (pa + Z.of_nat i * rs) (pb + Z.of_nat i * rs) z).
    assert (Hlok : lok 5 6 7 (pa + Z.of_nat i * rs) (pb + Z.of_nat i * rs) L)
      by (split; [reflexivity | split; [reflexivity | eexists; reflexivity]]).
    destruct (cmpbL_spec M 1 5 6 7 F Hstr ltac:(lia) ltac:(lia) ltac:(lia) _ _ m gs hp Ra Rb Hle H32 HF
                ts L l l0 [] Hlok Hts Rx Ry) as [u [w [z' [Du [Dw E]]]]].
    exists z'.
    unfold tq_body. rewrite seq_app, tq_test_spec by lia.
    replace (n <=? Z.of_nat i) with false by (symmetry; apply Z.leb_gt; lia).
    rewrite seq_app, tq_rows_spec by exact Hi. fold L.
    rewrite seq_cons, E.
    assert (Wi : wrap I32 (Z.of_nat i) = Z.of_nat i) by (apply wrap_small; lia).
    assert (Wi1 : wrap I32 (Z.of_nat i + 1) = Z.of_nat (S i)) by (rewrite wrap_small; lia).
    unfold row_cmp. rewrite Du, Dw. unfold L, tql.
    destruct (vals_cmp u w); tq_go; reflexivity.
  Qed.

  Lemma tq_body_end : forall F a b z,
    seq (step M (exec F M)) (tq_body ts) (mk_state (tql (length l1) a b z) gs m) [] =
    OBranch 1 (mk_state (tql (length l1) a b z) gs m) [].
  Proof.
    intros F a b z. unfold tq_body. rewrite seq_app, tq_test_spec by lia.
    rewrite Z.leb_refl. reflexivity.
  Qed.

  Lemma tq_loop : forall k i F a b z, (length l1 - i = k)%nat -> (i <= length l1)%nat -> (k + cfL hp + 2 <= F)%nat ->
    exists s', step M (exec F M) (ILoop None (tq_body ts)) (mk_state (tql i a b z) gs m) [] =
      (if tabs_eqb (skipn i l1) (skipn i l2) then OBranch 0 s' [] else OReturn s' [V32 0])
      /\ s_globals s' = gs /\ s_mem s' = m.
  Proof.
    induction k as [|k IH]; intros i F a b z Hk Hi HF; rewrite step_loop0.
    - assert (Ei : i = length l1) by lia. subst i.
      rewrite tq_body_end. cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app].
      rewrite skipn_all, Hlen, skipn_all. cbn [tabs_eqb]. eexists. auto.
    - assert (Hi' : (i < length l1)%nat) by lia.
      destruct (nth_error l1 i) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      destruct (nth_error l2 i) as [y|] eqn:Ey; [| apply nth_error_None in Ey; lia].
      destruct F as [|F]; [lia |].
      destruct (tq_body_row F i a b z x y Hi' ltac:(lia) Ex Ey) as [ra [rb [z' E]]]. rewrite E.
      rewrite (skipn_nth_error l1 i x Ex), (skipn_nth_error l2 i y Ey). cbn [tabs_eqb].
      destruct (row_cmp x y).
      + rewrite exec_S, seq_one0.
        destruct (IH (S i) F ra rb z' ltac:(lia) ltac:(lia) ltac:(lia)) as [s' [E' G]].
        rewrite E'. exists s'. exact (conj eq_refl G).
      + cbn [block_out]. eexists. auto.
      + cbn [block_out]. eexists. auto.
  Qed.
End Loop.

(** ** The call *)

Ltac tq_enter Hk :=
  cbn [step]; rewrite Hk;
  cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
       List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem];
  change (wrap I32 0) with 0; rewrite ?exec_S.

Lemma tq_head_spec : forall M F gs m pa ca pb cb,
  0 <= pa < 2 ^ 32 -> 0 <= ca < 2 ^ 32 -> 0 <= pb < 2 ^ 32 -> 0 <= cb < 2 ^ 32 ->
  seq (step M (exec F M)) tq_head
    (mk_state [V32 pa; V32 ca; V32 pb; V32 cb; V32 0; V32 0; V32 0; V32 0] gs m) [] =
  if negb (ca =? cb) then OReturn (mk_state [V32 pa; V32 ca; V32 pb; V32 cb; V32 0; V32 0; V32 0; V32 0] gs m) [V32 0]
  else if pa =? pb then OReturn (mk_state [V32 pa; V32 ca; V32 pb; V32 cb; V32 0; V32 0; V32 0; V32 0] gs m) [V32 1]
  else ONormal (mk_state [V32 pa; V32 ca; V32 pb; V32 cb; V32 0; V32 0; V32 0; V32 0] gs m) [].
Proof.
  intros M F gs m pa ca pb cb Pa Ca Pb Cb.
  assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
  assert (Wb : wrap I32 pb = pb) by (apply wrap_small; lia).
  assert (Wc : wrap I32 ca = ca) by (apply wrap_small; lia).
  assert (Wd : wrap I32 cb = cb) by (apply wrap_small; lia).
  unfold tq_head. tq_go.
  destruct (ca =? cb); cbn [negb]; tq_go; [| reflexivity].
  destruct (pa =? pb); tq_go; reflexivity.
Qed.

Section Call.
  Variables (L : prim_lib) (ts : list gty).
  Hypothesis Hl : nth_error (pl_funcs L) 0 = Some f_strcmp.
  Hypothesis Hts : forallb cmp_col ts = true.

  Lemma tabeq_rows_call : forall M k s st hp pa ca pb cb l1 l2,
    lib_prefix GirWasm.alloc L M -> nth_error (wm_funcs M) k = Some (f_tabeq_rows ts) ->
    arena (s_globals s) (s_mem s) hp ->
    0 <= pa < 2 ^ 32 -> arr (rmem (mem_bytes (s_mem s)) hp (YT ts)) (msize (YT ts)) hp (Z.to_N pa) ca l1 ->
    0 <= pb < 2 ^ 32 -> arr (rmem (mem_bytes (s_mem s)) hp (YT ts)) (msize (YT ts)) hp (Z.to_N pb) cb l2 ->
    forall F, (length l1 + cfL hp + 3 <= F)%nat ->
    step M (exec F M) (ICall k) s (V32 cb :: V32 pb :: V32 ca :: V32 pa :: st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V32 (if tabs_eqb l1 l2 then 1 else 0) :: st).
  Proof.
    intros M k s st hp pa ca pb cb l1 l2 Hpre Hk Har Pa A1 Pb A2 F HF.
    pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
    pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
    destruct A1 as [[Ec1 Hc1] [Hin1 El1]]. destruct A2 as [[Ec2 Hc2] [Hin2 El2]]. subst ca cb.
    unfold inb in Hin1, Hin2.
    destruct s as [locs gs m]. cbn [s_globals s_mem s_locals] in *.
    destruct F as [|F]; [lia |].
    unfold f_tabeq_rows in Hk. tq_enter Hk.
    rewrite seq_app, tq_head_spec by lia.
    destruct (Nat.eq_dec (length l1) (length l2)) as [Hlen | Hlen].
    2:{ (* the counts differ *)
      assert (Ne : (Z.of_nat (length l1) =? Z.of_nat (length l2)) = false) by (apply Z.eqb_neq; lia).
      assert (Ft : tabs_eqb l1 l2 = false)
        by (destruct (tabs_eqb l1 l2) eqn:T; [apply tabs_eqb_len in T; contradiction | reflexivity]).
      rewrite Ft, Ne. cbn [negb call_out Datatypes.length Nat.leb firstn List.app s_globals s_mem]. reflexivity. }
    rewrite <- Hlen. rewrite Z.eqb_refl. cbn [negb].
    destruct (Z.eq_dec pa pb) as [Ep | Ep].
    { (* the same rows: equal at once *)
      subst pb. rewrite Z.eqb_refl.
      rewrite (same_addr_tabs M m gs hp ts Hstr Hts Hle H32 l1 l2 (Z.to_N pa) Hlen ltac:(lia) El1 El2).
      cbn [call_out Datatypes.length Nat.leb firstn List.app s_globals s_mem]. reflexivity. }
    replace (pa =? pb) with false by (symmetry; apply Z.eqb_neq; exact Ep).
    destruct (tq_loop M m gs hp ts Hstr Hts Hle H32 pa pb l1 l2 Pa Pb Hlen ltac:(lia) ltac:(lia) ltac:(rewrite <- Hlen; lia)
                El1 El2 (length l1) 0 F 0 0 0 ltac:(lia) ltac:(lia) ltac:(lia)) as [s' [E [Gs Ms]]].
    unfold tql in E. cbn [Z.of_nat skipn] in E.
    rewrite seq_cons, step_block0, seq_one0, E.
    destruct s' as [locs' gs' m']. cbn [s_globals s_mem] in Gs, Ms. subst gs' m'.
    destruct (tabs_eqb l1 l2); tq_go;
      cbn [call_out Datatypes.length Nat.leb Nat.eqb firstn List.app s_globals s_mem]; reflexivity.
  Qed.
End Call.

Lemma rflat_YA2 : forall m lim te ws v, rflat m lim (YA te) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ (v = GA l \/ exists loc, v = GRef loc l) /\ 0 <= p < 2 ^ 32 /\
    arr (rmem m lim te) (msize te) lim (Z.to_N p) c l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction;
  destruct H as [P [_ A]]; exists p, c, l; eauto 6.
Qed.

Lemma call_spec_same0 : forall s st hp rt v res,
  arena (s_globals s) (s_mem s) hp -> rflat (mem_bytes (s_mem s)) hp rt res v ->
  call_spec (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) s st hp rt (Some v).
Proof.
  intros s st hp rt v res Har Hr. cbn [call_spec]. exists v, hp, res.
  cbn [s_locals s_globals s_mem].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Har |]. split; [lia |]. split; [intros x _; reflexivity | exact Hr].
Qed.

Theorem tabeq_rows_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb cmp_col ts = true ->
  inst_ok GirWasm.alloc L (PTabEq n) [YA (YT ts); YA (YT ts)] YB (f_tabeq_rows ts).
Proof.
  intros L ts n Hl Hts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YA2 _ _ _ _ _ A1) as [pa [ca [l1 [-> [Ev1 [Pa Ha1]]]]]].
  destruct (rflat_YA2 _ _ _ _ _ A2) as [pb [cb [l2 [-> [Ev2 [Pb Ha2]]]]]].
  rewrite (tabeq_sem n v1 v2 l1 l2 Ev1 Ev2).
  pose proof (tabeq_rows_call L ts Hl Hts M k s st hp pa ca pb cb l1 l2 Hpre Hk Har Pa Ha1 Pb Ha2) as E.
  cbn [rev List.app]. split.
  - apply call_spec_fuel with (N := (length l1 + cfL hp + 3)%nat). intros F HF. rewrite E by exact HF.
    apply (call_spec_same0 s st hp YB _ [V32 (if tabs_eqb l1 l2 then 1 else 0)] Har).
    cbn [rflat]. reflexivity.
  - intros v _. exists (length l1 + cfL hp + 3)%nat. rewrite E by lia. discriminate.
Qed.

(** ** An array of the empty type: the counts decide *)

Lemma elems_bot : forall m lim sz p l, elems (rmem m lim YBot) sz p l -> l = [].
Proof. intros m lim sz p [|x l] H; [reflexivity |]. destruct H as [H _]. destruct x; contradiction. Qed.

Lemma tabeq_counts_call : forall M k s st pa ca pb cb,
  nth_error (wm_funcs M) k = Some f_tabeq_counts -> 0 <= ca < 2 ^ 32 -> 0 <= cb < 2 ^ 32 ->
  forall F, (1 <= F)%nat ->
  step M (exec F M) (ICall k) s (V32 cb :: V32 pb :: V32 ca :: V32 pa :: st) =
  ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V32 (if ca =? cb then 1 else 0) :: st).
Proof.
  intros M k s st pa ca pb cb Hk Ha Hb F HF. destruct F as [|F]; [lia |].
  destruct s as [locs gs m]. unfold f_tabeq_counts in Hk. tq_enter Hk.
  cbn [seq step exec_basic nth_error as_t eval_rel bool_val s_locals call_out Datatypes.length Nat.eqb
       List.app s_globals s_mem].
  rewrite (wrap_small ca), (wrap_small cb) by lia. reflexivity.
Qed.

Section Counts.
  Variables (L : prim_lib) (n : list ty) (t : gty).

  Lemma tabeq_counts_gen : forall (left : bool),
    inst_ok GirWasm.alloc L (PTabEq n) (if left then [YA YBot; YA t] else [YA t; YA YBot]) YB f_tabeq_counts.
  Proof.
    intros left. split; [destruct left; reflexivity | split; [reflexivity |]].
    intros M k s st hp ws vs Hpre Hk Har Hargs.
    assert (Sh : exists pa ca l1 pb cb l2, ws = [V32 pa; V32 ca] ++ [V32 pb; V32 cb] /\
      prim_sem (PTabEq n) vs = Some (GB (tabs_eqb l1 l2)) /\
      ca = Z.of_nat (length l1) /\ cb = Z.of_nat (length l2) /\ ca < 2 ^ 32 /\ cb < 2 ^ 32 /\
      (l1 = [] \/ l2 = [])).
    { destruct left;
      destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]];
      destruct (rflat_YA2 _ _ _ _ _ A1) as [pa [ca [l1 [-> [Ev1 [Pa [[Ec1 Hc1] [_ El1]]]]]]]];
      destruct (rflat_YA2 _ _ _ _ _ A2) as [pb [cb [l2 [-> [Ev2 [Pb [[Ec2 Hc2] [_ El2]]]]]]]];
      exists pa, ca, l1, pb, cb, l2; rewrite (tabeq_sem n v1 v2 l1 l2 Ev1 Ev2);
      (split; [reflexivity | split; [reflexivity | split; [exact Ec1 | split; [exact Ec2 | split; [exact Hc1 | split; [exact Hc2 |]]]]]]).
      - left. exact (elems_bot _ _ _ _ _ El1).
      - right. exact (elems_bot _ _ _ _ _ El2). }
    destruct Sh as [pa [ca [l1 [pb [cb [l2 [-> [Hs [-> [-> [Hc1 [Hc2 Nil]]]]]]]]]]]].
    rewrite Hs.
    assert (Eq : (Z.of_nat (length l1) =? Z.of_nat (length l2)) = tabs_eqb l1 l2).
    { destruct Nil as [-> | ->]; [rewrite tabs_eqb_nil_l; destruct l2 | rewrite tabs_eqb_nil_r; destruct l1];
        cbn [length]; try reflexivity; apply Z.eqb_neq; lia. }
    pose proof (tabeq_counts_call M k s st pa (Z.of_nat (length l1)) pb (Z.of_nat (length l2)) Hk ltac:(lia) ltac:(lia)) as E.
    rewrite Eq in E. cbn [rev List.app]. split.
    - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
      apply (call_spec_same0 s st hp YB _ [V32 (if tabs_eqb l1 l2 then 1 else 0)] Har).
      cbn [rflat]. reflexivity.
    - intros v _. exists 1%nat. rewrite E by lia. discriminate.
  Qed.
End Counts.

Theorem tabeq_counts_inst_l : forall L n t,
  inst_ok GirWasm.alloc L (PTabEq n) [YA YBot; YA t] YB f_tabeq_counts.
Proof. intros L n t. exact (tabeq_counts_gen L n t true). Qed.

Theorem tabeq_counts_inst_r : forall L n t,
  inst_ok GirWasm.alloc L (PTabEq n) [YA t; YA YBot] YB f_tabeq_counts.
Proof. intros L n t. exact (tabeq_counts_gen L n t false). Qed.

(** ** The library entry *)

Theorem tabeq_st_ok : forall L p ats rt f, nth_error (pl_funcs L) 0 = Some f_strcmp ->
  tabeq_st p ats = Some (rt, f) -> inst_ok GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f Hl H. unfold tabeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  repeat match goal with E : cmp_row _ _ = true |- _ => apply cmp_row_eq in E as [-> ?] end;
  first [ apply tabeq_counts_inst_l | apply tabeq_counts_inst_r | apply tabeq_rows_inst; assumption ].
Qed.

Theorem tabeq_st_okF : forall L p ats rt f, tabeq_st p ats = Some (rt, f) -> inst_okF GirWasm.alloc L p ats rt f.
Proof.
  intros L p ats rt f H. unfold tabeq_st in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-; apply inst_okF_scalar; reflexivity.
Qed.

Print Assumptions tabeq_rows_inst.
Print Assumptions tabeq_st_ok.
Print Assumptions tabeq_st_okF.
