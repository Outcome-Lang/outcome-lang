(** * WasmPrimsSearch: first-column binary search ([PBsearch])

    [Gir.PBsearch n upper]: in a table sorted by its first column, the
    number of rows below a key value ([Gir.gbs] with [Gir.first_below]: a row
    whose first column compares [Lt] to the key, or [Eq] when [upper]).

    One generic search function [f_bsearch_gen bcode] does the halving; its
    parameters are the table [(p, n)] and a key in a uniform shape (an i64
    and two i32s, the unused ones 0), its locals [lo], [hi], [mid]; [bcode]
    pushes whether row [mid] is below the key. Per key kind, [bcode_FI],
    [bcode_FB], [bcode_FS] compare the row's first column with the key, and a
    wrapper with the primitive's own parameters ([f_pbsearch_*]) calls the
    generic function. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order WasmSub WasmPrims.
Import ListNotations.

Local Open Scope Z_scope.

(** A row below a key by its first column ([Gir.first_below] on values). *)
Definition first_below_v (upper : bool) (key : value) (x : list value) : bool :=
  match x with
  | [] => true
  | x0 :: _ => match value_cmp x0 key with Lt => true | Eq => upper | Gt => false end
  end.

(** The halving search over row values ([Gir.gbs]). *)
Fixpoint vbs (fuel : nat) (below : list value -> bool) (t : list (list value)) (lo hi : nat) : option nat :=
  match fuel with
  | O => None
  | S f =>
      if Nat.ltb lo hi then
        let mid := Nat.div2 (lo + hi) in
        match nth_error t mid with
        | Some x => if below x then vbs f below t (S mid) hi else vbs f below t lo mid
        | None => None
        end
      else Some lo
  end.

(** ** The generic search: params 0 p, 1 n, 2 k64, 3 ka, 4 kb; locals 5 lo,
    6 hi, 7 mid. *)

Definition pbs_pre : list instr := [
  ILocalGet 5; ILocalGet 6; IRel I32 RLtU; IEqz I32; IBrIf 1;
  ILocalGet 5; ILocalGet 6; ILocalGet 5; IBin I32 BSub; IConst I32 1; IBin I32 BShrU;
  IBin I32 BAdd; ILocalSet 7].

Definition pbs_post : list instr := [
  IIf None [ILocalGet 7; IConst I32 1; IBin I32 BAdd; ILocalSet 5] [ILocalGet 7; ILocalSet 6];
  IBr 0].

Definition pbs_loop (bcode : list instr) : list instr := pbs_pre ++ bcode ++ pbs_post.

Definition f_bsearch_gen (bcode : list instr) : func :=
  mk_func [I32; I32; I64; I32; I32] [I64] [I32; I32; I32]
    [ILocalGet 1; ILocalSet 6; IBlock None [ILoop None (pbs_loop bcode)]; ILocalGet 5; IExtendU].

Lemma vbs_range : forall below t f lo hi r, (lo <= hi)%nat -> vbs f below t lo hi = Some r -> (lo <= r <= hi)%nat.
Proof.
  intros below t. induction f as [|f IH]; intros lo hi r Hlh Hr; cbn [vbs] in Hr; [discriminate |].
  destruct (Nat.ltb_spec lo hi) as [L|L]; [| injection Hr as <-; lia].
  assert (Hmid : (lo <= Nat.div2 (lo + hi) < hi)%nat) by (rewrite Nat.div2_div;
    split; [apply Nat.div_le_lower_bound | apply Nat.Div0.div_lt_upper_bound]; lia).
  destruct (nth_error t (Nat.div2 (lo + hi))); [| discriminate].
  destruct (below l); apply IH in Hr; lia.
Qed.

Section Gen.
  Variables (M : wmodule) (bcode : list instr) (below : list value -> bool).
  Variables (rs p k64 ka kb : Z) (t : list (list value)) (m : mem) (gs : list val) (G : nat).
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.

  Definition gstate (lo hi mid : nat) : state :=
    mk_state [V32 p; V32 (Z.of_nat (List.length t)); V64 k64; V32 ka; V32 kb;
              V32 (Z.of_nat lo); V32 (Z.of_nat hi); V32 (Z.of_nat mid)] gs m.

  (** What [bcode] must do: push whether row [mid] is below the key, and
      change nothing. *)
  Hypothesis Hb : forall F lo hi mid x, (G + 2 <= F)%nat -> nth_error t mid = Some x ->
    seq (step M (exec F M)) bcode (gstate lo hi mid) [] =
    ONormal (gstate lo hi mid) [V32 (if below x then 1 else 0)].

  Lemma g_len_small : Z.of_nat (List.length t) < 2 ^ 32.
  Proof. nia. Qed.

  Lemma g_wrap_nat : forall x, (x <= List.length t)%nat -> wrap I32 (Z.of_nat x) = Z.of_nat x.
  Proof. intros x Hx. apply wrap_small. pose proof g_len_small. lia. Qed.

  Ltac go5 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end)).

  Lemma gen_loop_spec : forall f lo hi mid F r,
    (lo <= hi)%nat -> (hi <= List.length t)%nat ->
    vbs f below t lo hi = Some r -> (f + G + 2 <= F)%nat ->
    exists hi' mid', step M (exec F M) (ILoop None (pbs_loop bcode)) (gstate lo hi mid) [] =
                     OBranch 0 (gstate r hi' mid') [].
  Proof.
    induction f as [|f IH]; intros lo hi mid F r Hlh Hht Hr HF; [discriminate |].
    cbn [vbs] in Hr.
    cbn [step]. unfold pbs_loop. rewrite seq_app.
    remember (seq (step M (exec F M)) (bcode ++ pbs_post)) as REST eqn:HREST.
    unfold pbs_pre, gstate.
    pose proof (g_wrap_nat lo ltac:(lia)) as Wl. pose proof (g_wrap_nat hi ltac:(lia)) as Wh.
    go5.
    destruct (Nat.ltb_spec lo hi) as [Llh|Llh].
    2: { injection Hr as <-.
         rewrite (proj2 (Z.ltb_ge (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go5.
         exists hi, mid. reflexivity. }
    rewrite (proj2 (Z.ltb_lt (Z.of_nat lo) (Z.of_nat hi)) ltac:(lia)). go5.
    change (1 mod width I32) with 1.
    assert (Wd : wrap I32 (Z.of_nat hi - Z.of_nat lo) = Z.of_nat hi - Z.of_nat lo)
      by (apply wrap_small; pose proof g_len_small; lia).
    rewrite Wd, Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    assert (Wh2 : wrap I32 ((Z.of_nat hi - Z.of_nat lo) / 2) = (Z.of_nat hi - Z.of_nat lo) / 2).
    { apply wrap_small. pose proof g_len_small.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite Wh2, mid_eq by lia. set (md := Nat.div2 (lo + hi)) in *.
    assert (Hmid : (lo <= md < hi)%nat) by (unfold md; rewrite Nat.div2_div;
      split; [apply Nat.div_le_lower_bound | apply Nat.Div0.div_lt_upper_bound]; lia).
    rewrite (g_wrap_nat md) by lia.
    destruct (nth_error t md) as [x|] eqn:Ex; [| discriminate].
    subst REST. unfold with_locals. cbn [s_globals s_mem]. rewrite seq_app.
    pose proof (Hb F lo hi md x ltac:(lia) Ex) as B. unfold gstate in B. rewrite B.
    unfold pbs_post. go5.
    destruct (below x); go5.
    - rewrite (g_wrap_nat md) by lia.
      assert (W1 : wrap I32 (Z.of_nat md + 1) = Z.of_nat (S md)) by
        (rewrite <- (g_wrap_nat (S md)) by lia; f_equal; lia).
      rewrite W1. unfold with_locals. cbn [s_globals s_mem].
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH (S md) hi md F0 r) as [h [v E]]; try lia; [exact Hr |].
      unfold gstate, pbs_loop, pbs_pre, pbs_post in E. cbn [List.app] in E. rewrite E.
      exists h, v. reflexivity.
    - unfold with_locals. cbn [s_globals s_mem].
      destruct F as [|F0]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH lo md md F0 r) as [h [v E]]; try lia; [exact Hr |].
      unfold gstate, pbs_loop, pbs_pre, pbs_post in E. cbn [List.app] in E. rewrite E.
      exists h, v. reflexivity.
  Qed.

  Theorem gen_call : forall F kg f r (s : state) st,
    nth_error (wm_funcs M) kg = Some (f_bsearch_gen bcode) ->
    s_mem s = m -> s_globals s = gs ->
    vbs f below t 0 (List.length t) = Some r -> (f + G + 3 <= F)%nat ->
    step M (exec (S F) M) (ICall kg) s
      (V32 kb :: V32 ka :: V64 k64 :: V32 (Z.of_nat (List.length t)) :: V32 p :: st)
    = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros F kg f r [locs gs' m'] st Hk Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    cbn [step]. rewrite Hk.
    cbn [f_bsearch_gen fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    rewrite wrap0, exec_S.
    cbn [seq step exec_basic nth_error set_val typeof vt_eqb with_locals s_locals s_globals s_mem].
    destruct (gen_loop_spec f 0 (List.length t) 0 F r) as [h [v E]]; try lia; [exact Hr |].
    unfold gstate in E. cbn [Z.of_nat] in E. cbn [step] in E.
    unfold with_locals. cbn [s_globals s_mem]. rewrite E.
    pose proof (vbs_range below t f 0 (List.length t) r ltac:(lia) Hr) as Rr.
    cbn [block_out bt_arity Nat.leb firstn List.app seq step exec_basic nth_error s_locals
         call_out Datatypes.length Nat.eqb skipn].
    rewrite (g_wrap_nat r) by lia. reflexivity.
  Qed.
End Gen.

(** ** Comparing row [mid]'s first column with the key *)

Definition raddr (rs : Z) : list instr :=
  [ILocalGet 0; ILocalGet 7; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd].

Definition bcode_FI (rs : Z) (o : N) (upper : bool) : list instr :=
  raddr rs ++ [ILoad I64 None o; ILocalGet 2; IRel I64 (if upper then RLeS else RLtS)].

Definition bcode_FB (rs : Z) (o : N) (upper : bool) : list instr :=
  raddr rs ++ [ILoad I32 None o; ILocalGet 3; IRel I32 (if upper then RLeU else RLtU)].

Definition bcode_FS (kstr : nat) (rs : Z) (o : N) (upper : bool) : list instr :=
  (raddr rs ++ [ILoad I32 None o] ++ raddr rs ++ [ILoad I32 None (o + 4); ILocalGet 3; ILocalGet 4])
  ++ [ICall kstr] ++ [IConst I32 0; IRel I32 (if upper then RLeS else RLtS)].

(** The primitive's own entry points, by key kind. *)
Definition pre_FI : list instr := [ILocalGet 0; ILocalGet 1; ILocalGet 2; IConst I32 0; IConst I32 0].
Definition pre_FB : list instr := [ILocalGet 0; ILocalGet 1; IConst I64 0; ILocalGet 2; IConst I32 0].
Definition pre_FS : list instr := [ILocalGet 0; ILocalGet 1; IConst I64 0; ILocalGet 2; ILocalGet 3].
Definition f_pbs_FI (kg : nat) : func := mk_func [I32; I32; I64] [I64] [] (pre_FI ++ [ICall kg]).
Definition f_pbs_FB (kg : nat) : func := mk_func [I32; I32; I32] [I64] [] (pre_FB ++ [ICall kg]).
Definition f_pbs_FS (kg : nat) : func := mk_func [I32; I32; I32; I32] [I64] [] (pre_FS ++ [ICall kg]).

Lemma wrap64_0 : wrap I64 0 = 0. Proof. reflexivity. Qed.

Lemma signed0 : signed I32 0 = 0. Proof. reflexivity. Qed.
Lemma signed64_0 : signed I64 0 = 0. Proof. reflexivity. Qed.

Section Kinds.
  Variables (M : wmodule) (rs p : Z) (o : N) (upper : bool).
  Variables (t : list (list value)) (m : mem) (gs : list val) (G : nat).
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.

  (** Row [i]'s first column, of kind [k], at offset [o]. *)
  Definition first_at (k : fk) : Prop :=
    forall i x, nth_error t i = Some x ->
      exists x0 rest, x = x0 :: rest /\ fval_at m (Z.to_N (p + Z.of_nat i * rs) + o) k x0 /\ str_ok G x0.

  Ltac go6 := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel eval_bin bool_val set_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app exec_load access_width
         option_map fst snd Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb
         Datatypes.length firstn raddr gstate];
    rewrite ?Nof8, ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?wrap64_0, ?wrap_le4, ?signed0, ?signed64_0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma addr_facts : forall mid, (mid < List.length t)%nat ->
    wrap I32 p = p /\ wrap I32 rs = rs /\ wrap I32 (Z.of_nat mid) = Z.of_nat mid /\
    wrap I32 (Z.of_nat mid * rs) = Z.of_nat mid * rs /\
    wrap I32 (p + Z.of_nat mid * rs) = p + Z.of_nat mid * rs.
  Proof.
    intros mid Hm. repeat split; apply wrap_small; nia.
  Qed.

  Lemma Hb_FI : forall kz, - 2 ^ 63 <= kz < 2 ^ 63 -> first_at FI ->
    forall F lo hi mid x, (G + 2 <= F)%nat -> nth_error t mid = Some x ->
    seq (step M (exec F M)) (bcode_FI rs o upper) (gstate p (wrap I64 kz) 0 0 t m gs lo hi mid) [] =
    ONormal (gstate p (wrap I64 kz) 0 0 t m gs lo hi mid)
      [V32 (if first_below_v upper (VInt kz) x then 1 else 0)].
  Proof.
    intros kz Hkz Hf F lo hi mid x HF Ex.
    assert (Hmid : (mid < List.length t)%nat) by (apply nth_error_Some; congruence).
    destruct (Hf mid x Ex) as [x0 [rest [-> [Hx0 _]]]].
    destruct x0; cbn [fval_at] in Hx0; try contradiction.
    destruct Hx0 as [Rn [B L]]. unfold ld in L.
    destruct (addr_facts mid Hmid) as [W1 [W2 [W3 [W4 W5]]]].
    unfold bcode_FI. destruct upper; go6; rewrite !signed_wrap64 by assumption;
      cbn [first_below_v value_cmp].
    - destruct (Z.leb_spec z kz); destruct (Z.compare_spec z kz); try lia; go6; reflexivity.
    - destruct (Z.ltb_spec z kz); destruct (Z.compare_spec z kz); try lia; go6; reflexivity.
  Qed.

  Lemma Hb_FB : forall (bk : bool), first_at FB ->
    forall F lo hi mid x, (G + 2 <= F)%nat -> nth_error t mid = Some x ->
    seq (step M (exec F M)) (bcode_FB rs o upper) (gstate p 0 (if bk then 1 else 0) 0 t m gs lo hi mid) [] =
    ONormal (gstate p 0 (if bk then 1 else 0) 0 t m gs lo hi mid)
      [V32 (if first_below_v upper (VBool bk) x then 1 else 0)].
  Proof.
    intros bk Hf F lo hi mid x HF Ex.
    assert (Hmid : (mid < List.length t)%nat) by (apply nth_error_Some; congruence).
    destruct (Hf mid x Ex) as [x0 [rest [-> [Hx0 _]]]].
    destruct x0; cbn [fval_at] in Hx0; try contradiction.
    destruct Hx0 as [B L]. unfold ld in L.
    destruct (addr_facts mid Hmid) as [W1 [W2 [W3 [W4 W5]]]].
    unfold bcode_FB. destruct upper, b, bk; go6; reflexivity.
  Qed.

  Lemma signed_cmp_lt : forall c, (signed I32 (wrap I32 (cmp_z c)) <? 0) = match c with Lt => true | _ => false end.
  Proof. intros []; reflexivity. Qed.
  Lemma signed_cmp_le : forall c, (signed I32 (wrap I32 (cmp_z c)) <=? 0) = match c with Gt => false | _ => true end.
  Proof. intros []; reflexivity. Qed.

  Lemma Hb_FS : forall kstr (ka : Z) (sk : string), nth_error (wm_funcs M) kstr = Some f_strcmp ->
    bytes_at m ka (list_byte_of_string sk) -> first_at FS ->
    forall F lo hi mid x, (G + 2 <= F)%nat -> nth_error t mid = Some x ->
    seq (step M (exec F M)) (bcode_FS kstr rs o upper)
      (gstate p 0 ka (Z.of_nat (String.length sk)) t m gs lo hi mid) [] =
    ONormal (gstate p 0 ka (Z.of_nat (String.length sk)) t m gs lo hi mid)
      [V32 (if first_below_v upper (VStr sk) x then 1 else 0)].
  Proof.
    intros kstr ka sk Hstr Hk Hf F lo hi mid x HF Ex.
    assert (Hmid : (mid < List.length t)%nat) by (apply nth_error_Some; congruence).
    destruct (Hf mid x Ex) as [x0 [rest [-> [Hx0 Hok]]]].
    destruct x0; cbn [fval_at str_ok] in Hx0, Hok; try contradiction.
    destruct Hx0 as [B1 [S1 N1]].
    set (a := (Z.to_N (p + Z.of_nat mid * rs) + o)%N) in *.
    assert (Ba : in_bounds m a 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B1. lia. }
    assert (Bb : in_bounds m (a + 4) 4 = true).
    { unfold in_bounds in *. apply N.leb_le. apply N.leb_le in B1. lia. }
    clear B1.
    destruct (addr_facts mid Hmid) as [W1 [W2 [W3 [W4 W5]]]].
    unfold bcode_FS. rewrite seq_app.
    set (pre := raddr rs ++ [ILoad I32 None o] ++ raddr rs ++ [ILoad I32 None (o + 4); ILocalGet 3; ILocalGet 4]).
    assert (Hpre : seq (step M (exec F M)) pre (gstate p 0 ka (Z.of_nat (String.length sk)) t m gs lo hi mid) [] =
      ONormal (gstate p 0 ka (Z.of_nat (String.length sk)) t m gs lo hi mid)
        [V32 (Z.of_nat (String.length sk)); V32 ka; V32 (Z.of_nat (String.length s)); V32 (ld m a 4)]).
    { unfold pre, a in *. unfold ld in *. rewrite <- N.add_assoc in Bb, N1. go6. reflexivity. }
    rewrite Hpre. cbn [seq List.app].
    destruct F as [|F']; [lia |].
    rewrite (strcmp_str M F' kstr (gstate p 0 ka (Z.of_nat (String.length sk)) t m gs lo hi mid) [] (ld m a 4) ka s sk Hstr S1 Hk) by lia.
    unfold cmp_val. go6. cbn [first_below_v value_cmp].
    destruct upper; cbn [eval_rel]; rewrite ?signed_cmp_lt, ?signed_cmp_le;
      destruct (str_cmp s sk); go6; reflexivity.
  Qed.

  (** The three entry points. *)
  Ltac wrapper_call Hkw Hg :=
    cbn [step]; rewrite Hkw;
    cbn [f_pbs_FI f_pbs_FB f_pbs_FS fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb
         firstn rev List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval
         s_globals s_mem];
    rewrite exec_S, seq_app;
    match goal with |- context [seq ?e [ICall ?k]] =>
      let R := fresh "R" in let HR := fresh "HR" in
      remember (seq e [ICall k]) as R eqn:HR;
      unfold pre_FI, pre_FB, pre_FS; go6; subst R; cbn [seq]
    end;
    rewrite Hg.

  Theorem pbsearch_FI : forall kg kw kz f r (s : state) st F,
    nth_error (wm_funcs M) kg = Some (f_bsearch_gen (bcode_FI rs o upper)) ->
    nth_error (wm_funcs M) kw = Some (f_pbs_FI kg) ->
    first_at FI -> - 2 ^ 63 <= kz < 2 ^ 63 -> s_mem s = m -> s_globals s = gs ->
    vbs f (first_below_v upper (VInt kz)) t 0 (List.length t) = Some r -> (f + G + 4 <= F)%nat ->
    step M (exec (S F) M) (ICall kw) s (V64 (wrap I64 kz) :: V32 (Z.of_nat (List.length t)) :: V32 p :: st)
    = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros kg kw kz f r [locs gs' m'] st F Hkg Hkw Hf Hkz Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    destruct F as [|F']; [lia |].
    assert (Hgen := gen_call M (bcode_FI rs o upper) (first_below_v upper (VInt kz)) rs p (wrap I64 kz) 0 0
                     t m gs G Hp Hrs Hfit (Hb_FI kz Hkz Hf) F' kg f r
                     (mk_state [V32 p; V32 (Z.of_nat (List.length t)); V64 (wrap I64 kz)] gs m) [] Hkg
                     eq_refl eq_refl Hr ltac:(lia)).
    wrapper_call Hkw Hgen. reflexivity.
  Qed.

  Theorem pbsearch_FB : forall kg kw (bk : bool) f r (s : state) st F,
    nth_error (wm_funcs M) kg = Some (f_bsearch_gen (bcode_FB rs o upper)) ->
    nth_error (wm_funcs M) kw = Some (f_pbs_FB kg) ->
    first_at FB -> s_mem s = m -> s_globals s = gs ->
    vbs f (first_below_v upper (VBool bk)) t 0 (List.length t) = Some r -> (f + G + 4 <= F)%nat ->
    step M (exec (S F) M) (ICall kw) s
      (V32 (if bk then 1 else 0) :: V32 (Z.of_nat (List.length t)) :: V32 p :: st)
    = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros kg kw bk f r [locs gs' m'] st F Hkg Hkw Hf Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    destruct F as [|F']; [lia |].
    assert (Hgen := gen_call M (bcode_FB rs o upper) (first_below_v upper (VBool bk)) rs p 0
                     (if bk then 1 else 0) 0 t m gs G Hp Hrs Hfit (Hb_FB bk Hf) F' kg f r
                     (mk_state [V32 p; V32 (Z.of_nat (List.length t)); V32 (if bk then 1 else 0)] gs m) [] Hkg
                     eq_refl eq_refl Hr ltac:(lia)).
    wrapper_call Hkw Hgen. reflexivity.
  Qed.

  Theorem pbsearch_FS : forall kstr kg kw (ka : Z) (sk : string) f r (s : state) st F,
    nth_error (wm_funcs M) kstr = Some f_strcmp ->
    nth_error (wm_funcs M) kg = Some (f_bsearch_gen (bcode_FS kstr rs o upper)) ->
    nth_error (wm_funcs M) kw = Some (f_pbs_FS kg) ->
    first_at FS -> bytes_at m ka (list_byte_of_string sk) -> s_mem s = m -> s_globals s = gs ->
    vbs f (first_below_v upper (VStr sk)) t 0 (List.length t) = Some r -> (f + G + 4 <= F)%nat ->
    step M (exec (S F) M) (ICall kw) s
      (V32 (Z.of_nat (String.length sk)) :: V32 ka :: V32 (Z.of_nat (List.length t)) :: V32 p :: st)
    = ONormal s (V64 (Z.of_nat r) :: st).
  Proof.
    intros kstr kg kw ka sk f r [locs gs' m'] st F Hstr Hkg Hkw Hf Hk Hm Hg Hr HF. cbn in Hm, Hg. subst m' gs'.
    destruct F as [|F']; [lia |].
    assert (Hgen := gen_call M (bcode_FS kstr rs o upper) (first_below_v upper (VStr sk)) rs p 0
                     ka (Z.of_nat (String.length sk)) t m gs G Hp Hrs Hfit (Hb_FS kstr ka sk Hstr Hk Hf) F' kg f r
                     (mk_state [V32 p; V32 (Z.of_nat (List.length t)); V32 ka; V32 (Z.of_nat (String.length sk))] gs m)
                     [] Hkg eq_refl eq_refl Hr ltac:(lia)).
    wrapper_call Hkw Hgen. reflexivity.
  Qed.
End Kinds.
