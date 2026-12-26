(** * WasmLookup: the rows of a sorted table with a given first column, in one call

    A scan by key searched its table twice, for the first row with the key
    and for the end of them. One function finds both and returns the rows
    as a view of the table (a pointer to the first and their number; no
    row is copied):
    - an integer or boolean key by a halving without branches, on pointers
      ([halve]: [base], [len], and the row [len / 2] further on);
    - then the rows with the key are counted one by one up to eight, and by
      halving from there on.

    The code computes [Gir.lookup_rows] on any table; on a sorted one these
    are the rows with the key ([Lookup.lookup_rows_filter]). *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmSearch Lookup.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The key tests: the row at local [a] against the key in locals 2 (and 3) *)

Definition num_key (t : gty) : bool := match t with YI | YB => true | _ => false end.

Definition klt (t : gty) (a : nat) : list instr :=
  match t with
  | YI => [ILocalGet a; ILoad I64 None 0; ILocalGet 2; IRel I64 RLtS]
  | _ => [ILocalGet a; ILoad I32 None 0; ILocalGet 2; IRel I32 RLtU]
  end.

Definition keq (t : gty) (a : nat) : list instr :=
  match t with
  | YI => [ILocalGet a; ILoad I64 None 0; ILocalGet 2; IRel I64 REq]
  | YS => [ILocalGet a; ILoad I32 None 4; ILocalGet 3; IRel I32 REq;
           IIf (Some I32) [ILocalGet a; ILoad I32 None 0; ILocalGet a; ILoad I32 None 4; ILocalGet 2; ILocalGet 3;
                           ICall 1; IEqz I32] [IConst I32 0]]
  | _ => [ILocalGet a; ILoad I32 None 0; ILocalGet 2; IRel I32 REq]
  end.

(** ** The halving without branches

    From row [lo], [n] rows on: the first is one the test holds of, or the
    first of all; no row from [lo + n] on is. One row at most is left. *)
Definition halve_pre (kb kl kh kq : nat) (rs : Z) : list instr :=
  [ILocalGet kl; IConst I32 1; IBin I32 BShrU; ILocalTee kh; IEqz I32; IBrIf 1;
   ILocalGet kb; ILocalGet kh; IConst I32 rs; IBin I32 BMul; IBin I32 BAdd; ILocalTee kq; ILocalGet kb].

Definition halve_post (kb kl kh : nat) : list instr :=
  [ISelect; ILocalSet kb; ILocalGet kl; ILocalGet kh; IBin I32 BSub; ILocalSet kl; IBr 0].

Definition halve_body (kb kl kh kq : nat) (rs : Z) (test : list instr) : list instr :=
  halve_pre kb kl kh kq rs ++ test ++ halve_post kb kl kh.

Section Halve.
  Variables (M : wmodule) (test : list instr) (sat : gv -> bool) (t : list gv).
  Variables (gs : list val) (m : mem) (G lo0 : nat) (kb kl kh kq : nat) (p rs : Z).
  Variable Inv : list val -> Prop.
  Hypothesis Hp : 0 <= p.
  Hypothesis Hrs : 0 < rs.
  Hypothesis Hfit : p + Z.of_nat (List.length t) * rs < 2 ^ 32.
  Hypothesis Hd : NoDup [kb; kl; kh; kq].
  Hypothesis Hinv : forall L k z, Inv L -> In k [kb; kl; kh; kq] -> Inv (upd L k (V32 z)).
  Hypothesis Htest : forall F L st i x, (G <= F)%nat -> (lo0 <= i)%nat -> Inv L ->
    nth_error L kq = Some (V32 (p + Z.of_nat i * rs)) -> nth_error t i = Some x ->
    seq (step M (exec F M)) test (mk_state L gs m) st = ONormal (mk_state L gs m) (V32 (if sat x then 1 else 0) :: st).

  Definition HS (L : list val) (lo n : nat) : Prop :=
    Inv L /\ nth_error L kb = Some (V32 (p + Z.of_nat lo * rs)) /\ nth_error L kl = Some (V32 (Z.of_nat n)) /\
    (exists h, nth_error L kh = Some (V32 h)) /\ (exists q, nth_error L kq = Some (V32 q)).

  Ltac go := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel eval_bin bool_val typeof vt_eqb
         block_out bt_arity with_locals mkval s_locals s_mem s_globals List.app
         Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?wrap_wrap, ?wrap1, ?wrap0;
    repeat match goal with H : wrap I32 _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end)).

  Lemma kdist : kb <> kl /\ kb <> kh /\ kb <> kq /\ kl <> kh /\ kl <> kq /\ kh <> kq.
  Proof.
    inversion Hd as [|? ? D1 D2]; subst. inversion D2 as [|? ? D3 D4]; subst. inversion D4 as [|? ? D5 D6]; subst.
    cbn in D1, D3, D5. intuition.
  Qed.

  Lemma half_shr : forall n, Z.shiftr (Z.of_nat n) 1 = Z.of_nat (Nat.div2 n).
  Proof. intros n. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. rewrite Nat.div2_div, Nat2Z.inj_div. reflexivity. Qed.

  Lemma pre_exit : forall n lo F L, HS L lo n -> (lo + n <= List.length t)%nat -> Nat.div2 n = 0%nat ->
    seq (step M (exec F M)) (halve_pre kb kl kh kq rs) (mk_state L gs m) [] =
    OBranch 1 (mk_state (upd L kh (V32 0)) gs m) [].
  Proof.
    intros n lo F L [I0 [B0 [N0 [[h0 H0] [q0 Q0]]]]] Hln Hh.
    assert (Wn : wrap I32 (Z.of_nat n) = Z.of_nat n) by (apply wrap_small; nia).
    unfold halve_pre. go. change (1 mod width I32) with 1. rewrite half_shr, Hh. cbn [Z.of_nat]. rewrite ?wrap0.
    rewrite (set_val_upd L kh _ (V32 h0) H0) by reflexivity. go. reflexivity.
  Qed.

  Lemma pre_go : forall n lo F L, HS L lo n -> (lo + n <= List.length t)%nat -> (0 < Nat.div2 n)%nat ->
    seq (step M (exec F M)) (halve_pre kb kl kh kq rs) (mk_state L gs m) [] =
    ONormal (mk_state (upd (upd L kh (V32 (Z.of_nat (Nat.div2 n)))) kq (V32 (p + Z.of_nat (lo + Nat.div2 n) * rs))) gs m)
      [V32 (p + Z.of_nat lo * rs); V32 (p + Z.of_nat (lo + Nat.div2 n) * rs)].
  Proof.
    intros n lo F L [I0 [B0 [N0 [[h0 H0] [q0 Q0]]]]] Hln Hh.
    destruct kdist as [D1 [D2 [D3 [D4 [D5 D6]]]]].
    pose proof (div2_bounds n) as Dn. set (hf := Nat.div2 n) in *.
    assert (Wn : wrap I32 (Z.of_nat n) = Z.of_nat n) by (apply wrap_small; nia).
    assert (Wh : wrap I32 (Z.of_nat hf) = Z.of_nat hf) by (apply wrap_small; nia).
    assert (Wr : wrap I32 rs = rs) by (apply wrap_small; nia).
    assert (Wm : wrap I32 (Z.of_nat hf * rs) = Z.of_nat hf * rs) by (apply wrap_small; nia).
    assert (Wb : wrap I32 (p + Z.of_nat lo * rs) = p + Z.of_nat lo * rs) by (apply wrap_small; nia).
    assert (Wq : wrap I32 (p + Z.of_nat lo * rs + Z.of_nat hf * rs) = p + Z.of_nat (lo + hf) * rs).
    { rewrite wrap_small by nia. nia. }
    unfold halve_pre. go. change (1 mod width I32) with 1. rewrite half_shr. fold hf. rewrite Wh.
    rewrite (set_val_upd L kh _ (V32 h0) H0) by reflexivity. go.
    replace (Z.of_nat hf =? 0) with false by (symmetry; apply Z.eqb_neq; lia). go.
    rewrite (nth_upd_ne L kh kb) by congruence. go.
    rewrite (nth_upd_eq L kh _ (V32 h0) H0). go.
    rewrite (set_val_upd (upd L kh (V32 (Z.of_nat hf))) kq _ (V32 q0))
      by first [rewrite nth_upd_ne by congruence; exact Q0 | reflexivity]. go.
    rewrite !nth_upd_ne by congruence. go. reflexivity.
  Qed.

  Lemma post_ok : forall (b : bool) n lo F L h, nth_error L kb = Some (V32 (p + Z.of_nat lo * rs)) ->
    nth_error L kl = Some (V32 (Z.of_nat n)) -> nth_error L kh = Some (V32 (Z.of_nat h)) ->
    (lo + n <= List.length t)%nat -> (h <= n)%nat ->
    seq (step M (exec F M)) (halve_post kb kl kh) (mk_state L gs m)
      [V32 (if b then 1 else 0); V32 (p + Z.of_nat lo * rs); V32 (p + Z.of_nat (lo + h) * rs)] =
    OBranch 0 (mk_state (upd (upd L kb (V32 (p + Z.of_nat (if b then lo + h else lo)%nat * rs))) kl (V32 (Z.of_nat (n - h)))) gs m) [].
  Proof.
    intros b n lo F L h B0 N0 H0 Hln Hh. destruct kdist as [D1 [D2 [D3 [D4 [D5 D6]]]]].
    assert (Wn : wrap I32 (Z.of_nat n) = Z.of_nat n) by (apply wrap_small; nia).
    assert (Wh : wrap I32 (Z.of_nat h) = Z.of_nat h) by (apply wrap_small; nia).
    assert (Ws : wrap I32 (Z.of_nat n - Z.of_nat h) = Z.of_nat (n - h)) by (rewrite wrap_small by nia; lia).
    assert (S1 : (if wrap I32 (if b then 1 else 0) =? 0 then V32 (p + Z.of_nat lo * rs) else V32 (p + Z.of_nat (lo + h) * rs)) =
                 V32 (p + Z.of_nat (if b then lo + h else lo)%nat * rs)) by (destruct b; reflexivity).
    unfold halve_post. go. rewrite S1.
    rewrite (set_val_upd L kb _ _ B0) by reflexivity. go.
    repeat (rewrite nth_upd_ne by congruence; go).
    rewrite (set_val_upd (upd L kb _) kl _ (V32 (Z.of_nat n)))
      by first [rewrite nth_upd_ne by congruence; exact N0 | reflexivity]. go. reflexivity.
  Qed.

  Lemma halve_spec : forall f n lo F L, HS L lo n -> (lo0 <= lo)%nat -> (lo + n <= List.length t)%nat -> (n <= f)%nat ->
    (n + G + 2 <= F)%nat ->
    exists L', step M (exec F M) (ILoop None (halve_body kb kl kh kq rs test)) (mk_state L gs m) [] =
        OBranch 0 (mk_state L' gs m) [] /\
      HS L' (fst (lk_halve f (row_sat sat t) lo n)) (snd (lk_halve f (row_sat sat t) lo n)).
  Proof.
    assert (Stop : forall n lo F L, HS L lo n -> (lo + n <= List.length t)%nat -> Nat.div2 n = 0%nat ->
      exists L', step M (exec F M) (ILoop None (halve_body kb kl kh kq rs test)) (mk_state L gs m) [] =
        OBranch 0 (mk_state L' gs m) [] /\ HS L' lo n).
    { intros n lo F L HL Hln Z0. pose proof HL as [I0 [B0 [N0 [[h0 H0] [q0 Q0]]]]].
      destruct kdist as [D1 [D2 [D3 [D4 [D5 D6]]]]].
      cbn [step]. unfold halve_body. rewrite seq_app, (pre_exit n lo F L HL Hln Z0). cbn [block_out].
      exists (upd L kh (V32 0)). split; [reflexivity |].
      split; [apply Hinv; [exact I0 | cbn; tauto] |].
      split; [rewrite nth_upd_ne by congruence; exact B0 |]. split; [rewrite nth_upd_ne by congruence; exact N0 |].
      split; [exists 0; eapply nth_upd_eq; exact H0 | exists q0; rewrite nth_upd_ne by congruence; exact Q0]. }
    induction f as [|f IH]; intros n lo F L HL Hlo0 Hln Hf HF; cbn [lk_halve].
    { apply Stop; [exact HL | exact Hln |]. replace n with 0%nat by lia. reflexivity. }
    destruct (Nat.eqb_spec (Nat.div2 n) 0) as [Z0|NZ]; [apply Stop; assumption |].
    pose proof HL as [I0 [B0 [N0 [[h0 H0] [q0 Q0]]]]].
    destruct kdist as [D1 [D2 [D3 [D4 [D5 D6]]]]].
    pose proof (div2_bounds n) as Dn.
    cbn [step]. unfold halve_body. rewrite seq_app.
    rewrite (pre_go n lo F L HL Hln ltac:(lia)). set (hf := Nat.div2 n) in *.
    set (L2 := upd (upd L kh (V32 (Z.of_nat hf))) kq (V32 (p + Z.of_nat (lo + hf) * rs))).
    assert (I2 : Inv L2) by (unfold L2; apply Hinv; [apply Hinv; [exact I0 | cbn; tauto] | cbn; tauto]).
    assert (Q2 : nth_error L2 kq = Some (V32 (p + Z.of_nat (lo + hf) * rs))).
    { unfold L2. eapply nth_upd_eq. rewrite nth_upd_ne by congruence. exact Q0. }
    assert (B2 : nth_error L2 kb = Some (V32 (p + Z.of_nat lo * rs))) by (unfold L2; rewrite !nth_upd_ne by congruence; exact B0).
    assert (N2 : nth_error L2 kl = Some (V32 (Z.of_nat n))) by (unfold L2; rewrite !nth_upd_ne by congruence; exact N0).
    assert (H2 : nth_error L2 kh = Some (V32 (Z.of_nat hf))).
    { unfold L2. rewrite nth_upd_ne by congruence. eapply nth_upd_eq. exact H0. }
    destruct (nth_error t (lo + hf)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    replace (row_sat sat t (lo + hf)) with (sat x) by (unfold row_sat; rewrite Ex; reflexivity).
    rewrite seq_app, (Htest F L2 _ (lo + hf) x ltac:(lia) ltac:(lia) I2 Q2 Ex).
    rewrite (post_ok (sat x) n lo F L2 hf B2 N2 H2 Hln ltac:(lia)). cbn [block_out].
    destruct F as [|F0]; [lia |]. rewrite exec_S, seq1.
    set (lo1 := (if sat x then lo + hf else lo)%nat).
    set (L3 := upd (upd L2 kb (V32 (p + Z.of_nat lo1 * rs))) kl (V32 (Z.of_nat (n - hf)))).
    assert (HL3 : HS L3 lo1 (n - hf)).
    { split; [unfold L3; apply Hinv; [apply Hinv; [exact I2 | cbn; tauto] | cbn; tauto] |].
      split; [unfold L3; rewrite nth_upd_ne by congruence; eapply nth_upd_eq; exact B2 |].
      split; [unfold L3; eapply nth_upd_eq; rewrite nth_upd_ne by congruence; exact N2 |].
      split; [exists (Z.of_nat hf); unfold L3; rewrite !nth_upd_ne by congruence; exact H2 |].
      eexists. unfold L3. rewrite !nth_upd_ne by congruence. exact Q2. }
    assert (Hlo1 : (lo <= lo1 /\ lo1 + (n - hf) <= lo + n)%nat) by (unfold lo1; destruct (sat x); lia).
    destruct (IH (n - hf)%nat lo1 F0 L3 HL3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [L' [E HS']].
    unfold halve_body in E. rewrite E. exists L'. split; [reflexivity | exact HS'].
  Qed.
End Halve.


(** ** What the key tests say *)

Section Tests.
  Variables (M : wmodule) (gs : list val) (m : mem) (lim : N) (F : nat).
  Hypothesis Hlim : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Variables (L : list val) (a : nat) (pa : Z) (ws : list val) (k x0 : gv) (xs : list gv).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Ha : nth_error L a = Some (V32 pa).
  Hypothesis Hk : forall i w, nth_error ws i = Some w -> nth_error L (2 + i) = Some w.

  Ltac gk := repeat (progress (
    cbn [seq step exec_basic as_t eval_rel bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals
         mkval s_locals s_mem s_globals List.app Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
         Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?Nof8, ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?wrap_le4;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Theorem klt_ok : forall t st, num_key t = true ->
    rmem (mem_bytes m) lim t (Z.to_N pa + 0) x0 -> rflat (mem_bytes m) lim t ws k ->
    seq (step M (exec F M)) (klt t a) (mk_state L gs m) st =
    ONormal (mk_state L gs m) (V32 (if first_below false k (GT (x0 :: xs)) then 1 else 0) :: st).
  Proof.
    intros t st Ht Hx Hw.
    assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
    destruct t; try discriminate; destruct x0; try contradiction.
    - destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hw; try contradiction. subst z.
      pose proof (Hk 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Bx Lx]. unfold GirWasm.ld in Lx. apply (inb_bounds m) in Bx; [| exact Hlim].
      unfold klt. gk. destruct b, b0; gk; reflexivity.
    - destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hw; try contradiction. destruct Hw as [Rk ->].
      pose proof (Hk 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Rx [Bx Lx]]. unfold GirWasm.ld in Lx. apply (inb_bounds m) in Bx; [| exact Hlim].
      apply in_range_63 in Rx, Rk.
      unfold klt. gk. rewrite !signed_wrap64 by assumption. cbn [first_below dec value_cmp].
      destruct (Z.ltb_spec n n0) as [Lt12|Ge12].
      + rewrite (proj2 (Z.compare_lt_iff _ _) Lt12). reflexivity.
      + destruct (Z.compare_spec n n0); try lia; reflexivity.
  Qed.

  Theorem keq_ok : forall t st, flat_key t = true -> nth_error (wm_funcs M) 1 = Some f_strcmp ->
    (N.to_nat lim + 2 <= F)%nat ->
    rmem (mem_bytes m) lim t (Z.to_N pa + 0) x0 -> rflat (mem_bytes m) lim t ws k ->
    seq (step M (exec F M)) (keq t a) (mk_state L gs m) st =
    ONormal (mk_state L gs m) (V32 (if key_is k (GT (x0 :: xs)) then 1 else 0) :: st).
  Proof.
    intros t st Ht Hstr HF Hx Hw.
    assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
    destruct t; try discriminate; destruct x0; try contradiction.
    - destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hw; try contradiction. subst z.
      pose proof (Hk 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Bx Lx]. unfold GirWasm.ld in Lx. apply (inb_bounds m) in Bx; [| exact Hlim].
      unfold keq. gk. destruct b, b0; gk; reflexivity.
    - destruct ws as [|[z|z] [|]]; destruct k; cbn [rflat] in Hw; try contradiction. destruct Hw as [Rk ->].
      pose proof (Hk 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      destruct Hx as [Rx [Bx Lx]]. unfold GirWasm.ld in Lx. apply (inb_bounds m) in Bx; [| exact Hlim].
      apply in_range_63 in Rx, Rk.
      unfold keq. gk. unfold key_is. cbn [first_below dec value_cmp].
      destruct (Z.eqb_spec (wrap I64 n) (wrap I64 n0)) as [E|NE].
      + assert (n = n0) by (rewrite <- (signed_wrap64 n Rx), <- (signed_wrap64 n0 Rk), E; reflexivity).
        subst n0. rewrite Z.compare_refl. reflexivity.
      + destruct (Z.compare_spec n n0) as [->| |]; [congruence | |]; reflexivity.
    - destruct ws as [|[sp|z] [|[sl|z'] [|]]]; destruct k; cbn [rflat] in Hw; try contradiction.
      destruct Hw as [Psp [-> Sk]].
      pose proof (Hk 0%nat _ eq_refl) as K0. rewrite Nat.add_0_r in K0.
      pose proof (Hk 1%nat _ eq_refl) as K1. change (2 + 1)%nat with 3%nat in K1.
      destruct Hx as [Bx [Sx Nx]].
      rewrite N.add_0_r in Bx, Sx, Nx.
      assert (Ba1 : in_bounds m (Z.to_N pa + 0) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      assert (Ba2 : in_bounds m (Z.to_N pa + 4) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      clear Bx.
      pose proof (str_at_bytes m lim _ s Hlim H32 Sx) as Ex.
      pose proof (str_at_bytes m lim _ s0 Hlim H32 Sk) as Ey.
      unfold ldN in Ex. rewrite Z2N.id in Ex by apply ld_nonneg. rewrite Z2N.id in Ey by lia.
      assert (Ls : Z.of_nat (String.length s) < 2 ^ 32) by (destruct Sx as [I _]; unfold inb in I; lia).
      assert (Ls0 : Z.of_nat (String.length s0) < 2 ^ 32) by (destruct Sk as [I _]; unfold inb in I; lia).
      assert (Lx : (String.length s < F - 1)%nat) by (destruct Sx as [I _]; unfold inb in I; lia).
      unfold GirWasm.ld in Nx, Ex.
      assert (W1 : wrap I32 (Z.of_nat (String.length s)) = Z.of_nat (String.length s)) by (apply wrap_small; lia).
      assert (W2 : wrap I32 (Z.of_nat (String.length s0)) = Z.of_nat (String.length s0)) by (apply wrap_small; lia).
      rewrite N.add_0_r in Ba1.
      unfold keq. match goal with |- context [IIf (Some I32) ?i _] => set (inner := i) end.
      assert (HIn : seq (step M (exec F M)) inner (mk_state L gs m) [] =
        ONormal (mk_state L gs m) [V32 (match str_cmp s s0 with Eq => 1 | _ => 0 end)]).
      { set (pre := [ILocalGet a; ILoad I32 None 0; ILocalGet a; ILoad I32 None 4; ILocalGet 2; ILocalGet 3]).
        assert (Hpre : seq (step M (exec F M)) pre (mk_state L gs m) [] =
          ONormal (mk_state L gs m) [V32 (Z.of_nat (String.length s0)); V32 sp;
                                     V32 (Z.of_nat (String.length s)); V32 (le_Z (read_bytes (mem_bytes m) (Z.to_N pa) 4))]).
        { unfold pre. gk. rewrite !N.add_0_r. gk. reflexivity. }
        change inner with (pre ++ [ICall 1; IEqz I32]). rewrite seq_app, Hpre. cbn [seq].
        destruct F as [|F1]; [lia |].
        rewrite (strcmp_str M F1 1 (mk_state L gs m) [] _ _ s s0 Hstr Ex Ey ltac:(lia)).
        unfold cmp_val. destruct (str_cmp s s0); reflexivity. }
      clearbody inner. gk. unfold key_is. cbn [first_below dec value_cmp].
      destruct (Z.eqb_spec (Z.of_nat (String.length s)) (Z.of_nat (String.length s0))) as [E|NE]; gk.
      + rewrite HIn. gk. destruct (str_cmp s s0); reflexivity.
      + destruct (str_cmp s s0) eqn:C; try reflexivity.
        exfalso. apply str_cmp_eq in C. subst s0. congruence.
  Qed.
End Tests.
