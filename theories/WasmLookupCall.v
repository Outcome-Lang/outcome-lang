(** * WasmLookupCall: the lookup function, called on a table in memory *)
From Stdlib Require Import ZArith NArith List Bool String Lia.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmSearch.
From OC Require Import Lookup WasmLookup WasmLookupRun WasmLookupNum WasmLookupStr.
Import ListNotations.
Local Open Scope Z_scope.

Definition lookup_body (np : nat) (rs : Z) (t0 : gty) : list instr :=
  if num_key t0 then find_num np rs t0 ++ tail_num np rs t0 else find_str np rs ++ tail_str np rs.

(** Parameters: the table's rows (pointer, count), the key. Results: the
    first row with the key, how many there are. *)
Definition f_lookup (rowt t0 : gty) : func :=
  mk_func ([I32; I32] ++ flat t0) [I32; I32] [I32; I32; I32; I32; I32; I32]
    (lookup_body (2 + nflat t0) (Z.of_N (msize rowt)) t0).

(** ** A part of an array is an array *)

Lemma elems_skipn : forall (R : N -> gv -> Prop) sz n l p, elems R sz p l -> elems R sz (p + N.of_nat n * sz)%N (skipn n l).
Proof.
  intros R sz. induction n as [|n IH]; intros [|x l] p H; cbn [skipn].
  - exact I.
  - replace (p + N.of_nat 0 * sz)%N with p by lia. exact H.
  - exact I.
  - destruct H as [_ H]. apply IH in H. replace (p + N.of_nat (S n) * sz)%N with (p + sz + N.of_nat n * sz)%N by lia. exact H.
Qed.

Lemma elems_firstn : forall (R : N -> gv -> Prop) sz n l p, elems R sz p l -> elems R sz p (firstn n l).
Proof.
  intros R sz. induction n as [|n IH]; intros [|x l] p H; cbn [firstn]; try exact I.
  destruct H as [Hx H]. split; [exact Hx | apply IH; exact H].
Qed.

Section Call.
  Variables (M : wmodule) (t0 : gty) (rest : list gty) (kv : gv) (l : list gv) (w2 : list val).
  Variables (s : state) (hp : N) (p : Z).
  Let rs := Z.of_N (msize (YT (t0 :: rest))).
  Hypothesis Hstr : nth_error (wm_funcs M) 1 = Some f_strcmp.
  Hypothesis Ht : flat_key t0 = true.
  Hypothesis Hsz : (0 < msize (YT (t0 :: rest)))%N.
  Hypothesis Hlim : (hp <= mem_size (s_mem s))%N.
  Hypothesis H32 : (hp < 2 ^ 32)%N.
  Hypothesis Hp : 0 <= p < 2 ^ 32.
  Hypothesis Hin : (Z.to_N p + N.of_nat (List.length l) * msize (YT (t0 :: rest)) <= hp)%N.
  Hypothesis Hel : elems (rmem (mem_bytes (s_mem s)) hp (YT (t0 :: rest))) (msize (YT (t0 :: rest))) (Z.to_N p) l.
  Hypothesis Hkey : rflat (mem_bytes (s_mem s)) hp t0 w2 kv.

  Let a := lookup_first kv l.
  Let pre := V32 p :: V32 (Z.of_nat (List.length l)) :: w2.
  Let np := List.length pre.
  Let row (i : nat) : Z := p + Z.of_nat i * rs.

  Lemma rs_pos : 0 < rs. Proof. unfold rs. lia. Qed.
  Lemma rows_fit : p + Z.of_nat (List.length l) * rs < 2 ^ 32. Proof. unfold rs. nia. Qed.
  (** Row [i]: its address, and its first column there. *)
  Lemma row_at : forall i x, nth_error l i = Some x -> 0 <= row i < 2 ^ 32 /\ row i + rs <= Z.of_N hp /\
    exists x0 xs, x = GT (x0 :: xs) /\ rmem (mem_bytes (s_mem s)) hp t0 (Z.to_N (row i) + 0) x0.
  Proof.
    intros i x E. assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
    pose proof rs_pos. unfold row. split; [unfold rs in *; nia |]. split; [unfold rs in *; nia |].
    pose proof (elems_nth _ _ _ _ _ _ Hel E) as Rx.
    destruct x as [| | | | xs | | | | | |]; cbn [rmem] in Rx; try contradiction.
    destruct xs as [|x0 xs]; cbn [flds] in Rx; [contradiction |]. destruct Rx as [Rx _].
    exists x0, xs. split; [reflexivity |]. rewrite <- row_addr in Rx by lia. fold rs in Rx.
    replace (up (galign t0) 0) with 0%N in Rx by (destruct t0; try discriminate; reflexivity). exact Rx.
  Qed.

  Lemma key_nth : forall bs l1 h q c e i w, nth_error w2 i = Some w -> nth_error (frm pre bs l1 h q c e) (2 + i) = Some w.
  Proof.
    intros. unfold frm, pre. cbn [List.app nth_error Nat.add]. rewrite nth_error_app1; [assumption |].
    apply nth_error_Some. congruence.
  Qed.

  Notation G := (N.to_nat hp + 3)%nat.
  Notation St := (fun L => mk_state L (s_globals s) (s_mem s)).

  Lemma T_ltq : num_key t0 = true -> forall F bs l1 h c e st i x, (G <= F)%nat -> nth_error l i = Some x ->
    seq (step M (exec F M)) (klt t0 (np + 3)) (St (frm pre bs l1 h (row i) c e)) st =
    ONormal (St (frm pre bs l1 h (row i) c e)) (V32 (if first_below false kv x then 1 else 0) :: st).
  Proof.
    intros Hn F bs l1 h c e st i x HF E. destruct (row_at i x E) as [Rw [_ [x0 [xs [-> Rx]]]]].
    apply (klt_ok M (s_globals s) (s_mem s) hp F Hlim H32 (frm pre bs l1 h (row i) c e) (np + 3) (row i) w2 kv x0 xs Rw);
      [unfold np; rewrite frm_nth; reflexivity | intros; apply key_nth; assumption | exact Hn | exact Rx | exact Hkey].
  Qed.

  Lemma T_ltb : num_key t0 = true -> forall F l1 h q c e st i x, (G <= F)%nat -> nth_error l i = Some x ->
    seq (step M (exec F M)) (klt t0 (np + 0)) (St (frm pre (row i) l1 h q c e)) st =
    ONormal (St (frm pre (row i) l1 h q c e)) (V32 (if first_below false kv x then 1 else 0) :: st).
  Proof.
    intros Hn F l1 h q c e st i x HF E. destruct (row_at i x E) as [Rw [_ [x0 [xs [-> Rx]]]]].
    apply (klt_ok M (s_globals s) (s_mem s) hp F Hlim H32 (frm pre (row i) l1 h q c e) (np + 0) (row i) w2 kv x0 xs Rw);
      [unfold np; rewrite frm_nth; reflexivity | intros; apply key_nth; assumption | exact Hn | exact Rx | exact Hkey].
  Qed.

  Lemma T_eqq : forall F bs l1 h c e st i x, (G <= F)%nat -> nth_error l i = Some x ->
    seq (step M (exec F M)) (keq t0 (np + 3)) (St (frm pre bs l1 h (row i) c e)) st =
    ONormal (St (frm pre bs l1 h (row i) c e)) (V32 (if key_is kv x then 1 else 0) :: st).
  Proof.
    intros F bs l1 h c e st i x HF E. destruct (row_at i x E) as [Rw [_ [x0 [xs [-> Rx]]]]].
    apply (keq_ok M (s_globals s) (s_mem s) hp F Hlim H32 (frm pre bs l1 h (row i) c e) (np + 3) (row i) w2 kv x0 xs Rw);
      [unfold np; rewrite frm_nth; reflexivity | intros; apply key_nth; assumption | exact Ht | exact Hstr | lia | exact Rx | exact Hkey].
  Qed.

  Lemma T_eqb : forall F l1 h q c e st i x, (G <= F)%nat -> nth_error l i = Some x ->
    seq (step M (exec F M)) (keq t0 (np + 0)) (St (frm pre (row i) l1 h q c e)) st =
    ONormal (St (frm pre (row i) l1 h q c e)) (V32 (if key_is kv x then 1 else 0) :: st).
  Proof.
    intros F l1 h q c e st i x HF E. destruct (row_at i x E) as [Rw [_ [x0 [xs [-> Rx]]]]].
    apply (keq_ok M (s_globals s) (s_mem s) hp F Hlim H32 (frm pre (row i) l1 h q c e) (np + 0) (row i) w2 kv x0 xs Rw);
      [unfold np; rewrite frm_nth; reflexivity | intros; apply key_nth; assumption | exact Ht | exact Hstr | lia | exact Rx | exact Hkey].
  Qed.

  Lemma T_str : t0 = YS -> forall F lo hi q c e i x, (G <= F)%nat -> nth_error l i = Some x ->
    exists z, 0 <= z < 2 ^ 32 /\ (z = 0 <-> key_is kv x = true) /\
    seq (step M (exec F M)) (str_test np rs) (St (frm pre lo hi (Z.of_nat i) q c e)) [] =
    ONormal (St (frm pre lo hi (Z.of_nat i) (row i) z e)) [V32 (if first_below false kv x then 1 else 0)].
  Proof.
    intros Et F lo hi q c e i x HF E. destruct (row_at i x E) as [Rw [Rf [x0 [xs [-> Rx]]]]].
    assert (Hi : (i < List.length l)%nat) by (apply nth_error_Some; congruence).
    pose proof rs_pos as Prs.
    assert (Kk : exists s0 sp, kv = GS s0 /\ w2 = [V32 sp; V32 (Z.of_nat (String.length s0))] /\ 0 <= sp < 2 ^ 32 /\
      str_at (mem_bytes (s_mem s)) hp (Z.to_N sp) s0).
    { clear - Hkey Et. subst t0. destruct w2 as [|[sp|z] [|[sl|z'] [|]]]; destruct kv; cbn [rflat] in Hkey; try contradiction.
      destruct Hkey as [Psp [-> Sk]]. eauto 8. }
    destruct Kk as [s0 [sp [Ek [Ew [Psp Sk]]]]].
    assert (Kx : exists s1, x0 = GS s1 /\ inb hp (Z.to_N (row i)) 8 /\
      str_at (mem_bytes (s_mem s)) hp (ldN (mem_bytes (s_mem s)) (Z.to_N (row i))) s1 /\
      ld (mem_bytes (s_mem s)) (Z.to_N (row i) + 4)%N 4 = Z.of_nat (String.length s1)).
    { clear - Rx Et. subst t0. rewrite N.add_0_r in Rx. destruct x0; cbn [rmem] in Rx; try contradiction.
      destruct Rx as [Bx [Sx Nx]]. eauto 6. }
    destruct Kx as [s1 [-> [Bx [Sx Nx]]]].
    set (L0 := frm pre lo hi (Z.of_nat i) q c e).
    assert (Hra := raddr_spec M F L0 (s_globals s) (s_mem s) p rs i (np + 2) (np + 3) q eq_refl
      ltac:(unfold L0, np; rewrite frm_nth; reflexivity) ltac:(unfold L0, np; rewrite frm_nth; reflexivity)
      ltac:(lia) ltac:(lia) ltac:(pose proof rows_fit; nia) ltac:(unfold row in Rf; lia)).
    unfold str_test. rewrite seq_app, Hra. fold (row i).
    replace (upd L0 (np + 3) (V32 (row i))) with (frm pre lo hi (Z.of_nat i) (row i) c e)
      by (unfold L0, frm, np; rewrite upd_app_len; reflexivity).
    exists (wrap I32 (cmp_z (str_cmp s1 s0))).
    split; [destruct (str_cmp s1 s0); cbn; lia |].
    split; [unfold key_is; subst kv; cbn [first_below dec value_cmp]; destruct (str_cmp s1 s0); cbn; split; intros; congruence || lia |].
    pose proof (str_at_bytes (s_mem s) hp _ s1 Hlim H32 Sx) as Ex.
    pose proof (str_at_bytes (s_mem s) hp _ s0 Hlim H32 Sk) as Ey.
    unfold ldN in Ex. rewrite Z2N.id in Ex by apply ld_nonneg. rewrite Z2N.id in Ey by lia.
    set (Lq := frm pre lo hi (Z.of_nat i) (row i) c e).
    assert (Nq : nth_error Lq (np + 3) = Some (V32 (row i))) by (unfold Lq, np; rewrite frm_nth; reflexivity).
    assert (N2 : nth_error Lq 2 = Some (V32 sp)) by (unfold Lq, frm, pre; rewrite Ew; reflexivity).
    assert (N3 : nth_error Lq 3 = Some (V32 (Z.of_nat (String.length s0)))) by (unfold Lq, frm, pre; rewrite Ew; reflexivity).
    assert (Wq : wrap I32 (row i) = row i) by (apply wrap_small; lia).
    assert (B1 : in_bounds (s_mem s) (Z.to_N (row i)) 4 = true) by (unfold inb in Bx; unfold in_bounds; apply N.leb_le; lia).
    assert (B2 : in_bounds (s_mem s) (Z.to_N (row i) + 4) 4 = true) by (unfold inb in Bx; unfold in_bounds; apply N.leb_le; lia).
    assert (Ls1 : (String.length s1 < F - 1)%nat) by (destruct Sx as [I _]; unfold inb in I; lia).
    unfold ld in Nx, Ex.
    set (code := [ILocalGet (np + 3); ILoad I32 None 0; ILocalGet (np + 3); ILoad I32 None 4; ILocalGet 2; ILocalGet 3]).
    assert (Hpre : seq (step M (exec F M)) code (St Lq) [] =
      ONormal (St Lq) [V32 (Z.of_nat (String.length s0)); V32 sp; V32 (Z.of_nat (String.length s1));
                       V32 (le_Z (read_bytes (mem_bytes (s_mem s)) (Z.to_N (row i)) 4))]).
    { unfold code. repeat (progress (
        cbn [seq step exec_basic as_t bool_val exec_load access_width option_map s_locals s_globals s_mem mkval];
        rewrite ?Nq, ?N2, ?N3, ?Wq, ?Nof4, ?N.add_0_r, ?B1, ?B2, ?wrap_le4, ?Nx)). reflexivity. }
    match goal with |- seq _ ?u _ _ = _ => change u with (code ++ [ICall 1; ILocalTee (np + 4); IConst I32 0; IRel I32 RLtS]) end.
    rewrite seq_app, Hpre. cbn [seq]. destruct F as [|F1]; [lia |].
    rewrite (strcmp_str M F1 1 (St Lq) [] _ _ s1 s0 Hstr Ex Ey ltac:(lia)).
    unfold cmp_val. cbn [seq step exec_basic s_locals].
    unfold Lq, np. erewrite frm_set by reflexivity. cbn [upd].
    cbn [seq step exec_basic s_locals as_t mkval with_locals s_globals s_mem]. fold (frm pre lo hi (Z.of_nat i) (row i) (wrap I32 (cmp_z (str_cmp s1 s0))) e).
    subst kv. cbn [first_below dec value_cmp]. destruct (str_cmp s1 s0); reflexivity.
  Qed.

  Lemma key_len : List.length w2 = nflat t0.
  Proof. exact (rflat_key_len _ _ _ _ _ Ht Hkey). Qed.

  Theorem lookup_call : forall k st F, nth_error (wm_funcs M) k = Some (f_lookup (YT (t0 :: rest)) t0) ->
    (List.length l + G + 13 <= F)%nat ->
    step M (exec F M) (ICall k) s (rev pre ++ st) =
    ONormal s ([V32 (Z.of_nat (lookup_count kv l)); V32 (row a)] ++ st).
  Proof.
    intros k st F Hk HF.
    assert (Hargs : args_ok ([I32; I32] ++ flat t0) pre = true) by (cbn [List.app args_ok vt_eqb typeof andb pre]; exact (rflat_key_args _ _ _ _ _ Ht Hkey)).
    pose proof (args_ok_len _ _ Hargs) as Hl.
    assert (Enp : (2 + nflat t0 = np)%nat) by (unfold np, pre; cbn [List.length]; rewrite key_len; reflexivity).
    cbn [step]. rewrite Hk. unfold f_lookup. cbn [fn_params fn_results fn_locals fn_body].
    remember ([I32; I32] ++ flat t0) as ps eqn:Eps. clear Eps.
    rewrite length_app, length_rev, Hl.
    replace (Nat.leb (List.length pre) (List.length pre + List.length st)) with true by (symmetry; apply Nat.leb_le; lia).
    rewrite firstn_app, length_rev, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite length_rev; lia).
    rewrite rev_involutive, Hargs.
    rewrite skipn_app, length_rev, Nat.sub_diag, skipn_O, skipn_all2 by (rewrite length_rev; lia).
    destruct F as [|F0]; [lia |]. rewrite exec_S. unfold call_locals. cbn [map default_val mkval fn_locals].
    change (wrap I32 0) with 0. fold (frm pre 0 0 0 0 0 0). fold rs. rewrite Enp.
    pose proof rs_pos as Prs. pose proof rows_fit as Hfit. pose proof (lookup_first_le kv l) as Hal. fold a in Hal.
    unfold lookup_body. destruct (num_key t0) eqn:Hn.
    - assert (Ea : lk_first (row_sat (first_below false kv) l) (List.length l) = a).
      { unfold a, lookup_first. clear - Hn Hkey. destruct t0; try discriminate; destruct kv; try reflexivity;
          destruct w2 as [|[z|z] [|]]; cbn [rflat] in Hkey; contradiction. }
      destruct (find_ok M t0 kv l w2 (s_globals s) (s_mem s) G p rs ltac:(lia) Prs Hfit
                  (T_ltq Hn) (T_ltb Hn) F0 ltac:(lia)) as [l1 [h1 [q1 E1]]].
      destruct (tail_ok M t0 kv l w2 (s_globals s) (s_mem s) G p rs ltac:(lia) Prs Hfit
                  T_eqq T_eqb a F0 l1 h1 q1 Hal ltac:(lia)) as [L' E2].
      fold pre in E1, E2. fold np in E1, E2. rewrite Ea in E1. rewrite seq_app, E1, E2.
      cbn [call_out Datatypes.length Nat.eqb s_locals s_globals s_mem]. destruct s; reflexivity.
    - assert (Et : t0 = YS) by (destruct t0; try discriminate; reflexivity).
      assert (Ea : lk_search (List.length l) (row_sat (first_below false kv) l) 0 (List.length l) = a).
      { unfold a, lookup_first. clear - Et Hkey. subst t0. destruct kv; try reflexivity;
          destruct w2 as [|[z|z] [|[z'|z'] [|]]]; cbn [rflat] in Hkey; contradiction. }
      destruct (find_str_ok M kv l w2 (s_globals s) (s_mem s) G p rs ltac:(lia) Prs Hfit
                  (T_str Et) F0 ltac:(lia)) as [h1 [q1 [e1 [Fl E1]]]].
      assert (Teq : forall F bs l1 h c e st i x, (G <= F)%nat -> nth_error l i = Some x ->
        seq (step M (exec F M)) (keq YS (np + 3)) (St (frm pre bs l1 h (row i) c e)) st =
        ONormal (St (frm pre bs l1 h (row i) c e)) (V32 (if key_is kv x then 1 else 0) :: st))
        by (rewrite <- Et; exact T_eqq).
      rewrite Ea in Fl, E1.
      destruct (tail_str_ok M kv l w2 (s_globals s) (s_mem s) G p rs ltac:(lia) Prs Hfit
                  Teq a F0 (Z.of_nat a) h1 q1 e1 Hal Fl ltac:(lia)) as [L' E2].
      fold pre in E1, E2. fold np in E1, E2. rewrite seq_app, E1, E2.
      cbn [call_out Datatypes.length Nat.eqb s_locals s_globals s_mem]. destruct s; reflexivity.
  Qed.
End Call.

(** Rows [a] to [a + c] of an array, by any reading of its rows (what they
    hold, and what memory holding them may be touched). *)
Lemma arr_part : forall (R : N -> gv -> Prop) sz lim p n l a c, 0 <= p -> (0 < sz)%N -> (a + c <= List.length l)%nat ->
  arr R sz lim (Z.to_N p) n l ->
  arr R sz lim (Z.to_N (p + Z.of_nat a * Z.of_N sz)) (Z.of_nat c) (firstn c (skipn a l)).
Proof.
  intros R sz lim p n l a c Hp Hsz Hac [[En Hn] [Hin Hel]]. unfold arr.
  assert (Hlen : List.length (firstn c (skipn a l)) = c) by (rewrite length_firstn, length_skipn; lia).
  rewrite Hlen, row_addr by lia. split; [split; [reflexivity | lia] |]. split.
  - unfold inb in *. nia.
  - apply elems_firstn, elems_skipn. exact Hel.
Qed.

Print Assumptions lookup_call.
Print Assumptions arr_part.
