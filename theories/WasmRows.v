(** * WasmRows: row comparison inline, on GirWasm's record layout

    An instance cannot call another instance (its index depends on the
    program), and a row comparison depends on the row's type, so it cannot
    be a library function either. [cmpb kstr ka kb kt ts] is the comparison
    of two records of flat fields [ts] (int, bool, string, unit) at the
    addresses in locals [ka] and [kb], written as one block that leaves
    [vals_cmp] of their values as an i64 -1, 0 or 1; string fields call
    [f_strcmp] (module function [kstr], the library's first function), and
    local [kt] (an i32) is scratch. Unrolled per field; the first field that
    differs leaves the block.

    Field [i] is where [GirWasm.flds] puts it: at the previous end rounded
    up to the field's alignment. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir WasmSub WasmPrims GirWasm WasmBridge.
From OC Require GirFacts.
Import ListNotations.

Local Open Scope Z_scope.

(** ** Replacing a local *)

Fixpoint upd (l : list val) (n : nat) (v : val) : list val :=
  match l, n with
  | [], _ => []
  | _ :: r, O => v :: r
  | x :: r, S n' => x :: upd r n' v
  end.

Lemma set_val_upd : forall l n v w, nth_error l n = Some w -> typeof w = typeof v ->
  set_val l n v = Some (upd l n v).
Proof.
  induction l as [|x l IH]; intros [|n] v w H T; cbn in H |- *; try discriminate.
  - injection H as ->. rewrite T. destruct (typeof v); reflexivity.
  - rewrite (IH n v w H T). reflexivity.
Qed.

Lemma nth_upd_ne : forall l n k v, k <> n -> nth_error (upd l n v) k = nth_error l k.
Proof.
  induction l as [|x l IH]; intros [|n] [|k] v H; cbn; try reflexivity; try lia.
  apply IH. lia.
Qed.

Lemma nth_upd_eq : forall l n v w, nth_error l n = Some w -> nth_error (upd l n v) n = Some v.
Proof.
  induction l as [|x l IH]; intros [|n] v w H; cbn in H |- *; try discriminate; [reflexivity |].
  eapply IH. exact H.
Qed.

Lemma upd_upd : forall l n v w, upd (upd l n v) n w = upd l n w.
Proof. induction l as [|x l IH]; intros [|n] v w; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma upd_same : forall l n v, nth_error l n = Some v -> upd l n v = l.
Proof.
  induction l as [|x l IH]; intros [|n] v H; cbn in H |- *; try discriminate.
  - injection H as ->. reflexivity.
  - rewrite (IH n v H). reflexivity.
Qed.

(** ** The code *)

Definition flat_col (t : gty) : bool := match t with YI | YB | YS | YU => true | _ => false end.

Definition ccol (kstr ka kb kt : nat) (t : gty) (o : N) : list instr :=
  match t with
  | YI =>
      [ILocalGet ka; ILoad I64 None o; ILocalGet kb; ILoad I64 None o; IRel I64 RLtS;
       IIf None [IConst I64 (-1); IBr 1] [];
       ILocalGet ka; ILoad I64 None o; ILocalGet kb; ILoad I64 None o; IRel I64 RGtS;
       IIf None [IConst I64 1; IBr 1] []]
  | YB =>
      [ILocalGet ka; ILoad I32 None o; ILocalGet kb; ILoad I32 None o; IRel I32 RLtU;
       IIf None [IConst I64 (-1); IBr 1] [];
       ILocalGet ka; ILoad I32 None o; ILocalGet kb; ILoad I32 None o; IRel I32 RGtU;
       IIf None [IConst I64 1; IBr 1] []]
  | YS =>
      [ILocalGet ka; ILoad I32 None o; ILocalGet ka; ILoad I32 None (o + 4);
       ILocalGet kb; ILoad I32 None o; ILocalGet kb; ILoad I32 None (o + 4);
       ICall kstr; ILocalTee kt; IIf None [ILocalGet kt; IExtendS; IBr 1] []]
  | _ => []
  end.

Fixpoint ccols (kstr ka kb kt : nat) (ts : list gty) (off : N) : list instr :=
  match ts with
  | [] => []
  | t :: ts' => ccol kstr ka kb kt t (up (galign t) off) ++ ccols kstr ka kb kt ts' (up (galign t) off + msize t)
  end.

(** The comparison block: pushes [vals_cmp] of the two records as an i64. *)
Definition cmpb (kstr ka kb kt : nat) (ts : list gty) : instr :=
  IBlock (Some I64) (ccols kstr ka kb kt ts 0 ++ [IConst I64 0]).

(** ** Its meaning *)

Lemma Nof8 : N.of_nat 8 = 8%N. Proof. reflexivity. Qed.
Lemma Nof4 : N.of_nat 4 = 4%N. Proof. reflexivity. Qed.

Lemma ld_nonneg : forall f a k, 0 <= GirWasm.ld f a k.
Proof. intros f a k. unfold GirWasm.ld. pose proof (le_Z_bound (read_bytes f a k)). lia. Qed.

Lemma wrap_ld4' : forall f a, wrap I32 (GirWasm.ld f a 4) = GirWasm.ld f a 4.
Proof. intros f a. apply wrap_le4. Qed.

Lemma in_range_63 : forall z, in_range z = true -> - 2 ^ 63 <= z < 2 ^ 63.
Proof.
  intros z Rz. unfold in_range, int_min, int_max in Rz. apply andb_true_iff in Rz as [R1 R2].
  apply Z.leb_le in R1, R2. lia.
Qed.

Lemma inb_bounds : forall m lim a k, (lim <= mem_size m)%N -> inb lim a k -> in_bounds m a k = true.
Proof. intros m lim a k H1 H2. unfold inb, in_bounds in *. apply N.leb_le. lia. Qed.

Lemma rmem_dec : forall m lim t a x, flat_col t = true -> rmem m lim t a x -> exists u, dec x = Some u.
Proof.
  intros m lim t a x Ht H. destruct t; try discriminate; destruct x; try contradiction; eexists; reflexivity.
Qed.

Lemma flds_decs : forall m lim ts b off x, forallb flat_col ts = true -> flds (rmem m lim) ts b off x ->
  exists u, decs x = Some u.
Proof.
  intros m lim ts. induction ts as [|t ts IH]; intros b off x Hts H; destruct x as [|x0 x]; try contradiction.
  - exists []. reflexivity.
  - cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts]. destruct H as [H0 H].
    destruct (rmem_dec _ _ _ _ _ Ht H0) as [u0 D0]. destruct (IH _ _ _ Hts H) as [u D].
    exists (u0 :: u). unfold decs in *. cbn [map all_some]. rewrite D0, D. reflexivity.
Qed.

Section Cmp.
  Variables (M : wmodule) (kstr ka kb kt : nat) (F : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hat : ka <> kt.
  Hypothesis Hbt : kb <> kt.
  Variables (pa pb : Z) (m : mem) (gs : list val) (lim : N).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.
  Hypothesis Hlim : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Hypothesis HF : (N.to_nat lim < F)%nat.

  Let mb := mem_bytes m.

  (** What a field's code gives from locals [L]. *)
  Definition cout (L : list val) (c : comparison) (o : outcome) : Prop :=
    match c with
    | Eq => exists x, o = ONormal (mk_state (upd L kt (V32 x)) gs m) []
    | _ => exists x, o = OBranch 0 (mk_state (upd L kt (V32 x)) gs m) [V64 (wrap I64 (cmp_int c))]
    end.

  Definition lok (L : list val) : Prop :=
    nth_error L ka = Some (V32 pa) /\ nth_error L kb = Some (V32 pb) /\ exists x0, nth_error L kt = Some (V32 x0).

  Lemma lok_upd : forall L x, lok L -> lok (upd L kt (V32 x)).
  Proof.
    intros L x [A [B [x0 C]]]. split; [| split].
    - rewrite nth_upd_ne by exact Hat. exact A.
    - rewrite nth_upd_ne by exact Hbt. exact B.
    - exists x. eapply nth_upd_eq. exact C.
  Qed.

  Lemma cout_same : forall L c o, lok L ->
    match c with
    | Eq => o = ONormal (mk_state L gs m) []
    | _ => o = OBranch 0 (mk_state L gs m) [V64 (wrap I64 (cmp_int c))]
    end -> cout L c o.
  Proof.
    intros L c o [_ [_ [x0 C]]] H. rewrite <- (upd_same L kt (V32 x0) C) in H.
    destruct c; exists x0; exact H.
  Qed.

  Ltac gc := repeat (progress (
    cbn [seq step exec_basic nth_error as_t eval_rel bool_val set_val typeof vt_eqb
         block_out bt_arity exec_load access_width option_map fst snd with_locals
         mkval s_locals s_mem s_globals List.app Z.eqb Z.ltb Z.compare Pos.compare Pos.compare_cont
         Nat.eqb Nat.leb Datatypes.length firstn];
    rewrite ?Nof8, ?Nof4, ?wrap_wrap, ?wrap1, ?wrap0, ?wrap_le4;
    repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
    repeat match goal with H : nth_error _ _ = Some _ |- _ => rewrite H end;
    repeat match goal with H : le_Z _ = _ |- _ => rewrite H end;
    repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

  Lemma ccol_spec : forall t o L x y, lok L -> flat_col t = true ->
    rmem mb lim t (Z.to_N pa + o) x -> rmem mb lim t (Z.to_N pb + o) y ->
    exists u w, dec x = Some u /\ dec y = Some w /\
      cout L (value_cmp u w) (seq (step M (exec (S F) M)) (ccol kstr ka kb kt t o) (mk_state L gs m) []).
  Proof.
    intros t o L x y HL Ht Hx Hy. pose proof HL as [A [B [x0 C]]].
    assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
    assert (Wb : wrap I32 pb = pb) by (apply wrap_small; lia).
    destruct t; try discriminate; destruct x; try contradiction; destruct y; try contradiction.
    - (* unit *)
      exists VUnit, VUnit. split; [reflexivity | split; [reflexivity |]].
      apply cout_same; [exact HL | reflexivity].
    - (* bool *)
      destruct Hx as [Bx Lx]. destruct Hy as [By Ly]. unfold mb, GirWasm.ld in Lx, Ly.
      apply (inb_bounds m) in Bx, By; try exact Hlim.
      exists (VBool b), (VBool b0). split; [reflexivity | split; [reflexivity |]].
      unfold ccol. gc.
      destruct b, b0; gc; first [apply cout_same; [exact HL | reflexivity] | cbn; eexists; reflexivity].
    - (* int *)
      destruct Hx as [Rx [Bx Lx]]. destruct Hy as [Ry [By Ly]]. unfold mb, GirWasm.ld in Lx, Ly.
      apply (inb_bounds m) in Bx, By; try exact Hlim.
      apply in_range_63 in Rx, Ry.
      exists (VInt n), (VInt n0). split; [reflexivity | split; [reflexivity |]].
      unfold ccol. gc. rewrite !signed_wrap64 by assumption. cbn [value_cmp].
      destruct (Z.ltb_spec n n0) as [Lt12|Ge12]; gc.
      + rewrite (proj2 (Z.compare_lt_iff _ _) Lt12). apply cout_same; [exact HL | reflexivity].
      + rewrite !signed_wrap64 by assumption.
        destruct (Z.ltb_spec n0 n) as [Lt21|Ge21]; gc.
        * rewrite (proj2 (Z.compare_gt_iff _ _) Lt21). apply cout_same; [exact HL | reflexivity].
        * replace (n ?= n0) with Eq by (symmetry; apply Z.compare_eq_iff; lia).
          apply cout_same; [exact HL | reflexivity].
    - (* string *)
      destruct Hx as [Bx [Sx Nx]]. destruct Hy as [By [Sy Ny]].
      assert (Ba1 : in_bounds m (Z.to_N pa + o) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      assert (Ba2 : in_bounds m (Z.to_N pa + (o + 4)) 4 = true).
      { unfold inb in Bx. unfold in_bounds. apply N.leb_le. lia. }
      assert (Bb1 : in_bounds m (Z.to_N pb + o) 4 = true).
      { unfold inb in By. unfold in_bounds. apply N.leb_le. lia. }
      assert (Bb2 : in_bounds m (Z.to_N pb + (o + 4)) 4 = true).
      { unfold inb in By. unfold in_bounds. apply N.leb_le. lia. }
      clear Bx By.
      pose proof (str_at_bytes m lim _ s Hlim H32 Sx) as Ex.
      pose proof (str_at_bytes m lim _ s0 Hlim H32 Sy) as Ey.
      unfold ldN in Ex, Ey. rewrite Z2N.id in Ex, Ey by apply ld_nonneg.
      assert (Lx : (String.length s < F)%nat).
      { destruct Sx as [I _]. unfold inb in I. lia. }
      rewrite <- N.add_assoc in Nx, Ny. unfold mb, GirWasm.ld in Nx, Ny, Ex, Ey.
      exists (VStr s), (VStr s0). split; [reflexivity | split; [reflexivity |]].
      set (pre := [ILocalGet ka; ILoad I32 None o; ILocalGet ka; ILoad I32 None (o + 4);
                   ILocalGet kb; ILoad I32 None o; ILocalGet kb; ILoad I32 None (o + 4)]).
      change (ccol kstr ka kb kt YS o) with (pre ++ [ICall kstr; ILocalTee kt; IIf None [ILocalGet kt; IExtendS; IBr 1] []]).
      rewrite seq_app.
      assert (Hpre : seq (step M (exec (S F) M)) pre (mk_state L gs m) [] =
        ONormal (mk_state L gs m) [V32 (Z.of_nat (String.length s0)); V32 (le_Z (read_bytes (mem_bytes m) (Z.to_N pb + o) 4));
                                   V32 (Z.of_nat (String.length s)); V32 (le_Z (read_bytes (mem_bytes m) (Z.to_N pa + o) 4))]).
      { unfold pre. gc. reflexivity. }
      rewrite Hpre. cbn [seq List.app].
      rewrite (strcmp_str M F kstr (mk_state L gs m) [] _ _ s s0 Hstr Ex Ey Lx).
      unfold cmp_val. cbn [step exec_basic s_locals].
      rewrite (set_val_upd L kt _ (V32 x0) C) by reflexivity.
      cbn [seq step exec_basic with_locals s_locals s_globals s_mem block_out bt_arity].
      rewrite wrap_wrap.
      rewrite (nth_upd_eq L kt _ (V32 x0) C).
      cbn [value_cmp]. destruct (str_cmp s s0); cbn; eexists; reflexivity.
  Qed.

  Lemma ccols_spec : forall ts off L x y, lok L -> forallb flat_col ts = true ->
    flds (rmem mb lim) ts (Z.to_N pa) off x -> flds (rmem mb lim) ts (Z.to_N pb) off y ->
    exists u w, decs x = Some u /\ decs y = Some w /\
      cout L (vals_cmp u w) (seq (step M (exec (S F) M)) (ccols kstr ka kb kt ts off) (mk_state L gs m) []).
  Proof.
    induction ts as [|t ts IH]; intros off L x y HL Hts Hx Hy.
    - destruct x; [| contradiction]. destruct y; [| contradiction].
      exists [], []. split; [reflexivity | split; [reflexivity |]].
      apply cout_same; [exact HL | reflexivity].
    - destruct x as [|x0 x]; [contradiction |]. destruct y as [|y0 y]; [contradiction |].
      destruct Hx as [Hx0 Hx]. destruct Hy as [Hy0 Hy].
      cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts].
      destruct (ccol_spec t _ L x0 y0 HL Ht Hx0 Hy0) as [u0 [w0 [Du [Dw C]]]].
      cbn [ccols]. rewrite seq_app.
      destruct (value_cmp u0 w0) eqn:Ec; cbn [cout] in C; destruct C as [z E]; rewrite E.
      + destruct (IH _ _ x y (lok_upd L z HL) Hts Hx Hy) as [u [w [Du' [Dw' C']]]].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec.
        destruct (vals_cmp u w); cbn [cout] in C' |- *; destruct C' as [z' E']; rewrite E', upd_upd;
          eexists; reflexivity.
      + destruct (flds_decs _ _ _ _ _ _ Hts Hx) as [u Du']. destruct (flds_decs _ _ _ _ _ _ Hts Hy) as [w Dw'].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec. cbn [cout seq]. eexists. reflexivity.
      + destruct (flds_decs _ _ _ _ _ _ Hts Hx) as [u Du']. destruct (flds_decs _ _ _ _ _ _ Hts Hy) as [w Dw'].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec. cbn [cout seq]. eexists. reflexivity.
  Qed.

  (** The block. *)
  Theorem cmpb_spec : forall ts L x y st, lok L -> forallb flat_col ts = true ->
    flds (rmem mb lim) ts (Z.to_N pa) 0 x -> flds (rmem mb lim) ts (Z.to_N pb) 0 y ->
    exists u w z, decs x = Some u /\ decs y = Some w /\
      step M (exec (S F) M) (cmpb kstr ka kb kt ts) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (vals_cmp u w))) :: st).
  Proof.
    intros ts L x y st HL Hts Hx Hy.
    destruct (ccols_spec ts 0 L x y HL Hts Hx Hy) as [u [w [Du [Dw C]]]].
    exists u, w. unfold cmpb. cbn [step]. rewrite seq_app.
    destruct (vals_cmp u w); cbn [cout] in C; destruct C as [z E]; rewrite E; exists z;
      (split; [exact Du | split; [exact Dw |]]); reflexivity.
  Qed.
End Cmp.

Lemma rflat_YT : forall m lim ts ws v, rflat m lim (YT ts) ws v ->
  exists p l, ws = [V32 p] /\ v = GT l /\ 0 <= p < 2 ^ 32 /\ flds (rmem m lim) ts (Z.to_N p) 0 l.
Proof.
  intros m lim ts ws v H. destruct ws as [|[p|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [P Fl]. exists p, l. auto.
Qed.

Lemma vals_cmp_refl' : forall a, vals_cmp a a = Eq.
Proof. intros a. rewrite vals_cmp_enc. apply value_cmp_refl. Qed.

Lemma vals_eqb_cmp : forall a b, vals_eqb a b = match vals_cmp a b with Eq => true | _ => false end.
Proof.
  intros a b. unfold vals_eqb. destruct (list_eq_dec value_eq_dec a b) as [->|NE].
  - rewrite vals_cmp_refl'. reflexivity.
  - destruct (vals_cmp a b) eqn:E; try reflexivity. exfalso. apply NE. apply GirFacts.vals_cmp_eq. exact E.
Qed.

Lemma cmp_int_range : forall c, in_range (cmp_int c) = true.
Proof. intros []; reflexivity. Qed.
