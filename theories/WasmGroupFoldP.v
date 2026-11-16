(** * WasmGroupFoldP: [PGroupFold] of the integer sum over pairs
    [((k), (a, b))], the proved instance's code and its scan

    The function ([f_gfold_p]) takes the pairs' list. It runs
    [WasmSortV.f_sortv]'s body inline ([WasmGroupFoldPSort]: the vector
    of [sort_dedup pair_cmp] of the pairs, rows of 24 bytes: key, a, b),
    then [gf_code]: no rows, the empty list; else one allocation of 40
    bytes per row for the cells, and a scan from the last row down
    ([gloop]) holding the current key (local 9), its sum so far (local
    10) and whether every step stayed in range (local 14); where the key
    changes, the current key's cell is written ([gemit]: the
    [WasmTabFoldPEmit] cell layout, each cell heading the list built so
    far) and a new group starts ([gstart]); every row adds its [b]
    ([gadd]: the sum, then the range check of [WasmTabFoldPScan]). After
    the first row, the last cell. The result is [WasmGroupFoldPV.gfinal].

    Locals: [WasmSortV.SL]'s sixteen (the sort's), reused: 1 the row,
    3 the count, 4 the rows' address, 5 the list, 9 the key, 10 the sum,
    13 the next cell, 14 the flag. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot.
From OC Require Import WasmTabFold WasmTabFoldDense WasmTabFoldPV WasmTabFoldP WasmTabFoldPCheck WasmTabFoldPScan WasmTabFoldPEmit.
From OC Require Import WasmSortV WasmGroupFoldPV.
From OC Require GirWasmAlloc WasmGroupFoldPSort WasmMerge.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The code *)

Definition z0 (z : Z) : Z := if in_range z then z else 0.
Definition okz (z : Z) : Z := if in_range z then 1 else 0.

Definition gstart (z : Z) : list instr :=
  [ILocalGet 1; ILoad I64 None 0; ILocalSet 9; IConst I64 (z0 z); ILocalSet 10; IConst I32 (okz z); ILocalSet 14].

Definition gadd : list instr :=
  [ILocalGet 10; ILocalGet 1; ILoad I64 None 16; IBin I64 BAdd; ILocalTee 10;
   IConst I64 (2 ^ 62); IBin I64 BAdd; IConst I64 63; IBin I64 BShrU; IEqz I64;
   ILocalGet 14; IBin I32 BAnd; ILocalSet 14].

Definition gemit : list instr :=
  [ILocalGet 13; ILocalGet 14; IEqz I32; IStore I32 None 24;
   ILocalGet 13; ILocalGet 10; IStore I64 None 32;
   ILocalGet 13; ILocalGet 5; IStore I32 None 0;
   ILocalGet 13; ILocalGet 9; IStore I64 None 8;
   ILocalGet 13; ILocalGet 13; IConst I32 24; IBin I32 BAdd; IStore I32 None 16;
   ILocalGet 13; ILocalSet 5;
   ILocalGet 13; IConst I32 40; IBin I32 BAdd; ILocalSet 13].

Definition gloop (z : Z) : list instr :=
  [ILocalGet 1; ILocalGet 4; IRel I32 RLeU; IBrIf 1;
   ILocalGet 1; IConst I32 24; IBin I32 BSub; ILocalSet 1;
   ILocalGet 1; ILoad I64 None 0; ILocalGet 9; IRel I64 RNe;
   IIf None (gemit ++ gstart z) []] ++ gadd ++ [IBr 0].

(** After the sort (the count above the rows' address on the stack). *)
Definition gf_pre : list instr :=
  [ILocalSet 3; ILocalSet 4;
   ILocalGet 3; IEqz I32; IIf None [IConst I32 0; IReturn] [];
   ILocalGet 3; IExtendU; IConst I64 40; IBin I64 BMul; ILocalTee 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU;
   IIf None [IUnreachable] [];
   ILocalGet 10; IWrap; ICall 0; ILocalSet 13;
   IConst I32 0; ILocalSet 5;
   ILocalGet 4; ILocalGet 3; IConst I32 24; IBin I32 BMul; IBin I32 BAdd; IConst I32 24; IBin I32 BSub; ILocalSet 1].

Definition gf_code (z : Z) : list instr :=
  gf_pre ++ gstart z ++ gadd ++ [IBlock None [ILoop None (gloop z)]] ++ gemit ++ [ILocalGet 5].

Definition gf_locals : list vt := [I32; I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32].

Definition f_gfold_p (z : Z) : func :=
  mk_func [I32] [I32] gf_locals (sort_body 24 WasmGroupFoldPSort.gcmpi ++ gf_code z).

(** ** Running straight-line code over [SL] *)

Ltac gf_red := unfold SL; tf_red.
Ltac gf_fin := unfold with_locals, with_mem, with_globals; cbn [s_locals s_globals s_mem]; unfold SL;
  repeat (first [reflexivity | lia | f_equal]).

Definition ob (o : option Z) : Z := match o with Some _ => 1 | None => 0 end.
Definition accok (o : option Z) (v : Z) : Prop := match o with Some a => v = wrap I64 a /\ in_range a = true | None => True end.

Lemma accok_init : forall z, accok (zinit z) (wrap I64 (z0 z)) /\ okz z = ob (zinit z).
Proof. intros z. unfold accok, zinit, z0, okz, ob. destruct (in_range z) eqn:E; auto. Qed.

Lemma land_b : forall (c : bool) v, 0 <= v <= 1 -> Z.land (if c then 1 else 0) v = if c then v else 0.
Proof. intros [] v H; [| apply Z.land_0_l]. destruct (Z.eq_dec v 0) as [->|]; [reflexivity |]. replace v with 1 by lia. reflexivity. Qed.

Section Line.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (g : list val).

  Lemma gadd_run : forall m pa cur pb n X d ea eb kt vk vacc Y eX sg u o bv,
    0 <= cur -> cur + 24 < 2 ^ 32 -> cur + 24 <= Z.of_N (mem_size m) ->
    ld (mem_bytes m) (Z.to_N cur + 16) 8 = wrap I64 bv -> in_range bv = true -> accok o vacc ->
    exists vacc', seq (step M run) gadd (mk_state (SL pa cur pb n X d ea eb kt vk vacc Y eX sg (ob o) u) g m) [] =
      ONormal (mk_state (SL pa cur pb n X d ea eb kt vk vacc' Y eX sg (ob (addb o bv)) u) g m) [] /\
      accok (addb o bv) vacc'.
  Proof.
    intros m pa cur pb n X d ea eb kt vk vacc Y eX sg u o bv Hc H32 Hb Lb Rb Ha.
    pose proof (in_range_b _ Rb).
    destruct o as [a|]; cbn [ob addb accok] in *.
    - destruct Ha as [-> Ra]. pose proof (in_range_b _ Ra).
      unfold gadd. gf_red.
      destruct (in_range (a + bv)) eqn:E; tf_red.
      + eexists. split; [gf_fin | split; [reflexivity | exact E]].
      + eexists. split; [gf_fin | exact I].
    - unfold gadd. gf_red. rewrite Z.land_0_r. eexists. split; [| exact I]. gf_fin.
  Qed.

  Lemma gstart_run : forall z m pa cur pb n X d ea eb kt vk vacc Y eX sg vok u K,
    0 <= cur -> cur + 24 < 2 ^ 32 -> cur + 24 <= Z.of_N (mem_size m) ->
    ld (mem_bytes m) (Z.to_N cur + 0) 8 = wrap I64 K ->
    seq (step M run) (gstart z) (mk_state (SL pa cur pb n X d ea eb kt vk vacc Y eX sg vok u) g m) [] =
      ONormal (mk_state (SL pa cur pb n X d ea eb kt (wrap I64 K) (wrap I64 (z0 z)) Y eX sg (okz z) u) g m) [].
  Proof.
    intros z m pa cur pb n X d ea eb kt vk vacc Y eX sg vok u K Hc H32 Hb Lk.
    unfold gstart, z0, okz. destruct (in_range z); gf_red; gf_fin.
  Qed.

  Variables (a b : N).

  Lemma gemit_run : forall m pa cur pb n X outp ea eb kt Y eX mm u K o vacc out,
    cellsok a b (mem_bytes m) (Z.to_N mm) outp out -> 0 < mm -> mm + 40 < 2 ^ 32 -> mm + 40 <= Z.of_N (mem_size m) ->
    (b <= Z.to_N mm)%N -> in_range K = true -> accok o vacc ->
    exists m', seq (step M run) gemit (mk_state (SL pa cur pb n X outp ea eb kt (wrap I64 K) vacc Y eX mm (ob o) u) g m) [] =
      ONormal (mk_state (SL pa cur pb n X mm ea eb kt (wrap I64 K) vacc Y eX (mm + 40) (ob o) u) g m') [] /\
      mem_pages m' = mem_pages m /\ (forall x, (x < Z.to_N mm)%N -> mem_bytes m' x = mem_bytes m x) /\
      cellsok a b (mem_bytes m') (Z.to_N (mm + 40)) mm (gcell K o :: out).
  Proof.
    intros m pa cur pb n X outp ea eb kt Y eX mm u K o vacc out Cs Hm0 Hm32 Hms Hb RK Ha.
    pose proof (in_range_b _ RK).
    pose proof Cs as [Co0 Cs'].
    destruct o as [v|]; cbn [ob accok] in *.
    - destruct Ha as [-> Rv]. pose proof (in_range_b _ Rv).
      unfold gemit. gf_red.
      eexists. split; [gf_fin |].
      split; [reflexivity |]. split.
      { intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity. }
      apply (cell_cons 0 [] 0 mm 0 m a b ltac:(lia) Hb (mem_bytes m) _ mm outp out K (Some v)); try lia.
      * exact Cs.
      * intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
      * cbn [mem_bytes]. tf_ld. first [reflexivity | apply wrap32_id; lia].
      * cbn [mem_bytes]. tf_ld. reflexivity.
      * cbn [mem_bytes]. tf_ld. reflexivity.
      * cbn [mem_bytes]. tf_ld. split; [reflexivity |]. split; [reflexivity | exact Rv].
      * exact RK.
    - unfold gemit. gf_red.
      eexists. split; [gf_fin |].
      split; [reflexivity |]. split.
      { intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity. }
      apply (cell_cons 0 [] 0 mm 0 m a b ltac:(lia) Hb (mem_bytes m) _ mm outp out K None); try lia.
      * exact Cs.
      * intros x Hx. cbn [mem_bytes]. rewrite !write_out_le by lia. reflexivity.
      * cbn [mem_bytes]. tf_ld. first [reflexivity | apply wrap32_id; lia].
      * cbn [mem_bytes]. tf_ld. reflexivity.
      * cbn [mem_bytes]. tf_ld. reflexivity.
      * cbn [mem_bytes]. tf_ld. reflexivity.
      * exact RK.
  Qed.
End Line.

(** ** The loop's head: the row's key against the current one *)

Definition gpre : list instr :=
  [ILocalGet 1; ILocalGet 4; IRel I32 RLeU; IBrIf 1;
   ILocalGet 1; IConst I32 24; IBin I32 BSub; ILocalSet 1;
   ILocalGet 1; ILoad I64 None 0; ILocalGet 9; IRel I64 RNe].

Lemma gloop_eq : forall z, gloop z = gpre ++ IIf None (gemit ++ gstart z) [] :: gadd ++ [IBr 0].
Proof. reflexivity. Qed.

Section Head.
  Variables (M : wmodule) (run : list instr -> state -> list val -> outcome) (g : list val).

  Lemma gpre_run : forall m pa cur pb n X d ea eb kt K vacc Y eX sg vok u k,
    0 <= X -> X + 24 <= cur -> cur < 2 ^ 32 -> cur <= Z.of_N (mem_size m) ->
    ld (mem_bytes m) (Z.to_N (cur - 24) + 0) 8 = wrap I64 k -> in_range k = true -> in_range K = true ->
    seq (step M run) gpre (mk_state (SL pa cur pb n X d ea eb kt (wrap I64 K) vacc Y eX sg vok u) g m) [] =
      ONormal (mk_state (SL pa (cur - 24) pb n X d ea eb kt (wrap I64 K) vacc Y eX sg vok u) g m)
        [V32 (if k =? K then 0 else 1)].
  Proof.
    intros m pa cur pb n X d ea eb kt K vacc Y eX sg vok u k HX Hc H32 Hm Lk Rk RK.
    unfold gpre. gf_red. destruct (k =? K); cbn [negb]; gf_fin.
  Qed.

  Lemma gpre_exit : forall m pa pb n X d ea eb kt vk vacc Y eX sg vok u,
    0 <= X < 2 ^ 32 ->
    seq (step M run) gpre (mk_state (SL pa X pb n X d ea eb kt vk vacc Y eX sg vok u) g m) [] =
      OBranch 1 (mk_state (SL pa X pb n X d ea eb kt vk vacc Y eX sg vok u) g m) [].
  Proof.
    intros m pa pb n X d ea eb kt vk vacc Y eX sg vok u HX. unfold gpre. gf_red. reflexivity.
  Qed.
End Head.

(** ** The sorted rows *)

Lemma rmem_pg : forall m lim p x, rmem m lim WasmGroupFoldPSort.gpair_ty p x ->
  exists r, x = pg r /\ rok r /\ forall j, (j < 3)%nat ->
    ld m (p + N.of_nat (8 * j)) 8 = wrap I64 (fld r j) /\ inb lim (p + N.of_nat (8 * j)) 8.
Proof.
  intros m lim p x H. unfold WasmGroupFoldPSort.gpair_ty in H.
  destruct x as [| | | | l | | | | | |]; cbn [rmem] in H; try contradiction.
  destruct l as [|x0 [|x1 [|x2 l]]]; cbn [flds] in H; try tauto.
  destruct H as [H0 [H1 _]].
  destruct x0 as [| | | | l0 | | | | | |]; cbn [rmem] in H0; try contradiction.
  destruct x1 as [| | | | l1 | | | | | |]; cbn [rmem] in H1; try contradiction.
  destruct l0 as [|k [|]]; cbn [flds] in H0; try tauto.
  destruct l1 as [|u [|w [|]]]; cbn [flds] in H1; try tauto.
  destruct H0 as [H0 _]. destruct H1 as [H1 [H2 _]].
  destruct k as [| | n0 | | | | | | | |]; cbn [rmem] in H0; try contradiction.
  destruct u as [| | n1 | | | | | | | |]; cbn [rmem] in H1; try contradiction.
  destruct w as [| | n2 | | | | | | | |]; cbn [rmem] in H2; try contradiction.
  exists (n0, n1, n2). unfold pg, rok, f0, f1, f2. cbn [fst snd]. split; [reflexivity |].
  destruct H0 as [R0 [I0 L0]]. destruct H1 as [R1 [I1 L1]]. destruct H2 as [R2 [I2 L2]].
  split; [repeat split; assumption |].
  change (GirWasm.up (galign (YT [YI])) 0) with 0%N in *.
  change (GirWasm.up (galign YI) 0) with 0%N in *.
  change (GirWasm.up (galign (YT [YI; YI])) (0 + msize (YT [YI]))) with 8%N in *.
  change (GirWasm.up (galign YI) (0 + msize YI)) with 8%N in *.
  intros [|[|[|j]]] Hj; cbn [fld f0 f1 f2 fst snd]; try lia.
  - replace (p + N.of_nat (8 * 0))%N with (p + 0 + 0)%N by lia. exact (conj L0 I0).
  - replace (p + N.of_nat (8 * 1))%N with (p + 8 + 0)%N by lia. exact (conj L1 I1).
  - replace (p + N.of_nat (8 * 2))%N with (p + 8 + 8)%N by lia. exact (conj L2 I2).
Qed.

Lemma elems_pg : forall m lim l p, elems (rmem m lim WasmGroupFoldPSort.gpair_ty) 24 p l ->
  exists R, l = map pg R /\ Forall rok R /\ rows_at m (Z.of_N p) R.
Proof.
  intros m lim. induction l as [|x l IH]; intros p H.
  - exists []. split; [reflexivity |]. split; [constructor |]. intros i r E. destruct i; discriminate.
  - destruct H as [Hx Hl]. destruct (rmem_pg m lim p x Hx) as [r [-> [Rr Lr]]].
    destruct (IH (p + 24)%N Hl) as [R [-> [Ok Ra]]].
    exists (r :: R). split; [reflexivity |]. split; [constructor; assumption |].
    intros [|i] r1 E j Hj; cbn [nth_error] in E.
    + injection E as <-. rewrite <- (proj1 (Lr j Hj)). f_equal. lia.
    + rewrite <- (Ra i r1 E j Hj). f_equal. lia.
Qed.

Lemma cells_is_pg : forall m lim p l, cells (rmem m lim WasmGroupFoldPSort.gpair_ty) m lim p l -> Forall is_pg l.
Proof.
  intros m lim p l H. apply (WasmSortCall.cells_P WasmGroupFoldPSort.gpair_ty is_pg) with (m := m) (lim := lim) (p := p); [| exact H].
  intros m1 lim1 a1 v Hv. destruct (rmem_pg _ _ _ _ Hv) as [r [-> _]]. exists r. reflexivity.
Qed.

(** ** The scan *)

Section Scan.
  Variables (M : wmodule) (z : Z) (T : list r3) (X base : Z) (g : list val) (m0 : mem) (a b : N).
  Hypothesis HR : rows_at (mem_bytes m0) X T.
  Hypothesis Hok : Forall rok T.
  Hypothesis HX : 0 <= X.
  Hypothesis HXb : X + 24 * Z.of_nat (length T) <= base.
  Hypothesis Hb0 : 0 < base.
  Hypothesis Hb32 : base + 40 * Z.of_nat (length T) < 2 ^ 32.
  Hypothesis Hbs : base + 40 * Z.of_nat (length T) <= Z.of_N (mem_size m0).
  Hypothesis Hb : (b <= Z.to_N base)%N.

  Definition gst (i : nat) : Z * option Z * list gv :=
    match nth_error T i with Some r => gscan z r (skipn (S i) T) | None => (0, None, []) end.

  Definition ginv (mi : mem) (i : nat) (vk vacc vok outp mm : Z) : Prop :=
    exists K o out, gst i = (K, o, out) /\ vk = wrap I64 K /\ in_range K = true /\ vok = ob o /\ accok o vacc /\
      mm = base + 40 * Z.of_nat (length out) /\ (length out + i < length T)%nat /\
      mem_pages mi = mem_pages m0 /\ (forall x, (x < Z.to_N base)%N -> mem_bytes mi x = mem_bytes m0 x) /\
      cellsok a b (mem_bytes mi) (Z.to_N mm) outp out.

  Lemma rows_frame : forall mi, (forall x, (x < Z.to_N base)%N -> mem_bytes mi x = mem_bytes m0 x) -> rows_at (mem_bytes mi) X T.
  Proof.
    intros mi Sb i r E j Hj. rewrite <- (HR i r E j Hj). apply ld_ext. intros x Hx. apply Sb.
    pose proof (nth_lt T i r E). lia.
  Qed.

  Lemma rok_nth : forall i r, nth_error T i = Some r -> rok r.
  Proof. intros i r E. exact (proj1 (Forall_forall _ _) Hok r (nth_error_In T i E)). Qed.

  Lemma rok_ranges : forall r, rok r -> in_range (f0 r) = true /\ in_range (f2 r) = true.
  Proof. intros r [R0 [_ R2]]. auto. Qed.

  Lemma giter : forall run i pa pb n ea eb kt Y eX u vk vacc vok outp mm mi,
    (S i < length T)%nat -> ginv mi (S i) vk vacc vok outp mm ->
    exists vk1 vacc1 vok1 outp1 mm1 mi1,
      seq (step M run) (gloop z) (mk_state (SL pa (X + 24 * Z.of_nat (S i)) pb n X outp ea eb kt vk vacc Y eX mm vok u) g mi) [] =
      OBranch 0 (mk_state (SL pa (X + 24 * Z.of_nat i) pb n X outp1 ea eb kt vk1 vacc1 Y eX mm1 vok1 u) g mi1) [] /\
      ginv mi1 i vk1 vacc1 vok1 outp1 mm1.
  Proof.
    intros run i pa pb n ea eb kt Y eX u vk vacc vok outp mm mi Hi Inv.
    destruct Inv as [K [o [out [Eg [Evk [RK [Evok [Ha [Emm [Hlen [Pg [Sb Cs]]]]]]]]]]]].
    subst vk vok mm.
    destruct (nth_error T i) as [r|] eqn:Er; [| exfalso; apply nth_error_None in Er; lia].
    destruct (nth_error T (S i)) as [r1|] eqn:Er1; [| exfalso; apply nth_error_None in Er1; lia].
    assert (Gi : gst i = if f0 r =? K then (K, addb o (f2 r), out) else (f0 r, addb (zinit z) (f2 r), gcell K o :: out)).
    { unfold gst in *. rewrite Er. rewrite Er1 in Eg. rewrite (skipn_nth_cons T (S i) r1 Er1). cbn [gscan]. rewrite Eg. reflexivity. }
    destruct (rok_ranges r (rok_nth i r Er)) as [Rk Rb].
    pose proof (in_range_b _ Rk). pose proof (in_range_b _ Rb). pose proof (in_range_b _ RK).
    pose proof (nth_lt T i r Er) as Hil.
    assert (Hsz : (mem_size mi = mem_size m0)%N) by (unfold mem_size; rewrite Pg; reflexivity).
    pose proof (rows_frame mi Sb) as HRi.
    assert (Lk : ld (mem_bytes mi) (Z.to_N (X + 24 * Z.of_nat (S i) - 24) + 0) 8 = wrap I64 (f0 r))
      by exact (row_ld _ X T i r 0 (X + 24 * Z.of_nat (S i) - 24) 0%N HRi Er ltac:(lia) HX ltac:(lia) eq_refl).
    assert (Lk0 : ld (mem_bytes mi) (Z.to_N (X + 24 * Z.of_nat i) + 0) 8 = wrap I64 (f0 r))
      by exact (row_ld _ X T i r 0 (X + 24 * Z.of_nat i) 0%N HRi Er ltac:(lia) HX ltac:(lia) eq_refl).
    assert (Lb : ld (mem_bytes mi) (Z.to_N (X + 24 * Z.of_nat i) + 16) 8 = wrap I64 (f2 r))
      by exact (row_ld _ X T i r 2 (X + 24 * Z.of_nat i) 16%N HRi Er ltac:(lia) HX ltac:(lia) eq_refl).
    rewrite gloop_eq, seq_app.
    rewrite (gpre_run M run g mi pa (X + 24 * Z.of_nat (S i)) pb n X outp ea eb kt K vacc Y eX
               (base + 40 * Z.of_nat (length out)) (ob o) u (f0 r) HX ltac:(lia) ltac:(lia) ltac:(lia) Lk Rk RK).
    replace (X + 24 * Z.of_nat (S i) - 24) with (X + 24 * Z.of_nat i) by lia.
    cbn [seq step].
    destruct (Z.eqb_spec (f0 r) K) as [E | Ne].
    - (* the same key: one more value *)
      change (wrap I32 0 =? 0) with true. cbv iota.
      cbn [seq block_out bt_arity Datatypes.length Nat.eqb List.app]. rewrite seq_app.
      destruct (gadd_run M run g mi pa (X + 24 * Z.of_nat i) pb n X outp ea eb kt (wrap I64 K) vacc Y eX
                  (base + 40 * Z.of_nat (length out)) u o (f2 r) ltac:(lia) ltac:(lia) ltac:(lia) Lb Rb Ha)
        as [vacc1 [E1 Ha1]].
      rewrite E1. cbn [seq step exec_basic].
      do 6 eexists. split; [reflexivity |].
      exists K, (addb o (f2 r)), out. split; [rewrite Gi; try rewrite (proj2 (Z.eqb_eq _ _) E); reflexivity |].
      split; [reflexivity |]. split; [exact RK |]. split; [reflexivity |]. split; [exact Ha1 |].
      split; [reflexivity |]. split; [lia |]. split; [exact Pg |]. split; [exact Sb | exact Cs].
    - (* a new key: the current one's cell, then the new group *)
      change (wrap I32 1 =? 0) with false. cbv iota.
      cbn [seq block_out bt_arity Datatypes.length Nat.eqb List.app].
      rewrite seq_app.
      destruct (gemit_run M run g a b mi pa (X + 24 * Z.of_nat i) pb n X outp ea eb kt Y eX
                  (base + 40 * Z.of_nat (length out)) u K o vacc out Cs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RK Ha)
        as [m1 [E1 [Pg1 [Sb1 Cs1]]]].
      rewrite E1.
      assert (Lk1 : ld (mem_bytes m1) (Z.to_N (X + 24 * Z.of_nat i) + 0) 8 = wrap I64 (f0 r))
        by (rewrite <- Lk0; apply ld_ext; intros x Hx; apply Sb1; lia).
      assert (Lb1 : ld (mem_bytes m1) (Z.to_N (X + 24 * Z.of_nat i) + 16) 8 = wrap I64 (f2 r))
        by (rewrite <- Lb; apply ld_ext; intros x Hx; apply Sb1; lia).
      assert (Hsz1 : (mem_size m1 = mem_size m0)%N) by (unfold mem_size in *; rewrite Pg1; exact Hsz).
      rewrite (gstart_run M run g z m1 pa (X + 24 * Z.of_nat i) pb n X (base + 40 * Z.of_nat (length out)) ea eb kt
                 (wrap I64 K) vacc Y eX (base + 40 * Z.of_nat (length out) + 40) (ob o) u (f0 r) ltac:(lia) ltac:(lia) ltac:(lia) Lk1).
      cbn [block_out bt_arity Datatypes.length Nat.eqb List.app seq].
      destruct (accok_init z) as [Ai Eo].
      rewrite seq_app. rewrite Eo.
      destruct (gadd_run M run g m1 pa (X + 24 * Z.of_nat i) pb n X (base + 40 * Z.of_nat (length out)) ea eb kt
                  (wrap I64 (f0 r)) (wrap I64 (z0 z)) Y eX (base + 40 * Z.of_nat (length out) + 40) u (zinit z) (f2 r)
                  ltac:(lia) ltac:(lia) ltac:(lia) Lb1 Rb Ai)
        as [vacc1 [E2 Ha1]].
      rewrite E2. cbn [seq step exec_basic].
      do 6 eexists. split; [reflexivity |].
      exists (f0 r), (addb (zinit z) (f2 r)), (gcell K o :: out). split; [rewrite Gi; try rewrite (proj2 (Z.eqb_neq _ _) Ne); reflexivity |].
      cbn [length]. rewrite Nat2Z.inj_succ.
      split; [reflexivity |]. split; [exact Rk |]. split; [reflexivity |]. split; [exact Ha1 |].
      split; [lia |]. split; [lia |]. split; [congruence |].
      split; [intros x Hx; rewrite Sb1 by lia; apply Sb; exact Hx |].
      replace (base + 40 * Z.succ (Z.of_nat (length out))) with (base + 40 * Z.of_nat (length out) + 40) by lia.
      exact Cs1.
  Qed.

  Lemma gloop_run : forall i F pa pb n ea eb kt Y eX u vk vacc vok outp mm mi,
    (i < length T)%nat -> ginv mi i vk vacc vok outp mm -> (i < F)%nat ->
    exists vk1 vacc1 vok1 outp1 mm1 mf,
      step M (exec F M) (ILoop None (gloop z))
        (mk_state (SL pa (X + 24 * Z.of_nat i) pb n X outp ea eb kt vk vacc Y eX mm vok u) g mi) [] =
      OBranch 0 (mk_state (SL pa X pb n X outp1 ea eb kt vk1 vacc1 Y eX mm1 vok1 u) g mf) [] /\
      ginv mf 0 vk1 vacc1 vok1 outp1 mm1.
  Proof.
    induction i as [|i IH]; intros F pa pb n ea eb kt Y eX u vk vacc vok outp mm mi Hi Inv HF.
    - exists vk, vacc, vok, outp, mm, mi. split; [| exact Inv].
      replace (X + 24 * Z.of_nat 0) with X by lia.
      cbn [step]. rewrite gloop_eq, seq_app, gpre_exit by lia. reflexivity.
    - destruct (giter (exec F M) i pa pb n ea eb kt Y eX u vk vacc vok outp mm mi Hi Inv)
        as [vk1 [vacc1 [vok1 [outp1 [mm1 [mi1 [E1 Inv1]]]]]]].
      cbn [step]. rewrite E1. destruct F as [|F]; [lia |]. rewrite exec_S. cbn [seq].
      destruct (IH F pa pb n ea eb kt Y eX u vk1 vacc1 vok1 outp1 mm1 mi1 ltac:(lia) Inv1 ltac:(lia))
        as [vk2 [vacc2 [vok2 [outp2 [mm2 [mi2 [E2 Inv2]]]]]]].
      exists vk2, vacc2, vok2, outp2, mm2, mi2. rewrite E2. split; [reflexivity | exact Inv2].
  Qed.

  (** The last row: the first group. *)
  Lemma ginv_start : forall run pa cur pb n ea eb kt vk vacc Y eX vok u r,
    nth_error T (pred (length T)) = Some r -> cur = X + 24 * Z.of_nat (pred (length T)) ->
    exists vacc1, seq (step M run) (gstart z ++ gadd)
      (mk_state (SL pa cur pb n X 0 ea eb kt vk vacc Y eX base vok u) g m0) [] =
      ONormal (mk_state (SL pa cur pb n X 0 ea eb kt (wrap I64 (f0 r)) vacc1 Y eX base (ob (addb (zinit z) (f2 r))) u) g m0) [] /\
      ginv m0 (pred (length T)) (wrap I64 (f0 r)) vacc1 (ob (addb (zinit z) (f2 r))) 0 base.
  Proof.
    intros run pa cur pb n ea eb kt vk vacc Y eX vok u r Er Ec.
    pose proof (nth_lt T _ r Er) as Hl.
    destruct (rok_ranges r (rok_nth _ r Er)) as [Rk Rb].
    assert (Lk : ld (mem_bytes m0) (Z.to_N cur + 0) 8 = wrap I64 (f0 r))
      by exact (row_ld _ X T _ r 0 cur 0%N HR Er ltac:(lia) HX Ec eq_refl).
    assert (Lb : ld (mem_bytes m0) (Z.to_N cur + 16) 8 = wrap I64 (f2 r))
      by exact (row_ld _ X T _ r 2 cur 16%N HR Er ltac:(lia) HX Ec eq_refl).
    rewrite seq_app.
    rewrite (gstart_run M run g z m0 pa cur pb n X 0 ea eb kt vk vacc Y eX base vok u (f0 r) ltac:(lia) ltac:(lia) ltac:(lia) Lk).
    destruct (accok_init z) as [Ai Eo]. rewrite Eo.
    destruct (gadd_run M run g m0 pa cur pb n X 0 ea eb kt (wrap I64 (f0 r)) (wrap I64 (z0 z)) Y eX base u (zinit z) (f2 r)
                ltac:(lia) ltac:(lia) ltac:(lia) Lb Rb Ai) as [vacc1 [E1 Ha1]].
    exists vacc1. rewrite E1. split; [reflexivity |].
    exists (f0 r), (addb (zinit z) (f2 r)), [].
    split.
    { unfold gst. rewrite Er. replace (S (pred (length T))) with (length T) by lia. rewrite skipn_all. reflexivity. }
    split; [reflexivity |]. split; [exact Rk |]. split; [reflexivity |]. split; [exact Ha1 |].
    split; [cbn [length]; lia |]. split; [cbn [length]; lia |]. split; [reflexivity |].
    split; [intros; reflexivity |].
    split; [lia |]. split; reflexivity.
  Qed.

  (** After the first row: its group's cell, the list's head. *)
  Lemma gfin_run : forall run pa pb n ea eb kt Y eX u vk vacc vok outp mm mi r0,
    nth_error T 0 = Some r0 -> ginv mi 0 vk vacc vok outp mm ->
    exists mf, seq (step M run) gemit (mk_state (SL pa X pb n X outp ea eb kt vk vacc Y eX mm vok u) g mi) [] =
      ONormal (mk_state (SL pa X pb n X mm ea eb kt vk vacc Y eX (mm + 40) vok u) g mf) [] /\
      mem_pages mf = mem_pages m0 /\ (forall x, (x < Z.to_N base)%N -> mem_bytes mf x = mem_bytes m0 x) /\
      mm + 40 <= base + 40 * Z.of_nat (length T) /\ 0 <= mm /\
      cellsok a b (mem_bytes mf) (Z.to_N (mm + 40)) mm (gfinal z r0 (skipn 1 T)).
  Proof.
    intros run pa pb n ea eb kt Y eX u vk vacc vok outp mm mi r0 E0 Inv.
    destruct Inv as [K [o [out [Eg [Evk [RK [Evok [Ha [Emm [Hlen [Pg [Sb Cs]]]]]]]]]]]].
    subst vk vok mm.
    assert (Hsz : (mem_size mi = mem_size m0)%N) by (unfold mem_size; rewrite Pg; reflexivity).
    destruct (gemit_run M run g a b mi pa X pb n X outp ea eb kt Y eX (base + 40 * Z.of_nat (length out)) u K o vacc out Cs
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) RK Ha) as [m1 [E1 [Pg1 [Sb1 Cs1]]]].
    exists m1. split; [exact E1 |]. split; [congruence |].
    split; [intros x Hx; rewrite Sb1 by lia; apply Sb; exact Hx |].
    split; [lia |]. split; [lia |].
    unfold gfinal. unfold gst in Eg. rewrite E0 in Eg. rewrite Eg. exact Cs1.
  Qed.
End Scan.

(** ** The code after the sort *)

Definition gf_pre1 : list instr := [ILocalSet 3; ILocalSet 4; ILocalGet 3; IEqz I32; IIf None [IConst I32 0; IReturn] []].
Definition gf_pre2 : list instr :=
  [ILocalGet 3; IExtendU; IConst I64 40; IBin I64 BMul; ILocalTee 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU;
   IIf None [IUnreachable] []; ILocalGet 10; IWrap].
Definition gf_pre3 : list instr :=
  [ILocalSet 13; IConst I32 0; ILocalSet 5;
   ILocalGet 4; ILocalGet 3; IConst I32 24; IBin I32 BMul; IBin I32 BAdd; IConst I32 24; IBin I32 BSub; ILocalSet 1].

Lemma gf_code_eq : forall z, gf_code z =
  gf_pre1 ++ gf_pre2 ++ ICall 0 :: gf_pre3 ++ (gstart z ++ gadd) ++ IBlock None [ILoop None (gloop z)] :: gemit ++ [ILocalGet 5].
Proof. reflexivity. Qed.

Lemma cellsok_lim : forall a b m lim lim1 p l, (lim <= lim1)%N -> cellsok a b m lim p l -> cellsok a b m lim1 p l.
Proof.
  intros a b m lim lim1 p l Hl [P [C O]].
  assert (Mo : mono m m lim lim1) by (split; [intros x _; reflexivity | exact Hl]).
  split; [exact P |]. split; [| exact O].
  apply (cells_mono (rY a b m lim (YT [YI; YSum YI YU])) (rY a b m lim1 (YT [YI; YSum YI YU])) m m lim lim1 Mo); [| exact C].
  intros q x H. exact (rY_mono _ _ _ _ _ _ _ _ _ Mo H).
Qed.

Lemma gf_empty : forall M run g m z v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p, 0 <= p < 2 ^ 32 ->
  seq (step M run) (gf_code z) (mk_state (SL v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) g m) [V32 0; V32 p] =
    OReturn (mk_state (SL v0 v1 v2 0 p v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) g m) [V32 0].
Proof.
  intros M run g m z v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p Hp.
  rewrite gf_code_eq, seq_app. unfold gf_pre1. gf_red. reflexivity.
Qed.

Lemma gf_main : forall M F z g' m hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p T a b,
  nth_error (wm_funcs M) 0 = Some GirWasm.alloc ->
  arena (V32 (Z.of_N hp) :: g') m hp ->
  rows_at (mem_bytes m) p T -> Forall rok T -> T <> [] -> 0 <= p -> p + 24 * Z.of_nat (length T) <= Z.of_N hp ->
  (b <= hp)%N -> (length T + 2 <= F)%nat ->
  let o := seq (step M (exec F M)) (gf_code z)
             (mk_state (SL v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) (V32 (Z.of_N hp) :: g') m)
             [V32 (Z.of_nat (length T)); V32 p] in
  o = OTrap \/
  exists L g2 mf outp hp2, o = ONormal (mk_state L g2 mf) [V32 outp] /\
    arena g2 mf hp2 /\ (hp <= hp2)%N /\ tl g2 = g' /\ same_below hp (mem_bytes m) (mem_bytes mf) /\
    exists r0, nth_error T 0 = Some r0 /\ cellsok a b (mem_bytes mf) hp2 outp (gfinal z r0 (skipn 1 T)).
Proof.
  intros M F z g' m hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 p T a b
    Halloc Har HR Hok Hne Hp Hrows Hb HF o.
  pose proof Har as [g0 [Eg0 [Hle [H8 [H32 Hpg]]]]]. injection Eg0 as Eg0. subst g0.
  set (n := length T) in *.
  assert (Hn : (0 < n)%nat) by (unfold n; destruct T; [contradiction | cbn; lia]).
  unfold o. clear o. rewrite gf_code_eq, seq_app.
  unfold gf_pre1. gf_red.
  rewrite seq_app. remember (ICall 0) as CALL eqn:HC. unfold gf_pre2. gf_red.
  destruct (2 ^ 32 - 1 <? Z.of_nat n * 40) eqn:Et.
  { gf_red. left. reflexivity. }
  apply Z.ltb_ge in Et. gf_red. subst CALL.
  match goal with |- context [step M (exec F M) (ICall 0) ?s1 [V32 ?W]] =>
    pose proof (GirWasmAlloc.alloc_spec M F s1 W [] hp Halloc ltac:(exact Har) ltac:(lia)) as AS;
    pose proof (GirWasmAlloc.alloc_fuel M F s1 W [] Halloc ltac:(lia)) as AF;
    destruct (step M (exec F M) (ICall 0) s1 [V32 W]) as [s' st' | | | |] eqn:EA end;
    try contradiction; [| left; reflexivity].
  destruct AS as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
  destruct s' as [l' gl' m1]. cbn [s_locals s_globals s_mem] in *. subst st' l'.
  pose proof Har' as [g2 [Eg2 [Hle2 [H82 [H322 Hpg2]]]]].
  set (base := Z.of_N hp).
  assert (Hbase : (hp + Z.to_N (Z.of_nat n * 40) = Z.to_N (base + 40 * Z.of_nat n))%N) by (unfold base; lia).
  rewrite seq_app. unfold gf_pre3. gf_red.
  replace (p + Z.of_nat n * 24 - 24) with (p + 24 * Z.of_nat (pred n)) by lia.
  assert (HR1 : rows_at (mem_bytes m1) p T).
  { intros i r E j Hj. rewrite <- (HR i r E j Hj). apply ld_ext. intros x Hx. apply Hsame.
    pose proof (nth_lt T i r E). unfold n in *. lia. }
  assert (Hb32 : base + 40 * Z.of_nat (length T) < 2 ^ 32) by (unfold base; fold n; lia).
  assert (Hbs : base + 40 * Z.of_nat (length T) <= Z.of_N (mem_size m1)) by (unfold base; fold n; lia).
  assert (HXb : p + 24 * Z.of_nat (length T) <= base) by (unfold base; fold n; lia).
  assert (Hb0 : 0 < base) by (unfold base; lia).
  assert (Hbb : (b <= Z.to_N base)%N) by (unfold base; lia).
  destruct (nth_error T (pred n)) as [rl|] eqn:Erl; [| exfalso; apply nth_error_None in Erl; unfold n in *; lia].
  match goal with |- context [seq (step M (exec F M)) ((gstart z ++ gadd) ++ ?R) (mk_state ?L gl' m1) []] =>
    replace L with (SL v0 (p + 24 * Z.of_nat (pred n)) v2 (Z.of_nat n) p 0 v6 v7 v8 v9 (Z.of_nat n * 40) v11 v12 base v14 v15)
      by reflexivity end.
  rewrite seq_app.
  destruct (ginv_start M z T p base gl' m1 a b HR1 Hok Hp HXb Hb0 Hb32 Hbs Hbb (exec F M) v0
              (p + 24 * Z.of_nat (pred n)) v2 (Z.of_nat n) v6 v7 v8 v9 (Z.of_nat n * 40) v11 v12 v14 v15 rl Erl eq_refl)
    as [vacc1 [E1 Inv1]].
  rewrite E1. cbv iota.
  remember (ILoop None (gloop z)) as LOOP eqn:HL.
  cbn [seq step]. subst LOOP.
  destruct (gloop_run M z T p base gl' m1 a b HR1 Hok Hp HXb Hb0 Hb32 Hbs Hbb (pred n) F v0 v2 (Z.of_nat n) v6 v7 v8
              v11 v12 v15 _ vacc1 _ 0 base m1 ltac:(unfold n in *; lia) Inv1 ltac:(unfold n in *; lia))
    as [vk2 [vacc2 [vok2 [outp2 [mm2 [mf [E2 Inv2]]]]]]].
  rewrite E2. cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app].
  destruct T as [|r0 T'] eqn:ET; [contradiction |]. rewrite <- ET in *.
  assert (E0 : nth_error T 0 = Some r0) by (rewrite ET; reflexivity).
  destruct (gfin_run M z T p base gl' m1 a b Hp HXb Hb0 Hb32 Hbs Hbb (exec F M) v0 v2 (Z.of_nat n) v6 v7 v8 v11 v12 v15
              vk2 vacc2 vok2 outp2 mm2 mf r0 E0 Inv2)
    as [mf2 [E3 [Pg3 [Sb3 [Hmm3 [Hmm0 Cs3]]]]]].
  rewrite seq_app, E3. gf_red.
  right. do 5 eexists. split; [reflexivity |].
  split; [apply (WasmMerge.arena_pages gl' m1); [exact Har' | exact Pg3] |].
  split; [lia |]. split; [cbn [tl] in Htl; exact Htl |].
  split.
  { intros x Hx. rewrite Sb3 by (unfold base; lia). apply Hsame. lia. }
  exists r0. split; [first [exact E0 | reflexivity] |].
  apply (cellsok_lim a b (mem_bytes mf2) (Z.to_N (mm2 + 40))); [| exact Cs3].
  assert (LT : Z.of_nat (length T) = Z.of_nat n) by (unfold n; rewrite ET; reflexivity).
  rewrite LT in Hmm3. unfold base in Hmm3. lia.
Qed.
