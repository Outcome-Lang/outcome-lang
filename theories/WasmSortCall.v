(** * WasmSortCall: calling [WasmSortV.f_sortv], and [PSortRows]

    [WasmSortV] proves the passes of the natural merge sort; here the rest
    of [f_sortv]'s body and the call:
    - [ph1_loop]: the pass over the cells that counts them and checks
      strict sortedness (traps at 2^32 - 1 cells);
    - [ph2_loop]: the pass that copies the cells' elements into X (the
      cells lie below the old top, so the copies never touch them);
    - [sortv_run]: the whole call, generic in the element type and its
      comparison block: the strictly sorted case returns X, the other runs
      [WasmSortV.outer_loop] and returns Y; either way the array of
      [sort_dedup cmp l] ([WasmSortV.sort_dedup_eq]).
    Then rows: [sortrows_inst], [PSortRows] on [YL (YT ts)] with flat
    columns, comparison [WasmRows.cmpb]. *)

From Stdlib Require Import ZArith NArith List Bool String Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge WasmMergeV WasmSortV WasmCopy
  WasmCmpFuel.
From OC Require GirWasmProof GirProof.
Import ListNotations.

Local Open Scope Z_scope.

Lemma rel_gtu : forall t a b, eval_rel t RGtU a b = (b <? a). Proof. reflexivity. Qed.

Ltac gq := repeat (progress (
  cbn [seq step exec_basic exec_load access_width nth_error as_t eval_bin bool_val set_val typeof vt_eqb
       block_out bt_arity mkval s_locals s_mem s_globals List.app Z.eqb upd andb
       Nat.eqb Nat.leb Datatypes.length firstn mem_bytes mem_pages option_map fst];
  try unfold with_locals; try unfold with_mem; cbn [s_locals s_globals s_mem mem_bytes mem_pages];
  rewrite ?wrap_wrap, ?wrap1, ?wrap0, ?lt_eqz_c, ?rel_lt_c, ?rel_eq, ?rel_gtu, ?N2Z.id, ?N.add_0_r;
  repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
  repeat match goal with H : (_ =? _) = _ |- _ => rewrite H end;
  repeat match goal with H : (_ <? _) = _ |- _ => rewrite H end;
  repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end)).

(** Whether the elements after the optional previous one [o] are not
    strictly ascending. *)
Definition uns (cmp : gv -> gv -> comparison) (o : option gv) (rr : list gv) : bool :=
  match o with None => negb (gsorted cmp rr) | Some x => negb (gsorted cmp (x :: rr)) end.

Lemma uns_nil : forall cmp o, uns cmp o [] = false.
Proof. intros cmp []; reflexivity. Qed.

Lemma uns_none : forall cmp y rr, uns cmp None (y :: rr) = uns cmp (Some y) rr.
Proof. reflexivity. Qed.

Lemma uns_some : forall cmp x y rr, uns cmp (Some x) (y :: rr) =
  match cmp x y with Lt => uns cmp (Some y) rr | _ => true end.
Proof. intros cmp x y rr. unfold uns. cbn [gsorted]. destruct (cmp x y); reflexivity. Qed.

(** A fuel bound past every address. *)
Definition big : nat := N.to_nat (2 ^ 32).
Lemma big_gt : forall x : N, (x < 2 ^ 32)%N -> (N.to_nat x < big)%nat.
Proof. intros x H. unfold big. apply Nat.compare_lt_iff. rewrite <- N2Nat.inj_compare. apply N.compare_lt_iff. exact H. Qed.
Global Opaque big.

Global Instance cf_bounded_to_nat : cf_bounded N.to_nat big := big_gt.
Global Instance cf_bounded_to_nat_eta : cf_bounded (fun l => N.to_nat l) big := big_gt.

(** ** The count and sortedness pass *)

Section Ph1.
  Variables (M : wmodule) (te : gty) (cmpi : instr) (cmp : gv -> gv -> comparison).
  (** The comparison's fuel: [cf lim + 1] ([N.to_nat] for flat rows; more
      when a list column's elements hold strings). *)
  Context {cf : N -> nat}.
  Hypothesis Hcmp : forall F m lim L gs st pa pb x y, (cf lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
    exists z, step M (exec F M) cmpi (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (cmp x y))) :: st).
  Variables (m : mem) (hp : N) (gs : list val).
  Hypothesis Hhm : (hp <= mem_size m)%N.
  Hypothesis Hh32 : (hp < 2 ^ 32)%N.

  Definition prevok (o : option gv) (n prev : Z) : Prop :=
    match o with
    | None => n = 0
    | Some x => 0 < n /\ 0 <= prev /\ prev + 8 <= Z.of_N hp /\ rmem (mem_bytes m) hp te (Z.to_N (prev + 8)) x
    end.

  Lemma ph1_loop : forall rr F pa p pb n X d ea eb kt r tot Y eX prev c (ub : bool) o,
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp c rr -> prevok o n prev -> 0 <= n < 2 ^ 32 ->
    (List.length rr + cf hp + 2 < F)%nat ->
    step M (exec F M) (ILoop None (ph1_body cmpi))
      (mk_state (SL pa p pb n X d ea eb kt r tot Y eX prev (Z.of_N c) (if ub then 1 else 0)) gs m) [] = OTrap \/
    exists pa' pb' kt' prev' n' (ub' : bool),
      step M (exec F M) (ILoop None (ph1_body cmpi))
        (mk_state (SL pa p pb n X d ea eb kt r tot Y eX prev (Z.of_N c) (if ub then 1 else 0)) gs m) [] =
      OBranch 0 (mk_state (SL pa' p pb' n' X d ea eb kt' r tot Y eX prev' 0 (if ub' then 1 else 0)) gs m) [] /\
      n' = n + Z.of_nat (List.length rr) /\ n' < 2 ^ 32 /\ ub' = ub || uns cmp o rr.
  Proof.
    induction rr as [|y rr IH]; intros F pa p pb n X d ea eb kt r tot Y eX prev c ub o Hc Ho Hn HF.
    - cbn [cells] in Hc. subst c. right. exists pa, pb, kt, prev, n, ub.
      change (Z.of_N 0%N) with 0. unfold SL. cbn [step]. unfold ph1_body. gq.
      split; [reflexivity |]. cbn [List.length Z.of_nat]. rewrite uns_nil, orb_false_r. split; [lia | split; [lia | reflexivity]].
    - cbn [cells] in Hc. destruct Hc as [Hc0 [Hib [Hy Hc]]]. unfold inb, payload in Hib.
      destruct F as [|F0]; [lia |]. assert (W8 : wrap I32 8 = 8) by reflexivity. cbn [List.length] in HF.
      assert (Wc : wrap I32 (Z.of_N c) = Z.of_N c) by (apply wrap_small; lia).
      assert (Ec : (Z.of_N c =? 0) = false) by (apply Z.eqb_neq; lia).
      assert (Wm : wrap I32 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
      assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
      destruct (Z.eqb_spec n (2 ^ 32 - 1)) as [En | Nn].
      + left. assert (En' : (n =? 2 ^ 32 - 1) = true) by (apply Z.eqb_eq; exact En).
        unfold SL. cbn [step]. unfold ph1_body. gq. reflexivity.
      +
        assert (Nn' : (n =? 2 ^ 32 - 1) = false) by (apply Z.eqb_neq; exact Nn).
        assert (Wn1 : wrap I32 (n + 1) = n + 1) by (apply wrap_small; lia).
        assert (Wc8 : wrap I32 (Z.of_N c + 8) = Z.of_N c + 8) by (apply wrap_small; lia).
        assert (Ib : in_bounds m c (N.of_nat 4) = true) by (unfold in_bounds; apply N.leb_le; cbn [N.of_nat Pos.of_succ_nat]; lia).
        assert (WL : wrap I32 (le_Z (read_bytes (mem_bytes m) c 4)) = Z.of_N (ldN (mem_bytes m) c)).
        { unfold ldN. rewrite Z2N.id by apply ld_nonneg. apply wrap_ld4'. }
        assert (Pc : prevok (Some y) (n + 1) (Z.of_N c)).
        { cbn [prevok]. split; [| split; [lia | split; [lia |]]]; [destruct o; cbn [prevok] in Ho; lia |].
          replace (Z.to_N (Z.of_N c + 8)) with (c + payload)%N by (unfold payload; lia). exact Hy. }
        destruct o as [xp |].
        * destruct Ho as [Hn0 [Hp0 [Hp8 Hxp]]].
          assert (En0 : (n =? 0) = false) by (apply Z.eqb_neq; lia).
          assert (Wp8 : wrap I32 (prev + 8) = prev + 8) by (apply wrap_small; lia).
          assert (Wprev : wrap I32 prev = prev) by (apply wrap_small; lia).
          set (L := [V32 (prev + 8); V32 p; V32 (Z.of_N c + 8); V32 n; V32 X; V32 d; V32 ea; V32 eb; V32 kt; V64 r; V64 tot;
                     V32 Y; V32 eX; V32 prev; V32 (Z.of_N c); V32 (if ub then 1 else 0)]).
          destruct (Hcmp (S F0) m hp L gs [] (prev + 8) (Z.of_N c + 8) xp y ltac:(lia) Hhm Hh32 ltac:(lia) ltac:(lia)
                      eq_refl eq_refl ltac:(eexists; reflexivity) Hxp
                      ltac:(replace (Z.to_N (Z.of_N c + 8)) with (c + payload)%N by (unfold payload; lia); exact Hy))
            as [z E].
          unfold L in E. cbn [upd] in E.
          unfold SL. cbn [step]. unfold ph1_body. gq. rewrite E. gq.
          destruct (cmp xp y) eqn:Ecp; gq; rewrite exec_S; cbn [seq].
          -- destruct (IH F0 (prev + 8) p (Z.of_N c + 8) (n + 1) X d ea eb z r tot Y eX (Z.of_N c) (ldN (mem_bytes m) c)
                          true (Some y) Hc Pc ltac:(lia) ltac:(lia))
               as [E2 | [pa' [pb' [kt' [prev' [n' [ub' [E2 [En' [Hn' Eu]]]]]]]]]];
               unfold SL, ph1_body in E2; change (if true then 1 else 0) with 1 in E2; rewrite E2; [left; reflexivity | right].
             exists pa', pb', kt', prev', n', ub'. split; [reflexivity |].
             split; [cbn [List.length]; lia |]. split; [lia |]. rewrite Eu, uns_some, Ecp, !orb_true_l, orb_true_r. reflexivity.
          -- destruct (IH F0 (prev + 8) p (Z.of_N c + 8) (n + 1) X d ea eb z r tot Y eX (Z.of_N c) (ldN (mem_bytes m) c)
                          ub (Some y) Hc Pc ltac:(lia) ltac:(lia))
               as [E2 | [pa' [pb' [kt' [prev' [n' [ub' [E2 [En' [Hn' Eu]]]]]]]]]];
               unfold SL, ph1_body in E2; rewrite E2; [left; reflexivity | right].
             exists pa', pb', kt', prev', n', ub'. split; [reflexivity |].
             split; [cbn [List.length]; lia |]. split; [lia |]. rewrite Eu, uns_some, Ecp. reflexivity.
          -- destruct (IH F0 (prev + 8) p (Z.of_N c + 8) (n + 1) X d ea eb z r tot Y eX (Z.of_N c) (ldN (mem_bytes m) c)
                          true (Some y) Hc Pc ltac:(lia) ltac:(lia))
               as [E2 | [pa' [pb' [kt' [prev' [n' [ub' [E2 [En' [Hn' Eu]]]]]]]]]];
               unfold SL, ph1_body in E2; change (if true then 1 else 0) with 1 in E2; rewrite E2; [left; reflexivity | right].
             exists pa', pb', kt', prev', n', ub'. split; [reflexivity |].
             split; [cbn [List.length]; lia |]. split; [lia |]. rewrite Eu, uns_some, Ecp, !orb_true_l, orb_true_r. reflexivity.
        * cbn [prevok] in Ho.
          assert (En0 : (n =? 0) = true) by (apply Z.eqb_eq; exact Ho).
          unfold SL. cbn [step]. unfold ph1_body. gq. rewrite exec_S. cbn [seq].
          destruct (IH F0 pa p pb (n + 1) X d ea eb kt r tot Y eX (Z.of_N c) (ldN (mem_bytes m) c)
                      ub (Some y) Hc Pc ltac:(lia) ltac:(lia))
            as [E2 | [pa' [pb' [kt' [prev' [n' [ub' [E2 [En' [Hn' Eu]]]]]]]]]];
            unfold SL, ph1_body in E2; rewrite E2; [left; reflexivity | right].
          exists pa', pb', kt', prev', n', ub'. split; [reflexivity |].
          split; [cbn [List.length]; lia |]. split; [lia |]. rewrite Eu, uns_none. reflexivity.
  Qed.
End Ph1.

(** ** The copy pass *)

Section Ph2.
  Variables (M : wmodule) (te : gty).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  Variables (m0 : N -> byte) (hp0 : N) (gs : list val) (pg T : N).
  Hypothesis HT : (T <= pg * page_size)%N.
  Hypothesis HT32 : (T < 2 ^ 32)%N.
  Hypothesis Hh0T : (hp0 <= T)%N.

  Lemma ph2_loop : forall rr F mk pre X c d pa p pb n ea eb kt r tot Y eX sg u,
    cells (rmem m0 hp0 te) m0 hp0 c rr -> elems (good te m0 hp0 (mem_bytes mk)) szN (Z.to_N X) pre ->
    same_below hp0 m0 (mem_bytes mk) -> mem_pages mk = pg -> Z.of_N hp0 <= X ->
    d = X + Z.of_nat (List.length pre) * sz ->
    X + Z.of_nat (List.length (pre ++ rr)) * sz <= Z.of_N T -> (List.length rr < F)%nat ->
    step M (exec F M) (ILoop None (ph2_body sz))
      (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg (Z.of_N c) u) gs mk) [] = OTrap \/
    exists mk' d', step M (exec F M) (ILoop None (ph2_body sz))
      (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg (Z.of_N c) u) gs mk) [] =
      OBranch 0 (mk_state (SL pa p pb n X d' ea eb kt r tot Y eX sg 0 u) gs mk') [] /\
      d' = X + Z.of_nat (List.length (pre ++ rr)) * sz /\
      elems (good te m0 hp0 (mem_bytes mk')) szN (Z.to_N X) (pre ++ rr) /\
      same_below hp0 m0 (mem_bytes mk') /\ mem_pages mk' = pg.
  Proof.
    induction rr as [|y rr IH]; intros F mk pre X c d pa p pb n ea eb kt r tot Y eX sg u Hc He Sb Pg HX Ed HXT HF.
    - cbn [cells] in Hc. subst c. right. exists mk, d. rewrite app_nil_r.
      change (Z.of_N 0%N) with 0. unfold SL. cbn [step]. unfold ph2_body. gq.
      split; [reflexivity |]. auto.
    - cbn [cells] in Hc. destruct Hc as [Hc0 [Hib [Hy Hc]]]. unfold inb, payload in Hib.
      destruct F as [|F0]; [lia |]. assert (W8 : wrap I32 8 = 8) by reflexivity. cbn [List.length] in HF.
      rewrite length_app in HXT. cbn [List.length] in HXT.
      assert (Hpre : 0 <= Z.of_nat (List.length pre) * sz) by (unfold sz; lia).
      assert (Hr0 : 0 <= Z.of_nat (List.length rr) * sz) by (unfold sz; lia).
      assert (HXT' : X + Z.of_nat (List.length pre) * sz + sz + Z.of_nat (List.length rr) * sz <= Z.of_N T)
        by (eapply Z.le_trans; [| exact HXT]; apply Z.eq_le_incl; rewrite Nat2Z.inj_add, Nat2Z.inj_succ; ring).
      assert (Hd1 : d + sz <= Z.of_N T) by (rewrite Ed; lia).
      assert (HXd : X <= d) by lia.
      assert (Wc : wrap I32 (Z.of_N c) = Z.of_N c) by (apply wrap_small; lia).
      assert (Ec : (Z.of_N c =? 0) = false) by (apply Z.eqb_neq; lia).
      assert (Wc8 : wrap I32 (Z.of_N c + 8) = Z.of_N c + 8) by (apply wrap_small; lia).
      assert (Wd : wrap I32 d = d) by (apply wrap_small; unfold sz in *; lia).
      assert (Wsz : wrap I32 sz = sz) by (apply wrap_small; unfold sz; lia).
      assert (Wdsz : wrap I32 (d + sz) = d + sz) by (apply wrap_small; unfold sz in *; lia).
      assert (Ib1 : in_bounds mk (Z.to_N d) (Z.to_N sz) = true)
        by (apply (inb_pages _ pg); [exact Pg | unfold sz in *; lia]).
      assert (Hm8z : sz mod 8 = 0) by (unfold sz; change 8 with (Z.of_N 8); rewrite <- N2Z.inj_mod, Hm8; reflexivity).
      assert (Bd : (Z.to_N d + Z.to_N sz <= mem_size mk)%N) by (apply N.leb_le; exact Ib1).
      assert (Rd : 0 <= d < 2 ^ 32) by (unfold sz in *; lia).
      assert (Rc : 0 <= Z.of_N c < 2 ^ 32) by lia.
      destruct (N.leb_spec (c + 8 + Z.to_N sz) (mem_size mk)) as [In | Out].
      2: { left. unfold SL. cbn [step]. unfold ph2_body. gq. rewrite seq_app.
           rewrite (copy_row_w_trap M _ 5 14 sz 8 _ gs mk [] d (Z.of_N c)) by (first [reflexivity | exact Hm8z | lia]).
           reflexivity. }
      remember (cwm mk (Z.to_N d) (c + 8) (Z.to_nat (sz / 8)) 0) as mk1 eqn:Hmk1.
      assert (L1 : forall x, (x < Z.to_N d)%N -> mem_bytes mk1 x = mem_bytes mk x) by (intros x Hx; subst mk1; apply cwm_lo; lia).
      assert (Sb1 : same_below hp0 m0 (mem_bytes mk1)) by (intros x Hx; rewrite L1 by lia; apply Sb; exact Hx).
      assert (Pg1 : mem_pages mk1 = pg) by (subst mk1; rewrite cwm_pages; exact Pg).
      assert (Ib3 : in_bounds mk1 c (N.of_nat 4) = true)
        by (apply (inb_pages _ pg); [exact Pg1 | cbn [N.of_nat Pos.of_succ_nat]; lia]).
      assert (WL' : wrap I32 (le_Z (read_bytes (mem_bytes mk1) c 4)) = Z.of_N (ldN m0 c)).
      { rewrite wrap_le4. unfold ldN. change (le_Z (read_bytes ?f c 4)) with (GirWasm.ld f c 4).
        rewrite (GirWasmProof.ld_ext _ m0); [rewrite Z2N.id by apply ld_nonneg; reflexivity |].
        intros i Hi. apply Sb1. cbn [N.of_nat Pos.of_succ_nat] in Hi. lia. }
      assert (A : seq (step M (exec (S F0) M)) (ph2_body sz)
                    (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg (Z.of_N c) u) gs mk) [] =
                  OBranch 0 (mk_state (SL pa p pb n X (d + sz) ea eb kt r tot Y eX sg (Z.of_N (ldN m0 c)) u) gs mk1) []).
      { unfold SL, ph2_body. gq. rewrite seq_app.
        rewrite (copy_row_w_eq M _ 5 14 sz 8 _ gs mk [] d (Z.of_N c)) by (first [reflexivity | exact Hm8z | lia]).
        rewrite N2Z.id, <- Hmk1. gq. reflexivity. }
      cbn [step]. rewrite A. rewrite exec_S. cbn [seq].
      assert (Gy : good te m0 hp0 (mem_bytes mk1) (Z.to_N d) y).
      { exists (c + payload)%N. split; [exact Hy |]. intros j Hj Hh. subst mk1.
        replace (Z.to_N d + j)%N with (Z.to_N d + 0 + j)%N by lia.
        rewrite cwm_in; [| rewrite row_words by (first [exact Hm8z | unfold sz; lia]); unfold sz; lia | unfold payload in Hh; lia].
        rewrite Sb by (unfold payload in *; lia). f_equal. unfold payload. lia. }
      assert (He1 : elems (good te m0 hp0 (mem_bytes mk1)) szN (Z.to_N X) (pre ++ [y])).
      { apply elems_snoc.
        - apply (elems_good_frame te m0 hp0 (mem_bytes mk)); [exact He |]. intros x Hx.
          apply L1. rewrite Ed. unfold sz in *. lia.
        - replace (Z.to_N X + N.of_nat (List.length pre) * szN)%N with (Z.to_N d) by (rewrite Ed; unfold sz in *; lia).
          exact Gy. }
      destruct (IH F0 mk1 (pre ++ [y]) X (ldN m0 c) (d + sz) pa p pb n ea eb kt r tot Y eX sg u Hc He1 Sb1
                  Pg1 HX ltac:(rewrite length_app, Ed, Nat2Z.inj_add; cbn [List.length Z.of_nat Pos.of_succ_nat]; ring)
                  ltac:(rewrite <- app_assoc; cbn [List.app]; rewrite length_app; cbn [List.length];
                        eapply Z.le_trans; [| exact HXT]; apply Z.eq_le_incl; repeat f_equal; lia) ltac:(lia))
        as [E2 | [mk' [d' [E2 [Ed' [He' [Sb' Pg']]]]]]].
      + left. rewrite E2. reflexivity.
      + right. exists mk', d'. rewrite E2. split; [reflexivity |].
        rewrite <- app_assoc in Ed', He'. cbn [List.app] in Ed', He'. auto.
  Qed.
End Ph2.

(** ** The allocation *)

Definition pha1 (sz : Z) : list instr :=
  [ILocalGet 3; IExtendU; IConst I64 sz; IBin I64 BMul;
   ILocalGet 15; IExtendU; IConst I64 1; IBin I64 BAdd; IBin I64 BMul; ILocalSet 10;
   ILocalGet 10; IConst I64 (2 ^ 32 - 1); IRel I64 RGtU; IIf None [IUnreachable] [];
   ILocalGet 10; IWrap].

Lemma ph_alloc_split : forall sz, ph_alloc sz = pha1 sz ++ ICall 0 :: [ILocalTee 4; ILocalSet 5].
Proof. reflexivity. Qed.

Lemma pha1_run : forall M F gs m sz pa p pb n X d ea eb kt r tot Y eX sg c (ub : bool) t,
  0 <= n < 2 ^ 32 -> 0 < sz < 2 ^ 31 -> t = n * sz * (if ub then 2 else 1) ->
  seq (step M (exec F M)) (pha1 sz) (mk_state (SL pa p pb n X d ea eb kt r tot Y eX sg c (if ub then 1 else 0)) gs m) [] =
  if 2 ^ 32 - 1 <? t then OTrap
  else ONormal (mk_state (SL pa p pb n X d ea eb kt r t Y eX sg c (if ub then 1 else 0)) gs m) [V32 t].
Proof.
  intros M F gs m sz pa p pb n X d ea eb kt r tot Y eX sg c ub t Hn Hs Et.
  assert (W0 : wrap I64 0 = 0) by reflexivity.
  assert (W1 : wrap I64 1 = 1) by reflexivity.
  assert (W2 : wrap I64 2 = 2) by reflexivity.
  assert (W01 : wrap I64 (0 + 1) = 1) by reflexivity.
  assert (W11 : wrap I64 (1 + 1) = 2) by reflexivity.
  assert (Wm : wrap I64 (2 ^ 32 - 1) = 2 ^ 32 - 1) by reflexivity.
  assert (Wn : wrap I32 n = n) by (apply wrap_small; lia).
  assert (Wn6 : wrap I64 n = n) by (apply w64s; lia).
  assert (Ws6 : wrap I64 sz = sz) by (apply w64s; lia).
  assert (Wns : wrap I64 (n * sz) = n * sz) by (apply w64s; nia).
  destruct ub; subst t.
  - assert (Wns2 : wrap I64 (n * sz * 2) = n * sz * 2) by (apply w64s; nia).
    unfold pha1, SL. gq. destruct (2 ^ 32 - 1 <? n * sz * 2) eqn:Et; gq; [reflexivity |].
    assert (Wt : wrap I32 (n * sz * 2) = n * sz * 2) by (apply wrap_small; apply Z.ltb_ge in Et; nia).
    gq. reflexivity.
  - assert (Wns1 : wrap I64 (n * sz * 1) = n * sz * 1) by (apply w64s; nia).
    unfold pha1, SL. gq. destruct (2 ^ 32 - 1 <? n * sz * 1) eqn:Et; gq; [reflexivity |].
    assert (Wt : wrap I32 (n * sz * 1) = n * sz * 1) by (apply wrap_small; apply Z.ltb_ge in Et; nia).
    gq. reflexivity.
Qed.

(** ** The call *)

Section Call.
  Variables (M : wmodule) (te : gty) (cmpi : instr) (cmp : gv -> gv -> comparison).
  Let szN := msize te.
  Let sz := Z.of_N szN.
  Hypothesis Hsz : (0 < szN)%N.
  Hypothesis Hszb : (szN < 2 ^ 31)%N.
  Hypothesis Hm8 : (szN mod 8 = 0)%N.
  (** The comparison's fuel ([WasmCmpFuel]): [N.to_nat] and [big] for flat
      rows, found by class resolution at the existing uses. *)
  Context {cf : N -> nat} `{Hcfm : cf_mono cf} {B : nat} `{Hcfb : cf_bounded cf B}.
  Hypothesis Hcmp : forall F m lim L gs st pa pb x y, (cf lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim te (Z.to_N pa) x -> rmem (mem_bytes m) lim te (Z.to_N pb) y ->
    exists z, step M (exec F M) cmpi (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (cmp x y))) :: st).
  Hypothesis Hreloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp te src v -> (forall j, (j < szN)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + szN <= lim1)%N -> rmem m1 lim1 te dst v.
  Variable P : gv -> Prop.
  Hypothesis Heq : forall a b, P a -> P b -> cmp a b = Eq -> a = b.
  Hypothesis Hrefl : forall a, P a -> cmp a a = Eq.
  Hypothesis Hanti : forall a b, P a -> P b -> cmp b a = CompOpp (cmp a b).
  Hypothesis Htrans : forall a b c, P a -> P b -> P c -> cmp a b = Lt -> cmp b c = Lt -> cmp a c = Lt.
  Hypothesis HP : forall m lim a v, rmem m lim te a v -> P v.

  Lemma cells_P : forall m lim p l, cells (rmem m lim te) m lim p l -> Forall P l.
  Proof.
    intros m lim p l. revert p. induction l as [|x l IH]; intros p H; [constructor |].
    destruct H as [_ [_ [Hx H]]]. constructor; [exact (HP _ _ _ _ Hx) | exact (IH _ H)].
  Qed.

  Lemma elems_good_rmem : forall m0 hp0 mk lim l p, same_below hp0 m0 mk -> (hp0 <= lim)%N ->
    elems (good te m0 hp0 mk) szN p l -> (p + N.of_nat (List.length l) * szN <= lim)%N ->
    elems (rmem mk lim te) szN p l.
  Proof.
    intros m0 hp0 mk lim l. induction l as [|x l IH]; intros p Sb Hl He Hb; [exact I |].
    destruct He as [Gx He]. cbn [List.length] in Hb. rewrite Nat2N.inj_succ, N.mul_succ_l in Hb. split.
    - apply (good_rmem te Hreloc m0 hp0 mk lim p x Sb Gx Hl). lia.
    - apply IH; [exact Sb | exact Hl | exact He | lia].
  Qed.

  Lemma sortv_run : forall k locs g' m hp pl l st F,
    nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> nth_error (wm_funcs M) k = Some (f_sortv te cmpi) ->
    arena (V32 (Z.of_N hp) :: g') m hp -> 0 <= pl < 2 ^ 32 ->
    cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) l ->
    (2 * List.length l + B + 40 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV te) [V32 p; V32 cnt] (GL (sort_dedup cmp l)).
  Proof.
    intros k locs g' m hp pl l st F H0 Hk Har Hpl Hc HF.
    pose proof (arena_facts _ _ _ Har) as [Hle [H8 H32]].
    pose (c0 := Z.to_N pl). assert (Epl : pl = Z.of_N c0) by (unfold c0; lia). clearbody c0. subst pl.
    rewrite N2Z.id in Hc.
    pose proof (cells_P _ _ _ _ Hc) as Pl.
    pose proof (cf_bound hp H32) as Bh.
    destruct F as [|F]; [lia |].
    unfold f_sortv in Hk. cbn [step]. rewrite Hk.
    cbn [fn_params fn_results fn_locals fn_body Datatypes.length Nat.leb firstn rev
         List.app args_ok vt_eqb typeof andb skipn call_locals map default_val mkval s_globals s_mem].
    change (wrap I32 0) with 0. change (wrap I64 0) with 0. rewrite exec_S.
    change (Z.of_N (msize te)) with sz.
    assert (Wc0 : wrap I32 (Z.of_N c0) = Z.of_N c0) by (apply wrap_small; lia).
    unfold sort_body. gq.
    unfold ph1blk. rewrite step_block, seq1.
    destruct (ph1_loop M te cmpi cmp Hcmp m hp (V32 (Z.of_N hp) :: g') Hle H32 l F (Z.of_N c0) (Z.of_N c0) 0 0 0 0 0 0 0 0 0 0 0 0 c0 false None
                Hc eq_refl ltac:(lia) ltac:(lia))
      as [E1 | [pa1 [pb1 [kt1 [prev1 [n1 [ub1 [E1 [En1 [Hn1 Eu1]]]]]]]]]];
      unfold SL in E1; change (if false then 1 else 0) with 0 in E1; rewrite E1;
      [left; reflexivity |].
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    cbn [orb uns] in Eu1.
    rewrite ph_alloc_split, <- app_assoc. cbn [List.app]. rewrite seq_app.
    assert (Hn1' : n1 = Z.of_nat (List.length l)) by lia. clear En1.
    set (t := n1 * sz * (if ub1 then 2 else 1)).
    assert (Ht0 : 0 <= t) by (unfold t; destruct ub1; unfold sz; lia).
    pose proof (pha1_run M F (V32 (Z.of_N hp) :: g') m sz pa1 (Z.of_N c0) pb1 n1 0 0 0 0 kt1 0 0 0 0 prev1 0 ub1 t
                  ltac:(lia) ltac:(unfold sz; lia) eq_refl) as A1.
    unfold SL in A1. rewrite A1.
    destruct (2 ^ 32 - 1 <? t) eqn:Et; [left; reflexivity |].
    apply Z.ltb_ge in Et.
    cbn [seq].
    destruct (alloc_step M F [V32 pa1; V32 (Z.of_N c0); V32 pb1; V32 n1; V32 0; V32 0; V32 0; V32 0; V32 kt1; V64 0; V64 t; V32 0; V32 0; V32 prev1; V32 0; V32 (if ub1 then 1 else 0)] g' m hp t [] H0 ltac:(lia) Har ltac:(lia)) as [Ea | [m' [Ea [Har' Sb']]]];
      [rewrite Ea; left; reflexivity |].
    rewrite Ea.
    pose proof (arena_facts _ _ _ Har') as [Hle' [_ H32']].
    set (T := (hp + Z.to_N t)%N) in *.
    assert (Whp : wrap I32 (Z.of_N hp) = Z.of_N hp) by (apply wrap_small; lia).
    gq.
    unfold ph2blk. rewrite step_block, seq1.
    assert (HT : (T <= mem_pages m' * page_size)%N) by exact Hle'.
    assert (HnT : Z.of_N hp + Z.of_nat (List.length l) * sz <= Z.of_N T)
      by (unfold T, t; rewrite <- Hn1'; destruct ub1; unfold sz in *; nia).
    destruct (ph2_loop M te Hsz Hszb Hm8 (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32' ltac:(unfold T; lia)
                l F m' [] (Z.of_N hp) c0 (Z.of_N hp) pa1 (Z.of_N c0) pb1 n1 0 0 kt1 0 t 0 0 prev1
                (if ub1 then 1 else 0) Hc I Sb' eq_refl ltac:(lia) ltac:(cbn [List.length Z.of_nat]; lia)
                ltac:(cbn [List.app]; exact HnT) ltac:(lia))
      as [E2 | [mk2 [d2 [E2 [Ed2 [He2 [Sb2 Pg2]]]]]]];
      unfold SL in E2; change (Z.of_N (msize te)) with sz in E2; rewrite E2; [left; reflexivity |].
    cbn [List.app] in Ed2, He2.
    cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq].
    assert (Har2 : arena (V32 (Z.of_N T) :: g') mk2 T) by (apply (arena_pages _ m'); [exact Har' | exact Pg2]).
    destruct ub1.
    - (* unsorted: the passes *)
      assert (Ns : gsorted cmp l = false) by (destruct (gsorted cmp l); [discriminate | reflexivity]).
      assert (Hne : l <> []) by (intros ->; discriminate).
      assert (Wd2 : wrap I32 d2 = d2) by (apply wrap_small; unfold t in *; rewrite Ed2; unfold sz in *; nia).
      gq. unfold ph3. gq. unfold ph3blk. rewrite step_block, seq1.
      pose proof (desc_le cmp l) as Dl.
      pose proof (cf_bound T H32') as BT.
      assert (HYT : d2 + Z.of_nat (List.length l) * sz <= Z.of_N T)
        by (rewrite Ed2; unfold T, t; rewrite <- Hn1'; unfold sz in *; lia).
      destruct (outer_loop M te cmpi cmp Hsz Hszb Hm8 Hcmp Hreloc (mem_bytes m) hp (V32 (Z.of_N T) :: g') (mem_pages m') T HT H32' ltac:(unfold T; lia)
                  P Heq Hanti Htrans (S (List.length l)) l F mk2 (Z.of_N hp) d2 (List.length l) pa1 (Z.of_N c0) pb1 n1 d2
                  0 0 kt1 0 t prev1 0 1 d2 ltac:(lia) Hne Pl He2 Sb2 Pg2 ltac:(lia) ltac:(lia) Ed2 HYT Ed2 ltac:(lia))
        as [mk3 [R [pa' [p' [pb' [d' [ea' [eb' [kt' [r' [eX' [E3 [RY [SR [PR [IR [LR [Sb3 Pg3]]]]]]]]]]]]]]]]]].
      unfold SL in E3. change (Z.of_N (msize te)) with sz in E3. rewrite E3.
      cbn [block_out bt_arity Nat.leb Datatypes.length firstn List.app seq]. gq.
      right. exists mk3, T, d2, (Z.of_nat (List.length R)). split; [reflexivity |].
      split; [apply (arena_pages _ m'); [exact Har' | exact Pg3] |]. split; [unfold T; lia |].
      split; [exact Sb3 |].
      rewrite <- (sort_dedup_eq cmp P Heq Hrefl Hanti Htrans l R Pl PR SR IR).
      assert (LRs : Z.of_nat (List.length R) * sz <= Z.of_nat (List.length l) * sz)
        by (apply Z.mul_le_mono_nonneg_r; [unfold sz; lia | lia]).
      assert (Hend : (Z.to_N d2 + N.of_nat (List.length R) * szN <= T)%N)
        by (rewrite Ed2; unfold T, t; rewrite <- Hn1'; unfold sz in *; lia).
      cbn [rflat]. split; [rewrite Ed2; unfold T, t in *; unfold sz in *; lia |].
      split; [lia |]. split; [split; lia |].
      split; [unfold inb; lia |].
      apply (elems_good_rmem (mem_bytes m) hp); [exact Sb3 | unfold T; lia | exact RY | exact Hend].
    - (* sorted: X is the result *)
      assert (Ss : gsorted cmp l = true) by (destruct (gsorted cmp l); [reflexivity | discriminate]).
      gq. right. exists mk2, T, (Z.of_N hp), n1. split; [reflexivity |].
      split; [exact Har2 |]. split; [unfold T; lia |].
      split; [exact Sb2 |].
      unfold sort_dedup. rewrite Ss. cbn [rflat].
      split; [lia |]. split; [lia |]. split; [split; lia |].
      assert (Hend : (hp + N.of_nat (List.length l) * szN <= T)%N) by (unfold sz in HnT; lia).
      split; [unfold inb; rewrite N2Z.id; lia |].
      rewrite N2Z.id. apply (elems_good_rmem (mem_bytes m) hp); [exact Sb2 | unfold T; lia | | exact Hend].
      rewrite N2Z.id in He2. exact He2.
  Qed.
End Call.

(** ** Rows: [PSortRows] on [YL (YT ts)], flat columns *)

Definition f_sortrows (ts : list gty) : func := f_sortv (YT ts) (cmpb 1 0 2 8 ts).

Section Rows.
  Variables (ts : list gty).
  Hypothesis Hts : forallb flat_col ts = true.

  Lemma rows_cmp : forall M, nth_error (wm_funcs M) 1 = Some f_strcmp ->
    forall F m lim L gs st pa pb x y, (N.to_nat lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim (YT ts) (Z.to_N pa) x -> rmem (mem_bytes m) lim (YT ts) (Z.to_N pb) y ->
    exists z, step M (exec F M) (cmpb 1 0 2 8 ts) (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (row_cmp x y))) :: st).
  Proof.
    intros M Hstr F m lim L gs st pa pb x y HF Hl H32 Hpa Hpb L0 L2 L8 Hx Hy.
    destruct x; cbn [rmem] in Hx; try contradiction. destruct y; cbn [rmem] in Hy; try contradiction.
    destruct F as [|F]; [lia |].
    destruct (cmpb_spec M 1 0 2 8 F Hstr ltac:(discriminate) ltac:(discriminate) pa pb m gs lim Hpa Hpb Hl H32
                ltac:(lia) ts L l l0 st (conj L0 (conj L2 L8)) Hts Hx Hy) as [u [w [z [Du [Dw E]]]]].
    exists z. rewrite (row_cmp_decs _ _ _ _ Du Dw). exact E.
  Qed.

  Lemma rows_reloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp (YT ts) src v -> (forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize (YT ts) <= lim1)%N -> rmem m1 lim1 (YT ts) dst v.
  Proof. intros m0 m1 hp lim1 src dst v Hs Hl Hr Hb Hd. exact (row_reloc m0 m1 hp lim1 Hs Hl ts src dst v Hts Hr Hb Hd). Qed.

  Lemma rows_good : forall m lim a v, rmem m lim (YT ts) a v -> good_row v.
  Proof.
    intros m lim a v H. destruct v; cbn [rmem] in H; try contradiction.
    destruct (flds_decs _ _ _ _ _ _ Hts H) as [u Du]. exists l, u. auto.
  Qed.
End Rows.

Lemma rflat_YL : forall m lim te ws v, rflat m lim (YL te) ws v ->
  exists p l, ws = [V32 p] /\ v = GL l /\ 0 <= p < 2 ^ 32 /\ cells (rmem m lim te) m lim (Z.to_N p) l.
Proof.
  intros m lim te ws v H. destruct ws as [|[p|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [P C]. exists p, l. auto.
Qed.

Theorem sortrows_inst : forall L ts n, nth_error (pl_funcs L) 0 = Some f_strcmp -> forallb flat_col ts = true ->
  (0 < msize (YT ts))%N -> (msize (YT ts) < 2 ^ 31)%N ->
  inst_ok GirWasm.alloc L (PSortRows n) [YL (YT ts)] (YV (YT ts)) (f_sortrows ts).
Proof.
  intros L ts n Hl Hts Hsz Hszb. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_funcs L M 0 f_strcmp Hpre Hl) as Hstr.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v [-> A]].
  destruct (rflat_YL _ _ _ _ _ A) as [pl [l [-> [-> [Hpl Hc]]]]].
  assert (Hps : prim_sem (PSortRows n) [GL l] = Some (GL (sort_dedup row_cmp l))) by reflexivity.
  rewrite Hps.
  destruct s as [locs g m].
  pose proof Har as Har0. destruct Har0 as [g' [Eg _]]. cbn [s_globals s_mem s_locals] in *. subst g.
  assert (E : forall F, (2 * List.length l + big + 40 <= F)%nat ->
    step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) = OTrap \/
    exists m' hp' p cnt,
      step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: g') m) (V32 pl :: st) =
      ONormal (mk_state locs (V32 (Z.of_N hp') :: g') m') (V32 cnt :: V32 p :: st) /\
      arena (V32 (Z.of_N hp') :: g') m' hp' /\ (hp <= hp')%N /\ same_below hp (mem_bytes m) (mem_bytes m') /\
      rflat (mem_bytes m') hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (sort_dedup row_cmp l))).
  { intros F HF.
    exact (sortv_run M (YT ts) (cmpb 1 0 2 8 ts) row_cmp Hsz Hszb (msize_YT_mod8 ts) (rows_cmp ts Hts M Hstr) (rows_reloc ts Hts)
             good_row GirProof.row_cmp_heq GirProof.row_cmp_hrefl GirProof.row_cmp_hanti GirProof.row_cmp_htrans
             (rows_good ts Hts) k locs g' m hp pl l st F H0 Hk Har Hpl Hc HF). }
  cbn [rev List.app].
  split.
  - apply call_spec_fuel with (N := (2 * List.length l + big + 40)%nat). intros F HF.
    destruct (E F HF) as [Et | [m' [hp' [p [cnt [Eo [Ar [Hh [Sb R]]]]]]]]]; [rewrite Et; exact I |].
    rewrite Eo. cbn [call_spec]. exists (GL (sort_dedup row_cmp l)), hp', [V32 p; V32 cnt].
    cbn [s_locals s_globals s_mem tl rev List.app]. auto 10.
  - intros v _. exists (2 * List.length l + big + 40)%nat.
    destruct (E _ (le_n _)) as [Et | [m' [hp' [p [cnt [Eo _]]]]]]; [rewrite Et | rewrite Eo]; discriminate.
Qed.

Print Assumptions sortrows_inst.
