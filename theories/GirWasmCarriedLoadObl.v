(** * Concrete library and execution certificates for the carried load

    The ordinary value and footprint contracts belong to proved_lib.
    In particular its insertion contracts below are vacuous: proved_inst
    has no PInsRows case. They say nothing about mixed_lib's f_insrows. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmFootAll GirWasmCarried
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmLoop GirWasmLoopSim GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Lemma proved_arr_list_instance : forall te,
  arr_list_ready te = true ->
  pl_inst proved_lib PArr [YL te] = Some (YA te, f_arr_list te).
Proof.
  intros te Ready. cbn [proved_lib pl_inst proved_inst]. now rewrite Ready.
Qed.

(** Successful compilation with proved_lib supplies readiness; unlike
    mixed_lib there is no fallback to an unproved list implementation. *)
Lemma proved_arr_list_instance_inv : forall te rt f,
  pl_inst proved_lib PArr [YL te] = Some (rt, f) ->
  arr_list_ready te = true /\ rt = YA te /\ f = f_arr_list te.
Proof.
  intros te rt f Inst. cbn [proved_lib pl_inst proved_inst] in Inst.
  destruct (arr_list_ready te) eqn:Ready; [| discriminate].
  injection Inst as <- <-. auto.
Qed.

Lemma proved_pinsrows_frame : pinsrows_frame proved_lib.
Proof.
  intros tys tl f M k F s st hp j ws old ins s' st' Inst.
  rewrite proved_lib_no_ins in Inst. discriminate.
Qed.

Lemma proved_pinsrows_frameF : pinsrows_frameF proved_lib.
Proof.
  intros tys tl f M k F s st hp j ws old ins s' st' Inst.
  rewrite proved_lib_no_ins in Inst. discriminate.
Qed.

(** No library or expression-simulation premise remains in these terms.
    The stronger recurrent load invariant still needs its two separately
    named obligations from GirWasmCarriedLoadReady. *)
Definition load_sound_boundary_proved :=
  GirWasmCarriedLoad.load_sound_boundary proved_lib okA proved_sime_f.

Definition load_genh_boundary_proved :=
  load_genh_boundary proved_lib okA proved_sime_f.

(** All library premises are supplied. The seven step execution premises
    remain explicit arguments; this is not unconditional step correctness. *)
Definition step_gst_sound_proved_library :=
  step_gst_sound proved_lib proved_lib_ok proved_lib_okF
    proved_pinsrows_frame proved_pinsrows_frameF.

(** The list invariant includes the complete inline extent, including
    tuple padding. It is the input consumed by arr_list_host_origin. *)
Definition load_cell_origin a b m0 hp0 t m hp src v : Prop :=
  RowOrigin.good (origin := rY a b m0 hp0 t) t m0 hp0 m src v /\
  src + msize t <= hp.

Lemma load_cells_origin_frame : forall a b m0 hp0 t m hp m' hp' p rows,
  cells (load_cell_origin a b m0 hp0 t m hp) m hp p rows ->
  hp <= hp' -> same_below hp m m' ->
  cells (load_cell_origin a b m0 hp0 t m' hp') m' hp' p rows.
Proof.
  intros a b m0 hp0 t m hp m' hp' p rows Cells Grow Same.
  eapply cells_mono; [exact (conj Same Grow) | | exact Cells].
  intros src v [Origin Bound]. split; [| lia].
  exact (load_origin_frame t (rY a b m0 hp0 t) m0 hp0 m m' hp src v
    Origin Bound Same).
Qed.

(** The block store retains its byte-copy postcondition, which blk_ok's
    value-only postcondition intentionally does not expose. *)
Lemma blk_row_origin_wp : forall M run kp k tys i z s st src v hp
    a b m0 hp0 (Q : state -> list val -> Prop),
  nth_error (s_locals s) kp = Some (V32 (Z.of_N hp)) ->
  step M run i s (V32 (Z.of_N hp) :: st) =
    ONormal s (V32 z :: V32 (Z.of_N hp) :: st) -> (0 <= z < 2 ^ 32)%Z ->
  lslice (s_locals s) k (nflat (tab_ty tys)) = [V32 src] ->
  rflat (mem_bytes (s_mem s)) hp (tab_ty tys) [V32 src] v ->
  load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s)) hp (Z.to_N src) v ->
  arena (s_globals s) (s_mem s) (hp + (payload + msize (tab_ty tys))) ->
  (forall m', mem_pages m' = mem_pages (s_mem s) ->
    same_below hp (mem_bytes (s_mem s)) (mem_bytes m') ->
    ld (mem_bytes m') hp 4 = z ->
    rmem (mem_bytes m') (hp + (payload + msize (tab_ty tys)))
      (tab_ty tys) (hp + payload) v ->
    load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes m')
      (hp + (payload + msize (tab_ty tys))) (hp + payload) v ->
    Q (with_mem s m') (V32 (Z.of_N hp) :: st)) ->
  wp M run ([ILocalGet kp; i; IStore I32 None 0] ++
    store_at kp payload (tab_ty tys) k ++ [ILocalGet kp]) s st Q.
Proof.
  intros M run kp k tys i z [ls g m] st src v hp a b m0 hp0 Q
    Kp Push Zrng Slice Value [Origin Bound] Arena Post.
  cbn [s_locals s_globals s_mem] in *.
  pose proof Arena as (tail & Globals & Size & Low & U32 & Pages).
  unfold payload in *. cbn [app].
  apply wp_lget with (w := V32 (Z.of_N hp)); [exact Kp |].
  apply wp_cons. rewrite Push.
  apply wp_store32; [lia | cbn [s_mem]; rewrite N2Z.id; lia |].
  rewrite N2Z.id, N.add_0_r.
  set (m1 := mk_mem (write_bytes (mem_bytes m) hp (le_bytes 4 (wrap I32 z))) (mem_pages m)).
  assert (Same : same_below hp (mem_bytes m) (mem_bytes m1)).
  { intros x Hx. apply write_bytes_out. left. exact Hx. }
  assert (Value1 : rflat (mem_bytes m1) hp (tab_ty tys) [V32 src] v).
  { eapply rflat_mono; [exact (conj Same (N.le_refl hp)) | exact Value]. }
  assert (Origin1 : RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 (mem_bytes m1) (Z.to_N src) v).
  { exact (load_origin_frame _ _ _ _ _ _ _ _ _ Origin Bound Same). }
  rewrite <- app_nil_r with (l := store_at kp 8 (tab_ty tys) k ++ [ILocalGet kp]),
    <- app_assoc. cbn [app]. apply wp_app.
  eapply store_at_cont with (p := hp) (lim := hp + (8 + msize (tab_ty tys)))
    (hp := hp) (v := v) (ws := [V32 src]).
  - exact Kp.
  - exact Slice.
  - exact Value1.
  - lia.
  - cbn [with_mem s_mem]. unfold m1, mem_size in *. cbn [mem_pages]. lia.
  - exact U32.
  - intros m' Pg Out Bytes. cbn [with_mem s_mem s_locals] in *.
    apply wp_lget with (w := V32 (Z.of_N hp)); [exact Kp |]. apply wp_nil.
    change (Q (with_mem (mk_state ls g m) m') (V32 (Z.of_N hp) :: st)).
    apply Post.
    + rewrite Pg. reflexivity.
    + intros x Hx. rewrite Out by lia. apply Same, Hx.
    + rewrite (ld_ext _ (mem_bytes m1)) by (intros x Hx; apply Out; lia).
      unfold m1. cbn [mem_bytes]. rewrite ld_write.
      rewrite (WasmPrims.wrap_small z Zrng).
      apply Z.mod_small. cbn. lia.
    + eapply rmem_bytes with (hp := hp); [exact Value1 | | | | | exact Bytes].
      * intros x Hx. apply Out. lia.
      * lia.
      * lia.
      * lia.
    + split; [| lia]. eapply RowOrigin.good_copy; [exact Origin1 |].
      assert (Src : (0 <= src < 2 ^ 32)%Z).
      { destruct v; cbn [tab_ty rflat] in Value; try contradiction. exact (proj1 Value). }
      cbn [tab_ty fbytes] in Bytes.
      rewrite (WasmPrims.wrap_small src Src) in Bytes.
      exact (read_sh _ _ _ _ _ Bytes).
Qed.

Print Assumptions load_cells_origin_frame.
Print Assumptions blk_row_origin_wp.

Theorem mk_cell_row_origin_wp : forall tys c mk c',
  mk_cell (tab_ty tys) c = (mk, c') ->
  forall M F s st hp cE src v q a b m0 hp0,
    ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflat (mem_bytes (s_mem s)) hp (tab_ty tys) [V32 src] v ->
    load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s)) hp (Z.to_N src) v ->
    (0 <= q < 2 ^ 32)%Z ->
    wp M (exec F M) mk s (V32 q :: V32 src :: st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (List.length (c_locals c)) hp s hp' s' /\
        st' = V32 (Z.of_N hp) :: st /\ 8 <= hp /\ hp < 2 ^ 32 /\
        hp + payload + msize (tab_ty tys) <= hp' /\
        ld (mem_bytes (s_mem s')) hp 4 = q /\
        rmem (mem_bytes (s_mem s')) hp' (tab_ty tys) (hp + payload) v /\
        load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s')) hp'
          (hp + payload) v).
Proof.
  intros tys c mk c' H. unfold mk_cell, fresh, fresh_vt in H.
  cbn [fst snd c_locals c_data c_insts] in H. injection H as <- <-.
  set (c0 := mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c)).
  set (c1 := mk_cst (c_locals c0 ++ flat (tab_ty tys)) (c_data c0) (c_insts c0)).
  assert (X1 : ext c0 c1) by apply ext_fresh.
  assert (X2 : ext c1 (mk_cst (c_locals c1 ++ [I32]) (c_data c1) (c_insts c1)))
    by apply ext_fresh.
  intros M F s st hp cE src v q a b m0 hp0 He Alloc Types A Value Origin Qrng.
  assert (He1 : ext c1 cE) by exact (ext_trans _ _ _ X2 He).
  assert (He0 : ext c0 cE) by exact (ext_trans _ _ _ X1 He1).
  destruct (fresh_vt_at (s_locals s) c I32 cE Types He0) as [w0 [Ew0 Tw0]].
  assert (Hk0 : (List.length (c_locals c) < List.length (s_locals s))%nat)
    by (apply nth_error_Some; congruence).
  assert (Lc0 : List.length (c_locals c0) = S (List.length (c_locals c)))
    by (unfold c0; cbn [c_locals]; rewrite length_app; cbn; lia).
  assert (Lc1 : List.length (c_locals c1) =
      (List.length (c_locals c0) + nflat (tab_ty tys))%nat)
    by (unfold c1, nflat; cbn [c_locals]; rewrite length_app; reflexivity).
  apply wp_lset with (w := w0); [exact Ew0 | exact Tw0 |].
  set (s0 := with_locals s (lset (s_locals s) (List.length (c_locals c)) [V32 q])).
  assert (T0 : map typeof (s_locals s0) = c_locals cE).
  { unfold s0. cbn [s_locals with_locals].
    rewrite (typeof_lset _ _ _ w0 Ew0) by (rewrite Tw0; reflexivity). exact Types. }
  destruct (fresh_at (s_locals s0) c0 (flat (tab_ty tys)) cE T0 He1) as [Lk Tk].
  match goal with |- wp _ _ _ _ _ ?Post =>
    change (wp M (exec F M)
      (set_vars (List.length (c_locals c0)) (nflat (tab_ty tys)) ++
       alloc_into (payload + msize (tab_ty tys)) (List.length (c_locals c1)) ++
       [ILocalGet (List.length (c_locals c1)); ILocalGet (List.length (c_locals c));
        IStore I32 None 0] ++
       store_at (List.length (c_locals c1)) payload (tab_ty tys) (List.length (c_locals c0)) ++
       [ILocalGet (List.length (c_locals c1))]) s0 (rev [V32 src] ++ st) Post)
  end.
  apply wp_app.
  apply (wp_bind M (exec F M) (nflat (tab_ty tys)) (List.length (c_locals c0))
    [V32 src] s0 st).
  - reflexivity.
  - exact Lk.
  - unfold nflat. rewrite Tk. reflexivity.
  - intros ls1 T1 O1 Slice.
    destruct (fresh_vt_at ls1 c1 I32 cE ltac:(rewrite T1; exact T0) He) as [w [Ew Tw]].
    assert (Hk1 : (List.length (c_locals c1) < List.length ls1)%nat)
      by (apply nth_error_Some; congruence).
    assert (Eq1 : nth_error ls1 (List.length (c_locals c)) = Some (V32 q)).
    { rewrite O1 by lia. unfold s0. cbn [s_locals with_locals].
      apply nth_error_lset1_same, Hk0. }
    apply wp_app. eapply alloc_into_wp; [exact Alloc | exact A | exact Ew | exact Tw |].
    intros s2 Locals A2 Tail Same.
    eapply blk_row_origin_wp with (z := q) (src := src) (v := v) (hp := hp)
      (a := a) (b := b) (m0 := m0) (hp0 := hp0).
    + rewrite Locals. apply nth_error_lset1_same. exact Hk1.
    + apply step_lget. rewrite Locals, nth_error_lset1_other by (exact Hk1 || lia).
      exact Eq1.
    + exact Qrng.
    + rewrite Locals. rewrite (lslice_frame (List.length (c_locals c1)) ls1);
        [exact Slice | apply frame_lset; [lia | exact Hk1] | lia].
    + eapply rflat_mono; [exact (conj Same (N.le_refl hp)) | exact Value].
    + destruct Origin as [Origin Bound]. split; [| exact Bound].
      exact (load_origin_frame _ _ _ _ _ _ _ _ _ Origin Bound Same).
    + exact A2.
    + intros m' Pages Frame Next Row Copy. cbn [s_locals s_globals s_mem with_locals with_mem] in *.
      pose proof A as (tail & Globals & Size & Low & U32 & Pg).
      split.
      * rewrite Locals, (typeof_lset ls1 _ _ w Ew) by (rewrite Tw; reflexivity).
        rewrite T1. exact T0.
      * exists (hp + (payload + msize (tab_ty tys))). split.
        -- split; [| split; [| split]].
           ++ intros i Hi. cbn [s_locals with_mem].
              rewrite Locals, nth_error_lset1_other by (exact Hk1 || lia).
              rewrite O1 by lia. unfold s0. cbn [s_locals with_locals].
              apply nth_error_lset1_other; [exact Hk0 | lia].
           ++ cbn [s_globals with_mem with_locals]. rewrite Tail. reflexivity.
           ++ eapply arena_pages; [exact A2 | exact Pages].
           ++ split; [intros x Hx; rewrite Frame by exact Hx; apply Same, Hx | lia].
        -- split; [reflexivity |]. split; [exact Low |]. split; [exact U32 |].
           split; [lia |]. split; [exact Next |]. split; [exact Row | exact Copy].
Qed.

(** A complete cons step for the origin invariant used by the reverse
    enc_rows fold. Tail links and prior payloads survive the allocation. *)
Theorem mk_cell_host_cells_wp : forall tys c mk c',
  mk_cell (tab_ty tys) c = (mk, c') ->
  forall M F s st hp cE src v q rows a b m0 hp0,
    ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
    rflat (mem_bytes (s_mem s)) hp (tab_ty tys) [V32 src] v ->
    load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s)) hp (Z.to_N src) v ->
    (0 <= q < 2 ^ 32)%Z ->
    cells (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s)) hp)
      (mem_bytes (s_mem s)) hp (Z.to_N q) rows ->
    wp M (exec F M) mk s (V32 q :: V32 src :: st) (fun s' st' =>
      map typeof (s_locals s') = c_locals cE /\
      exists hp', grown (List.length (c_locals c)) hp s hp' s' /\
        st' = V32 (Z.of_N hp) :: st /\
        cells (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s')) hp')
          (mem_bytes (s_mem s')) hp' hp (v :: rows)).
Proof.
  intros tys c mk c' Comp M F s st hp cE src v q rows a b m0 hp0
    Ext Alloc Types A Value Origin Qrng Cells.
  eapply wp_mono; [| exact (mk_cell_row_origin_wp tys c mk c' Comp
    M F s st hp cE src v q a b m0 hp0 Ext Alloc Types A Value Origin Qrng)].
  intros s' st' (Types' & hp' & Grown & Stack & Low & U32 & Bound & Next & Row & Copy).
  split; [exact Types' |]. exists hp'. split; [exact Grown |]. split; [exact Stack |].
  cbn [cells]. split; [lia |]. split; [unfold inb; lia |]. split; [exact Copy |].
  unfold ldN. rewrite Next.
  destruct Grown as (_ & _ & _ & Same & Grow).
  exact (load_cells_origin_frame a b m0 hp0 (tab_ty tys) _ hp _ hp' (Z.to_N q) rows
    Cells Grow Same).
Qed.

Print Assumptions mk_cell_row_origin_wp.
Print Assumptions mk_cell_host_cells_wp.

(** The emitted reverse loop, after the input descriptor and nil
    accumulator have been installed. The body is precisely the raw-row
    address load, PRowEnc (no instructions), and XCons/mk_cell. *)
Definition load_rows_body tys kp kn kc ke ka mk :=
  [ILocalGet kp; ILocalGet kn; IConst I32 (Z.of_N (msize (tab_ty tys)));
   IBin I32 BMul; IBin I32 BAdd; ILocalSet kc] ++
  load_at kc 0 (YRaw tys) ++
  [ILocalSet ke; ILocalGet ke; ILocalGet ka] ++ mk ++ [ILocalSet ka].

Theorem load_rows_loop_origin : forall tys c mk c' kp kn kc ke ka n,
  mk_cell (tab_ty tys) c = (mk, c') ->
  (n <= kp < kn)%nat -> (kn < kc < ke)%nat ->
  (ke < ka < List.length (c_locals c))%nat ->
  forall M F cE s st hp a b m0 hp0 p rows,
    ext c' cE -> nth_error (wm_funcs M) 0 = Some alloc ->
    map typeof (s_locals s) = c_locals cE ->
    (forall k, In k [kp; kn; kc; ke; ka] -> nth_error (c_locals cE) k = Some I32) ->
    arena (s_globals s) (s_mem s) hp ->
    hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
    (0 <= p < 2 ^ 32)%Z ->
    Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length rows) <= hp0 ->
    (Z.of_nat (List.length rows) < 2 ^ 32)%Z ->
    elems (rY a b m0 hp0 (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N p) rows ->
    lv s kp (V32 p) -> lv s kn (V32 (Z.of_nat (List.length rows))) -> lv s ka (V32 0) ->
    wp M (exec F M)
      [loop ([ILocalGet kn; IEqz I32; IBrIf 1;
              ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn] ++
             load_rows_body tys kp kn kc ke ka mk ++ [IBr 0]); ILocalGet ka]
      s st (fun s' st' => map typeof (s_locals s') = c_locals cE /\
        exists hp' q, grown n hp s hp' s' /\ st' = V32 q :: st /\
          (0 <= q < 2 ^ 32)%Z /\
          cells (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s')) hp')
            (mem_bytes (s_mem s')) hp' (Z.to_N q) rows).
Proof.
  intros tys c mk c' kp kn kc ke ka n Comp Order1 Order2 Order3
    M F cE s st hp a b m0 hp0 p rows Ext Alloc Types Scratch Arena Grow0 Same0
    Prng Bound Count Sources Kp Kn Ka.
  set (nr := List.length rows) in *.
  set (Inv := fun j s' => exists hp' q,
    map typeof (s_locals s') = c_locals cE /\ grown n hp s hp' s' /\
    lv s' kp (V32 p) /\ lv s' ka (V32 q) /\ (0 <= q < 2 ^ 32)%Z /\
    cells (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s')) hp')
      (mem_bytes (s_mem s')) hp' (Z.to_N q) (skipn (nr - j) rows)).
  apply (wp_down_loop M kn nr (load_rows_body tys kp kn kc ke ka mk) Inv
    F s st [ILocalGet ka] _ Count).
  - intros F' j sx Hj (hx & q & Tx & Gx & Kpx & Kax & Qrng & Cells) Knx.
    set (ix := (nr - S j)%nat).
    destruct (nth_error rows ix) as [v|] eqn:Ev;
      [| apply nth_error_None in Ev; unfold ix, nr in *; lia].
    set (src := (p + Z.of_nat ix * Z.of_N (msize (tab_ty tys)))%Z).
    assert (Ix : (ix < List.length rows)%nat) by (apply nth_error_Some; congruence).
    assert (Off : N.of_nat ix * msize (tab_ty tys) + msize (tab_ty tys) <=
        msize (tab_ty tys) * N.of_nat (List.length rows)).
    { rewrite <- N.mul_succ_l, N.mul_comm. apply N.mul_le_mono_l. lia. }
    pose proof (grown_arena _ _ _ _ _ Gx) as Ax.
    destruct Ax as (tail & Globals & Size & Low & U32 & Pg).
    assert (Grow : hp <= hx) by exact (proj2 (proj2 (proj2 (proj2 Gx)))).
    assert (SrcRange : (0 <= src < 2 ^ 32)%Z) by (unfold src; lia).
    assert (SrcN : Z.to_N src = Z.to_N p + N.of_nat ix * msize (tab_ty tys))
      by (unfold src; lia).
    assert (SrcBound : Z.to_N src + msize (tab_ty tys) <= hp0) by (rewrite SrcN; lia).
    assert (SameHost : same_below hp0 m0 (mem_bytes (s_mem sx))).
    { intros x Hx. rewrite (proj1 (proj2 (proj2 (proj2 Gx)))) by lia. apply Same0, Hx. }
    assert (HostRow : rY a b m0 hp0 (tab_ty tys) (Z.to_N src) v).
    { rewrite SrcN. exact (elems_nth _ _ _ _ _ _ Sources Ev). }
    assert (Source : load_cell_origin a b m0 hp0 (tab_ty tys)
        (mem_bytes (s_mem sx)) hx (Z.to_N src) v).
    { split; [| lia]. eapply load_origin_frame; [| exact SrcBound | exact SameHost].
      apply RowOrigin.good_self; [exact (rY_rmem _ _ _ _ _ _ _ HostRow) | exact HostRow]. }
    assert (Value : rflat (mem_bytes (s_mem sx)) hx (tab_ty tys) [V32 src] v).
    { pose proof (rY_rmem _ _ _ _ _ _ _ HostRow) as R.
      pose proof (rmem_mono (tab_ty tys) m0 (mem_bytes (s_mem sx)) hp0 hx
        (Z.to_N src) v (conj SameHost (N.le_trans _ _ _ Grow0 Grow)) R) as R'.
      destruct v; cbn [tab_ty rY] in HostRow; try contradiction.
      split; [exact SrcRange | exact R']. }
    set (s1 := setl sx kn (V32 (Z.of_nat ix))).
    assert (T1 : map typeof (s_locals s1) = c_locals cE).
    { apply (typeof_setl' _ _ _ _ _ Knx); [reflexivity | exact Tx]. }
    assert (G1 : grown n hp s hx s1).
    { eapply grown_then_setl; [exact Gx | lia | exact Knx]. }
    assert (Kp1 : lv s1 kp (V32 p)).
    { apply lv_setl_ne; [exact Kpx | lia | eapply lv_length; exact Knx]. }
    assert (Kn1 : lv s1 kn (V32 (Z.of_nat ix))) by (eapply lv_setl_same; exact Knx).
    destruct (ltyp s1 _ kc I32 T1 (Scratch kc ltac:(cbn; auto))) as (wc & Kc & Tc).
    unfold load_rows_body.
    apply (wp_elem_addr M _ kp kn kc p (Z.of_nat ix) (Z.of_N (msize (tab_ty tys)))
      wc _ s1 [] _ Kp1 Kn1 Kc Tc SrcRange).
    fold src. set (s2 := setl s1 kc (V32 src)).
    assert (T2 : map typeof (s_locals s2) = c_locals cE).
    { apply (typeof_setl' _ _ _ _ _ Kc); [rewrite Tc; reflexivity | exact T1]. }
    assert (G2 : grown n hp s hx s2).
    { eapply grown_then_setl; [exact G1 | lia | exact Kc]. }
    assert (Ks2 : lv s2 kc (V32 src)) by (eapply lv_setl_same; exact Kc).
    cbn [load_at app].
    apply wp_lget with (w := V32 src); [exact Ks2 |].
    apply wp_cons. cbn [step exec_basic mkval].
    apply wp_cons. cbn [step exec_basic as_t eval_bin mkval].
    rewrite Z.add_0_r, !wrap_wrap, wrap32_small by exact SrcRange.
    destruct (ltyp s2 _ ke I32 T2 (Scratch ke ltac:(cbn; auto))) as (we & Ke & Te).
    apply (wp_lset' M _ ke _ s2 [] _ (V32 src) we Ke ltac:(rewrite Te; reflexivity)).
    set (s3 := setl s2 ke (V32 src)).
    assert (T3 : map typeof (s_locals s3) = c_locals cE).
    { apply (typeof_setl' _ _ _ _ _ Ke); [rewrite Te; reflexivity | exact T2]. }
    assert (G3 : grown n hp s hx s3).
    { eapply grown_then_setl; [exact G2 | lia | exact Ke]. }
    assert (Ke3 : lv s3 ke (V32 src)) by (eapply lv_setl_same; exact Ke).
    assert (Ka3 : lv s3 ka (V32 q)).
    { unfold s3, s2, s1. repeat (apply lv_setl_ne; [| lia | eapply lv_length; eassumption]). exact Kax. }
    assert (Kp3 : lv s3 kp (V32 p)).
    { unfold s3, s2. repeat (apply lv_setl_ne; [| lia | eapply lv_length; eassumption]). exact Kpx. }
    assert (Kn3 : lv s3 kn (V32 (Z.of_nat ix))).
    { unfold s3, s2. repeat (apply lv_setl_ne; [| lia | eapply lv_length; eassumption]). exact Kn1. }
    apply wp_lget with (w := V32 src); [exact Ke3 |].
    apply wp_lget with (w := V32 q); [exact Ka3 |].
    apply wp_app. eapply wp_mono; [| exact (mk_cell_host_cells_wp tys c mk c' Comp
      M F' s3 [] hx cE src v q (skipn (nr - j) rows) a b m0 hp0 Ext Alloc T3
      (grown_arena _ _ _ _ _ G3) Value Source Qrng Cells)].
    intros s4 st4 (T4 & h4 & G4 & -> & Cells4).
    assert (Ka4 : lv s4 ka (V32 q)) by (eapply lv_frame; [exact (proj1 G4) | lia | exact Ka3]).
    apply (wp_lset' M _ ka [] s4 [] _ (V32 (Z.of_N hx)) (V32 q) Ka4 eq_refl).
    apply wp_nil. split.
    + exists h4, (Z.of_N hx). split.
      * apply (typeof_setl' _ _ _ _ _ Ka4); [reflexivity | exact T4].
      * split; [eapply grown_then_setl; [eapply (grown_trans n (List.length (c_locals c))); [lia | exact G3 | exact G4] | lia | exact Ka4] |].
        split.
        -- apply lv_setl_ne; [eapply lv_frame; [exact (proj1 G4) | lia | exact Kp3] | lia | eapply lv_length; exact Ka4].
        -- split; [eapply lv_setl_same; exact Ka4 |]. split; [lia |].
           rewrite N2Z.id. change (cells
             (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s4)) h4)
             (mem_bytes (s_mem s4)) h4 hx (skipn (nr - S j) rows)).
           fold ix. rewrite (GirProof.skipn_nth rows ix Ix).
           assert (Nval : nth ix rows GU = v) by (apply List.nth_error_nth; exact Ev).
           rewrite Nval.
           replace (S ix) with (nr - j)%nat by (unfold ix; lia). exact Cells4.
    + apply lv_setl_ne; [eapply lv_frame; [exact (proj1 G4) | lia | exact Kn3] | lia | eapply lv_length; exact Ka4].
  - exists hp, 0%Z. split; [exact Types |]. split; [apply grown_refl, Arena |].
    split; [exact Kp |]. split; [exact Ka |]. split; [lia |].
    rewrite Nat.sub_0_r. unfold nr. rewrite skipn_all. reflexivity.
  - exact Kn.
  - intros sf (hf & q & Tf & Gf & Kpf & Kaf & Qrng & Cells).
    apply wp_lget with (w := V32 q); [exact Kaf |]. apply wp_nil.
    split; [exact Tf |]. exists hf, q. split; [exact Gf |]. split; [reflexivity |].
    split; [exact Qrng |]. rewrite Nat.sub_diag in Cells. exact Cells.
Qed.

Print Assumptions load_rows_loop_origin.

Print Assumptions proved_arr_list_instance.
Print Assumptions proved_arr_list_instance_inv.
Print Assumptions proved_pinsrows_frame.
Print Assumptions proved_pinsrows_frameF.
Print Assumptions load_genh_sound_proved.
Print Assumptions load_sound_foot_proved.
Print Assumptions load_sound_boundary_proved.
Print Assumptions load_genh_boundary_proved.
Print Assumptions dump_sound_proved.
Print Assumptions step_gst_sound_proved_library.
