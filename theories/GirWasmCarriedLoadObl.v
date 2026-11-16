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
  step_gst_sound proved_lib (GirWasmLibCongr.lib_ok_ni_of _ _ proved_lib_ok) (GirWasmLibCongr.lib_okF_ni_of _ _ proved_lib_okF)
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

Timeout 300 Print Assumptions load_cells_origin_frame.
Timeout 300 Print Assumptions blk_row_origin_wp.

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

Timeout 300 Print Assumptions mk_cell_row_origin_wp.
Timeout 300 Print Assumptions mk_cell_host_cells_wp.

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

Timeout 300 Print Assumptions load_rows_loop_origin.

Definition load_rows_cbody (c : cst) :=
  mk_cst (c_locals c ++ [I32; I32; I32; I32; I32]) (c_data c) (c_insts c).

Definition load_rows_code tys loc c :=
  let n := List.length (c_locals c) in
  let '(mk, _) := mk_cell (tab_ty tys) (load_rows_cbody c) in
  get_vars loc 2 ++
  [ILocalSet (S n); ILocalSet n; IConst I32 0; ILocalSet (n + 4);
   loop ([ILocalGet (S n); IEqz I32; IBrIf 1;
          ILocalGet (S n); IConst I32 1; IBin I32 BSub; ILocalSet (S n)] ++
         load_rows_body tys n (S n) (n + 2) (n + 3) (n + 4) mk ++ [IBr 0]);
   ILocalGet (n + 4)].

Lemma load_join_self : forall t, join t t = Some t.
Proof.
  induction t as [| | | | |ts IHts|ta tb IHa IHb|te IH|te IH|te IH|te IH|tys]
    using gty_ind'; cbn [join]; try reflexivity.
  - assert (E : join_list join ts ts = Some ts).
    { induction IHts as [|t ts Ht Hts IH]; cbn [join_list]; [reflexivity |].
      rewrite Ht, IH. reflexivity. }
    rewrite E. reflexivity.
  - rewrite IHa, IHb. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
  - rewrite gty_eqb_refl. reflexivity.
  - rewrite tys_eqb_refl. reflexivity.
Qed.

Lemma load_raw_tuple_size : forall tys, msize (YRaw tys) = msize (tab_ty tys).
Proof.
  intros tys. unfold tab_ty. cbn [msize]. f_equal. unfold ty_end.
  generalize 0 as off. induction tys as [|t ts IH]; intros off; cbn [map fold_left]; [reflexivity |].
  rewrite GirWasmRow.talign_eq, GirWasmRow.msize_eq. apply IH.
Qed.

Lemma load_rows_compile : forall L db Gs Rs i tys loc c,
  nth_error Gs i = Some (YV (YRaw tys), loc) ->
  cexp L db Gs Rs (GirGen.enc_rows i tys) c =
    Some (YL (tab_ty tys), load_rows_code tys loc c,
      snd (mk_cell (tab_ty tys) (load_rows_cbody c))).
Proof.
  intros L db Gs Rs i tys loc c Gi.
  assert (J0 : join (tab_ty tys) YBot = Some (tab_ty tys)) by reflexivity.
  assert (J1 : join (YL YBot) (YL (tab_ty tys)) = Some (YL (tab_ty tys))) by reflexivity.
  assert (Sub0 : sub (YL (tab_ty tys)) (YL YBot) = false) by reflexivity.
  assert (Sub1 : sub (YL YBot) (YL (tab_ty tys)) = true).
  { unfold sub. rewrite J1, gty_eqb_refl. reflexivity. }
  assert (Sub2 : sub (YL (tab_ty tys)) (YL (tab_ty tys)) = true).
  { unfold sub. rewrite load_join_self, gty_eqb_refl. reflexivity. }
  cbn [GirGen.enc_rows cexp]. unfold memo_body. rewrite Gi.
  cbv beta iota zeta delta [GirWasm.uses Nat.eqb orb nth_error
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd].
  unfold cprim, cprim0. cbn [reads_tables existsb gty_eqb andb].
  rewrite tys_eqb_refl.
  cbv beta iota zeta delta [orb andb option_map fst4 GirWasm.is_scalar negb
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd
    nth_error existsb].
  cbn [max_iter acc_fix elem option_map fst4].
  fold (tab_ty tys).
  repeat first [rewrite J0 | rewrite J1 | rewrite Sub0 | rewrite Sub1 | rewrite Sub2
    | rewrite load_join_self
    | progress cbv beta iota zeta delta [mk_cell GirWasm.fresh_vt GirWasm.fresh
        GirWasm.flat c_locals c_data c_insts fst snd option_map fst4 elem] ].
  rewrite load_raw_tuple_size.
  unfold load_rows_code, load_rows_cbody, load_rows_body.
  cbn [mk_cell fresh fresh_vt c_locals c_data c_insts flat nflat tab_ty fst snd loop].
  rewrite !app_nil_r, <- !app_assoc.
  rewrite !length_app. cbn [List.length app].
  destruct c as [ls ds insts].
  cbv beta iota zeta delta [nflat flat tab_ty get_vars set_vars c_locals c_data c_insts loop].
  cbn [List.map List.seq List.app Nat.add].
  rewrite ?Nat.add_1_r.
  reflexivity.
Qed.

Lemma load_rows_compile_mismatch : forall L db Gs Rs i tys its loc c,
  nth_error Gs i = Some (YV (YRaw its), loc) -> tys_eqb tys its = false ->
  cexp L db Gs Rs (GirGen.enc_rows i tys) c = None.
Proof.
  intros L db Gs Rs i tys its loc c Gi Ne.
  cbn [GirGen.enc_rows cexp]. unfold memo_body. rewrite Gi.
  cbv beta iota zeta delta [GirWasm.uses Nat.eqb orb nth_error
    GirWasm.fresh_vt GirWasm.fresh GirWasm.flat c_locals c_data c_insts fst snd].
  unfold cprim, cprim0. cbn [reads_tables existsb gty_eqb andb].
  rewrite Ne. reflexivity.
Qed.

Lemma load_rows_compile_inv : forall L db Gs Rs i tys its loc c t code c',
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp L db Gs Rs (GirGen.enc_rows i tys) c = Some (t, code, c') ->
  tys = its /\ t = YL (tab_ty tys) /\ code = load_rows_code tys loc c /\
  c' = snd (mk_cell (tab_ty tys) (load_rows_cbody c)).
Proof.
  intros L db Gs Rs i tys its loc c t code c' Gi Comp.
  destruct (tys_eqb tys its) eqn:Eq.
  - apply tys_eqb_eq in Eq. subst its.
    rewrite (load_rows_compile L db Gs Rs i tys loc c Gi) in Comp.
    injection Comp as <- <- <-. auto.
  - rewrite (load_rows_compile_mismatch L db Gs Rs i tys its loc c Gi Eq) in Comp.
    discriminate.
Qed.

Timeout 300 Print Assumptions load_join_self.
Timeout 300 Print Assumptions load_raw_tuple_size.
Timeout 300 Print Assumptions load_rows_compile.
Timeout 300 Print Assumptions load_rows_compile_mismatch.
Timeout 300 Print Assumptions load_rows_compile_inv.

(** The compiler's whole enc_rows fragment, including descriptor setup
    and the nil accumulator, now carries the host-origin invariant. *)
Theorem load_rows_code_origin_wp : forall tys loc c M F cE s st hp
    a b m0 hp0 p rows,
  ext (snd (mk_cell (tab_ty tys) (load_rows_cbody c))) cE ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (0 <= p < 2 ^ 32)%Z ->
  Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length rows) <= hp0 ->
  (Z.of_nat (List.length rows) < 2 ^ 32)%Z ->
  elems (rY a b m0 hp0 (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N p) rows ->
  lv s loc (V32 p) -> lv s (S loc) (V32 (Z.of_nat (List.length rows))) ->
  wp M (exec F M) (load_rows_code tys loc c) s st (fun s' st' =>
    map typeof (s_locals s') = c_locals cE /\
    exists hp' q, grown (List.length (c_locals c)) hp s hp' s' /\
      st' = V32 q :: st /\ (0 <= q < 2 ^ 32)%Z /\
      cells (load_cell_origin a b m0 hp0 (tab_ty tys) (mem_bytes (s_mem s')) hp')
        (mem_bytes (s_mem s')) hp' (Z.to_N q) rows).
Proof.
  intros tys loc c M F cE s st hp a b m0 hp0 p rows Ext Alloc Types Arena
    Grow Same Prng Bound Count Sources P Cnt.
  destruct (mk_cell (tab_ty tys) (load_rows_cbody c)) as [mk cc] eqn:Cell.
  cbn [snd] in Ext.
  pose proof (proj1 (mk_cell_ok _ _ _ _ Cell)) as X.
  assert (Xbody : ext (load_rows_cbody c) cE) by (eapply ext_trans; [exact X | exact Ext]).
  set (n := List.length (c_locals c)).
  assert (Scratch : forall k, (n <= k < n + 5)%nat -> nth_error (c_locals cE) k = Some I32).
  { destruct Xbody as [[suffix Locals] _]. intros k Hk. rewrite Locals.
    rewrite nth_error_app1 by (unfold load_rows_cbody; cbn [c_locals]; rewrite length_app; cbn; lia).
    unfold load_rows_cbody. cbn [c_locals].
    rewrite nth_error_app2 by lia. fold n.
    destruct (k - n)%nat as [|[|[|[|[|i]]]]] eqn:Ek; try reflexivity; lia. }
  unfold load_rows_code. rewrite Cell. fold n.
  cbn [get_vars List.seq List.map app]. rewrite ?Nat.add_0_r, ?Nat.add_1_r.
  apply wp_lget with (w := V32 p); [exact P |].
  apply wp_lget with (w := V32 (Z.of_nat (List.length rows))); [exact Cnt |].
  destruct (ltyp s _ (S n) I32 Types (Scratch (S n) ltac:(lia))) as (wn & Kn & Tn).
  apply (wp_lset' M _ (S n) _ s _ _ (V32 (Z.of_nat (List.length rows))) wn Kn ltac:(rewrite Tn; reflexivity)).
  set (s1 := setl s (S n) (V32 (Z.of_nat (List.length rows)))).
  assert (T1 : map typeof (s_locals s1) = c_locals cE).
  { apply (typeof_setl' _ _ _ _ _ Kn); [rewrite Tn; reflexivity | exact Types]. }
  assert (G1 : grown n hp s hp s1) by (eapply grown_setl; [exact Arena | lia | exact Kn]).
  destruct (ltyp s1 _ n I32 T1 (Scratch n ltac:(lia))) as (wp0 & Kp0 & Tp).
  apply (wp_lset' M _ n _ s1 _ _ (V32 p) wp0 Kp0 ltac:(rewrite Tp; reflexivity)).
  set (s2 := setl s1 n (V32 p)).
  assert (T2 : map typeof (s_locals s2) = c_locals cE).
  { apply (typeof_setl' _ _ _ _ _ Kp0); [rewrite Tp; reflexivity | exact T1]. }
  assert (G2 : grown n hp s hp s2) by (eapply grown_then_setl; [exact G1 | lia | exact Kp0]).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  destruct (ltyp s2 _ (n + 4) I32 T2 (Scratch (n + 4)%nat ltac:(lia))) as (wa & Ka & Ta).
  apply (wp_lset' M _ (n + 4) _ s2 st _ (V32 0) wa Ka ltac:(rewrite Ta; reflexivity)).
  set (s3 := setl s2 (n + 4) (V32 0)).
  assert (T3 : map typeof (s_locals s3) = c_locals cE).
  { apply (typeof_setl' _ _ _ _ _ Ka); [rewrite Ta; reflexivity | exact T2]. }
  assert (G3 : grown n hp s hp s3) by (eapply grown_then_setl; [exact G2 | lia | exact Ka]).
  eapply wp_mono; [| apply (load_rows_loop_origin tys (load_rows_cbody c) mk cc
    n (S n) (n + 2) (n + 3) (n + 4) n Cell ltac:(lia) ltac:(lia)
    ltac:(unfold load_rows_cbody, n; cbn [c_locals]; rewrite length_app; cbn; lia)
    M F cE s3 st hp a b m0 hp0 p rows Ext Alloc T3)].
  - intros s' st' (Types' & hp' & q & Grown & Stack & Qrng & Cells).
    split; [exact Types' |]. exists hp', q.
    split; [exact (grown_trans n n _ _ _ _ _ _ (Nat.le_refl n) G3 Grown) |]. auto.
  - intros k Hin. apply Scratch. cbn in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[]]]]]]; lia.
  - exact (grown_arena _ _ _ _ _ G3).
  - exact Grow.
  - exact Same.
  - exact Prng.
  - exact Bound.
  - exact Count.
  - exact Sources.
  - apply lv_setl_ne; [eapply lv_setl_same; exact Kp0 | lia | eapply lv_length; exact Ka].
  - apply lv_setl_ne; [apply lv_setl_ne; [eapply lv_setl_same; exact Kn | lia | eapply lv_length; exact Kp0] | lia | eapply lv_length; exact Ka].
  - eapply lv_setl_same. exact Ka.
Qed.

Timeout 300 Print Assumptions load_rows_code_origin_wp.

Lemma load_cell_origin_value : forall a b m0 hp0 t m hp dst v,
  WasmRowFoot.inline_tree t = true -> hp0 <= hp -> same_below hp0 m0 m ->
  load_cell_origin a b m0 hp0 t m hp dst v -> rmem m hp t dst v.
Proof.
  intros a b m0 hp0 t m hp dst v Inline Grow Same [(src & R & Origin & Copy) Bound].
  apply (rY_rmem t hp0 hp0).
  eapply rY_inline_reloc_out; [exact Same | exact Grow | exact Inline | | exact Copy | exact Bound |].
  - exact (rmem_rY_below t hp0 hp0 m0 hp0 src v (N.le_refl _) R).
  - unfold outs. intros x Hx. lia.
Qed.

Lemma load_cells_origin_values : forall a b m0 hp0 t m hp p rows,
  WasmRowFoot.inline_tree t = true -> hp0 <= hp -> same_below hp0 m0 m ->
  cells (load_cell_origin a b m0 hp0 t m hp) m hp p rows ->
  cells (rmem m hp t) m hp p rows.
Proof.
  intros a b m0 hp0 t m hp p rows Inline Grow Same Cells.
  eapply cells_mono; [apply mono_refl | | exact Cells].
  intros dst v Origin. exact (load_cell_origin_value a b m0 hp0 t m hp dst v Inline Grow Same Origin).
Qed.

(** A successful concrete list-PArr call consumes the invariant returned
    by the compiled enc_rows fragment; no second value invariant is needed. *)
Theorem load_arr_list_call : forall M te k locs tail m hp pl rows st F s' st'
    a b m0 hp0 rt f,
  pl_inst proved_lib PArr [YL te] = Some (rt, f) ->
  nth_error (wm_funcs M) 0 = Some alloc -> nth_error (wm_funcs M) k = Some f ->
  arena (V32 (Z.of_N hp) :: tail) m hp -> (0 <= pl < 2 ^ 32)%Z ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes m) ->
  cells (load_cell_origin a b m0 hp0 te (mem_bytes m) hp)
    (mem_bytes m) hp (Z.to_N pl) rows ->
  step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: tail) m)
    (V32 pl :: st) = ONormal s' st' ->
  exists hp' p cnt,
    s_locals s' = locs /\ s_globals s' = V32 (Z.of_N hp') :: tail /\
    st' = V32 cnt :: V32 p :: st /\ arena (s_globals s') (s_mem s') hp' /\ hp <= hp' /\
    same_below hp (mem_bytes m) (mem_bytes (s_mem s')) /\
    rflat (mem_bytes (s_mem s')) hp' (YA te) [V32 p; V32 cnt] (GA rows) /\
    hp <= Z.to_N p /\ Z.to_N p + msize te * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good (origin := rY a b m0 hp0 te) te m0 hp0
      (mem_bytes (s_mem s'))) (msize te) (Z.to_N p) rows.
Proof.
  intros M te k locs tail m hp pl rows st F s' st' a b m0 hp0 rt f
    Inst Alloc Fn Arena Prng Grow Same Cells Run.
  destruct (proved_arr_list_instance_inv te rt f Inst) as (Ready & -> & ->).
  pose proof (proj1 (arr_list_ready_spec te Ready)) as Inline.
  exact (arr_list_host_origin M te k locs tail m hp pl rows st F s' st' a b m0 hp0
    Ready Alloc Fn Arena Prng
    (load_cells_origin_values a b m0 hp0 te (mem_bytes m) hp (Z.to_N pl) rows
      Inline Grow Same Cells) Cells Run).
Qed.

(** Conversion of the host's raw array supplies the tuple sources used
    above, at exactly the same addresses and with the same stride. *)
Lemma load_raw_array_sources : forall tys a b m hp p facts,
  elems (rY a b m hp (YRaw tys)) (msize (YRaw tys)) p
    (map GirWasmTick.raw_row_of facts) ->
  exists rows, List.length rows = List.length facts /\
    elems (rY a b m hp (tab_ty tys)) (msize (tab_ty tys)) p rows /\
    Forall2 (fun vs v => exists gs, row_enc tys vs = Some gs /\ v = GT gs) facts rows.
Proof.
  intros tys a b m hp p facts. revert p.
  induction facts as [|vs facts IH]; intros p Raw; cbn [map elems] in Raw.
  - exists []. cbn. auto.
  - destruct Raw as [Head Tail].
    destruct Head as (gs & (vs' & Args & Enc) & Fields & Outside).
    cbn [GirWasmTick.raw_row_of] in Args.
    rewrite GirWasmRow.raws_map_raw in Args. injection Args as <-.
    destruct (IH _ Tail) as (rows & Len & Sources & Encoded).
    exists (GT gs :: rows). split; [cbn; lia |]. split.
    + cbn [elems]. split.
      * unfold tab_ty. cbn [rY]. apply GirWasmPrimFoot.rY_flds_ty. auto.
      * rewrite load_raw_tuple_size in Sources. exact Sources.
    + constructor; [exists gs; auto | exact Encoded].
Qed.

Timeout 300 Print Assumptions load_cell_origin_value.
Timeout 300 Print Assumptions load_cells_origin_values.
Timeout 300 Print Assumptions load_arr_list_call.
Timeout 300 Print Assumptions load_raw_array_sources.

Theorem load_rows_array_normal : forall tys loc c M F cE s st hp
    a b m0 hp0 p rows k sf stf,
  ext (snd (mk_cell (tab_ty tys) (load_rows_cbody c))) cE ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_arr_list (tab_ty tys)) ->
  arr_list_ready (tab_ty tys) = true ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (0 <= p < 2 ^ 32)%Z ->
  Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length rows) <= hp0 ->
  (Z.of_nat (List.length rows) < 2 ^ 32)%Z ->
  elems (rY a b m0 hp0 (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N p) rows ->
  lv s loc (V32 p) -> lv s (S loc) (V32 (Z.of_nat (List.length rows))) ->
  seq (step M (exec F M)) (load_rows_code tys loc c ++ [ICall k]) s st = ONormal sf stf ->
  exists call_top hp' ptr cnt,
    hp <= call_top /\ call_top <= Z.to_N ptr /\
    Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= hp' /\
    map typeof (s_locals sf) = c_locals cE /\
    grown (List.length (c_locals c)) hp s hp' sf /\
    stf = V32 cnt :: V32 ptr :: st /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (tab_ty tys)) [V32 ptr; V32 cnt] (GA rows) /\
    elems (RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 (mem_bytes (s_mem sf))) (msize (tab_ty tys)) (Z.to_N ptr) rows.
Proof.
  intros tys loc c M F cE s st hp a b m0 hp0 p rows k sf stf
    Ext Alloc Fn Ready Types Arena Grow0 Same0 Prng Bound Count Sources P Cnt Run.
  pose proof (load_rows_code_origin_wp tys loc c M F cE s st hp a b m0 hp0 p rows
    Ext Alloc Types Arena Grow0 Same0 Prng Bound Count Sources P Cnt) as RowsWP.
  rewrite seq_app in Run. unfold wp in RowsWP.
  destruct (seq (step M (exec F M)) (load_rows_code tys loc c) s st)
    as [s1 st1| | | |] eqn:RowsRun; try discriminate.
  destruct RowsWP as (T1 & h1 & pl & G1 & -> & Plrng & Cells).
  assert (Grow1 : hp <= h1) by exact (proj2 (proj2 (proj2 (proj2 G1)))).
  assert (HostSame : same_below hp0 m0 (mem_bytes (s_mem s1))).
  { intros x Hx. rewrite (proj1 (proj2 (proj2 (proj2 G1)))) by lia. apply Same0, Hx. }
  pose proof (grown_arena _ _ _ _ _ G1) as Arena1.
  destruct Arena1 as (tail & Globals & Rest).
  destruct s1 as [ls1 gs1 m1]. cbn [s_globals] in Globals. subst gs1.
  assert (A1 : arena (V32 (Z.of_N h1) :: tail) m1 h1) by (exists tail; auto).
  cbn [seq] in Run.
  destruct (step M (exec F M) (ICall k) (mk_state ls1 (V32 (Z.of_N h1) :: tail) m1)
    (V32 pl :: st)) as [s2 st2| | | |] eqn:Call; try discriminate.
  injection Run as <- <-.
  destruct (load_arr_list_call M (tab_ty tys) k ls1 tail m1 h1 pl rows st F s2 st2
    a b m0 hp0 (YA (tab_ty tys)) (f_arr_list (tab_ty tys))
    (proved_arr_list_instance _ Ready) Alloc Fn A1 Plrng (N.le_trans _ _ _ Grow0 Grow1)
    HostSame Cells Call)
    as (h2 & ptr & cnt & Locals & Globs & Stack & A2 & Grow2 & Same2 & Values & Fresh & End & Copies).
  exists h1, h2, ptr, cnt. split; [exact Grow1 |]. split; [exact Fresh |]. split; [exact End |].
  split; [rewrite Locals; exact T1 |]. split.
  - destruct G1 as (Frame1 & Tail1 & Ar1 & FrameMem1 & Le1).
    split; [rewrite Locals; exact Frame1 |]. split; [rewrite Globs; exact Tail1 |].
    split; [exact A2 |]. split; [| lia].
    intros x Hx. rewrite Same2 by lia. apply FrameMem1, Hx.
  - split; [exact Stack |]. split; [exact Values | exact Copies].
Qed.

(** Successful proved_lib compilation supplies every concrete PArr fact
    needed above, including readiness and the actual module function. *)
Theorem load_enc_array_normal : forall db Gs Rs i tys its loc c rt code c'
    M F cE s st hp a b m0 hp0 p rows sf stf,
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp proved_lib db Gs Rs (XPrim PArr [GirGen.enc_rows i tys]) c = Some (rt, code, c') ->
  ext c' cE -> mod_ok proved_lib M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (0 <= p < 2 ^ 32)%Z ->
  Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length rows) <= hp0 ->
  (Z.of_nat (List.length rows) < 2 ^ 32)%Z ->
  elems (rY a b m0 hp0 (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N p) rows ->
  lv s loc (V32 p) -> lv s (S loc) (V32 (Z.of_nat (List.length rows))) ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  tys = its /\ rt = YA (tab_ty tys) /\
  exists call_top hp' ptr cnt,
    hp <= call_top /\ call_top <= Z.to_N ptr /\
    Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= hp' /\
    map typeof (s_locals sf) = c_locals cE /\
    grown (List.length (c_locals c)) hp s hp' sf /\
    stf = V32 cnt :: V32 ptr :: st /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (tab_ty tys)) [V32 ptr; V32 cnt] (GA rows) /\
    elems (RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 (mem_bytes (s_mem sf))) (msize (tab_ty tys)) (Z.to_N ptr) rows.
Proof.
  intros db Gs Rs i tys its loc c rt code c' M F cE s st hp a b m0 hp0 p rows sf stf
    Gi Comp Ext Mod Types Arena Grow Same Prng Bound Count Sources P Cnt Run.
  rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
  destruct (cexp proved_lib db Gs Rs (GirGen.enc_rows i tys) c)
    as [[[tl cl] cc]|] eqn:Enc; cbn [GirGen.obind] in Comp; [| discriminate].
  destruct (load_rows_compile_inv proved_lib db Gs Rs i tys its loc c tl cl cc Gi Enc)
    as (-> & -> & -> & ->).
  unfold cprim, cprim0, lib_call in Comp.
  cbn [reads_tables existsb gty_eqb andb proved_lib pl_inst proved_inst] in Comp.
  destruct (arr_list_ready (tab_ty its)) eqn:Ready; [| discriminate].
  cbn [GirGen.obind] in Comp. injection Comp as <- <- <-.
  rewrite ?app_nil_r in Run.
  split; [reflexivity |]. split; [reflexivity |].
  eapply load_rows_array_normal; try eassumption.
  - eapply ext_trans; [| exact Ext]. unfold add_inst. apply ext_inst.
  - exact (mod_ok_alloc _ _ _ Mod).
  - exact (mod_ok_inst proved_lib M _ (f_arr_list (tab_ty its)) cE Mod Ext).
  - exact Run.
Qed.

(** The same for any library whose list-PArr instance on a table's row
    type is the proved [f_arr_list] ([schema_ok] says for which schemas:
    all of them at proved_lib, the flat ones at proved_lib_st). *)
Definition arr_list_instances (L : prim_lib) (schema_ok : list ty -> Prop) : Prop :=
  forall its rt f, schema_ok its ->
    pl_inst L PArr [YL (tab_ty its)] = Some (rt, f) ->
    arr_list_ready (tab_ty its) = true /\ rt = YA (tab_ty its) /\ f = f_arr_list (tab_ty its).

Theorem load_enc_array_normal_lib : forall L schema_ok, arr_list_instances L schema_ok ->
  forall db Gs Rs i tys its loc c rt code c'
    M F cE s st hp a b m0 hp0 p rows sf stf,
  schema_ok its ->
  nth_error Gs i = Some (YV (YRaw its), loc) ->
  cexp L db Gs Rs (XPrim PArr [GirGen.enc_rows i tys]) c = Some (rt, code, c') ->
  ext c' cE -> mod_ok L M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  hp0 <= hp -> same_below hp0 m0 (mem_bytes (s_mem s)) ->
  (0 <= p < 2 ^ 32)%Z ->
  Z.to_N p + msize (tab_ty tys) * N.of_nat (List.length rows) <= hp0 ->
  (Z.of_nat (List.length rows) < 2 ^ 32)%Z ->
  elems (rY a b m0 hp0 (tab_ty tys)) (msize (tab_ty tys)) (Z.to_N p) rows ->
  lv s loc (V32 p) -> lv s (S loc) (V32 (Z.of_nat (List.length rows))) ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  tys = its /\ rt = YA (tab_ty tys) /\
  exists call_top hp' ptr cnt,
    hp <= call_top /\ call_top <= Z.to_N ptr /\
    Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= hp' /\
    map typeof (s_locals sf) = c_locals cE /\
    grown (List.length (c_locals c)) hp s hp' sf /\
    stf = V32 cnt :: V32 ptr :: st /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (tab_ty tys)) [V32 ptr; V32 cnt] (GA rows) /\
    elems (RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 (mem_bytes (s_mem sf))) (msize (tab_ty tys)) (Z.to_N ptr) rows.
Proof.
  intros L schema_ok HL db Gs Rs i tys its loc c rt code c' M F cE s st hp a b m0 hp0 p rows sf stf
    Ok Gi Comp Ext Mod Types Arena Grow Same Prng Bound Count Sources P Cnt Run.
  rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
  destruct (cexp L db Gs Rs (GirGen.enc_rows i tys) c)
    as [[[tl cl] cc]|] eqn:Enc; cbn [GirGen.obind] in Comp; [| discriminate].
  destruct (load_rows_compile_inv L db Gs Rs i tys its loc c tl cl cc Gi Enc)
    as (-> & -> & -> & ->).
  unfold cprim, cprim0, lib_call in Comp.
  cbn [reads_tables existsb gty_eqb andb] in Comp.
  destruct (pl_inst L PArr [YL (tab_ty its)]) as [[rt0 f0]|] eqn:Inst; [| discriminate].
  destruct (HL its rt0 f0 Ok Inst) as (Ready & -> & ->).
  cbn [GirGen.obind] in Comp. injection Comp as <- <- <-.
  rewrite ?app_nil_r in Run.
  split; [reflexivity |]. split; [reflexivity |].
  eapply load_rows_array_normal; try eassumption.
  - eapply ext_trans; [| exact Ext]. unfold add_inst. apply ext_inst.
  - exact (mod_ok_alloc _ _ _ Mod).
  - exact (mod_ok_inst L M _ (f_arr_list (tab_ty its)) cE Mod Ext).
  - exact Run.
Qed.

Lemma proved_arr_list_instances : arr_list_instances proved_lib (fun _ => True).
Proof. intros its rt f _ Inst. exact (proved_arr_list_instance_inv _ _ _ Inst). Qed.

Timeout 300 Print Assumptions load_rows_array_normal.
Timeout 300 Print Assumptions load_enc_array_normal.
Timeout 300 Print Assumptions load_enc_array_normal_lib.
Timeout 300 Print Assumptions proved_arr_list_instances.

Timeout 300 Print Assumptions proved_arr_list_instance.
Timeout 300 Print Assumptions proved_arr_list_instance_inv.
Timeout 300 Print Assumptions proved_pinsrows_frame.
Timeout 300 Print Assumptions proved_pinsrows_frameF.
Timeout 300 Print Assumptions load_genh_sound_proved.
Timeout 300 Print Assumptions load_sound_foot_proved.
Timeout 300 Print Assumptions load_sound_boundary_proved.
Timeout 300 Print Assumptions load_genh_boundary_proved.
Timeout 300 Print Assumptions dump_sound_proved.
Timeout 300 Print Assumptions step_gst_sound_proved_library.
