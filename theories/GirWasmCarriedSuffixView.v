(** * The carried step's suffix when a next table may be its own carried rows

    [GirWasmCarriedSuffixTab.step_suffix_save_tab_fr] takes every next
    table to be an array allocated during the step ([prefix_tables]: at or
    above the arena's top at the entry). A step that keeps a table
    unchanged ([GirSkipW.genw]: a skipped stratum's heads, a state
    relation whose next rules read nothing that changed) returns an array
    view of the table's own carried rows instead: its descriptor is the
    header's row pointer and count at the step's start, its rows are the
    carried buffer, below global 1. Here the same theorem with each next
    table either fresh or such a view ([tab_src]), the rest of the
    provenance as before ([prefix_tables_v]; [prefix_tables_v_of]: the
    old hypothesis gives it). What the keep needs of a view (its capacity
    below global 1, outside the headers and apart from the static data;
    its strings ending at or below global 1) comes from the carried
    invariant at the step's start and the frame of the code before the
    suffix ([GirWasmCarriedStepV.prefix_mem_frame]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import GirWasmKeepViewObl Types Order Expr Rules Plan Gir GirGen GirFrame WasmSub WasmCodec GirWasm GirWasmProof
  GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  GirWasmFoot GirWasmFootSim GirWasmFootCons GirWasmFootAll GirWasmFootUnion GirWasmFootOut GirWasmLibFoot
  GirWasmCarried GirWasmCarriedImg GirWasmCarriedInput GirWasmCarriedOwn GirWasmCarriedEntry GirWasmCarriedPrefix
  GirWasmCarriedScanValue GirWasmCarriedStepObl GirWasmCarriedKeepMem GirWasmCarriedKeepTrack GirWasmCarriedKeepRun
  GirWasmCarriedStep GirWasmCarriedTail GirWasmFootOutCode GirWasmCarriedProvedSuffix
  GirWasmCarriedLib GirWasmCons GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmWrites GirWasmCarriedCounts
  GirWasmCarriedHdr GirWasmCarriedLoad GirWasmCarriedLoadOwn GirWasmCarriedLayout GirWasmCarriedFoot
  GirProof GirWasmCarriedLoadClose GirWasmFootMem GirWasmCarriedRowPatch GirWasmCarriedScan
  WasmLib WasmLibFoot GirWasmCarriedProvedStep GirWasmCarriedSuffixTab GirWasmCarriedStepV
  WasmLibStFoot GirWasmCarriedStateful GirWasmCarriedStateShape GirWasmCarriedStateOutputs.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** Where a next table's rows are *)

(** Table [k]'s array (descriptor [pt], [ct]) was allocated during the
    step, or is the table's own rows at the step's start: the header's row
    pointer and count. *)
Definition tab_src (q : step_input) (k : nat) (pt ct : Z) : Prop :=
  si_hp q <= Z.to_N pt \/
  (Z.to_N pt = cbuf (mem_bytes (si_mem q)) k /\ ct = ld (mem_bytes (si_mem q)) (tab_hdr k + 4) 4).

(** [prefix_tables] with [tab_src] for the freshness of each array. *)
Definition prefix_tables_v (q : step_input) (p : carried_step_plan) (G vs : list gv) (ws : list val)
    (s : state) (hp : N) : Prop :=
  forall k tk pt ct v, tab_arr q p G s k tk pt ct v ->
    tab_src q k pt ct /\ cap_hi tk pt ct <= hp /\
    (forall k' tk' pt' ct' v', k' <> k -> tab_arr q p G s k' tk' pt' ct' v' ->
       outs (Z.to_N pt) (cap_hi tk pt ct) (Z.to_N pt') (cap_hi tk' pt' ct' - Z.to_N pt') /\
       fsY (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (YA (tab_ty tk')) [V32 pt'; V32 ct'] v') /\
    arr_payloads_out (mem_bytes (s_mem s)) tk pt ct (List.length (rows_of v)) /\
    fsYs (Z.to_N pt) (cap_hi tk pt ct) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs.

Lemma prefix_tables_v_of : forall q p G vs ws s hp,
  prefix_tables q p G vs ws s hp -> prefix_tables_v q p G vs ws s hp.
Proof.
  intros q p G vs ws s hp H k tk pt ct v T.
  destruct (H k tk pt ct v T) as (Lo & Rest). split; [left; exact Lo | exact Rest].
Qed.

Lemma outs_len : forall a b p k k', k' <= k -> outs a b p k -> outs a b p k'.
Proof. intros a b p k k' Le H x Lx Hx. apply H; lia. Qed.

(** [tab_final] with only the header below the top (a view's rows may be
    anywhere outside the headers). *)
Lemma tab_final_v : forall nt k tk pt ct v m me mf hp hpf a c,
  forallb flat_col tk = true -> (k < nt)%nat -> heap_base nt <= hp ->
  hp <= hpf -> hpf < 2 ^ 32 ->
  same_below hp m me -> agree_out tab_base (heap_base nt) hpf me mf ->
  ldN mf (tab_hdr k) = Z.to_N pt -> ld mf (tab_hdr k + 4) 4 = ct -> ld mf (tab_hdr k + 8) 4 = ct ->
  fsY tab_base (heap_base nt) m hp (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  fsY a c m hp (YA (tab_ty tk)) [V32 pt; V32 ct] v ->
  ctabF a c mf hpf k tk (rows_of v).
Proof.
  intros nt k tk pt ct v m me mf hp hpf a c Fl Kn Hb Le H32 Sb Ag E0 E4 E8 FH FX.
  assert (Mo : mono m me hp hpf) by (split; [exact Sb | exact Le]).
  apply (load_array_headerF a c me mf hpf nt k tk pt ct (rows_of v) Fl); try assumption.
  - pose proof (tab_hdr_le (S k) nt ltac:(lia)) as Lh. rewrite tab_hdr_S in Lh. unfold heap_base in Hb. lia.
  - apply fsY_ya_rows. exact (fsY_mono _ _ _ _ _ _ _ _ _ Mo FH).
  - apply fsY_ya_rows. exact (fsY_mono _ _ _ _ _ _ _ _ _ Mo FX).
Qed.

(** [tab_final_payloads] with the array's rows outside the headers. *)
Lemma tab_final_payloads_v : forall nt k tk pt ct v m me mf hp hpf,
  (k < nt)%nat -> outs tab_base (heap_base nt) (Z.to_N pt) (cap_hi tk pt ct - Z.to_N pt) ->
  cap_hi tk pt ct <= hp -> hp <= hpf ->
  same_below hp m me -> agree_out tab_base (heap_base nt) hpf me mf ->
  ldN mf (tab_hdr k) = Z.to_N pt -> ld mf (tab_hdr k + 8) 4 = ct ->
  ctabF tab_base (heap_base nt) mf hpf k tk (rows_of v) ->
  arr_payloads_out m tk pt ct (List.length (rows_of v)) ->
  ins_payloads_out mf k tk (List.length (rows_of v)).
Proof.
  intros nt k tk pt ct v m me mf hp hpf Kn Opt Hhi Le Sb Ag E0 E8 CH Pay i o x Hi Ho. cbv zeta. intros Hx Hw.
  unfold ins_write in Hw.
  pose proof (ctabF_fld_bound _ _ _ _ _ _ _ i o CH Hi Ho) as [_ Fb]. unfold fld, cend, cbuf in Fb.
  rewrite E0, E8 in Fb.
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ i o CH Hi Ho) as [Oh _]. cbv zeta in Oh.
  rewrite E0 in Hx, Hw, Oh.
  replace (Z.to_N pt + msize (tab_ty tk) * N.of_nat i + o) with (Z.to_N pt + N.of_nat i * msize (tab_ty tk) + o)
    in Hx by lia.
  set (a := Z.to_N pt + N.of_nat i * msize (tab_ty tk) + o) in *.
  assert (Same : forall y, a <= y < a + 8 -> mf y = m y).
  { intros y Hy.
    assert (Out : y < tab_base \/ heap_base nt <= y).
    { apply (Opt y); [unfold a in Hy; lia | unfold cap_hi; unfold a in Hy; lia]. }
    rewrite (Ag y ltac:(unfold cap_hi in Hhi; lia) Out). apply Sb. unfold cap_hi in Hhi. lia. }
  assert (E1 : ldN mf a = ldN m a) by (unfold ldN; f_equal; apply ld_ext; intros y Hy; apply Same; lia).
  assert (E2 : ld mf (a + 4) 4 = ld m (a + 4) 4) by (apply ld_ext; intros y Hy; apply Same; lia).
  rewrite E1, E2 in Hx. rewrite E1, E2 in Oh.
  assert (Ea : a = Z.to_N pt + msize (tab_ty tk) * N.of_nat i + o) by (unfold a; lia).
  pose proof (Pay i o x Hi Ho) as P. cbv zeta in P. rewrite <- Ea in P. specialize (P Hx).
  destruct Hw as [Hh | Hc].
  - destruct (Oh x ltac:(lia) ltac:(lia)); unfold heap_base, tab_hdr, tab_base in *; lia.
  - rewrite E8 in Hc. unfold cap_hi in P. lia.
Qed.

(** A view's capacity lies within the table's step-start capacity. *)
Lemma view_cap : forall m0 lim k tk rs pt ct,
  ctab m0 lim k tk rs -> Z.to_N pt = cbuf m0 k -> ct = ld m0 (tab_hdr k + 4) 4 ->
  ct = Z.of_nat (List.length rs) /\ cap_hi tk pt ct <= cend m0 k tk /\ cend m0 k tk <= lim.
Proof.
  intros m0 lim k tk rs pt ct C Ep Ec.
  pose proof (ctab_buffer_bound _ _ _ _ _ C) as Bb.
  destruct (ctab_count _ _ _ _ _ C) as [_ Cn].
  pose proof C as C'. unfold ctab in C'. cbn [rflat] in C'. rewrite N2Z.id in C'.
  destruct C' as [_ [_ [_ [Hcap _]]]].
  rewrite Cn in Ec. subst ct. split; [reflexivity |]. split; [| exact Bb].
  unfold cap_hi, cend. rewrite <- Ep, ZN_nat.
  assert (Le : N.of_nat (List.length rs) <= Z.to_N (ld m0 (tab_hdr k + 8) 4)) by lia.
  pose proof (N.mul_le_mono_l _ _ (msize (tab_ty tk)) Le). lia.
Qed.

(** A view's strings end at or below global 1: its cells were not
    written since the step's start, when the carried invariant had them
    so. *)
Lemma view_lwf1 : forall (sts : list (list ty)) (g1 hpe : N) (m0 m : N -> byte) k tk rk,
  ctabF tab_base (heap_base (List.length sts)) m0 g1 k tk rk -> g1 <= hpe ->
  cbuf m k = cbuf m0 k ->
  (forall x, x < hpe -> (x < tab_base \/ heap_base (List.length sts) <= x) -> m x = m0 x) ->
  lwf1 g1 m k tk (List.length rk).
Proof.
  intros sts g1 hpe m0 m k tk rk CT Le Cb FR i o Hi Ho _.
  assert (Fl : fld m k tk i o = fld m0 k tk i o) by (unfold fld; rewrite Cb; reflexivity).
  destruct (ctabF_fld_bound _ _ _ _ _ _ _ _ _ CT Hi Ho) as [Fb _].
  destruct (ctabF_payload_outs _ _ _ _ _ _ _ _ _ CT Hi Ho) as [_ Fo]. cbv zeta in Fo.
  change (ldN m0 (tab_hdr k) + N.of_nat i * msize (tab_ty tk) + o) with (fld m0 k tk i o) in Fo.
  assert (Same : forall y, fld m0 k tk i o <= y < fld m0 k tk i o + 8 -> m y = m0 y).
  { intros y Hy. apply FR; [lia |]. destruct (Fo y ltac:(lia) ltac:(lia)); [left | right]; lia. }
  unfold pend. rewrite Fl.
  rewrite (ld_ext m m0 (fld m0 k tk i o + 4) 4) by (intros y Hy; apply Same; lia).
  unfold ldN. rewrite (ld_ext m m0 (fld m0 k tk i o) 4) by (intros y Hy; apply Same; lia).
  exact (ctabF_pend _ _ _ _ _ _ _ _ _ CT Hi Ho).
Qed.

Timeout 300 Print Assumptions prefix_tables_v_of.
Timeout 300 Print Assumptions tab_final_v.
Timeout 300 Print Assumptions tab_final_payloads_v.
Timeout 300 Print Assumptions view_cap.
Timeout 300 Print Assumptions view_lwf1.

(** ** The suffix *)

Section ViewSuffix.
Variable L : prim_lib.
Hypothesis library_values : lib_ok alloc L.
Hypothesis library_footprints : lib_okF alloc L.
(** Instance contract: no in-place insertion instance. *)
Hypothesis insertion_none : no_insertion L.
(** The generator ([GirWasmCarriedStep.step_pre_by]). *)
Variable gen : nat -> prog -> option gcodec.
Variable rep : nat -> prog -> ctabs -> db -> Prop.
(** Generated step: every next table is an array (a fresh one or a
    view of the carried table). *)
Hypothesis step_tables_arrays : forall q p, step_pre_by gen rep L q -> plan_static L q p -> forallb isYA (cp_tgs p) = true.
(** The prefix's provenance at its end ([prefix_tables_v]): each array
    was allocated during the step or is its table's own step-start rows;
    the arrays are apart, and no other value's or output's representation
    lies in them. *)
Hypothesis step_prefix_tables_v : forall q p F s st hp G vs ws, step_pre_by gen rep L q -> plan_static L q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

(** [step_suffix_save_tab_fr] from [prefix_tables_v]: the suffix's
    boundary and its frame. *)
Theorem step_suffix_save_view_fr :
  forall q p F s st, step_pre_by gen rep L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    (st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s') /\ suffix_frame q s s').
Proof.
  intros q p F s st Pre Static Prefix Reach.
  change (wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st
    (fun s' st' => suffix_post q p s' st' /\ suffix_frame q s s')).
  destruct (prefix_frame_tab L q p F s st library_values library_footprints Pre Static Reach)
    as (L0 & Gtl & hpx & Ehpx & Lhpx).
  pose proof (cp_c_pos _ _ _ Static) as Lc.
  destruct Prefix as (hp & G & vs & ws & Rd & Re & Hst & Inv & FH & FG & RH & RG & Own).
  pose proof (step_prefix_tables_v q p F s st hp G vs ws Pre Static Reach Rd Re Hst Inv) as PT.
  destruct (prefix_mem_frame L q p F s st library_values library_footprints Pre Static Reach) as [PF _].
  destruct (plan_tables_checked _ _ _ Static) as [Tty Rsz].
  pose proof (step_tables_arrays q p Pre Static) as Arr.
  pose proof Static as (Fn & Params & Results & Body & Main & Tail & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps &
    Mod & Start & B & Y & FlatO & Code & DataTail).
  destruct Code as (Step & Input & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & Lts & Ltc & Esuf).
  (* the next tables: arrays of the schemas, read from globals *)
  assert (Ttc : forall k t tk, nth_error tc k = Some t -> nth_error (si_sts q) k = Some tk -> t = YA (tab_ty tk)).
  { intros k t tk Et Ek. rewrite <- Tg in Et.
    destruct (tab_type_ok_nth _ _ _ _ _ Tty ltac:(rewrite Tg; exact Ltc) Et Ek) as [-> | ->]; [reflexivity |].
    exfalso. rewrite forallb_forall in Arr. specialize (Arr _ (nth_error_In _ _ Et)). discriminate Arr. }
  assert (IsT : forallb is_tab_ty tc = true).
  { apply forallb_forall. intros t Ht. apply In_nth_error in Ht as [k Ek].
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc k t tk Ek Es). reflexivity. }
  destruct (tables_globs L _ (cp_Gs p) (cp_tables p) (cp_c2 p) tc cc cx insertion_none Tail Ec IsT) as [gl Egl].
  pose proof Ec as Ec'. rewrite Egl in Ec'.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Ec') as (Ecx & Lgl & kks & Lkk & Fk & Ecc).
  subst cx cc.
  (* the scratch locals: all after the record's *)
  pose proof (mk_record_ext _ _ _ _ Em) as Xcr.
  assert (Xc1 : ext (cp_c p) (cp_c1 p)) by exact (cdefs_ext_okA L library_values _ _ _ _ _ _ _ Hd Defs).
  assert (X12 : ext (cp_c1 p) (cp_c2 p)) by exact (cexps_ext_okA L library_values _ _ _ _ _ _ _ _ He Exps).
  assert (Xc2 : ext (cp_c p) (cp_c2 p)) by exact (ext_trans _ _ _ Xc1 X12).
  set (n := List.length (c_locals cr)).
  assert (Ln : (1 <= n)%nat) by (pose proof (ext_length _ _ Xc2); pose proof (ext_length _ _ Xcr); unfold n; lia).
  destruct (fresh_vt_eq _ _ _ _ E3) as [Ekr L3]. destruct (fresh_vt_eq _ _ _ _ E4) as [Ekf L4].
  destruct (rows_epi_inv _ _ _ _ _ _ _ E5) as (OkO & Ekh & L5 & Eepi).
  destruct (fresh_vt_eq _ _ _ _ E6) as [Ekp L6]. destruct (fresh_vt_eq _ _ _ _ E7) as [Eke L7].
  destruct (fresh_vt_eq _ _ _ _ E8) as [Eks L8]. destruct (fresh_vt_eq _ _ _ _ E9) as [Ekl L9].
  destruct (fresh_vt_eq _ _ _ _ E10) as [Ekd L10]. destruct (fresh_kq_eq _ _ _ _ _ E11) as [Ekq L11]. apply (f_equal c_locals) in L11. cbn [c_locals] in L11.
  assert (LcE : c_locals (cp_cE p) = c_locals cr ++
    [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] ++ (if si_v q then repeat I32 (List.length (si_sts q)) else [])).
  { rewrite L11, L10, L9, L8, L7, L6, L5, L4, L3. rewrite <- !app_assoc. reflexivity. }
  assert (Len3 : List.length (c_locals c3) = (n + 1)%nat) by (rewrite L3, length_app; reflexivity).
  assert (Len4 : List.length (c_locals c4) = (n + 2)%nat) by (rewrite L4, length_app, Len3; cbn; lia).
  assert (Len5 : List.length (c_locals c5) = (n + 9)%nat) by (rewrite L5, length_app, Len4; cbn; lia).
  assert (Len6 : List.length (c_locals c6) = (n + 10)%nat) by (rewrite L6, length_app, Len5; cbn; lia).
  assert (Len7 : List.length (c_locals c7) = (n + 11)%nat) by (rewrite L7, length_app, Len6; cbn; lia).
  assert (Len8 : List.length (c_locals c8) = (n + 12)%nat) by (rewrite L8, length_app, Len7; cbn; lia).
  assert (Len9 : List.length (c_locals c9) = (n + 13)%nat) by (rewrite L9, length_app, Len8; cbn; lia).
  assert (Len10 : List.length (c_locals c10) = (n + 14)%nat) by (rewrite L10, length_app, Len9; cbn; lia).
  rewrite Len3 in Ekf. rewrite Len4 in Ekh. rewrite Len5 in Ekp. rewrite Len6 in Eke. rewrite Len7 in Eks.
  rewrite Len8 in Ekl. rewrite Len9 in Ekd. rewrite Len10 in Ekq. fold n in Ekr.
  assert (TyE : forall i t, nth_error [I32; I32; I32; I32; I32; I32; I32; I64; I64; I32; I32; I32; I32; I32; I32] i = Some t ->
    nth_error (c_locals (cp_cE p)) (n + i) = Some t).
  { intros i t Ei. rewrite LcE, nth_error_app2 by (unfold n; lia). unfold n. rewrite Nat.add_comm, Nat.add_sub. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ei. }
  assert (Xr : ext cr (cp_cE p)).
  { pose proof (fresh_vt_ext _ _ _ _ E3) as Y3. pose proof (fresh_vt_ext _ _ _ _ E4) as Y4.
    pose proof (rows_epi_ext _ _ _ _ _ _ _ E5) as Y5. pose proof (fresh_vt_ext _ _ _ _ E6) as Y6.
    pose proof (fresh_vt_ext _ _ _ _ E7) as Y7. pose proof (fresh_vt_ext _ _ _ _ E8) as Y8.
    pose proof (fresh_vt_ext _ _ _ _ E9) as Y9. pose proof (fresh_vt_ext _ _ _ _ E10) as Y10.
    pose proof (fresh_kq_ext _ _ _ _ _ E11) as Y11.
    exact (ext_trans _ _ _ Y3 (ext_trans _ _ _ Y4 (ext_trans _ _ _ Y5 (ext_trans _ _ _ Y6
      (ext_trans _ _ _ Y7 (ext_trans _ _ _ Y8 (ext_trans _ _ _ Y9 (ext_trans _ _ _ Y10 Y11)))))))). }
  assert (Tkr : nth_error (c_locals (cp_cE p)) kr = Some I32)
    by (rewrite Ekr, <- (Nat.add_0_r n); exact (TyE 0%nat I32 eq_refl)).
  assert (Tkf : nth_error (c_locals (cp_cE p)) (cp_kf p) = Some I32) by (rewrite Ekf; exact (TyE 1%nat I32 eq_refl)).
  assert (Tkh : nth_error (c_locals (cp_cE p)) (cp_kh p) = Some I32) by (rewrite Ekh; exact (TyE 2%nat I32 eq_refl)).
  assert (Tkp : nth_error (c_locals (cp_cE p)) (cp_kp p) = Some I32) by (rewrite Ekp; exact (TyE 9%nat I32 eq_refl)).
  assert (Tke : nth_error (c_locals (cp_cE p)) (cp_ke p) = Some I32) by (rewrite Eke; exact (TyE 10%nat I32 eq_refl)).
  assert (Tks : nth_error (c_locals (cp_cE p)) (cp_kscan p) = Some I32) by (rewrite Eks; exact (TyE 11%nat I32 eq_refl)).
  assert (Tkl : nth_error (c_locals (cp_cE p)) (cp_kl p) = Some I32) by (rewrite Ekl; exact (TyE 12%nat I32 eq_refl)).
  assert (Tkd : nth_error (c_locals (cp_cE p)) (cp_kd p) = Some I32) by (rewrite Ekd; exact (TyE 13%nat I32 eq_refl)).
  assert (Tkq : nth_error (c_locals (cp_cE p)) (cp_kq p) = Some I32) by (rewrite Ekq; exact (TyE 14%nat I32 eq_refl)).
  (* the prefix's state *)
  destruct Inv as (Mo & T0 & A0 & Dat0 & MG & _ & BGs & _).
  pose proof (mod_ok_alloc _ _ _ Mo) as Hf.
  pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & BoundI & GapI & _).
  assert (Ehp : hp = hpx).
  { pose proof A0 as (g0 & Eg0 & _). rewrite Eg0 in Ehpx. cbn [nth_error] in Ehpx.
    injection Ehpx as E. apply N2Z.inj in E. exact E. }
  subst hpx.
  assert (Hbase : N.of_nat (si_base q) <= hp) by (rewrite Nat2N.inj_add in BoundI; lia).
  destruct (proj1 Own) as (hs0 & g1s & ts0 & Egs & _ & Bnds & Dats & _).
  assert (Eg1 : g1s = si_top q).
  { rewrite Egs in Gtl. cbn [tl] in Gtl. injection Gtl as E _. apply N2Z.inj in E. exact E. }
  subst g1s.
  assert (HB0 : heap_base (List.length (si_sts q)) <= hp) by lia.
  pose proof A0 as (gA & EgA & HszA & H8A & H32A & PgA).
  assert (HBpos : tab_base < heap_base (List.length (si_sts q))) by (unfold heap_base, tab_hdr, tab_base; lia).
  (* each table's array at the prefix's end *)
  set (tks := combine tc kks).
  set (twss := map (fun tk => lslice (s_locals s) (snd tk) (nflat (fst tk))) tks).
  set (tvs := map (fun g => nth g G GU) gl).
  assert (Ltw : List.length twss = List.length (si_sts q)) by (unfold twss, tks; rewrite length_map, length_combine; lia).
  assert (Ltv : List.length tvs = List.length (si_sts q)) by (unfold tvs; rewrite length_map; lia).
  assert (TabK : forall k tk, nth_error (si_sts q) k = Some tk -> exists g kk pt ct v,
      nth_error gl k = Some g /\ nth_error tc k = Some (YA (tab_ty tk)) /\ nth_error kks k = Some kk /\
      nth_error (cp_Gs p) g = Some (YA (tab_ty tk), kk) /\
      nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v /\
      tab_arr q p G s k tk pt ct v /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
  { intros k tk Ek.
    assert (Kn : (k < List.length (si_sts q))%nat) by (apply nth_error_Some; congruence).
    destruct (nth_error gl k) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    destruct (nth_error tc k) as [t|] eqn:Et; [| apply nth_error_None in Et; lia].
    destruct (nth_error kks k) as [kk|] eqn:Ekk; [| apply nth_error_None in Ekk; lia].
    pose proof (Ttc k t tk Et Ek) as ->.
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' tc kks k _ kk Et Ekk)) as Gg. cbv beta in Gg.
    destruct (fenv_nth _ _ _ _ _ _ _ g _ FH Gg) as [v [Ev Fv]].
    destruct (fenv_nth _ _ _ _ _ _ _ g _ FG Gg) as [v' [Ev' Fv']].
    rewrite Ev in Ev'. injection Ev' as <-.
    cbn [fst snd] in Fv, Fv'.
    assert (Nf : nflat (YA (tab_ty tk)) = 2%nat) by reflexivity. rewrite Nf in Fv, Fv'.
    assert (Shape : exists pt ct, lslice (s_locals s) kk 2 = [V32 pt; V32 ct]).
    { pose proof (rflat_shape _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ Fv)) as Sh.
      destruct (lslice (s_locals s) kk 2) as [|[pt|pt] [|[ct|ct] [|]]]; cbn in Sh; try discriminate. eauto. }
    destruct Shape as (pt & ct & Esl). rewrite Esl in Fv, Fv'.
    exists g, kk, pt, ct, v. split; [first [reflexivity | exact Eg] |]. split; [reflexivity |]. split; [first [reflexivity | exact Ekk] |].
    split; [exact Gg |].
    split; [unfold twss, tks; rewrite nth_error_map, (nth_error_combine' tc kks k _ kk Et Ekk); cbn [option_map fst snd];
            rewrite Nf, Esl; reflexivity |].
    split; [unfold tvs; rewrite nth_error_map, Eg; cbn [option_map]; rewrite (nth_some_eq G g v GU Ev); reflexivity |].
    split; [split; [exact Ek | exists g, kk; split; [rewrite Egl, nth_error_map, Eg; reflexivity |];
            split; [exact Gg |]; split; [exact Esl | exact Ev]] |].
    split; [exact Fv | exact Fv']. }
  (* ---- the run: the tables' words onto the stack ---- *)
  rewrite Esuf. subst st.
  assert (Bk : Forall (fun tk => (snd tk + nflat (fst tk) <= List.length (s_locals s))%nat) tks).
  { assert (Lc1E : (List.length (c_locals (cp_c1 p)) <= List.length (s_locals s))%nat).
    { rewrite <- (length_map typeof (s_locals s)), T0. apply ext_length. exact (ext_trans _ _ _ X12 X2). }
    apply Forall_forall. intros [t kk] Hin. apply In_nth_error in Hin as [k Ek]. unfold tks in Ek.
    assert (Kt : (k < List.length tc)%nat) by (apply nth_error_Some_length' in Ek; rewrite length_combine in Ek; lia).
    destruct (nth_error tc k) as [t'|] eqn:Et; [| apply nth_error_None in Et; lia].
    destruct (nth_error kks k) as [kk'|] eqn:Ekk; [| apply nth_error_None in Ekk; lia].
    rewrite (nth_error_combine' tc kks k t' kk' Et Ekk) in Ek. injection Ek as <- <-.
    destruct (nth_error gl k) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    pose proof (cl_Forall2_nth _ _ _ _ _ _ Fk Eg (nth_error_combine' tc kks k _ _ Et Ekk)) as Gg. cbv beta in Gg.
    unfold mbound in BGs. rewrite Forall_forall in BGs. pose proof (BGs _ (nth_error_In _ _ Gg)) as Bg.
    cbn [fst snd] in Bg |- *. lia. }
  apply globs_wp; [exact Bk |].
  change (concat (map (fun tk : gty * nat => lslice (s_locals s) (snd tk) (nflat (fst tk))) (combine tc kks)))
    with (concat twss).
  (* ---- the record of the outputs and the arrays ---- *)
  destruct (fsYs_split _ _ _ _ _ _ _ RH) as (Ews & TyO & LvO & LsO & FOH).
  pose proof (fsYs_split _ _ _ _ _ _ _ RG) as (_ & _ & _ & _ & FOG).
  set (wso := split_ws (cp_ts p) ws) in *.
  replace (rev (concat twss) ++ rev ws) with (rev (concat (wso ++ twss)) ++ [])
    by (rewrite app_nil_r, concat_app, <- Ews, rev_app_distr; reflexivity).
  assert (OkO' : forallb out_ok (combine (cp_ts p) (si_outs q)) = true)
    by (rewrite <- (combine_app_l (cp_ts p) tc (si_outs q) Lts); exact OkO).
  assert (FbI : Forall (fun t => fb_indep t = true) (cp_ts p ++ tc)).
  { apply Forall_app. split; [exact (outs_fb _ _ Lts OkO') |].
    apply Forall_forall. intros t Ht. apply In_nth_error in Ht as [k Ek].
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc k t tk Ek Es). reflexivity. }
  assert (TyW : Forall2 (fun t w => map typeof w = flat t) (cp_ts p ++ tc) (wso ++ twss)).
  { apply Forall2_app; [exact TyO |]. apply Forall2_nth_intro; [lia |].
    intros k t w Et Ew.
    assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    destruct (TabK k tk Es) as (g & kk & pt & ct & v & _ & Et' & _ & _ & Ew' & _).
    rewrite Et in Et'. injection Et' as ->. rewrite Ew in Ew'. injection Ew' as ->. reflexivity. }
  assert (LvW : List.length (vs ++ tvs) = List.length (cp_ts p ++ tc)) by (rewrite !length_app; lia).
  assert (RfW : forall d t w v, nth_error (cp_ts p ++ tc) d = Some t -> nth_error (wso ++ twss) d = Some w ->
     nth_error (vs ++ tvs) d = Some v -> rflat (mem_bytes (s_mem s)) hp t w v).
  { intros d t w v Et Ew Ev.
    destruct (Nat.lt_ge_cases d (List.length (cp_ts p))) as [Lt | Ge].
    - rewrite nth_error_app1 in Et, Ew, Ev by lia.
      exact (fsY_rflat _ _ _ _ _ _ _ (FOH d t w v Et Ew Ev)).
    - rewrite nth_error_app2 in Et, Ew, Ev by lia.
      rewrite LsO in Ew. rewrite LvO in Ev.
      set (k := (d - List.length (cp_ts p))%nat) in *.
      assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
      destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
      destruct (TabK k tk Es) as (g & kk & pt & ct & v' & _ & Et' & _ & _ & Ew' & Ev' & _ & FHk & _).
      rewrite Et in Et'. injection Et' as ->. rewrite Ew in Ew'. injection Ew' as ->.
      rewrite Ev in Ev'. injection Ev' as ->. exact (fsY_rflat _ _ _ _ _ _ _ FHk). }
  apply wp_app.
  eapply wp_mono; [| exact (mk_record_wf (cp_ts p ++ tc) (cp_c2 p) mk cr Em (si_module q) F s [] hp (cp_cE p)
    (wso ++ twss) (vs ++ tvs) Xr Hf T0 A0 FbI TyW LvW RfW)].
  intros s1 st1 (T1 & Gr1 & -> & WF1).
  set (hp1 := hp + msize (YT (cp_ts p ++ tc))) in *.
  pose proof Gr1 as (Fr1 & Tg1 & A1 & [Mn1 Le1]).
  pose proof A1 as (gA1 & EgA1 & HszA1 & _ & H32A1 & _).
  destruct (wfields_app _ _ _ _ _ _ _ LsO WF1) as [WFo WFt].
  assert (Fe : hp + fend (cp_ts p) 0 <= hp1 /\ hp + fend (cp_ts p ++ tc) 0 <= hp1).
  { assert (U : fend (cp_ts p ++ tc) 0 <= msize (YT (cp_ts p ++ tc)))
      by (change (msize (YT (cp_ts p ++ tc))) with (up 8 (fend (cp_ts p ++ tc) 0)); apply up_ge; lia).
    rewrite fend_app in U |- *. pose proof (fend_ge tc (fend (cp_ts p) 0)). unfold hp1. lia. }
  (* ---- kr := the record; kf := 0 ---- *)
  cbn [app].
  destruct (ltyp s1 _ kr I32 T1 Tkr) as [w0 [K0 Tw0]].
  apply (wp_lset' _ _ kr _ s1 [] _ (V32 (Z.of_N hp)) w0 K0 Tw0).
  set (s2 := setl s1 kr (V32 (Z.of_N hp))).
  assert (T2 : map typeof (s_locals s2) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T1]).
  apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
  destruct (ltyp s2 _ (cp_kf p) I32 T2 Tkf) as [wf [Kf0 Twf]].
  apply (wp_lset' _ _ (cp_kf p) _ s2 [] _ (V32 0) wf Kf0 Twf).
  set (s3 := setl s2 (cp_kf p) (V32 0)).
  assert (T3 : map typeof (s_locals s3) = c_locals (cp_cE p)) by (eapply typeof_setl'; [exact Kf0 | exact Twf | exact T2]).
  (* ---- the row results' header ---- *)
  rewrite Eepi.
  replace (firstn (List.length (si_outs q)) (cp_ts p ++ tc)) with (cp_ts p)
    by (rewrite <- Lts, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r; reflexivity).
  rewrite offsets_app, outs_code_offs by (rewrite offsets_length; reflexivity).
  rewrite <- app_assoc. apply wp_app.
  destruct (ltyp s3 _ (cp_kh p) I32 T3 Tkh) as [w1 [K1 Tw1]].
  assert (A3 : arena (s_globals s3) (s_mem s3) hp1) by (unfold s3, s2; rewrite !setl_globals, !setl_mem; exact A1).
  apply (alloc_into_wp _ F s3 [] (cp_kh p) (8 * N.of_nat (List.length (si_outs q))) hp1 w1 _ Hf A3 K1 Tw1).
  intros s4 Ls4 A4 Tg4 Sb4.
  assert (Hk4 : (cp_kh p < List.length (s_locals s3))%nat) by (eapply lv_length; exact K1).
  assert (T4 : map typeof (s_locals s4) = c_locals (cp_cE p))
    by (rewrite Ls4, (typeof_lset _ _ _ w1 K1) by (rewrite Tw1; reflexivity); exact T3).
  assert (Kr4 : lv s4 kr (V32 (Z.of_N hp))).
  { unfold lv. rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekr, Ekh; lia).
    unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) kr wf Kf0) by (rewrite Ekr, Ekf; lia).
    exact (lv_setl_same _ _ _ _ K0). }
  assert (Kh4 : lv s4 (cp_kh p) (V32 (Z.of_N hp1))) by (unfold lv; rewrite Ls4; apply nth_error_lset1_same; exact Hk4).
  assert (Sb4' : same_below hp1 (mem_bytes (s_mem s1)) (mem_bytes (s_mem s4))).
  { unfold s3, s2 in Sb4. rewrite !setl_mem in Sb4. exact Sb4. }
  (* ---- every output, against any two regions below the old top ---- *)
  assert (OutRun : forall a0 b0 a1 b1, b0 <= hp -> b1 <= hp ->
    fsYs a0 b0 (mem_bytes (s_mem s)) hp (cp_ts p) ws vs -> fsYs a1 b1 (mem_bytes (s_mem s)) hp (cp_ts p) ws vs ->
    outs a0 b0 hp (fend (cp_ts p) 0) -> outs a1 b1 hp (fend (cp_ts p) 0) ->
    wp (si_module q) (exec F (si_module q))
      (outs_code kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4) (cp_kh p + 5) (cp_kh p + 6) 0
         (cp_ts p) (offsets 0 (cp_ts p)) (si_outs q)) s4 []
      (fun s' st' => st' = [] /\ exists hp5 rd5,
         oinvF a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) (si_outs q) rd5 s' hp5 /\
         all_some (map unrows_w vs) = Some rd5 /\ lv s' (cp_kh p) (V32 (Z.of_N hp1)) /\
         tl (s_globals s') = tl (s_globals s4) /\ hp1 + 8 * N.of_nat (List.length (si_outs q)) <= hp5 /\
         map typeof (s_locals s') = c_locals (cp_cE p) /\
         (forall x, (x <> cp_kh p + 1)%nat -> (x <> cp_kh p + 5)%nat -> (x <> cp_kh p + 2)%nat -> (x <> cp_kh p + 6)%nat ->
            (x <> cp_kh p + 3)%nat -> (x <> cp_kh p + 4)%nat -> nth_error (s_locals s') x = nth_error (s_locals s4) x))).
  { intros a0 b0 a1 b1 Hb0 Hb1 F0 F1 O0 O1.
    destruct (fsYs_split _ _ _ _ _ _ _ F0) as (_ & _ & _ & _ & FO0).
    destruct (fsYs_split _ _ _ _ _ _ _ F1) as (_ & _ & _ & _ & FO1).
    fold wso in FO0, FO1.
    assert (Fbo : Forall (fun t => fb_indep t = true) (cp_ts p)) by exact (outs_fb _ _ Lts OkO').
    assert (Rm : flds (rmem (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rmem _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO); try lia.
      - intros d t w v Et Ew Ev. exact (fsY_rflat _ _ _ _ _ _ _ (FOH d t w v Et Ew Ev)).
      - exact Mn1. }
    assert (Ry0 : flds (rY a0 b0 (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rY a0 b0 _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO FO0 Mn1); try lia.
      rewrite N.add_0_r, N.sub_0_r. exact O0. }
    assert (Ry1 : flds (rY a1 b1 (mem_bytes (s_mem s1)) hp1) (cp_ts p) hp 0 vs).
    { apply (wfields_rY a1 b1 _ (mem_bytes (s_mem s)) hp hp1 _ wso vs hp 0 WFo Fbo LsO LvO FO1 Mn1); try lia.
      rewrite N.add_0_r, N.sub_0_r. exact O1. }
    assert (Hi4 : oinvF a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) [] [] s4 (hp1 + 8 * N.of_nat (List.length (si_outs q))))
      by (apply oinvF_empty; [exact A4 | lia | lia | exact Sb4']).
    rewrite <- (app_nil_r (outs_code _ _ _ _ _ _ _ _ _ _ _ _)).
    apply (outs_codeF_wp (si_module q) F kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4)
      (cp_kh p + 5) (cp_kh p + 6) (c_locals (cp_cE p)) a0 b0 a1 b1 (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q))
      (Z.of_N hp) (cp_ts p) 0 vs (si_outs q) 0 [] [] s4 (hp1 + 8 * N.of_nat (List.length (si_outs q))) [] [] _ Hf).
    - rewrite Ekr, Ekh. repeat constructor; cbn [In]; lia.
    - exact T4.
    - rewrite Ekh. replace (n + 2 + 1)%nat with (n + 3)%nat by lia. exact (TyE 3%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 2)%nat with (n + 4)%nat by lia. exact (TyE 4%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 3)%nat with (n + 5)%nat by lia. exact (TyE 5%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 4)%nat with (n + 6)%nat by lia. exact (TyE 6%nat I32 eq_refl).
    - rewrite Ekh. replace (n + 2 + 5)%nat with (n + 7)%nat by lia. exact (TyE 7%nat I64 eq_refl).
    - rewrite Ekh. replace (n + 2 + 6)%nat with (n + 8)%nat by lia. exact (TyE 8%nat I64 eq_refl).
    - exact Kr4.
    - exact Kh4.
    - lia.
    - rewrite N2Z.id. exact Rm.
    - rewrite N2Z.id. exact Ry0.
    - rewrite N2Z.id. exact Ry1.
    - lia.
    - lia.
    - exact Lts.
    - exact OkO'.
    - rewrite flat_cols_wc. exact FlatO.
    - exact Hi4.
    - reflexivity.
    - lia.
    - lia.
    - intros s5 hp5 rd5 Hi5 Erd Kh5 Tg5 Le5 T5 Fr5.
      apply wp_nil. split; [reflexivity |]. exists hp5, rd5. cbn [app] in Hi5.
      split; [exact Hi5 |]. split; [exact Erd |]. split; [exact Kh5 |]. split; [exact Tg5 |].
      split; [lia |]. split; [exact T5 | exact Fr5]. }
  (* the regions: the headers with the gap, and the headers with each array *)
  assert (OH : outs tab_base (heap_base (List.length (si_sts q))) hp (fend (cp_ts p) 0))
    by (intros x Lx Hx; right; lia).
  assert (OG : outs (si_top q) (N.of_nat (si_base q)) hp (fend (cp_ts p) 0))
    by (intros x Lx Hx; right; lia).
  set (TabC := fun (a : nat * list ty * Z * Z * gv) =>
    let '(k, tk, pt, ct, v) := a in
    nth_error (si_sts q) k = Some tk /\ nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v).
  assert (TabR : forall a, TabC a -> exists k tk pt ct v, a = (k, tk, pt, ct, v) /\
      tab_arr q p G s k tk pt ct v /\ nth_error tc k = Some (YA (tab_ty tk)) /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
  { intros [[[[k tk] pt] ct] v] (Ek & Ew & Ev).
    destruct (TabK k tk Ek) as (g & kk & pt' & ct' & v' & _ & Et & _ & _ & Ew' & Ev' & TA & FHk & FGk).
    rewrite Ew in Ew'. injection Ew' as <- <-. rewrite Ev in Ev'. injection Ev' as <-.
    exists k, tk, pt, ct, v. auto 7. }
  assert (WK : forall a, TabC a -> wp (si_module q) (exec F (si_module q))
      (outs_code kr (cp_kh p) (cp_kh p + 1) (cp_kh p + 2) (cp_kh p + 3) (cp_kh p + 4) (cp_kh p + 5) (cp_kh p + 6) 0
         (cp_ts p) (offsets 0 (cp_ts p)) (si_outs q)) s4 []
      (fun s' st' => st' = [] /\ exists hp5 rd5,
         oinvF tab_base (heap_base (List.length (si_sts q))) (reg_lo a) (reg_hi a)
           (mem_bytes (s_mem s1)) hp1 hp1 (List.length (si_outs q)) (si_outs q) rd5 s' hp5 /\
         all_some (map unrows_w vs) = Some rd5 /\ lv s' (cp_kh p) (V32 (Z.of_N hp1)) /\
         tl (s_globals s') = tl (s_globals s4) /\ hp1 + 8 * N.of_nat (List.length (si_outs q)) <= hp5 /\
         map typeof (s_locals s') = c_locals (cp_cE p) /\
         (forall x, (x <> cp_kh p + 1)%nat -> (x <> cp_kh p + 5)%nat -> (x <> cp_kh p + 2)%nat -> (x <> cp_kh p + 6)%nat ->
            (x <> cp_kh p + 3)%nat -> (x <> cp_kh p + 4)%nat -> nth_error (s_locals s') x = nth_error (s_locals s4) x))).
  { intros a Ca. destruct (TabR a Ca) as (k & tk & pt & ct & v & -> & TA & _).
    destruct (PT k tk pt ct v TA) as (_ & Hi & _ & _ & OutsK).
    cbn [reg_lo reg_hi].
    apply (OutRun tab_base (heap_base (List.length (si_sts q))) (Z.to_N pt) (cap_hi tk pt ct) HB0 Hi RH OutsK OH).
    intros x Lx Hx. right. lia. }
  cbv beta. apply wp_app.
  eapply wp_mono; [| exact (wp_forall_cond _ TabC _ _ _ _ _ _ _ (OutRun tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q)) HB0 Hbase RH RG OH OG) WK)].
  intros s5 st5 [(-> & hp5 & rd5 & Hi5 & Erd & Kh5 & Tg5 & Le5 & T5 & Fr5) QK].
  pose proof Hi5 as (A5 & _ & _ & Sb5 & Lrd5 & _).
  pose proof A5 as (gA5 & EgA5 & HszA5 & _ & H32A5 & _).
  assert (Kr5 : lv s5 kr (V32 (Z.of_N hp))).
  { unfold lv. rewrite (Fr5 kr) by (rewrite Ekr, Ekh; lia). exact Kr4. }
  destruct (lv_i32 _ _ _ T5 Tkf) as [zf Kf5].
  assert (Gt5 : tl (s_globals s5) = V32 (Z.of_N (si_top q)) :: si_tail q).
  { rewrite Tg5, Tg4. unfold s3, s2. rewrite !setl_globals, Tg1. exact Gtl. }
  assert (Eg5 : s_globals s5 = V32 (Z.of_N hp5) :: V32 (Z.of_N (si_top q)) :: si_tail q).
  { rewrite EgA5 in Gt5 |- *. cbn [tl] in Gt5. rewrite Gt5. reflexivity. }
  (* ---- the tables' headers ---- *)
  rewrite <- Lts, skipn_offsets in Ete.
  rewrite fend_app in Fe.
  assert (Tb1 : kr <> cp_kf p) by (rewrite Ekr, Ekf; lia).
  assert (Tb2 : (0 <= Z.of_N hp < 2 ^ 32)%Z) by lia.
  assert (Tb3 : tab_hdr (0 + List.length tc) <= mem_size (s_mem s5))
    by (cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia).
  assert (Tb4 : (Z.of_N (tab_hdr (0 + List.length tc)) < 2 ^ 32)%Z)
    by (cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia).
  assert (Tb5 : nth_error (s_globals s5) 1 = Some (V32 (Z.of_N (si_top q)))) by (rewrite Eg5; reflexivity).
  assert (Tb6 : forall i t off, nth_error tc i = Some t -> nth_error (offsets (fend (cp_ts p) 0) tc) i = Some off ->
     Z.to_N (Z.of_N hp) + off + slot_size t <= mem_size (s_mem s5) /\
     (Z.to_N (Z.of_N hp) + off + slot_size t <= tab_hdr 0 \/ tab_hdr (0 + List.length tc) <= Z.to_N (Z.of_N hp) + off)).
  { intros i t off Et Eo. rewrite N2Z.id.
    pose proof (offsets_field_end _ _ _ _ _ Et Eo) as Fo.
    assert (Kn : (i < List.length (si_sts q))%nat) by (rewrite <- Ltc; apply nth_error_Some; congruence).
    destruct (nth_error (si_sts q) i) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
    rewrite (Ttc i t tk Et Es) in Fo |- *. cbn [slot_size msize] in Fo |- *.
    split; [lia | right; cbn [Nat.add]; rewrite Ltc; unfold heap_base in HB0; lia]. }
  (* the frame: [te] writes the headers' first three words only *)
  pose proof (tabs_out_w12_wp (si_module q) (exec F (si_module q)) kr (cp_kf p) tc (offsets (fend (cp_ts p) 0) tc) 0 s5 []
    (Z.of_N hp) zf (Z.of_N (si_top q)) te Ete Kr5 Kf5 Tb1 Tb2 Tb3 Tb4 Tb5 Tb6) as W12.
  assert (SbM5 : same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s5))).
  { intros x Hx. rewrite (Sb5 x ltac:(lia)). apply Mn1. exact Hx. }
  enough (Wm : wp (si_module q) (exec F (si_module q)) te s5 [] (suffix_post q p)).
  { eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _ W12 Wm)].
    intros s6 st6 [F12 Post]. split; [exact Post |]. split.
    - intros x Lx Dx. rewrite (F12 x).
      + apply SbM5. lia.
      + intros i Hi Hx. rewrite Ltc in Hi. unfold heap_base, tab_hdr, tab_base in *. destruct Dx; lia.
    - intros j Hj. apply ld_ext. intros y Hy. rewrite (F12 y).
      + apply SbM5. unfold heap_base, tab_hdr, tab_base in *. lia.
      + intros i Hi Hx. rewrite Ltc in Hi. unfold tab_hdr, tab_base in *. cbn [N.of_nat] in Hy.
        destruct (Nat.eq_dec i j) as [-> | Ne]; [lia |].
        destruct (Nat.lt_ge_cases i j); lia. }
  rewrite <- (app_nil_r te).
  apply (tabs_out_wp _ _ kr (cp_kf p) tc (offsets (fend (cp_ts p) 0) tc) 0 [] s5 [] (suffix_post q p)
    (Z.of_N hp) zf (Z.of_N (si_top q)) te Ete Kr5 Kf5 Tb1 Tb2 Tb3 Tb4 Tb5 Tb6).
  intros s6 Gl6 Pg6 [z6 Lz6] Ag6 Te6.
    apply wp_nil.
    (* the memories: [s] (the prefix's end), [s1] (the record), [s5] (the outputs), [s6] *)
    assert (SbM : same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem s5))).
    { intros x Hx. rewrite (Sb5 x ltac:(lia)). apply Mn1. exact Hx. }
    assert (AgF : agree_out tab_base (heap_base (List.length (si_sts q))) hp5 (mem_bytes (s_mem s5)) (mem_bytes (s_mem s6))).
    { intros x Hx Ho. apply Ag6. destruct Ho as [Ho | Ho]; [left; unfold tab_hdr; lia |].
      right. cbn [Nat.add]. rewrite Ltc. unfold heap_base in Ho. lia. }
    assert (A6 : arena (s_globals s6) (s_mem s6) hp5).
    { rewrite Gl6. destruct A5 as (g5 & E5' & Sz5 & H85 & H325 & P5). exists g5.
      unfold mem_size in *. rewrite Pg6. auto. }
    assert (Eg6 : s_globals s6 = V32 (Z.of_N hp5) :: V32 (Z.of_N (si_top q)) :: si_tail q) by (rewrite Gl6; exact Eg5).
    assert (Hk5 : (cp_kf p < List.length (s_locals s5))%nat) by (eapply lv_length; exact Kf5).
    assert (Loc6 : forall x, x <> cp_kf p -> nth_error (s_locals s6) x = nth_error (s_locals s5) x).
    { intros x Nx. rewrite Lz6. apply nth_error_lset1_other; [exact Hk5 | exact Nx]. }
    assert (T6 : map typeof (s_locals s6) = c_locals (cp_cE p)).
    { rewrite Lz6, (typeof_lset _ _ _ (V32 zf) Kf5) by reflexivity. exact T5. }
    assert (Kh6 : lv s6 (cp_kh p) (V32 (Z.of_N hp1))) by (unfold lv; rewrite Loc6 by (rewrite Ekh, Ekf; lia); exact Kh5).
    assert (L06 : lv s6 0 (V32 (Z.of_nat (si_base q)))).
    { unfold lv. rewrite Loc6 by (rewrite Ekf; lia). rewrite (Fr5 0%nat) by (rewrite Ekh; lia).
      rewrite Ls4, nth_error_lset1_other by (try exact Hk4; rewrite Ekh; lia).
      unfold s3. rewrite (setl_ne s2 (cp_kf p) (V32 0) 0 wf Kf0) by (rewrite Ekf; lia).
      unfold s2. rewrite (setl_ne s1 kr (V32 (Z.of_N hp)) 0 w0 K0) by (rewrite Ekr; lia).
      rewrite (Fr1 0%nat) by (pose proof (ext_length _ _ Xc2); lia). exact L0. }
    assert (Hord : heap_base (List.length (si_sts q)) <= si_top q /\ si_top q <= N.of_nat (si_base q) /\
      N.of_nat (si_base q) <= si_hp q /\ si_hp q <= hp).
    { rewrite Nat2N.inj_add in BoundI. lia. }
    pose proof Pre as (_ & _ & _ & [[Cv _] _] & _).
    destruct Cv as (hpe & g1e & tle & Ege & _ & _ & _ & LenR & _).
    assert (Flk : forall k tk, nth_error (si_sts q) k = Some tk -> forallb flat_col tk = true).
    { intros k tk Ek. rewrite forallb_forall in FlatS. exact (FlatS _ (nth_error_In _ _ Ek)). }
    (* each table at the end: its header, its footprints, its own payloads *)
    assert (TabF : forall k tk, nth_error (si_sts q) k = Some tk -> exists pt ct v,
      nth_error twss k = Some [V32 pt; V32 ct] /\ nth_error tvs k = Some v /\ tab_arr q p G s k tk pt ct v /\
      cbuf (mem_bytes (s_mem s6)) k = Z.to_N pt /\ cend (mem_bytes (s_mem s6)) k tk = cap_hi tk pt ct /\
      ldN (mem_bytes (s_mem s6)) (tab_hdr k) = Z.to_N pt /\
      ld (mem_bytes (s_mem s6)) (tab_hdr k + 4) 4 = ct /\ ld (mem_bytes (s_mem s6)) (tab_hdr k + 8) 4 = ct /\
      ct = Z.of_nat (List.length (rows_of v)) /\
      fsY tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v /\
      fsY (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (YA (tab_ty tk)) [V32 pt; V32 ct] v).
    { intros k tk Ek.
      destruct (TabK k tk Ek) as (g & kk & pt & ct & v & Eg & Et & Ekk & Gg & Ew & Ev & TA & FHk & FGk).
      assert (Pf : (0 <= pt < 2 ^ 32)%Z /\ (0 <= ct < 2 ^ 32)%Z /\ ct = Z.of_nat (List.length (rows_of v))).
      { clear -FHk. destruct v; cbn [fsY] in FHk; try contradiction;
          destruct FHk as (P1 & P2 & [[Ec _] _]); auto. }
      destruct Pf as (Ppt & Pct & Ecv).
      destruct (nth_error (offsets (fend (cp_ts p) 0) tc) k) as [off|] eqn:Eo;
        [| apply nth_error_None in Eo; rewrite offsets_length in Eo; apply nth_error_Some_length' in Et; lia].
      pose proof (tabs_eff_nth _ _ _ _ _ _ k _ off Te6 Et Eo) as (H0 & H4 & H8'). cbn [Nat.add] in H0, H4, H8'.
      pose proof (wfields_nth _ _ _ _ _ _ _ _ _ WFt Et Ew Eo) as Wk.
      destruct (words_ld _ _ _ _ Ppt Pct Wk) as [W0 W4].
      pose proof (offsets_field_end _ _ _ _ _ Et Eo) as Fo. cbn [msize] in Fo.
      rewrite N2Z.id in H0, H4, H8'.
      rewrite (ld_ext (mem_bytes (s_mem s5)) (mem_bytes (s_mem s1))) in H0, H4, H8'
        by (intros y Hy; apply Sb5; cbn in Hy; lia).
      rewrite W0 in H0. rewrite W4 in H4, H8'.
      assert (E0 : ldN (mem_bytes (s_mem s6)) (tab_hdr k) = Z.to_N pt) by (unfold ldN; rewrite H0; reflexivity).
      exists pt, ct, v. split; [exact Ew |]. split; [exact Ev |]. split; [exact TA |].
      split; [unfold cbuf; exact E0 |]. split; [unfold cend, cap_hi, cbuf; rewrite E0, H8'; reflexivity |].
      split; [exact E0 |]. split; [exact H4 |]. split; [exact H8' |]. split; [exact Ecv |].
      split; [exact FHk | exact FGk]. }
    assert (TabG : forall k tk, nth_error (si_sts q) k = Some tk -> exists v,
      nth_error tvs k = Some v /\
      (cend (mem_bytes (s_mem s6)) k tk <= si_top q \/ N.of_nat (si_base q) <= cbuf (mem_bytes (s_mem s6)) k) /\
      cend (mem_bytes (s_mem s6)) k tk <= hp /\
      cbuf (mem_bytes (s_mem s6)) k <= cend (mem_bytes (s_mem s6)) k tk /\
      outs tab_base (heap_base (List.length (si_sts q))) (cbuf (mem_bytes (s_mem s6)) k)
        (cend (mem_bytes (s_mem s6)) k tk - cbuf (mem_bytes (s_mem s6)) k) /\
      (forall d, In d (wm_data (si_module q)) ->
         outs (cbuf (mem_bytes (s_mem s6)) k) (cend (mem_bytes (s_mem s6)) k tk) (d_offset d)
           (N.of_nat (List.length (d_bytes d)))) /\
      lwf1x (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s6)) k tk (List.length (rows_of v)) /\
      ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
      ctabF (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
      (forall k' tk', k' <> k -> nth_error (si_sts q) k' = Some tk' ->
         ctabF (cbuf (mem_bytes (s_mem s6)) k') (cend (mem_bytes (s_mem s6)) k' tk') (mem_bytes (s_mem s6)) hp5 k tk (rows_of v) /\
         outs (cbuf (mem_bytes (s_mem s6)) k) (cend (mem_bytes (s_mem s6)) k tk)
           (cbuf (mem_bytes (s_mem s6)) k') (cend (mem_bytes (s_mem s6)) k' tk' - cbuf (mem_bytes (s_mem s6)) k')) /\
      ins_payloads_out (mem_bytes (s_mem s6)) k tk (List.length (rows_of v))).
    { intros k tk Ek.
      destruct (TabF k tk Ek) as (pt & ct & v & Ew & Ev & TA & Cb & Ce & Hd0 & Hd4 & Hd8 & Ecv & FHk & FGk).
      destruct (PT k tk pt ct v TA) as (Src & Hi & Oth & Pay & _).
      assert (Kn : (k < List.length (si_sts q))%nat) by (apply nth_error_Some; congruence).
      assert (Hbh : heap_base (List.length (si_sts q)) <= hp) by lia.
      pose proof (tab_final_v _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn Hbh ltac:(lia) H32A5 SbM AgF
        Hd0 Hd4 Hd8 FHk FHk) as CH.
      pose proof (tab_final_v _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn Hbh ltac:(lia) H32A5 SbM AgF
        Hd0 Hd4 Hd8 FHk FGk) as CG.
      (* where the array is: allocated during the step, or the table's own step-start rows *)
      assert (Where : (cap_hi tk pt ct <= si_top q \/ N.of_nat (si_base q) <= Z.to_N pt) /\
        outs tab_base (heap_base (List.length (si_sts q))) (Z.to_N pt) (cap_hi tk pt ct - Z.to_N pt) /\
        (forall d, In d (wm_data (si_module q)) ->
           outs (Z.to_N pt) (cap_hi tk pt ct) (d_offset d) (N.of_nat (List.length (d_bytes d)))) /\
        (si_hp q <= Z.to_N pt \/ lwf1 (si_top q) (mem_bytes (s_mem s6)) k tk (List.length (rows_of v)))).
      { destruct Src as [Lo | [Ep Ecv0]].
        - split; [right; lia |]. split; [intros x Lx Hx; right; lia |].
          split; [| left; exact Lo].
          intros d Hdin x Lx Hx. pose proof (proj1 (Forall_forall _ _) Dats d Hdin) as [Dl _]. left. lia.
        - pose proof Pre as (_ & _ & _ & [[Cv0 [lim0 [Elim0 Own0]]] [_ Caps0]] & _).
          destruct Cv0 as (hp0 & g10 & tl0 & E0 & _ & _ & _ & LenR0 & Tabs0).
          unfold si_globals in E0, Elim0. injection E0 as _ E2 _. apply N2Z.inj in E2. subst g10.
          cbn [nth_error] in Elim0. injection Elim0 as El. apply N2Z.inj in El. subst lim0.
          assert (Kr : (k < List.length (si_rows q))%nat) by lia.
          destruct (nth_error (si_rows q) k) as [rk0|] eqn:Er0; [| apply nth_error_None in Er0; lia].
          destruct (view_cap _ _ _ _ _ _ _ (Tabs0 k tk rk0 Ek Er0) Ep Ecv0) as (Ecr & Cap & Top).
          split; [left; lia |].
          split.
          { rewrite Ep. apply (outs_len _ _ _ (cend (mem_bytes (si_mem q)) k tk - cbuf (mem_bytes (si_mem q)) k));
              [lia | exact (proj1 (proj2 Own0) k tk Ek)]. }
          split.
          { intros d Hdin. apply (outs_shrink (cbuf (mem_bytes (si_mem q)) k) (cend (mem_bytes (si_mem q)) k tk));
              [lia | lia | exact (Caps0 k tk d Ek Hdin)]. }
          right.
          assert (Lrv : List.length (rows_of v) = List.length rk0) by lia.
          rewrite Lrv.
          apply (view_lwf1 (si_sts q) (si_top q) (si_hp q) (mem_bytes (si_mem q)) (mem_bytes (s_mem s6)) k tk rk0
            (proj1 Own0 k tk rk0 Ek Er0) ltac:(lia)).
          + rewrite Cb. exact Ep.
          + intros x Lx Dx. rewrite (AgF x ltac:(lia) Dx), (SbM x ltac:(lia)). exact (PF x Lx Dx). }
      destruct Where as (Loc & Opt & Dpt & LwS).
      exists v. split; [exact Ev |]. rewrite Cb, Ce.
      split; [exact Loc |]. split; [exact Hi |]. split; [unfold cap_hi; lia |].
      split; [exact Opt |]. split; [exact Dpt |].
      split.
      { destruct LwS as [Lo | Lw]; [| left; exact Lw].
        destruct (N.lt_ge_cases (si_top q) (N.of_nat (si_base q))) as [Lt | Ge].
        - left. exact (lwf1_of_gap _ _ _ _ _ _ _ Lt CG).
        - destruct (Nat.eq_dec (List.length (rows_of v)) 0) as [E0 | N0].
          + left. intros i o Hi'. exfalso. lia.
          + destruct (str_offs tk) as [|o0 os] eqn:Eos.
            * left. intros i o _ Ho. try rewrite Eos in Ho. destruct Ho.
            * right. rewrite Cb, Ce. split; [lia |]. split; [lia |].
              unfold cap_hi.
              pose proof (str_offs_bound tk o0 ltac:(rewrite Eos; left; reflexivity)) as Sbd. fold (tab_ty tk) in Sbd.
              rewrite Ecv, ZN_nat.
              assert (Pn : 1 <= N.of_nat (List.length (rows_of v))) by lia.
              assert (Pm : 8 <= msize (tab_ty tk)) by lia.
              pose proof (N.mul_le_mono 8 (msize (tab_ty tk)) 1 (N.of_nat (List.length (rows_of v))) Pm Pn). lia. }
      split; [exact CH |].
      split; [exact CG |].
      split.
      - intros k' tk' Nk Ek'.
        destruct (TabF k' tk' Ek') as (pt' & ct' & v' & _ & _ & TA' & Cb' & Ce' & _).
        destruct (PT k' tk' pt' ct' v' TA') as (_ & _ & Oth' & _).
        destruct (Oth' k tk pt ct v (not_eq_sym Nk) TA) as [_ Fk'].
        destruct (Oth k' tk' pt' ct' v' Nk TA') as [Ap _].
        rewrite Cb', Ce'. split; [| exact Ap].
        exact (tab_final_v _ k tk pt ct v _ _ _ hp hp5 _ _ (Flk k tk Ek) Kn Hbh ltac:(lia) H32A5 SbM AgF
          Hd0 Hd4 Hd8 FHk Fk').
      - exact (tab_final_payloads_v _ k tk pt ct v _ _ _ hp hp5 Kn Opt Hi ltac:(lia) SbM AgF Hd0 Hd8 CH Pay). }
    (* the outputs: the two footprints of the run against (headers, gap), each array's of its own run *)
    assert (Sv5 : saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
      hp5 hp1 (si_outs q) rd5 s5) by exact (oinvF_saved_outputs _ _ _ _ _ _ _ _ _ _ _ _ Hi5).
    assert (AgU : forall c d, agree_union tab_base (heap_base (List.length (si_sts q))) c d hp5
      (mem_bytes (s_mem s5)) (mem_bytes (s_mem s6))).
    { intros c d x Hx Ha _. exact (AgF x Hx Ha). }
    assert (Desc : forall i ts, nth_error (si_outs q) i = Some ts ->
      forall x, hp1 + 8 * N.of_nat i <= x < hp1 + 8 * N.of_nat i + 8 -> mem_bytes (s_mem s6) x = mem_bytes (s_mem s5) x).
    { intros i ts Ei x Hx. assert (Ii : (i < List.length (si_outs q))%nat) by (apply nth_error_Some; congruence).
      apply AgF; [lia | right; lia]. }
    assert (Sv6 : saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q) (N.of_nat (si_base q))
      hp5 hp1 (si_outs q) rd5 s6).
    { destruct Sv5 as (Sz5 & Ls5 & O5). split; [unfold mem_size in *; rewrite Pg6; exact Sz5 |].
      split; [exact Ls5 |]. intros i ts rs Ei Er.
      exact (out_atF_union_write _ _ _ _ _ _ _ _ _ _ (AgU _ _) (Desc i ts Ei) (O5 i ts rs Ei Er)). }
    assert (OutK : forall i ts rs k tk, nth_error (si_outs q) i = Some ts -> nth_error rd5 i = Some rs ->
      nth_error (si_sts q) k = Some tk -> exists l',
        fsY (cbuf (mem_bytes (s_mem s6)) k) (cend (mem_bytes (s_mem s6)) k tk) (mem_bytes (s_mem s6)) hp5 (YV (YRaw ts))
          [V32 (ld (mem_bytes (s_mem s6)) (hp1 + 8 * N.of_nat i) 4);
           V32 (ld (mem_bytes (s_mem s6)) (hp1 + 8 * N.of_nat i + 4) 4)] (GL l') /\
        all_some (map unrow l') = Some rs).
    { intros i ts rs k tk Ei Er Ek.
      destruct (TabF k tk Ek) as (pt & ct & v & Ew & Ev & TA & Cb & Ce & _).
      destruct (QK (k, tk, pt, ct, v) (conj Ek (conj Ew Ev))) as (_ & hp5' & rd5' & Hi' & Erd' & _).
      assert (Eh : hp5' = hp5).
      { pose proof Hi' as (A' & _). exact (arena_top_eq _ _ _ _ A' A5). }
      assert (Er' : rd5' = rd5) by (rewrite Erd in Erd'; injection Erd' as E; symmetry; exact E).
      subst hp5' rd5'.
      pose proof (oinvF_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi' Ei Er) as Ok.
      pose proof (out_atF_union_write _ _ _ _ _ _ _ _ _ _ (AgU _ _) (Desc i ts Ei) Ok) as [_ [l' [[_ F3] Er'']]].
      exists l'. cbn [reg_lo reg_hi] in F3. rewrite Cb, Ce. split; [exact F3 | exact Er'']. }
    split; [reflexivity |].
    exists rd5, tvs, (map rows_of tvs), hp1, hp5.
    split.
    + (* suffix_ready *)
      split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
      * unfold ir_step, ir_step_ref, run_prog. rewrite Rd, Main, geval_tup, GirProof.gevals_app, Re, Egl.
        rewrite gevals_globs.
        2: { intros k g Eg. assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltc, Lgl; apply nth_error_Some; congruence).
             destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
             destruct (TabK k tk Es) as (g' & kk' & pt' & ct' & v' & _ & _ & _ & _ & _ & _ & TA & _).
             destruct TA as (_ & i0 & lk & Et & _ & _ & Ev). rewrite Egl, nth_error_map, Eg in Et. cbn [option_map] in Et.
             injection Et as <-. eexists. exact Ev. }
        change (map (fun g : nat => nth g G GU) gl) with tvs. cbv beta iota zeta.
        rewrite length_app, length_tagged, LenR, Ltv.
        replace (List.length vs + List.length (si_sts q) - List.length (si_sts q))%nat with (List.length vs) by lia.
        rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
        rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l.
        rewrite (map_ext unrows unrows_w unrows_w_eq), Erd. reflexivity.
      * rewrite map_map. apply map_ext_in. intros v Hv. apply In_nth_error in Hv as [k Ek].
        assert (Kn : (k < List.length (si_sts q))%nat) by (rewrite <- Ltv; apply nth_error_Some; congruence).
        destruct (nth_error (si_sts q) k) as [tk|] eqn:Es; [| apply nth_error_None in Es; lia].
        destruct (TabK k tk Es) as (g & kk & pt & ct & v' & _ & _ & _ & _ & _ & Ev & _ & FHk & _).
        rewrite Ek in Ev. injection Ev as <-. exact (arr_erase _ _ _ _ tk _ _ (Flk k tk Es) FHk).
      * rewrite length_map. exact Ltv.
      * exact A6.
      * exact Eg6.
      * exact Kh6.
      * exact Sv6.
      * intros j tys rs Ej Er. rewrite nth_error_map in Er.
        destruct (TabG j tys Ej) as (v & Ev & _ & _ & _ & _ & _ & _ & CH & _). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        exact (ctabF_ctab _ _ _ _ _ _ _ CH).
    + (* suffix_bound *)
      unfold suffix_bound. cbv zeta.
      split; [rewrite nat_N_Z; exact L06 |].
      split; [cbn [In]; rewrite Ekp, Eke, Eks, Ekl, Ekd, Ekf, Ekq; lia |].
      split.
      { destruct (lv_i32 _ _ _ T6 Tkp) as [zp Kp]. destruct (lv_i32 _ _ _ T6 Tke) as [ze Ke].
        destruct (lv_i32 _ _ _ T6 Tks) as [zs Ks]. destruct (lv_i32 _ _ _ T6 Tkl) as [zl Kl].
        destruct (lv_i32 _ _ _ T6 Tkq) as [zq Kq]. destruct (lv_i32 _ _ _ T6 Tkd) as [zd Kd].
        destruct (lv_i32 _ _ _ T6 Tkf) as [zf' Kf'].
        exists zp, ze, zs, zl, zq, zd, zf'. auto 10. }
      split; [lia |].
      split.
      { intros k tk Ek. destruct (TabG k tk Ek) as (v & _ & Loc & Hi & Le & Opt & _).
        split; [exact (row_size_nth _ _ _ Rsz Ek) |]. split; [exact Loc | exact Opt]. }
      split.
      { intros i j ti tj Ei Ej Nij. destruct (TabG i ti Ei) as (v & _ & _ & _ & _ & _ & _ & _ & _ & _ & Oi & _).
        exact (proj2 (Oi j tj (not_eq_sym Nij) Ej)). }
      split.
      { intros k tk rk Ek Er. rewrite nth_error_map in Er.
        destruct (TabG k tk Ek) as (v & Ev & _ & _ & _ & _ & _ & _ & CH & CG & Oi & Pay). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        split; [| exact Pay].
        split; [exact CH |]. split; [exact CG |].
        split; [eapply ctabF_impl; [| exact CH]; intros q0 k0 _ x _ _; lia |].
        intros k' tk' Ek' Nk. exact (proj1 (Oi k' tk' Nk Ek')). }
      split.
      { intros k tk rk tg Ek Er Eg. rewrite nth_error_map in Er.
        destruct (TabG k tk Ek) as (v & Ev & _ & _ & _ & _ & _ & Lw & _). rewrite Ev in Er. cbn [option_map] in Er. injection Er as <-.
        split.
        - exact Lw.
        - intros RefTy. rewrite Tg in Eg. rewrite (Ttc k tg tk Eg Ek) in RefTy. discriminate RefTy. }
      split.
      { destruct Sv6 as (_ & Lsv & Osv). split; [exact Lsv |].
        intros i ts rs Ei Er. destruct (Osv i ts rs Ei Er) as [Ib [l [[F1 F2] Er']]].
        assert (Ii : (i < List.length (si_outs q))%nat) by (apply nth_error_Some; congruence).
        split; [exact Ib |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros x Lx Hx; right; lia |].
        split; [intros k tk Ek x Lx Hx; destruct (TabG k tk Ek) as (v & _ & _ & Hi & _); right; lia |].
        exists l. split; [exact F1 |]. split; [exact F2 |].
        split; [| exact Er'].
        intros k tk Ek. destruct (OutK i ts rs k tk Ei Er Ek) as [l' [F3 Er3]].
        rewrite (unrows_inj _ _ _ Er' Er3). exact F3. }
      { unfold dataF. apply Forall_forall. intros d Hdin.
        pose proof (proj1 (Forall_forall _ _) Dats d Hdin) as [Dl Dr].
        pose proof (proj1 (Forall_forall _ _) Start d Hdin) as Ds.
        split; [| split; [exact Ds |]].
        - split; [exact Dl |].
          transitivity (read_bytes (mem_bytes (s_mem s)) (d_offset d) (List.length (d_bytes d))); [| exact Dr].
          apply read_bytes_ext. intros x Hx.
          assert (AfterHeaders : heap_base (List.length (si_sts q)) <= x).
          { eapply N.le_trans; [exact Ds | exact (proj1 Hx)]. }
          rewrite (AgF x ltac:(lia) (or_intror AfterHeaders)). apply SbM. lia.
        - intros k tk Ek. destruct (TabG k tk Ek) as (v & _ & _ & _ & _ & _ & Dpt & _). exact (Dpt d Hdin). }
Qed.

Timeout 300 Print Assumptions step_suffix_save_view_fr.

End ViewSuffix.

Timeout 300 Print Assumptions step_suffix_save_view_fr.

(** ** At the proved library on genh's code

    genh's next tables are all fresh ([proved_st_prefix_tables]), so the
    theorem closes there through [prefix_tables_v_of]: the same boundary
    as [step_suffix_save_tab_fr]. *)
Definition proved_st_suffix_save_view :=
  step_suffix_save_view_fr proved_lib_st proved_lib_st_ok proved_lib_st_okF
    GirWasmCarriedStateful.proved_lib_st_no_insertion genh_checked (fun _ => GirCarried.crep)
    GirWasmCarriedStateShape.proved_st_tables_arrays
    (fun q p F s st hp G vs ws Pre Static Reach Rd Re Hst Inv =>
       prefix_tables_v_of q p G vs ws s hp
         (GirWasmCarriedStateOutputs.proved_st_prefix_tables q p F s st hp G vs ws Pre Static Reach Rd Re Hst Inv)).

Timeout 300 Print Assumptions proved_st_suffix_save_view.
