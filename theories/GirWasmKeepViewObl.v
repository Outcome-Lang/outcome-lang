(** * Syntactic facts of the keep-view compiler ([GirWasmKeepView])

    [cstep_v] is [GirWasm.cstep] with the saved-pointer code first, the
    low-water decisions before the keep and [k] more locals after every
    other: the inversions here are [cstep_split_code],
    [cstep_main_length] and [compile_carried_step_context_ni] for it, so
    the carried step's plan (GirWasmCarriedStep) can be built from either
    compiler. [fresh_kq] is the last scratch local of either (with the
    saved-pointer locals after it for [cstep_v]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried
  GirFrame WasmSub WasmCodec GirWasm GirWasmProof GirWasmFrag GirWasmSim
  GirWasmLibCongr GirWasmCarriedTail GirProof GirWasmSimAll GirWasmCarried GirWasmCarriedLoad
  GirWasmCarriedStepObl GirWasmWrites GirWasmLibFoot GirWasmFoot GirWasmFootAll
  GirWasmCarriedEntry GirWasmCarriedPrefix GirWasmNoIns GirWasmKeepView.
Import ListNotations.
Set Default Timeout 20.

(** ** The last scratch local *)

Definition fresh_kq (v : bool) (n : nat) (c : cst) : nat * cst :=
  let (kq, c11) := fresh_vt I32 c in (kq, if v then snd (fresh_i32s n c11) else c11).

Lemma fresh_kq_false : forall n c, fresh_kq false n c = fresh_vt I32 c.
Proof. intros n c. unfold fresh_kq. destruct (fresh_vt I32 c); reflexivity. Qed.

Lemma fresh_kq_vt : forall v n c k c', fresh_kq v n c = (k, c') ->
  exists c11, fresh_vt I32 c = (k, c11) /\ c' = if v then snd (fresh_i32s n c11) else c11.
Proof.
  intros v n c k c' H. unfold fresh_kq in H. destruct (fresh_vt I32 c) as [k0 c11] eqn:E.
  injection H as <- <-. exists c11. auto.
Qed.

Lemma fresh_kq_eq : forall v n c k c', fresh_kq v n c = (k, c') ->
  k = List.length (c_locals c) /\
  c' = mk_cst (c_locals c ++ [I32] ++ (if v then repeat I32 n else [])) (c_data c) (c_insts c).
Proof.
  intros v n c k c' H. destruct (fresh_kq_vt _ _ _ _ _ H) as (c11 & E & ->).
  unfold fresh_vt in E. injection E as <- <-. split; [reflexivity |].
  destruct v.
  - destruct (fresh_i32s n (mk_cst (c_locals c ++ [I32]) (c_data c) (c_insts c))) as [ks c12] eqn:E12.
    destruct (fresh_i32s_static _ _ _ _ E12) as [_ ->]. cbn. rewrite <- app_assoc. reflexivity.
  - reflexivity.
Qed.

Lemma fresh_kq_ext : forall v n c k c', fresh_kq v n c = (k, c') -> ext c c'.
Proof.
  intros v n c k c' H. destruct (fresh_kq_eq _ _ _ _ _ H) as [_ ->]. destruct c as [l d i]. cbn.
  split; [exists ([I32] ++ (if v then repeat I32 n else [])); reflexivity | split; [exists []; rewrite app_nil_r; reflexivity |]].
  exists []. rewrite app_nil_r. reflexivity.
Qed.

(** ** [cstep_v]'s code, piece by piece *)

Theorem cstep_v_split_code : forall L db pr ins sts outs es tables fn cE,
  gp_main pr = XTup (es ++ tables) -> List.length es = List.length outs ->
  cstep_v L db pr ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  exists Gi ip c0 Gt tp ct ks c Gs cd c1 ts ce c2 tc cc cx mk cr kr c3 kf c4 epi kh c5 te
    kp c6 ke c7 kscan c8 kl c9 kd c10 kq,
  in_globals 0 ins (mk_cst [I32] [] []) = (Gi, ip, c0) /\
  tab_globals 0 sts c0 = (Gt, tp, ct) /\ fresh_i32s (List.length sts) ct = (ks, c) /\
  cdefs L db (Gi ++ Gt) (gp_defs pr) c = Some (Gs, cd, c1) /\
  cexps L db Gs [] es c1 = Some (ts, ce, c2) /\
  cexps L db Gs [] tables c2 = Some (tc, cc, cx) /\
  mk_record (ts ++ tc) cx = (mk, cr) /\
  fresh_vt I32 cr = (kr, c3) /\ fresh_vt I32 c3 = (kf, c4) /\
  rows_epi kr (ts ++ tc) outs c4 = Some (epi, kh, c5) /\
  tabs_out kr kf 0 tc (skipn (List.length outs) (offsets 0 (ts ++ tc))) = Some te /\
  fresh_vt I32 c5 = (kp, c6) /\ fresh_vt I32 c6 = (ke, c7) /\
  fresh_vt I32 c7 = (kscan, c8) /\ fresh_vt I32 c8 = (kl, c9) /\
  fresh_vt I32 c9 = (kd, c10) /\ fresh_kq true (List.length sts) c10 = (kq, cE) /\
  List.length ts = List.length outs /\ List.length tc = List.length sts /\
  forallb (forallb flat_col) outs = true /\
  forallb tab_type_ok (combine tc sts) = true /\ forallb row_size_ok sts = true /\
  fn = mk_func [I32] [I32] (skipn 1 (c_locals cE))
    (saves 0 (List.seq (S kq) (List.length sts)) ++ ip ++ (tp ++ counts_pro 0 ks) ++ (cd ++ ce) ++
     (cc ++ mk ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ epi ++ te) ++
     keep_lows 0 (List.seq (S kq) (List.length sts)) tc ++
     [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
      IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
      ILocalGet kf; IEqz I32;
      IIf None (deep_keeps 0 kf sts ++ keep_tabs kp ke kscan kl kd kf kq 0 (map no_ya tc) sts) []] ++
     [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]).
Proof.
  intros L db pr ins sts outs es tables fn cE Main Len H. unfold cstep_v in H.
  cbn [c_data c_insts] in H.
  destruct (forallb (forallb flat_col) outs) eqn:Flat; [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] [] [])) as [[Gi ip] c0] eqn:Ei.
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct] eqn:Et.
  destruct (fresh_i32s (List.length sts) ct) as [ks c] eqn:Ek.
  destruct (cdefs _ _ _ _ _) as [[[Gs cd] c1]|] eqn:Ed; [| discriminate].
  rewrite Main in H. rewrite GirWasmWrites.cexp_tup in H.
  destruct (cexps _ _ _ _ _ _) as [[[allts allcode] cx]|] eqn:Ex; [| discriminate].
  destruct (mk_record allts cx) as [mk cr] eqn:Em.
  cbn beta iota zeta in H.
  destruct (Nat.eqb (List.length allts) (List.length outs + List.length sts) &&
    forallb tab_type_ok (combine (skipn (List.length outs) allts) sts) && forallb row_size_ok sts) eqn:Eq;
    [| discriminate].
  apply andb_true_iff in Eq as [Eq Rsz]. apply andb_true_iff in Eq as [Eq Tty].
  apply Nat.eqb_eq in Eq.
  destruct (fresh_vt I32 cr) as [kr c3] eqn:E3.
  destruct (fresh_vt I32 c3) as [kf c4] eqn:E4.
  destruct (rows_epi _ _ _ _) as [[[epi kh] c5]|] eqn:E5; [| discriminate].
  destruct (tabs_out _ _ _ _ _) as [te|] eqn:Ete; [| discriminate].
  destruct (fresh_vt I32 c5) as [kp c6] eqn:E6.
  destruct (fresh_vt I32 c6) as [ke c7] eqn:E7.
  destruct (fresh_vt I32 c7) as [kscan c8] eqn:E8.
  destruct (fresh_vt I32 c8) as [kl c9] eqn:E9.
  destruct (fresh_vt I32 c9) as [kd c10] eqn:E10.
  destruct (fresh_vt I32 c10) as [kq c11] eqn:E11.
  destruct (fresh_i32s (List.length sts) c11) as [kps c12] eqn:E12.
  injection H as <- <-.
  assert (Ekps : kps = List.seq (S kq) (List.length sts)).
  { destruct (fresh_i32s_static _ _ _ _ E12) as [-> _].
    unfold fresh_vt in E11. injection E11 as <- <-. cbn [c_locals]. rewrite length_app. cbn [List.length].
    f_equal. lia. }
  assert (E11' : fresh_kq true (List.length sts) c10 = (kq, c12)).
  { unfold fresh_kq. rewrite E11, E12. reflexivity. }
  subst kps.
  destruct (cexps_app_inv _ _ _ _ _ _ _ _ _ _ Ex)
    as (ts & ce & c2 & tc & cc & Ee & Ec & -> & ->).
  assert (Lt : List.length ts = List.length outs) by (rewrite <- Len; exact (cexps_length _ _ _ _ _ _ _ _ _ Ee)).
  rewrite length_app in Eq.
  assert (Ltc : List.length tc = List.length sts) by lia.
  assert (Skip : skipn (List.length outs) (ts ++ tc) = tc).
  { rewrite <- Lt, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Skip in Ete, Tty |- *.
  exists Gi, ip, c0, Gt, tp, ct, ks, c, Gs, cd, c1, ts, ce, c2, tc, cc, cx,
    mk, cr, kr, c3, kf, c4, epi, kh, c5, te, kp, c6, ke, c7, kscan, c8, kl, c9, kd, c10, kq.
  repeat split; try eassumption.
  f_equal. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cstep_v_main_length : forall L db pr ins sts outs es fn cE,
  gp_main pr = XTup es ->
  cstep_v L db pr ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  List.length es = (List.length outs + List.length sts)%nat.
Proof.
  intros L db pr ins sts outs es fn cE Main H. unfold cstep_v in H.
  cbn [c_data c_insts] in H.
  destruct (forallb (forallb flat_col) outs); [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] [] [])) as [[Gi ip] c0].
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct].
  destruct (fresh_i32s (List.length sts) ct) as [ks c].
  destruct (cdefs _ _ _ _ _) as [[[Gs cd] c1]|]; [| discriminate].
  rewrite Main, GirWasmWrites.cexp_tup in H.
  destruct (cexps _ _ _ _ _ _) as [[[ts code] cx]|] eqn:Ex; [| discriminate].
  destruct (mk_record ts cx). cbn beta iota zeta in H.
  destruct (Nat.eqb (List.length ts) (List.length outs + List.length sts) && _ && _) eqn:Len; [| discriminate].
  apply andb_true_iff in Len as [Len _]. apply andb_true_iff in Len as [Len _].
  apply Nat.eqb_eq in Len. rewrite <- (cexps_length _ _ _ _ _ _ _ _ _ Ex). exact Len.
Qed.

(** The function's signature and locals. *)
Lemma cstep_v_sig : forall L db p ins sts outs c00 fn cE,
  cstep_v L db p ins sts outs c00 = Some (fn, cE) ->
  fn_params fn = [I32] /\ fn_results fn = [I32] /\ fn_locals fn = skipn 1 (c_locals cE).
Proof.
  intros L db p ins sts outs c00 fn cE H. unfold cstep_v in H.
  destruct (forallb (forallb flat_col) outs); [| discriminate].
  destruct (in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00))) as [[Gi ip] c0].
  destruct (tab_globals 0 sts c0) as [[Gt tp] ct].
  destruct (fresh_i32s (List.length sts) ct) as [ks c].
  destruct (cdefs L db (Gi ++ Gt) (gp_defs p) c) as [[[Gs cd] c1]|]; [| discriminate].
  destruct (cexp L db Gs [] (gp_main p) c1) as [[[rt cm] c2]|]; [| discriminate].
  destruct rt as [| | | | | ts | | | | | |]; try discriminate.
  destruct (Nat.eqb (List.length ts) (List.length outs + List.length sts) && _ && _); [| discriminate].
  cbv beta iota zeta delta [fresh_vt] in H. cbn [c_locals c_data c_insts] in H.
  repeat match type of H with
  | context [rows_epi ?kr ?ts ?os ?cx] => destruct (rows_epi kr ts os cx) as [[[epi kh] ce]|]; [| discriminate]
  | context [tabs_out ?kr ?kf ?j ?ts ?os] => destruct (tabs_out kr kf j ts os) as [te|]; [| discriminate]
  end.
  cbv beta iota zeta delta [fresh_vt] in H. cbn [c_locals c_data c_insts] in H.
  match type of H with context [fresh_i32s ?n ?cx] => destruct (fresh_i32s n cx) as [kps c12] end.
  injection H as <- <-. auto.
Qed.

(** ** The module *)

Lemma compile_carried_v_inv : forall L step load dump ins sts dsts outs M,
  compile_carried_v L step load dump ins sts dsts outs = Some M ->
  exists fs c1 fl c2 fd c3,
    cstep_v L (heap_base (length sts)) step ins sts outs (mk_cst [] [] []) = Some (fs, c1) /\
    cload L (heap_base (length sts)) load sts c1 = Some (fl, c2) /\
    cdump L (heap_base (length sts)) dump dsts c2 = Some (fd, c3) /\
    wm_funcs M = alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func (ctop sts c3); fl; fs; fd] /\
    wm_globals M = [mk_global I32 true (Z.of_N (ctop sts c3)); mk_global I32 true (Z.of_N (ctop sts c3))] /\
    wm_data M = [mk_data (heap_base (length sts)) (c_data c3)] /\
    find_export reset_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3))) /\
    find_export clear_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 1)) /\
    find_export load_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 2)) /\
    find_export step_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 3)) /\
    find_export dump_name (wm_exports M) = Some (EFunc (inst_base L + length (c_insts c3) + 4)).
Proof.
  intros L step load dump ins sts dsts outs M H. unfold compile_carried_v in H.
  destruct (cstep_v L (heap_base (length sts)) step ins sts outs (mk_cst [] [] [])) as [[fs c1]|] eqn:E1; [| discriminate].
  destruct (cload L (heap_base (length sts)) load sts c1) as [[fl c2]|] eqn:E2; [| discriminate].
  destruct (cdump L (heap_base (length sts)) dump dsts c2) as [[fd c3]|] eqn:E3; [| discriminate].
  cbn in H. injection H as <-.
  exists fs, c1, fl, c2, fd, c3. repeat split; try reflexivity.
  all: try assumption. all: cbn; f_equal; f_equal; lia.
Qed.

(** [compile_carried_step_context_ni] for [compile_carried_v] (the dump on
    the carried schemas). *)
Theorem compile_carried_v_step_context_ni : forall L, lib_ok_ni alloc L ->
  forall step load dump ins sts outs M entry fn cE,
  forallb okA (gp_defs load) = true -> okA (gp_main load) = true ->
  forallb okA (gp_defs dump) = true -> okA (gp_main dump) = true ->
  prog_no_ins load = true -> prog_no_ins dump = true ->
  compile_carried_v L step load dump ins sts sts outs = Some M ->
  find_export step_name (wm_exports M) = Some (EFunc entry) ->
  cstep_v L (heap_base (List.length sts)) step ins sts outs (mk_cst [] [] []) = Some (fn, cE) ->
  nth_error (wm_funcs M) entry = Some fn /\ mod_ok L M cE /\
  Forall (fun d => (heap_base (List.length sts) <= d_offset d)%N) (wm_data M) /\
  exists tail, In (mk_data (heap_base (List.length sts)) (c_data cE ++ tail)) (wm_data M).
Proof.
  intros L Lib step load dump ins sts outs M entry fn cE Ld Lm Dd Dm Nl Nd C E Cs.
  pose proof (lib_ok_ni_lib _ _ Lib) as Lib0.
  destruct (compile_carried_v_inv _ _ _ _ _ _ _ _ _ C)
    as (fs & c1 & fl & c2 & fd & c3 & Es & El & Ed & Funcs & Globals & Data & Er & Ec & Elo & Est & Edu).
  rewrite Cs in Es. injection Es as <- <-.
  rewrite Est in E. injection E as <-.
  rewrite (cload_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) Nl) in El.
  rewrite (cdump_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) Nd) in Ed.
  destruct (cload_static_growth (no_ins_lib L) Lib0 _ _ _ _ _ _ Ld Lm El) as [[ds Ds] [is Is]].
  destruct (cdump_grows (no_ins_lib L) okA (fun e db H => sim_all_ok (no_ins_lib L) Lib0 db e H)
    _ _ _ _ _ _ Dd Dm Ed) as [[dt Dt] [[it It] Flat]].
  split; [rewrite Funcs; apply funcs_at; reflexivity |].
  split.
  - exists (is ++ it ++ [reset_carried; clear_func (ctop sts c3); fl; fn; fd]).
    rewrite Funcs, It, Is, <- !app_assoc. reflexivity.
  - rewrite Data. split; [constructor; [cbn; lia | constructor] |].
    exists (ds ++ dt). rewrite Dt, Ds, app_assoc. left. reflexivity.
Qed.

Timeout 300 Print Assumptions fresh_kq_eq.
Timeout 300 Print Assumptions cstep_v_split_code.
Timeout 300 Print Assumptions cstep_v_main_length.
Timeout 300 Print Assumptions cstep_v_sig.
Timeout 300 Print Assumptions compile_carried_v_step_context_ni.
