(** * The carried load with tables built from nothing

    [GirWasmCarriedLoadClose.load_exec_lib] executes genh's load: one
    definition [PArr [enc_rows j tys]] per carried table, each table's rows
    copied from the host's input. genw's load (GirSkipW) has further
    tables after the state tables, built from no input ([xdef]):
    - a cached head's table, empty: [PArr [PSortRows ts [XNil]]]
      ([XDHead]; at the proved library an empty vector at the arena's top,
      [f_nil_vec], viewed as an array, [f_arr_id]);
    - the flags row, one row of booleans: [PArr [XCons (XTup bools) XNil]]
      ([XDRow]; the list-to-array copy [f_arr_list] of a one-cell list).
    [load_exec_x] is [load_exec_lib] for such a load: each table's header
    holds a fresh array below the final top, in allocation order; an input
    table's rows are byte copies of the host's rows ([load_final]), a
    built table's rows are [xdef_rows] ([load_xfinal]).

    The definitions' Wasm runs: [load_xdef_run] (one), [load_xdefs_run]
    (all, each into its fresh locals). The flags row's list is run through
    the expression simulation with an empty environment (its code reads no
    global: [cexp_xrow_closed]). *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmLibFoot GirWasmFootAll GirWasmCarried GirWasmCarriedHdr
  GirWasmCarriedImg GirWasmCarriedLoad
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmLoop GirWasmLoopSim GirWasmTick GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot WasmPrimNil WasmPrimToList WasmSortCall
  GirWasmWrites GirProof GirWasmCarriedLoadObl
  GirWasmLibCongr GirWasmNoIns GirWasmCarriedLoadClose.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** The definitions *)

Inductive xdef := XDHead (ts : list ty) | XDRow (bs : list bool).

Definition xrow_arg (bs : list bool) : ge := XCons (XTup (map (fun b => XConst (GB b)) bs)) XNil.

Definition xdef_expr (x : xdef) : ge :=
  match x with
  | XDHead ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]
  | XDRow bs => XPrim PArr [xrow_arg bs]
  end.

Definition xdef_tys (x : xdef) : list ty :=
  match x with XDHead ts => ts | XDRow bs => repeat TBool (List.length bs) end.

Definition xdef_rows (x : xdef) : list gv :=
  match x with XDHead _ => [] | XDRow bs => [GT (map GB bs)] end.

(** The library's instances an empty head table compiles to (the flags
    row's list-to-array instance is the library's [arr_list_instances]). *)
Definition xdef_inst (L : prim_lib) (x : xdef) : Prop :=
  match x with
  | XDHead ts =>
      pl_inst L (PSortRows ts) [YL YBot] = Some (YV (tab_ty ts), f_nil_vec) /\
      pl_inst L PArr [YV (tab_ty ts)] = Some (YA (tab_ty ts), f_arr_id)
  | XDRow _ => True
  end.

Lemma flat_repeat_bool : forall n, forallb GirWasm.flat_col (repeat TBool n) = true.
Proof. induction n as [|n IH]; [reflexivity |]. cbn. exact IH. Qed.

Lemma map_YB_repeat : forall bs : list bool,
  map (fun _ => YB) bs = map ty_gty (repeat TBool (List.length bs)).
Proof. induction bs as [|b bs IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

(** ** GIR: what the load program computes *)

Lemma gevals_bools_const : forall G rho (bs : list bool),
  gevals G rho (map (fun b => XConst (GB b)) bs) = Some (map GB bs).
Proof. intros G rho bs. induction bs as [|b bs IH]; [reflexivity |]. cbn [map gevals]. rewrite IH. reflexivity. Qed.

Lemma geval_xrow_arg : forall G rho bs, geval G rho (xrow_arg bs) = Some (GL [GT (map GB bs)]).
Proof.
  intros G rho bs. unfold xrow_arg. rewrite geval_cons, geval_tup, gevals_bools_const. reflexivity.
Qed.

Lemma geval_xdef : forall G x, geval G [] (xdef_expr x) = Some (GA (xdef_rows x)).
Proof.
  intros G [ts | bs]; cbn [xdef_expr xdef_rows].
  - rewrite geval_prim. cbn [gevals]. rewrite geval_prim. reflexivity.
  - rewrite geval_prim. cbn [gevals]. rewrite geval_xrow_arg. reflexivity.
Qed.

(** ** Compilation *)

Lemma cexps_bools : forall L db Gs Rs (bs : list bool) c,
  cexps L db Gs Rs (map (fun b => XConst (GB b)) bs) c =
    Some (map (fun _ => YB) bs, flat_map (fun b : bool => [IConst I32 (if b then 1 else 0)%Z]) bs, c).
Proof.
  intros L db Gs Rs bs. induction bs as [|b bs IH]; intros c; [reflexivity |].
  cbn [map]. rewrite cexps_cons. change (cexp L db Gs Rs (XConst (GB b)) c) with (cconst db (GB b) c).
  cbn [cconst GirGen.obind]. rewrite IH. reflexivity.
Qed.

Lemma cexp_cons_def : forall L db Gs Rs h t c, cexp L db Gs Rs (XCons h t) c =
  (do '(th, ch, c1) <- cexp L db Gs Rs h c;
   do '(ttl, ct, c2) <- cexp L db Gs Rs t c1;
   do 'te <- GirWasm.elem ttl;
   do 'te' <- GirWasm.join th te;
   let (mk, c3) := mk_cell te' c2 in
   Some (YL te', ch ++ ct ++ mk, c3)).
Proof. reflexivity. Qed.

(** The flags row's list reads no global: it compiles as in the empty
    environment. *)
Lemma cexp_xrow_closed : forall L db Gs Rs bs c,
  cexp L db Gs Rs (xrow_arg bs) c = cexp L db [] [] (xrow_arg bs) c.
Proof.
  intros L db Gs Rs bs c. unfold xrow_arg.
  rewrite !cexp_cons_def, !cexp_tup, !cexps_bools. reflexivity.
Qed.

Lemma cexp_xrow_type : forall L db Gs Rs bs c t code c',
  cexp L db Gs Rs (xrow_arg bs) c = Some (t, code, c') ->
  t = YL (tab_ty (repeat TBool (List.length bs))).
Proof.
  intros L db Gs Rs bs c t code c' H. unfold xrow_arg in H.
  rewrite cexp_cons_def, cexp_tup, cexps_bools in H. cbn [GirGen.obind] in H.
  destruct (mk_record (map (fun _ => YB) bs) c) as [mk c2] eqn:Em. cbn [GirGen.obind GirWasm.elem GirWasm.join cexp] in H.
  destruct (mk_cell (YT (map (fun _ => YB) bs)) c2) as [mkc c3]. injection H as <- _ _.
  unfold tab_ty. rewrite map_YB_repeat. reflexivity.
Qed.

Lemma okN_xrow_arg : forall bs, okN (xrow_arg bs) = true.
Proof.
  intros bs. unfold okN, xrow_arg. apply andb_true_iff. split.
  - cbn [okA]. rewrite andb_true_r. induction bs as [|b bs IH]; [reflexivity |]. cbn [map]. exact IH.
  - cbn [no_ins]. rewrite andb_true_r. induction bs as [|b bs IH]; [reflexivity |]. cbn [map]. exact IH.
Qed.

Section LoadX.
Variable Lb : prim_lib.
Variable schema_ok : list ty -> Prop.
Hypothesis L_values : lib_ok_ni alloc Lb.
Hypothesis L_footprints : lib_okF_ni alloc Lb.
Hypothesis L_arr_list : arr_list_instances Lb schema_ok.
Hypothesis schema_ok_flat : forall its, forallb GirWasm.flat_col its = true -> schema_ok its.

Lemma load_xdef_compile : forall db Gs Rs x c rt code c',
  xdef_inst Lb x -> cexp Lb db Gs Rs (xdef_expr x) c = Some (rt, code, c') ->
  rt = YA (tab_ty (xdef_tys x)) /\ ext c c'.
Proof.
  intros db Gs Rs [ts | bs] c rt code c' Inst Comp; cbn [xdef_expr xdef_tys xdef_inst] in *.
  - destruct Inst as [I1 I2].
    rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
    rewrite cexp_prim in Comp by discriminate. cbn [cexps cexp GirGen.obind] in Comp.
    unfold cprim, cprim0, lib_call in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp.
    rewrite I1 in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp. rewrite I2 in Comp. cbn [GirGen.obind] in Comp.
    injection Comp as <- _ <-. split; [reflexivity |].
    eapply ext_trans; [apply ext_inst | apply ext_inst].
  - rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
    destruct (cexp Lb db Gs Rs (xrow_arg bs) c) as [[[ta ca] c1]|] eqn:Ea; cbn [GirGen.obind] in Comp; [| discriminate].
    rewrite (cexp_xrow_type _ _ _ _ _ _ _ _ _ Ea) in Comp.
    unfold cprim, cprim0, lib_call in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp.
    destruct (pl_inst Lb PArr [YL (tab_ty (repeat TBool (List.length bs)))]) as [[rt0 f0]|] eqn:Ei;
      cbn [GirGen.obind] in Comp; [| discriminate].
    destruct (L_arr_list _ rt0 f0 (schema_ok_flat _ (flat_repeat_bool _)) Ei) as (_ & -> & ->).
    injection Comp as <- _ <-. split; [reflexivity |].
    assert (X1 : ext c c1).
    { rewrite cexp_xrow_closed in Ea.
      exact (proj1 (proj1 (sime_f_ni Lb db _ L_values L_footprints (okN_xrow_arg bs)) [] [] c ta ca c1 Ea)). }
    eapply ext_trans; [exact X1 | apply ext_inst].
Qed.

Lemma load_xdefs_static : forall db xs Gs c Gs' code c',
  Forall (xdef_inst Lb) xs ->
  cdefs Lb db Gs (map xdef_expr xs) c = Some (Gs', code, c') -> ext c c'.
Proof.
  intros db xs. induction xs as [|x rest IH]; intros Gs c Gs' code c' Inst Comp.
  - cbn in Comp. injection Comp as <- <- <-. apply ext_refl.
  - inversion Inst as [|x0 r0 Ix Ir]; subst.
    cbn [map cdefs] in Comp.
    destruct (cexp Lb db Gs [] (xdef_expr x) c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp.
    destruct (cdefs Lb db (Gs ++ [(t, List.length (c_locals c1))]) (map xdef_expr rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (load_xdef_compile db Gs [] x c t cd c1 Ix E1) as (_ & X1).
    eapply ext_trans; [exact X1 |]. eapply ext_trans; [apply ext_fresh |].
    exact (IH _ _ _ _ _ Ir E2).
Qed.

(** ** One definition, executed *)

Definition load_xslot (m : N -> byte) (hp lo : N) (x : xdef) (ptr cnt : Z) : Prop :=
  lo <= Z.to_N ptr /\ Z.to_N ptr + msize (tab_ty (xdef_tys x)) * Z.to_N cnt <= hp /\
  rflat m hp (YA (tab_ty (xdef_tys x))) [V32 ptr; V32 cnt] (GA (xdef_rows x)).

Lemma load_xslot_frame : forall m hp lo x ptr cnt m' hp' lo',
  load_xslot m hp lo x ptr cnt -> hp <= hp' -> same_below hp m m' -> lo' <= lo ->
  load_xslot m' hp' lo' x ptr cnt.
Proof.
  intros m hp lo x ptr cnt m' hp' lo' (Lo & Hi & V) Le Same Lo'.
  split; [lia |]. split; [lia |].
  exact (rflat_mono _ m m' hp hp' _ _ (conj Same Le) V).
Qed.

Lemma rflat_empty_top : forall m hp te, hp < 2 ^ 32 ->
  rflat m hp (YA te) [V32 (Z.of_N hp); V32 0] (GA []).
Proof.
  intros m hp te H. cbn [rflat]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; rewrite N2Z.id; lia | exact I].
Qed.

Lemma arr_id_step : forall M k s p c st F, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_arr_id ->
  step M (exec F M) (ICall k) s (V32 c :: V32 p :: st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (V32 c :: V32 p :: st).
Proof.
  intros M k s p c st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_arr_id in Hk. tl_enter Hk. cbn [seq step exec_basic mkval nth_error s_locals]. tl_done.
Qed.

Lemma call_fuel_pos : forall M k fn s st s' st',
  nth_error (wm_funcs M) k = Some fn -> step M (exec 0 M) (ICall k) s st = ONormal s' st' -> False.
Proof.
  intros M k fn s st s' st' Hk Run. cbn [step] in Run. rewrite Hk in Run.
  destruct (Nat.leb _ _); [| discriminate]. destruct (args_ok _ _); [| discriminate].
  cbn [exec call_out] in Run. discriminate.
Qed.

Lemma load_xdef_run : forall db Gs x c rt code c' M F cE s st sf stf hp,
  xdef_inst Lb x -> cexp Lb db Gs [] (xdef_expr x) c = Some (rt, code, c') ->
  ext c' cE -> mod_ok Lb M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  data_ok db (c_data cE) (mem_bytes (s_mem s)) hp ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  exists hp' ptr cnt,
    hp <= Z.to_N ptr /\ Z.to_N ptr + msize (tab_ty (xdef_tys x)) * Z.to_N cnt <= hp' /\
    map typeof (s_locals sf) = c_locals cE /\
    grown (List.length (c_locals c)) hp s hp' sf /\
    stf = V32 cnt :: V32 ptr :: st /\
    rflat (mem_bytes (s_mem sf)) hp' (YA (tab_ty (xdef_tys x))) [V32 ptr; V32 cnt] (GA (xdef_rows x)).
Proof.
  intros db Gs [ts | bs] c rt code c' M F cE s st sf stf hp Inst Comp Ext Mod Types Arena Data Run;
    cbn [xdef_expr xdef_tys xdef_rows xdef_inst] in *.
  - (* an empty table at the top *)
    destruct Inst as [I1 I2].
    rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
    rewrite cexp_prim in Comp by discriminate. cbn [cexps cexp GirGen.obind] in Comp.
    unfold cprim, cprim0, lib_call in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp.
    rewrite I1 in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp. rewrite I2 in Comp. cbn [GirGen.obind] in Comp.
    injection Comp as <- <- <-.
    set (c1 := add_inst f_nil_vec c) in *.
    assert (X1 : ext c1 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
    pose proof (mod_ok_inst Lb M c f_nil_vec cE Mod X1) as K1.
    pose proof (mod_ok_inst Lb M c1 f_arr_id cE Mod Ext) as K2.
    set (i1 := (inst_base Lb + List.length (c_insts c))%nat) in *.
    set (i2 := (inst_base Lb + List.length (c_insts c1))%nat) in *.
    rewrite ?app_nil_r in Run. cbn [app] in Run.
    pose proof Arena as (tail & Glob & Bnds).
    pose proof Arena as (tail0 & _ & _ & _ & H32 & _).
    destruct (cl_run_app M (exec F M) [IConst I32 0] [ICall i1; ICall i2] s st sf stf Run) as (s1 & st1 & R1 & R23).
    destruct (cl_run_app M (exec F M) [ICall i1] [ICall i2] s1 st1 sf stf R23) as (s2 & st2 & R2 & R3).
    cbn [seq step exec_basic mkval] in R1. change (wrap I32 0) with 0%Z in R1. injection R1 as <- <-.
    cbn [seq] in R2.
    destruct (step M (exec F M) (ICall i1) s (V32 0 :: st)) as [s1' st1'| | | |] eqn:C1; try discriminate.
    injection R2 as <- <-.
    destruct F as [|F]; [exfalso; exact (call_fuel_pos _ _ _ _ _ _ _ K1 C1) |].
    change (V32 0 :: st) with (rev [V32 0] ++ st) in C1.
    rewrite (nil_vec_step M i1 s st hp (S F) ltac:(lia) K1 Arena) in C1. injection C1 as <- <-.
    cbn [seq rev app] in R3.
    rewrite (arr_id_step M i2 _ (Z.of_N hp) 0 st (S F) ltac:(lia) K2) in R3.
    cbn [s_locals s_globals s_mem] in R3. injection R3 as <- <-.
    exists hp, (Z.of_N hp), 0%Z. rewrite N2Z.id.
    split; [lia |]. split; [cbn; lia |]. cbn [s_locals s_globals s_mem].
    split; [exact Types |]. split; [destruct s; apply grown_refl; exact Arena |].
    split; [reflexivity |]. exact (rflat_empty_top _ _ _ H32).
  - (* the one-row table: the list's cell copied into a fresh array *)
    rewrite cexp_prim in Comp by discriminate. cbn [cexps] in Comp.
    destruct (cexp Lb db Gs [] (xrow_arg bs) c) as [[[ta ca] c1]|] eqn:Ea; cbn [GirGen.obind] in Comp; [| discriminate].
    pose proof (cexp_xrow_type _ _ _ _ _ _ _ _ _ Ea) as Ta. subst ta.
    unfold cprim, cprim0, lib_call in Comp. cbn [reads_tables existsb gty_eqb andb orb is_ref GirGen.obind] in Comp.
    destruct (pl_inst Lb PArr [YL (tab_ty (repeat TBool (List.length bs)))]) as [[rt0 f0]|] eqn:Ei;
      cbn [GirGen.obind] in Comp; [| discriminate].
    destruct (L_arr_list _ rt0 f0 (schema_ok_flat _ (flat_repeat_bool _)) Ei) as (Ready & -> & ->).
    injection Comp as <- <- <-.
    set (te := tab_ty (repeat TBool (List.length bs))) in *.
    rewrite cexp_xrow_closed in Ea.
    destruct (proj1 (sime_f_ni Lb db _ L_values L_footprints (okN_xrow_arg bs)) [] [] c (YL te) ca c1 Ea) as [X1 Sim].
    assert (Xi : ext (mk_cst (c_locals c1) (c_data c1) (c_insts c1 ++ [f_arr_list te])) cE) by exact Ext.
    assert (X1E : ext c1 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
    pose proof (mod_ok_inst Lb M c1 (f_arr_list te) cE Mod Xi) as Kc.
    set (ki := (inst_base Lb + List.length (c_insts c1))%nat) in *.
    assert (Mi : minv Lb db M cE [] [] [] [] (List.length (c_locals c)) hp s).
    { split; [exact Mod |]. split; [exact Types |]. split; [exact Arena |]. split; [exact Data |].
      split; [constructor |]. split; [constructor |]. split; constructor. }
    pose proof (Sim M F [] [] s st hp cE X1E Mi) as W.
    rewrite app_nil_r in Run. destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run2).
    destruct (cl_wp_run _ _ _ _ _ _ _ _ W Run1) as (T1 & hp1 & G1 & v & ws & Ev & -> & Rv).
    rewrite geval_xrow_arg in Ev. injection Ev as <-.
    destruct (rflat_YL _ _ _ _ _ Rv) as (pl & l & -> & El & Pl & Cells). injection El as <-.
    pose proof (grown_arena _ _ _ _ _ G1) as A1.
    destruct s1 as [ls1 gs1 m1]. pose proof A1 as (tail1 & Glob1 & _). cbn [s_globals] in Glob1. subst gs1.
    cbn [rev app seq] in Run2.
    match type of Run2 with context [step M (exec F M) (ICall ?i) ?s0 ?st0] =>
      destruct (step M (exec F M) (ICall i) s0 st0) as [s2 st2| | | |] eqn:Call; try discriminate end.
    injection Run2 as <- <-.
    destruct (arr_list_normal_origin (rmem (mem_bytes m1) hp1 te) M te _ ls1 tail1 m1 hp1 pl
      [GT (map GB bs)] st F s2 st2 Ready (mod_ok_alloc _ _ _ Mod) Kc A1 Pl Cells Cells Call)
      as (hp2 & p & cnt & Ls & Gs2 & Stk & A2 & Grow & Same & Values & Fresh & End & _).
    exists hp2, p, cnt.
    assert (Lo : hp <= hp1) by (destruct G1 as (_ & _ & _ & _ & L1); lia).
    split; [lia |]. split; [exact End |].
    split; [rewrite Ls; exact T1 |].
    split.
    + eapply grown_trans; [apply le_n | exact G1 |].
      split; [intros i _; rewrite Ls; reflexivity |].
      split; [rewrite Gs2; reflexivity |]. split; [exact A2 |]. split; [exact Same | exact Grow].
    + split; [exact Stk | exact Values].
Qed.

Timeout 300 Print Assumptions load_xdef_run.

(** ** All of them, each into its fresh locals *)

Lemma load_xdefs_run : forall db xs Gs c Gs' code c' M F cE s st sf stf hp,
  Forall (xdef_inst Lb) xs ->
  cdefs Lb db Gs (map xdef_expr xs) c = Some (Gs', code, c') ->
  ext c' cE -> mod_ok Lb M cE ->
  map typeof (s_locals s) = c_locals cE -> arena (s_globals s) (s_mem s) hp ->
  data_ok db (c_data cE) (mem_bytes (s_mem s)) hp ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  stf = st /\ exists hpf D (ptr cnt : nat -> Z) (kl : nat -> nat),
    Gs' = Gs ++ D /\ List.length D = List.length xs /\
    grown (List.length (c_locals c)) hp s hpf sf /\ map typeof (s_locals sf) = c_locals cE /\
    (forall d x, nth_error xs d = Some x ->
       nth_error D d = Some (YA (tab_ty (xdef_tys x)), kl d) /\
       (kl d + 2 <= List.length (c_locals c'))%nat /\
       lslice (s_locals sf) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
       load_xslot (mem_bytes (s_mem sf)) hpf hp x (ptr d) (cnt d)) /\
    (forall d1 d2 x1, (d1 < d2)%nat -> (d2 < List.length xs)%nat -> nth_error xs d1 = Some x1 ->
       Z.to_N (ptr d1) + msize (tab_ty (xdef_tys x1)) * Z.to_N (cnt d1) <= Z.to_N (ptr d2)).
Proof.
  intros db xs. induction xs as [|x rest IH];
    intros Gs c Gs' code c' M F cE s st sf stf hp Inst Comp Ext Mod Types Arena Data Run.
  - cbn in Comp. injection Comp as <- <- <-. cbn in Run. injection Run as <- <-.
    split; [reflexivity |].
    exists hp, [], (fun _ => 0%Z), (fun _ => 0%Z), (fun _ => 0%nat).
    split; [rewrite app_nil_r; reflexivity |]. split; [reflexivity |].
    split; [apply grown_refl; exact Arena |]. split; [exact Types |].
    split; [intros [|d] x E; discriminate |].
    intros d1 d2 x1 _ L2. cbn in L2. lia.
  - inversion Inst as [|x0 r0 Ix Ir]; subst.
    cbn [map cdefs] in Comp.
    destruct (cexp Lb db Gs [] (xdef_expr x) c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Comp. cbn [fst snd] in Comp.
    destruct (cdefs Lb db (Gs ++ [(t, List.length (c_locals c1))]) (map xdef_expr rest)
      (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Comp as <- <- <-.
    destruct (load_xdef_compile db Gs [] x c t cd c1 Ix E1) as (-> & X1).
    set (tys := xdef_tys x) in *.
    set (k := List.length (c_locals c1)) in *.
    set (c2 := mk_cst (c_locals c1 ++ flat (YA (tab_ty tys))) (c_data c1) (c_insts c1)) in *.
    assert (X12 : ext c1 c2) by apply ext_fresh.
    assert (X23 : ext c2 c3) by exact (load_xdefs_static db rest _ c2 Gs2 codes c3 Ir E2).
    assert (He2 : ext c2 cE) by (eapply ext_trans; [exact X23 | exact Ext]).
    assert (He1 : ext c1 cE) by (eapply ext_trans; [exact X12 | exact He2]).
    assert (L01 : (List.length (c_locals c) <= k)%nat) by exact (ext_length _ _ X1).
    assert (L2 : List.length (c_locals c2) = (k + 2)%nat).
    { unfold c2. cbn [c_locals flat]. rewrite length_app. reflexivity. }
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & Run1 & Run23).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run23) as (s2 & st2 & Run2 & Run3).
    destruct (load_xdef_run db Gs x c (YA (tab_ty tys)) cd c1 M F cE s st s1 st1 hp
      Ix E1 He1 Mod Types Arena Data Run1)
      as (hp1 & ptr & cnt & Fresh1 & End1 & T1 & G1 & -> & V1).
    pose proof G1 as (Fr1 & Tl1 & A1 & Mo1).
    destruct (fresh_at (s_locals s1) c1 (flat (YA (tab_ty tys))) cE T1 He2) as [Lk Tk].
    set (P2 := fun (s' : state) (st' : list val) => st' = st /\ exists ls',
      s' = with_locals s1 ls' /\ map typeof ls' = map typeof (s_locals s1) /\
      (forall i, (i < k \/ k + 2 <= i)%nat -> nth_error ls' i = nth_error (s_locals s1) i) /\
      lslice ls' k 2 = [V32 ptr; V32 cnt]).
    assert (W2 : wp M (exec F M) (set_vars k (nflat (YA (tab_ty tys)))) s1
      (rev [V32 ptr; V32 cnt] ++ st) P2).
    { apply wp_bind; [reflexivity | exact Lk | unfold nflat; exact Tk |].
      intros ls' T' O' S'. split; [reflexivity |]. exists ls'. auto. }
    cbn [rev app] in W2.
    destruct (cl_wp_run _ _ _ _ _ _ _ _ W2 Run2) as (-> & ls2 & -> & T2 & O2 & S2).
    set (s2 := with_locals s1 ls2) in *.
    assert (Types2 : map typeof (s_locals s2) = c_locals cE) by (cbn [s2 s_locals with_locals]; rewrite T2; exact T1).
    assert (Arena2 : arena (s_globals s2) (s_mem s2) hp1) by exact A1.
    assert (Data2 : data_ok db (c_data cE) (mem_bytes (s_mem s2)) hp1)
      by exact (data_ok_mono _ _ _ _ _ _ Mo1 Data).
    destruct (IH (Gs ++ [(YA (tab_ty tys), k)]) c2 Gs2 codes c3 M F cE s2 st sf stf hp1
      Ir E2 Ext Mod Types2 Arena2 Data2 Run3)
      as (-> & hpf & D' & ptr' & cnt' & kl' & -> & LD' & G3 & T3 & Slots & Order).
    pose proof G3 as (Fr3 & Tl3 & A3 & Mo3).
    split; [reflexivity |].
    exists hpf, ((YA (tab_ty tys), k) :: D'),
      (fun d => match d with O => ptr | S d' => ptr' d' end),
      (fun d => match d with O => cnt | S d' => cnt' d' end),
      (fun d => match d with O => k | S d' => kl' d' end).
    split; [rewrite <- app_assoc; reflexivity |].
    split; [cbn [List.length]; rewrite LD'; reflexivity |].
    split.
    { eapply grown_trans; [exact L01 | exact G1 |].
      eapply grown_trans; [| apply grown_locals; [exact A1 |] | exact G3].
      - rewrite L2. lia.
      - intros i Hi. cbn [s_locals]. apply O2. lia. }
    split; [exact T3 |].
    assert (Slot0 : load_xslot (mem_bytes (s_mem s1)) hp1 hp x ptr cnt).
    { split; [exact Fresh1 |]. split; [exact End1 | exact V1]. }
    split.
    + intros [|d] x' Ex.
      * cbn in Ex. injection Ex as <-. split; [reflexivity |].
        split; [rewrite <- L2; exact (ext_length _ _ X23) |].
        split.
        { rewrite <- S2. apply lslice_ext. intros i Hi. apply Fr3. rewrite L2. lia. }
        eapply load_xslot_frame; [exact Slot0 | destruct Mo3; lia | | apply N.le_refl].
        intros y Hy. rewrite (proj1 Mo3) by exact Hy. reflexivity.
      * cbn in Ex. destruct (Slots d x' Ex) as (Dd & Kl & S' & Slot').
        split; [exact Dd |]. split; [exact Kl |]. split; [exact S' |].
        eapply load_xslot_frame; [exact Slot' | apply N.le_refl | intros y _; reflexivity | lia].
    + intros [|d1] [|d2] x1 Lt Ld Ex; try lia.
      * cbn in Ex. injection Ex as <-.
        cbn [List.length] in Ld.
        destruct (nth_error rest d2) as [x2|] eqn:Ex2; [| apply nth_error_None in Ex2; lia].
        destruct (Slots d2 x2 Ex2) as (_ & _ & _ & Lo2 & _).
        lia.
      * cbn [List.length] in Ld. cbn in Ex.
        exact (Order d1 d2 x1 ltac:(lia) ltac:(lia) Ex).
Qed.

Timeout 300 Print Assumptions load_xdefs_run.

Lemma cdefs_app : forall L db d1 d2 Gs c Gs' code c',
  cdefs L db Gs (d1 ++ d2) c = Some (Gs', code, c') ->
  exists Gs1 code1 c1 code2, cdefs L db Gs d1 c = Some (Gs1, code1, c1) /\
    cdefs L db Gs1 d2 c1 = Some (Gs', code2, c') /\ code = code1 ++ code2.
Proof.
  intros L db d1. induction d1 as [|d d1 IH]; intros d2 Gs c Gs' code c' H.
  - exists Gs, [], c, code. cbn [app] in H. split; [reflexivity |]. auto.
  - cbn [app cdefs] in H |- *.
    destruct (cexp L db Gs [] d c) as [[[t cd] c1]|]; [| discriminate].
    cbn [GirGen.obind] in H |- *. destruct (fresh t c1) as [k c2].
    destruct (cdefs L db (Gs ++ [(t, k)]) (d1 ++ d2) c2) as [[[Gs2 codes] c3]|] eqn:E2; [| discriminate].
    cbn [GirGen.obind] in H. injection H as <- <- <-.
    destruct (IH d2 _ _ _ _ _ E2) as (Gs1 & code1 & c1' & code2 & H1 & H2 & ->).
    exists Gs1, (cd ++ set_vars k (nflat t) ++ code1), c1', code2.
    rewrite H1. cbn [GirGen.obind]. split; [reflexivity |]. split; [exact H2 |].
    rewrite <- !app_assoc. reflexivity.
Qed.


(** ** The whole load function *)

(** What the load leaves for table [j]: an input table's rows are byte
    copies of the host's ([load_final]); a built table's descriptor is a
    fresh array of [xdef_rows]'s count below the top. *)
Definition load_table_x (sts stys : list (list ty)) (xs : list xdef) (facts : list (list (list value)))
    (m0 : N -> byte) (hp0 : N) (mf : N -> byte) (top : N) (j : nat) (tys : list ty) (ptr cnt : Z)
    (rws : list gv) : Prop :=
  ((j < List.length stys)%nat /\ nth_error stys j = Some tys /\ exists fs, nth_error facts j = Some fs /\
     load_final tab_base (heap_base (List.length sts)) m0 hp0 mf top hp0 tys fs ptr cnt rws) \/
  ((List.length stys <= j)%nat /\ exists x, nth_error xs (j - List.length stys) = Some x /\ tys = xdef_tys x /\
     hp0 <= Z.to_N ptr /\ Z.to_N ptr + msize (tab_ty tys) * Z.to_N cnt <= top /\
     cnt = Z.of_nat (List.length (xdef_rows x))).

Theorem load_exec_x : forall pld pdm sts M facts b img F hp z1 g'' m k s st
    (stys : list (list ty)) (xs : list xdef),
  (forall j its, nth_error sts j = Some its -> schema_ok its) ->
  Forall (xdef_inst Lb) xs ->
  (forall i x, nth_error xs i = Some x -> nth_error sts (List.length stys + i) = Some (xdef_tys x)) ->
  gp_defs pld = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys) ++ map xdef_expr xs ->
  gp_main pld = XTup (map XGlob (List.seq (List.length stys + List.length xs) (List.length stys + List.length xs))) ->
  prog_no_ins pld = true ->
  forallb okA (gp_defs pld) = true -> okA (gp_main pld) = true ->
  forallb okA (gp_defs pdm) = true -> okA (gp_main pdm) = true ->
  (prog_no_ins pdm = true \/ forall ts ats, pl_inst Lb (PInsRows ts) ats = None) ->
  load_shape Lb pld pdm sts M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: g'') m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts facts b = Some img -> wc_agrees (getm m) b img ->
  N.of_nat (b + List.length img) <= hp -> heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: g'') m = ONormal s st ->
  exists top (ptr cnt : nat -> Z) (rws : nat -> list gv),
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    (forall j tys, nth_error sts j = Some tys ->
       ldN (mem_bytes (s_mem s)) (tab_hdr j) = Z.to_N (ptr j) /\
       ld (mem_bytes (s_mem s)) (tab_hdr j + 4) 4 = cnt j /\
       load_table_x sts stys xs facts (mem_bytes m) hp (mem_bytes (s_mem s)) top j tys (ptr j) (cnt j) (rws j)) /\
    (forall i j ti, (i < j)%nat -> (j < List.length sts)%nat -> nth_error sts i = Some ti ->
       Z.to_N (ptr i) + msize (tab_ty ti) * Z.to_N (cnt i) <= Z.to_N (ptr j)).
Proof.
  intros pld pdm sts M facts b img F hp z1 g'' m k s st stys xs
    SOk Xinst Xsts Hdefs Hmain Hnl Hd Hmn Hdd Hmd Hnd Hc Hk A Hdat He Hag Hb Hbb Hi.
  pose proof (fun e db He => sime_f_ni Lb db e L_values L_footprints He) as HP.
  assert (HPs : forall e db, okN e = true -> sime Lb db e) by (intros e db H; exact (proj1 (HP e db H))).
  pose proof Hnl as NL. unfold prog_no_ins in NL. apply andb_true_iff in NL as [NLd NLm].
  set (g := V32 (Z.of_N hp) :: V32 z1 :: g'') in *.
  destruct Hc as (fs & c1' & fl & c2' & fd & c3' & Ecl & Ecd & Ef_M & Ed_M & Ek).
  assert (Ek' : (inst_base Lb + List.length (c_insts c3') + 2)%nat = k)
    by (rewrite Ek in Hk; injection Hk as E; rewrite <- E; reflexivity).
  set (nt := List.length sts) in *. set (db := heap_base nt) in *.
  destruct (cload_inv Lb db pld sts c1' fl c2' Ecl)
    as (Gi & pro & c0 & Gs & cd & c1 & ts & cm & c2 & te & Ein & E1 & E2 & Lts & Tts & Ete & Ec & Ef).
  assert (Dump : (exists d, c_data c3' = c_data c2' ++ d) /\ (exists d, c_insts c3' = c_insts c2' ++ d) /\
    forallb (forallb flat_col) sts = true).
  { destruct Hnd as [Nd | None].
    - unfold prog_no_ins in Nd. apply andb_true_iff in Nd as [Ndd Ndm].
      exact (cdump_grows Lb okN HPs db pdm sts c2' fd c3' (forallb_okN _ Hdd Ndd) (okN_intro _ Hmd Ndm) Ecd).
    - exact (cdump_grows Lb okA (fun e db H => sim_all_ok Lb (lib_ok_ni_none _ _ L_values None) db e H)
        db pdm sts c2' fd c3' Hdd Hmd Ecd). }
  destruct Dump as [[dx Edx] [[ix Eix] Fo]].
  set (kr := List.length (c_locals c2)) in *.
  destruct (in_globals_static _ _ _ _ _ _ Ein) as [Ec0 [LG0 NG0]].
  set (n0 := List.length (c_locals c0)).
  assert (B0 : mbound n0 Gi).
  { apply Forall_forall. intros e Hin. apply In_nth_error in Hin as [j Ej].
    assert (Hj : (j < List.length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
    destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
    rewrite (NG0 j tys Et) in Ej. injection Ej as <-. unfold n0. rewrite Ec0. cbn. unfold nflat. cbn.
    rewrite repeat_length. lia. }
  destruct (cdefs_sim Lb okN HPs _ _ _ _ _ _ _ (forallb_okN _ Hd NLd) B0 E1) as [B1 [X1 W1]].
  destruct (HPs _ db (okN_intro _ Hmn NLm) _ _ _ _ _ _ E2) as [X2 W2].
  (* the main's shape: K tables, the K globals after the inputs *)
  set (K := List.length stys) in *. set (NX := List.length xs) in *.
  assert (E2' := E2). rewrite Hmain, cexp_tup in E2'.
  destruct (cexps Lb db Gs [] (map XGlob (List.seq (K + NX) (K + NX))) c1) as [[[ts1 codes1] c11]|] eqn:Es1;
    [| discriminate].
  cbn beta iota in E2'. destruct (mk_record ts1 c11) as [mk1 c12] eqn:Em1. injection E2' as -> _ _.
  destruct (cexps_globs _ _ _ _ _ _ _ _ _ Es1) as (_ & LtsK & _).
  rewrite length_seq in LtsK.
  assert (LK : (K + NX)%nat = nt) by (unfold nt; lia).
  subst c2'. set (cE := mk_cst (c_locals c2 ++ [I32; I32]) (c_data c2) (c_insts c2)) in *.
  assert (X3 : ext c2 cE) by apply ext_fresh.
  assert (X13 : ext c1 cE) by (eapply ext_trans; [exact X2 | exact X3]).
  assert (X03 : ext c0 cE) by (eapply ext_trans; [exact X1 | exact X13]).
  assert (Eent : nth_error (wm_funcs M) k = Some fl) by (rewrite <- Ek', Ef_M; apply funcs_at; reflexivity).
  assert (Hmo : mod_ok Lb M cE).
  { exists (ix ++ [reset_carried; clear_func (ctop sts c3'); fl; fs; fd]). rewrite Ef_M, Eix, <- !app_assoc. reflexivity. }
  rewrite Ed_M in Hdat. pose proof (Forall_inv Hdat) as Dd. cbn [d_offset d_bytes] in Dd.
  assert (Hdo : data_ok db (c_data cE) (mem_bytes m) hp)
    by (rewrite Edx in Dd; exact (data_ok_prefix _ _ _ _ _ Dd)).
  assert (LcE : exists a, c_locals cE = I32 :: a).
  { destruct X03 as [[a Ea] _]. rewrite Ea, Ec0. cbn. eexists; reflexivity. }
  destruct LcE as [aL EaL].
  (* the inputs *)
  assert (Hbl : (b + List.length img <= N.to_nat hp)%nat) by lia.
  destruct (enc_rels_fsY m (N.to_nat hp) tab_base db sts facts b img He Hag Hbl Hbb) as (hsc & Lh & Lf & Hh & Hr).
  rewrite N2Nat.id in Hr.
  pose proof A as [g0 [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Hdb : db <= hp) by lia.
  assert (Hdb8 : tab_base < db) by (unfold db, heap_base, tab_hdr, tab_base; lia).
  set (hs := map (fun pc => (Z.of_nat (fst pc), Z.of_nat (snd pc))) hsc).
  set (G0 := map GirWasmTick.raw_rel facts).
  set (jts := combine (List.seq 0 K) stys).
  set (Post := fun (s' : state) (st' : list val) => st' = [V32 0%Z] /\
    exists top (ptr cnt : nat -> Z) (rws : nat -> list gv),
    nth_error (s_globals s') 1 = Some (V32 (Z.of_N top)) /\
    (forall j tys, nth_error sts j = Some tys ->
       ldN (mem_bytes (s_mem s')) (tab_hdr j) = Z.to_N (ptr j) /\
       ld (mem_bytes (s_mem s')) (tab_hdr j + 4) 4 = cnt j /\
       load_table_x sts stys xs facts (mem_bytes m) hp (mem_bytes (s_mem s')) top j tys (ptr j) (cnt j) (rws j)) /\
    (forall i j ti, (i < j)%nat -> (j < nt)%nat -> nth_error sts i = Some ti ->
       Z.to_N (ptr i) + msize (tab_ty ti) * Z.to_N (cnt i) <= Z.to_N (ptr j))).
  set (s0 := mk_state (V32 (Z.of_nat b) :: map default_val aL) g m).
  assert (T0 : map typeof (s_locals s0) = c_locals cE)
    by (rewrite EaL; unfold s0; cbn [s_locals map typeof]; rewrite typeof_defaults; reflexivity).
  destruct F as [|F].
  { unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi. rewrite Ef in Hi. cbn in Hi. discriminate. }
  assert (W : wp M (exec F M) (pro ++ cd ++ cm ++ ([ILocalSet kr; IConst I32 0; ILocalSet (kr + 1)] ++ te ++
                 [IGlobalGet 0; IGlobalSet 1; IConst I32 0])) s0 [] Post).
  { apply wp_app.
    destruct X03 as [[sfx Esfx] _].
    rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
    assert (Ty0 : map typeof (s_locals s0) = c_locals (mk_cst [I32] [] []) ++ repeat I32 (2 * List.length sts) ++ sfx)
      by (rewrite T0, Esfx; cbn; reflexivity).
    destruct (fresh_types (s_locals s0) (mk_cst [I32] [] []) (repeat I32 (2 * List.length sts)) sfx Ty0) as [Ls0 Tsl].
    rewrite repeat_length in Ls0, Tsl.
    apply (in_globals_wp M (exec F M) sts 0 (mk_cst [I32] (c_data c1') (c_insts c1')) Gi pro c0 s0 [] _ (Z.of_nat b) hs Ein).
    - reflexivity.
    - lia.
    - cbn. lia.
    - exact Ls0.
    - exact Tsl.
    - unfold hs. rewrite length_map. exact Lh.
    - intros j pc Ej. unfold hs in Ej. rewrite nth_error_map in Ej.
      destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| discriminate]. injection Ej as <-.
      destruct (Hh j pcn Ejn) as [E1a [E1b _]]. cbn [s0 s_mem fst snd].
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j))) with (N.of_nat (b + 8 * j)) by lia.
      replace (Z.to_N (Z.of_nat b) + N.of_nat (8 * (0 + j) + 4)) with (N.of_nat (b + 8 * j + 4)) by lia.
      assert (Hjl : (j < List.length sts)%nat) by (rewrite <- Lh; apply nth_error_Some; congruence).
      assert (Limg : (8 * List.length sts <= List.length img)%nat) by (destruct (encode_rels_bounds _ _ _ _ He); lia).
      split; [unfold mem_size in *; lia |]. split; [exact E1a | exact E1b].
    - intros ls1 T1 O1 S1.
      set (s1 := with_locals s0 ls1).
      assert (Ent : forall j e v, nth_error Gi j = Some e -> nth_error G0 j = Some v ->
                exists tys rows pcn, nth_error sts j = Some tys /\ nth_error facts j = Some rows /\ nth_error hsc j = Some pcn /\
                  e = (YV (YRaw tys), (1 + 2 * j)%nat) /\ v = GirWasmTick.raw_rel rows /\
                  lslice ls1 (snd e) (nflat (fst e)) = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))]).
      { intros j e v Ee Ev. assert (Hjl : (j < List.length sts)%nat) by (rewrite <- LG0; apply nth_error_Some; congruence).
        destruct (nth_error sts j) as [tys|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts j) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc j) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        rewrite (NG0 j tys Et) in Ee. injection Ee as <-. unfold G0 in Ev. rewrite nth_error_map, Er in Ev. injection Ev as <-.
        exists tys, rows, pcn. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
        split; [cbn; reflexivity |]. split; [reflexivity |].
        cbn [fst snd]. unfold nflat. cbn [flat List.length].
        assert (Ej' : nth_error hs j = Some (Z.of_nat (fst pcn), Z.of_nat (snd pcn))) by (unfold hs; rewrite nth_error_map, Ejn; reflexivity).
        pose proof (S1 j _ Ej') as Es. cbn [c_locals List.length] in Es. exact Es. }
      assert (Hi1 : minv Lb db M cE Gi [] G0 [] n0 hp s1).
      { split; [exact Hmo |]. split; [cbn; rewrite T1; exact T0 |]. split; [exact A |]. split; [exact Hdo |].
        split; [| split; [constructor |]; split; [exact B0 | constructor]].
        apply Forall2_nth_intro; [unfold G0; rewrite length_map; lia |].
        intros j e v Ee Ev. destruct (Ent j e v Ee Ev) as (tys & rows & pcn & Et & Er & Ejn & -> & -> & Es).
        unfold gloc. cbn [fst snd] in Es. cbn [fst snd s1 with_locals s_locals s_mem]. rewrite Es.
        exact (proj1 (Hr j tys rows pcn Et Er Ejn)). }
      (* the host source of every input relation *)
      assert (Hosts : forall jt, In jt jts -> exists its loc fs,
        nth_error Gi (fst jt) = Some (YV (YRaw its), loc) /\ (S loc < List.length (c_locals c0))%nat /\
        nth_error sts (fst jt) = Some its /\ nth_error facts (fst jt) = Some fs /\
        load_host tab_base db (mem_bytes m) hp s1 loc its fs).
      { intros [j tys] Hin. cbn [fst snd].
        apply In_nth_error in Hin as [d Ed]. unfold jts in Ed.
        assert (Hd' : (d < K)%nat).
        { apply nth_error_Some_length' in Ed. rewrite length_combine, length_seq in Ed. lia. }
        destruct (nth_error stys d) as [tys'|] eqn:Esd; [| apply nth_error_None in Esd; unfold K in Hd'; lia].
        rewrite (nth_error_combine' _ _ d d tys' (nth_error_seq' 0 K d Hd') Esd) in Ed.
        injection Ed as <- <-.
        assert (Hjl : (d < List.length sts)%nat) by (fold nt; lia).
        destruct (nth_error sts d) as [its|] eqn:Et; [| apply nth_error_None in Et; lia].
        destruct (nth_error facts d) as [rows|] eqn:Er; [| apply nth_error_None in Er; lia].
        destruct (nth_error hsc d) as [pcn|] eqn:Ejn; [| apply nth_error_None in Ejn; lia].
        assert (Ev : nth_error G0 d = Some (GirWasmTick.raw_rel rows)) by (unfold G0; rewrite nth_error_map, Er; reflexivity).
        destruct (Ent d _ _ (NG0 d its Et) Ev) as (tys2 & rows2 & pcn2 & Et2 & Er2 & Ejn2 & Ee2 & _ & Es2).
        rewrite Et in Et2. injection Et2 as <-. rewrite Er in Er2. injection Er2 as <-.
        rewrite Ejn in Ejn2. injection Ejn2 as <-.
        exists its, (1 + 2 * d)%nat, rows.
        split; [rewrite (NG0 d its Et); reflexivity |].
        split; [rewrite Ec0; cbn [c_locals]; rewrite length_app, repeat_length; cbn [List.length]; lia |].
        split; [reflexivity |]. split; [reflexivity |].
        clear Ee2.
        assert (Es3 : lslice ls1 (1 + 2 * d) 2 = [V32 (Z.of_nat (fst pcn)); V32 (Z.of_nat (snd pcn))])
          by exact Es2.
        destruct (Hr d its rows pcn Et Er Ejn) as [_ Fy].
        destruct (Hh d pcn Ejn) as (_ & _ & Pr & Cr).
        cbn [fsY GirWasmTick.raw_rel] in Fy. destruct Fy as (_ & _ & (Ec' & Clt) & Inb & Rows).
        rewrite length_map in Ec', Inb. unfold inb in Inb.
        exists (Z.of_nat (fst pcn)).
        unfold lv. cbn [s1 s_locals with_locals].
        split; [rewrite <- (Nat.add_0_r (1 + 2 * d)); apply (lslice_at ls1 _ 2 0); rewrite Es3; reflexivity |].
        split.
        { replace (S (1 + 2 * d)) with (1 + 2 * d + 1)%nat by lia. apply (lslice_at ls1 _ 2 1).
          rewrite Es3. cbn. rewrite Ec'. reflexivity. }
        split; [lia |].
        split; [rewrite <- load_raw_tuple_size; exact Inb |].
        split; [lia |].
        exact Rows. }
      apply wp_app. eapply wp_mono; [| apply (wp_with_run _ _ _ _ _ _ (W1 M F G0 s1 [] hp cE X13 Hi1))].
      intros s2 st2 [[-> [hp1 [Gr1 [G' [Ed Hi2]]]]] Run1].
      assert (E1' := E1). rewrite Hdefs in E1'.
      destruct (cdefs_app Lb db _ _ Gi c0 Gs cd c1 E1') as (GsA & cdA & cA & cdB & EA & EB & Ecode).
      rewrite Ecode in Run1.
      destruct (cl_run_app _ _ _ _ _ _ _ _ Run1) as (s2a & st2a & Run1a & Run1b).
      assert (XA1 : ext cA c1) by exact (load_xdefs_static db xs GsA cA Gs cdB c1 Xinst EB).
      assert (XA : ext cA cE) by (eapply ext_trans; [exact XA1 | exact X13]).
      destruct (load_defs_run Lb schema_ok L_arr_list tab_base db (mem_bytes m) hp sts facts db jts Gi c0 GsA cdA cA M F cE s1 [] s2a st2a
        hp EA XA Hmo ltac:(cbn; rewrite T1; exact T0) A (N.le_refl _) (fun _ _ => eq_refl) SOk Hosts Run1a)
        as (-> & hpa & D1 & ptr1 & cnt1 & kl1 & rws1 & EGsA & LD1 & GrA & TA & Slots1 & Order1).
      assert (Lhpa : hp <= hpa) by (destruct GrA as (_ & _ & _ & _ & Lhh); exact Lhh).
      assert (Hdo1 : data_ok db (c_data cE) (mem_bytes (s_mem s2a)) hpa)
        by exact (data_ok_mono _ _ _ _ _ _ (proj2 (proj2 (proj2 GrA))) Hdo).
      destruct (load_xdefs_run db xs GsA cA Gs cdB c1 M F cE s2a [] s2 [] hpa Xinst EB X13 Hmo TA
        (proj1 (proj2 (proj2 GrA))) Hdo1 Run1b)
        as (_ & hpf & D2 & ptr2 & cnt2 & kl2 & EGs & LD2 & GrB & T2 & Slots2 & Order2).
      assert (Ehp : hpf = hp1) by exact (arena_top_eq _ _ _ _ (proj1 (proj2 (proj2 GrB))) (proj1 (proj2 (proj2 Gr1)))).
      subst hpf.
      pose proof GrB as (FrB & _ & AB & MoB).
      assert (LGsA : List.length GsA = (nt + K)%nat).
      { rewrite EGsA, length_app, LD1. unfold jts. rewrite length_combine, length_seq, LG0. fold nt. lia. }
      set (ptr := fun d => if Nat.ltb d K then ptr1 d else ptr2 (d - K)%nat).
      set (cnt := fun d => if Nat.ltb d K then cnt1 d else cnt2 (d - K)%nat).
      set (kl := fun d => if Nat.ltb d K then kl1 d else kl2 (d - K)%nat).
      set (rws := fun d => if Nat.ltb d K then rws1 d else
        match nth_error xs (d - K) with Some x => xdef_rows x | None => [] end).
      (* each table's slot after the definitions: an input table's *)
      assert (SlotE : forall d tys, (d < K)%nat -> nth_error stys d = Some tys -> exists fs',
        nth_error sts d = Some tys /\ nth_error facts d = Some fs' /\
        nth_error Gs (nt + d) = Some (YA (tab_ty tys), kl d) /\
        lslice (s_locals s2) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
        load_slot tab_base db (mem_bytes m) hp (mem_bytes (s_mem s2)) hp1 hp tys fs' (ptr d) (cnt d) (rws d)).
      { intros d tys Hdk Esd.
        assert (Ejt : nth_error jts d = Some (d, tys)).
        { unfold jts. rewrite (nth_error_combine' _ _ d d tys (nth_error_seq' 0 K d Hdk) Esd). reflexivity. }
        destruct (Slots1 d (d, tys) Ejt) as (fs' & Stj & Fj & Dx & Kl & Ids & Slot). cbn [fst snd] in *.
        assert (Ltb : Nat.ltb d K = true) by (apply Nat.ltb_lt; exact Hdk).
        exists fs'. unfold ptr, cnt, kl, rws. cbv beta. rewrite Ltb.
        split; [exact Stj |]. split; [exact Fj |].
        split.
        { rewrite EGs, nth_error_app1 by lia.
          rewrite EGsA, nth_error_app2 by (rewrite LG0; fold nt; lia).
          replace (nt + d - List.length Gi)%nat with d by (rewrite LG0; fold nt; lia). exact Dx. }
        split.
        { rewrite <- Ids. apply lslice_ext. intros i Hq. apply FrB. lia. }
        eapply load_slot_frame; [exact Slot | destruct MoB; lia | | apply N.le_refl].
        intros y Hy. rewrite (proj1 MoB) by exact Hy. reflexivity. }
      (* a built table's *)
      assert (SlotX : forall d x, nth_error xs d = Some x ->
        nth_error Gs (nt + (K + d)) = Some (YA (tab_ty (xdef_tys x)), kl (K + d)%nat) /\
        lslice (s_locals s2) (kl (K + d)%nat) 2 = [V32 (ptr (K + d)%nat); V32 (cnt (K + d)%nat)] /\
        rws (K + d)%nat = xdef_rows x /\
        load_xslot (mem_bytes (s_mem s2)) hp1 hpa x (ptr (K + d)%nat) (cnt (K + d)%nat)).
      { intros d x Ex.
        assert (Ltb : Nat.ltb (K + d) K = false) by (apply Nat.ltb_ge; lia).
        unfold ptr, cnt, kl, rws. cbv beta. rewrite Ltb. replace (K + d - K)%nat with d by lia. rewrite Ex.
        destruct (Slots2 d x Ex) as (Dx & _ & Ids & Slot).
        split.
        { rewrite EGs, nth_error_app2 by lia.
          replace (nt + (K + d) - List.length GsA)%nat with d by lia. exact Dx. }
        split; [exact Ids |]. split; [reflexivity | exact Slot]. }
      (* the result record *)
      apply wp_app. eapply wp_mono; [| apply (wp_with_run _ _ _ _ _ _ (W2 M F G' [] s2 [] hp1 cE X3 Hi2))].
      intros s3 st3 [[T3 [hp3 [Gr3 [v [ws [Ev [-> Rv]]]]]]] Run2].
      assert (E2m := E2). rewrite Hmain in E2m. rewrite LK in E2m.
      assert (Glob : forall d gg, nth_error (List.seq nt nt) d = Some gg -> exists te0,
        nth_error Gs gg = Some (YA te0, kl d) /\
        lslice (s_locals s2) (kl d) 2 = [V32 (ptr d); V32 (cnt d)] /\
        rflat (mem_bytes (s_mem s2)) hp1 (YA te0) [V32 (ptr d); V32 (cnt d)] (GA (rws d))).
      { intros d gg Eg'.
        assert (Hd' : (d < nt)%nat) by (apply nth_error_Some_length' in Eg'; rewrite length_seq in Eg'; exact Eg').
        rewrite nth_error_seq' in Eg' by exact Hd'. injection Eg' as <-.
        destruct (Nat.lt_ge_cases d K) as [Hdk | Hdk].
        - destruct (nth_error stys d) as [tys|] eqn:Esd; [| apply nth_error_None in Esd; unfold K in Hdk; lia].
          destruct (SlotE d tys Hdk Esd) as (fs' & _ & _ & Dx & Ids & (_ & _ & Val & _)).
          exists (tab_ty tys). auto.
        - destruct (nth_error xs (d - K)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold NX in LK; lia].
          destruct (SlotX (d - K)%nat x Ex) as (Dx & Ids & Rw & (_ & _ & Val)).
          replace (K + (d - K))%nat with d in Dx, Ids, Rw, Val by lia.
          exists (tab_ty (xdef_tys x)). rewrite Rw. auto. }
      destruct (load_main_run Lb db Gs (List.seq nt nt) c1 ts cm c2 M F cE s2 [] s3 (rev ws ++ []) hp1 kl ptr cnt rws
        E2m X3 (mod_ok_alloc _ _ _ Hmo) T2 AB Glob Run2)
        as (Est3 & _ & Grm & _ & Words).
      pose proof Gr3 as [_ [Tg3 [A3 Mo3]]]. pose proof Gr1 as [_ [Tg1 [_ Mo1]]].
      assert (Ehp3 : hp3 = hp1 + msize (YT ts)) by exact (arena_top_eq _ _ _ _ A3 (proj1 (proj2 (proj2 Grm)))).
      assert (Lws : List.length ws = 1%nat).
      { apply (f_equal (@List.length val)) in Est3. rewrite length_app, length_rev in Est3.
        cbn in Est3. lia. }
      destruct ws as [|w [|w' ws]]; cbn [List.length] in Lws; try lia.
      cbn [rev app] in Est3. injection Est3 as ->.
      cbn [rflat] in Rv. destruct v as [| | | | tabs | | | | | | ]; try contradiction.
      destruct Rv as [Rp Hfl].
      pose proof A3 as [g3 [Eg3 [Hle3 [H83 [H323 Hpg3]]]]].
      assert (Eg3t : g3 = V32 z1 :: g'').
      { assert (E : tl (s_globals s3) = tl g) by (rewrite Tg3, Tg1; reflexivity). rewrite Eg3 in E. exact E. }
      assert (Lhp : hp <= hp1) by (destruct Mo1; lia).
      (* the epilogue: the result record in [kr], each table's header *)
      cbn [app].
      assert (Nk0 : nth_error (c_locals cE) kr = Some I32)
        by (unfold cE, kr; cbn [c_locals]; rewrite <- (Nat.add_0_r (List.length (c_locals c2))); rewrite nth_app_len; reflexivity).
      assert (Nk1 : nth_error (c_locals cE) (kr + 1) = Some I32) by (unfold cE, kr; cbn [c_locals]; rewrite nth_app_len; reflexivity).
      destruct (ltyp s3 (c_locals cE) kr I32 T3 Nk0) as [w0 [K0 Tw0]].
      apply (wp_lset' M _ kr _ s3 [] _ (V32 (Z.of_N hp1)) w0 K0 Tw0).
      set (s4 := setl s3 kr (V32 (Z.of_N hp1))).
      assert (T4 : map typeof (s_locals s4) = c_locals cE) by (eapply typeof_setl'; [exact K0 | exact Tw0 | exact T3]).
      apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z.
      destruct (ltyp s4 (c_locals cE) (kr + 1) I32 T4 Nk1) as [w1 [K1 Tw1]].
      apply (wp_lset' M _ (kr + 1) _ s4 [] _ (V32 0) w1 K1 Tw1).
      set (s5 := setl s4 (kr + 1) (V32 0)).
      assert (Kr5 : lv s5 kr (V32 (Z.of_N hp1))).
      { unfold s5, lv. rewrite (setl_ne s4 (kr + 1) (V32 0) kr w1 K1) by lia. eapply lv_setl_same. exact K0. }
      assert (Kf5 : lv s5 (kr + 1) (V32 0)) by (eapply lv_setl_same; exact K1).
      assert (Mem5 : s_mem s5 = s_mem s3) by (unfold s5, s4; rewrite !setl_mem; reflexivity).
      assert (Glob5 : s_globals s5 = s_globals s3) by (unfold s5, s4; rewrite !setl_globals; reflexivity).
      assert (Hdbt : tab_hdr (0 + List.length ts) + 8 = db) by (rewrite Lts; reflexivity).
      apply (tabs_out_wp M (exec F M) kr (kr + 1) ts (offsets 0 ts) 0 _ s5 [] Post (Z.of_N hp1) 0 z1 te Ete Kr5 Kf5
        ltac:(lia) ltac:(lia)).
      + rewrite Mem5. unfold mem_size in *. lia.
      + lia.
      + rewrite Glob5, Eg3, Eg3t. reflexivity.
      + intros i t off Eti Eoi. rewrite Mem5. rewrite N2Z.id in Hfl.
        destruct (flds_nth _ _ _ _ _ i t off Hfl Eti Eoi) as [vi [Evi Hvi]].
        pose proof (load_types_nth ts sts Tts) as Tn.
        destruct (nth_error sts i) as [tys|] eqn:Esi;
          [| apply nth_error_None in Esi; apply nth_error_Some_length' in Eti; lia].
        rewrite N2Z.id.
        destruct (Tn i t tys Eti Esi) as [-> | ->]; cbn [slot_size].
        * cbn [rmem] in Hvi. destruct vi; try contradiction; destruct Hvi as [Hin _];
            (split; [unfold inb in Hin; unfold mem_size in *; lia | right; unfold db in Hdb; lia]).
        * cbn [rmem] in Hvi. destruct vi; try contradiction. destruct Hvi as [Hin _].
          split; [unfold inb in Hin; unfold mem_size in *; lia | right; unfold db in Hdb; lia].
      + intros s6 Gl6 Pg6 _ Ag6 Te6.
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t. cbn [nth_error].
        apply wp_cons. cbn [step exec_basic]. rewrite Gl6, Glob5, Eg3, Eg3t.
        cbn [set_val typeof vt_eqb with_globals].
        apply wp_cons. cbn [step exec_basic mkval]. change (wrap I32 0) with 0%Z. apply wp_nil.
        split; [reflexivity |].
        cbn [with_globals s_globals s_mem].
        set (mf := mem_bytes (s_mem s6)). set (m3 := mem_bytes (s_mem s3)).
        rewrite Mem5 in Te6, Ag6. fold m3 mf in Te6, Ag6.
        exists hp3, ptr, cnt, rws. split; [reflexivity |].
        split.
        * intros j tys Ej.
          assert (Hj : (j < nt)%nat) by (apply nth_error_Some_length' in Ej; exact Ej).
          assert (Gj : nth_error (List.seq nt nt) j = Some (nt + j)%nat) by (rewrite nth_error_seq' by exact Hj; reflexivity).
          assert (Hdr : forall te0, nth_error Gs (nt + j) = Some (YA te0, kl j) ->
            ldN mf (tab_hdr j) = Z.to_N (ptr j) /\ ld mf (tab_hdr j + 4) 4 = cnt j).
          { intros te0 GsKj.
            destruct (Words j (nt + j)%nat te0 Gj GsKj) as (off & Etj & Eoj & W0 & W4).
            pose proof (tabs_eff_nth _ _ _ _ _ _ j _ off Te6 Etj Eoj) as Tj. cbn [Nat.add] in Tj.
            destruct Tj as (H0 & H4 & _).
            rewrite N2Z.id in H0, H4. unfold m3 in H0, H4.
            split; [unfold ldN; rewrite H0, W0; reflexivity | rewrite H4, W4; reflexivity]. }
          destruct (Nat.lt_ge_cases j K) as [Hjk | Hjk].
          -- destruct (nth_error stys j) as [tys'|] eqn:Esj; [| apply nth_error_None in Esj; unfold K in Hjk; lia].
             destruct (SlotE j tys' Hjk Esj) as (fsj & Stj & Fj & Dj & _ & Slot).
             rewrite Ej in Stj. injection Stj as <-.
             destruct (Hdr _ Dj) as [Hd0 Hd4].
             split; [exact Hd0 |]. split; [exact Hd4 |].
             left. split; [exact Hjk |]. split; [exact Esj |].
             exists fsj. split; [exact Fj |].
             assert (Slot3 : load_slot tab_base db (mem_bytes m) hp m3 hp3 hp tys fsj (ptr j) (cnt j) (rws j)).
             { eapply load_slot_frame; [exact Slot | lia | | apply N.le_refl].
               intros y Hy. exact (proj1 (proj2 (proj2 (proj2 Grm))) y Hy). }
             apply (load_slot_final _ _ _ _ _ _ _ _ _ _ _ _ mf hp3 Slot3 (N.le_refl _)).
             intros y Hy. apply Ag6. right.
             destruct Slot3 as (Lo3 & _).
             replace (0 + List.length ts)%nat with nt by (rewrite Lts; reflexivity).
             assert (Hdbe : tab_hdr nt + 8 = db) by reflexivity. lia.
          -- destruct (nth_error xs (j - K)) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold NX in LK; lia].
             destruct (SlotX (j - K)%nat x Ex) as (Dx & _ & _ & Slot).
             replace (K + (j - K))%nat with j in Dx, Slot by lia.
             assert (Etys : tys = xdef_tys x).
             { pose proof (Xsts (j - K)%nat x Ex) as Ex'. replace (K + (j - K))%nat with j in Ex' by lia.
               rewrite Ej in Ex'. injection Ex' as <-. reflexivity. }
             subst tys.
             destruct (Hdr _ Dx) as [Hd0 Hd4].
             split; [exact Hd0 |]. split; [exact Hd4 |].
             right. split; [exact Hjk |]. exists x. split; [exact Ex |]. split; [reflexivity |].
             destruct Slot as (Lo & Hi' & V).
             split; [lia |]. split; [lia |].
             destruct V as (_ & _ & [Ecnt _] & _). exact Ecnt.
        * intros i j ti Lt Lj Ei.
          destruct (Nat.lt_ge_cases j K) as [Hjk | Hjk].
          -- assert (Hi' : (i < K)%nat) by lia.
             destruct (nth_error stys i) as [tsi|] eqn:Esi; [| apply nth_error_None in Esi; unfold K in Hi'; lia].
             assert (Eit : nth_error jts i = Some (i, tsi)).
             { unfold jts. rewrite (nth_error_combine' _ _ i i tsi (nth_error_seq' 0 K i Hi') Esi). reflexivity. }
             destruct (Slots1 i (i, tsi) Eit) as (_ & Sti & _). cbn [fst snd] in Sti. rewrite Ei in Sti. injection Sti as <-.
             assert (Li : Nat.ltb i K = true) by (apply Nat.ltb_lt; lia).
             assert (Lj' : Nat.ltb j K = true) by (apply Nat.ltb_lt; lia).
             unfold ptr, cnt. cbv beta. rewrite Li, Lj'.
             exact (Order1 i j (i, ti) Lt ltac:(unfold jts; rewrite length_combine, length_seq; unfold K in *; lia) Eit).
          -- assert (Lj' : Nat.ltb j K = false) by (apply Nat.ltb_ge; lia).
             destruct (nth_error xs (j - K)) as [xj|] eqn:Exj; [| apply nth_error_None in Exj; unfold NX in LK; lia].
             destruct (Slots2 (j - K)%nat xj Exj) as (_ & _ & _ & (Loj & _)).
             destruct (Nat.lt_ge_cases i K) as [Hik | Hik].
             ++ assert (Li : Nat.ltb i K = true) by (apply Nat.ltb_lt; lia).
                destruct (nth_error stys i) as [tsi|] eqn:Esi; [| apply nth_error_None in Esi; unfold K in Hik; lia].
                assert (Eit : nth_error jts i = Some (i, tsi)).
                { unfold jts. rewrite (nth_error_combine' _ _ i i tsi (nth_error_seq' 0 K i Hik) Esi). reflexivity. }
                destruct (Slots1 i (i, tsi) Eit) as (_ & Sti & _ & _ & _ & _ & (_ & Hii & _)).
                cbn [fst snd] in Sti, Hii. rewrite Ei in Sti. injection Sti as <-.
                unfold ptr, cnt. cbv beta. rewrite Li, Lj'. lia.
             ++ assert (Li : Nat.ltb i K = false) by (apply Nat.ltb_ge; lia).
                destruct (nth_error xs (i - K)) as [xi|] eqn:Exi; [| apply nth_error_None in Exi; unfold NX in LK; lia].
                assert (Eti : ti = xdef_tys xi).
                { pose proof (Xsts (i - K)%nat xi Exi) as E'. replace (K + (i - K))%nat with i in E' by lia.
                  rewrite Ei in E'. injection E' as <-. reflexivity. }
                subst ti. unfold ptr, cnt. cbv beta. rewrite Li, Lj'.
                exact (Order2 (i - K)%nat (j - K)%nat xi ltac:(lia) ltac:(unfold NX in LK; lia) Exi). }
  (* the call *)
  unfold invoke in Hi. cbn [step] in Hi. rewrite Eent in Hi.
  rewrite Ef in Hi. cbn [fn_params fn_results fn_body List.length Nat.leb firstn rev app args_ok typeof vt_eqb andb skipn] in Hi.
  unfold call_locals in Hi. cbn [fn_params fn_locals app] in Hi.
  replace (match c_locals c2 ++ [I32; I32] with [] => [] | _ :: l => l end) with aL in Hi
    by (change (c_locals c2 ++ [I32; I32]) with (c_locals cE); rewrite EaL; reflexivity).
  cbn [s_globals s_mem] in Hi.
  rewrite exec_S in Hi.
  fold s0 in Hi.
  unfold wp in W.
  destruct (seq (step M (exec F M)) _ s0 []) as [s1 st1 | [|j] s1 st1 | s1 st1 | |] eqn:Es;
    cbn [call_out] in Hi; try discriminate; try contradiction.
  destruct W as [-> Hpost].
  cbn [List.length Nat.eqb] in Hi. injection Hi as <- <-. exact Hpost.
Qed.



Timeout 300 Print Assumptions load_exec_x.

End LoadX.
