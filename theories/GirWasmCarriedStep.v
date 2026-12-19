(** * Top-down carried step assembly

    The Section hypotheses below are the outstanding execution obligations,
    not axioms exported by this file. After End they are explicit arguments.
    In particular no hypothesis asserts correctness of the whole invocation.
    The ordinary prefix, final store, decoding, and GIR/server composition
    are assembled here from the existing closed theorems.

    A step input names its compiler ([si_v]): [compile_carried], or its
    keep-view variant [GirWasmKeepView.compile_carried_v], whose step
    function first saves each header's row pointer into locals after
    every other ([save_code], [entry_state]) and ends with its own keep
    ([cp_epi]); its code from the input code to the row results is
    [cstep]'s, so the plan and the prefix and suffix theorems are shared.
    The keep of the variant is assembled in GirWasmCarriedStepV. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried
  GirInPlace GirFrame WasmSub WasmCodec GirWasm GirWasmProof GirWasmFrag GirWasmLoop GirWasmSim
  GirWasmSimAll GirWasmFoot GirWasmFootCons GirWasmLibFoot GirWasmFootAll GirWasmTick
  GirWasmTickOut GirWasmFootOut GirWasmCarried GirWasmCarriedOwn
  GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedTail
  GirWasmCarriedEntry GirWasmCarriedFinish GirWasmCarriedScanValue
  GirWasmCarriedInput GirWasmCarriedLoad GirWasmCarriedStepObl
  GirWasmCarriedKeepCtl GirWasmCarriedLayout GirWasmCarriedKeepMem GirWasmCarriedKeepTrack
  GirWasmCarriedKeepRun Carried GirServer GirWasmLibCongr GirWasmNoIns
  GirWasmKeepView GirWasmKeepViewObl GirWasmKeepViewRun.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Record step_input := {
  si_fuel : nat; si_prog : prog; si_gc : gcodec;
  si_ins : list (list ty); si_sts : list (list ty); si_outs : list (list ty);
  si_module : wmodule; si_rows : list (list gv);
  si_facts : list (list (list value)); si_base : nat; si_image : list Ascii.ascii;
  si_hp : N; si_top : N; si_tail : list val; si_mem : mem; si_entry : nat; si_v : bool
}.
Definition si_globals q := V32 (Z.of_N (si_hp q)) :: V32 (Z.of_N (si_top q)) :: si_tail q.

(** The compiler [si_v] names: [compile_carried], or the keep-view
    variant (its dump on the carried schemas). *)
Definition compile_var (v : bool) (L : prim_lib) (step load dump : gprog) (ins sts outs : list (list ty)) : option wmodule :=
  if v then compile_carried_v L step load dump ins sts sts outs else compile_carried L step load dump ins sts outs.
Definition cstep_var (v : bool) (L : prim_lib) (db : N) (p : gprog) (ins sts outs : list (list ty)) (c : GirWasm.cst) :
    option (func * GirWasm.cst) :=
  if v then cstep_v L db p ins sts outs c else GirWasm.cstep L db p ins sts outs c.

(** Every byte of every static data segment lies outside every table's
    reserved capacity [cbuf, cend): an in-place insertion may write anywhere
    in that capacity (GirWasmCarriedDataNeed's countermodel), so without
    this the static data need not survive a step. Load builds the tables in
    the arena above the data; a step keeps a capacity in place, or moves it
    into the gap above global 1, or allocates it above the arena base. *)
Definition caps_apart (M : wmodule) (sts : list (list ty)) (m : N -> byte) : Prop :=
  forall j tys d, nth_error sts j = Some tys -> In d (wm_data M) ->
    outs (cbuf m j) (cend m j tys) (d_offset d) (N.of_nat (List.length (d_bytes d))).

(** Self-payload separation is needed by pins_pre as well as inter-table
    cown. It must be restored for the NEXT call, not silently assumed then.
    So must the capacities' separation from the static data. *)
Definition carried_ready M sts rows g m :=
  cinv_owned M sts rows g m /\
  (forall j tys rs, nth_error sts j = Some tys -> nth_error rows j = Some rs ->
    ins_payloads_out (mem_bytes m) j tys (List.length rs)) /\
  caps_apart M sts (mem_bytes m).

(** A step's precondition, for the code a generator [gen] makes, with
    [rep fuel prog] what the carried tables stand for. The theorems about
    the input code, the prefix, the suffix and the keep read neither the
    first conjunct nor the last; a generator's own facts (its plan,
    [step_generated_plan_of]; its GIR tick theorem) read them. *)
Definition step_pre_by (gen : nat -> prog -> option gcodec) (rep : nat -> prog -> ctabs -> db -> Prop)
    L q : Prop :=
  gen (si_fuel q) (si_prog q) = Some (si_gc q) /\
  compile_var (si_v q) L (gk_step (si_gc q)) (gk_load (si_gc q)) (gk_dump (si_gc q))
    (si_ins q) (si_sts q) (si_outs q) = Some (si_module q) /\
  find_export step_name (wm_exports (si_module q)) = Some (EFunc (si_entry q)) /\
  carried_ready (si_module q) (si_sts q) (si_rows q) (si_globals q) (si_mem q) /\
  forallb (forallb flat_col) (si_sts q) = true /\
  encode_rels (si_ins q) (si_facts q) (si_base q) = Some (si_image q) /\
  wc_agrees (getm (si_mem q)) (si_base q) (si_image q) /\
  N.of_nat (si_base q + List.length (si_image q)) <= si_hp q /\
  si_top q <= N.of_nat (si_base q) /\
  exists state inputs, rep (si_fuel q) (si_prog q) (map GA (si_rows q)) state /\
    si_facts q = split_rels (gk_rels (si_gc q)) (norm inputs).

(** genh_b's: the same conjunction, parameterized by [use_ins]. *)
Definition step_pre_b (use_ins : bool) L q : Prop :=
  step_pre_by (genh_checked_b use_ins) (fun _ => crep) L q.

(** genh's: the same conjunction, so positional destructs still work. *)
Definition step_pre L q : Prop := step_pre_b true L q.

Record carried_step_plan := {
  cp_fn : func; cp_Gi : list (gty * nat); cp_ip : list instr; cp_c0 : GirWasm.cst;
  cp_Gt : list (gty * nat); cp_tp : list instr; cp_ct : GirWasm.cst;
  cp_ks : list nat; cp_c : GirWasm.cst; cp_cE : GirWasm.cst;
  cp_es : list ge; cp_tables : list ge;
  cp_Gs : list (gty * nat); cp_cd : list instr; cp_c1 : GirWasm.cst;
  cp_ts : list gty; cp_ce : list instr; cp_c2 : GirWasm.cst;
  cp_suffix : list instr; cp_tgs : list gty;
  cp_kp : nat; cp_ke : nat; cp_kscan : nat; cp_kl : nat;
  cp_kd : nat; cp_kf : nat; cp_kq : nat; cp_kh : nat
}.
Definition cp_prefix p := (cp_tp p ++ counts_pro 0 (cp_ks p)) ++ (cp_cd p ++ cp_ce p).
Definition cp_keep q p :=
  [IGlobalGet 1; ILocalSet (cp_kd p); IConst I32 0; ILocalSet (cp_kf p);
   IGlobalGet 1; ILocalGet 0; IRel I32 RGtU;
   IIf None [IConst I32 1; ILocalSet (cp_kf p)] [];
   ILocalGet (cp_kf p); IEqz I32;
   IIf None (keep_tabs (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p)
     (cp_kd p) (cp_kf p) (cp_kq p) 0 (cp_tgs p) (si_sts q)) []].
Definition cp_finish p :=
  [ILocalGet (cp_kf p); IIf None [IGlobalGet 0; IGlobalSet 1]
    [ILocalGet (cp_kd p); IGlobalSet 1]; ILocalGet (cp_kh p)].

(** The keep-view variant: the saved-pointer locals (after [kq]), the
    saves (the function's first code), its keep, and the function's end. *)
Definition cp_kps q p : list nat :=
  if si_v q then List.seq (S (cp_kq p)) (List.length (si_sts q)) else [].
Definition save_code q p : list instr := saves 0 (cp_kps q p).
Definition cp_keep_v q p :=
  [IGlobalGet 1; ILocalSet (cp_kd p); IConst I32 0; ILocalSet (cp_kf p);
   IGlobalGet 1; ILocalGet 0; IRel I32 RGtU;
   IIf None [IConst I32 1; ILocalSet (cp_kf p)] [];
   ILocalGet (cp_kf p); IEqz I32;
   IIf None (deep_keeps 0 (cp_kf p) (si_sts q) ++ keep_tabs (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p)
     (cp_kd p) (cp_kf p) (cp_kq p) 0 (map no_ya (cp_tgs p)) (si_sts q)) []].
Definition cp_epi q p : list instr :=
  if si_v q then keep_lows 0 (cp_kps q p) (cp_tgs p) ++ cp_keep_v q p ++ cp_finish p
  else cp_keep q p ++ cp_finish p.

(** The state the input code starts from: the call's, after the saves. *)
Definition entry_state q p : state :=
  saved_state (mem_bytes (si_mem q)) 0 (cp_kps q p)
    (mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q)).

Lemma cp_kps_h : forall q p, si_v q = false -> cp_kps q p = [].
Proof. intros q p V. unfold cp_kps. rewrite V. reflexivity. Qed.

Lemma entry_state_h : forall q p, si_v q = false ->
  entry_state q p = mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q).
Proof. intros q p V. unfold entry_state. rewrite (cp_kps_h q p V). reflexivity. Qed.

(** Exact compiler origins for the plan's code and scratch locals. These
    equations prevent a plan from arbitrarily repartitioning the body. *)
Definition plan_code L q p : Prop :=
  cstep_var (si_v q) L (heap_base (List.length (si_sts q))) (gk_step (si_gc q))
    (si_ins q) (si_sts q) (si_outs q) (GirWasm.mk_cst [] [] []) = Some (cp_fn p, cp_cE p) /\
  in_globals 0 (si_ins q) (GirWasm.mk_cst [I32] [] []) = (cp_Gi p, cp_ip p, cp_c0 p) /\
  exists tc cc cx mk cr kr c3 c4 epi c5 te c6 c7 c8 c9 c10,
    cexps L (heap_base (List.length (si_sts q))) (cp_Gs p) [] (cp_tables p) (cp_c2 p) = Some (tc, cc, cx) /\
    mk_record (cp_ts p ++ tc) cx = (mk, cr) /\
    fresh_vt I32 cr = (kr, c3) /\ fresh_vt I32 c3 = (cp_kf p, c4) /\
    rows_epi kr (cp_ts p ++ tc) (si_outs q) c4 = Some (epi, cp_kh p, c5) /\
    tabs_out kr (cp_kf p) 0 tc (skipn (List.length (si_outs q)) (offsets 0 (cp_ts p ++ tc))) = Some te /\
    fresh_vt I32 c5 = (cp_kp p, c6) /\ fresh_vt I32 c6 = (cp_ke p, c7) /\
    fresh_vt I32 c7 = (cp_kscan p, c8) /\ fresh_vt I32 c8 = (cp_kl p, c9) /\
    fresh_vt I32 c9 = (cp_kd p, c10) /\ fresh_kq (si_v q) (List.length (si_sts q)) c10 = (cp_kq p, cp_cE p) /\
    cp_tgs p = tc /\ List.length (cp_ts p) = List.length (si_outs q) /\
    List.length tc = List.length (si_sts q) /\
    cp_suffix p = cc ++ mk ++ [ILocalSet kr; IConst I32 0; ILocalSet (cp_kf p)] ++ epi ++ te.

Definition plan_static L q p : Prop :=
  nth_error (wm_funcs (si_module q)) (si_entry q) = Some (cp_fn p) /\
  fn_params (cp_fn p) = [I32] /\ fn_results (cp_fn p) = [I32] /\
  fn_body (cp_fn p) = save_code q p ++ cp_ip p ++ cp_prefix p ++ cp_suffix p ++ cp_epi q p /\
  gp_main (gk_step (si_gc q)) = XTup (cp_es p ++ cp_tables p) /\
  Forall carried_tail_expr (cp_tables p) /\
  tab_globals 0 (si_sts q) (cp_c0 p) = (cp_Gt p, cp_tp p, cp_ct p) /\
  fresh_i32s (List.length (si_sts q)) (cp_ct p) = (cp_ks p, cp_c p) /\
  ext (cp_c p) (cp_cE p) /\ ext (cp_c2 p) (cp_cE p) /\
  forallb okA (gp_defs (gk_step (si_gc q))) = true /\ forallb okA (cp_es p) = true /\
  cdefs L (heap_base (List.length (si_sts q))) (cp_Gi p ++ cp_Gt p)
    (gp_defs (gk_step (si_gc q))) (cp_c p) = Some (cp_Gs p, cp_cd p, cp_c1 p) /\
  cexps L (heap_base (List.length (si_sts q))) (cp_Gs p) [] (cp_es p) (cp_c1 p) =
    Some (cp_ts p, cp_ce p, cp_c2 p) /\
  mod_ok L (si_module q) (cp_cE p) /\
  Forall (fun d => heap_base (List.length (si_sts q)) <= d_offset d) (wm_data (si_module q)) /\
  mbound (List.length (c_locals (cp_c0 p))) (cp_Gi p) /\
  Forall (fun e => yfree (fst e) = true) (cp_Gi p) /\
  forallb (forallb wc_flat) (si_outs q) = true /\ plan_code L q p /\
  exists data_tail, In (mk_data (heap_base (List.length (si_sts q)))
    (c_data (cp_cE p) ++ data_tail)) (wm_data (si_module q)).

Definition entry_ready q p s (st : list val) : Prop :=
  st = [] /\ map typeof (s_locals s) = c_locals (cp_cE p) /\
  s_globals s = si_globals q /\
  cinv_owned (si_module q) (si_sts q) (si_rows q) (s_globals s) (s_mem s) /\
  data_ok (heap_base (List.length (si_sts q))) (c_data (cp_cE p))
    (mem_bytes (s_mem s)) (si_top q) /\
  fenv tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s))
    (si_hp q) (s_locals s) (cp_Gi p) (map raw_rows (si_facts q)) /\
  fenv (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s))
    (si_hp q) (s_locals s) (cp_Gi p) (map raw_rows (si_facts q)).

Definition prefix_ready L q p s st : Prop :=
  exists hp G vs ws,
    run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q))
      (gp_defs (gk_step (si_gc q))) = Some G /\ gevals G [] (cp_es p) = Some vs /\
    st = rev ws /\
    minv L (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p)
      (cp_Gs p) [] G [] (List.length (c_locals (cp_c1 p))) hp s /\
    fenv tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (s_locals s) (cp_Gs p) G /\
    fenv (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (s_locals s) (cp_Gs p) G /\
    fsYs tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs /\
    fsYs (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s)) hp (cp_ts p) ws vs /\
    cinv_owned (si_module q) (si_sts q) (si_rows q) (s_globals s) (s_mem s).

Definition suffix_ready q p rd tabs rows h hp s : Prop :=
  ir_step (gk_step (si_gc q)) (si_facts q) (tagged (si_rows q)) = Some (rd, tabs) /\
  map erase tabs = map GA rows /\ List.length rows = List.length (si_sts q) /\
  arena (s_globals s) (s_mem s) hp /\
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N (si_top q)) :: si_tail q /\
  lv s (cp_kh p) (V32 (Z.of_N h)) /\
  saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q)
    (N.of_nat (si_base q)) hp h (si_outs q) rd s /\
  (forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s)) hp j tys rs).

(** The boundary the keep epilogue needs where the suffix ends (memory
    [m]: the next tables [rows], the row results [rd] at [h]): local 0 is
    the inputs' base; the keep scratch locals hold i32s and are not local
    0; each next table's capacity lies below global 1 or above the base,
    outside the headers and apart from every other table's capacity
    (fresh arrays are allocated apart, a capacity kept in place was apart
    by the carried invariant); each table keeps its footprints outside the
    headers, the gap and every other capacity, and its self-payload
    separation ([ownF]); low-water facts ([lwf1x]/[lwf2]: [lwf1x] is
    [lwf1], or no gap and a nonempty capacity at or above the base, which
    the keep never moves into the empty gap); the outputs
    outside the headers, the gap and every capacity ([outsF]); the static
    data intact below global 1 and apart from the capacities ([dataF]).
    All facts the real code establishes; GirWasmCarriedKeepRun.keep_all_wp
    runs the keep code from it. *)
Definition suffix_bound q p (rd : list (list (list value))) rows (h hp : N) s : Prop :=
  let m := mem_bytes (s_mem s) in
  let sts := si_sts q in
  lv s 0 (V32 (Z.of_N (N.of_nat (si_base q)))) /\
  ~ In 0%nat [cp_kp p; cp_ke p; cp_kscan p; cp_kl p; cp_kd p; cp_kf p; cp_kq p] /\
  (exists zp ze zs zl zq zd zf, lv s (cp_kp p) (V32 zp) /\ lv s (cp_ke p) (V32 ze) /\
     lv s (cp_kscan p) (V32 zs) /\ lv s (cp_kl p) (V32 zl) /\ lv s (cp_kq p) (V32 zq) /\
     lv s (cp_kd p) (V32 zd) /\ lv s (cp_kf p) (V32 zf)) /\
  N.of_nat (si_base q) <= hp /\
  (forall k tk, nth_error sts k = Some tk ->
     msize (tab_ty tk) < 2 ^ 32 /\
     (cend m k tk <= si_top q \/ N.of_nat (si_base q) <= cbuf m k) /\
     outs tab_base (heap_base (List.length sts)) (cbuf m k) (cend m k tk - cbuf m k)) /\
  (forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
     outs (cbuf m i) (cend m i ti) (cbuf m j) (cend m j tj - cbuf m j)) /\
  (forall k tk rk, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     ownF sts hp (si_top q) (N.of_nat (si_base q)) m (si_top q) (si_top q) m k tk rk) /\
  (forall k tk rk tg, nth_error sts k = Some tk -> nth_error rows k = Some rk ->
     nth_error (cp_tgs p) k = Some tg ->
     lwf1x (si_top q) (N.of_nat (si_base q)) m k tk (List.length rk) /\
     lwf2 (si_top q) m k tk (List.length rk) tg) /\
  outsF sts (si_outs q) rd hp h (si_top q) (N.of_nat (si_base q)) m m /\
  dataF (si_module q) sts (si_top q) m m.

Lemma map_GA_inj : forall l l', map GA l = map GA l' -> l = l'.
Proof.
  induction l as [|x l IH]; intros [|y l'] E; cbn in E; try discriminate; [reflexivity |].
  injection E as -> E. f_equal. exact (IH _ E).
Qed.

Definition keep_control q p h hp s (st : list val) : Prop :=
  st = [] /\ arena (s_globals s) (s_mem s) hp /\
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N (si_top q)) :: si_tail q /\
  lv s (cp_kh p) (V32 (Z.of_N h)) /\
  exists flag d, lv s (cp_kf p) (V32 flag) /\ lv s (cp_kd p) (V32 (Z.of_N d)).
Definition kept_top flag (d hp : N) := if Z.eqb (wrap I32 flag) 0 then d else hp.

(** Keep the actual execution history at each boundary: semantic values
    alone do not recover pointer provenance or scratch-local initialization. *)
Definition step_reached q p F code s st :=
  seq (step (si_module q) (exec F (si_module q))) code
    (entry_state q p)
    [] = ONormal s st.
Definition suffix_reached q p F := step_reached q p F (cp_ip p ++ cp_prefix p ++ cp_suffix p).

Lemma wp_record_run : forall M run code s st P,
  wp M run code s st P -> wp M run code s st (fun s' st' =>
    seq (step M run) code s st = ONormal s' st' /\ P s' st').
Proof. intros. unfold wp in *. destruct (seq (step M run) code s st); auto. Qed.

Lemma cstep_var_sig : forall v L db pr ins sts outs c fn cE, cstep_var v L db pr ins sts outs c = Some (fn, cE) ->
  fn_params fn = [I32] /\ fn_results fn = [I32] /\ fn_locals fn = skipn 1 (c_locals cE).
Proof.
  intros [|] L db pr ins sts outs c fn cE H; cbn [cstep_var] in H.
  - exact (cstep_v_sig _ _ _ _ _ _ _ _ _ H).
  - destruct (cstep_body_prefix L _ _ _ _ _ _ _ _ H)
      as (Gi & ip & c0 & Gt & tp & ct & ks & c' & Gs & cd & c1 & ts & cm & c2 & rest &
        _ & _ & _ & _ & _ & Pa & Re & Lo & _). auto.
Qed.

Lemma lv_i32_at : forall s cF k, map typeof (s_locals s) = cF -> nth_error cF k = Some I32 -> exists z, lv s k (V32 z).
Proof.
  intros s cF k E H. destruct (ltyp s cF k I32 E H) as [w [K T]].
  destruct w as [z|z]; [exists z; exact K | discriminate].
Qed.

Lemma state_eta : forall s, s = mk_state (s_locals s) (s_globals s) (s_mem s).
Proof. intros []. reflexivity. Qed.

(** The saved-pointer locals: i32 locals after every other. *)
Lemma cp_kps_typed : forall L q p, plan_static L q p -> forall kp, In kp (cp_kps q p) ->
  nth_error (c_locals (cp_cE p)) kp = Some I32 /\ (S (cp_kq p) <= kp)%nat.
Proof.
  intros L q p Static kp Hk.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E11 & _).
  destruct (fresh_kq_eq _ _ _ _ _ E11) as [Ekq EcE].
  unfold cp_kps in Hk. destruct (si_v q); [| destruct Hk].
  apply in_seq in Hk. split; [| lia].
  rewrite EcE. cbn [c_locals]. rewrite nth_error_app2 by lia. rewrite <- Ekq.
  replace (kp - cp_kq p)%nat with (S (kp - S (cp_kq p))) by lia. cbn [app nth_error].
  apply nth_error_repeat. lia.
Qed.

(** The call's locals, typed as the function's. *)
Lemma call_state_types : forall L q p, plan_static L q p ->
  map typeof (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) = c_locals (cp_cE p).
Proof.
  intros L q p Static.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as [Step [Input _]].
  destruct (cstep_var_sig _ _ _ _ _ _ _ _ _ _ Step) as (_ & _ & Locals).
  pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct.
  pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
  assert (X0 : ext (cp_c0 p) (cp_cE p)).
  { eapply ext_trans; [| exact X]. apply (ext_trans (cp_c0 p) (cp_ct p) (cp_c p)).
    - rewrite Ct. apply ext_fresh.
    - rewrite Cc. apply ext_fresh. }
  destruct (in_globals_static _ _ _ _ _ _ Input) as [Ec0 _].
  destruct X0 as [[sfx Esfx] _]. rewrite Ec0 in Esfx. cbn [c_locals] in Esfx.
  unfold call_locals. rewrite map_app, typeof_defaults, Locals, Esfx. reflexivity.
Qed.

Lemma call_kps_typed : forall L q p, plan_static L q p -> forall k, In k (cp_kps q p) ->
  exists z, lv (mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q)) k (V32 z).
Proof.
  intros L q p Static k Hk. apply (lv_i32_at _ (c_locals (cp_cE p))).
  - exact (call_state_types L q p Static).
  - exact (proj1 (cp_kps_typed L q p Static k Hk)).
Qed.

Lemma entry_state_types : forall L q p, plan_static L q p ->
  map typeof (s_locals (entry_state q p)) = c_locals (cp_cE p).
Proof.
  intros L q p Static. unfold entry_state.
  rewrite (saved_state_types _ _ _ _ (call_kps_typed L q p Static)). exact (call_state_types L q p Static).
Qed.

Lemma entry_state_local : forall L q p x, plan_static L q p -> ~ In x (cp_kps q p) ->
  nth_error (s_locals (entry_state q p)) x =
  nth_error (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) x.
Proof.
  intros L q p x Static Nx. unfold entry_state.
  rewrite (saved_state_other _ _ _ _ x (call_kps_typed L q p Static) Nx). reflexivity.
Qed.

Lemma entry_state_saved : forall L q p, plan_static L q p ->
  forall i kp, nth_error (cp_kps q p) i = Some kp ->
    lv (entry_state q p) kp (V32 (ld (mem_bytes (si_mem q)) (tab_hdr i) 4)).
Proof.
  intros L q p Static i kp E. unfold entry_state.
  apply (saved_state_saved _ _ 0 _); [| exact (call_kps_typed L q p Static) | exact E].
  unfold cp_kps. destruct (si_v q); [apply seq_NoDup | constructor].
Qed.

Lemma entry_state_parts : forall q p,
  s_globals (entry_state q p) = si_globals q /\ s_mem (entry_state q p) = si_mem q.
Proof. intros q p. unfold entry_state. rewrite saved_state_globals, saved_state_mem. split; reflexivity. Qed.

(** The executable part of step_entry_setup is now closed: initialize both
    protected input environments from the host image and the entry locals
    (the call's, after the saves of the keep-view variant). *)
Theorem step_input_wp {gen rep} : forall L q p F, step_pre_by gen rep L q -> plan_static L q p ->
  wp (si_module q) (exec F (si_module q)) (cp_ip p) (entry_state q p) [] (entry_ready q p).
Proof.
  intros L q p F Pre Static.
  pose proof Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & data_tail & DataIn).
  destruct Code as [Step [Input Rest]].
  pose proof (proj1 (tab_globals_static _ _ _ _ _ _ Tabs)) as Ct.
  pose proof (proj2 (fresh_i32s_static _ _ _ _ Fresh)) as Cc.
  assert (X0 : ext (cp_c0 p) (cp_cE p)).
  { eapply ext_trans; [| exact X]. apply (ext_trans (cp_c0 p) (cp_ct p) (cp_c p)).
    - rewrite Ct. apply ext_fresh.
    - rewrite Cc. apply ext_fresh. }
  pose proof Pre as (_ & _ & _ & [Owned Self] & _ & Enc & Agree & Bound & Gap & Semantic).
  pose proof (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tables).
  unfold si_globals in Globals. injection Globals as Eh Etp Etail.
  apply N2Z.inj in Eh, Etp. subst hp top tail.
  destruct (in_globals_static _ _ _ _ _ _ Input) as [Ci [LG NG]].
  assert (Base : heap_base (List.length (si_sts q)) <= N.of_nat (si_base q)) by lia.
  assert (D : data_ok (heap_base (List.length (si_sts q))) (c_data (cp_cE p))
    (mem_bytes (si_mem q)) (si_top q)).
  { pose proof (proj1 (Forall_forall _ _) Data _ DataIn) as H.
    exact (data_ok_prefix _ _ _ _ _ H). }
  pose proof (entry_state_types L q p Static) as T0.
  assert (L0 : nth_error (s_locals (entry_state q p)) 0 = Some (V32 (Z.of_nat (si_base q)))).
  { rewrite (entry_state_local L q p 0 Static); [reflexivity |].
    intros I. pose proof (proj2 (cp_kps_typed L q p Static 0 I)). lia. }
  destruct (entry_state_parts q p) as [EG EM].
  rewrite (state_eta (entry_state q p)), EG, EM.
  eapply wp_mono; [| exact (wp_and _ _ _ _ _ _ _
    (encoded_input_wp_at (si_module q) F (si_ins q) (si_facts q) (si_base q) (si_image q)
      (si_hp q) (si_mem q) (si_globals q) (cp_Gi p) (cp_ip p) (cp_c0 p) (cp_cE p) (s_locals (entry_state q p))
      tab_base (heap_base (List.length (si_sts q))) Input X0 T0 L0 A Enc Agree Bound Base)
    (encoded_input_wp_at (si_module q) F (si_ins q) (si_facts q) (si_base q) (si_image q)
      (si_hp q) (si_mem q) (si_globals q) (cp_Gi p) (cp_ip p) (cp_c0 p) (cp_cE p) (s_locals (entry_state q p))
      (si_top q) (N.of_nat (si_base q)) Input X0 T0 L0 A Enc Agree Bound (N.le_refl _)))].
  intros s st [[Stack [Ty [GlobalsOut [Mem [FH _]]]]] [_ [_ [_ [_ [FG _]]]]]].
  unfold entry_ready. rewrite Mem, GlobalsOut. auto 8.
Qed.

Timeout 300 Print Assumptions step_input_wp.

(** The prefix (the step's definitions and its row results) applies no
    in-place insertion: what the prefix simulation needs of a generator's
    code besides [plan_static]. *)
Definition plan_ni q p : Prop :=
  forallb no_ins (gp_defs (gk_step (si_gc q))) = true /\ forallb no_ins (cp_es p) = true.

(** genh puts [PInsRows] only in the next tables
    ([GirWasmNoIns.genh_checked_b_no_ins]). *)
Lemma plan_no_ins_b : forall use_ins L q p, step_pre_b use_ins L q -> plan_static L q p -> plan_ni q p.
Proof.
  intros use_ins L q p Pre Static.
  pose proof Pre as (Gen & _ & _ & [Owned _] & _ & _ & _ & _ & _ & state & inputs & Rep & _).
  pose proof Static as (_ & _ & _ & _ & Main & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ltc & _).
  destruct (genh_checked_b_no_ins _ _ _ _ Gen) as (Defs & _ & _).
  split; [exact Defs |].
  assert (States : gk_states (si_gc q) = states_of (si_prog q)).
  { unfold genh_checked_b in Gen.
    destruct (genh_b use_ins (si_fuel q) (si_prog q)) as [g|] eqn:E; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Gen as <-.
    exact (proj2 (proj2 (genh_b_rels _ _ _ _ E))). }
  assert (Lt : List.length (cp_tables p) = List.length (gk_states (si_gc q))).
  { rewrite <- (cexps_length _ _ _ _ _ _ _ _ _ Ec), Ltc.
    pose proof (proj1 Rep) as Rlen. rewrite length_map in Rlen.
    destruct (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tabs).
    rewrite States. lia. }
  exact (genh_checked_b_es_no_ins _ _ _ _ _ _ Gen Main Lt).
Qed.

Lemma plan_no_ins : forall L q p, step_pre L q -> plan_static L q p -> plan_ni q p.
Proof. exact (plan_no_ins_b true). Qed.

Timeout 300 Print Assumptions plan_no_ins.

(** ** Either compiler: the inversions the plan is built from *)

Lemma compile_var_cstep : forall v L step load dump ins sts outs M,
  compile_var v L step load dump ins sts outs = Some M ->
  exists fn cE, cstep_var v L (heap_base (List.length sts)) step ins sts outs (GirWasm.mk_cst [] [] []) = Some (fn, cE).
Proof.
  intros [|] L step load dump ins sts outs M C; cbn [compile_var cstep_var] in *.
  - destruct (compile_carried_v_inv _ _ _ _ _ _ _ _ _ C) as (fs & c1 & _ & _ & _ & _ & Es & _). eauto.
  - destruct (compile_carried_inv _ _ _ _ _ _ _ _ C) as (fs & c1 & _ & _ & _ & _ & Es & _). eauto.
Qed.

Lemma cstep_var_main_length : forall v L db pr ins sts outs es fn cE,
  gp_main pr = XTup es ->
  cstep_var v L db pr ins sts outs (GirWasm.mk_cst [] [] []) = Some (fn, cE) ->
  List.length es = (List.length outs + List.length sts)%nat.
Proof.
  intros [|] L db pr ins sts outs es fn cE Main H; cbn [cstep_var] in H.
  - exact (cstep_v_main_length _ _ _ _ _ _ _ _ _ Main H).
  - exact (cstep_main_length _ _ _ _ _ _ _ _ _ Main H).
Qed.

Lemma compile_var_step_context_ni : forall L, lib_ok_ni alloc L ->
  forall v step load dump ins sts outs M entry fn cE,
  forallb okA (gp_defs load) = true -> okA (gp_main load) = true ->
  forallb okA (gp_defs dump) = true -> okA (gp_main dump) = true ->
  prog_no_ins load = true -> prog_no_ins dump = true ->
  compile_var v L step load dump ins sts outs = Some M ->
  find_export step_name (wm_exports M) = Some (EFunc entry) ->
  cstep_var v L (heap_base (List.length sts)) step ins sts outs (GirWasm.mk_cst [] [] []) = Some (fn, cE) ->
  nth_error (wm_funcs M) entry = Some fn /\ mod_ok L M cE /\
  Forall (fun d => (heap_base (List.length sts) <= d_offset d)%N) (wm_data M) /\
  exists tail, In (mk_data (heap_base (List.length sts)) (c_data cE ++ tail)) (wm_data M).
Proof.
  intros L Lib [|] step load dump ins sts outs M entry fn cE Ld Lm Dd Dm Nl Nd C E Cs;
    cbn [compile_var cstep_var] in C, Cs.
  - exact (compile_carried_v_step_context_ni L Lib _ _ _ _ _ _ _ _ _ _ Ld Lm Dd Dm Nl Nd C E Cs).
  - exact (compile_carried_step_context_ni L Lib _ _ _ _ _ _ _ _ _ _ Ld Lm Dd Dm Nl Nd C E Cs).
Qed.

(** The step function of either compiler, piece by piece: the saves (the
    keep-view variant's), the input code, the prologue, the prefix, the
    suffix, and the variant's epilogue. *)
Theorem cstep_var_split_code : forall v L db pr ins sts outs es tables fn cE,
  gp_main pr = XTup (es ++ tables) -> List.length es = List.length outs ->
  cstep_var v L db pr ins sts outs (GirWasm.mk_cst [] [] []) = Some (fn, cE) ->
  exists Gi ip c0 Gt tp ct ks c Gs cd c1 ts ce c2 tc cc cx mk cr kr c3 kf c4 epi kh c5 te
    kp c6 ke c7 kscan c8 kl c9 kd c10 kq,
  in_globals 0 ins (GirWasm.mk_cst [I32] [] []) = (Gi, ip, c0) /\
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
  fresh_vt I32 c9 = (kd, c10) /\ fresh_kq v (List.length sts) c10 = (kq, cE) /\
  List.length ts = List.length outs /\ List.length tc = List.length sts /\
  forallb (forallb flat_col) outs = true /\
  forallb tab_type_ok (combine tc sts) = true /\ forallb row_size_ok sts = true /\
  fn_params fn = [I32] /\ fn_results fn = [I32] /\
  fn_body fn =
    (if v then saves 0 (List.seq (S kq) (List.length sts)) else []) ++ ip ++ (tp ++ counts_pro 0 ks) ++ (cd ++ ce) ++
    (cc ++ mk ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ epi ++ te) ++
    (if v then
      keep_lows 0 (List.seq (S kq) (List.length sts)) tc ++
      [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
       IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
       ILocalGet kf; IEqz I32;
       IIf None (deep_keeps 0 kf sts ++ keep_tabs kp ke kscan kl kd kf kq 0 (map no_ya tc) sts) []]
    else
      [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;
       IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
       ILocalGet kf; IEqz I32;
       IIf None (keep_tabs kp ke kscan kl kd kf kq 0 tc sts) []]) ++
    [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh].
Proof.
  intros [|] L db pr ins sts outs es tables fn cE Main Les H; cbn [cstep_var] in H.
  - destruct (cstep_v_split_code _ _ _ _ _ _ _ _ _ _ Main Les H)
      as (Gi & ip & c0 & Gt & tp & ct & ks & c & Gs & cd & c1 & ts & ce & c2 & tc & cc & cx &
        mk & cr & kr & c3 & kf & c4 & epi & kh & c5 & te & kp & c6 & ke & c7 & kscan & c8 &
        kl & c9 & kd & c10 & kq & Ei & Et & Ek & Ed & Ee & Ec & Em & E3 & E4 & E5 & Ete &
        E6 & E7 & E8 & E9 & E10 & E11 & Lts & Ltc & Flat & Tty & Rsz & Fn).
    exists Gi, ip, c0, Gt, tp, ct, ks, c, Gs, cd, c1, ts, ce, c2, tc, cc, cx,
      mk, cr, kr, c3, kf, c4, epi, kh, c5, te, kp, c6, ke, c7, kscan, c8, kl, c9, kd, c10, kq.
    subst fn. repeat split; first [assumption | reflexivity | (cbn [fn_body]; rewrite <- !app_assoc; reflexivity)].
  - destruct (cstep_split_code _ _ _ _ _ _ _ _ _ _ Main Les H)
      as (Gi & ip & c0 & Gt & tp & ct & ks & c & Gs & cd & c1 & ts & ce & c2 & tc & cc & cx &
        mk & cr & kr & c3 & kf & c4 & epi & kh & c5 & te & kp & c6 & ke & c7 & kscan & c8 &
        kl & c9 & kd & c10 & kq & Ei & Et & Ek & Ed & Ee & Ec & Em & E3 & E4 & E5 & Ete &
        E6 & E7 & E8 & E9 & E10 & E11 & Lts & Ltc & Flat & Tty & Rsz & Fn).
    exists Gi, ip, c0, Gt, tp, ct, ks, c, Gs, cd, c1, ts, ce, c2, tc, cc, cx,
      mk, cr, kr, c3, kf, c4, epi, kh, c5, te, kp, c6, ke, c7, kscan, c8, kl, c9, kd, c10, kq.
    rewrite fresh_kq_false. subst fn. repeat split; first [assumption | reflexivity | (cbn [fn_body]; rewrite <- !app_assoc; reflexivity)].
Qed.

Timeout 300 Print Assumptions cstep_var_split_code.
Timeout 300 Print Assumptions compile_var_step_context_ni.

(** The library hypotheses are stated for every instance but an in-place
    insertion's ([lib_ok_ni]): an insertion instance meets its own frame
    contract ([insertion_frame]), never [inst_ok], and the simulations of
    the prefix only meet other instances ([plan_no_ins]). A library without
    insertion supplies them from [lib_ok]/[lib_okF] ([lib_ok_ni_of]). *)
Section Assembly.
Variable L : prim_lib.
Hypothesis library_values : lib_ok_ni alloc L.
Hypothesis library_footprints : lib_okF_ni alloc L.
Hypothesis insertion_frame : pinsrows_frame L.
Hypothesis insertion_footprints : pinsrows_frameF L.

(** From cstep_body_prefix, cexps_app_inv, generated okA, and ext/mod_ok
    plus static-data prefix lemmas. No execution/environment premise. *)
(** Any generator's plan, from the shape of its code: the main is the
    outputs [es] then one carried-table expression per carried table, the
    definitions and the outputs are in the fragment ([okA]) and apply no
    insertion, and so are the load and the dump. *)
Lemma step_generated_plan_of {gen rep} : forall q es tables, step_pre_by gen rep L q ->
  gp_main (gk_step (si_gc q)) = XTup (es ++ tables) -> Forall carried_tail_expr tables ->
  List.length tables = List.length (si_sts q) ->
  forallb okA (gp_defs (gk_step (si_gc q))) = true -> forallb okA es = true ->
  forallb okA (gp_defs (gk_load (si_gc q))) = true -> okA (gp_main (gk_load (si_gc q))) = true ->
  forallb okA (gp_defs (gk_dump (si_gc q))) = true -> okA (gp_main (gk_dump (si_gc q))) = true ->
  forallb no_ins (gp_defs (gk_step (si_gc q))) = true -> forallb no_ins es = true ->
  prog_no_ins (gk_load (si_gc q)) = true -> prog_no_ins (gk_dump (si_gc q)) = true ->
  exists p, plan_static L q p /\ cp_es p = es /\ cp_tables p = tables.
Proof.
  intros q es tables Pre Main Tail Ltables DefsA EsA LoadD LoadM DumpD DumpM DefsN EsN LoadN DumpN.
  pose proof Pre as (_ & Comp & Export & [Owned Self] & FlatS & Enc & Agree & Bound & Gap & _).
  destruct (compile_var_cstep _ _ _ _ _ _ _ _ _ Comp) as (fn & cE & Step).
  assert (Les : List.length es = List.length (si_outs q)).
  { pose proof (cstep_var_main_length _ _ _ _ _ _ _ _ _ _ Main Step) as Len.
    rewrite length_app, Ltables in Len. lia. }
  destruct (cstep_var_split_code _ _ _ _ _ _ _ _ _ _ _ Main Les Step)
    as (Gi & ip & c0 & Gt & tp & ct & ks & c & Gs & cd & c1 & ts & ce & c2 & tc & cc & cx &
      mk & cr & kr & c3 & kf & c4 & epi & kh & c5 & te & kp & c6 & ke & c7 & kscan & c8 &
      kl & c9 & kd & c10 & kq & Ei & Et & Ek & Ed & Ee & Ec & Em & E3 & E4 & E5 & Ete &
      E6 & E7 & E8 & E9 & E10 & E11 & Lts & Ltc & Flat & _ & _ & Fpar & Fres & Fbody).
  pose proof (lib_ok_ni_lib _ _ library_values) as Lib0.
  assert (X2 : ext c2 cE).
  { eapply ext_trans; [exact (tables_ext L _ _ _ _ _ _ _ _ Tail Ec) |].
    eapply ext_trans; [exact (proj1 (GirWasmCons.mk_record_ok _ _ _ _ Em)) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E3) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E4) |].
    eapply ext_trans; [exact (rows_epi_ext _ _ _ _ _ _ _ E5) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E6) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E7) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E8) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E9) |].
    eapply ext_trans; [exact (fresh_vt_ext _ _ _ _ E10) |].
    exact (fresh_kq_ext _ _ _ _ _ E11). }
  assert (X : ext c cE).
  { eapply ext_trans; [exact (cdefs_ext_okA (no_ins_lib L) Lib0 _ _ _ _ _ _ _ DefsA
      (eq_trans (eq_sym (cdefs_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) DefsN)) Ed)) |].
    eapply ext_trans; [exact (cexps_ext_okA (no_ins_lib L) Lib0 _ _ _ _ _ _ _ _ EsA
      (eq_trans (eq_sym (cexps_lib_congr L (no_ins_lib L) _ _ _ _ _ (no_ins_lib_agree L) EsN)) Ee)) | exact X2]. }
  destruct (compile_var_step_context_ni L library_values _ _ _ _ _ _ _ _ _ _ _
    LoadD LoadM DumpD DumpM LoadN DumpN Comp Export Step) as [FnAt [Mod [Data DataTail]]].
  destruct (in_globals_plan_static _ _ _ _ Ei) as [B Y].
  set (p := {| cp_fn := fn; cp_Gi := Gi; cp_ip := ip; cp_c0 := c0;
    cp_Gt := Gt; cp_tp := tp; cp_ct := ct; cp_ks := ks; cp_c := c; cp_cE := cE;
    cp_es := es; cp_tables := tables; cp_Gs := Gs; cp_cd := cd; cp_c1 := c1;
    cp_ts := ts; cp_ce := ce; cp_c2 := c2;
    cp_suffix := cc ++ mk ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ epi ++ te;
    cp_tgs := tc; cp_kp := kp; cp_ke := ke; cp_kscan := kscan; cp_kl := kl;
    cp_kd := kd; cp_kf := kf; cp_kq := kq; cp_kh := kh |}).
  assert (Code : plan_code L q p).
  { unfold plan_code, p. cbn.
    split; [exact Step |]. split; [exact Ei |].
    exists tc, cc, cx, mk, cr, kr, c3, c4, epi, c5, te, c6, c7, c8, c9, c10.
    repeat split; try assumption; reflexivity. }
  exists p. split; [| split; reflexivity]. unfold plan_static. cbn [p].
  split; [exact FnAt |].
  split; [exact Fpar |].
  split; [exact Fres |].
  split.
  - change (fn_body fn = save_code q p ++ cp_ip p ++ cp_prefix p ++ cp_suffix p ++ cp_epi q p).
    rewrite Fbody. unfold p, save_code, cp_epi, cp_kps, cp_prefix, cp_keep, cp_keep_v, cp_finish.
    cbn [cp_kq cp_tgs cp_kp cp_ke cp_kscan cp_kl cp_kd cp_kf cp_kh cp_ip cp_tp cp_ks cp_cd cp_ce cp_suffix].
    destruct (si_v q); rewrite <- ?app_assoc; cbn [saves app]; rewrite <- ?app_assoc; reflexivity.
  - split; [exact Main |]. split; [exact Tail |]. split; [exact Et |]. split; [exact Ek |].
    split; [exact X |]. split; [exact X2 |]. split; [exact DefsA |]. split; [exact EsA |].
    split; [exact Ed |]. split; [exact Ee |]. split; [exact Mod |]. split; [exact Data |].
    split; [exact B |]. split; [exact Y |]. split; [rewrite <- flat_cols_wc; exact Flat |].
    split; [exact Code | exact DataTail].
Qed.

Lemma step_generated_plan_b : forall use_ins q, step_pre_b use_ins L q -> exists p, plan_static L q p.
Proof.
  intros use_ins q Pre.
  pose proof Pre as (Gen & Comp & Export & [Owned Self] & FlatS & Enc & Agree & Bound & Gap & state & inputs & Rep & Facts).
  destruct (genh_checked_b_step_parts _ _ _ _ Gen)
    as (outputs & adds & dels & tables & Main0 & Tail & Lt & La & Ld).
  set (es := outputs ++ adds ++ dels).
  assert (Main : gp_main (gk_step (si_gc q)) = XTup (es ++ tables)).
  { unfold es. rewrite <- !app_assoc. exact Main0. }
  assert (States : gk_states (si_gc q) = states_of (si_prog q)).
  { unfold genh_checked_b in Gen.
    destruct (genh_b use_ins (si_fuel q) (si_prog q)) as [g|] eqn:E; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Gen as <-.
    exact (proj2 (proj2 (genh_b_rels _ _ _ _ E))). }
  assert (Ltables : List.length tables = List.length (si_sts q)).
  { pose proof (proj1 Rep) as Rlen. rewrite length_map in Rlen.
    destruct (proj1 Owned) as (hp & top & tail & Globals & A & Bounds & Data & Len & Tabs).
    rewrite Lt, States. lia. }
  destruct (genh_checked_b_okA _ _ _ _ Gen) as (DefsA & MainA & LoadD & LoadM & DumpD & DumpM).
  destruct (genh_checked_b_no_ins _ _ _ _ Gen) as (DefsN & _ & LoadN & DumpN).
  pose proof (genh_checked_b_es_no_ins _ _ _ _ es tables Gen Main Lt) as EsN.
  rewrite Main in MainA. cbn [okA] in MainA. rewrite forallb_app in MainA.
  apply andb_true_iff in MainA as [EsA TablesA].
  destruct (step_generated_plan_of q es tables Pre Main Tail Ltables DefsA EsA LoadD LoadM DumpD DumpM
    DefsN EsN LoadN DumpN) as (p & Static & _). exists p. exact Static.
Qed.

Lemma step_generated_plan : forall q, step_pre L q -> exists p, plan_static L q p.
Proof. exact (step_generated_plan_b true). Qed.

Lemma step_entry_setup_b : forall use_ins q, step_pre_b use_ins L q -> exists p,
  plan_static L q p /\ forall F, wp (si_module q) (exec F (si_module q)) (cp_ip p)
    (entry_state q p) [] (entry_ready q p).
Proof.
  intros use_ins q Pre. destruct (step_generated_plan_b use_ins q Pre) as [p Static].
  exists p. split; [exact Static |]. intros F. exact (step_input_wp L q p F Pre Static).
Qed.

Lemma step_entry_setup : forall q, step_pre L q -> exists p,
  plan_static L q p /\ forall F, wp (si_module q) (exec F (si_module q)) (cp_ip p)
    (entry_state q p) [] (entry_ready q p).
Proof. exact (step_entry_setup_b true). Qed.

(** The prefix, for any generator whose step's definitions and outputs
    apply no insertion ([plan_ni]). *)
Lemma step_prefix_wp_by {gen rep} : forall q p F s st,
  step_pre_by gen rep L q -> plan_static L q p -> plan_ni q p -> entry_ready q p s st ->
  wp (si_module q) (exec F (si_module q)) (cp_prefix p) s st (prefix_ready L q p).
Proof.
  intros q p F s st Pre Static [DefsN EsN] (-> & Ty & Globals & Own & Data & FH & FG).
  destruct Static as (_ & _ & _ & _ & _ & _ & Tabs & Fresh & X & X2 & Hd & He & Defs & Exps & Mod & Start & B & Y & Flat & Code & DataTail).
  pose proof Pre as (_ & _ & _ & _ & FlatS & _ & _ & Bound & Gap & Semantic).
  assert (Gap' : si_top q <= N.of_nat (si_base q) <= si_hp q).
  { split; [exact Gap |]. rewrite Nat2N.inj_add in Bound. lia. }
  (* the prefix applies no insertion: it compiles as at [no_ins_lib L] *)
  pose proof (eq_trans (eq_sym (cdefs_lib_congr L (no_ins_lib L) _ _ _ _ (no_ins_lib_agree L) DefsN)) Defs) as Defs0.
  pose proof (eq_trans (eq_sym (cexps_lib_congr L (no_ins_lib L) _ _ _ _ _ (no_ins_lib_agree L) EsN)) Exps) as Exps0.
  eapply wp_mono; [| exact (carried_prologue_prefix_wp (no_ins_lib L) (si_module q) F
    (si_sts q) (si_rows q) (cp_Gi p) (map raw_rows (si_facts q)) (cp_c0 p)
    (cp_Gt p) (cp_tp p) (cp_ct p) (cp_ks p) (cp_c p) (cp_cE p)
    (gp_defs (gk_step (si_gc q))) (cp_es p) (cp_Gs p) (cp_cd p) (cp_c1 p)
    (cp_ts p) (cp_ce p) (cp_c2 p) (si_hp q) (si_top q) (N.of_nat (si_base q))
    (si_tail q) s [] Tabs Fresh X X2 (lib_ok_ni_lib _ _ library_values)
    (lib_okF_ni_lib _ _ library_footprints) Hd He Defs0 Exps0
    Mod Ty Globals Own FlatS Start Data Gap' B Y FH FG)].
  intros s' st' (hp & G & vs & ws & Rd & Re & Stack & Inv & F1 & F2 & R1 & R2 & C).
  exists hp, G, vs, ws. rewrite app_nil_r in Stack.
  split; [exact Rd |]. split; [exact Re |]. split; [exact Stack |]. split; [exact Inv |]. auto 10.
Qed.

Lemma step_prefix_wp_b : forall use_ins q p F s st,
  step_pre_b use_ins L q -> plan_static L q p -> entry_ready q p s st ->
  wp (si_module q) (exec F (si_module q)) (cp_prefix p) s st (prefix_ready L q p).
Proof.
  intros use_ins q p F s st Pre Static Ready.
  exact (step_prefix_wp_by q p F s st Pre Static (plan_no_ins_b use_ins L q p Pre Static) Ready).
Qed.

Lemma step_prefix_wp : forall q p F s st,
  step_pre L q -> plan_static L q p -> entry_ready q p s st ->
  wp (si_module q) (exec F (si_module q)) (cp_prefix p) s st (prefix_ready L q p).
Proof. exact (step_prefix_wp_b true). Qed.

Section AssemblyMode.
Variable use_ins : bool.

(** From genh_checked_b_step_parts, pins_call_wp under the two named
    insertion contracts, tabs_out and the footprint rows epilogue; with the
    keep boundary [suffix_bound] (statement strengthened by the second STEP
    holder: the four keep obligations follow from it, see below). *)
Hypothesis step_suffix_save : pinsrows_frame L -> pinsrows_frameF L ->
  forall q p F s st, step_pre_b use_ins L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s').

(** Closed: the keep code is in GirWasmCarriedKeepCtl's syntactic class
    (keep_control_wp), so it keeps globals, pages, kh and local types and
    leaves kd an in-range i32. The scratch locals are distinct by plan_code. *)
Lemma step_keep_control_b : forall q p F s rd tabs rows h hp,
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  wp (si_module q) (exec F (si_module q)) (cp_keep q p) s [] (keep_control q p h hp).
Proof.
  intros q p F s rd tabs rows h hp Pre Static Ready _.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & _).
  destruct (fresh_kq_vt _ _ _ _ _ E11) as (c11 & E11v & _).
  pose proof (keep_locals_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4 E5 E6 E7 E8 E9 E10 E11v) as Nd.
  destruct Ready as (_ & _ & _ & A & Eg & Kh & _).
  assert (Top : (si_top q < 2 ^ 32)%N).
  { pose proof Pre as (_ & _ & _ & [Owned _] & _ & _ & _ & Bound & Gap & _).
    destruct (proj1 Owned) as (hp0 & g1 & g' & E & A0 & _).
    destruct A0 as (g0 & _ & _ & _ & H32 & _).
    unfold si_globals in E. injection E as E1 _ _. apply N2Z.inj in E1. subst hp0.
    rewrite Nat2N.inj_add in Bound. lia. }
  unfold cp_keep, keep_control.
  exact (keep_control_wp (si_module q) F (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p)
    (cp_kf p) (cp_kq p) (cp_kh p) (cp_tgs p) (si_sts q) s hp (si_top q) (si_tail q) h Nd Eg A Top Kh).
Qed.

(** The strong suffix theorem: the suffix's own run pins the boundary.
    [suffix_reached] fixes the state ([seq] is a function), and
    [suffix_ready] fixes rd, tabs, rows, hp and h. *)
Lemma suffix_bound_at_b : forall q p F s rd tabs rows h hp,
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] -> suffix_bound q p rd rows h hp s.
Proof.
  intros q p F s rd tabs rows h hp Pre Static Ready Reach.
  assert (W : wp (si_module q) (exec F (si_module q)) (cp_ip p ++ cp_prefix p ++ cp_suffix p)
    (entry_state q p) []
    (fun s' st' => st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
       suffix_bound q p rd rows h hp s')).
  { apply wp_app. eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (step_input_wp L q p F Pre Static))].
    intros s0 st0 [InputRun Ready0]. apply wp_app.
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (step_prefix_wp_b use_ins q p F s0 st0 Pre Static Ready0))].
    intros s1 st1 [PrefixRun Prefix].
    assert (Reached : step_reached q p F (cp_ip p ++ cp_prefix p) s1 st1).
    { unfold step_reached. rewrite seq_app, InputRun. exact PrefixRun. }
    exact (step_suffix_save insertion_frame insertion_footprints q p F s1 st1 Pre Static Prefix Reached). }
  unfold suffix_reached, step_reached in Reach. unfold wp in W. rewrite Reach in W.
  destruct W as [_ (rd' & tabs' & rows' & h' & hp' & Ready' & Bound)].
  destruct Ready as (Ev & Er & _ & _ & Eg & Kh & _).
  destruct Ready' as (Ev' & Er' & _ & _ & Eg' & Kh' & _).
  rewrite Ev in Ev'. injection Ev' as <- <-.
  rewrite Er in Er'. apply map_GA_inj in Er'. subst rows'.
  rewrite Eg in Eg'. injection Eg' as Eh. apply N2Z.inj in Eh. subst hp'.
  unfold lv in Kh, Kh'. rewrite Kh in Kh'. injection Kh' as Eh. apply N2Z.inj in Eh. subst h'.
  exact Bound.
Qed.

(** The whole keep run from the pinned boundary ([keep_all_wp]), read
    through [keep_results]. *)
Lemma step_keep_facts_b : forall q p F s rd tabs rows h hp s',
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (cp_keep q p) s [] = ONormal s' [] ->
  exists d f, si_top q <= d <= N.of_nat (si_base q) /\
    lv s' (cp_kd p) (V32 (Z.of_N d)) /\ lv s' (cp_kf p) (V32 f) /\
    s_globals s' = s_globals s /\ mem_pages (s_mem s') = mem_pages (s_mem s) /\
    (forall k tk rk, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
       ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s')) hp k tk rk) /\
    (Z.eqb (wrap I32 f) 0 = true -> forall k tk rk, nth_error (si_sts q) k = Some tk ->
       nth_error rows k = Some rk ->
       ctabF tab_base (heap_base (List.length (si_sts q))) (mem_bytes (s_mem s')) d k tk rk) /\
    outsF (si_sts q) (si_outs q) rd hp h (si_top q) (N.of_nat (si_base q)) (mem_bytes (s_mem s))
      (mem_bytes (s_mem s')) /\
    dataF (si_module q) (si_sts q) (si_top q) (mem_bytes (s_mem s)) (mem_bytes (s_mem s')) /\
    arena (s_globals s) (s_mem s) hp /\ s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N (si_top q)) :: si_tail q /\
    (forall k tk rk, nth_error (si_sts q) k = Some tk -> nth_error rows k = Some rk ->
       ins_payloads_out (mem_bytes (s_mem s')) k tk (List.length rk)) /\
    (forall k tk, nth_error (si_sts q) k = Some tk ->
       capF (si_top q) (mem_bytes (s_mem s)) d (mem_bytes (s_mem s')) k tk) /\
    (forall k k' tk tk' rk lim, k <> k' -> nth_error (si_sts q) k = Some tk ->
       nth_error (si_sts q) k' = Some tk' -> nth_error rows k = Some rk ->
       (lim = hp \/ (lim = d /\ Z.eqb (wrap I32 f) 0 = true)) ->
       ctabF (cbuf (mem_bytes (s_mem s')) k') (cend (mem_bytes (s_mem s')) k' tk')
         (mem_bytes (s_mem s')) lim k tk rk) /\
    (forall k k' tk tk', k <> k' -> nth_error (si_sts q) k = Some tk -> nth_error (si_sts q) k' = Some tk' ->
       outs (cbuf (mem_bytes (s_mem s')) k) (cend (mem_bytes (s_mem s')) k tk)
         (cbuf (mem_bytes (s_mem s')) k') (cend (mem_bytes (s_mem s')) k' tk' - cbuf (mem_bytes (s_mem s')) k')).
Proof.
  intros q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep.
  pose proof (suffix_bound_at_b q p F s rd tabs rows h hp Pre Static Ready Reach) as Bd.
  destruct Bd as (K0 & N0 & (zp & ze & zs & zl & zq & zd & zf & Kp & Ke & Ks & Kl & Kq & Kd & Kf) &
    Bh & Tabs & CapD & Own & Lw & Os & Ds).
  pose proof Ready as (Ev & Er & Lr & A & Eg & Kh & Sv & Ct).
  pose proof Pre as (_ & _ & _ & [Owned _] & FlatS & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & A0 & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Code & _).
  destruct Code as (_ & _ & tc & cc & cx & mk & cr & kr & c3 & c4 & epi & c5 & te & c6 & c7 & c8 & c9 & c10 &
    Ec & Em & E3 & E4 & E5 & Ete & E6 & E7 & E8 & E9 & E10 & E11 & Tg & _ & Ltc & _).
  destruct (fresh_kq_vt _ _ _ _ _ E11) as (c11 & E11v & _).
  pose proof (keep_locals_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4 E5 E6 E7 E8 E9 E10 E11v) as Nd8.
  assert (Nd : NoDup [0%nat; cp_kp p; cp_ke p; cp_kscan p; cp_kl p; cp_kd p; cp_kf p; cp_kq p]).
  { constructor; [exact N0 |].
    pose proof (NoDup_remove_1 [cp_kp p; cp_ke p; cp_kscan p; cp_kl p; cp_kd p; cp_kf p; cp_kq p] []
      (cp_kh p) Nd8) as N7. rewrite app_nil_r in N7. exact N7. }
  pose proof A as (gt & Egt & Msz & H8 & H32 & Pg).
  assert (Bnds : si_top q <= N.of_nat (si_base q) /\ N.of_nat (si_base q) <= hp /\ hp < 2 ^ 32) by lia.
  assert (HG1 : nth_error (s_globals s) 1 = Some (V32 (Z.of_N (si_top q)))) by (rewrite Eg; reflexivity).
  assert (Hpg : hp <= mem_pages (s_mem s) * page_size) by exact Msz.
  assert (Lt' : List.length (cp_tgs p) = List.length (si_sts q)) by (rewrite Tg; exact Ltc).
  set (m0 := mem_bytes (s_mem s)) in *.
  pose proof (keep_all_wp (si_module q) (si_sts q) (cp_tgs p) rows (si_outs q) rd hp h (si_top q)
    (N.of_nat (si_base q)) m0 FlatS ltac:(lia) Hbg Bnds
    (fun k tk Ek => proj1 (proj2 (Tabs k tk Ek))) (fun k tk Ek => proj2 (proj2 (Tabs k tk Ek))) CapD
    (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p) (cp_kf p) (cp_kq p) Nd
    (s_globals s) (mem_pages (s_mem s)) HG1 Hpg (fun k tk Ek => proj1 (Tabs k tk Ek)) Lr Lt'
    F s zp ze zs zl zq zd zf eq_refl eq_refl eq_refl K0 Kp Ke Ks Kl Kq Kd Kf Own Lw Os Ds) as W.
  unfold wp in W. unfold cp_keep in Keep. rewrite Keep in W. destruct W as [_ I].
  destruct (keep_results (si_module q) (si_sts q) (cp_tgs p) rows (si_outs q) rd hp h (si_top q)
    (N.of_nat (si_base q)) m0 FlatS ltac:(lia) Hbg Bnds (cp_kp p) (cp_ke p) (cp_kscan p) (cp_kl p) (cp_kd p)
    (cp_kf p) (cp_kq p) (s_globals s) (mem_pages (s_mem s)) Hpg Lr Lt' s' I)
    as (d & f & Db & Kd' & Kf' & Gl' & Pg' & Val & Ret & Os' & Ds' & Pay & Cap & P1 & P2).
  exists d, f. split; [exact Db |]. split; [exact Kd' |]. split; [exact Kf' |]. split; [exact Gl' |].
  split; [exact Pg' |]. split; [exact Val |]. split; [exact Ret |]. split; [exact Os' |].
  split; [exact Ds' |]. split; [exact A |]. split; [exact Eg |]. split; [exact Pay |].
  split; [exact Cap |]. split; [exact P1 | exact P2].
Qed.

Lemma step_keep_values_b : forall q p F s rd tabs rows h hp s',
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (cp_keep q p) s [] = ONormal s' [] ->
  forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) hp j tys rs.
Proof.
  intros q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep j tys rs Ej Er.
  destruct (step_keep_facts_b q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep)
    as (d & f & _ & _ & _ & _ & _ & Val & _).
  exact (ctabF_ctab _ _ _ _ _ _ _ (Val j tys rs Ej Er)).
Qed.

Lemma step_keep_outputs_b : forall q p F s rd tabs rows h hp s',
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (cp_keep q p) s [] = ONormal s' [] ->
  saved_outputs tab_base (heap_base (List.length (si_sts q))) (si_top q)
    (N.of_nat (si_base q)) hp h (si_outs q) rd s'.
Proof.
  intros q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep.
  destruct (step_keep_facts_b q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep)
    as (d & f & _ & _ & _ & _ & Pg & _ & _ & [Len O] & _ & A & _).
  pose proof A as (gt & _ & Msz & _).
  split; [unfold mem_size in *; rewrite Pg; exact Msz |]. split; [exact Len |].
  intros i ts rs Et Er. destruct (O i ts rs Et Er) as (Ib & _ & _ & _ & l & Fh & Fg & _ & Ea).
  split; [exact Ib |]. exists l. split; [split; [exact Fh | exact Fg] | exact Ea].
Qed.

Lemma step_retained_bound_b : forall q p F s rd tabs rows h hp s' flag d,
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (cp_keep q p) s [] = ONormal s' [] ->
  lv s' (cp_kf p) (V32 flag) -> lv s' (cp_kd p) (V32 (Z.of_N d)) ->
  (forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) hp j tys rs) ->
  let top := kept_top flag d hp in
  heap_base (List.length (si_sts q)) <= top <= hp /\
  Forall (fun dt => data_ok (d_offset dt) (d_bytes dt) (mem_bytes (s_mem s')) top) (wm_data (si_module q)) /\
  forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ctab (mem_bytes (s_mem s')) top j tys rs.
Proof.
  intros q p F s rd tabs rows h hp s' flag d Pre Static Ready Reach Keep Kf Kd Vals top.
  destruct (step_keep_facts_b q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep)
    as (d0 & f0 & Db & Kd0 & Kf0 & _ & _ & Val & Ret & _ & Ds & A & Eg).
  unfold lv in Kd, Kd0, Kf, Kf0. rewrite Kd in Kd0. injection Kd0 as Ed. apply N2Z.inj in Ed. subst d0.
  rewrite Kf in Kf0. injection Kf0 as <-.
  pose proof Pre as (_ & _ & _ & [Owned _] & _ & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & _ & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof (suffix_bound_at_b q p F s rd tabs rows h hp Pre Static Ready Reach) as (_ & _ & _ & Bh & _).
  assert (Top : si_top q <= top <= hp).
  { unfold top, kept_top. destruct (Z.eqb (wrap I32 flag) 0); lia. }
  split; [lia |]. split.
  - eapply Forall_impl; [| exact Ds]. intros dt [Hd _].
    apply (data_ok_mono _ _ (mem_bytes (s_mem s')) (mem_bytes (s_mem s')) (si_top q) top);
      [split; [intros x _; reflexivity | lia] | exact Hd].
  - intros j tys rs Ej Er. unfold top, kept_top.
    destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
    + exact (ctabF_ctab _ _ _ _ _ _ _ (Ret eq_refl j tys rs Ej Er)).
    + exact (Vals j tys rs Ej Er).
Qed.

(** Closed: from the boundary's disjoint capacities and ins_payloads_out,
    transported through moves and scans (keep_results: every finished
    table's capacity is its initial one or a block of the gap allocated in
    cursor order, and every footprint avoids every other capacity);
    restores both inter-table and self-payload separation, and the
    capacities' separation from the static data (caps_apart). *)
Lemma step_keep_ownership_b : forall q p F s rd tabs rows h hp s' flag d,
  step_pre_b use_ins L q -> plan_static L q p -> suffix_ready q p rd tabs rows h hp s ->
  suffix_reached q p F s [] ->
  seq (step (si_module q) (exec F (si_module q))) (cp_keep q p) s [] = ONormal s' [] ->
  lv s' (cp_kf p) (V32 flag) -> lv s' (cp_kd p) (V32 (Z.of_N d)) ->
  cown (si_sts q) rows (mem_bytes (s_mem s')) (kept_top flag d hp) /\
  (forall j tys rs, nth_error (si_sts q) j = Some tys -> nth_error rows j = Some rs ->
    ins_payloads_out (mem_bytes (s_mem s')) j tys (List.length rs)) /\
  caps_apart (si_module q) (si_sts q) (mem_bytes (s_mem s')).
Proof.
  intros q p F s rd tabs rows h hp s' flag d Pre Static Ready Reach Keep Kf Kd.
  destruct (step_keep_facts_b q p F s rd tabs rows h hp s' Pre Static Ready Reach Keep)
    as (d0 & f0 & Db & Kd0 & Kf0 & _ & _ & Val & Ret & _ & Ds & _ & _ & Pay & Cap & P1 & P2).
  unfold lv in Kd, Kd0, Kf, Kf0. rewrite Kd in Kd0. injection Kd0 as Ed. apply N2Z.inj in Ed. subst d0.
  rewrite Kf in Kf0. injection Kf0 as <-.
  pose proof Pre as (_ & _ & _ & [Owned _] & _ & _ & _ & Bound & Gap & _).
  destruct (proj1 Owned) as (hp0 & g10 & tl0 & E0 & _ & [Hbg _] & _).
  unfold si_globals in E0. injection E0 as E1 E2 _. apply N2Z.inj in E1, E2. subst hp0 g10.
  pose proof (suffix_bound_at_b q p F s rd tabs rows h hp Pre Static Ready Reach) as (_ & _ & _ & Bh & Tabs & _).
  set (m0 := mem_bytes (s_mem s)) in *. set (m := mem_bytes (s_mem s')) in *.
  assert (Lim : forall k k' tk tk' rk, k <> k' -> nth_error (si_sts q) k = Some tk ->
    nth_error (si_sts q) k' = Some tk' -> nth_error rows k = Some rk ->
    ctabF (cbuf m k') (cend m k' tk') m (kept_top flag d hp) k tk rk).
  { intros k k' tk tk' rk Ne Ek Ek' Er. unfold kept_top.
    destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
    - exact (P1 k k' tk tk' rk d Ne Ek Ek' Er (or_intror (conj eq_refl eq_refl))).
    - exact (P1 k k' tk tk' rk hp Ne Ek Ek' Er (or_introl eq_refl)). }
  split; [| split; [exact Pay |]].
  - split; [| split; [| split]].
    + intros j tys l Ej El. unfold kept_top. destruct (Z.eqb (wrap I32 flag) 0) eqn:F0.
      * exact (Ret eq_refl j tys l Ej El).
      * exact (Val j tys l Ej El).
    + intros j tys Ej. pose proof (proj2 (proj2 (Tabs j tys Ej))) as H0. cbv zeta in H0. fold m0 in H0.
      destruct (Cap j tys Ej) as [X | [X | X]]; intros x Lo Hi.
      * apply (H0 x); lia.
      * right. lia.
      * lia.
    + intros i j ti tj Ei Ej Ne. exact (P2 i j ti tj Ne Ei Ej).
    + intros i j ti tj l Ei Ej El Ne. exact (Lim j i tj ti l (not_eq_sym Ne) Ej Ei El).
  - intros j tys dt Ej Hd. unfold dataF in Ds. rewrite Forall_forall in Ds. destruct (Ds dt Hd) as [[Dl _] [_ Oc]].
    destruct (Cap j tys Ej) as [X | [X | X]].
    + intros x Lo Hi. destruct (Oc j tys Ej x Lo Hi); lia.
    + intros x Lo Hi. left. lia.
    + intros x Lo Hi. lia.
Qed.

Definition step_result q s st : Prop := exists rd tabs rows h,
  ir_step (gk_step (si_gc q)) (si_facts q) (tagged (si_rows q)) = Some (rd, tabs) /\
  map erase tabs = map GA rows /\ st = [V32 (Z.of_N h)] /\
  carried_ready (si_module q) (si_sts q) rows (s_globals s) (s_mem s) /\
  decode_rels (getm (s_mem s)) (si_outs q) (N.to_nat h) =
    if wc_oks (si_outs q) rd then Some rd else None.

Theorem step_sound_b : forall q F s st, step_pre_b use_ins L q -> si_v q = false ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st -> step_result q s st.
Proof.
  intros q F s st Pre V Run.
  destruct (step_entry_setup_b use_ins q Pre) as [p [Static Input]].
  pose proof Static as (Fn & Params & Results & Body0 & Other).
  rewrite (entry_state_h q p V) in Input.
  assert (Body : fn_body (cp_fn p) = cp_ip p ++ cp_prefix p ++ cp_suffix p ++ cp_keep q p ++ cp_finish p).
  { rewrite Body0. unfold save_code, cp_epi. rewrite (cp_kps_h q p V), V. reflexivity. }
  assert (W : forall f, wp (si_module q) (exec f (si_module q))
    (cp_ip p ++ cp_prefix p ++ cp_suffix p ++ cp_keep q p ++ cp_finish p)
    (mk_state (call_locals (cp_fn p) [V32 (Z.of_nat (si_base q))]) (si_globals q) (si_mem q))
    [] (step_result q)).
  { intros f. apply wp_app. eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (Input f))].
    intros s0 st0 [InputRun Ready]. apply wp_app.
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (step_prefix_wp_b use_ins q p f s0 st0 Pre Static Ready))].
    intros s1 st1 [PrefixRun Prefix]. apply wp_app.
    assert (Reached : step_reached q p f (cp_ip p ++ cp_prefix p) s1 st1).
    { unfold step_reached. rewrite (entry_state_h q p V), seq_app, InputRun. exact PrefixRun. }
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _
      (step_suffix_save insertion_frame insertion_footprints q p f s1 st1 Pre Static Prefix Reached))].
    intros s2 st2 [SuffixRun [-> (rd & tabs & rows & h & hp & Saved & _)]]. apply wp_app.
    assert (Reached2 : suffix_reached q p f s2 []).
    { unfold suffix_reached, step_reached. rewrite (entry_state_h q p V), !seq_app, InputRun. cbn.
      rewrite seq_app, PrefixRun. exact SuffixRun. }
    eapply wp_mono; [| exact (wp_record_run _ _ _ _ _ _ (step_keep_control_b q p f s2 rd tabs rows h hp Pre Static Saved Reached2))].
    intros s3 st3 [Keep [-> [A [Globals [Kh (flag & d & Kf & Kd)]]]]].
    pose proof (step_keep_values_b q p f s2 rd tabs rows h hp s3 Pre Static Saved Reached2 Keep) as Values.
    destruct (step_retained_bound_b q p f s2 rd tabs rows h hp s3 flag d Pre Static Saved Reached2 Keep Kf Kd Values)
      as [Bound [Data Tables]].
    destruct (step_keep_ownership_b q p f s2 rd tabs rows h hp s3 flag d Pre Static Saved Reached2 Keep Kf Kd) as [Own [Self Apart]].
    pose proof (step_keep_outputs_b q p f s2 rd tabs rows h hp s3 Pre Static Saved Reached2 Keep) as Outputs.
    pose proof Saved as (Eval & Erase & Len & Rest).
    assert (C : cinv (si_module q) (si_sts q) rows
      (V32 (Z.of_N hp) :: V32 (Z.of_N (kept_top flag d hp)) :: si_tail q) (s_mem s3)).
    { eapply cinv_keep_top; [rewrite <- Globals; exact A | exact Bound | exact Data | exact Len | exact Tables]. }
    unfold cp_finish. apply (keep_finish_wp (si_module q) (exec f (si_module q))
      (cp_kf p) (cp_kd p) flag (Z.of_N d) (Z.of_N hp) (Z.of_N (si_top q)) (si_tail q) s3 []
      [ILocalGet (cp_kh p)] _ Kf Kd Globals).
    apply wp_lget with (w := V32 (Z.of_N h)); [exact Kh |]. apply wp_nil.
    exists rd, tabs, rows, h. split; [exact Eval |]. split; [exact Erase |]. split; [reflexivity |].
    cbn [with_globals s_globals s_mem].
    assert (Et : (if Z.eqb (wrap I32 flag) 0 then Z.of_N d else Z.of_N hp) = Z.of_N (kept_top flag d hp)).
    { unfold kept_top. destruct (Z.eqb (wrap I32 flag) 0); reflexivity. }
    rewrite Et. split.
    - split; [split; [exact C | exists (kept_top flag d hp); split; [reflexivity | exact Own]] | split; [exact Self | exact Apart]].
    - apply (saved_outputs_decode _ _ _ _ _ _ _ _ _ Outputs).
      destruct Static as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Flat & Code & DataTail). exact Flat. }
  destruct (invoke_prefix_normal (si_module q) (si_entry q) (cp_fn p)
    (cp_ip p ++ cp_prefix p ++ cp_suffix p ++ cp_keep q p ++ cp_finish p) []
    (Z.of_nat (si_base q)) (si_globals q) (si_mem q) F s st (step_result q)
    Fn Params ltac:(rewrite app_nil_r; exact Body) ltac:(intros; apply W) Run)
    as (f & s1 & st1 & Ef & Seq & Result & Out).
  destruct Result as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  rewrite Results in Out. cbn [seq] in Out. rewrite Stack in Out.
  cbn [call_out List.length Nat.eqb app s_locals] in Out. injection Out as <- <-.
  exists rd, tabs, rows, h. auto.
Qed.

Theorem step_tick_sound_b : forall q F s st state inputs,
  step_pre_b use_ins L q -> si_v q = false -> crep (si_prog q) (map GA (si_rows q)) state ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm inputs) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st ->
  exists rd tabs rows h state' adds dels outputs,
    genc_tick (si_gc q) (tagged (si_rows q)) inputs = Some (tabs, adds, dels, outputs) /\
    tick (si_fuel q) (si_prog q) state inputs = Some (state', outputs) /\
    gtabs_ok (si_fuel q) (si_prog q) (if use_ins then KH else KHS) tabs state' /\
    crep (si_prog q) (map GA rows) state' /\
    adds = Rules.fresh state' state /\ dels = Rules.fresh state state' /\
    st = [V32 (Z.of_N h)] /\ carried_ready (si_module q) (si_sts q) rows (s_globals s) (s_mem s) /\
    decode_rels (getm (s_mem s)) (si_outs q) (N.to_nat h) =
      (if wc_oks (si_outs q) rd then Some rd else None) /\
    outputs = facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd) /\
    adds = facts_of (gk_states (si_gc q))
      (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd)) /\
    dels = facts_of (gk_states (si_gc q))
      (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd).
Proof.
  intros q F s st state inputs Pre V Rep Facts Run.
  destruct (step_sound_b q F s st Pre V Run) as (rd & tabs & rows & h & Eval & Erase & Stack & Ready & Decode).
  set (adds := facts_of (gk_states (si_gc q))
    (firstn (List.length (gk_states (si_gc q))) (skipn (List.length (gk_outs (si_gc q))) rd))).
  set (dels := facts_of (gk_states (si_gc q))
    (skipn (List.length (gk_outs (si_gc q)) + List.length (gk_states (si_gc q))) rd)).
  set (outputs := facts_of (gk_outs (si_gc q)) (firstn (List.length (gk_outs (si_gc q))) rd)).
  assert (Tick : genc_tick (si_gc q) (tagged (si_rows q)) inputs = Some (tabs, adds, dels, outputs)).
  { unfold genc_tick. rewrite <- Facts, Eval. reflexivity. }
  destruct (genh_b_inplace_spec use_ins (si_fuel q) (si_prog q) (si_gc q) (si_rows q) state inputs
    tabs adds dels outputs (proj1 Pre) Rep Tick) as (state' & T & R & A & D & Frame).
  exists rd, tabs, rows, h, state', adds, dels, outputs.
  split; [exact Tick |]. split; [exact T |].
  split; [destruct use_ins; exact R |].
  split; [rewrite <- Erase; exact R |]. auto 12.
Qed.

(** The actual KH/KHS branch of gst_tick, with its existing gst_ok/step_ok
    proof, now consumes a normal Wasm invocation through step_sound_b. *)
Theorem step_gst_sound_b : forall q F s st c own t inputs,
  step_pre_b use_ins L q -> si_v q = false -> gst_ok c ->
  gs_mode c = Some (si_gc q, if use_ins then KH else KHS) ->
  gst_tabs c (si_gc q) own = Some t -> pre (if use_ins then KH else KHS) t = tagged (si_rows q) ->
  si_fuel q = cst_fuel (gs_c c) -> si_prog q = cst_prog (gs_c c) ->
  si_facts q = split_rels (gk_rels (si_gc q)) (norm inputs) ->
  invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal s st ->
  step_result q s st /\ exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick (si_fuel q) (si_prog q) (cst_db (gs_c c)) inputs =
      Some (cst_db (gs_c (gp_new sp)), outputs).
Proof.
  intros q F s st c own t inputs Pre V Ok Mode Tabs Tag Fuel Prog Facts Run.
  pose proof (step_sound_b q F s st Pre V Run) as Result. split; [exact Result |].
  destruct Result as (rd & tabs & rows & h & Eval & Rest).
  assert (Tick : exists adds dels outputs,
    genc_tick (si_gc q) (pre (if use_ins then KH else KHS) t) inputs = Some (tabs, adds, dels, outputs)).
  { rewrite Tag. unfold genc_tick. rewrite <- Facts, Eval. eauto. }
  destruct Tick as (adds & dels & outputs & Tick).
  set (sp := mk_gstep c (mk_gst (cst_after (gs_c c) adds dels) (gs_mode c) (Some tabs))
    (mk_step (gs_c c) (cst_after (gs_c c) adds dels) adds dels)).
  assert (E : gst_tick c own inputs = Some (sp, outputs)).
  { unfold gst_tick, sp. rewrite Mode, Tabs.
    replace (pre_in (if use_ins then KH else KHS) inputs) with inputs by (destruct use_ins; reflexivity).
    rewrite Tick. reflexivity. }
  pose proof (gst_tick_spec c own inputs Ok) as H. rewrite E in H.
  destruct H as (T & Step & Next & Rest'). exists sp, outputs.
  rewrite Fuel, Prog. auto.
Qed.

Timeout 300 Print Assumptions step_sound_b.
Timeout 300 Print Assumptions step_tick_sound_b.
Timeout 300 Print Assumptions step_gst_sound_b.
End AssemblyMode.

Definition step_sound := step_sound_b true.
Definition step_tick_sound := step_tick_sound_b true.
Definition step_gst_sound := step_gst_sound_b true.

End Assembly.
Timeout 300 Print Assumptions wp_record_run.
Timeout 300 Print Assumptions step_generated_plan.
Timeout 300 Print Assumptions step_entry_setup.
Timeout 300 Print Assumptions step_prefix_wp.
Timeout 300 Print Assumptions step_sound.
Timeout 300 Print Assumptions step_tick_sound.
Timeout 300 Print Assumptions step_gst_sound.
