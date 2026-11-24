(** * The skip path's module as the host runs it: reclaim and "ctop" (#295)

    When [W = GirWasmEndToEndW.wasm_compile_w fuel (GirOrder.ord_prog p)]
    compiles the program (with OL_WASM_FUSE=1,
    [GirWasmSkipWFused.wasm_compile_wf]), the runtime's skip path
    (runtime/wasmrt/girwasm.ml, [prepare_skip] and [theorem_module]) runs
    the module [skip_host W]: [W]'s module with [GirWasmReclaim.add_reclaim]'s
    function appended when that accepts it
    ([GirWasmEndToEndReclaim.with_reclaim]; the runtime's [C.add_reclaim m
    sts], unless OL_WASM_RECLAIM_MODE=host), then the "ctop" export (global
    1) added ([GirWasmExport.add_export]), as the proved profile's module
    has them. The host calls its load, its step, and its reclaim when the
    carried region passes a threshold.

    - [host_export]: an export of [skip_host W] other than "reclaim" and
      "ctop" is [W]'s, and invoking it is invoking [W]'s function.
    - [host_reclaim]: a normal return of the reclaim keeps the state the
      instance holds ([GirWasmReclaimSound.add_reclaim_sound]).
    - [host_instantiate], [host_fresh]: the module instantiates as [W]'s
      does, to an instance [load] may be called on; [holds_w_loadable]: an
      instance that holds a state may be loaded again (the host's fallback
      reclaim reloads it).
    - [host_run_sound], [host_load_run_sound]: any run of ticks with
      reclaims between them ([host_run]), from an instance that holds a
      state or from a load, agrees with [tick] of the program compiled.
      They take of a composition only that its module is
      [compile_carried_v]'s and its load and step theorems, so they serve
      [wasm_compile_w], [wasm_compile_wf], and #296's genwo composition.
    - [skip_run_sound_wo], [skip_load_run_sound_wo] (fused: [_wfo]): the
      same for [tick fuel p] when the program compiled is [ord_prog p]
      ([GirWasmOrdRun.ticks_agree_ord]). Each takes #257's open prefix
      obligation as an explicit hypothesis, as the step theorems they rest
      on do.

    With OL_WASM_RECLAIM_MODE=host (an A/B setting) the module is
    [add_export (wp_module W) ctop_export]: [GirWasmOrdRun]'s theorems with
    [GirWasmExport.invoke_add_export]. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Sorting.Sorted.
From OC Require Import IncrProof.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex GirOrder GirSkipWTagged
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadReady GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmLibCongr GirWasmNoIns
  GirWasmSkipWShape GirWasmSkipWStep GirWasmCarriedSuffixView GirWasmEndToEndW
  GirWasmCarriedLoadX GirWasmSkipWLoad GirWasmEndToEndWLoad GirWasmSkipWFused
  GirWasmReclaim GirWasmReclaimFuncs GirWasmReclaimSound GirWasmEndToEndReclaim GirWasmExport
  GirWasmOrdRun.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** The export the host adds: global 1, the carried region's top. *)
Definition ctop_export : string * export_desc := ("ctop"%string, EGlobal 1).

(** The module the skip path's host runs for composition result [W]. *)
Definition skip_host (W : wasm_program) : wmodule := add_export (wp_module (with_reclaim W)) ctop_export.

(** ** [compile_carried_v]'s modules *)

(** Every function such a module exports by name is one of its own. *)
Lemma export_below_v : forall L st ld dm ins sts dsts outs M name k,
  compile_carried_v L st ld dm ins sts dsts outs = Some M ->
  find_export name (wm_exports M) = Some (EFunc k) -> (k < List.length (wm_funcs M))%nat.
Proof.
  intros L st ld dm ins sts dsts outs M name k Module Ex.
  unfold compile_carried_v in Module.
  destruct (cstep_v _ _ _ _ _ _ _) as [[fs c1]|]; [| discriminate].
  destruct (GirWasm.cload _ _ _ _ _) as [[fl c2]|]; [| discriminate].
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd c3]|]; [| discriminate].
  injection Module as Module. rewrite <- Module in Ex |- *. cbn [wm_exports wm_funcs] in Ex |- *.
  cbn [Datatypes.length]. rewrite !length_app. cbn [Datatypes.length]. unfold inst_base in Ex.
  cbn [find_export] in Ex.
  repeat match type of Ex with context [String.eqb ?a ?b] => destruct (String.eqb a b) end;
    try (injection Ex as <-); try discriminate; lia.
Qed.

(** Such a module has no reclaim export of its own. *)
Lemma no_reclaim_export_v : forall L st ld dm ins sts dsts outs M,
  compile_carried_v L st ld dm ins sts dsts outs = Some M ->
  find_export reclaim_name (wm_exports M) = None.
Proof.
  intros L st ld dm ins sts dsts outs M Module.
  unfold compile_carried_v in Module.
  destruct (cstep_v _ _ _ _ _ _ _) as [[fs c1]|]; [| discriminate].
  destruct (GirWasm.cload _ _ _ _ _) as [[fl c2]|]; [| discriminate].
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd c3]|]; [| discriminate].
  injection Module as <-. reflexivity.
Qed.

(** Instantiating such a module gives an instance [load] may be called
    on, both globals at the static data's end
    ([GirWasmEndToEnd.wasm_fresh]'s proof, for [compile_carried_v]). *)
Lemma fresh_v : forall L st ld dm ins dsts outs W g m,
  compile_carried_v L st ld dm ins (wp_sts W) dsts outs = Some (wp_module W) ->
  instantiate (wp_module W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof.
  intros L st ld dm ins dsts outs W g m Module Inst.
  unfold compile_carried_v in Module.
  destruct (cstep_v _ _ _ _ _ _ _) as [[fs' c1']|]; [| discriminate].
  destruct (GirWasm.cload _ _ _ _ _) as [[fl' c2']|]; [| discriminate].
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd' c3']|]; [| discriminate].
  injection Module as Module.
  set (db := heap_base (List.length (wp_sts W))) in *.
  set (top := round8 (db + N.of_nat (List.length (c_data c3')))) in *.
  assert (Min : wm_mem_min (wp_module W) = top / page_size + 1) by (rewrite <- Module; reflexivity).
  assert (Max : wm_mem_max (wp_module W) = None) by (rewrite <- Module; reflexivity).
  assert (Dat : wm_data (wp_module W) = [mk_data db (c_data c3')]) by (rewrite <- Module; reflexivity).
  assert (Glo : wm_globals (wp_module W) = [mk_global I32 true (Z.of_N top); mk_global I32 true (Z.of_N top)])
    by (rewrite <- Module; reflexivity).
  unfold instantiate in Inst. rewrite Min in Inst. unfold mem_limit in Inst. rewrite Max in Inst.
  destruct (top / page_size + 1 <=? max_pages) eqn:Pages; [| discriminate].
  apply N.leb_le in Pages. rewrite Dat in Inst. cbn [load_data d_offset d_bytes] in Inst.
  destruct (in_bounds (empty_mem (top / page_size + 1)) db (N.of_nat (List.length (c_data c3')))) eqn:Fit;
    [| discriminate].
  injection Inst as <- <-.
  assert (Top8 : db + N.of_nat (List.length (c_data c3')) <= top).
  { unfold top, round8. pose proof (N.div_mod (db + N.of_nat (List.length (c_data c3')) + 7) 8 ltac:(discriminate)).
    pose proof (N.mod_lt (db + N.of_nat (List.length (c_data c3')) + 7) 8 ltac:(discriminate)). lia. }
  assert (Db : 16 <= db) by (unfold db, heap_base, tab_hdr, tab_base; lia).
  assert (Small : top < 2 ^ 32).
  { unfold max_pages, page_size in Pages.
    pose proof (N.div_mod top 65536 ltac:(discriminate)).
    pose proof (N.mod_lt top 65536 ltac:(discriminate)). lia. }
  assert (Size : top <= (top / page_size + 1) * page_size).
  { unfold page_size. pose proof (N.div_mod top 65536 ltac:(discriminate)).
    pose proof (N.mod_lt top 65536 ltac:(discriminate)). lia. }
  assert (Wrap : wrap I32 (Z.of_N top) = Z.of_N top).
  { unfold wrap, modulus, width. apply Z.mod_small. lia. }
  exists top. unfold init_globals. rewrite Glo. cbn [map gl_type gl_init mkval]. rewrite Wrap.
  split; [reflexivity |].
  exists top, (Z.of_N top), []. split; [reflexivity |].
  split.
  { exists [V32 (Z.of_N top)]. split; [reflexivity |].
    cbn [mem_pages mem_size]. unfold mem_size. cbn [mem_pages]. repeat split; lia. }
  split; [lia |]. split; [lia |].
  rewrite Dat. constructor; [| constructor]. cbn [d_offset d_bytes mem_bytes].
  split; [exact Top8 |]. apply read_write_same.
Qed.

(** An instance that holds a state may be loaded again (the host's
    fallback reclaim: dump, clear, load): its static data is intact below
    global 1 ([GirWasmEndToEnd.holds_loadable] for [holds_w]). *)
Lemma holds_w_loadable : forall W s g m, holds_w W s g m ->
  exists top, nth_error g 1 = Some (V32 (Z.of_N top)) /\ loadable_at W g m top.
Proof.
  intros W s g m (rows & _ & [[C _] _]).
  destruct C as (hp & g1 & tail & -> & A & [Base Le] & Data & _).
  exists g1. split; [reflexivity |].
  exists hp, (Z.of_N g1), tail. auto.
Qed.

(** ** What the reclaim and the export keep *)

Lemma add_reclaim_some : forall M sts M', add_reclaim M sts = Some M' ->
  calls_ok M = true /\ exists f, M' = add_func M reclaim_name f.
Proof.
  intros M sts M' A. unfold add_reclaim in A. destruct (wm_globals M); [discriminate |].
  destruct (_ && _) eqn:C; [| discriminate]. injection A as <-.
  split; [repeat rewrite andb_true_iff in C; tauto | eexists; reflexivity].
Qed.

(** [carried_ready] reads a module only through its data segments. *)
Lemma carried_ready_add_func : forall M n f sts rows g m,
  carried_ready (add_func M n f) sts rows g m <-> carried_ready M sts rows g m.
Proof. intros M n f sts rows g m. split; intros H; exact H. Qed.

Lemma find_export_ctop_back : forall name M d, String.eqb name "ctop"%string = false ->
  find_export name (wm_exports (add_export M ctop_export)) = Some d -> find_export name (wm_exports M) = Some d.
Proof.
  intros name M d Ne Ex. cbn [add_export wm_exports ctop_export] in Ex.
  exact (find_export_app_back _ _ _ _ _ Ne Ex).
Qed.

(** ** A composition's module, as the host runs it *)

Section Host.

(** A composition: its module is [compile_carried_v]'s, and its load and
    step theorems, as [GirWasmEndToEndWLoad.wasm_load_sound_w] and
    [GirWasmEndToEndW.wasm_step_sound_w] state them. *)
Variable comp : nat -> prog -> option wasm_program.

Hypothesis comp_module : forall fuel q W, comp fuel q = Some W ->
  exists L st ld dm ins dsts outs, compile_carried_v L st ld dm ins (wp_sts W) dsts outs = Some (wp_module W).

Hypothesis comp_load : forall fuel q W s g m lim hp base img k F sf st,
  comp fuel q = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of q)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds_w W s (s_globals sf) (s_mem sf).

Hypothesis comp_step : forall fuel q W s g m g' m' inputs base img k F sf st hp' top,
  comp fuel q = Some W ->
  holds_w W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel q s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds_w W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).

(** An export other than "reclaim" and "ctop" is the composition's own,
    with the same invocations. *)
Lemma host_export : forall fuel q W name k, comp fuel q = Some W ->
  String.eqb name reclaim_name = false -> String.eqb name "ctop"%string = false ->
  find_export name (wm_exports (skip_host W)) = Some (EFunc k) ->
  find_export name (wm_exports (wp_module W)) = Some (EFunc k) /\
  forall F args g m, invoke F (skip_host W) k args g m = invoke F (wp_module W) k args g m.
Proof.
  intros fuel q W name k Comp Nr Nc Ex.
  unfold skip_host in Ex.
  pose proof (export_r_back W name _ Nr (find_export_ctop_back name _ _ Nc Ex)) as Ex0.
  split; [exact Ex0 |]. intros F args g m.
  unfold skip_host. rewrite invoke_add_export. unfold with_reclaim.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A; [| reflexivity].
  destruct (add_reclaim_some _ _ _ A) as [Calls [f ->]]. cbn [wp_module].
  apply (invoke_add_func _ _ _ Calls).
  destruct (comp_module fuel q W Comp) as (L & st & ld & dm & ins & dsts & outs & Module).
  exact (export_below_v _ _ _ _ _ _ _ _ _ _ _ Module Ex0).
Qed.

(** A normal return of the reclaim keeps the state the instance holds. *)
Lemma host_reclaim : forall fuel q W s g m g' m' k F sf st, comp fuel q = Some W ->
  holds_w W s g m -> host_writes g m g' m' ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc k) ->
  invoke F (skip_host W) k [] g' m' = ONormal sf st ->
  holds_w W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel q W s g m g' m' k F sf st Comp Holds Host Ex Run.
  destruct (holds_w_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  unfold skip_host in Ex.
  pose proof (find_export_ctop_back reclaim_name _ _ eq_refl Ex) as Ex1.
  unfold skip_host in Run. rewrite invoke_add_export in Run.
  unfold with_reclaim in Ex1, Run.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A.
  - cbn [wp_module] in Ex1, Run.
    destruct (add_reclaim_some _ _ _ A) as [_ [f E]]. subst M'.
    destruct (add_reclaim_sound _ _ _ rows F k g' m' sf st A Ex1
      (proj2 (carried_ready_add_func _ _ _ _ _ _ _) Ready) Run) as (t & r & tail & _ & _ & _ & Ready').
    exists rows. split; [exact Rep | exact (proj1 (carried_ready_add_func _ _ _ _ _ _ _) Ready')].
  - destruct (comp_module fuel q W Comp) as (L & st0 & ld & dm & ins & dsts & outs & Module).
    rewrite (no_reclaim_export_v _ _ _ _ _ _ _ _ _ Module) in Ex1. discriminate.
Qed.

(** The host's module instantiates as the composition's does. *)
Lemma host_instantiate : forall W, instantiate (skip_host W) = instantiate (wp_module W).
Proof.
  intros W. unfold skip_host. rewrite instantiate_add_export. unfold with_reclaim.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A; [| reflexivity].
  destruct (add_reclaim_some _ _ _ A) as [_ [f ->]]. reflexivity.
Qed.

(** A fresh instance of the host's module may be loaded. *)
Lemma host_fresh : forall fuel q W g m, comp fuel q = Some W -> instantiate (skip_host W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof.
  intros fuel q W g m Comp Inst. rewrite host_instantiate in Inst.
  destruct (comp_module fuel q W Comp) as (L & st & ld & dm & ins & dsts & outs & Module).
  exact (fresh_v _ _ _ _ _ _ _ W g m Module Inst).
Qed.

(** Ticks through the host's module, with reclaims between them; each
    tick's inputs encoded without index facts, as
    [GirWasmEndToEndWLoad.wasm_run_w] has them. *)
Inductive host_run (W : wasm_program) (k kr : nat) : list val -> mem ->
    list (db * list (list (list value))) -> list val -> mem -> Prop :=
| hr_done : forall g m, host_run W k kr g m [] g m
| hr_tick : forall g m g1 m1 hp1 top inputs base img F sf h rd rest g' m',
    host_writes g m g1 m1 ->
    nth_error g1 0 = Some (V32 (Z.of_N hp1)) -> nth_error g1 1 = Some (V32 (Z.of_N top)) ->
    encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
    wc_agrees (getm m1) base img ->
    top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp1 ->
    invoke F (skip_host W) k [V32 (Z.of_nat base)] g1 m1 = ONormal sf [V32 (Z.of_N h)] ->
    decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
    host_run W k kr (s_globals sf) (s_mem sf) rest g' m' ->
    host_run W k kr g m ((inputs, rd) :: rest) g' m'
| hr_reclaim : forall g m g1 m1 F sf st evs g' m',
    host_writes g m g1 m1 ->
    invoke F (skip_host W) kr [] g1 m1 = ONormal sf st ->
    host_run W k kr (s_globals sf) (s_mem sf) evs g' m' ->
    host_run W k kr g m evs g' m'.

Theorem host_run_sound : forall fuel q W k kr, comp fuel q = Some W ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds_w W s g m -> host_run W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel q (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel q W k kr Comp Export ExR evs s g m g' m' Holds Run.
  destruct (host_export fuel q W step_name k Comp eq_refl eq_refl Export) as [Ex0 Inv].
  revert s Holds.
  induction Run as [g m | g m g1 m1 hp1 top inputs base img F sf h rd rest g' m'
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest IH
    | g m g1 m1 F sf st evs g' m' Host Call Rest IH]; intros s Holds.
  - exists s. split; [reflexivity | exact Holds].
  - rewrite Inv in Call.
    destruct (comp_step fuel q W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Ex0 Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' Holds') as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
  - exact (IH s (host_reclaim fuel q W s g m g1 m1 kr F sf st Comp Holds Host ExR Call)).
Qed.

(** A load through the host's module, then any run. *)
Theorem host_load_run_sound : forall fuel q W kl ks kr s g m lim hp base img F sf st evs g' m',
  comp fuel q = Some W ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of q)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (skip_host W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  host_run W ks kr (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel q (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel q W kl ks kr s g m lim hp base img F sf st evs g' m'
    Comp El Es Er Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  destruct (host_export fuel q W load_name kl Comp eq_refl eq_refl El) as [El0 Inv].
  rewrite Inv in Load.
  destruct (comp_load fuel q W s g m lim hp base img kl F sf st
    Comp Sorted States Loadable G0 El0 Enc Agree Gap Bound Load) as [Stack Holds].
  split; [exact Stack |].
  exact (host_run_sound fuel q W ks kr Comp Es Er evs s _ _ g' m' Holds Run).
Qed.

End Host.

Lemma comp_module_w : forall fuel q W, wasm_compile_w fuel q = Some W ->
  exists L st ld dm ins dsts outs, compile_carried_v L st ld dm ins (wp_sts W) dsts outs = Some (wp_module W).
Proof.
  intros fuel q W Comp. destruct (wasm_compile_w_inv _ _ _ Comp) as (_ & _ & _ & _ & Module).
  do 7 eexists. exact Module.
Qed.

Lemma comp_module_wf : forall fuel q W, wasm_compile_wf fuel q = Some W ->
  exists L st ld dm ins dsts outs, compile_carried_v L st ld dm ins (wp_sts W) dsts outs = Some (wp_module W).
Proof.
  intros fuel q W Comp. destruct (wasm_compile_wf_inv _ _ _ Comp) as (_ & _ & _ & _ & _ & Module).
  do 7 eexists. exact Module.
Qed.

(** ** The skip path: [wasm_compile_w] at [ord_prog p], for [tick fuel p] *)

Section HostWO.

(** The step's open obligation, as [GirWasmEndToEndW]'s Section has it. *)
Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem skip_run_sound_wo : forall fuel p W k kr,
  wasm_compile_w fuel (ord_prog p) = Some W ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds_w W s g m -> host_run W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k kr Comp Es Er evs s g m g' m' Holds Run.
  destruct (host_run_sound wasm_compile_w comp_module_w (wasm_step_sound_w step_prefix_tables_w)
    fuel (ord_prog p) W k kr Comp Es Er evs s g m g' m' Holds Run) as (s_end & Agree & HoldsEnd).
  exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end (holds_w_sorted W s g m Holds) Agree).
Qed.

Theorem skip_load_run_sound_wo : forall fuel p W kl ks kr s g m lim hp base img F sf st evs g' m',
  wasm_compile_w fuel (ord_prog p) = Some W ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (skip_host W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  host_run W ks kr (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W kl ks kr s g m lim hp base img F sf st evs g' m'
    Comp El Es Er Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  rewrite <- (states_ord p) in States.
  destruct (host_load_run_sound wasm_compile_w comp_module_w wasm_load_sound_w
    (wasm_step_sound_w step_prefix_tables_w) fuel (ord_prog p) W kl ks kr s g m lim hp base img F sf st
    evs g' m' Comp El Es Er Sorted States Loadable G0 Enc Agree Gap Bound Load Run)
    as (Stack & s_end & Agree' & HoldsEnd).
  split; [exact Stack |]. exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree').
Qed.

End HostWO.

(** ** The same for the fused composition [wasm_compile_wf] *)

Section HostWFO.

(** The fused step's open obligation, as [GirWasmSkipWFused]'s Section has it. *)
Hypothesis step_prefix_tables_wf : forall q p F s st hp G vs ws,
  step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem skip_run_sound_wfo : forall fuel p W k kr,
  wasm_compile_wf fuel (ord_prog p) = Some W ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds_w W s g m -> host_run W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W k kr Comp Es Er evs s g m g' m' Holds Run.
  destruct (host_run_sound wasm_compile_wf comp_module_wf (wasm_step_sound_wf step_prefix_tables_wf)
    fuel (ord_prog p) W k kr Comp Es Er evs s g m g' m' Holds Run) as (s_end & Agree & HoldsEnd).
  exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end (holds_w_sorted W s g m Holds) Agree).
Qed.

Theorem skip_load_run_sound_wfo : forall fuel p W kl ks kr s g m lim hp base img F sf st evs g' m',
  wasm_compile_wf fuel (ord_prog p) = Some W ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (skip_host W) kl [V32 (Z.of_nat base)] g m = ONormal sf st ->
  host_run W ks kr (s_globals sf) (s_mem sf) evs g' m' ->
  st = [V32 0] /\ exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W kl ks kr s g m lim hp base img F sf st evs g' m'
    Comp El Es Er Sorted States Loadable G0 Enc Agree Gap Bound Load Run.
  rewrite <- (states_ord p) in States.
  destruct (host_load_run_sound wasm_compile_wf comp_module_wf wasm_load_sound_wf
    (wasm_step_sound_wf step_prefix_tables_wf) fuel (ord_prog p) W kl ks kr s g m lim hp base img F sf st
    evs g' m' Comp El Es Er Sorted States Loadable G0 Enc Agree Gap Bound Load Run)
    as (Stack & s_end & Agree' & HoldsEnd).
  split; [exact Stack |]. exists s_end. split; [| exact HoldsEnd].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree').
Qed.

End HostWFO.

Timeout 300 Print Assumptions fresh_v.
Timeout 300 Print Assumptions holds_w_loadable.
Timeout 300 Print Assumptions host_instantiate.
Timeout 300 Print Assumptions host_fresh.
Timeout 300 Print Assumptions skip_run_sound_wo.
Timeout 300 Print Assumptions skip_load_run_sound_wo.
Timeout 300 Print Assumptions skip_run_sound_wfo.
Timeout 300 Print Assumptions skip_load_run_sound_wfo.
