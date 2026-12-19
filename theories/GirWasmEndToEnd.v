(** * The carried Wasm backend, end to end

    One statement for the module the proved profile runs:

      for every program [wasm_compile] accepts, a normal return of the
      emitted module's [load] on the image of a state makes the instance
      hold that state, and a normal return of its [step] on an instance
      that holds a state, called on the image of a tick's inputs, leaves
      rows that decode to exactly [tick]'s outputs and the facts the state
      gained and lost, and an instance that holds [tick]'s next state.

    [wasm_compile] is what the runtime does for the proved profile
    (runtime/wasmrt/girwasm.ml with OL_WASM_LIB=proved, no fusion and no
    retain rewrite): [genh_checked]'s in-place programs, the declared
    column types, [compile_carried] at the proved library
    [WasmLib.proved_lib_st]. Nothing here is specific to a program: the
    theorems quantify over every program the function accepts.

    What "the instance holds a state" means is [holds]: the tables in the
    module's memory represent the state ([crep]) and satisfy the carried
    invariant every step starts from ([carried_ready]). The host between
    two calls is any [host_writes]: bytes written at or above global 1 (the
    carried region's top), the arena's top (global 0) anywhere at or above
    it, the memory possibly grown.

    Composed from: [GirWasmCarriedLoadClose.load_genh_ready_lib] (load),
    [GirWasmCarriedHost.carried_ready_host] (the host's writes),
    [GirWasmCarriedStep.step_tick_sound] with the suffix proof
    [GirWasmCarriedSuffixTab.step_suffix_save_tab] and the two generated
    obligations [proved_st_tables_arrays] and [proved_st_prefix_tables]
    (step), and GirServer's [gst_tick_spec] through
    [step_gst_sound_proved_st] (the server's state).

    Soundness on normal return only: a trap or a call that exhausts its
    fuel says nothing, and the host then discards the instance's tables.
    What stays outside (trusted): the binary encoder
    [WasmSubEncode.encode], the engine agreeing with [WasmSub]'s semantics,
    the host glue that writes the image, sets global 0 and reads the result
    as [encode_rels] and [decode_rels] say, and extraction. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadOwn GirWasmCarriedLoadObl GirWasmCarriedLoadReady GirWasmCarriedLoadClose
  GirWasmCarriedSuffixTab GirWasmCarriedStateful GirWasmCarriedStateShape
  GirWasmCarriedStateOutputs GirWasmCarriedHost
  WasmArrList WasmPrimArrPtr WasmLib WasmLibStFoot Carried GirServer CompilerCertificate
  GirWasmEntry.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The proved library's load *)

Definition flat_schema (its : list ty) : Prop := forallb GirWasm.flat_col its = true.

(** On a flat row type the stateful library's list-to-array instance is the
    proved [f_arr_list], ready ([st_inst] adds rows with list columns, which
    a state schema never has). *)
Lemma proved_lib_st_arr_list : arr_list_instances proved_lib_st flat_schema.
Proof.
  intros its rt f Flat Inst.
  change (proved_inst_st PArr [YL (tab_ty its)] = Some (rt, f)) in Inst.
  unfold proved_inst_st in Inst.
  destruct (proved_inst PArr [YL (tab_ty its)]) as [[rt0 f0]|] eqn:E.
  - injection Inst as <- <-. exact (proved_arr_list_instance_inv (tab_ty its) rt0 f0 E).
  - exfalso. unfold proved_inst in E.
    destruct (arr_list_ready (tab_ty its)) eqn:Ready; [discriminate E |].
    unfold st_inst, tab_ty in Inst. fold (tab_ty its) in Inst.
    destruct (arr_ptr_ready (tab_ty its)) eqn:Ptr; [| discriminate Inst].
    apply arr_ptr_ready_spec in Ptr as (_ & Pos & Small & Mod).
    unfold arr_list_ready in Ready.
    rewrite (tab_ty_inline its Flat) in Ready.
    apply N.ltb_lt in Pos, Small. apply N.eqb_eq in Mod.
    rewrite Pos, Small, Mod in Ready. discriminate Ready.
Qed.

(** The executable load establishes the carried invariant, for the
    library the proved profile compiles with. *)
Definition load_genh_ready_st_b (use_ins : bool) :=
  load_genh_ready_lib_b proved_lib_st flat_schema (GirWasmLibCongr.lib_ok_ni_of _ _ proved_lib_st_ok) (GirWasmLibCongr.lib_okF_ni_of _ _ proved_lib_st_okF)
    proved_lib_st_arr_list (fun its H => H) use_ins.

Definition load_genh_ready_st := load_genh_ready_st_b true.

(** ** The proved library's step *)

Definition proved_st_suffix_save_b (use_ins : bool) :=
  step_suffix_save_tab_b proved_lib_st proved_lib_st_ok proved_lib_st_okF
    proved_lib_st_no_insertion use_ins (proved_st_tables_arrays_b use_ins) (proved_st_prefix_tables_b use_ins).

Definition proved_st_suffix_save := proved_st_suffix_save_b true.

Definition step_tick_sound_st_b (use_ins : bool) :=
  step_tick_sound_b proved_lib_st (GirWasmLibCongr.lib_ok_ni_of _ _ proved_lib_st_ok) (GirWasmLibCongr.lib_okF_ni_of _ _ proved_lib_st_okF)
    (ins_frame_none proved_lib_st proved_lib_st_no_insertion)
    (ins_frameF_none proved_lib_st proved_lib_st_no_insertion)
    use_ins (proved_st_suffix_save_b use_ins).

Definition step_tick_sound_st := step_tick_sound_st_b true.

(** ** An instance that holds a state *)

(** The instance (its globals and memory) holds database [s]: its tables'
    rows represent [s] and satisfy the invariant a step starts from. *)
Definition holds (W : wasm_program) (s : db) (g : list val) (m : mem) : Prop :=
  exists rows, crep (wp_prog W) (map GA rows) s /\
    carried_ready (wp_module W) (wp_sts W) rows g m.

(** The host between two calls: bytes at or above global 1 change, global
    0 moves anywhere at or above global 1 inside the memory. *)
Definition host_writes (g : list val) (m : mem) (g' : list val) (m' : mem) : Prop :=
  exists hp top tail hp',
    g = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail /\
    g' = V32 (Z.of_N hp') :: V32 (Z.of_N top) :: tail /\
    top <= hp' /\ same_below top (mem_bytes m) (mem_bytes m') /\ arena g' m' hp'.

Lemma holds_host : forall W s g m g' m',
  holds W s g m -> host_writes g m g' m' -> holds W s g' m'.
Proof.
  intros W s g m g' m' (rows & Rep & Ready) (hp & top & tail & hp' & -> & -> & Le & Same & A).
  exists rows. split; [exact Rep |].
  exact (carried_ready_host _ _ _ hp top tail m hp' m' Ready Same A Le).
Qed.

(** ** A fresh instance *)

(** What [load] needs of the instance it is called on: the arena's top
    inside the memory and the static data intact below [lim]. *)
Definition loadable_at (W : wasm_program) (g : list val) (m : mem) (lim : N) : Prop :=
  exists hp z1 tail, g = V32 (Z.of_N hp) :: V32 z1 :: tail /\ arena g m hp /\ lim <= hp /\
    heap_base (List.length (wp_sts W)) <= lim /\
    Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) lim) (wm_data (wp_module W)).

(** Instantiation (the engine's, as [WasmSub.instantiate] models it) gives
    such an instance, with both globals at the static data's end. *)
Theorem wasm_fresh_b : forall use_ins fuel p W g m,
  wasm_compile_b use_ins fuel p = Some W -> instantiate (wp_module W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof.
  intros use_ins fuel p W g m Comp Inst.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (_ & _ & _ & _ & Module).
  destruct (compile_carried_inv _ _ _ _ _ _ _ _ Module)
    as (fs & c1 & fl & c2 & fd & c3 & _ & _ & _ & _ & Globals & Data & _).
  unfold compile_carried in Module.
  destruct (GirWasm.cstep _ _ _ _ _ _ _) as [[fs' c1']|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cload _ _ _ _ _) as [[fl' c2']|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd' c3']|] eqn:Dump; [| discriminate]. cbn [GirGen.obind] in Module.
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

Theorem wasm_fresh : forall fuel p W g m,
  wasm_compile fuel p = Some W -> instantiate (wp_module W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof. exact (wasm_fresh_b true). Qed.

Theorem wasm_fresh_st : forall fuel p W g m,
  wasm_compile_st fuel p = Some W -> instantiate (wp_module W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof. exact (wasm_fresh_b false). Qed.

(** The host's writes at or above [lim], with the arena's top anywhere at
    or above it inside the memory, keep an instance loadable. *)
Lemma loadable_host : forall W g m lim tail hp' z1 m',
  loadable_at W g m lim -> same_below lim (mem_bytes m) (mem_bytes m') ->
  arena (V32 (Z.of_N hp') :: V32 z1 :: tail) m' hp' -> lim <= hp' ->
  loadable_at W (V32 (Z.of_N hp') :: V32 z1 :: tail) m' lim.
Proof.
  intros W g m lim tail hp' z1 m' (hp & z0 & tl0 & _ & _ & _ & Base & Data) Same A Le.
  exists hp', z1, tail. split; [reflexivity |]. split; [exact A |]. split; [exact Le |].
  split; [exact Base |].
  eapply Forall_impl; [| exact Data]. intros d Hd.
  exact (data_ok_mono _ _ _ _ lim lim (conj Same (N.le_refl _)) Hd).
Qed.

(** An instance that holds a state is loadable again (a reload replaces
    its tables): its static data is intact below global 1. *)
Lemma holds_loadable : forall W s g m, holds W s g m ->
  exists top, nth_error g 1 = Some (V32 (Z.of_N top)) /\ loadable_at W g m top.
Proof.
  intros W s g m (rows & _ & [[C _] _]).
  destruct C as (hp & g1 & tail & -> & A & [Base Le] & Data & _).
  exists g1. split; [reflexivity |].
  exists hp, (Z.of_N g1), tail. auto.
Qed.

(** ** Load *)

(** The state's image at [base], inside the arena, above the headers; the
    static data intact. A normal return of [load] then holds the state. *)
Theorem wasm_load_sound_b : forall use_ins fuel p W s g m lim hp base img k F sf st,
  wasm_compile_b use_ins fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof.
  intros use_ins fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Loadable as (hp0 & z1 & tail & -> & A & Le & Base & Data0).
  cbn in G0. injection G0 as E0. apply N2Z.inj in E0. subst hp0.
  assert (Data : Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data (wp_module W))).
  { eapply Forall_impl; [| exact Data0]. intros d Hd.
    exact (data_ok_mono _ _ _ _ lim hp (conj (fun x _ => eq_refl) Le) Hd). }
  assert (Genh : genh_b use_ins fuel p = Some (wp_code W)).
  { unfold genh_checked_b in Gen. destruct (genh_b use_ins fuel p) as [g'|]; [| discriminate].
    destruct (_ && _); [| discriminate]. exact Gen. }
  destruct (genh_b_okA _ _ _ _ Genh) as (_ & _ & Ld & Lm & Dd & Dm).
  set (q := Build_load_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    s base img hp z1 tail m k).
  assert (Base' : heap_base (List.length (wp_sts W)) <= N.of_nat base) by lia.
  assert (Pre : load_pre_by (genh_b use_ins) false proved_lib_st q).
  { unfold load_pre_by, compile_var. cbn [q li_fuel li_prog li_gc li_ins li_sts li_outs li_module li_state li_base
      li_image li_hp li_z1 li_tail li_mem li_entry]. unfold li_globals.
    cbn [li_hp li_z1 li_tail]. auto 20. }
  destruct (load_genh_ready_st_b use_ins q F sf st Pre Run) as (rows & top & Load & Rep & Stack & Ready & _).
  split; [exact Stack |]. exists rows. rewrite Ep. split; [exact Rep | exact Ready].
Qed.

Theorem wasm_load_sound : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof. exact (wasm_load_sound_b true). Qed.

Theorem wasm_load_sound_st : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_st fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof. exact (wasm_load_sound_b false). Qed.

(** ** Step *)

(** One tick: the instance holds [s]; the host writes the image of the
    tick's input facts at [base], at or above global 1 and below the new
    arena top; [step] returns normally. Then [tick] succeeds on [s] and
    these inputs; the instance holds its next state; and whatever the host
    decodes at the returned header is [tick]'s outputs and the state's
    gained and lost facts, relation by relation. *)
Theorem wasm_step_sound_b : forall use_ins fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_b use_ins fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof.
  intros use_ins fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  pose proof (holds_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct Host as (hp0 & top0 & tail & hp1 & _ & Eg' & _ & _ & _).
  subst g'. cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k false).
  rewrite Ep in Rep.
  assert (Pre : step_pre_b use_ins proved_lib_st q).
  { unfold step_pre_b, step_pre_by.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists s, inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_tick_sound_st_b use_ins q F sf st s inputs Pre eq_refl Rep eq_refl Run')
    as (rd & tabs & rows' & h & s' & adds & dels & outputs & _ & Tick & _ & Rep' & Ea & Ed &
      Stack & Ready' & Decode & Eo & Ea' & Ed').
  exists s', outputs, h.
  split; [exact Tick |]. split; [exact Stack |]. split.
  - exists rows'. rewrite Ep. split; [exact Rep' | exact Ready'].
  - intros rd0 Dec. cbn [q si_outs si_gc] in Decode, Eo, Ea', Ed'.
    rewrite Dec in Decode.
    destruct (wc_oks (wp_rows W) rd); [| discriminate Decode].
    injection Decode as ->. subst adds dels. auto.
Qed.

Theorem wasm_step_sound : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof. exact (wasm_step_sound_b true). Qed.

Theorem wasm_step_sound_st : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_st fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof. exact (wasm_step_sound_b false). Qed.

(** ** Any number of ticks *)

(** What the host observes of a run of ticks from an instance: for each
    tick, the input facts and the rows it decoded. *)
Inductive wasm_run (W : wasm_program) (k : nat) : list val -> mem ->
    list (db * list (list (list value))) -> list val -> mem -> Prop :=
| run_done : forall g m, wasm_run W k g m [] g m
| run_tick : forall g m g1 m1 hp1 top inputs base img F sf h rd rest g' m',
    host_writes g m g1 m1 ->
    nth_error g1 0 = Some (V32 (Z.of_N hp1)) -> nth_error g1 1 = Some (V32 (Z.of_N top)) ->
    encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
    wc_agrees (getm m1) base img ->
    top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp1 ->
    invoke F (wp_module W) k [V32 (Z.of_nat base)] g1 m1 = ONormal sf [V32 (Z.of_N h)] ->
    decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
    wasm_run W k (s_globals sf) (s_mem sf) rest g' m' ->
    wasm_run W k g m ((inputs, rd) :: rest) g' m'.

(** The reference: the same ticks by [tick], each with the rows the
    module must have produced for it. *)
Fixpoint ticks_agree (fuel : nat) (p : prog) (k : gcodec) (s : db)
    (evs : list (db * list (list (list value)))) (s_end : db) : Prop :=
  match evs with
  | [] => s_end = s
  | (inputs, rd) :: rest =>
      exists s' outputs, tick fuel p s inputs = Some (s', outputs) /\
        outputs = facts_of (gk_outs k) (firstn (List.length (gk_outs k)) rd) /\
        Rules.fresh s' s = facts_of (gk_states k)
          (firstn (List.length (gk_states k)) (skipn (List.length (gk_outs k)) rd)) /\
        Rules.fresh s s' = facts_of (gk_states k)
          (skipn (List.length (gk_outs k) + List.length (gk_states k)) rd) /\
        ticks_agree fuel p k s' rest s_end
  end.

Theorem wasm_run_sound_b : forall use_ins fuel p W k,
  wasm_compile_b use_ins fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds W s g m -> wasm_run W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof.
  intros use_ins fuel p W k Comp Export evs.
  induction evs as [|[inputs rd] rest IH]; intros s g m g' m' Holds Run.
  - inversion Run; subst. exists s. split; [reflexivity | exact Holds].
  - inversion Run as [| g0 m0 g1 m1 hp1 top inputs0 base img F sf h rd0 rest0 g2 m2
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest]; subst.
    destruct (wasm_step_sound_b use_ins fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' _ _ g' m' Holds' Rest) as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
Qed.

Theorem wasm_run_sound : forall fuel p W k,
  wasm_compile fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds W s g m -> wasm_run W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof. exact (wasm_run_sound_b true). Qed.

Theorem wasm_run_sound_st : forall fuel p W k,
  wasm_compile_st fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds W s g m -> wasm_run W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof. exact (wasm_run_sound_b false). Qed.

Lemma tagged_inj : forall a b, tagged a = tagged b -> a = b.
Proof.
  intros a b E.
  assert (L : List.length a = List.length b)
    by (rewrite <- (length_tagged a), <- (length_tagged b), E; reflexivity).
  apply nth_error_ext. intros j.
  destruct (nth_error a j) as [x|] eqn:Ea; destruct (nth_error b j) as [y|] eqn:Eb.
  - pose proof (nth_tagged a j x Ea) as Ta. pose proof (nth_tagged b j y Eb) as Tb.
    rewrite E in Ta. rewrite Ta in Tb. injection Tb as ->. reflexivity.
  - apply nth_error_None in Eb.
    assert (J : (j < List.length a)%nat) by (apply nth_error_Some; congruence). lia.
  - apply nth_error_None in Ea.
    assert (J : (j < List.length b)%nat) by (apply nth_error_Some; congruence). lia.
  - reflexivity.
Qed.

(** ** The server's state (GirServer)

    The same step as the in-place branch of [GirServer.gst_tick]: on a
    normal return, [gst_tick] on the server's carried state takes that
    branch, its result satisfies the server's invariants, and it is
    [tick]. This is [step_gst_sound_proved_st] with the host's writes
    discharged. *)
Theorem wasm_step_gst_b : forall use_ins fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t,
  wasm_compile_b use_ins fuel p = Some W ->
  carried_ready (wp_module W) (wp_sts W) rows g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  gst_ok c -> gs_mode c = Some (wp_code W, if use_ins then KH else KHS) ->
  gst_tabs c (wp_code W) own = Some t -> pre (if use_ins then KH else KHS) t = tagged rows ->
  fuel = cst_fuel (gs_c c) -> p = cst_prog (gs_c c) ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick fuel p (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outputs).
Proof.
  intros use_ins fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t
    Comp Ready Host G0 G1 Export Enc Agree Gap Bound Ok Mode Tabs Tag Fuel Prog Run.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Host as (hp0 & top0 & tail & hp1 & Eg & Eg' & Le & Same & A).
  subst g g'. pose proof (carried_ready_host _ _ _ hp0 top0 tail m hp1 m' Ready Same A Le) as Ready'.
  cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k false).
  pose proof (gst_tabs_ok c (wp_code W) (if use_ins then KH else KHS) own t Ok Mode Tabs) as TabsOk.
  assert (TabsOk' : crep (cst_prog (gs_c c)) (map erase t) (cst_db (gs_c c)))
    by (destruct use_ins; exact TabsOk).
  assert (Rep : crep p (map GA rows) (cst_db (gs_c c))).
  { rewrite Prog.
    assert (Tag' : retag t = tagged rows) by (destruct use_ins; exact Tag).
    unfold retag, retag_ref in Tag'.
    apply tagged_inj in Tag'. rewrite <- Tag', (retag_rows _ _ _ TabsOk'). exact TabsOk'. }
  assert (Pre : step_pre_b use_ins proved_lib_st q).
  { unfold step_pre_b, step_pre_by.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready' |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists (cst_db (gs_c c)), inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_gst_sound_proved_st_b use_ins q F sf st c own t inputs Pre eq_refl Ok Mode Tabs Tag Fuel Prog eq_refl Run')
    as [_ (sp & outputs & E & Ok' & Step & Tick)].
  exists sp, outputs. auto.
Qed.

Theorem wasm_step_gst : forall fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t,
  wasm_compile fuel p = Some W ->
  carried_ready (wp_module W) (wp_sts W) rows g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  gst_ok c -> gs_mode c = Some (wp_code W, KH) ->
  gst_tabs c (wp_code W) own = Some t -> pre KH t = tagged rows ->
  fuel = cst_fuel (gs_c c) -> p = cst_prog (gs_c c) ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick fuel p (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outputs).
Proof. exact (wasm_step_gst_b true). Qed.

Theorem wasm_step_gst_st : forall fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t,
  wasm_compile_st fuel p = Some W ->
  carried_ready (wp_module W) (wp_sts W) rows g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  gst_ok c -> gs_mode c = Some (wp_code W, KHS) ->
  gst_tabs c (wp_code W) own = Some t -> pre KHS t = tagged rows ->
  fuel = cst_fuel (gs_c c) -> p = cst_prog (gs_c c) ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists sp outputs,
    gst_tick c own inputs = Some (sp, outputs) /\ gst_ok (gp_new sp) /\ step_ok (gp_step sp) /\
    tick fuel p (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outputs).
Proof. exact (wasm_step_gst_b false). Qed.

Timeout 300 Print Assumptions proved_lib_st_arr_list.
Timeout 300 Print Assumptions load_genh_ready_st.
Timeout 300 Print Assumptions step_tick_sound_st.
Timeout 300 Print Assumptions wasm_fresh.
Timeout 300 Print Assumptions wasm_fresh_st.
Timeout 300 Print Assumptions wasm_load_sound.
Timeout 300 Print Assumptions wasm_load_sound_st.
Timeout 300 Print Assumptions wasm_step_sound.
Timeout 300 Print Assumptions wasm_step_sound_st.
Timeout 300 Print Assumptions wasm_run_sound.
Timeout 300 Print Assumptions wasm_run_sound_st.
Timeout 300 Print Assumptions wasm_step_gst.
Timeout 300 Print Assumptions wasm_step_gst_st.
