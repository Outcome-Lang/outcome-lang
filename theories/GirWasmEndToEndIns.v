(** * The carried Wasm backend, end to end, with in-place insertion

    [GirWasmEndToEnd]'s theorems for [GirWasmEntryIns.wasm_compile_ins],
    the compiler at [WasmLibIns.proved_lib_ins] (the proved library plus
    the in-place insertion instance for state relations kept by a copy
    rule), for every program it accepts. One premise is left, named in the
    Section: [suffix_save_ins], the step's suffix obligation
    ([GirWasmCarriedStep]'s Section hypothesis [step_suffix_save]) at
    [proved_lib_ins], whose next tables may be carried tables inserted
    into in place ([YRef]) as well as fresh arrays. Everything else is
    closed: the load at [proved_lib_ins] ([load_genh_ready_ins]), the
    host's writes, the step's prefix and keep epilogue
    ([GirWasmCarriedInsStep.step_tick_sound_ins]), the server's state.
    Once [suffix_save_ins] is proved, instantiating the Section gives the
    closed end-to-end theorems for the insertion library. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedIns GirWasmCarriedInsFoot GirWasmCarriedStep
  GirWasmCarriedStepObl GirWasmCarriedLoadOwn GirWasmCarriedLoadObl GirWasmCarriedLoadReady
  GirWasmCarriedLoadClose GirWasmCarriedHost GirWasmLibCongr GirWasmCarriedInsStep
  WasmArrList WasmLib WasmLibStFoot WasmLibIns Carried GirServer CompilerCertificate
  GirWasmEntry GirWasmEntryIns GirWasmEndToEnd.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The load at the insertion library *)

Lemma proved_lib_ins_arr_list : arr_list_instances proved_lib_ins flat_schema.
Proof.
  intros its rt f Flat Inst. rewrite (proved_inst_ins_off PArr _ eq_refl) in Inst.
  exact (proved_lib_st_arr_list its rt f Flat Inst).
Qed.

Definition load_genh_ready_ins :=
  load_genh_ready_lib proved_lib_ins flat_schema proved_lib_ins_ok proved_lib_ins_okF
    proved_lib_ins_arr_list (fun its H => H).

(** ** The step's suffix obligation *)

(** [GirWasmCarriedStep]'s Section hypothesis [step_suffix_save], at a
    library [L]. *)
Definition suffix_save_obligation (L : prim_lib) : Prop :=
  pinsrows_frame L -> pinsrows_frameF L ->
  forall q p F s st, step_pre L q -> plan_static L q p -> prefix_ready L q p s st ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  wp (si_module q) (exec F (si_module q)) (cp_suffix p) s st (fun s' st' =>
    st' = [] /\ exists rd tabs rows h hp, suffix_ready q p rd tabs rows h hp s' /\
      suffix_bound q p rd rows h hp s').

Section EndToEndIns.
Hypothesis suffix_save_ins : suffix_save_obligation proved_lib_ins.

Definition step_tick_sound_ins' := step_tick_sound_ins suffix_save_ins.
Definition step_gst_sound_ins' := step_gst_sound_ins suffix_save_ins.

(** Instantiation (the engine's, as [WasmSub.instantiate] models it) gives
    such an instance, with both globals at the static data's end. *)
Theorem wasm_fresh_ins : forall fuel p W g m,
  wasm_compile_ins fuel p = Some W -> instantiate (wp_module W) = Some (g, m) ->
  exists top, g = [V32 (Z.of_N top); V32 (Z.of_N top)] /\ loadable_at W g m top.
Proof.
  intros fuel p W g m Comp Inst.
  destruct (wasm_compile_ins_inv _ _ _ Comp) as (_ & _ & _ & _ & Module).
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

(** ** Load *)

(** The state's image at [base], inside the arena, above the headers; the
    static data intact. A normal return of [load] then holds the state. *)
Theorem wasm_load_sound_ins : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_ins fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_ins_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Loadable as (hp0 & z1 & tail & -> & A & Le & Base & Data0).
  cbn in G0. injection G0 as E0. apply N2Z.inj in E0. subst hp0.
  assert (Data : Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data (wp_module W))).
  { eapply Forall_impl; [| exact Data0]. intros d Hd.
    exact (data_ok_mono _ _ _ _ lim hp (conj (fun x _ => eq_refl) Le) Hd). }
  assert (Genh : genh fuel p = Some (wp_code W)).
  { unfold genh_checked in Gen. destruct (genh fuel p) as [g'|]; [| discriminate].
    destruct (_ && _); [| discriminate]. exact Gen. }
  destruct (genh_okA _ _ _ Genh) as (_ & _ & Ld & Lm & Dd & Dm).
  set (q := Build_load_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    s base img hp z1 tail m k).
  assert (Base' : heap_base (List.length (wp_sts W)) <= N.of_nat base) by lia.
  assert (Pre : load_pre proved_lib_ins q).
  { unfold load_pre, load_pre_by, compile_var. cbn [q li_fuel li_prog li_gc li_ins li_sts li_outs li_module li_state li_base
      li_image li_hp li_z1 li_tail li_mem li_entry]. unfold li_globals.
    cbn [li_hp li_z1 li_tail]. auto 20. }
  destruct (load_genh_ready_ins q F sf st Pre Run) as (rows & top & Load & Rep & Stack & Ready & _).
  split; [exact Stack |]. exists rows. rewrite Ep. split; [exact Rep | exact Ready].
Qed.

(** ** Step *)

(** One tick: the instance holds [s]; the host writes the image of the
    tick's input facts at [base], at or above global 1 and below the new
    arena top; [step] returns normally. Then [tick] succeeds on [s] and
    these inputs; the instance holds its next state; and whatever the host
    decodes at the returned header is [tick]'s outputs and the state's
    gained and lost facts, relation by relation. *)
Theorem wasm_step_sound_ins : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_ins fuel p = Some W ->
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
  intros fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_ins_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  pose proof (holds_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct Host as (hp0 & top0 & tail & hp1 & _ & Eg' & _ & _ & _).
  subst g'. cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k false).
  rewrite Ep in Rep.
  assert (Pre : step_pre proved_lib_ins q).
  { unfold step_pre.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists s, inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_tick_sound_ins' q F sf st s inputs Pre eq_refl Rep eq_refl Run')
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

(** ** Any number of ticks *)

Theorem wasm_run_sound_ins : forall fuel p W k,
  wasm_compile_ins fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  forall evs s g m g' m', holds W s g m -> wasm_run W k g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof.
  intros fuel p W k Comp Export evs.
  induction evs as [|[inputs rd] rest IH]; intros s g m g' m' Holds Run.
  - inversion Run; subst. exists s. split; [reflexivity | exact Holds].
  - inversion Run as [| g0 m0 g1 m1 hp1 top inputs0 base img F sf h rd0 rest0 g2 m2
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest]; subst.
    destruct (wasm_step_sound_ins fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' _ _ g' m' Holds' Rest) as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
Qed.

(** ** The server's state (GirServer)

    The same step as the in-place branch of [GirServer.gst_tick]: on a
    normal return, [gst_tick] on the server's carried state takes that
    branch, its result satisfies the server's invariants, and it is
    [tick]. This is [step_gst_sound_ins] with the host's writes
    discharged. *)
Theorem wasm_step_gst_ins : forall fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t,
  wasm_compile_ins fuel p = Some W ->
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
Proof.
  intros fuel p W g m g' m' rows inputs base img k F sf st hp' top c own t
    Comp Ready Host G0 G1 Export Enc Agree Gap Bound Ok Mode Tabs Tag Fuel Prog Run.
  destruct (wasm_compile_ins_inv _ _ _ Comp) as (Ef & Ep & Gen & Flat & Module).
  destruct Host as (hp0 & top0 & tail & hp1 & Eg & Eg' & Le & Same & A).
  subst g g'. pose proof (carried_ready_host _ _ _ hp0 top0 tail m hp1 m' Ready Same A Le) as Ready'.
  cbn in G0, G1. injection G0 as E0. injection G1 as E1.
  apply N2Z.inj in E0, E1. subst hp1 top0.
  set (q := Build_step_input fuel p (wp_code W) (wp_ins W) (wp_sts W) (wp_rows W) (wp_module W)
    rows (split_rels (gk_rels (wp_code W)) (norm inputs)) base img hp' top tail m' k false).
  pose proof (gst_tabs_ok c (wp_code W) KH own t Ok Mode Tabs) as TabsOk. cbn [gtabs_ok] in TabsOk.
  assert (Rep : crep p (map GA rows) (cst_db (gs_c c))).
  { rewrite Prog. cbn [pre] in Tag. unfold retag, retag_ref in Tag.
    apply tagged_inj in Tag. rewrite <- Tag, (retag_rows _ _ _ TabsOk). exact TabsOk. }
  assert (Pre : step_pre proved_lib_ins q).
  { unfold step_pre.
    split; [exact Gen |]. split; [exact Module |]. split; [exact Export |].
    split; [exact Ready' |]. split; [exact Flat |]. split; [exact Enc |].
    split; [exact Agree |]. split; [exact Bound |]. split; [exact Gap |].
    exists (cst_db (gs_c c)), inputs. split; [exact Rep | reflexivity]. }
  assert (Run' : invoke F (si_module q) (si_entry q) [V32 (Z.of_nat (si_base q))]
    (si_globals q) (si_mem q) = ONormal sf st) by exact Run.
  destruct (step_gst_sound_ins' q F sf st c own t inputs Pre eq_refl Ok Mode Tabs Tag Fuel Prog eq_refl Run')
    as [_ (sp & outputs & E & Ok' & Step & Tick)].
  exists sp, outputs. auto.
Qed.

Timeout 300 Print Assumptions wasm_fresh_ins.
Timeout 300 Print Assumptions wasm_load_sound_ins.
Timeout 300 Print Assumptions wasm_step_sound_ins.
Timeout 300 Print Assumptions wasm_run_sound_ins.
Timeout 300 Print Assumptions wasm_step_gst_ins.
End EndToEndIns.

Timeout 300 Print Assumptions proved_lib_ins_arr_list.
Timeout 300 Print Assumptions load_genh_ready_ins.
Timeout 300 Print Assumptions wasm_fresh_ins.
Timeout 300 Print Assumptions wasm_load_sound_ins.
Timeout 300 Print Assumptions wasm_step_sound_ins.
Timeout 300 Print Assumptions wasm_run_sound_ins.
Timeout 300 Print Assumptions wasm_step_gst_ins.
