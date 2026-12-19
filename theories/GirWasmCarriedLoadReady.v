(** * Executable load to the recurrent step invariant

    The two remaining instance obligations are attached to the ACTUAL load
    boundary. Ordinary lib_ok/lib_okF do not specify these allocation facts. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmSimAll GirWasmLibFoot GirWasmFootAll GirWasmCarried GirWasmCarriedLoad GirWasmCarriedOwn
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmKeepView GirWasmKeepViewObl
  GirWasmCarriedStep GirWasmLibCongr GirWasmNoIns.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Record load_input := {
  li_fuel : nat; li_prog : prog; li_gc : gcodec;
  li_ins : list (list ty); li_sts : list (list ty); li_outs : list (list ty);
  li_module : wmodule; li_state : db; li_base : nat; li_image : list Ascii.ascii;
  li_hp : N; li_z1 : Z; li_tail : list val; li_mem : mem; li_entry : nat
}.
Definition li_globals q := V32 (Z.of_N (li_hp q)) :: V32 (li_z1 q) :: li_tail q.

(** Both compilers' modules have the load shape: the keep-view variant's
    [load] and [dump] are [cload]'s and [cdump]'s, as [compile_carried]'s. *)
Lemma compile_carried_v_load_shape : forall L step load dump ins sts outs M,
  compile_carried_v L step load dump ins sts sts outs = Some M -> load_shape L load dump sts M.
Proof.
  intros L step load dump ins sts outs M Hc.
  destruct (compile_carried_v_inv _ _ _ _ _ _ _ _ _ Hc)
    as (fs & c1 & fl & c2 & fd & c3 & _ & Ecl & Ecd & Ef & _ & Ed & _ & _ & Ek & _ & _).
  exists fs, c1, fl, c2, fd, c3. auto.
Qed.

Lemma compile_var_load_shape : forall v L step load dump ins sts outs M,
  compile_var v L step load dump ins sts outs = Some M -> load_shape L load dump sts M.
Proof.
  intros [|] L step load dump ins sts outs M Hc; unfold compile_var in Hc.
  - exact (compile_carried_v_load_shape _ _ _ _ _ _ _ _ Hc).
  - exact (compile_carried_load_shape _ _ _ _ _ _ _ _ Hc).
Qed.

(** A load's precondition, for the code a generator [gen] makes, compiled
    by the compiler variant [v] ([GirWasmCarriedStep.compile_var]):
    [compile_carried], or the keep-view [compile_carried_v]. *)
Definition load_pre_by (gen : nat -> prog -> option gcodec) (v : bool) L q : Prop :=
  gen (li_fuel q) (li_prog q) = Some (li_gc q) /\
  StronglySorted flt (li_state q) /\
  (forall f, In f (li_state q) -> In (fst f) (states_of (li_prog q))) /\
  forallb okA (gp_defs (gk_load (li_gc q))) = true /\ okA (gp_main (gk_load (li_gc q))) = true /\
  forallb okA (gp_defs (gk_dump (li_gc q))) = true /\ okA (gp_main (gk_dump (li_gc q))) = true /\
  compile_var v L (gk_step (li_gc q)) (gk_load (li_gc q)) (gk_dump (li_gc q))
    (li_ins q) (li_sts q) (li_outs q) = Some (li_module q) /\
  find_export load_name (wm_exports (li_module q)) = Some (EFunc (li_entry q)) /\
  arena (li_globals q) (li_mem q) (li_hp q) /\
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes (li_mem q)) (li_hp q)) (wm_data (li_module q)) /\
  encode_rels (li_sts q) (split_rels (gk_states (li_gc q)) (li_state q)) (li_base q) = Some (li_image q) /\
  wc_agrees (getm (li_mem q)) (li_base q) (li_image q) /\
  N.of_nat (li_base q + List.length (li_image q)) <= li_hp q /\
  heap_base (List.length (li_sts q)) <= N.of_nat (li_base q) /\
  forallb (forallb flat_col) (li_sts q) = true.

(** genh's, compiled by [compile_carried]: the same conjunction. *)
Definition load_pre L q : Prop := load_pre_by genh false L q.

Definition load_trace q F s st rows top m3 p c : Prop :=
  invoke F (li_module q) (li_entry q) [V32 (Z.of_nat (li_base q))]
    (li_globals q) (li_mem q) = ONormal s st /\
  genc_load (li_gc q) (li_state q) = Some (map GA rows) /\
  crep (li_prog q) (map GA rows) (li_state q) /\ st = [V32 0] /\
  cinv (li_module q) (li_sts q) rows (s_globals s) (s_mem s) /\
  nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
  li_hp q <= top /\ same_below (li_hp q) (mem_bytes (li_mem q)) m3 /\
  agree_out tab_base (heap_base (List.length (li_sts q))) top m3 (mem_bytes (s_mem s)) /\
  load_arrays (li_sts q) rows m3 top p c /\ load_headers (li_sts q) (mem_bytes (s_mem s)) p c.

(** The loaded buffers start at or above the load's arena base hp0, which is
    above every static data segment: the capacities are apart from the data. *)
Lemma load_caps_apart : forall M sts rows m0 m3 mf hp0 hp p c,
  List.length rows = List.length sts ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= hp0) (wm_data M) ->
  load_copies sts rows m0 m3 hp0 hp p c -> load_headers sts mf p c ->
  caps_apart M sts mf.
Proof.
  intros M sts rows m0 m3 mf hp0 hp p c Len Data Copies Headers j tys d Ej Hin.
  destruct (nth_error rows j) as [l|] eqn:El.
  2: { apply nth_error_None in El.
       assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  destruct (Copies j tys l Ej El) as [_ [Start _]].
  destruct (load_headers_meta sts mf p c Headers j tys Ej) as [E0 _].
  pose proof (proj1 (Forall_forall _ _) Data d Hin) as Hd. cbv beta in Hd.
  unfold outs. intros x Lo Hi. left. rewrite E0. lia.
Qed.

(** This part of the load-to-step obligation is fully discharged by the
    already proved load_copies_payloads, without a new instance assumption;
    the static data below hp0 keeps the capacities apart from it. *)
Theorem load_ready_certificate : forall M sts rows g mf m0 m3 hp0 hp p c,
  cinv M sts rows g mf -> nth_error g 1 = Some (V32 (Z.of_N hp)) ->
  forallb (forallb flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= hp0) (wm_data M) ->
  same_below hp0 m0 m3 ->
  agree_out tab_base (heap_base (List.length sts)) hp m3 (mem_bytes mf) ->
  load_copies sts rows m0 m3 hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts (mem_bytes mf) p c ->
  carried_ready M sts rows g mf /\ loaded_strings sts rows m0 (mem_bytes mf) hp0 hp.
Proof.
  intros M sts rows g mf m0 m3 hp0 hp p c C Top Flat Base Le U32 Data Same Ag Copies Separate Headers.
  destruct (load_install_certificate M sts rows g mf m0 m3 hp0 hp p c
    C Top Flat Base Le U32 Same Ag Copies Separate Headers) as [Owned Strings].
  pose proof C as (hc & gc & tc & _ & _ & _ & _ & Len & _).
  split; [split; [exact Owned | split] | exact Strings].
  - exact (load_copies_payloads sts rows m0 m3 (mem_bytes mf) hp0 hp p c Base Ag Copies Headers).
  - exact (load_caps_apart M sts rows m0 m3 (mem_bytes mf) hp0 hp p c Len Data Copies Headers).
Qed.

Section LoadAssemblyB.
Variable L : prim_lib.
Hypothesis load_library_values : lib_ok_ni alloc L.
Hypothesis load_library_footprints : lib_okF_ni alloc L.
(** The compiler variant and insertion mode. *)
Variable use_ins : bool.
Variable v : bool.

(** From a list-PArr copy/freshness instance and enc_rows origin transport;
    a pl_inst equation or lib_ok/lib_okF alone does not imply this. *)
Hypothesis load_copy_provenance : forall q F s st rows top m3 p c,
  load_pre_by (genh_b use_ins) v L q -> load_trace q F s st rows top m3 p c ->
  load_copies (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c.

(** From the chronological fresh allocation intervals of the generated
    load's list-PArr calls, with their actual returned capacities. *)
Hypothesis load_buffer_separation : forall q F s st rows top m3 p c,
  load_pre_by (genh_b use_ins) v L q -> load_trace q F s st rows top m3 p c ->
  load_buffers_separate (li_sts q) p c.

Theorem load_genh_b_ready : forall q F s st, load_pre_by (genh_b use_ins) v L q ->
  invoke F (li_module q) (li_entry q) [V32 (Z.of_nat (li_base q))]
    (li_globals q) (li_mem q) = ONormal s st ->
  exists rows top, genc_load (li_gc q) (li_state q) = Some (map GA rows) /\
    crep (li_prog q) (map GA rows) (li_state q) /\ st = [V32 0] /\
    carried_ready (li_module q) (li_sts q) rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    loaded_strings (li_sts q) rows (mem_bytes (li_mem q)) (mem_bytes (s_mem s)) (li_hp q) top.
Proof.
  intros q F s st Pre Run.
  pose proof Pre as (Gen & Sorted & State & Hd & Hm & Hdd & Hmd & Comp & Export & A & Data & Enc & Agree & Bound & Base & Flat).
  (* the load and dump apply no insertion: the simulations at [L] hold for them *)
  destruct (genh_b_no_ins _ _ _ _ Gen) as (_ & _ & NL & ND).
  unfold prog_no_ins in NL, ND. apply andb_true_iff in NL as [NLd NLm]. apply andb_true_iff in ND as [NDd NDm].
  destruct (load_genh_b_boundary_sh use_ins L okN (fun e db He => sime_f_ni L db e load_library_values load_library_footprints He)
    (li_fuel q) (li_prog q) (li_gc q) (li_sts q) (li_module q)
    (li_state q) (li_base q) (li_image q) F (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st
    Gen Sorted State (forallb_okN _ Hd NLd) (okN_intro _ Hm NLm) (forallb_okN _ Hdd NDd) (okN_intro _ Hmd NDm)
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (rows & top & m3 & p & c & Load & Rep & Stack & C & Top & Le & Same & Ag & Arrays & Headers).
  assert (Trace : load_trace q F s st rows top m3 p c) by (unfold load_trace; auto 12).
  pose proof (load_copy_provenance q F s st rows top m3 p c Pre Trace) as Copies.
  pose proof (load_buffer_separation q F s st rows top m3 p c Pre Trace) as Separate.
  assert (Hb : heap_base (List.length (li_sts q)) <= li_hp q).
  { rewrite Nat2N.inj_add in Bound. lia. }
  assert (U32 : top < 2 ^ 32).
  { destruct C as (hp & g1 & tail & Globals & Arena & Bounds & Rest).
    rewrite Globals in Top. cbn in Top. injection Top as Et. apply N2Z.inj in Et. subst g1.
    destruct Arena as (gt & Eg & Size & H8 & H32 & Pg). lia. }
  assert (DataBelow : Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= li_hp q)
    (wm_data (li_module q))).
  { eapply Forall_impl; [| exact Data]. intros d [Hdo _]. exact Hdo. }
  destruct (load_ready_certificate (li_module q) (li_sts q) rows (s_globals s) (s_mem s)
    (mem_bytes (li_mem q)) m3 (li_hp q) top p c C Top Flat Hb Le U32 DataBelow Same Ag Copies Separate Headers)
    as [Ready Strings].
  exists rows, top. auto 8.
Qed.

Timeout 300 Print Assumptions load_genh_b_ready.
End LoadAssemblyB.

Definition load_genh_ready L lv lf v := load_genh_b_ready L lv lf true v.

Timeout 300 Print Assumptions compile_carried_v_load_shape.
Timeout 300 Print Assumptions compile_var_load_shape.
Timeout 300 Print Assumptions load_ready_certificate.
Timeout 300 Print Assumptions load_genh_ready.
