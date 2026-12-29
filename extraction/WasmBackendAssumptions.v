(** Reproducible audit of the carried Wasm backend's end-to-end theorems
    (theories/GirWasmEndToEnd.v). Kept in the normal build so that their
    assumptions are visible: each command should print "Closed under the
    global context". The statements are printed too, so that a hypothesis
    added to one of them shows in the build log. *)
From OC Require Import GirWasmCarriedHost GirWasmEndToEnd GirWasmExport.

Check wasm_fresh.
Check wasm_load_sound.
Check wasm_step_sound.
Check wasm_run_sound.
Check wasm_step_gst.
Print Assumptions carried_ready_host.
Print Assumptions wasm_fresh.
Print Assumptions wasm_load_sound.
Print Assumptions wasm_step_sound.
Print Assumptions wasm_run_sound.
Print Assumptions wasm_step_gst.
(* the export the host adds to the module changes no invocation *)
Check invoke_add_export.
Print Assumptions invoke_add_export.
Print Assumptions instantiate_add_export.
Print Assumptions find_export_add.
(* The insertion library (theories/GirWasmEndToEndIns.v, #147): the same
   theorems for [wasm_compile_ins], each with the one premise left open,
   [suffix_save_obligation proved_lib_ins] (the step's suffix with carried
   tables inserted into in place); "Closed" here means nothing else. *)
From OC Require Import GirWasmCarriedInsStep GirWasmEndToEndIns.
Check wasm_step_sound_ins.
Print Assumptions proved_lib_ins_ok.
Print Assumptions proved_lib_ins_okF.
Print Assumptions ins_pinsrows_frame.
Print Assumptions ins_pinsrows_frameF.
Print Assumptions load_genh_ready_ins.
Print Assumptions wasm_fresh_ins.
Print Assumptions wasm_load_sound_ins.
Print Assumptions wasm_step_sound_ins.
Print Assumptions wasm_run_sound_ins.
Print Assumptions wasm_step_gst_ins.

(** Equality indexes on the skipping code (#117, [GirIndex]): the program
    rewrite keeps [tick] ([tick_ix_prog]), and [genwx]'s code refines
    [tick] on the inputs without index facts. Closed. (The non-fused skipping
    Wasm module [genwo] is covered end-to-end below via [GirWasmHostGlue].) *)
From OC Require Import GirIndex.
Print Assumptions tick_ix_prog.
Print Assumptions genwx_load_spec.
Print Assumptions genwx_tick_spec.

(** Static body order on the skipping code ([GirOrder]): every rule body
    in [NextOrder.sord_rule]'s order keeps [tick] ([tick_ord_prog]), and
    [genwo] ([genwx] on the reordered program, the server's [KW]) refines
    [tick] on the inputs without index facts. Closed. *)
From OC Require Import GirOrder GirServer.
Print Assumptions tick_ord_prog.
Print Assumptions genwo_load_spec.
Print Assumptions genwo_tick_spec.
Print Assumptions GirServer.gst_tick_spec.
(** The in-module reclaim (theories/GirWasmReclaim*.v): the function
    [add_reclaim] appends keeps the carried tables ([add_reclaim_sound],
    for any module [add_reclaim] accepts), the appended function changes
    no other invocation ([invoke_add_func]), and the end-to-end theorems
    hold for the proved profile's module with it, a run of ticks with
    reclaims between them included ([wasm_run_sound_r]). *)
From OC Require Import GirWasmReclaimFuncs GirWasmReclaimSound GirWasmEndToEndReclaim.
Check add_reclaim_sound.
Check wasm_reclaim_sound.
Check wasm_run_sound_r.
Print Assumptions invoke_add_func.
Print Assumptions add_reclaim_sound.
Print Assumptions wasm_load_sound_r.
Print Assumptions wasm_step_sound_r.
Print Assumptions wasm_reclaim_sound.
Print Assumptions wasm_run_sound_r.

(** Immutable byte tables and the source template for bounded iteration. *)
From OC Require ByteTable BoundedIter WasmByte WasmLib WasmLibStFoot.
Print Assumptions ByteTable.pack_bytes_lookup.
Print Assumptions ByteTable.pack_bytes_size.
Print Assumptions BoundedIter.iter_template_eval.
Print Assumptions BoundedIter.iter_steps_bounded.
From OC Require StackFrame.
Print Assumptions StackFrame.counter_index_eval.
Print Assumptions StackFrame.frame_get_eval.
Print Assumptions StackFrame.frame_put_eval.
Print Assumptions StackFrame.written_env_lookup.
Print Assumptions StackFrame.frame_for_order.
Print Assumptions StackFrame.history_push.
Print Assumptions StackFrame.history_frame_eval.
Print Assumptions StackFrame.split_frame_eval.
From OC Require WasmLocalFrame.
Print Assumptions WasmLocalFrame.local_code_preserves.
Print Assumptions WasmByte.byte_at_spec.
Print Assumptions WasmByte.byte_at_call.
Print Assumptions WasmLib.byte_at_inst.
Print Assumptions WasmLibStFoot.proved_lib_st_okF.

(** Whole-tick Wasm, non-fused skip-path end-to-end, and host glue theorems.
    Note: [_wfo] (opt-in OL_WASM_FUSE=1) still takes the explicit premise
    [step_prefix_tables_wf], whereas non-fused [_wo] is completely unconditional. *)
From OC Require GirWasmTickGen GirWasmEndToEndW GirWasmHostGlue.
Print Assumptions GirWasmTickGen.compile_tick_tick_okA.
Print Assumptions GirWasmEndToEndW.wasm_step_sound_w.
Print Assumptions GirWasmHostGlue.glue_load_run_sound_wo.
Print Assumptions GirWasmHostGlue.glue_life_sound_wo.
Print Assumptions GirWasmHostGlue.glue_load_run_sound_wfo.
Print Assumptions GirWasmHostGlue.glue_life_sound_wfo.

(** Costed WasmSub execution, OOM-free allocator bounds, and static Wasm
    linear-memory / instruction budgets under route specialization. *)
From OC Require WasmCost GirWasmBound.
Print Assumptions WasmCost.exec_c_agrees.
Print Assumptions WasmCost.straight_seq_c_bound.
Print Assumptions WasmCost.alloc_c_no_oom.
Print Assumptions GirWasmBound.wbound_alloc.
Print Assumptions GirWasmBound.wbound_alloc_call.
Print Assumptions GirWasmBound.wbound_memfill.
Print Assumptions GirWasmBound.wbound_block.
Print Assumptions GirWasmBound.wbound_if.
Print Assumptions GirWasmBound.wbound_clear.
Print Assumptions GirWasmBound.wbound_loop_rank.
Print Assumptions GirWasmBound.wasm_pages_cover_peak.
Print Assumptions GirWasmBound.wasm_budget_pages_le.
Print Assumptions GirWasmBound.state_wasm_bytes_sound.
Print Assumptions GirWasmBound.input_wasm_bytes_sound.
Print Assumptions GirWasmBound.derived_wasm_bytes_sound.
Print Assumptions GirWasmBound.routed_wasm_mem_sound.
Print Assumptions GirWasmBound.routed_wasm_full_footprint_sound.
