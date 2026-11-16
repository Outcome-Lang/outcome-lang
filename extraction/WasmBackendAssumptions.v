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
