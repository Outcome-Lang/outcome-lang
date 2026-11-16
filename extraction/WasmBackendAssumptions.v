(** Reproducible audit of the carried Wasm backend's end-to-end theorems
    (theories/GirWasmEndToEnd.v). Kept in the normal build so that their
    assumptions are visible: each command should print "Closed under the
    global context". The statements are printed too, so that a hypothesis
    added to one of them shows in the build log. *)
From OC Require Import GirWasmCarriedHost GirWasmEndToEnd.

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
