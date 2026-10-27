(* Where a POST tick's time goes at N=1000 (bench/app.ol). *)
open Benchlib
module C = Oc_core

let () =
  let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s in
  let p = Elab.compile (read "bench/app.ol") in
  let prog = p.Elab.prog in
  let vint i = C.VInt (Zint.z_of_int i) in
  let n = 1000 in
  let st = C.add_facts (List.init n (fun k -> let i = k + 1 in ("todo", [ vint i; C.VStr (title i); C.VBool (i mod 3 = 0) ]))) [] in
  let rid = vint 2_000_000_000 in
  let inp = [ ("request", [ rid; C.VStr "POST"; C.VStr "/add" ]); ("form", [ rid; C.VStr "title"; C.VStr "New item" ]); ("tick", [ rid ]) ] in
  measure "post" "tick" n (fun () -> ignore (Sys.opaque_identity (C.tick 100000 prog st inp)));
  measure "post" "add inputs to state" n (fun () -> ignore (Sys.opaque_identity (C.add_facts inp st)));
  let d0 = C.add_facts inp st in
  List.iteri (fun i s -> measure "post" (Printf.sprintf "saturate stratum %d (%d rules)" i (List.length s)) n
    (fun () -> ignore (Sys.opaque_identity (C.saturate 100000 s d0)))) prog.C.strata;
  let d = match C.run_strata 100000 prog.C.strata d0 with Some d -> d | None -> d0 in
  measure "post" "run_strata" n (fun () -> ignore (Sys.opaque_identity (C.run_strata 100000 prog.C.strata d0)));
  measure "post" "outputs filter" n (fun () -> ignore (Sys.opaque_identity (List.filter (C.has_role prog.C.decls C.Output) d)));
  measure "post" "next state" n (fun () -> ignore (Sys.opaque_identity (C.apply_all d prog.C.next_rules [])));
  List.iter (fun r -> measure "post" ("  rule_out " ^ r.C.head) n (fun () -> ignore (Sys.opaque_identity (C.rule_out d r)))) prog.C.next_rules
