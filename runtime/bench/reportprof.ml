(* Where report-300x1500's time goes, per stratum and rule. *)
open Benchlib
module C = Oc_core

let () =
  let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s in
  let p = Elab.compile (read "bench/suite/report.ol") in
  let vint i = C.VInt (Zint.z_of_int i) and vstr s = C.VStr s in
  let c = 300 and m = 1500 and rid = vint 2_000_000_000 in
  let customers = List.init c (fun k -> ("customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
  let orders = List.init m (fun k -> let o = k + 1 in ("order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ])) in
  let d = ref (C.add_facts [ ("request", [ rid; vstr "GET"; vstr "/report" ]); ("tick", [ rid ]) ] (C.add_facts (customers @ orders) [])) in
  List.iteri (fun i s ->
      measure "report" (Printf.sprintf "stratum %d (%d rules)" i (List.length s)) 0
        (fun () -> ignore (Sys.opaque_identity (C.saturate 100000 s !d)));
      List.iter (fun r ->
          measure "report" ("  apply " ^ r.C.head) 0 (fun () -> ignore (Sys.opaque_identity (C.apply_rule !d r)));
          match r.C.ragg with
          | Some e ->
              measure "report" ("    agg_pairs " ^ r.C.head) 0 (fun () -> ignore (Sys.opaque_identity (C.agg_pairs !d r e)));
              let ps = C.agg_pairs !d r e in
              measure "report" ("    apply_agg_ps " ^ r.C.head) 0 (fun () -> ignore (Sys.opaque_identity (C.apply_agg_ps r.C.head ps)))
          | None -> ()) s;
      match C.saturate 100000 s !d with Some d' -> d := d' | None -> ())
    p.Elab.prog.C.strata
