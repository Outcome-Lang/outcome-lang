(* Cost of the per-tick join index and of sortedness checks on suite-sized data. *)
open Benchlib
module C = Oc_core

let () =
  let vint i = C.VInt (Zint.z_of_int i) in
  let customers = C.add_facts (List.init 300 (fun k -> ("customer", [ vint (k + 1); C.VStr ("cust" ^ string_of_int (k + 1)) ]))) [] in
  let orders = C.add_facts (List.init 1500 (fun k -> let o = k + 1 in ("order", [ vint o; vint ((o * 13 mod 300) + 1); vint ((o * 37 mod 100) + 1) ]))) [] in
  let edges = C.add_facts (List.init 400 (fun k -> ("edge", [ vint (k / 2 + 1); vint (k + 1) ]))) [] in
  measure "ix" "build_index customers(300)" 0 (fun () -> ignore (Sys.opaque_identity (C.build_index ["customer"] ["customer"] customers)));
  measure "ix" "build_index edges(400)" 0 (fun () -> ignore (Sys.opaque_identity (C.build_index ["edge"] ["edge"] edges)));
  measure "ix" "sorted_b orders(1500)" 0 (fun () -> ignore (Sys.opaque_identity (C.sorted_b orders)));
  measure "ix" "norm orders(1500, sorted)" 0 (fun () -> ignore (Sys.opaque_identity (C.norm orders)));
  measure "ix" "filter_rel orders(1500)" 0 (fun () -> ignore (Sys.opaque_identity (C.filter_rel (fun _ -> true) (fun _ -> true) orders)))
