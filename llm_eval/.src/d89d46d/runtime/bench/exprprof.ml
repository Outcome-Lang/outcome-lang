(* Times pieces of the benchmark's row expression on the extracted evaluator. *)
open Benchlib
module C = Oc_core

let () =
  let n = 1000 in
  let ints = List.init n (fun i -> C.VInt (Zint.z_of_int (i + 1))) in
  let strs = List.init n (fun i -> title (i + 1)) in
  measure "expr" "show_int" n (fun () ->
      List.iter (function C.VInt z -> ignore (Sys.opaque_identity (C.show_int z)) | _ -> ()) ints);
  measure "expr" "escape" n (fun () -> List.iter (fun s -> ignore (Sys.opaque_identity (C.escape s))) strs);
  let e10 =
    List.fold_left (fun acc _ -> C.EBin (C.OConcat, acc, C.EConst (C.VStr "<li class=", C.TStr))) (C.EVar "t") (List.init 10 Fun.id)
  in
  let env = [ ("id", C.VInt (Zint.z_of_int 5)); ("t", C.VStr "Task 5"); ("d", C.VBool true) ] in
  measure "expr" "10 appends" n (fun () -> for _ = 1 to n do ignore (Sys.opaque_identity (C.eval env e10)) done);
  let lets = List.fold_left (fun acc i -> C.ELet (Printf.sprintf "%%a%d" i, C.EVar "t", acc)) (C.EVar "t") (List.init 6 Fun.id) in
  measure "expr" "6 lets + lookup" n (fun () -> for _ = 1 to n do ignore (Sys.opaque_identity (C.eval env lets)) done);
  let z = Zint.z_of_int 1000 in
  measure "expr" "Z compare" n (fun () -> for _ = 1 to n do ignore (Sys.opaque_identity (C.Z.compare z z)) done)
