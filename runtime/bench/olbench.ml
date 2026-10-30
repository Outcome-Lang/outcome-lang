(* Times one tick of a compiled .ol program on the verified core (no HTTP).
   usage: olbench FILE N *)

open Benchlib
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let () =
  let file = Sys.argv.(1) and n = int_of_string Sys.argv.(2) in
  let p = Elab.compile (read_file file) in
  let vint i = C.VInt (Zint.z_of_int i) in
  let state =
    List.init n (fun k ->
        let i = k + 1 in
        ("todo", [ vint i; C.VStr (title i); C.VBool (i mod 3 = 0) ]))
  in
  let state = C.add_facts state [] in
  let rid = vint 2_000_000_000 in
  let get = [ ("request", [ rid; C.VStr "GET"; C.VStr "/" ]); ("tick", [ rid ]) ] in
  let post =
    [ ("request", [ rid; C.VStr "POST"; C.VStr "/add" ]); ("form", [ rid; C.VStr "title"; C.VStr "New item" ]); ("tick", [ rid ]) ]
  in
  let fuel = 100_000 in
  (match C.tick fuel p.Elab.prog state get with
   | Some (_, out) ->
       List.iter
         (function
           | "response", [ _; _; _; C.VStr body ] ->
               Printf.printf "ol hash N=%d bytes=%d fnv=%016Lx\n%!" n (String.length body) (fnv body)
           | _ -> ())
         out
   | None -> print_endline "ol: tick ran out of fuel");
  measure "ol" "GET" n (fun () -> ignore (Sys.opaque_identity (C.tick fuel p.Elab.prog state get)));
  measure "ol" "POST" n (fun () -> ignore (Sys.opaque_identity (C.tick fuel p.Elab.prog state post)))
