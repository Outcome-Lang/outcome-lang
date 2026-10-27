(* Breaks one ol tick into parts, to see where the time goes.
   usage: olprof FILE N *)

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
  let prog = p.Elab.prog in
  let vint i = C.VInt (Zint.z_of_int i) in
  let state =
    List.init n (fun k ->
        let i = k + 1 in
        ("todo", [ vint i; C.VStr (title i); C.VBool (i mod 3 = 0) ]))
  in
  let state = C.add_facts state [] in
  let rid = vint 2_000_000_000 in
  let get = [ ("request", [ rid; C.VStr "GET"; C.VStr "/" ]); ("tick", [ rid ]) ] in
  let d0 = C.add_facts (get @ state) [] in
  let lang = "prof" in
  measure lang "tick(GET)" n (fun () -> ignore (Sys.opaque_identity (C.tick 100_000 prog state get)));
  measure lang "build-db(add_facts)" n (fun () -> ignore (Sys.opaque_identity (C.add_facts (get @ state) [])));
  List.iteri
    (fun i stratum ->
      List.iter
        (fun (r : C.rule) ->
          measure lang (Printf.sprintf "apply[s%d:%s%s]" i r.C.head (if r.C.ragg <> None then "/agg" else "")) n
            (fun () -> ignore (Sys.opaque_identity (C.apply_rule d0 r))))
        stratum;
      measure lang (Printf.sprintf "saturate[s%d]" i) n (fun () ->
          ignore (Sys.opaque_identity (C.saturate 100_000 stratum d0))))
    prog.C.strata;
  List.iter
    (fun (r : C.rule) ->
      measure lang ("next-apply[" ^ r.C.head ^ "]") n (fun () ->
          ignore (Sys.opaque_identity (List.concat_map (C.apply_rule d0) [ r ]))))
    prog.C.next_rules;
  List.iter
    (fun (r : C.rule) ->
      match r.C.ragg with
      | Some e ->
          measure lang "agg:eval_body" n (fun () -> ignore (Sys.opaque_identity (C.eval_body d0 r.C.body [])));
          let sols = C.eval_body d0 r.C.body [] in
          measure lang "agg:eval key+value exprs" n (fun () ->
              List.iter (fun env -> ignore (Sys.opaque_identity (C.eval_exprs env r.C.head_args, C.eval env e))) sols);
          measure lang "agg:agg_pairs" n (fun () -> ignore (Sys.opaque_identity (C.agg_pairs d0 r e)));
          let ps = C.agg_pairs d0 r e in
          measure lang "agg:apply_agg" n (fun () -> ignore (Sys.opaque_identity (C.apply_agg d0 r e)));
          ignore ps
      | None -> ())
    (List.concat prog.C.strata);
  let next_facts = List.concat_map (C.apply_rule d0) prog.C.next_rules in
  measure lang "next-dedupe(add_facts)" n (fun () -> ignore (Sys.opaque_identity (C.add_facts next_facts [])));
  let titles = List.init n (fun k -> title (k + 1)) in
  measure lang "escape(all titles)" n (fun () -> List.iter (fun t -> ignore (Sys.opaque_identity (C.escape t))) titles);
  let pairs = List.init n (fun k -> C.VPair (vint (n - k), C.VStr (title k))) in
  measure lang "canon(sort pairs)" n (fun () -> ignore (Sys.opaque_identity (C.canon pairs)))
