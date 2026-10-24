(* Where reach-200's time goes: per-stratum saturation time and recursive round count. *)
open Benchlib
module C = Oc_core

let () =
  let read f = let ic = open_in_bin f in let s = really_input_string ic (in_channel_length ic) in close_in ic; s in
  let p = Elab.compile (read "bench/suite/reach.ol") in
  let vint i = C.VInt (Zint.z_of_int i) and vstr s = C.VStr s in
  let n = 200 and rid = vint 2_000_000_000 in
  let edges = List.concat (List.init n (fun k -> let i = k + 1 in
    (if i < n then [ ("edge", [ vint i; vint (i + 1) ]) ] else []) @ [ ("edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ])) in
  let inputs = [ ("request", [ rid; vstr "GET"; vstr "/reach/1" ]); ("segment", [ rid; vint 0; vstr "reach" ]);
                 ("segment", [ rid; vint 1; vstr "1" ]) ] in
  let d = ref (C.add_facts inputs (C.add_facts edges [])) in
  List.iteri (fun i s ->
      let rounds = let rec go f = match C.saturate f s !d with Some _ -> f | None -> go (f + 1) in go 1 in
      measure "reach" (Printf.sprintf "stratum %d (%d rules, %d rounds)" i (List.length s) rounds) 0
        (fun () -> ignore (Sys.opaque_identity (C.saturate 100000 s !d)));
      if List.length s = 2 then begin
        (* replay the semi-naive rounds, timing each and its pieces *)
        let rels = C.stratum_ix_rels s in
        let ix = C.build_index (List.filter (fun f -> C.mem (fst f) rels) !d) in
        let frz = List.filter (fun f -> C.frozen_rel s (fst f)) !d in
        let r2 = List.nth s 1 in
        let rec go k delta dd =
          let t0 = Unix.gettimeofday () in
          let (d', ch), nd = C.apply_all_sn rels ix s frz delta dd in
          let t1 = Unix.gettimeofday () in
          (match delta with
           | Some dl ->
               let src = dl @ frz in
               let t2 = Unix.gettimeofday () in
               let sl = C.sols_c rels ix src r2 in
               let t3 = Unix.gettimeofday () in
               let out = C.fast_out rels ix src r2 in
               let t4 = Unix.gettimeofday () in
               let no = C.norm out in
               let t5 = Unix.gettimeofday () in
               let _ = C.merge0 no dd in
               let t6 = Unix.gettimeofday () in
               let _ = C.fresh no dd in
               let t7 = Unix.gettimeofday () in
               Printf.printf "round %2d: total=%.1fus |delta|=%d |sols|=%d |out|=%d new=%d  append=%.1f sols=%.1f fast_out=%.1f norm=%.1f merge=%.1f fresh=%.1f
%!"
                 k ((t1 -. t0) *. 1e6) (List.length dl) (List.length sl) (List.length out) (List.length nd)
                 ((t2 -. t1) *. 1e6) ((t3 -. t2) *. 1e6) ((t4 -. t3) *. 1e6) ((t5 -. t4) *. 1e6) ((t6 -. t5) *. 1e6) ((t7 -. t6) *. 1e6)
           | None -> Printf.printf "round %2d: total=%.1fus (first) new=%d
%!" k ((t1 -. t0) *. 1e6) (List.length nd));
          if ch then go (k + 1) (Some nd) d'
        in
        for _ = 1 to 200 do ignore (Sys.opaque_identity (C.saturate 100000 s !d)) done;
        go 1 None !d
      end;
      List.iter (fun r -> measure "reach" ("  apply " ^ r.C.head) 0 (fun () -> ignore (Sys.opaque_identity (C.apply_rule !d r)))) s;
      (match C.saturate 100000 s !d with Some d' -> d := d' | None -> ());
      if List.length s = 2 then begin
        (* one more full round on the final database, piece by piece *)
        let rels = C.stratum_ix_rels s in
        let ix = C.build_index (List.filter (fun f -> C.mem (fst f) rels) !d) in
        let r2 = List.nth s 1 in
        measure "reach" "  final-round: sols_c rule2" 0 (fun () -> ignore (Sys.opaque_identity (C.sols_c rels ix !d r2)));
        let out = C.fast_out rels ix !d r2 in
        measure "reach" "  final-round: fast_out rule2" 0 (fun () -> ignore (Sys.opaque_identity (C.fast_out rels ix !d r2)));
        measure "reach" "  final-round: norm out" 0 (fun () -> ignore (Sys.opaque_identity (C.norm out)));
        let nout = C.norm out in
        measure "reach" "  final-round: merge into d" 0 (fun () -> ignore (Sys.opaque_identity (C.merge0 nout !d)));
        Printf.printf "reach: |d|=%d |out rule2|=%d
%!" (List.length !d) (List.length out)
      end)
    p.Elab.prog.C.strata
