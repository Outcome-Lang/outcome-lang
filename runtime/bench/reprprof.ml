(* The representation stage's measuring tool: a Friendzi trace (fzprof
   FZ_TRACE) replayed through the server's incremental tick
   (IvmTick.citick_ivm, as IncrState.ist_tick calls it), each event from the
   carried state the previous one left.

     reprprof FILE TRACE [REPS]

   Prints the median over REPS (default 7) replays of the total time per
   event kind and the sum over the trace. REPR_LOOP=N instead replays N
   times without timing (for perf). Unproved bench code, never used by the
   server. *)

open Olc [@@warning "-33"]
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let fuel = 1_000_000

let () =
  Gcconf.apply ();
  let file = Sys.argv.(1) and trace = Sys.argv.(2) in
  let reps = if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else 7 in
  Elab.proving := false;
  let p = Elab.compile ~file (read_file file) in
  let cp = C.cplan_of p.Elab.prog in
  let ic = open_in_bin trace in
  let l : (string * C.db * C.db) list = Marshal.from_channel ic in
  close_in ic;
  (* relation names interned, as the server's facts are (unmarshalled ones are fresh copies) *)
  let it = List.map (fun (r, vs) -> (Lexer.intern r, vs)) in
  let l = List.map (fun (k, s, i) -> (k, it s, it i)) l in
  (* each event's arguments, from one replay *)
  let ps = ref None and pm = ref None in
  let evs =
    List.map (fun (kind, s, inputs) ->
        let ps0 = match !ps with Some ps -> ps | None -> C.pst_init s in
        let po = match !ps with Some _ -> !pm | None -> None in
        (match C.citick_ivm cp po fuel ps0 inputs with
         | Some ((((ps', _), _), _), p') -> ps := Some ps'; pm := p'
         | None -> failwith "tick failed");
        (kind, ps0, po, inputs))
      l
  in
  (* the first event starts cold; leave it out *)
  let evs = Array.of_list (List.tl evs) in
  let evs = match Sys.getenv_opt "REPR_EVFROM" with Some k -> let k = int_of_string k in Array.sub evs k (Array.length evs - k) | None -> evs in
  let n = Array.length evs in
  match Sys.getenv_opt "REPR_LOOP" with
  | _ when Sys.getenv_opt "REPR_CST" <> None ->
      (* the server's step (Carried.cst_tick: ist_tick, then the views and keys), with the server's viewers and keys *)
      let s0 = (match l with (_, s, _) :: _ -> s | [] -> []) in
      let c = ref (C.cst_new fuel p.Elab.prog (Server.viewers p) (Server.state_keys p) s0) in
      let cs = List.map (fun (kind, _, inputs) ->
          let c0 = !c in
          (match C.cst_tick c0 inputs with Some (sp, _) -> c := sp.C.sp_new | None -> failwith "tick failed");
          (kind, c0, inputs)) l in
      let cs = Array.of_list (List.tl cs) in
      let n = Array.length cs in
      let tm f = let a = Array.init reps (fun _ ->
          let t0 = Unix.gettimeofday () in Array.iter f cs; Unix.gettimeofday () -. t0) in
        Array.sort compare a; a.(reps / 2) *. 1e6 /. float n in
      let a = tm (fun (_, c0, inputs) -> ignore (Sys.opaque_identity (C.cst_tick c0 inputs))) in
      let b = tm (fun (_, c0, inputs) -> ignore (Sys.opaque_identity (C.ist_tick c0.C.cs_ist inputs))) in
      Printf.printf "cst_tick %.1f us/event, of which ist_tick %.1f; %d viewers, %d keys (%d known to hold at the start)\n"
        a b (List.length (Server.viewers p)) (List.length (Server.state_keys p))
        (match cs with [||] -> 0 | _ -> let (_, c0, _) = cs.(0) in List.length c0.C.cs_kok)
  | _ when Sys.getenv_opt "REPR_IST" <> None ->
      (* the server's own entry point: IncrState.ist_tick, each event from the ist the previous one left *)
      let s0 = (match l with (_, s, _) :: _ -> s | [] -> []) in
      let ist = ref (C.ist_new fuel p.Elab.prog s0) in
      let ists = List.map (fun (kind, _, inputs) ->
          let i0 = !ist in
          (match C.ist_tick i0 inputs with Some (((i', _), _), _) -> ist := i' | None -> failwith "tick failed");
          (kind, i0, inputs)) l in
      let ists = Array.of_list (List.tl ists) in
      let from = match Sys.getenv_opt "REPR_FROM" with Some k -> int_of_string k | None -> 0 in
      let ists = Array.sub ists (min from (Array.length ists)) (Array.length ists - min from (Array.length ists)) in
      let n = Array.length ists in
      let loops = match Sys.getenv_opt "REPR_IST_LOOP" with Some k -> int_of_string k | None -> 0 in
      if Sys.getenv_opt "REPR_IST_EACH" <> None then
        (* each event's time (median of REPS), in order *)
        Array.iteri (fun k (kind, i0, inputs) ->
            let a = Array.init reps (fun _ ->
                let t0 = Unix.gettimeofday () in ignore (Sys.opaque_identity (C.ist_tick i0 inputs)); Unix.gettimeofday () -. t0) in
            Array.sort compare a;
            let c = match i0.C.ist_c with C.CNone0 -> "none" | C.COld _ -> "old" | C.CId (_, _, _, None, _) -> "id" | C.CId _ -> "id+P" | C.CIx _ -> "ix" in
            Printf.printf "event %d %s %.1f %s\n" k kind (a.(reps / 2) *. 1e6) c)
          ists
      else if loops > 0 then
        for _ = 1 to loops do Array.iter (fun (_, i0, inputs) -> ignore (Sys.opaque_identity (C.ist_tick i0 inputs))) ists done
      else begin
        let tots = Array.init reps (fun _ ->
            let t0 = Unix.gettimeofday () in
            Array.iter (fun (_, i0, inputs) -> ignore (Sys.opaque_identity (C.ist_tick i0 inputs))) ists;
            Unix.gettimeofday () -. t0) in
        Array.sort compare tots;
        Printf.printf "ist_tick   n=%4d  per event %.1f us\n" n (tots.(reps / 2) *. 1e6 /. float n)
      end
  | _ when Sys.getenv_opt "REPR_DIRTY" <> None ->
      (* the dirty tests alone, each event's initial dirty set, over all strata: by name vs by position *)
      let sps = cp.C.cp_strata in
      let ds = Array.to_list (Array.map (fun (_, (ps : C.pstate), _, inputs) ->
                   C.rs_of (C.fact_rels inputs @ Option.value ~default:[] ps.C.ps_dirty)) evs) in
      let by_name () = List.iter (fun d -> List.iter (fun ((sp : C.splan), _) -> ignore (Sys.opaque_identity (C.dirty_in (Some d) sp.C.sp_reads))) sps) ds in
      let by_pos () =
        List.iter (fun d ->
            let s = C.ds_of cp.C.cp_rd d in
            List.iteri (fun i _ -> ignore (Sys.opaque_identity (C.NatSet.mem i s))) sps) ds in
      let tm f = let a = Array.init reps (fun _ -> let t0 = Unix.gettimeofday () in for _ = 1 to 20 do f () done; Unix.gettimeofday () -. t0) in
        Array.sort compare a; a.(reps / 2) /. 20. *. 1e6 /. float n in
      Printf.printf "dirty tests over %d strata: by name %.2f us/event, by position %.2f us/event\n" (List.length sps) (tm by_name) (tm by_pos)
  | _ when Sys.getenv_opt "REPR_PARTS" <> None ->
      (* the pieces of citick_go_ivm (an untrusted copy), summed over the trace, median of REPS *)
      let pl = cp.C.cp_ip in
      let names = [| "itick_ok"; "rm_add inputs"; "strata"; "  of which dirty strata"; "  of which change tests"; "rm_index nix"; "next_step_q"; "norms+pst" |] in
      let acc = Array.make_matrix reps (Array.length names) 0. in
      let per_st : (string, float) Hashtbl.t = Hashtbl.create 64 in
      let t f = let t0 = Unix.gettimeofday () in let x = f () in (x, Unix.gettimeofday () -. t0) in
      for r = 0 to reps - 1 do
        let a = acc.(r) in
        Array.iter (fun (_, (ps : C.pstate), po, inputs) ->
            let ok, dt = t (fun () -> C.itick_ok pl ps inputs) in
            a.(0) <- a.(0) +. dt;
            if ok then begin
              let irs = C.fact_rels inputs in
              let junk = C.junk_of pl ps in
              let m, dt = t (fun () -> C.rm_add inputs ps.C.ps_map) in
              a.(1) <- a.(1) +. dt;
              let dirty = Option.map (fun ch -> C.rs_of (irs @ ch)) ps.C.ps_dirty in
              let mf, dt =
                t (fun () ->
                    match (po, dirty) with
                    | Some p, Some d ->
                        (* run_strata_ivm, with its two parts timed *)
                        let rec go sps d m =
                          match sps with
                          | [] -> m
                          | ((sp : C.splan), prs) :: sps' ->
                              if C.dirty_in (Some d) sp.C.sp_reads then begin
                                let m1, dt = t (fun () -> Option.get (C.stratum_ivm fuel sp prs p d m (C.dl1 p m))) in
                                a.(3) <- a.(3) +. dt;
                                (if r = 0 then begin let key = String.concat "," sp.C.sp_heads in
                                   Hashtbl.replace per_st key (dt +. (try Hashtbl.find per_st key with Not_found -> 0.)) end);
                                let ch, dt = t (fun () -> List.filter (fun r -> not (C.facts_eqb (C.rfacts m r) (C.rfacts m1 r))) sp.C.sp_heads) in
                                a.(4) <- a.(4) +. dt;
                                go sps' (C.rs_add_all ch d) m1
                              end
                              else go sps' d m
                        in
                        go cp.C.cp_strata d m
                    | _ -> Option.get (C.run_strata_cp fuel cp.C.cp_strata dirty m))
              in
              a.(2) <- a.(2) +. dt;
              let m1, dt = t (fun () -> C.rm_index pl.C.ip_nix mf) in
              a.(5) <- a.(5) +. dt;
              let res, dt = t (fun () -> C.next_step_qc (C.nskip po ps mf) m1 cp.C.cp_next m1) in
              a.(6) <- a.(6) +. dt;
              let (((m2, ad), rm), ch) = res in
              let _, dt =
                t (fun () ->
                    ( C.rm_clear (junk @ irs) m2, Some (junk @ ch @ irs), C.norm ad,
                      C.norm (List.concat_map (C.rfacts ps.C.ps_map) junk @ rm),
                      C.norm (List.concat_map (C.rfacts mf) pl.C.ip_outs) ))
              in
              a.(7) <- a.(7) +. dt
            end)
          evs
      done;
      Array.iteri (fun i nm ->
          let col = Array.init reps (fun r -> acc.(r).(i)) in
          Array.sort compare col;
          Printf.printf "%-26s %.1f us/event\n" nm (col.(reps / 2) *. 1e6 /. float n))
        names;
      let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v acc -> (k, v) :: acc) per_st []) in
      List.iteri (fun i (k, v) -> if i < 12 then Printf.printf "  stratum %-50s %.1f us/event\n" k (v *. 1e6 /. float n)) l
  | Some k ->
      for _ = 1 to int_of_string k do
        Array.iter (fun (_, ps0, po, inputs) -> ignore (Sys.opaque_identity (C.citick_ivm cp po fuel ps0 inputs))) evs
      done
  | None ->
      let kinds = List.sort_uniq compare (Array.to_list (Array.map (fun (k, _, _, _) -> k) evs)) in
      let samples = Hashtbl.create 8 in
      let words = ref 0. in
      for r = 1 to reps do
        let per = Hashtbl.create 8 in
        let w0 = Gc.minor_words () in
        Array.iter (fun (kind, ps0, po, inputs) ->
            let t0 = Unix.gettimeofday () in
            ignore (Sys.opaque_identity (C.citick_ivm cp po fuel ps0 inputs));
            let dt = Unix.gettimeofday () -. t0 in
            Hashtbl.replace per kind (dt +. try Hashtbl.find per kind with Not_found -> 0.))
          evs;
        if r = 1 then words := Gc.minor_words () -. w0;
        Hashtbl.iter (fun k v -> Hashtbl.replace samples k (v :: try Hashtbl.find samples k with Not_found -> [])) per
      done;
      let med l = let a = Array.of_list l in Array.sort compare a; a.(Array.length a / 2) in
      let count k = Array.fold_left (fun c (k', _, _, _) -> if k = k' then c + 1 else c) 0 evs in
      List.iter (fun k ->
          let c = count k in
          Printf.printf "%-10s n=%4d  per event %.1f us\n" k c (med (Hashtbl.find samples k) *. 1e6 /. float c))
        kinds;
      let tots = List.init reps (fun i -> List.fold_left (fun a k -> a +. List.nth (Hashtbl.find samples k) i) 0. kinds) in
      Printf.printf "all        n=%4d  per event %.1f us, %.0f words/event\n" n (med tots *. 1e6 /. float n) (!words /. float n)
