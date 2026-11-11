(* Measurement only: phase-labelled copies of the CId tick, istratum, irun
   and saturate_x. Normal appbench uses the extracted ist_tick directly.
   Appbench's differential preflight also checks this instrumented path.
   Secondary-enabled evaluators time the actual ist_tick as a whole; phase
   breakdowns below apply only when its secondary budget is zero. *)
module C = Oc_core
let enabled = Sys.getenv_opt "APPBENCH_PROFILE_INCR" = Some "1"
(* Diagnostic prototype only: preserve the per-relation indexes already held
   by the carried map instead of flattening and rebuilding them for recursion.
   Any changed relation still gets a fresh entry through the core's iadd/next
   step. This is not wired into the production evaluator or claimed proved. *)
let reuse_indexes = Sys.getenv_opt "APPBENCH_REUSE_RECURSIVE_INDEX" = Some "1"
let phases = Hashtbl.create 32
let ticks = ref 0
let reset () = Hashtbl.clear phases; ticks := 0
let time name f =
  let bytes = Gc.allocated_bytes () and start = Unix.gettimeofday () in
  let result = f () in
  let elapsed = Unix.gettimeofday () -. start in
  let allocated = Gc.allocated_bytes () -. bytes in
  let n,t,b = Option.value ~default:(0,0.,0.) (Hashtbl.find_opt phases name) in
  Hashtbl.replace phases name (n+1,t+.elapsed,b+.allocated);
  result
let report () = if enabled then begin
  Printf.printf "INCR_PROFILE ticks=%d reuse_recursive_index=%b (nested phases overlap; instrumentation adds overhead)\n" !ticks reuse_indexes;
  Hashtbl.to_seq phases |> List.of_seq |> List.sort (fun (a,_) (b,_) -> compare a b)
  |> List.iter (fun (name,(n,t,b)) -> Printf.printf
    "INCR_PHASE %s calls=%d us_per_tick=%.3f allocated_bytes_per_tick=%.0f\n"
    name n (t *. 1e6 /. float (max 1 !ticks)) (b /. float (max 1 !ticks)));
  flush stdout
end

let saturate label fuel rs d index cache =
  let rels = C.stratum_ix_rels rs in
  let ix,cache = time (label^"/build-index-memo") (fun () -> match index with
    | Some ix -> ix,cache | None -> C.build_index_memo rels (C.stratum_rd_rels rs) d cache) in
  let result = if C.reads_own rs then
    if time (label^"/sorted-check") (fun () -> C.sorted_b d) then
      let srs,frz,own = time (label^"/partition") (fun () ->
        List.map (C.scompile rs rels ix.C.ix_srels) rs,
        C.filter_rel (C.frozen_rel rs) (fun _ -> true) d,
        C.filter_rel (fun x -> not (C.frozen_rel rs x)) (fun _ -> true) d) in
      time (label^"/rounds") (fun () -> C.sat_split_x fuel ix srs frz None own)
    else C.saturate_ref fuel rs d
  else C.sat_loop fuel rels ix rs [] None d in
  result,cache

let stratum label fuel isp t m cache =
  let sp = isp.C.is_sp in
  if sp.C.sp_own then
    let d = time (label^"/assemble-db") (fun () -> C.norm (List.concat_map (C.iget m) isp.C.is_all)) in
    let index,t,m = if reuse_indexes then time (label^"/reuse-index") (fun () ->
      let rels = C.stratum_ix_rels sp.C.sp_rules and reads = C.stratum_rd_rels sp.C.sp_rules in
      let selected = List.fold_left (fun acc r -> match C.ifind t m r with
        | None -> acc | Some e -> C.RMap.add (C.VStr r) e acc) C.RMap.empty reads in
      let ix = {C.ix_map=C.rm_index rels selected; C.ix_srels=reads} in
      let t,m = C.iconv t m ix.C.ix_map in
      Some ix,t,m) else None,t,m in
    let result,cache = saturate label fuel sp.C.sp_rules d index cache in
    (match result with
    | None -> None
    | Some ds -> Some (time (label^"/store") (fun () ->
        C.iadd (C.filter_rel (fun x -> C.mem0 x sp.C.sp_heads) (fun _ -> true) ds) (t,m)))),cache
  else if fuel=0 then None,cache else
    let m1 = time (label^"/index") (fun () -> C.iindex_cols isp.C.is_cix (C.iindex isp.C.is_ix m)) in
    let facts = time (label^"/rules") (fun () -> List.concat_map (C.plan_out_i t m1) isp.C.is_iprs) in
    Some (time (label^"/store") (fun () -> C.iadd facts (t,m1))),cache

let rec run fuel index plans dirty t m cache = match plans with
  | [] -> Some (t,m),cache
  | isp::rest ->
      if C.NatSet.mem index dirty then
        let label = Printf.sprintf "stratum-%d[%s]" index (String.concat "," isp.C.is_sp.C.sp_heads) in
        let result,cache = time label (fun () -> stratum label fuel isp t (C.iclear isp.C.is_heads m) cache) in
        match result with
        | None -> None,cache
        | Some (t1,m1) ->
            let dirty' = time "propagate-dirty" (fun () ->
              let changed = List.filter (fun (h,_) -> not (C.facts_eqb (C.iget m h) (C.iget m1 h))) isp.C.is_hrd in
              List.fold_left (fun ds (_,readers) -> C.ds_addl readers ds) dirty changed) in
            run fuel (index+1) rest dirty' t1 m1 cache
      else run fuel (index+1) rest dirty t m cache

let step i inputs = if i.C.ist_sbudget > 0 then begin
  incr ticks; time "tick" (fun () -> C.ist_tick i inputs)
end else match i.C.ist_c with
  | C.CId (t,m,chd,po,cache) when not C.ivm_enabled && i.C.ist_icp.C.ic_ok &&
      C.db_okb (C.ist_prog i).C.decls inputs && C.itick_ok_ci i.C.ist_cplan inputs ->
      incr ticks;
      time "tick" (fun () ->
        let ic = i.C.ist_icp in
        let irs = C.fact_rels inputs in
        let t1,m1 = time "input-add" (fun () -> C.iadd inputs (t,m)) in
        let dirty = C.ds_of ic.C.ic_cp.C.cp_rd (C.rs_of (irs @ chd)) in
        let result,cache = run i.C.ist_fuel 0 ic.C.ic_isps dirty t1 m1 cache in
        match result with
        | None -> None
        | Some (t2,mf) ->
            let mi = time "next-index" (fun () -> C.iindex ic.C.ic_nix mf) in
            let q = match po with Some p -> C.skip_qi t2 p chd mf | None -> fun _ -> false in
            let (((t3,m2),adds),dels),changed = List.fold_left (fun acc cn ->
              let mode = match cn.C.icn_cn.C.cn_np.C.np_mode with C.KAll -> "all" | C.KAnti _ -> "anti" | C.KScan -> "scan" in
              let label = "next[" ^ cn.C.icn_cn.C.cn_np.C.np_rel ^ "]/" ^ mode in
              time label (fun () -> if q cn then acc else C.next_one_i mi acc cn)) ((((t2,mi),[]),[]),[]) ic.C.ic_icns in
            let t4,m3 = time "input-clear" (fun () -> C.iclear_n t3 irs m2) in
            let adds,dels,outs = time "normalize-results" (fun () ->
              C.norm adds,C.norm dels,C.norm (List.concat_map (C.iget mf) ic.C.ic_outs)) in
            let m3 = time "repair-state-indexes" (fun () ->
              C.repair_maps (C.scan_rows i.C.ist_cplan) (C.ist_plan i).C.ip_nh t m adds dels t4 m3) in
            let store = C.state_view i.C.ist_store (C.snapshot_rows (C.ist_plan i).C.ip_nh t4 m3) adds dels in
            Some ((({i with C.ist_store=store;
              C.ist_c=C.CId(t4,m3,changed@irs,Option.map (fun _ -> mf) po,cache)},adds),dels),outs))
  | _ -> C.ist_tick i inputs
