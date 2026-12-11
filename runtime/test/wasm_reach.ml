(* Differential checks of the experimental closure primitive and its
   bounded memo, plus real generated ticks through load/reset/reclaim. *)
module C = Oc_core
let z = Big_int_Z.big_int_of_int
let vi n = C.VInt (z n)
let get = function Ok x -> x | Error e -> failwith e
let some why = function Some x -> x | None -> failwith why
let norm = List.sort_uniq compare
let gv rows = C.GA0 (List.map (fun (k,n) -> C.GT1 [C.GI (z k); C.GI (z n)]) rows)
let i32 n = C.IConst (C.I32, z n)
let load n = C.ILoad (C.I32, None, z n)
let store n = C.IStore (C.I32, None, z n)
let encode m = some "encode" (C.encode0 m) |> Girwasm.string_of_chars
let rows_bytes rows =
  let b = Bytes.create (16 * List.length rows) in
  List.iteri (fun i (k,n) -> Bytes.set_int64_le b (16*i) (Int64.of_int k);
                           Bytes.set_int64_le b (16*i+8) (Int64.of_int n)) rows;
  Bytes.to_string b

let primitive v2 cached eref =
  let f = if v2 then C.f_closure2 eref else C.f_closure eref in
  let f = if cached then Girwasm.Reachcache.wrap eref f else f in
  let args = List.concat_map (fun o -> [C.ILocalGet 0; load o]) [0;4;8;12] @
    (if eref then [C.ILocalGet 0; i32 16; C.IBin (C.I32, C.BAdd0)]
     else List.concat_map (fun o -> [C.ILocalGet 0; load o]) [16;20]) @
    [C.ILocalGet 0; C.ILoad (C.I64, None, z 24)] in
  let wrapper = { C.fn_params = [C.I32]; C.fn_results = []; C.fn_locals = [C.I32;C.I32];
    C.fn_body = args @ [C.ICall 2; C.ILocalSet 1; C.ILocalSet 2;
      i32 32; C.ILocalGet 2; store 0; i32 32; C.ILocalGet 1; store 4] } in
  let cache_at = 1 lsl 20 in
  let hp0 = cache_at + Girwasm.Reachcache.bytes in
  let m = { C.wm_funcs = [C.alloc; C.f_strcmp; f; wrapper];
    C.wm_globals = List.map (fun n -> { C.gl_type=C.I32; C.gl_mut=true; C.gl_init=z n }) [hp0;hp0;cache_at];
    C.wm_mem_min=z 32; C.wm_mem_max=Some (z 256); C.wm_data=[];
    C.wm_exports=["memory",C.EMem; "hp",C.EGlobal 0; "run",C.EFunc 3] } in
  let inst = get (Wasmrt.instantiate ~max_memory:(16 lsl 20) (get (Wasmrt.compile (encode m)))) in
  let hp = get (Wasmrt.global inst "hp") and run = get (Wasmrt.func inst "run" "i:") in
  let count = ref 0 in
  let check ?(bail=false) tab del edges fuel =
    incr count;
    let arrays = [rows_bytes tab; rows_bytes del; rows_bytes edges] in
    let ptr = ref 1024 in
    let header = Bytes.make 32 '\000' in
    List.iteri (fun i s ->
      Bytes.set_int32_le header (8*i) (Int32.of_int !ptr);
      Bytes.set_int32_le header (8*i+4) (Int32.of_int (String.length s / 16));
      assert (Wasmrt.write inst !ptr s); ptr := !ptr + String.length s + 8) arrays;
    assert (!ptr < cache_at);
    Bytes.set_int64_le header 24 (Int64.of_int fuel);
    assert (Wasmrt.write inst 64 (Bytes.to_string header));
    let before = some "inputs" (Wasmrt.read inst 1024 (!ptr - 1024)) in
    assert (Wasmrt.global_set inst hp hp0);
    let result = match Wasmrt.call run [|64|] with
      | None -> None
      | Some _ ->
          let h = some "result header" (Wasmrt.read inst 32 8) in
          let p = Int32.to_int (String.get_int32_le h 0) and n = Int32.to_int (String.get_int32_le h 4) in
          let data = some "result data" (Wasmrt.read inst p (n*16)) in
          Some (gv (List.init n (fun i -> Int64.to_int (String.get_int64_le data (16*i)),
                                         Int64.to_int (String.get_int64_le data (16*i+8))))) in
    let expected = C.prim_sem (C.PClosure [C.TInt;C.TInt]) [gv tab;gv del;gv edges;C.GI (z fuel)] in
    if result <> expected && not (bail && result = None) then
      failwith (Printf.sprintf "closure cached=%b eref=%b case=%d fuel=%d differs" cached eref !count fuel);
    assert (Wasmrt.read inst 1024 (String.length before) = Some before)
  in
  let edges = [0,1;1,2;2,0;2,3] in
  List.iter (fun f -> check [5,0] [5,0] edges f) [100;101;2;3;4;5;6;100];
  (* Hit with another key, edge deletion, same-size replacement, reinsertion. *)
  check [17,0] [17,0] edges 100;
  check [18,0] [18,0] [0,1;2,0;2,3] 100;
  check [19,0] [19,0] [0,1;1,3;2,0;2,3] 100;
  check [20,0] [20,0] edges 100;
  for n = 0 to 7 do check [0,n] [0,n] edges 100 done;
  let hits () = Int32.to_int (String.get_int32_le (some "cache counter" (Wasmrt.read inst cache_at 4)) 0) in
  let h0 = hits () in
  for n = 0 to 7 do check [200,n] [200,n] edges 100 done;
  if cached then assert (hits () = h0 + 8);
  for n = 0 to 15 do check [n,n] [n,n] edges 100 done;
  check [99,0] [99,0] edges 100;
  check [] [] [] 100;
  check [1,0] [] [] 100;
  check [] [1,0] edges 100;
  check [1,0;2,1] [1,0;2,1] edges 100;
  List.iter (fun off ->
    check [off,off] [off,off] [off,off+1;off+1,off+2;off+2,off] 100;
    check [off+99,off] [off+99,off] [off,off+1;off+1,off+2;off+2,off] 100)
    [-(1 lsl 60); 1 lsl 60];
  List.iter (fun f -> check [] [] [] f) [0;1;2;3];
  check ~bail:true [1,0] [1,0] [0,1_000_000_000] 100;
  check ~bail:true [1,0;1,0] [1,0] edges 100;
  (* Both cache limits bypass memoization without refusing a valid BFS. *)
  check [1,0] [1,0] (List.init 4093 (fun i -> i+10_000,0)) 100;
  let large_tab = List.init 6000 (fun i -> 1,i) in
  check large_tab [1,0] [0,6000] 100;
  check large_tab [1,0] [0,6000] 100;
  let rng = Random.State.make [|86742|] in
  for trial = 0 to 799 do
    let r n = Random.State.int rng n in
    let e = norm (List.init (r 45) (fun _ -> r 20-10,r 20-10)) in
    let t = norm (List.init (r 15) (fun _ -> r 3-1,r 20-10)) in
    let d = if trial mod 2 = 0 then t else norm (List.init (r 12) (fun _ -> r 3-1,r 20-10)) in
    check t d e (if trial mod 3 = 0 then r 8 else 100);
    if trial mod 4 = 0 then check (List.map (fun (k,n)->k+10,n) t) (List.map (fun (k,n)->k+10,n) d) e 100
  done;
  Printf.printf "wasm_reach: %d primitive cases, closure=%d cached=%b eref=%b agree\n%!" !count (if v2 then 2 else 1) cached eref

let source = "input query(rid: int, node: int)\n\
 input add(src: int, dst: int)\ninput drop(src: int, dst: int)\n\
 state edge(src: int, dst: int)\nview reach(rid: int, node: int)\n\
 output out(rid: int, node: int)\n\
 next edge(x,y) :- edge(x,y), not drop(x,y).\n\
 next edge(x,y) :- add(x,y).\n\
 reach(r,n) :- query(r,s), edge(s,n).\n\
 reach(r,z) :- reach(r,y), edge(y,z).\n\
 out(r,n) :- reach(r,n).\n"

let ticks () =
  let p = (Elab.compile source).Elab.prog in
  let k = some "genh" (C.genh_checked 10000 p) in
  let ni = List.length k.C.gk_rels + List.length k.C.gk_states in
  assert (C.fuse_reach ni k.C.gk_step <> C.fuse_lines true ni k.C.gk_step);
  get (Girwasm.register_carried p k);
  let edge (x,y) = "edge", [vi x;vi y] in
  let initial = C.add_facts (List.map edge [0,1;1,2;2,0;2,3;4,5]) [] in
  let state = ref initial and tabs = ref [] and n = ref 0 in
  let reload s = state := s; tabs := some "load" (C.genc_load k s) in
  let tick ?(extra=[]) src =
    incr n;
    let ins = C.add_facts (("query",[vi !n;vi src])::extra) [] in
    let expected,outs = some "reference tick" (C.tick 10000 p !state ins) in
    let (((t,a),d),o) = some "Wasm tick" (C.genc_tick k !tabs ins) in
    let actual = some "dump" (C.genc_dump k t) in
    if not (C.db_eqb expected actual && C.db_eqb outs o &&
      C.db_eqb a (C.fresh expected !state) && C.db_eqb d (C.fresh !state expected)) then
      failwith (Printf.sprintf "generated reach tick %d differs" !n);
    state := expected; tabs := t
  in
  reload initial;
  for _ = 1 to 12 do tick 0 done;
  let h,m,_ = !Girwasm.reach_cache_stats () in
  let reclaim = Sys.getenv_opt "OL_WASM_RECLAIM" = Some "1" in
  let disabled = Sys.getenv_opt "OL_REACH_EXPECT_CACHE_DISABLED" = Some "1" in
  if disabled then assert (h = 0 && m = 0)
  else if Girwasm.reach_cache && not reclaim then assert (h >= 11 && m = 1);
  tick ~extra:["drop",[vi 1;vi 2]] 0;
  tick 0; tick 0;
  tick ~extra:["add",[vi 1;vi 3]] 0;
  tick 0; tick 0;
  (* Alternating sources, absent sources, and a fresh load with a changed graph. *)
  for j = 1 to 40 do tick (j mod 7) done;
  let before,_,_ = !Girwasm.reach_cache_stats () in
  reload (C.add_facts [edge (0,9)] []); tick 0;
  let after,_,_ = !Girwasm.reach_cache_stats () in
  assert (after = before);
  reload initial;
  for _ = 1 to 5 do tick 0 done;
  let h,m,c = !Girwasm.reach_cache_stats () in
  Printf.printf "wasm_reach: %d generated ticks agree; cache hits=%d misses=%d graph changes=%d reclaims=%d\n%!"
    !n h m c !Girwasm.reclaims;
  (* Dense-range refusal must fall back through the server, never return
     a partial closure. A rollback reload must discard the old memo. *)
  let sparse = C.add_facts (List.map edge [0,1;1,1_000_000_000;1_000_000_000,2]) [] in
  let server = ref (C.gst_new 10000 p [] [] sparse (Some C.KH)) in
  let db = ref sparse and trap0 = !Girwasm.traps in
  for j = 1 to 4 do
    let ins = C.add_facts ["query",[vi j;vi 0]] [] in
    let expected,o = some "sparse reference" (C.tick 10000 p !db ins) in
    let sp,o' = some "sparse server fallback" (C.gst_tick !server true ins) in
    assert (C.db_eqb o o' && C.db_eqb expected (C.ist_db sp.C.gp_new.C.gs_c.C.cs_ist));
    server := sp.C.gp_new; db := expected
  done;
  assert (!Girwasm.traps >= trap0 + 4);
  let restored = (C.gst_set !server initial).C.gp_new in
  let ins = C.add_facts ["query",[vi 1234;vi 0]] [] in
  let _,expected = some "restored reference" (C.tick 10000 p initial ins) in
  let _,actual = some "restored server" (C.gst_tick restored false ins) in
  assert (C.db_eqb expected actual);
  print_endline "wasm_reach: sparse graphs fall back; restored state agrees";
  get (Girwasm.register_carried ~fault:true p k);
  let server = ref (C.gst_new 10000 p [] [] initial (Some C.KH)) in
  let db = ref initial and trap0 = !Girwasm.traps_after_insert in
  for j = 1 to 24 do
    let ins = C.add_facts ["query",[vi j;vi 0];"add",[vi 3;vi (j+10)]] [] in
    let expected,o = some "fault reference" (C.tick 10000 p !db ins) in
    let sp,o' = some "fault server fallback" (C.gst_tick !server true ins) in
    assert (C.db_eqb o o' && C.db_eqb expected (C.ist_db sp.C.gp_new.C.gs_c.C.cs_ist));
    server := sp.C.gp_new; db := expected
  done;
  assert (!Girwasm.traps_after_insert > trap0);
  print_endline "wasm_reach: injected failures after updates recover without stale cache results"

let other_schema () =
  let src = "input query(rid: str, node: int)\nstate edge(src: int, dst: int)\n\
    view reach(rid: str, node: int)\noutput out(rid: str, node: int)\n\
    next edge(x,y) :- edge(x,y).\n\
    reach(r,n) :- query(r,s), edge(s,n).\n\
    reach(r,z) :- reach(r,y), edge(y,z).\n\
    out(r,n) :- reach(r,n).\n" in
  let p = (Elab.compile src).Elab.prog in
  let k = some "string-key genh" (C.genh_checked 10000 p) in
  let ni = List.length k.C.gk_rels + List.length k.C.gk_states in
  assert (C.fuse_reach ni k.C.gk_step = C.fuse_lines true ni k.C.gk_step);
  get (Girwasm.register_carried p k);
  let state = C.add_facts ["edge",[vi 0;vi 1];"edge",[vi 1;vi 2]] [] in
  let ins = C.add_facts ["query",[C.VStr "request";vi 0]] [] in
  let tabs = some "string-key load" (C.genc_load k state) in
  let _,a = some "string-key tick" (C.genc_tick k tabs ins) in
  let _,b = some "string-key reference" (C.tick 10000 p state ins) in
  assert (C.db_eqb a b);
  print_endline "wasm_reach: unsupported schema keeps the original recursive loop"

(* bench/suite/reach.ol with its graph kept: the seed rule's scan filtered by
   a printed key (ShowKey: a keyed lookup), the closure, and the response's
   count and sum of the collected nodes (GirFuseCount: one pass over the
   reach table). Each tick against the reference tick: one request, two
   requests in a tick (two keys), sources with no edge, strings that are
   not an integer's canonical form, and a changed graph. *)
let collected () =
  let src = {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input add(src: int, dst: int)
output response(rid: int, status: int, ctype: str, body: str)
state edge(src: int, dst: int)
next edge(x, y) :- edge(x, y).
next edge(x, y) :- add(x, y).
view reach(rid: int, n: int)
reach(rid, y) :- request(rid, "GET", _), segment(rid, 0, "reach"), segment(rid, 1, s), edge(x, y), s == show(x).
reach(rid, z) :- reach(rid, y), edge(y, z).
view found(rid: int, ns: list<int>)
found(rid, collect(n)) :- reach(rid, n).
response(rid, 200, "text/plain", "reachable=" ++ show(fold ns from 0 with (n, k) => k + 1) ++ " sum=" ++ show(fold ns from 0 with (n, s) => s + n)) :- found(rid, ns).
|} in
  let p = (Elab.compile src).Elab.prog in
  (* the seed rule is a keyed lookup unless the pass is off (OL_SHOWKEY=0) *)
  assert ((Sys.getenv_opt "OL_SHOWKEY" = Some "0") <>
          List.exists (fun (r : C.rule) -> List.exists (function C.LBind (_, C.EUn (C.OParseInt, _)) -> true | _ -> false) r.C.body)
            (List.concat p.C.strata));
  let k = some "collected genh" (C.genh_checked 10000 p) in
  let ni = List.length k.C.gk_rels + List.length k.C.gk_states in
  assert (C.fuse_count ni k.C.gk_step <> C.fuse_reach ni k.C.gk_step);
  if Sys.getenv_opt "OL_WASM_FUSE" = Some "1" then begin
    let fused = Girwasm.fuse0 ~ni k.C.gk_step in
    assert (fused = C.fuse_lines_count ni k.C.gk_step);
    assert (fused <> C.fuse_lines true ni k.C.gk_step)
  end;
  get (Girwasm.register_carried p k);
  let edge (x,y) = "edge", [vi x;vi y] in
  let n = 40 in
  let initial = C.add_facts (List.concat (List.init n (fun j -> let i = j+1 in
    (if i<n then [edge (i,i+1)] else []) @ [edge (i,(i*7 mod n)+1)])) @ [edge (-3,5); edge (100,100); edge (200,201)]) [] in
  let state = ref initial and tabs = ref (some "collected load" (C.genc_load k initial)) and count = ref 0 and answered = ref 0 in
  let tick ?(extra=[]) segs =
    let ins = C.add_facts (List.concat_map (fun s ->
      incr count;
      let rid = vi (5000 + !count) in
      ["request",[rid;C.VStr "GET";C.VStr ("/reach/"^s)]; "segment",[rid;vi 0;C.VStr "reach"];
       "segment",[rid;vi 1;C.VStr s]; "tick",[rid]]) segs @ extra) [] in
    let expected,outs = some "collected reference" (C.tick 10000 p !state ins) in
    let (((t,a),d),o) = some "collected Wasm tick" (C.genc_tick k !tabs ins) in
    let actual = some "collected dump" (C.genc_dump k t) in
    if not (C.db_eqb expected actual && C.db_eqb outs o &&
      C.db_eqb a (C.fresh expected !state) && C.db_eqb d (C.fresh !state expected)) then
      failwith (Printf.sprintf "collected reach tick %d (%s) differs" !count (String.concat "," segs));
    answered := !answered + List.length o;
    state := expected; tabs := t
  in
  List.iter (fun s -> tick [s]) ["1";"2";"40";"-3";"100";"200";"201";"7";"01";"";"x";"-0";"41";"1"];
  assert (!answered = 8);
  (* several requests in one tick: several keys in the closure and the pass *)
  tick ["1";"200";"3"]; tick ["5";"x";"-3"];
  assert (!answered = 13);
  tick ~extra:["add",[vi 201;vi 1]] ["200"];
  tick ["200"]; tick ["201"];
  tick ~extra:["add",[vi 41;vi 41]] ["41"];
  tick ["41"];
  Printf.printf "wasm_reach: %d collected reach ticks agree (keyed seed, count and sum in one pass)\n%!" !count

let () =
  if not Wasmrt.available then print_endline "wasm_reach: skipped (Wasmtime unavailable)"
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "--count-sum" then collected ()
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "--proved-guard" then begin
    (* the proved closure (WasmClosureInst: WasmLib.st_inst's instance) is in
       the proved-only library, for both edge layouts; the memo is not *)
    assert (Girwasm.proved_only && not Girwasm.reach_cache);
    let r2 = C.YT [C.YI;C.YI] in
    let t = C.YA r2 in
    List.iter (fun eref ->
      match Girwasm.blib.C.pl_inst (C.PClosure [C.TInt;C.TInt]) [t;t;(if eref then C.YRef r2 else t);C.YI] with
      | Some (rt, f) -> assert (rt = t && f = C.f_closure2 eref)
      | None -> failwith "wasm_reach: the proved-only library lacks the proved closure") [false;true];
    print_endline "wasm_reach: proved closure (f_closure2, no memo) in the proved-only library"
  end
  else begin
    List.iter (fun v2 -> List.iter (fun cached -> List.iter (primitive v2 cached) [false;true]) [false;true]) [false;true];
    ticks ();
    other_schema ();
    collected ()
  end
