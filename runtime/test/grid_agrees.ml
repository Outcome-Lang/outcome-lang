(* Exercise the extracted, proved grid path and its automatic planner hook. *)
module C = Oc_core

let z n = C.VInt (Z.of_int n)
let compiled ce_t = { C.ce_t; ce_f = C.ccompile ce_t }
let point id x y = ("point", [z id; C.VInt x; C.VInt y])
let check what ok = if not ok then failwith ("grid: " ^ what)

let source = {|
input search(q: int, cx: int, cy: int, radius: int)
input move(q: int, id: int, x: int, y: int)
input erase(q: int, id: int)
state point(id: int, x: int, y: int)
output hit(q: int, id: int)
output strict_hit(q: int, id: int)
output line_hit(q: int, id: int)
output collected(q: int, ids: list<int>)

hit(q, id) :- search(q, cx, cy, radius), point(id, x, y),
  x >= cx - radius, x <= cx + radius, y >= cy - radius, y <= cy + radius.
strict_hit(q, id) :- search(q, cx, cy, radius), point(id, x, y),
  x < cx + radius, cx - radius < x, cy - radius < y, y < cy + radius.
line_hit(q, id) :- search(q, cx, _, radius), point(id, x, _),
  x >= cx - radius, x <= cx + radius.
collected(q, collect(id)) :- search(q, cx, cy, radius), point(id, x, y),
  x >= cx - radius, x <= cx + radius, y >= cy - radius, y <= cy + radius.
next point(id, x, y) :- point(id, x, y), not move(_, id, _, _), not erase(_, id).
next point(id, x, y) :- move(_, id, x, y).
|}

let rules p = List.concat p.Elab.prog.C.strata
let rule p name = List.find (fun r -> r.C.head = name) (rules p)
let prepared m r = C.grid_prepare (C.resolve_plan m (C.compile_rule r).C.pr_plan)
let accesses qp = List.filter_map snd qp
let agree m r =
  check ("rule " ^ r.C.head) (C.grid_plan_out m (C.compile_rule r) = C.plan_out m (C.compile_rule r))

let () =
  Random.init 713991;
  let p = Elab.compile ~file:"grid-agrees.ol" source in
  let selected = List.map (rule p) ["hit"; "strict_hit"; "line_hit"; "collected"] in
  let width = Z.of_int 32 in
  List.iter (fun (x, cell) ->
    check "negative floor division" (C.grid_cell width (Z.of_int x) = Z.of_int cell))
    [-65,-3; -64,-2; -33,-2; -32,-1; -1,-1; 0,0; 31,0; 32,1; 63,1];
  check "nonpositive widths normalize to one" (C.grid_cell Z.zero (Z.of_int (-33)) = Z.of_int (-33));
  let huge = Z.shift_left Z.one 180 in
  check "huge box falls back before converting to machine int"
    (C.grid_box width [Z.neg huge, huge; Z.neg huge, huge] = None);
  check "Cartesian cell cap" (C.grid_box width [Z.zero, Z.of_int 4096; Z.zero, Z.of_int 4096] = None);
  check "reversed cell range" (C.grid_box width [Z.of_int 64, Z.of_int (-64)] = Some []);

  (* Deliberately include unsorted rows, duplicates, wrong arities/types,
     and repeated coordinates: list equality must hold without invariants. *)
  for trial = 0 to 179 do
    let offset = if trial mod 9 = 0 then huge else Z.zero in
    let coord () = Z.add offset (Z.of_int (Random.int 513 - 256)) in
    let fs = List.init (Random.int 180) (fun i -> point i (coord ()) (coord ())) in
    let fs = fs @ (if fs = [] then [] else [List.hd fs; List.hd fs]) @
      ["point", [z 900; C.VStr "not an int"; z 0]; "point", [z 901]; "point", [z 902; z 0; z 0; z 0]] in
    let queries = List.init 8 (fun q ->
      let radius = if trial mod 17 = 0 then huge else Z.of_int (Random.int 160 - 20) in
      "search", [z q; C.VInt (coord ()); C.VInt (coord ()); C.VInt radius]) in
    let malformed_queries = ["search", [z 901; z 0; z 0; C.VStr "bad radius"]; "search", [z 902]] in
    let m = C.build_rmap (fs @ queries @ malformed_queries) in
    List.iter (agree m) selected;
    List.iter (fun (name, dims) ->
      let aa = accesses (prepared m (rule p name)) in
      check (name ^ " uses its grid") (List.exists (fun a -> List.length a.C.ga_hints = dims) aa))
      ["hit",2; "strict_hit",2; "line_hit",1; "collected",2]
  done;

  (* Unsupported bound expressions keep the reference scan. *)
  let unsafe = [C.RScan ("point", Some (lazy (C.Rows [point 1 Z.zero Z.one]), None), C.KNone, [C.OBind; C.OBind; C.OBind]);
                C.RIf (compiled (C.CBin (C.OLe, C.CVar 0, C.CVar 1)));
                C.RIf (compiled (C.CBin (C.OLe, C.CVar 1, C.CConst (z 100))))] in
  check "row-dependent bounds are not indexed" (accesses (C.grid_prepare unsafe) = []);
  check "fallback output" (C.grid_rexec unsafe [] = C.rexec unsafe []);

  (* End-to-end: cold ticks, the id path, point moves/deletes, and reloads. *)
  let initial = C.norm (List.init 90 (fun i -> point i (Z.of_int (i - 45)) (Z.of_int (i mod 17 - 8)))) in
  let state = ref initial in
  let carried = ref (C.ist_new 1000 p.Elab.prog initial) in
  let id_ticks = ref 0 in
  for t = 0 to 49 do
    if t mod 13 = 12 then carried := C.ist_with !carried !state;
    (match (!carried).C.ist_c with C.CId _ -> incr id_ticks | _ -> ());
    let inputs = C.norm (["search", [z t; z (t - 25); z 0; z (t mod 20)]] @
      if t mod 3 = 0 then ["move", [z t; z (t mod 90); z (t - 25); z 0]]
      else if t mod 3 = 1 then ["erase", [z t; z (t mod 90)]] else []) in
    match C.tick 1000 p.Elab.prog !state inputs, C.ist_tick !carried inputs with
    | Some (s, outs), Some (((i, _), _), outs') ->
        check "incremental tick state and output" (s = (C.ist_db i) && outs = outs');
        state := s; carried := i
    | _ -> failwith "grid: unexpected failed tick"
  done;
  if not C.ivm_enabled then check "integration exercised the id path" (!id_ticks > 30);

  (* A spread-out workload: verify actual candidate pruning, including the
     construction cost in the timing, without a flaky speed threshold. *)
  let fs = List.init 10000 (fun i -> point i (Z.of_int ((i mod 100) * 32)) (Z.of_int ((i / 100) * 32))) in
  let queries = List.init 160 (fun i -> "search", [z i; z ((i mod 100) * 32); z (((i * 7) mod 100) * 32); z 3]) in
  let m = C.build_rmap (fs @ queries) in
  let rp = C.resolve_plan m (C.compile_rule (rule p "hit")).C.pr_plan in
  let qp = C.grid_prepare rp in
  let a = List.hd (accesses qp) in
  let outer = match rp with C.RScan (_, _, _, os) :: _ -> Option.get (C.exec_cols os [] (snd (List.hd queries))) | _ -> assert false in
  let candidates = C.grid_lookup a.C.ga_cols a.C.ga_hints a.C.ga_rows a.C.ga_map outer in
  check "sparse query only visits nearby cells" (List.length candidates <= 4 && List.length candidates > 0);
  let start = Unix.gettimeofday () in
  let indexed = C.grid_rexec rp [] in
  let grid_ms = 1000. *. (Unix.gettimeofday () -. start) in
  let start = Unix.gettimeofday () in
  let scanned = C.rexec rp [] in
  let scan_ms = 1000. *. (Unix.gettimeofday () -. start) in
  check "large sparse workload" (indexed = scanned);
  Printf.printf "grid: 720 rule comparisons, 50 changing-state ticks; %d/%d sparse candidates; %.1f ms indexed (including build), %.1f ms scan\n%!"
    (List.length candidates) (List.length fs) grid_ms scan_ms
