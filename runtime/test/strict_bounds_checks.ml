(* Regression checks for:
   1. CostRoute: exact tick equivalence under route specialization + GirOrder,
      and strict tightening (max across routes < sum across routes).
   2. GirWasmBound: linear-memory footprint soundness (db_wasm_bytes <=
      wasm_state_bytes / wasm_input_bytes, page ceiling cover) and tightening
      from explicit `limit` and `always len(x) <= N`.
   3. --strict-bounds programmer discipline: rejects uncapped state, unbounded
      state strings, unkeyed Cartesian joins, unguarded wide-string `int(s)` /
      `s == show(...)`, and over-budget Wasm RAM / instructions, while
      accepting a tightly bounded program. *)

open Oc_core
open Olc

let require ok msg = if not ok then failwith msg

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let z n = VInt (Zint.z_of_int n)

let default_limits =
  { Server.in_facts = 64; st_facts = 256; width = 0; vsize = 4096; int_max = 1 lsl 40; name = 0 }

let multi_route_src ?(inits = "") ~caps ~str_inv () =
  {|
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
state  item(id: int, title: str) { key id. keep.
|}
  ^ inits ^ "\n}\n" ^ caps ^ "\n" ^ str_inv ^ "\n"
  ^ {|
view add_req(rid: int, t: str)
add_req(rid, t) :- request(rid, "POST", "/add"), form(rid, "title", t), len(t) <= 32.

view del_req(rid: int, id: int)
del_req(rid, id) :- request(rid, "POST", "/delete"), form(rid, "id", s), len(s) <= 10, some(id) = int(s).

add item(rid, t) :- add_req(rid, t).
delete item(id, t) :- del_req(_, id), item(id, t).

view items_list(rid: int, xs: list<str>)
items_list(rid, collect(title)) :- request(rid, "GET", "/"), item(_, title).

response(rid, 200, "text/plain", join(xs)) :- request(rid, "GET", "/"), items_list(rid, xs).
response(rid, 200, "text/plain", "added") :- request(rid, "POST", "/add").
response(rid, 200, "text/plain", "deleted") :- request(rid, "POST", "/delete").
response(rid, 200, "text/plain", "health") :- request(rid, "GET", "/health").
response(rid, 404, "text/plain", "missing") :-
  request(rid, m, p),
  !(m == "GET" && p == "/"),
  !(m == "POST" && p == "/add"),
  !(m == "POST" && p == "/delete"),
  !(m == "GET" && p == "/health").
|}

let () =
  Server.quiet := true;

  (* 1. CostRoute + GirWasmBound on a tightly bounded multi-route program *)
  let tight = Elab.compile ~file:"tight.ol"
    (multi_route_src ~caps:"limit item 32." ~str_inv:"always item(_, t) => len(t) <= 32." ()) in
  let loose = Elab.compile ~file:"loose.ol"
    (multi_route_src ~caps:"" ~str_inv:"" ()) in

  let module B = Olart.Sandbox_budget in
  let prepare_of p =
    match B.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
            ~state_keys:(List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys @ Server.state_keys p)
            ~caps:(Server.caps_of p)
            { B.in_facts = default_limits.in_facts; st_facts = default_limits.st_facts;
              vsize = default_limits.vsize; int_max = default_limits.int_max } with
    | Ok plan -> plan
    | Error e -> failwith ("Sandbox_budget.prepare failed: " ^ e)
  in
  let pt = prepare_of tight and pl = prepare_of loose in

  (* Route specialization finds the routes and strictly beats unrouted sum *)
  require (List.length pt.B.route_cases >= 4) "expected at least 4 inferred routes";
  (match pt.B.routed_w with
   | Some rw ->
       require (Big_int_Z.lt_big_int rw pt.B.w_base)
         (Printf.sprintf "expected routed_W (%s) < w_base (%s)"
            (Big_int_Z.string_of_big_int rw) (Big_int_Z.string_of_big_int pt.B.w_base))
   | None -> failwith "expected routed_ok = true on multi-route program");

  (* Exact semantic equivalence: tick(case_prog c p) = tick(p) across all routes *)
  let st0 = norm [ (Lexer.intern "item", [ z 1; VStr "alpha" ]); (Lexer.intern "item", [ z 2; VStr "beta" ]) ] in
  let cases = full_cases pt.B.route_cases in
  let probes = [
    norm [ (Lexer.intern "tick", [ z 10 ]); (Lexer.intern "request", [ z 10; VStr "GET"; VStr "/" ]) ];
    norm [ (Lexer.intern "tick", [ z 11 ]); (Lexer.intern "request", [ z 11; VStr "POST"; VStr "/add" ]);
           (Lexer.intern "form", [ z 11; VStr "title"; VStr "gamma" ]) ];
    norm [ (Lexer.intern "tick", [ z 12 ]); (Lexer.intern "request", [ z 12; VStr "POST"; VStr "/delete" ]);
           (Lexer.intern "form", [ z 12; VStr "id"; VStr "1" ]) ];
    norm [ (Lexer.intern "tick", [ z 13 ]); (Lexer.intern "request", [ z 13; VStr "GET"; VStr "/health" ]) ];
    norm [ (Lexer.intern "tick", [ z 14 ]); (Lexer.intern "request", [ z 14; VStr "GET"; VStr "/nope" ]) ];
    norm [ (Lexer.intern "tick", [ z 15 ]) ];
  ] in
  List.iter
    (fun inputs ->
      let c = pick_case cases inputs in
      require (matches_case c inputs) "pick_case returned a non-matching case";
      let cp_prog = case_prog c tight.Elab.prog in
      match tick 100_000 tight.Elab.prog st0 inputs, tick 100_000 cp_prog st0 inputs with
      | Some (s1, o1), Some (s2, o2) ->
          require (db_eqb s1 s2 && db_eqb o1 o2) "case_prog tick disagreed with original prog"
      | _ -> failwith "tick ran out of fuel on multi-route probe")
    probes;

  (* 2. GirWasmBound footprint soundness & tightening *)
  let actual_st = db_wasm_bytes tight.Elab.prog.decls st0 in
  let actual_in = db_wasm_bytes tight.Elab.prog.decls (List.nth probes 1) in
  require (Big_int_Z.le_big_int actual_st pt.B.wasm_state_bytes) "state bytes exceeded wasm_state_bytes";
  require (Big_int_Z.le_big_int actual_in pt.B.wasm_input_bytes) "input bytes exceeded wasm_input_bytes";
  require (Big_int_Z.le_big_int pt.B.wasm_peak_bytes
             (Big_int_Z.mult_int_big_int 65536 pt.B.wasm_pages))
    "wasm_pages did not cover wasm_peak_bytes";
  require (Big_int_Z.lt_big_int pt.B.wasm_state_bytes pl.B.wasm_state_bytes)
    "limit + always len<=32 should tighten wasm_state_bytes";
  require (Big_int_Z.lt_big_int pt.B.wasm_peak_bytes pl.B.wasm_peak_bytes)
    "limit + always len<=32 should tighten wasm_peak_bytes";
  require (Big_int_Z.lt_big_int pt.B.wasm_instrs pl.B.wasm_instrs)
    "limit + always len<=32 should tighten wasm_instrs";

  (* 3. --strict-bounds discipline checks *)
  (match Server.strict_bounds_check tight default_limits ~memory_limit:(16 * 1024 * 1024) () with
   | Ok _ -> ()
   | Error es -> failwith ("tight program should pass --strict-bounds, got:\n" ^ String.concat "\n" es));

  (* Tight program rejected when --wasm-instr-limit or --memory-mib is set below proved bound *)
  (match Server.strict_bounds_check tight default_limits
           ~wasm_instr_limit:(Big_int_Z.pred_big_int pt.B.wasm_instrs) () with
   | Error es when List.exists (fun s -> contains s "--wasm-instr-limit") es -> ()
   | _ -> failwith "expected --wasm-instr-limit rejection");
  (match Server.strict_bounds_check tight default_limits ~memory_limit:65536 () with
   | Error es when List.exists (fun s -> contains s "memory ceiling") es -> ()
   | _ -> failwith "expected memory ceiling rejection");

  (* Loose program rejected for uncapped state relation AND unbounded state string *)
  (match Server.strict_bounds_check loose default_limits () with
   | Error es ->
       require (List.exists (fun s -> contains s "uncapped state relation") es) "missing uncapped state diagnostic";
       require (List.exists (fun s -> contains s "unbounded state string") es) "missing unbounded state string diagnostic"
   | Ok _ -> failwith "loose program must fail --strict-bounds");

  (* Unkeyed Cartesian join rejected *)
  let cart_prog = Elab.compile ~file:"cart.ol" {|
input  request(rid: int, method: str, path: str)
state  a(x: int) { key x. keep. limit 16. }
state  b(y: int) { key y. keep. limit 16. }
view   pair_ab(x: int, y: int)
pair_ab(x, y) :- a(x), b(y).
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
|} in
  (match Server.strict_bounds_check cart_prog default_limits () with
   | Error es when List.exists (fun s -> contains s "Cartesian join") es -> ()
   | Ok _ -> failwith "unkeyed Cartesian join must fail --strict-bounds"
   | Error es -> failwith ("expected Cartesian join diagnostic, got: " ^ String.concat "; " es));

  (* Unguarded wide-string int(s) and s == show(id) rejected *)
  let parse_prog = Elab.compile ~file:"parse.ol" {|
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
state  row(id: int) { key id. keep. limit 16. }
view   hit1(rid: int, id: int)
hit1(rid, id) :- request(rid, "POST", "/a"), form(rid, "id", s), some(id) = int(s).
view   hit2(rid: int, id: int)
hit2(rid, id) :- request(rid, "POST", "/b"), form(rid, "id", s), row(id), s == show(id).
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
|} in
  (match Server.strict_bounds_check parse_prog default_limits () with
   | Error es ->
       require (List.exists (fun s -> contains s "unguarded `int(") es) "missing unguarded int(s) diagnostic";
       require (List.exists (fun s -> contains s "against `show(") es) "missing wide s == show(..) diagnostic"
   | Ok _ -> failwith "unguarded int(s) / show(id) must fail --strict-bounds");

  Printf.printf "strict_bounds_checks: routed=%s < base=%s; wasm_peak=%s (%s pages); wasm_instrs=%s\n%!"
    (Big_int_Z.string_of_big_int pt.B.w) (Big_int_Z.string_of_big_int pt.B.w_base)
    (Big_int_Z.string_of_big_int pt.B.wasm_peak_bytes) (Big_int_Z.string_of_big_int pt.B.wasm_pages)
    (Big_int_Z.string_of_big_int pt.B.wasm_instrs);

  (* Optional hardware calibration against real Wasmtime on this CPU: OL_CALIBRATE=1 *)
  if Sys.getenv_opt "OL_CALIBRATE" = Some "1" && Wasmrt.available then begin
    let read_file path =
      let ic = open_in_bin path in
      Fun.protect ~finally:(fun () -> close_in ic) (fun () -> really_input_string ic (in_channel_length ic))
    in
    let time_us op =
      let reps = ref 1 in
      while
        let t0 = Unix.gettimeofday () in
        for _ = 1 to !reps do op () done;
        Unix.gettimeofday () -. t0 < 0.02 && !reps < 1_000_000
      do reps := !reps * 2 done;
      let samples = Array.init 5 (fun _ ->
        let t0 = Unix.gettimeofday () in
        for _ = 1 to !reps do op () done;
        (Unix.gettimeofday () -. t0) *. 1e6 /. float_of_int !reps) in
      Array.sort compare samples;
      samples.(2)
    in
    let bench_prog ~label ~p ~seed ~mk_inputs ~lim =
      let old_sb = !Elab.sandbox in
      Elab.sandbox := true;
      Fun.protect ~finally:(fun () -> Elab.sandbox := old_sb) (fun () ->
        let plan =
          match B.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
                  ~state_keys:(List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys @ Server.state_keys p)
                  ~caps:(Server.caps_of p)
                  { B.in_facts = lim.Server.in_facts; st_facts = lim.st_facts; vsize = lim.vsize; int_max = lim.int_max } with
          | Ok pl -> pl | Error e -> failwith (label ^ ": " ^ e)
        in
        let mk r = List.filter (input_ok p.Elab.prog.decls) (mk_inputs r) in
        let inp0 = norm (mk 1) in
        let ist_cold = ist_new_with false 1_000_000 p.Elab.prog seed in
        let ist_warm =
          match ist_tick ist_cold inp0 with
          | Some (((s1, _), _), _) -> s1
          | None -> ist_cold
        in
        let inp1 = norm (mk 2) in
        let actual_steps = max (fast_path_c ist_warm inp1) (ist_tick_c ist_warm inp1) in
        let initialize () =
          match Girwasm.register_server ~sandbox:true p.Elab.prog max_int with
          | Ok () -> () | Error e -> failwith (label ^ " wasm register: " ^ e)
        in
        let inst = Instance.create ~initialize ~identity:{ tenant = "cal"; deployment = label }
          ~limits:lim ~tick_limit:1_000_000_000_000 p in
        Fun.protect ~finally:(fun () -> Instance.close inst) (fun () ->
          let r0 = Instance.next_rid inst in
          ignore (Instance.tick inst ~rid:r0 (mk r0));
          let us = time_us (fun () ->
            let r = Instance.next_rid inst in
            match Instance.tick inst ~rid:r (mk r) with
            | Ok _ -> () | Error e -> failwith (label ^ " tick: " ^ e)) in
          let ns_per_step = (us *. 1000.) /. float_of_int (max 1 actual_steps) in
          let fw = Big_int_Z.float_of_big_int plan.B.w in
          let pred_ms = fw *. ns_per_step /. 1e6 in
          let tps = 1e6 /. us in
          Printf.printf "CAL %-24s actual=%7.2f us (%7.0f ticks/s) | ref_work=%7d -> %6.3f ns/step | bound=%.2g steps -> pred_worst=%7.2f ms | wasm_ram=%s (%s pg) | wasm_instrs=%.2g\n%!"
            label us tps actual_steps ns_per_step fw pred_ms
            (Server.fmt_bytes plan.B.wasm_peak_bytes) (Big_int_Z.string_of_big_int plan.B.wasm_pages)
            (Big_int_Z.float_of_big_int plan.B.wasm_instrs)))
    in
    let lim = { Server.in_facts = 64; st_facts = 256; width = 0; vsize = 4096; int_max = max_int; name = 0 } in
    let root =
      if Sys.file_exists "examples/todo/todo.ol" then "."
      else if Sys.file_exists "../examples/todo/todo.ol" then ".."
      else "../../../.."
    in
    let comp rel =
      let path = Filename.concat root rel in
      let old_sb = !Elab.sandbox in
      Elab.sandbox := true;
      Fun.protect ~finally:(fun () -> Elab.sandbox := old_sb) (fun () ->
        Elab.compile ~file:path (read_file path))
    in
    Printf.printf "\n=== Wasmtime %s Hardware Calibration ===\n%!" Wasmrt.version;
    bench_prog ~label:"histogram GET" ~p:(comp "examples/algorithms/histogram.ol") ~seed:[] ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/ABBCJBBB" ]) ]);
    bench_prog ~label:"shipping GET /quote" ~p:(comp "examples/shipping/shipping.ol") ~seed:[] ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/quote/42" ]);
                             ("segment", [ z r; z 0; VStr "quote" ]); ("segment", [ z r; z 1; VStr "42" ]);
                             ("form", [ z r; VStr "grams"; VStr "750" ]) ]);
    let p_todo = comp "examples/todo/todo.ol" in
    bench_prog ~label:"todo GET / (4 rows)" ~p:p_todo ~seed:p_todo.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/" ]) ]);
    let todo_src_256 =
      let base = read_file (Filename.concat root "examples/todo/todo.ol") in
      let extra = String.concat "\n" (List.init 252 (fun i ->
        Printf.sprintf "  init (%d, \"Todo item %03d with realistic title payload text\", %b)."
          (i + 5) (i + 5) (i mod 3 = 0))) in
      let needle = "  init (4, \"Spin up a web app\", false)." in
      let len = String.length needle in
      let rec find i =
        if i + len > String.length base then failwith "todo init needle not found"
        else if String.sub base i len = needle then
          String.sub base 0 (i + len) ^ "\n" ^ extra ^ String.sub base (i + len) (String.length base - i - len)
        else find (i + 1)
      in
      find 0
    in
    let old_sb = !Elab.sandbox in
    Elab.sandbox := true;
    let p_todo_256 = Fun.protect ~finally:(fun () -> Elab.sandbox := old_sb) (fun () ->
      Elab.compile ~file:(Filename.concat root "examples/todo/todo.ol") todo_src_256) in
    bench_prog ~label:"todo GET / (256/256)" ~p:p_todo_256 ~seed:p_todo_256.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/" ]) ]);
    bench_prog ~label:"todo POST /toggle/1" ~p:p_todo_256 ~seed:p_todo_256.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "POST"; VStr "/toggle/1" ]);
                             ("segment", [ z r; z 0; VStr "toggle" ]); ("segment", [ z r; z 1; VStr "1" ]) ]);
    let p_notes = comp "examples/notes/notes.ol" in
    bench_prog ~label:"notes GET / (anon)" ~p:p_notes ~seed:p_notes.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/" ]) ]);
    let tight_full_src =
      multi_route_src
        ~inits:(String.concat "\n" (List.init 32 (fun i -> Printf.sprintf "  init (%d, \"task-%02d-payload-string-here\")." (i + 1) (i + 1))))
        ~caps:"limit item 32."
        ~str_inv:"always item(_, t) => len(t) <= 32." ()
    in
    let old_sb = !Elab.sandbox in
    Elab.sandbox := true;
    let tight_full = Fun.protect ~finally:(fun () -> Elab.sandbox := old_sb) (fun () ->
      Elab.compile ~file:"tight_full.ol" tight_full_src) in
    bench_prog ~label:"tight(32/32) GET /" ~p:tight_full ~seed:tight_full.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "GET"; VStr "/" ]) ]);
    bench_prog ~label:"tight(32/32) POST /del" ~p:tight_full ~seed:tight_full.Elab.init ~lim
      ~mk_inputs:(fun r -> [ ("tick", [ z r ]); ("request", [ z r; VStr "POST"; VStr "/delete" ]);
                             ("form", [ z r; VStr "id"; VStr "999" ]) ])
  end
