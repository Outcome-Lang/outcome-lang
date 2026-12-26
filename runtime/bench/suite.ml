(* Benchmark suite on the verified ol core: one tick per request, no HTTP.
   usage: suite DIR      (DIR holds app.ol and suite/*.ol)
   Prints, per benchmark: "suite NAME hash=... median_us=..." *)

open Olc
open Benchlib
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let rid = vint 2_000_000_000
let rel = Lexer.intern
let fuel = 1_000_000

let body_of out =
  List.find_map
    (function "response", [ _; _; _; C.VStr b ] -> Some b | "redirect", [ _; C.VStr l ] -> Some ("redirect " ^ l) | _ -> None)
    out

(* OL_INCR=1 times the incremental tick (Incr.itick) instead: on the state
   as a previous tick left it (a GET that matched nothing), when that tick
   keeps the state; otherwise (programs whose state no next rule keeps) on
   the state alone, with no previous tick. OL_INCR=ist times the tick the
   server runs ([IncrState.ist_tick]: also checks the inputs' types and
   builds the next state's list), from the carried state of such a tick.
   OL_INCR=plan times the incremental tick with non-recursive strata
   evaluated through compiled plans ([Plan.citick], proved equal to itick). *)
let incr_plan = Sys.getenv_opt "OL_INCR" = Some "plan"
let incr = Sys.getenv_opt "OL_INCR" = Some "1" || incr_plan
let incr_ist = Sys.getenv_opt "OL_INCR" = Some "ist"

(* OL_INCR=gen times the generated program (GirGen.gen_tick: the next state,
   its delta and the outputs), compiled from the printed modules linked
   below when OL_GEN=1 or OL_GEN=check, else interpreted (the GIR
   semantics). Its result is checked against ist_tick before timing; with
   OL_GEN=check, on every timed tick too. *)
let incr_gen = Sys.getenv_opt "OL_INCR" = Some "gen"
(* OL_INCR=genc: the same with the state carried as the generated code's own
   tables between ticks (GirGen.genc_tick), checked against ist_tick (the
   delta, the outputs, and the next state through genc_dump). *)
let incr_genc = Sys.getenv_opt "OL_INCR" = Some "genc"
(* OL_INCR=genh: carried tables updated in place (GirGen.genh): the first
   tick is checked against ist_tick; the timed ticks then run on the state as
   it is, each with a new request id. *)
let incr_genh = Sys.getenv_opt "OL_INCR" = Some "genh"
let gen_check = Sys.getenv_opt "OL_GEN" = Some "check"
let wasm_kind = Gir_hook.wasm_wanted

(* Each benchmark's response, as bench/rust's suite gives it (byte-identical by
   design, bench/suite.sh): a tick that renders something else, or nothing,
   is not timed. *)
let expected =
  (* OL_SUITE_NOCHECK=1 (a measurement tool, for bench/fusionvar's variant
     programs, whose responses differ): no response is checked against these *)
  [ ("todo-get-10", (671, 0x81b48c5489d81138L)); ("todo-get-100", (6793, 0x1b2c615d5c494172L));
    ("todo-get-1000", (69795, 0x01519b348c895290L)); ("todo-post-1000", (10, 0x3a16827d2bbad5e4L));
    ("reach-200", (23, 0x6ff19184838e4cdcL)); ("report-300x1500", (3432, 0xc19a650576cd9a77L));
    (* the same report from a program that keeps its tables (bench/suite/report_kept.ol) *)
    ("report-kept-300x1500", (3432, 0xc19a650576cd9a77L));
    (* the same report asked by several requests in one tick (each gets it) *)
    ("report-multi-300x1500", (3432, 0xc19a650576cd9a77L)) ]

(* A timed Wasm tick's response is checked every time: the first against the
   Rust suite's length and FNV hash, each later one byte for byte against
   that verified response (equal bytes, so the same length and hash). Hashing
   every response again cost about a nanosecond a byte (some 70 us of
   todo-get-1000's tick), which no other harness of the suite (Rust,
   JavaScript, Python, the interpreter's) has inside its timed loop.
   OL_SUITE_HASH_EACH=1 hashes every response, as before. *)
let hash_each = Sys.getenv_opt "OL_SUITE_HASH_EACH" = Some "1"

let response_check name =
  let verified = ref None in
  fun o ->
    match List.assoc_opt name (if Sys.getenv_opt "OL_SUITE_NOCHECK" = Some "1" then [] else expected), body_of o with
    | None, _ -> ()
    | Some _, Some b when (match !verified with Some v -> (not hash_each) && String.equal v b | None -> false) -> ()
    | Some (bytes, hash), Some b when bytes = String.length b && hash = fnv b -> verified := Some b
    | _ -> failwith ("suite " ^ name ^ ": a timed Wasm tick gave a wrong response")

(* The programs whose state survives a tick (every state relation has a next
   rule keeping it), so that OL_WASM_NORELOAD=1 can chain their ticks. *)
let keeps_state name =
  (String.length name > 5 && String.sub name 0 5 = "todo-") || name = "report-kept-300x1500"

(* OL_SUITE_RETAIN=1 (reach-200 on the Wasm path): the graph is kept between
   requests, as bench/jsref and bench/rust keep their adjacency lists (the
   program gets [keep], a next rule that copies its state), and the timed
   ticks chain on the module's tables without reloading, each with a new
   request id and its response checked. Without it reach-200 reloads its
   state inside every timed tick (the cold measurement). *)
let retain = Sys.getenv_opt "OL_SUITE_RETAIN" = Some "1"

let run ?(keep = "") name file state inputs =
  let keep = if retain then keep else "" in
  let p = Elab.compile (read_file file ^ keep) in
  if keep <> "" then Printf.printf "suite %s: state retained between ticks (OL_SUITE_RETAIN=1)\n%!" name;
  let state = C.add_facts state [] in
  (* one tick: its outputs, and whether it is the same as the full tick *)
  let tick =
    if incr_ist then begin
      let cold = C.ist_new fuel p.Elab.prog state in
      let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]); (rel "tick", [ vint 1_999_999_999 ]) ] in
      let i =
        match C.ist_tick cold warm_in with
        | Some (((i, _), _), _) when C.db_eqb (C.ist_db i) state ->
            Printf.printf "suite %s incremental (ist), warm\n" name; i
        | _ -> Printf.printf "suite %s incremental (ist), cold\n" name; cold
      in
      (match (C.tick fuel p.Elab.prog state inputs, C.ist_tick i inputs) with
       | Some (s', out), Some (((i', _), _), out') when C.db_eqb s' (C.ist_db i') && C.db_eqb out out' -> ()
       | _ -> failwith "incremental tick differs");
      fun () -> Option.map snd (C.ist_tick i inputs)
    end
    else if incr_genh then begin
      (* OL_WASM_SKIP=1 with the Wasm kind: GirOrder.genwo's code (static body order, strata skipping, equality indexes) *)
      let skip = wasm_kind && Girwasm.skip_on in
      let gen = if skip then C.genwo else C.genh_checked in
      let k = match gen fuel p.Elab.prog with Some k -> k | None -> failwith "the generator does not cover this program" in
      if wasm_kind then
        (* the skip path's module: the proved composition's when it
           compiles the program (Girwasm.prepare_skip, #295) *)
        (match (if skip then Result.bind (Girwasm.prepare_skip fuel p.Elab.prog (C.ix_prog (C.ord_prog p.Elab.prog)) k) (fun x -> Girwasm.register_prepared x)
                else Girwasm.register_carried p.Elab.prog k) with
         | Ok () -> Printf.printf "suite %s: Wasm carried-state module compiled and registered
%!" name
         | Error e -> failwith ("Wasm backend: " ^ e));
      let cold = C.ist_new fuel p.Elab.prog state in
      let tabs = match C.genc_load k state with Some t -> t | None -> failwith "genc_load bailed" in
      (match (C.genc_tick k tabs inputs, C.ist_tick cold inputs) with
       | Some (((t', a), d), o), Some (((i', a'), d'), o')
         when C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
              && (match C.genc_dump k t' with Some s -> C.db_eqb s (C.ist_db i') | None -> false) ->
           Printf.printf "suite %s generated, carried state updated in place (OL_GEN=%s)\n" name
             (Option.value ~default:"" (Sys.getenv_opt "OL_GEN"))
       | Some _, _ when Sys.getenv_opt "OL_SUITE_NOCHECK" = Some "1" ->
           (* a measurement variant (bench/fusionvar, OL_WASM_FUSE_EXP) whose outputs differ *)
           Printf.printf "suite %s: first tick differs from ist_tick, not checked (OL_SUITE_NOCHECK=1)\n" name
       | Some _, _ -> failwith "generated tick (in place) differs from ist_tick"
       | None, _ -> failwith "generated tick (in place) bailed");
      (* That tick may have inserted rows into the carried tables in place:
         each later tick runs on the state as it is, with a new request id
         (so todo-post adds a new item every tick, as a server would). *)
      let n = ref 0 in
      let check = response_check name in
      if wasm_kind && (keep <> "" || (Sys.getenv_opt "OL_WASM_NORELOAD" = Some "1" && keeps_state name)) then begin
        (* OL_WASM_NORELOAD=1: the timed ticks chain on the module's tables
           without reloading (todo-post inserts a row in place every tick),
           each response checked; with OL_GEN=check each tick is also
           compared with ist_tick on the chained state (outputs, adds, dels,
           and the tables' dump). The todo benchmarks only: they keep their
           state (next todo), so every chained tick has the same response;
           reach and report have no next rules (their state is gone after
           one tick), so they reload as below. *)
        let tabs = ref (match C.genc_load k state with Some t -> t | None -> failwith "Wasm load bailed") in
        let ist = ref (C.ist_new fuel p.Elab.prog state) in
        fun () ->
          n := !n + 1;
          let r = vint (2_000_000_000 + !n) in
          let ins = List.map (fun (rl, vs) -> (rl, List.map (fun v -> if v = rid then r else v) vs)) inputs in
          match C.genc_tick k !tabs ins with
          | None -> failwith "Wasm step bailed"
          | Some (((t', a), d), o) ->
              if gen_check then begin
                match C.ist_tick !ist ins with
                | Some (((i', a'), d'), o')
                  when C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
                       && (match C.genc_dump k t' with Some s -> C.db_eqb s (C.ist_db i') | None -> false) -> ist := i'
                | _ -> failwith (Printf.sprintf "suite %s: chained Wasm tick %d differs from ist_tick" name !n)
              end;
              check o;
              tabs := t';
              Some o
      end
      else if wasm_kind then
        (* The Wasm module's tables are the state itself (in its memory), so
           every timed tick loads the benchmark's state again (clear + load)
           and checks its response: OL_WASM_PROF's step time is the module
           alone. *)
        fun () ->
          n := !n + 1;
          let r = vint (2_000_000_000 + !n) in
          let ins = List.map (fun (rl, vs) -> (rl, List.map (fun v -> if v = rid then r else v) vs)) inputs in
          match C.genc_load k state with
          | None -> failwith "Wasm load bailed"
          | Some tabs -> (
              match C.genc_tick k tabs ins with
              | None -> failwith "Wasm step bailed"
              | Some (_, o) ->
                  check o;
                  Some o)
      else
      fun () ->
        n := !n + 1;
        let r = vint (2_000_000_000 + !n) in
        let ins = List.map (fun (rl, vs) -> (rl, List.map (fun v -> if v = rid then r else v) vs)) inputs in
        Option.map snd (C.genc_tick k tabs ins)
    end
    else if incr_genc then begin
      let k = match C.genc fuel p.Elab.prog with Some k -> k | None -> failwith "the generator does not cover this program" in
      let cold = C.ist_new fuel p.Elab.prog state in
      let reference () =
        match C.ist_tick cold inputs with Some (((i', a), d), o) -> Some ((C.ist_db i'), a, d, o) | None -> None in
      let tabs = match C.genc_load k state with Some t -> t | None -> failwith "genc_load bailed" in
      let gt () = C.genc_tick k tabs inputs in
      let same r =
        match (r, reference ()) with
        | Some (((t', a), d), o), Some (s', a', d', o') ->
            C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
            && (match C.genc_dump k t' with Some s -> C.db_eqb s s' | None -> false)
        | None, None -> true
        | _ -> false
      in
      (match gt () with
       | Some _ as r when same r -> Printf.printf "suite %s generated, carried state (OL_GEN=%s)\n" name (Option.value ~default:"" (Sys.getenv_opt "OL_GEN"))
       | Some _ -> failwith "generated tick (carried state) differs from ist_tick"
       | None -> failwith "generated tick (carried state) bailed");
      if gen_check then fun () -> (let r = gt () in if not (same r) then failwith "generated tick differs"; Option.map snd r)
      else fun () -> Option.map snd (gt ())
    end
    else if incr_gen then begin
      let g = match C.gen fuel p.Elab.prog with Some g -> g | None -> failwith "the generator does not cover this program" in
      (* OL_GEN_KIND=w: the tick through the Wasm backend (Girwasm) *)
      if wasm_kind then
        (match Girwasm.register p.Elab.prog g with
         | Ok () -> Printf.printf "suite %s: Wasm tick compiled and registered
%!" name
         | Error e -> Girwasm.diag p.Elab.prog g; failwith ("Wasm backend: " ^ e));
      let cold = C.ist_new fuel p.Elab.prog state in
      let reference () =
        match C.ist_tick cold inputs with Some (((i', a), d), o) -> Some ((C.ist_db i'), a, d, o) | None -> None in
      let same r =
        match (r, reference ()) with
        | Some (s, a, d, o), Some (s', a', d', o') -> C.db_eqb s s' && C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
        | None, None -> true
        | _ -> false
      in
      let gt () =
        match C.gen_tick g state inputs with
        | Some (((s, a), d), o) -> Some (s, a, d, o)
        | None -> None
      in
      (match gt () with
       | Some r when same (Some r) -> Printf.printf "suite %s generated (OL_GEN=%s)\n" name (Option.value ~default:"" (Sys.getenv_opt "OL_GEN"))
       | Some _ -> failwith "generated tick differs from ist_tick"
       | None -> failwith "generated tick bailed");
      if gen_check then fun () -> (let r = gt () in if not (same r) then failwith "generated tick differs"; Option.map (fun (_, _, _, o) -> o) r)
      else fun () -> Option.map (fun (_, _, _, o) -> o) (gt ())
    end
    else if not incr then fun () -> Option.map snd (C.tick fuel p.Elab.prog state inputs)
    else begin
      let pl = C.iplan_of p.Elab.prog in
      let cp = C.cplan_of p.Elab.prog in
      let itick pl fuel ps inputs = if incr_plan then C.citick cp fuel ps inputs else C.itick pl fuel ps inputs in
      let cold = C.pst_init state in
      let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]); (rel "tick", [ vint 1_999_999_999 ]) ] in
      let ps =
        match C.itick pl fuel cold warm_in with
        | Some (((ps, _), _), _) when C.db_eqb (C.pst_db pl ps) state -> Printf.printf "suite %s incremental, warm\n" name; ps
        | _ -> Printf.printf "suite %s incremental, cold\n" name; cold
      in
      (match (C.tick fuel p.Elab.prog state inputs, itick pl fuel ps inputs) with
       | Some (s', out), Some (((ps', _), _), out') when C.db_eqb s' (C.pst_db pl ps') && C.db_eqb out out' -> ()
       | _ -> failwith "incremental tick differs");
      if incr_plan then Printf.printf "suite %s through plans\n" name;
      fun () -> Option.map snd (itick pl fuel ps inputs)
    end
  in
  let body =
    match tick () with
    | Some out -> Option.value ~default:"<no response>" (body_of out)
    | None -> "<out of fuel>"
  in
  Printf.printf "suite %s hash bytes=%d fnv=%016Lx\n%!" name (String.length body) (fnv body);
  (match List.assoc_opt name (if Sys.getenv_opt "OL_SUITE_NOCHECK" = Some "1" then [] else expected) with
   | Some (bytes, hash) when bytes <> String.length body || hash <> fnv body ->
       Printf.eprintf "suite %s: WRONG RESPONSE: bytes=%d fnv=%016Lx, expected bytes=%d fnv=%016Lx (bench/rust's)\n%!" name
         (String.length body) (fnv body) bytes hash;
       exit 1
   | _ -> ());
  if Sys.getenv_opt "OL_SUITE_CHECK_ONLY" = Some "1" then begin
    for _ = 1 to 32 do ignore (tick ()) done;
    Printf.printf "suite %s: agreement checks passed (no timing)\n%!" name
  end else begin
  measure "suite" name 0 (fun () -> ignore (Sys.opaque_identity (tick ())));
  (* OL_LOOP_SECS=S keeps ticking for S seconds, for an external profiler *)
  match Sys.getenv_opt "OL_LOOP_SECS" with
  | Some secs ->
      let stop = Bench_clock.now () +. float_of_string secs in
      while Bench_clock.now () < stop do
        for _ = 1 to 20 do ignore (Sys.opaque_identity (tick ())) done
      done
  | None -> ()
  end

let todos n =
  List.init n (fun k ->
      let i = k + 1 in
      (rel "todo", [ vint i; vstr (title i); C.VBool (i mod 3 = 0) ]))

let () =
  Gcconf.apply ();
  let dir = Sys.argv.(1) in
  let only = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  let want n = match only with None -> true | Some o -> o = n in
  (* the platform's tick(rid) beside each request (Platform.expand_event): the
     compiler ties requests to it (Elab.tie_ticks), so without it no rule that
     reads a request through a view fires *)
  let get path = [ (rel "request", [ rid; vstr "GET"; vstr path ]); (rel "tick", [ rid ]) ] in
  if want "todo-get-10" then run "todo-get-10" (dir ^ "/app.ol") (todos 10) (get "/");
  if want "todo-get-100" then run "todo-get-100" (dir ^ "/app.ol") (todos 100) (get "/");
  if want "todo-get-1000" then run "todo-get-1000" (dir ^ "/app.ol") (todos 1000) (get "/");
  (* OL_SUITE_POST_ROWS=N: the table a write starts from (diagnostic: does a
     write's cost grow with the table?) *)
  let post_rows = Option.value ~default:1000 (Option.bind (Sys.getenv_opt "OL_SUITE_POST_ROWS") int_of_string_opt) in
  if want "todo-post-1000" then
    run "todo-post-1000" (dir ^ "/app.ol") (todos post_rows)
      [ (rel "request", [ rid; vstr "POST"; vstr "/add" ]); (rel "form", [ rid; vstr "title"; vstr "New item" ]); (rel "tick", [ rid ]) ];
  if want "reach-200" then begin
    let n = 200 in
    let edges =
      List.concat
        (List.init n (fun k ->
             let i = k + 1 in
             (if i < n then [ (rel "edge", [ vint i; vint (i + 1) ]) ] else [])
             @ [ (rel "edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ]))
    in
    run ~keep:"\nnext edge(x, y) :- edge(x, y).\n" "reach-200" (dir ^ "/suite/reach.ol") edges
      (get "/reach/1" @ [ (rel "segment", [ rid; vint 0; vstr "reach" ]); (rel "segment", [ rid; vint 1; vstr "1" ]) ])
  end;
  if want "report-300x1500" then begin
    let c = 300 and m = 1500 in
    let customers = List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
    let orders =
      List.init m (fun k ->
          let o = k + 1 in
          (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))
    in
    run "report-300x1500" (dir ^ "/suite/report.ol") (customers @ orders) (get "/report")
  end;
  (* The same report and data from a program whose state survives the tick
     (next rules for customer and order), as the Rust, JavaScript and Python
     versions keep their tables between requests; named only, not part of a
     run of everything, so existing whole-suite scripts see the six. *)
  if only = Some "report-kept-300x1500" then begin
    let c = 300 and m = 1500 in
    let customers = List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
    let orders =
      List.init m (fun k ->
          let o = k + 1 in
          (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))
    in
    run "report-kept-300x1500" (dir ^ "/suite/report_kept.ol") (customers @ orders) (get "/report")
  end;
  (* report.ol with OL_SUITE_REQS (default 2) GET /report requests in one tick:
     the fused step's one-request check fails, so its group fold of the
     orders runs (PGroupFold over every request's copy of the pairs; step
     definition 9), as on a server that batches requests. Every request
     gets the same response; the first is checked. Named only. *)
  if only = Some "report-multi-300x1500" then begin
    let c = 300 and m = 1500 in
    let customers = List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
    let orders =
      List.init m (fun k ->
          let o = k + 1 in
          (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))
    in
    let k = match Sys.getenv_opt "OL_SUITE_REQS" with Some s -> int_of_string s | None -> 2 in
    let extra = List.concat (List.init (k - 1) (fun j ->
      let r = vint (2_100_000_000 + j) in [ (rel "request", [ r; vstr "GET"; vstr "/report" ]); (rel "tick", [ r ]) ])) in
    run "report-multi-300x1500" (dir ^ "/suite/report.ol") (customers @ orders) (get "/report" @ extra)
  end
