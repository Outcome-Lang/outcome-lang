(* olr_wasm_bench MODE PROG.olc TRACE [ROUNDS] [MODULE_DIR]
   Replays recorded renderer ticks through the desktop engine.
   MODE: native (incremental evaluator), wasm, check (wasm, every tick
   compared with the full reference tick), export (compile the module into
   MODULE_DIR and report compile time and size). Unproved bench code. *)
module C = Oc_core
external now : unit -> float = "tbench_now"
external cpu : unit -> float = "tbench_cpu"
external peak_rss : unit -> float = "tbench_peak_rss"
let read f = In_channel.with_open_bin f In_channel.input_all
let () =
  let mode = Sys.argv.(1) and prog_file = Sys.argv.(2) and trace_file = Sys.argv.(3) in
  let rounds = if Array.length Sys.argv > 4 then int_of_string Sys.argv.(4) else 1 in
  let dir = if Array.length Sys.argv > 5 then Some Sys.argv.(5) else None in
  let t0 = now () in
  let p = Olart.decode (read prog_file) in
  Printf.printf "decoded %d declarations in %.1f ms\n%!" (List.length p.Olart.prog.C.decls) ((now () -. t0) *. 1000.);
  let fuel = 100_000 in
  if mode = "export" then begin
    let dir = Option.get dir in
    let t = now () in
    let k = Desktop_engine.generate fuel p.Olart.prog in
    Printf.printf "generated %d definitions in %.1f s\n%!" (List.length k.C.gk_step.C.gp_defs) (now () -. t);
    let t = now () in
    Desktop_engine.export dir fuel p.Olart.prog;
    Printf.printf "export (module + Cranelift native cache) %.1f s\n%!" (now () -. t);
    Printf.printf "process cpu_s %.1f peak_rss_MB %.1f\n%!" (cpu ()) (peak_rss () /. 1048576.);
    exit 0
  end;
  Desktop_engine.mode := (match mode with
    | "native" -> Desktop_engine.Native | "wasm" -> Desktop_engine.Wasm
    | "check" -> Desktop_engine.Check | "defs" | "prof" -> Desktop_engine.Wasm | _ -> failwith "mode");
  if mode = "native" then Gc.set { (Gc.get ()) with Gc.space_overhead = 400 };
  Desktop_engine.module_dir := dir;
  let ticks = match Olart.of_string ("(" ^ read trace_file ^ ")") with Olart.L xs -> xs | _ -> failwith "trace" in
  let inputs = List.mapi (fun i t ->
    let facts = match t with
      | Olart.L xs -> List.map (function
          | Olart.L (Olart.A r :: vs) -> (r, List.map Olart.sx_value vs)
          | x -> Olart.sx_fact x) xs
      | _ -> failwith "frame" in
    C.add_facts (List.map (fun (r, vs) -> (Olart.intern r, C.VInt (Z.of_int (i + 1)) :: vs)) facts) []) ticks in
  let init = C.add_facts p.Olart.init [] in
  if mode = "defs" then begin
    let k = Desktop_engine.generate fuel p.Olart.prog in
    let cut s = if String.length s > 220 then String.sub s 0 220 else s in
    if Sys.getenv_opt "OLR_DELTA" <> None then begin
      let defs = Girwasm.narrow_defs k.C.gk_step.C.gp_defs in
      let ok = ref 0 and why = Hashtbl.create 16 in
      List.iteri (fun i d ->
        match Girwasm.Delta_plan.plan d with
        | Ok pl ->
            incr ok;
            let l xs = String.concat "," (List.map string_of_int xs) in
            Printf.printf "%d: keyed %s full %s drivers %s%s%s\n" i (l pl.Girwasm.Delta_plan.keyed) (l pl.Girwasm.Delta_plan.full) (l pl.Girwasm.Delta_plan.drivers)
              (if pl.Girwasm.Delta_plan.outkey then " outkey" else "") (if pl.Girwasm.Delta_plan.leading then " leading" else "");
            if pl.Girwasm.Delta_plan.fks <> [] then
              Printf.printf "%d: fk %s
" i (String.concat " " (List.map (fun (x,t,i,j) -> Printf.sprintf "%d<-%d.%d.%d" x t i j) pl.Girwasm.Delta_plan.fks))
        | Error s ->
            Printf.printf "%d: no (%s)\n" i s;
            Hashtbl.replace why s (1 + Option.value ~default:0 (Hashtbl.find_opt why s))) defs;
      Printf.printf "plans: %d of %d\n" !ok (List.length defs);
      Hashtbl.iter (fun s n -> Printf.printf "  %5d %s\n" n s) why;
      exit 0
    end;
    if Sys.getenv_opt "OLR_MAIN" <> None then (print_endline (Girwasm.ge_str 6 k.C.gk_step.C.gp_main); exit 0);
    (match Sys.getenv_opt "OLR_DEF" with
     | Some n -> print_endline (Girwasm.ge_str 60 (List.nth k.C.gk_step.C.gp_defs (int_of_string n))); exit 0
     | None -> ());
    List.iteri (fun i d -> Printf.printf "%d: %s\n" i (cut (Girwasm.ge_str 4 d))) k.C.gk_step.C.gp_defs;
    Printf.printf "inputs: %s\nstates: %s\nouts: %s\n" (String.concat " " k.C.gk_rels)
      (String.concat " " k.C.gk_states) (String.concat " " k.C.gk_outs);
    exit 0
  end;
  if mode = "prof" then begin
    (* prof PROG TRACE TICK STRIDE DIR [FROM TO]: time of tick TICK cut before definition N *)
    let target = rounds and stride = int_of_string Sys.argv.(5) in
    Desktop_engine.mode := Desktop_engine.Wasm;
    Desktop_engine.module_dir := Some Sys.argv.(6);
    let ndefs = List.length (Desktop_engine.generate fuel p.Olart.prog).C.gk_step.C.gp_defs in
    let from = if Array.length Sys.argv > 7 then int_of_string Sys.argv.(7) else 0 in
    let upto = if Array.length Sys.argv > 8 then int_of_string Sys.argv.(8) else ndefs in
    let base = Z.to_int (C.heap_base (List.length (C.states_of p.Olart.prog))) in
    let word n = let b = Bytes.create 4 in Bytes.set_int32_le b 0 (Int32.of_int n); Bytes.to_string b in
    let run limit =
      let e = ref (Desktop_engine.create fuel p.Olart.prog init) in
      let best = ref infinity in
      List.iteri (fun i inp ->
        if i + 1 < target then
          (match Desktop_engine.tick !e inp with
           | Some (((e', _), _), _) -> e := e'
           | None -> failwith "prefix tick failed")
        else if i + 1 = target then begin
          if limit > 0 && not (!Girwasm.debug_poke (base + 4) (word limit)) then failwith "poke";
          let t = now () in
          let r = Desktop_engine.tick !e inp in
          best := (now () -. t) *. 1000.;
          if limit > 0 && r <> None then failwith "limit did not stop the step"
        end) inputs;
      !best in
    let n = ref from in
    while !n <= upto do
      let ms = min (run (!n + 1)) (min (run (!n + 1)) (run (!n + 1))) in
      Printf.printf "upto %d: %.3f ms\n%!" !n ms;
      n := !n + stride
    done;
    Printf.printf "full: %.3f ms\n%!" (min (run 0) (run 0));
    exit 0
  end;
  let miss_prev = ref None in
  for round = 1 to rounds do
    let t = now () in
    let e = ref (Desktop_engine.create fuel p.Olart.prog init) in
    Printf.printf "round %d create: %.3f ms\n%!" round ((now () -. t) *. 1000.);
    let total = ref 0. in
    List.iteri (fun i inp ->
      let t = now () in
      match Desktop_engine.tick !e inp with
      | None -> failwith (Printf.sprintf "tick %d failed: %s" (i + 1) (Wasmrt.last_error ()))
      | Some (((e', _), _), out) ->
          let ms = (now () -. t) *. 1000. in
          total := !total +. ms;
          e := e';
          (match Sys.getenv_opt "OLR_MISSES" with
           | Some nd when (match Sys.getenv_opt "OLR_MISS_TICKS" with
                           | Some l -> List.mem (string_of_int (i + 1)) (String.split_on_char ',' l) | None -> true) ->
               let ndefs = int_of_string nd in
               let ns = List.length (C.states_of p.Olart.prog) in
               let at = Z.to_int (C.heap_base ns) + 8 + 8 * ((ns + 1) / 2) + 8 * ndefs + 256 in
               (match !Girwasm.debug_peek at (16 * ndefs) with
                | Some b ->
                    let prev = match !miss_prev with Some x -> x | None -> String.make (16 * ndefs) '\000' in
                    let buf = Buffer.create 256 in
                    for d = 0 to ndefs - 1 do
                      let w j = Int32.to_int (String.get_int32_le b (16 * d + 4 * j)) - Int32.to_int (String.get_int32_le prev (16 * d + 4 * j)) in
                      (* ~ unchanged by keys; ^ tried keys, then full; = full, equal; ! full, changed *)
                      (* + rows of the changed keys spliced into the old result *)
                      if w 3 > 0 then Buffer.add_string buf (Printf.sprintf " %d~" d)
                      else if w 2 > 0 && w 0 = 0 then Buffer.add_string buf (Printf.sprintf " %d+" d)
                      else if w 0 > 0 then
                        Buffer.add_string buf (Printf.sprintf " %d%s%s" d (if w 2 > 0 then "^" else "") (if w 1 > 0 then "=" else "!"))
                    done;
                    miss_prev := Some b;
                    Printf.printf "misses tick %d:%s\n" (i + 1) (Buffer.contents buf)
                | None -> print_endline "no miss table")
           | Some nd ->
               let ndefs = int_of_string nd in
               let ns = List.length (C.states_of p.Olart.prog) in
               let at = Z.to_int (C.heap_base ns) + 8 + 8 * ((ns + 1) / 2) + 8 * ndefs + 256 in
               miss_prev := !Girwasm.debug_peek at (16 * ndefs)
           | None -> ());
          (match Sys.getenv_opt "OLR_CHG" with
           | Some nd when (match Sys.getenv_opt "OLR_MISS_TICKS" with
                           | Some l -> List.mem (string_of_int (i + 1)) (String.split_on_char ',' l) | None -> true) ->
               (* per relation that changed this step: the number of changed keys a reader asked for *)
               let ndefs = int_of_string nd in
               let ns = List.length (C.states_of p.Olart.prog) in
               let dir = Z.to_int (C.heap_base ns) + 8 + 8 * ((ns + 1) / 2) in
               let word s j = Int32.to_int (String.get_int32_le s (4 * j)) in
               (match !Girwasm.debug_peek dir (8 * ndefs), !Girwasm.debug_peek (dir + 8 * ndefs + 160) 4 with
                | Some d, Some ser ->
                    let serial = word ser 0 in
                    let buf = Buffer.create 256 in
                    for k = 0 to ndefs - 1 do
                      let sp = word d (2 * k) in
                      if sp > 64 then
                        match !Girwasm.debug_peek (sp - 24) 8 with
                        | Some w when word w 0 = serial && word w 1 >= 0 && word w 1 < 100000 ->
                            Buffer.add_string buf (Printf.sprintf " %d:%d" k (word w 1))
                        | _ -> ()
                    done;
                    Printf.printf "changed tick %d (serial %d):%s
" (i + 1) serial (Buffer.contents buf)
                | _ -> print_endline "no directory")
           | _ -> ());
          let mem = match e'.Desktop_engine.wasm with
            | Some ctx ->
                let counters = match Sys.getenv_opt "OLR_COUNTERS" with
                  | None -> ""
                  | Some _ ->
                      let ns = List.length (C.states_of p.Olart.prog) in
                      let ndefs = int_of_string (Sys.getenv "OLR_COUNTERS") in
                      let at = Z.to_int (C.heap_base ns) + 8 + 8 * ((ns + 1) / 2) + 8 * ndefs + 132 in
                      (match !Girwasm.debug_peek at 24 with
                       | Some b ->
                           let w j = Int32.to_int (String.get_int32_le b (4 * j)) in
                           Printf.sprintf " [new %d (%.1f MB) reused %d superseded %d copied %.1f MB shared %d]" (w 0) (float (w 1) /. 1048576.) (w 2) (w 3) (float (w 4 land 0xffffffff) /. 1048576.) (w 5)
                       | None -> " [no counters]") in
                Printf.sprintf ", wasm memory %.1f MB%s" (float (ctx.Desktop_engine.instance.Girwasm.memory ()) /. 1048576.) counters
            | None -> "" in
          Printf.printf "round %d tick %d: %.3f ms, %d outputs, %d state facts%s\n%!" round (i + 1) ms
            (List.length out) (List.length e'.Desktop_engine.ist_db) mem) inputs;
    Printf.printf "round %d total: %.3f ms; peak_rss_MB %.1f\n%!" round !total (peak_rss () /. 1048576.)
  done;
  Printf.printf "process cpu_ms %.1f peak_rss_MB %.1f wall_ms %.1f\n%!" (cpu () *. 1000.) (peak_rss () /. 1048576.) ((now () -. t0) *. 1000.)
