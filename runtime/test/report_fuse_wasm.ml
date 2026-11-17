(* The fused report steps (OL_WASM_FUSE=1) through Wasm under the proved
   library, on ticks that reach their PGroupFold (step definition 9, run when
   the one-request check fails: two report requests in a tick, a request on
   another path, no request) and on ticks that do not (one report request):
   each tick, from the loaded state, against ist_tick (outputs, adds, dels and
   the tables' dump). A bail (a trap) fails. dune runs it on report.ol under
   OL_WASM_LIB=proved and on report_kept.ol under proved_ins (which adds the
   in-place insertion). Without wasmtime it prints a notice and succeeds. *)

module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let rel = Lexer.intern
let fuel = 1_000_000

let () =
  if not Wasmrt.available then print_endline "report_fuse_wasm: wasmtime not available, skipped"
  else begin
    let file = Sys.argv.(1) in
    let p = Elab.compile (read_file file) in
    let c = 30 and m = 150 in
    let customers = List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ])) in
    let orders = List.init m (fun k ->
      let o = k + 1 in (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ])) in
    let state = C.add_facts (customers @ orders) [] in
    let k = match C.genh_checked fuel p.Elab.prog with Some k -> k | None -> failwith "the generator does not cover this program" in
    (match Girwasm.register_carried p.Elab.prog k with
     | Ok () -> ()
     | Error e -> failwith ("Wasm backend: " ^ e));
    let req r meth path = [ (rel "request", [ vint r; vstr meth; vstr path ]); (rel "tick", [ vint r ]) ] in
    let ticks =
      [ ("two report requests", req 1 "GET" "/report" @ req 2 "GET" "/report");
        ("another path", req 3 "GET" "/");
        ("no request", []);
        ("one report request", req 4 "GET" "/report");
        ("a report request and a POST", req 5 "GET" "/report" @ req 6 "POST" "/report");
        ("three report requests", req 7 "GET" "/report" @ req 8 "GET" "/report" @ req 9 "GET" "/report") ] in
    List.iter (fun (name, ins) ->
      let tabs = match C.genc_load k state with Some t -> t | None -> failwith "the Wasm load bailed" in
      let cold = C.ist_new fuel p.Elab.prog state in
      match C.genc_tick k tabs ins, C.ist_tick cold ins with
      | Some (((t', a), d), o), Some (((i', a'), d'), o')
        when C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
             && (match C.genc_dump k t' with Some s -> C.db_eqb s (C.ist_db i') | None -> false) -> ()
      | None, _ -> failwith (Printf.sprintf "%s, %s: the Wasm step bailed" file name)
      | _ -> failwith (Printf.sprintf "%s, %s: the Wasm tick differs from ist_tick" file name)) ticks;
    Printf.printf "report_fuse_wasm %s: %d ticks agree with ist_tick\n" (Filename.basename file) (List.length ticks)
  end
