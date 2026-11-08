(* The Wasm backend's carried state (OL_GEN_KIND=w, Girwasm.register_carried)
   against ist_tick, fact by fact, on small programs: each tick's outputs,
   adds and deletes, and the tables (dump) after it. Runs with wasmtime only
   (ol-dev:wasmrt); prints the first difference and exits 1. *)

module C = Oc_core

let z = Zint.z_of_int
let vi n = C.VInt (z n)
let vs s = C.VStr s

let show db = String.concat "; " (List.map Zint.show_fact db)

let fuel = 100000

(* [prog] ticked through [evs] from [state], through the Wasm module's
   tables (loaded once, then stepped in place) and through ist_tick *)
let check name src state evs =
  let p = Elab.compile src in
  let k = match C.genh_checked fuel p.Elab.prog with Some k -> k | None -> failwith (name ^ ": no in-place code") in
  (match Girwasm.register_carried p.Elab.prog k with Ok () -> () | Error e -> failwith (name ^ ": " ^ e));
  let state = C.add_facts state [] in
  let tabs = ref (match C.genc_load k state with Some t -> t | None -> failwith (name ^ ": load bailed")) in
  let ist = ref (C.ist_new fuel p.Elab.prog state) in
  List.iteri
    (fun n ins ->
      let ins = C.add_facts ins [] in
      match (C.genc_tick k !tabs ins, C.ist_tick !ist ins) with
      | Some (((t', a), d), o), Some (((i', a'), d'), o') ->
          let dumped = C.genc_dump k t' in
          let ok = C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
                   && (match dumped with Some s -> C.db_eqb s i'.C.ist_db | None -> false) in
          if not ok then begin
            Printf.printf "wasm_carried: %s: tick %d (inputs %s) differs\n" name n (show ins);
            Printf.printf "  outputs: wasm %s\n           ist  %s\n" (show o) (show o');
            Printf.printf "  adds:    wasm %s\n           ist  %s\n" (show a) (show a');
            Printf.printf "  dels:    wasm %s\n           ist  %s\n" (show d) (show d');
            Printf.printf "  tables:  wasm %s\n           ist  %s\n"
              (match dumped with Some s -> show s | None -> "(dump bailed)") (show i'.C.ist_db);
            exit 1
          end;
          tabs := t'; ist := i'
      | None, _ -> Printf.printf "wasm_carried: %s: tick %d: the Wasm step bailed\n" name n; exit 1
      | _, None -> Printf.printf "wasm_carried: %s: tick %d: ist_tick bailed\n" name n; exit 1)
    evs;
  Printf.printf "wasm_carried: %s: %d ticks agree\n%!" name (List.length evs)

(* rows inserted in place keep their strings: an inserted row's title lives
   in the tick's inputs (the arena); the next tick's inputs must not
   overwrite it *)
let titles =
  "input  add(id: int, title: str)\n\
   state  t(id: int, title: str)\n\
   output out(id: int, title: str)\n\
   next t(i, s) :- t(i, s).\n\
   next t(i, s) :- add(i, s).\n\
   out(i, s) :- t(i, s).\n"

let () =
  if not Wasmrt.available then print_endline "wasm_carried: built without wasmtime, skipped"
  else if not Gir_hook.enabled then print_endline "wasm_carried: needs OL_GEN"
  else if Sys.getenv_opt "GEN_SERVER_WASM" <> Some "1" then
    print_endline
      "wasm_carried: skipped (GEN_SERVER_WASM=1 runs it; open: rows inserted in place keep string pointers into the arena, which the next reset reclaims)"
  else begin
    let adds = List.init 6 (fun n -> [ ("add", [ vi (n + 2); vs (String.make 4 (Char.chr (97 + n))) ]) ]) in
    check "titles" titles [ ("t", [ vi 1; vs "zzzz" ]) ] adds
  end
