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
                   && (match dumped with Some s -> C.db_eqb s (C.ist_db i') | None -> false) in
          if not ok then begin
            Printf.printf "wasm_carried: %s: tick %d (inputs %s) differs\n" name n (show ins);
            Printf.printf "  outputs: wasm %s\n           ist  %s\n" (show o) (show o');
            Printf.printf "  adds:    wasm %s\n           ist  %s\n" (show a) (show a');
            Printf.printf "  dels:    wasm %s\n           ist  %s\n" (show d) (show d');
            Printf.printf "  tables:  wasm %s\n           ist  %s\n"
              (match dumped with Some s -> show s | None -> "(dump bailed)") (show (C.ist_db i'));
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

(* strings made in the step's scratch (a concatenation), two string
   columns, two state relations, one of them also fed by the other *)
let made =
  "input  add(id: int, title: str, note: str)\n\
   state  t(id: int, title: str, note: str)\n\
   state  u(title: str)\n\
   output out(id: int, title: str, note: str)\n\
   output names(title: str)\n\
   next t(i, s, n) :- t(i, s, n).\n\
   next t(i, s ++ \"!\", n ++ show(i)) :- add(i, s, n).\n\
   next u(s) :- u(s).\n\
   next u(s) :- add(_, s, _).\n\
   out(i, s, n) :- t(i, s, n).\n\
   names(s) :- u(s).\n"

(* deletions too: the next table is not the carried one *)
let dels =
  "input  add(id: int, title: str)\n\
   input  del(id: int)\n\
   state  t(id: int, title: str)\n\
   output out(id: int, title: str)\n\
   next t(i, s) :- t(i, s), not del(i).\n\
   next t(i, s) :- add(i, s).\n\
   out(i, s) :- t(i, s).\n"

(* integer columns only, with deletions *)
let counts =
  "input  add(id: int, n: int)\n\
   input  del(id: int)\n\
   state  t(id: int, n: int)\n\
   output out(id: int, n: int)\n\
   next t(i, n) :- t(i, n), not del(i).\n\
   next t(i, n) :- add(i, n).\n\
   out(i, n) :- t(i, n).\n"

let title n = String.init (1 + (n * 7 mod 23)) (fun k -> Char.chr (97 + ((n + k) mod 26)))

let () =
  if not Wasmrt.available then print_endline "wasm_carried: built without wasmtime, skipped"
  else if not Gir_hook.enabled then print_endline "wasm_carried: needs OL_GEN"
  else begin
    let adds = List.init 6 (fun n -> [ ("add", [ vi (n + 2); vs (String.make 4 (Char.chr (97 + n))) ]) ]) in
    check "titles" titles [ ("t", [ vi 1; vs "zzzz" ]) ] adds;
    let many = List.init 60 (fun n -> [ ("add", [ vi (1000 - n); vs (title n) ]) ]) in
    check "titles, 60 ticks" titles [] many;
    (* a gap too small for some ticks' strings: those keep the whole arena *)
    Unix.putenv "OL_WASM_GAP" "9";
    check "titles, 9-byte gap" titles [] many;
    (* no gap: every inserting tick keeps the whole arena *)
    Unix.putenv "OL_WASM_GAP" "0";
    check "titles, no gap" titles [] many;
    Unix.putenv "OL_WASM_GAP" "65536";
    (* integer columns only: the module reclaims its tables itself
       (GirWasmReclaim.add_reclaim), here after every step *)
    Unix.putenv "OL_WASM_RECLAIM" "0";
    let before = !Girwasm.module_reclaims in
    let evs = List.init 50 (fun n ->
      if n mod 4 = 3 then [ ("del", [ vi (n * 13 mod 50) ]) ]
      else [ ("add", [ vi (n * 13 mod 50); vi (n * 7) ]) ]) in
    check "integer columns, reclaimed in the module every step" counts [ ("t", [ vi 99; vi 1 ]) ] evs;
    if !Girwasm.module_reclaims - before < List.length evs then
      (Printf.printf "wasm_carried: expected an in-module reclaim per step, saw %d\n" (!Girwasm.module_reclaims - before); exit 1);
    (* string columns too ([add_reclaim] takes every flat column): a
       reclaim after every step, in the module *)
    let before = !Girwasm.reclaims and before_m = !Girwasm.module_reclaims in
    check "titles, reclaim every step" titles [] many;
    if !Girwasm.reclaims - before < 60 then (Printf.printf "wasm_carried: expected a reclaim per step, saw %d\n" (!Girwasm.reclaims - before); exit 1);
    if Girwasm.module_reclaim && !Girwasm.module_reclaims - before_m < 60 then
      (Printf.printf "wasm_carried: expected an in-module reclaim per step (strings), saw %d\n" (!Girwasm.module_reclaims - before_m); exit 1);
    let adds3 = List.init 40 (fun n -> [ ("add", [ vi (n * 37 mod 101); vs (title n); vs (title (n + 3)) ]) ]) in
    check "made strings, reclaim every step" made [ ("t", [ vi 500; vs "x"; vs "" ]); ("u", [ vs "w" ]) ] adds3;
    let evs = List.init 50 (fun n -> if n mod 4 = 3 then [ ("del", [ vi (n * 13 mod 50) ]) ] else [ ("add", [ vi (n * 13 mod 50); vs (title n) ]) ]) in
    check "deletions, reclaim every step" dels [ ("t", [ vi 7; vs "" ]) ] evs;
    Unix.putenv "OL_WASM_RECLAIM" "";
    let adds3 = List.init 40 (fun n -> [ ("add", [ vi (n * 37 mod 101); vs (title n); vs (title (n + 3)) ]) ]) in
    check "made strings" made [ ("t", [ vi 500; vs "x"; vs "y" ]); ("u", [ vs "w" ]) ] adds3;
    let evs = List.init 50 (fun n -> if n mod 4 = 3 then [ ("del", [ vi (n * 13 mod 50) ]) ] else [ ("add", [ vi (n * 13 mod 50); vs (title n) ]) ]) in
    check "deletions" dels [] evs;
    (* Replacements that do not change rows should reuse the carried row
       buffer, including strings. A tiny reclaim threshold exposes growth. *)
    Unix.putenv "OL_WASM_RECLAIM" "65536";
    let seed = List.init 160 (fun n -> "t", [vi n; vs (title n)]) in
    let before = !Girwasm.reclaims in
    check "unchanged replacement retained" dels seed (List.init 80 (fun _ -> []));
    if !Girwasm.reclaims <> before then failwith "unchanged replacement grew the carried arena";
    Unix.putenv "OL_WASM_RECLAIM" "";
    let edits = List.concat (List.init 30 (fun n ->
      [["del",[vi (n mod 160)]; "add",[vi (n mod 160);vs ("changed" ^ string_of_int n)]]; []; []])) in
    check "retained table then same-size string replacement" dels seed edits
  end
