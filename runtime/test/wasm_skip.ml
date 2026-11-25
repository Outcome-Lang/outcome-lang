(* The skip path's module (OL_WASM_SKIP=1, #295): Girwasm.register_server
   runs the proved composition's module (GirWasmEndToEndW.wasm_compile_w at
   GirOrder.ord_prog p; with OL_WASM_FUSE=1, GirWasmSkipWFused.wasm_compile_wf)
   when it compiles the program, and otherwise falls back to genwo's code at
   the mixed library, saying why (Girwasm.skip_module). For each case: which
   module ran, and the module's ticks (registered under the program's genwo
   code, as the server's KW has them) against ist_tick, fact by fact: each
   tick's outputs, adds and deletes, and the tables (dump) after it. Also:
   on a program both compile, the proved module's bytes are the mixed
   library's (OL_WASM_SAVE). A step of the proved module that traps (an
   integer past the native range): the tick runs on the interpreter, as
   GirServer's [gst_tick] falls back, and the reload after it goes to a new
   instance (#149: Girwasm.fresh_instances), whose ticks agree again. With
   OL_WASM_SKIP=proved (the second run, Girwasm.skip_strict): the proved
   module runs where it compiles, and elsewhere nothing is registered
   (register_server refuses, so the server ticks on the interpreter).
   Wasmtime only (ol-dev:wasmrt); prints the first difference and exits 1. *)

module C = Oc_core

let z = Zint.z_of_int
let vi n = C.VInt (z n)
let vs s = C.VStr s

let show db = String.concat "; " (List.map Zint.show_fact db)

let fuel = 100000

let fail fmt = Printf.ksprintf (fun s -> print_endline ("wasm_skip: " ^ s); exit 1) fmt

let starts s p = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* flat state, a key joined and negated, a constant compared *)
let rooms =
  "input  join(user: str, room: str)\n\
   input  leave(user: str, room: str)\n\
   input  say(user: str, text: str)\n\
   state  member(user: str, room: str)\n\
   output heard(room: str, user: str, text: str)\n\
   output lobby(user: str)\n\
   next member(u, r) :- member(u, r), not leave(u, r).\n\
   next member(u, r) :- join(u, r).\n\
   heard(r, u, t) :- say(u, t), member(u, r).\n\
   lobby(u) :- member(u, \"lobby\").\n"

(* a count and a sum over the state: genw caches them in tables with list
   columns, which the proved composition refuses (#290) *)
let tally =
  "input  ask(rid: int)\n\
   input  add(oid: int, amount: int) { checked key oid. }\n\
   input  close(oid: int)\n\
   output counted(rid: int, open: int, total: int)\n\
   state  line(oid: int, amount: int) { key oid. }\n\
   state  closed(oid: int) { key oid. }\n\
   view   open_lines(n: int)\n\
   open_lines(count()) :- line(o, _), not closed(o).\n\
   view   open_total(t: int)\n\
   open_total(sum(a)) :- line(o, a), not closed(o).\n\
   counted(r, n, t) :- ask(r), open_lines(n), open_total(t).\n\
   next line(o, a) :- line(o, a).\n\
   next line(o, a) :- add(o, a), not line(o, _).\n\
   next closed(o) :- closed(o).\n\
   next closed(o) :- close(o), line(o, _).\n"

(* a flat program the composition compiles whose step traps when a cube
   is past the native (i64) range *)
let cube =
  "input  ask(rid: int, n: int)\n\
   input  put(k: int, v: int)\n\
   state  cell(k: int, v: int)\n\
   output cubed(rid: int, c: int)\n\
   output got(rid: int, v: int)\n\
   next cell(k, v) :- cell(k, v), not put(k, _).\n\
   next cell(k, v) :- put(k, v).\n\
   cubed(r, n * n * n) :- ask(r, n).\n\
   got(r, v) :- ask(r, k), cell(k, v).\n"

(* register the skip path's module for [src] (as the server does), say
   which module ran, and tick it through [evs] against ist_tick. With
   [traps]: a step that bails is taken as a trap (Girwasm.traps must have
   grown); the tick runs on ist_tick alone, and the tables are loaded again
   from its state, which must make a new instance *)
let check ?(traps = false) name src state evs ~want =
  let p = (Elab.compile src).Elab.prog in
  let k = match C.genwo fuel p with Some k -> k | None -> fail "%s: no genwo code" name in
  Girwasm.skip_module := "";
  (match Girwasm.register_server p fuel with Ok () -> () | Error e -> fail "%s: %s" name e);
  let m = !Girwasm.skip_module in
  if not (starts m want) then fail "%s: the skip path ran %S, expected %S..." name m want;
  let state = C.add_facts state [] in
  let tabs = ref (match C.genc_load k state with Some t -> t | None -> fail "%s: load bailed" name) in
  if Gir_hook.carried (List.map Obj.repr !tabs) <> Gir_hook.Native_tabs then fail "%s: the load did not run the module" name;
  let ist = ref (C.ist_new fuel p state) in
  let trapped = ref 0 and t0 = !Girwasm.traps and f0 = !Girwasm.fresh_instances in
  List.iteri
    (fun n ins ->
      let ins = C.add_facts ins [] in
      match (C.genc_tick k !tabs ins, C.ist_tick !ist ins) with
      | None, Some (((i', _), _), _) when traps ->
          if !Girwasm.traps <> t0 + !trapped + 1 then fail "%s: tick %d bailed without a trap" name n;
          incr trapped; ist := i';
          tabs := (match C.genc_load k (C.ist_db i') with Some t -> t | None -> fail "%s: the reload after tick %d bailed" name n);
          if Gir_hook.carried (List.map Obj.repr !tabs) <> Gir_hook.Native_tabs then fail "%s: the reload did not run the module" name
      | Some (((t', a), d), o), Some (((i', a'), d'), o') ->
          if Gir_hook.carried (List.map Obj.repr t') <> Gir_hook.Native_tabs then
            fail "%s: tick %d did not run the module" name n;
          (* with [traps], no dump (as on the server's path): a reload in
             a new instance then comes from the trap alone (a dump also ends
             an instance's life, Girwasm.instantiate_one) *)
          let dumped = if traps then Some (C.ist_db i') else C.genc_dump k t' in
          let ok = C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
                   && (match dumped with Some s -> C.db_eqb s (C.ist_db i') | None -> false) in
          if not ok then begin
            Printf.printf "wasm_skip: %s: tick %d (inputs %s) differs\n" name n (show ins);
            Printf.printf "  outputs: wasm %s\n           ist  %s\n" (show o) (show o');
            Printf.printf "  adds:    wasm %s\n           ist  %s\n" (show a) (show a');
            Printf.printf "  dels:    wasm %s\n           ist  %s\n" (show d) (show d');
            Printf.printf "  tables:  wasm %s\n           ist  %s\n"
              (match dumped with Some s -> show s | None -> "(dump bailed)") (show (C.ist_db i'));
            exit 1
          end;
          tabs := t'; ist := i'
      | None, _ -> fail "%s: tick %d: the Wasm step bailed" name n
      | _, None -> fail "%s: tick %d: ist_tick bailed" name n)
    evs;
  if traps then begin
    if !trapped = 0 then fail "%s: no step trapped" name;
    if !Girwasm.fresh_instances - f0 <> !trapped then
      fail "%s: %d steps trapped, but %d loads made a new instance" name !trapped (!Girwasm.fresh_instances - f0);
    Printf.printf "wasm_skip: %s: %d steps trapped, each reload in a new instance\n" name !trapped
  end;
  Printf.printf "wasm_skip: %s: %s; %d ticks agree\n%!" name m (List.length evs - !trapped)

(* OL_WASM_SKIP=proved: where the composition refuses, nothing registered *)
let refused name src ~want =
  let p = (Elab.compile src).Elab.prog in
  Girwasm.skip_module := "";
  (match Girwasm.register_server p fuel with
   | Ok () -> fail "%s: OL_WASM_SKIP=proved registered %S" name !Girwasm.skip_module
   | Error _ -> ());
  if not (starts !Girwasm.skip_module want) then fail "%s: the skip path said %S, expected %S..." name !Girwasm.skip_module want;
  Printf.printf "wasm_skip: %s: %s\n%!" name !Girwasm.skip_module

let read_file f = In_channel.with_open_bin f In_channel.input_all

let () =
  if not Wasmrt.available then print_endline "wasm_skip: built without wasmtime, skipped"
  else if not (Gir_hook.enabled && Girwasm.skip_on) || Sys.getenv_opt "OL_WASM_LIB" <> None then
    print_endline "wasm_skip: needs OL_GEN and OL_WASM_SKIP=1 (or proved), OL_WASM_LIB unset"
  else begin
    let strict = Girwasm.skip_strict in
    let users = [| "bob"; "alexander-the-great"; "ann"; "zoe-the-longer-name"; "lobby" |] in
    let rms = [| "lobby"; "kitchen"; "the-very-long-room-name"; "x" |] in
    let room_evs = List.init 60 (fun n ->
      let u = users.(n mod 5) and r = rms.(n * 3 mod 4) in
      match n mod 5 with
      | 0 | 1 -> [ ("join", [ vs u; vs r ]) ]
      | 2 -> [ ("say", [ vs u; vs (Printf.sprintf "hello %d" n) ]); ("say", [ vs users.((n + 1) mod 5); vs "hi" ]) ]
      | 3 -> [ ("leave", [ vs u; vs r ]); ("join", [ vs users.((n + 2) mod 5); vs "lobby" ]) ]
      | _ -> []) in
    let room_st = [ ("member", [ vs "carol"; vs "lobby" ]); ("member", [ vs "dave-the-long"; vs "x" ]) ] in
    let tally_evs = List.init 40 (fun n ->
      match n mod 4 with
      | 0 -> [ ("add", [ vi n; vi (n * 3) ]); ("add", [ vi (n + 100); vi 7 ]) ]
      | 1 -> [ ("ask", [ vi n ]) ]
      | 2 -> [ ("close", [ vi (n - 2) ]); ("ask", [ vi n ]) ]
      | _ -> []) in
    let tally_st = [ ("line", [ vi 1000; vi 5 ]); ("closed", [ vi 1000 ]); ("line", [ vi 1001; vi 9 ]) ] in
    let dir = Filename.get_temp_dir_name () in
    let saved v = Filename.concat dir (Printf.sprintf "wasm_skip_%d_%s.wasm" (Unix.getpid ()) v) in
    (* the proved composition, unfused, then fused *)
    Unix.putenv "OL_WASM_SAVE" (saved "proved");
    check "rooms" rooms room_st room_evs ~want:"proved wasm_compile_w (at ord_prog p)";
    Unix.putenv "OL_WASM_SAVE" (saved "unused");
    Unix.putenv "OL_WASM_FUSE" "1";
    check "rooms, fused" rooms room_st room_evs ~want:"proved wasm_compile_wf (at ord_prog p)";
    (* a program the composition refuses: the fallback, and why *)
    if strict then refused "tally, fused" tally ~want:"refused: wasm_compile_wf refuses: "
    else check "tally, fused" tally tally_st tally_evs ~want:"fallback: wasm_compile_wf refuses: ";
    Unix.putenv "OL_WASM_FUSE" "0";
    if strict then refused "tally" tally ~want:"refused: wasm_compile_w refuses: "
    else check "tally" tally tally_st tally_evs ~want:"fallback: wasm_compile_w refuses: ";
    (* the proved module's step trapping: the reload goes to a new instance *)
    let cube_evs = List.init 40 (fun n ->
      match n mod 5 with
      | 0 -> [ ("put", [ vi (n mod 7); vi n ]) ]
      | 1 -> [ ("ask", [ vi n; vi (n mod 7) ]) ]
      | 2 -> [ ("ask", [ vi n; vi 10_000_000 ]); ("put", [ vi 3; vi (n * 11) ]) ]
      | 3 -> [ ("ask", [ vi n; vi 3 ]) ]
      | _ -> []) in
    check ~traps:true "cube" cube [ ("cell", [ vi 3; vi 9 ]) ] cube_evs ~want:"proved wasm_compile_w (at ord_prog p)";
    (* a setting no composition covers (last: OL_WASM_LIB stays set) *)
    Unix.putenv "OL_WASM_SAVE" (saved "mixed");
    Unix.putenv "OL_WASM_LIB" "mixed";
    if strict then begin
      refused "rooms, OL_WASM_LIB=mixed" rooms ~want:"refused: OL_WASM_LIB=mixed";
      List.iter (fun v -> try Sys.remove (saved v) with Sys_error _ -> ()) [ "proved"; "unused"; "mixed" ]
    end else begin
      check "rooms, OL_WASM_LIB=mixed" rooms room_st room_evs ~want:"fallback: OL_WASM_LIB=mixed";
      let a = read_file (saved "proved") and b = read_file (saved "mixed") in
      List.iter (fun v -> try Sys.remove (saved v) with Sys_error _ -> ()) [ "proved"; "unused"; "mixed" ];
      if a <> b then fail "rooms: the proved module (%d bytes) is not the mixed library's (%d bytes)" (String.length a) (String.length b);
      Printf.printf "wasm_skip: rooms: the proved module is the mixed library's, byte for byte (%d bytes)\n" (String.length a)
    end
  end
