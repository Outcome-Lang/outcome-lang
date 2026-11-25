(* Symbols (OL_WASM_SYMBOLS=1, W8; theories/Symbols.v, SymbolsGir.v): the
   host's [Wasmsym.sg] (an involution, and [Symbols.pack] on strings of
   at most 7 bytes), the analysis's columns on small programs, and the
   renamed program's module (Girwasm.prepare_symbols, registered under the
   program's own genwo code, or genwx's on the bodies as written) against ist_tick, fact by fact: each tick's
   outputs, adds and deletes, and the tables (dump) after it. The module
   part runs with wasmtime only (ol-dev:wasmrt); prints the first
   difference and exits 1. *)

module C = Oc_core

let z = Zint.z_of_int
let vi n = C.VInt (z n)
let vs s = C.VStr s

let show db = String.concat "; " (List.map Zint.show_fact db)

let fuel = 100000

let fail fmt = Printf.ksprintf (fun s -> print_endline ("wasm_symbols: " ^ s); exit 1) fmt

(* [sg] is an involution, and [pack] is the extracted one *)
let check_sg () =
  let t = Wasmsym.create () in
  let strs = [ ""; "a"; "\000"; "\255\255\255\255\255\255\255"; "lobby"; "ABCDE"; "royale"; "1234567";
               "12345678"; "alexander-the-great"; "x\000y"; String.make 40 'q' ] in
  let vals = List.map vs strs @ [ vi 0; vi 1; vi 256; vi 257; vi (-1); vi (-5); vi max_int; C.VBool true; C.VUnit;
                                  C.VPair (vs "a", vi 1) ] in
  List.iter (fun v ->
    let w = Wasmsym.sg t v in
    if Wasmsym.sg t w <> v then fail "sg is not an involution on %s" (Zint.show_value v)) vals;
  List.iter (fun s ->
    if String.length s <= 7 then begin
      if Wasmsym.sg t (vs s) <> C.VInt (C.pack s) then fail "sg %S is not Symbols.pack" s;
      if Wasmsym.pack s <> Big_int_Z.int_of_big_int (C.pack s) then fail "pack %S differs" s
    end) strs;
  (* the integers that stand for nothing are themselves: 257 has digits 0, 1 *)
  if Wasmsym.sg t (vi 257) <> vi 257 then fail "sg 257 is not 257";
  print_endline "wasm_symbols: sg is an involution and packs as Symbols.pack does"

(* a key joined, negated and compared with a constant, users short and
   long, a copied payload *)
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

(* a code the program makes (proved short by its guard), joined with codes
   from the inputs, and a column shown (so not a symbol) *)
let codes =
  "input  mint(n: int)\n\
   input  knock(c: str)\n\
   state  code(c: str, n: int)\n\
   output answered(c: str, n: int)\n\
   output shown(s: str)\n\
   next code(c, n) :- code(c, n).\n\
   next code(c, n) :- mint(n), c = \"R\" ++ show(n), len(c) <= 7.\n\
   answered(c, n) :- knock(c), code(c, n).\n\
   shown(\"code \" ++ show(n)) :- code(_, n).\n"

let cols_of src = C.sym_cols (Elab.compile src).Elab.prog

let check_cols name src want not_want =
  let cs = cols_of src in
  List.iter (fun c -> if not (List.mem c cs) then fail "%s: %s.%d is not a symbol column" name (fst c) (snd c)) want;
  List.iter (fun c -> if List.mem c cs then fail "%s: %s.%d is a symbol column" name (fst c) (snd c)) not_want;
  Printf.printf "wasm_symbols: %s: columns %s\n%!" name
    (String.concat " " (List.map (fun (r, i) -> Printf.sprintf "%s.%d" r i) cs))

(* [prog] ticked through [evs] from [state], through the renamed program's
   module (loaded once, then stepped) and through ist_tick *)
let check ?(order = true) name src state evs =
  let name = if order then name else name ^ " (bodies as written)" in
  let p = (Elab.compile src).Elab.prog in
  let k = match (if order then C.genwo fuel p else C.genwx fuel p) with Some k -> k | None -> fail "%s: no skip code" name in
  (match Result.bind (Girwasm.prepare_symbols ~order p fuel) (fun x -> Girwasm.register_prepared x) with
   | Ok () -> () | Error e -> fail "%s: %s" name e);
  let state = C.add_facts state [] in
  let tabs = ref (match C.genc_load k state with Some t -> t | None -> fail "%s: load bailed" name) in
  if Gir_hook.carried (List.map Obj.repr !tabs) <> Gir_hook.Native_tabs then fail "%s: the load did not run the module" name;
  let ist = ref (C.ist_new fuel p state) in
  List.iteri
    (fun n ins ->
      let ins = C.add_facts ins [] in
      match (C.genc_tick k !tabs ins, C.ist_tick !ist ins) with
      | Some (((t', a), d), o), Some (((i', a'), d'), o') ->
          let dumped = C.genc_dump k t' in
          let ok = C.db_eqb a a' && C.db_eqb d d' && C.db_eqb o o'
                   && (match dumped with Some s -> C.db_eqb s (C.ist_db i') | None -> false) in
          if not ok then begin
            Printf.printf "wasm_symbols: %s: tick %d (inputs %s) differs\n" name n (show ins);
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
  Printf.printf "wasm_symbols: %s: %d ticks agree\n%!" name (List.length evs)

let () =
  check_sg ();
  check_cols "rooms" rooms [ ("member", 0); ("member", 1); ("join", 0); ("heard", 0); ("say", 1) ] [];
  check_cols "codes" codes [ ("code", 0); ("knock", 0); ("answered", 0) ] [ ("shown", 0) ];
  if not Wasmrt.available then print_endline "wasm_symbols: built without wasmtime, module part skipped"
  else if not (Gir_hook.enabled && Girwasm.symbols_on) then print_endline "wasm_symbols: needs OL_GEN, OL_WASM_SKIP=1 and OL_WASM_SYMBOLS=1"
  else begin
    let users = [| "bob"; "alexander-the-great"; "ann"; "zoë-the-longer-name"; "lobby" |] in
    let rms = [| "lobby"; "kitchen"; "the-very-long-room-name"; "x" |] in
    let evs = List.init 60 (fun n ->
      let u = users.(n mod 5) and r = rms.(n * 3 mod 4) in
      match n mod 5 with
      | 0 | 1 -> [ ("join", [ vs u; vs r ]) ]
      | 2 -> [ ("say", [ vs u; vs (Printf.sprintf "hello %d" n) ]); ("say", [ vs users.((n + 1) mod 5); vs "hi" ]) ]
      | 3 -> [ ("leave", [ vs u; vs r ]); ("join", [ vs users.((n + 2) mod 5); vs "lobby" ]) ]
      | _ -> []) in
    let st = [ ("member", [ vs "carol"; vs "lobby" ]); ("member", [ vs "dave-the-long"; vs "x" ]) ] in
    check "rooms" rooms st evs;
    check ~order:false "rooms" rooms st evs;
    let lookup = {|
input seek(k: str)
input retry(k: str)
state entry(k: str, n: int)
next entry(k, n) :- entry(k, n).
view requested(k: str)
requested(k) :- seek(k).
requested(k) :- retry(k).
output hit(k: str, n: int)
hit(k, n) :- entry(k, n), requested(k).
|} in
    let p = (Elab.compile lookup).Elab.prog in
    if C.iord_prog p = C.ord_prog p then fail "expected the derived request to move before the state scan";
    check "derived request" lookup ["entry", [vs "a"; vi 1]; "entry", [vs "b"; vi 2]]
      [[]; ["seek", [vs "b"]]; ["retry", [vs "missing"]]; ["seek", [vs "a"]; "retry", [vs "b"]]; []];
    let evs = List.init 40 (fun n ->
      match n mod 3 with
      | 0 -> [ ("mint", [ vi (n * 7) ]) ]
      | 1 -> [ ("knock", [ vs (Printf.sprintf "R%d" ((n - 1) * 7)) ]); ("knock", [ vs "nobody-home-here" ]) ]
      | _ -> [ ("knock", [ vs "R0" ]); ("mint", [ vi (1000000 + n) ]) ]) in
    check "codes" codes [ ("code", [ vs "R5"; vi 5 ]) ] evs;
    check ~order:false "codes" codes [ ("code", [ vs "R5"; vi 5 ]) ] evs
  end
