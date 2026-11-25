(* Check the experimental GIR generator before going through the registered
   Wasm module. Each runner owns its own carried tables. *)
module C = Oc_core

let source = {|
input put(id: int, account: int, amount: int)
input erase(id: int)
input ask(account: int)
input inspect()
state line(id: int, account: int, amount: int)
view replaced(id: int)
replaced(i) :- put(i, _, _).
replaced(i) :- erase(i).
next line(i, g, a) :- line(i, g, a), not replaced(i).
next line(i, g, a) :- put(i, g, a).
view low(account: int, amount: int)
low(g, min(a)) :- line(_, g, a).
view high(account: int, amount: int)
high(g, max(a)) :- line(_, g, a).
view lines(account: int, n: int)
lines(g, count()) :- line(_,g,_).
view total(account: int, a: int)
total(g, sum(a)) :- line(_,g,a).
view size(n: int)
size(count()) :- line(_,_,_).
output bounds(account: int, low: int, high: int, n: int, total: int)
bounds(g, l, h, n, t) :- ask(g), low(g,l), high(g,h), lines(g,n), total(g,t).
output all_totals(account: int, amount: int)
all_totals(g,t) :- inspect(), total(g,t).
output all_lows(account: int, amount: int)
all_lows(g,l) :- inspect(), low(g,l).
output all_size(n: int)
all_size(n) :- inspect(), size(n).
|}

let fact r xs = r, List.map (fun n -> C.VInt (Z.of_int n)) xs
let need msg = function Some x -> x | None -> failwith msg
let ok = function Ok x -> x | Error msg -> failwith msg
let fuel = 100
let trace =
  let asks = [fact "ask" [0]; fact "ask" [1]; fact "ask" [2]] in
  List.map (fun delta -> C.norm (asks @ delta))
    [[]; [fact "erase" [1]]; [fact "erase" [2]]; [fact "put" [3;1;15]];
     [fact "put" [4;1;15]]; [fact "erase" [3]]; [fact "erase" [4]];
     List.init 86 (fun i -> fact "put" [i+10; i mod 3; i mod 9 - 4]);
     List.init 79 (fun i -> fact "erase" [i+10]); []]

let check kind p code native =
  let run start events =
    let tabs = need (kind ^ " load") (C.genc_load code start) in
    if (Gir_hook.carried (List.map Obj.repr tabs) = Gir_hook.Native_tabs) <> native then
      failwith (kind ^ " used the wrong engine");
    ignore (List.fold_left (fun (s,t) ins ->
      let next,outs = need "reference tick" (C.tick fuel p s ins) in
      let (((t',adds),dels),out) = need (kind ^ " tick") (C.genc_tick code t ins) in
      if not (C.db_eqb outs out && C.db_eqb adds (C.fresh next s) && C.db_eqb dels (C.fresh s next)
              && C.genc_dump code t' = Some next) then failwith (kind ^ " state, delta or answer differs");
      next,t') (start,tabs) events) in
  let seed = C.norm [fact "line" [1;0;-7]; fact "line" [2;0;-7]; fact "line" [3;0;12]] in
  run seed trace;
  run [] trace;
  (* Start with two populated base ranges. Delete both ends of the first
     range and the whole second range in one tick, then change groups.
     Query every group on the next tick to observe each stored answer. *)
  let grouped = C.norm (List.init 48 (fun i -> fact "line" [i; i / 24; (i mod 24) / 2 - 6])) in
  let erases ids = List.map (fun i -> fact "erase" [i]) ids in
  let asks = [fact "ask" [0]; fact "ask" [1]; fact "ask" [2]] in
  run grouped (List.map (fun writes -> C.norm (asks @ writes))
    [[]; erases ([0;1;2;3;4;5;18;19;20;21;22;23] @ List.init 24 ((+) 24)); [];
     [fact "put" [9;0;100]; fact "put" [13;1;-100]; fact "put" [14;1;-100]]; [];
     [fact "erase" [13]; fact "put" [9;1;100]]; []; [fact "erase" [14]]; []]);
  let many = C.norm (List.init 100 (fun g -> fact "line" [g; g; -g])) in
  let reads = [fact "inspect" []; fact "ask" [0]; fact "ask" [50]; fact "ask" [99]] in
  run many (List.map (fun writes -> C.norm (reads @ writes))
    [[]; [fact "put" [99;99;200]]; []; [fact "erase" [50]; fact "put" [500;101;0]]; [];
     List.init 90 (fun g -> fact "put" [g;g;g+1]); []; erases (List.init 100 Fun.id);
     [fact "erase" [500]]; []; [fact "put" [99;99;-99]]; []]);
  run seed [List.hd trace]

(* Check the work on a single replacement independently of wall-clock
   timing. The four grouped bases must survive, and each pending change
   must be confined to the one account. Its count must have no delta. *)
let check_sparse_write stores code =
  let seed = C.norm (List.init 100 (fun g -> fact "line" [g;g;g])) in
  let before = need "load grouped tables" (C.genc_load code seed) in
  let (((after,_),_),_) = need "replace one amount" (C.genc_tick code before [fact "put" [99;99;123]]) in
  let start = List.length before - 6 * List.length stores in
  let rows tabs i = match List.nth tabs i with
    | C.GA0 rs | C.GRef (_,rs) -> rs | _ -> failwith "expected a grouped table" in
  List.iteri (fun i a -> if C.sa_nk a = 1 then begin
    let k = start + 6 * i in
    (* Physical equality detects even a copy with identical contents. *)
    if rows before k != rows after k || rows before (k+1) != rows after (k+1) then
      failwith "single-group update rebuilt a base table";
    let n = match C.sa_fk a with C.FCount _ -> 0 | _ -> 1 in
    List.iter (fun j -> if List.length (rows after (k+j)) <> n then
      failwith "unexpected number of pending group rows") [2;3;4;5]
  end) stores

let () =
  let app = Elab.compile source in
  let p = app.Elab.prog in
  let stores = C.extreme_stores p in
  let extrema = List.filter (fun a -> match C.sa_fk a with
    | C.FMin _ | C.FMax _ -> true | _ -> false) stores in
  if List.length stores <> 5 || List.length extrema <> 2 then failwith "expected grouped and global stores";
  List.iter (fun a -> match a.C.sa_rA.ragg with
    | Some (C.EPair (amount, _)) ->
        let zero = C.EConst (C.VInt Z.zero, C.TInt) in
        let partial = C.EPair (amount, C.EBin (C.ODiv, amount, zero)) in
        let change r = if r = a.sa_rA then {r with C.ragg = Some partial} else r in
        let changed = {p with strata = List.map (List.map change) p.strata} in
        if List.length (C.extreme_stores changed) >= List.length stores then
          failwith "accepted partial contributor identity"
    | _ -> ()) extrema;
  let unsupported = (Elab.compile {|
input ask(g: int)
state line(i: int, g: int, a: int)
state hidden(i: int)
next line(i,g,a) :- line(i,g,a).
next hidden(i) :- hidden(i).
view high(g: int, a: int)
high(g, max(a)) :- line(i,g,a), not hidden(i).
output result(g: int, a: int)
result(g,a) :- ask(g), high(g,a).
|}).Elab.prog in
  if C.gen_extreme false fuel unsupported <> None then failwith "accepted filtered contributors";
  let pages = Girwasm.page_on in
  let code = need "generate extrema GIR" (C.gen_extreme pages fuel p) in
  check_sparse_write stores code;
  check "GIR" p code false;
  if Wasmrt.available then begin
    let prepared = ok (Girwasm.prepare_server p fuel) in
    let k = match prepared with
      | k,_,Some (Girwasm.Extrema _),_ -> k
      | _ -> failwith "expected the ordered-store module" in
    ok (Girwasm.register_prepared prepared);
    check "Wasm" p k true;
    ok (Girwasm.register_server p (Olc.Server.fuel ()));
    let state = Olc.Server.load_state app ~db_path:None in
    let initial = !Olc.Server.Cur.gen_ticks and checked = !Olc.Server.gen_checked in
    List.iter (fun ins -> match Olc.Server.run_tick state ins with
      | Olc.Server.Committed _ -> () | Olc.Server.Failed msg -> failwith msg) trace;
    if !Olc.Server.Cur.gen_ticks - initial <> List.length trace ||
       !Olc.Server.gen_checked - checked <> List.length trace then failwith "server extrema path fell back";
    print_endline "wasm_extrema: grouped extrema, ties, compaction, empty groups and reload agree with tick"
  end
