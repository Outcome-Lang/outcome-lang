(* Pages of a collected list read through TopK (a kept collect and a window
   of enumerate positions) agree with the reference evaluator on every tick:
   windows at the start, middle and end of the list and past it, a negative
   page, an empty feed, ties and duplicates in the collected values, several
   pages in one tick, and posts changing between pages. A list of a state
   relation whose value determines the row is kept without its rows (and
   patched by writes, its length counted); others with them. A program with
   count, sum and max views beside the page runs both: the views from the
   aggregate stores, the pages from the kept lists. *)
module C = Oc_core
let check b msg = if not b then failwith ("topk_pages: " ^ msg)
let require = function Some x -> x | None -> failwith "topk_pages: tick bailed"
let v n = C.VInt (Z.of_int n)
let s x = C.VStr x
let rng = Random.State.make [| 22817; 4 |]
let pick n = Random.State.int rng n

(* newest first; a page is 20 positions (bench/apps/feed.ol) *)
let feed = {|
input page(rid: int, number: int)
input publish(rid: int, pid: int, at: int, title: str)
input retract(rid: int, pid: int)
output entry(rid: int, rank: int, pid: int, title: str)
state post(pid: int, at: int, title: str) { key pid. }
view newest(rid: int, rows: list<(int, int, str)>)
newest(r, collect((0 - t, p, s))) :- page(r, _), post(p, t, s).
entry(r, k, p, s) :- page(r, g), newest(r, xs), (k, o, p, s) in enumerate(xs),
  k >= 20 * g, k < 20 * g + 20.
next post(p, t, s) :- publish(_, p, t, s), not post(p, _, _).
next post(p, t, s) :- post(p, t, s), not retract(_, p).
|}

(* the collected value is not the whole fact: equal times are one element
   (duplicates), and the window has an inclusive upper bound *)
let times = {|
input page(rid: int, start: int)
input publish(rid: int, pid: int, at: int, title: str)
input retract(rid: int, pid: int)
output slot(rid: int, rank: int, at: int)
output first_of(rid: int, n: int)
state post(pid: int, at: int, title: str) { key pid. }
view ts(rid: int, rows: list<int>)
ts(r, collect(t)) :- page(r, _), post(_, t, _).
slot(r, k, t) :- page(r, g), ts(r, xs), (k, t) in enumerate(xs), k >= g, k <= g + 2.
view many(rid: int, rows: list<(int, int)>)
many(r, collect((t, p))) :- page(r, _), post(p, t, _).
first_of(r, k) :- page(r, g), many(r, xs), (k, a, b) in enumerate(xs), g <= k, k < g + 1, a >= 0, b >= 0.
next post(p, t, s) :- publish(_, p, t, s), not post(p, _, _).
next post(p, t, s) :- post(p, t, s), not retract(_, p).
|}

(* the feed with aggregates beside the page (count, sum and max over the
   posts, one looked up by group): the aggregate stores serve them on the
   same ticks as the kept lists serve the pages (TopK.citick_go_aggtk) *)
let counted = feed ^ {|
output counts(rid: int, at: int, n: int)
output top(rid: int, at: int, total: int)
view per_time(at: int, n: int)
per_time(t, count()) :- post(_, t, _).
view newest_at(at: int)
newest_at(max(t)) :- post(_, t, _).
view total_at(t: int)
total_at(sum(t)) :- post(_, t, _).
counts(r, t, n) :- page(r, g), t = 10 * g, per_time(t, n).
top(r, t, s) :- page(r, _), newest_at(t), total_at(s).
|}

let step i ins = let (((st,a),d),o) = require (C.ist_tick i ins) in st,a,d,o

(* the kept lists of state relations (no rows) and the others (with rows) *)
let tk_lists i =
  let tk = i.C.ist_topk in
  List.map (fun ((_, _), d) -> match Lazy.force d with C.DScoll c -> c.C.sc_kl.C.kl_val) tk.C.tk_state,
  List.map (fun ((_, _), d) -> match Lazy.force d with C.DColl c -> c.C.co_val) tk.C.tk_colls

let colls i = let a, b = tk_lists i in a @ b

(* oldest first: a newest post goes to the end of the list, and pages near
   and past the end read the length the writes counted *)
let oldest = {|
input page(rid: int, number: int)
input publish(rid: int, pid: int, at: int, title: str)
input retract(rid: int, pid: int)
output entry(rid: int, rank: int, pid: int, title: str)
state post(pid: int, at: int, title: str) { key pid. }
view oldest(rid: int, rows: list<(int, int, str)>)
oldest(r, collect((t, p, s))) :- page(r, _), post(p, t, s).
entry(r, k, p, s) :- page(r, g), oldest(r, xs), (k, o, p, s) in enumerate(xs),
  k >= 5 * g, k < 5 * g + 5.
next post(p, t, s) :- publish(_, p, t, s), not post(p, _, _).
next post(p, t, s) :- post(p, t, s), not retract(_, p).
|}

let run ?(stores = false) name source pages patched stated =
  Elab.proving := false;
  let p = (Elab.compile source).Elab.prog in
  check ((C.tk_init (C.icplan_of (C.cplan_of p))).C.tk_heads <> []) (name ^ ": no enumerated collect recognized");
  let post pid at = "post", [v pid; v at; s (Printf.sprintf "t%d" pid)] in
  let seed = C.norm (List.init 45 (fun k -> post k (10 * (k mod 15)))) in
  let reference = ref seed and state = ref (C.ist_new 1000 p seed) and rid = ref 0 and used = ref false in
  (* stores that served their stratum (their head's rows listed from them) *)
  let served = ref 0 in
  let apply ins =
    incr rid;
    let ins = C.norm ins in
    let before = !reference in
    let next, want = require (C.tick 1000 p before ins) in
    let st, a, d, out = step !state ins in
    check (out = want) (name ^ ": outputs differ from the reference");
    check (C.ist_db st = next) (name ^ ": next state differs from the reference");
    check (a = C.fresh next before && d = C.fresh before next) (name ^ ": delta");
    let sl, cl = tk_lists st in
    check (List.length sl <= 4 && List.length cl <= 4) (name ^ ": kept lists");
    check (stated || sl = []) (name ^ ": a list kept without rows whose value does not determine the row");
    if (if stated then sl else cl) <> [] then used := true;
    List.iter (fun e -> if e.C.ae_async <> None then incr served) st.C.ist_agg.C.ac_entries;
    reference := next; state := st in
  let page g = apply ["page", [v !rid; v g]] in
  let publish pid at = apply ["publish", [v !rid; v pid; v at; s (Printf.sprintf "t%d" pid)]] in
  let retract pid = apply ["retract", [v !rid; v pid]] in
  (* windows at the start, middle and end, past the end, a negative page *)
  List.iter page pages;
  check !used (name ^ ": the kept collect was never used");
  (* writes between pages near the end and past it *)
  publish 600 5; page 9; page 8; retract 600; page 9; page 8; publish 601 200000; page 9; page 10;
  publish 602 (-5); publish 603 7; page 0; page 9; retract 0; retract 44; page 9; page 8; retract 601; page 0;
  (* an unchanged feed reuses the kept list *)
  let before = colls !state in
  page 0;
  (match before, colls !state with
   | c :: _, d :: _ -> check (c == d) (name ^ ": unchanged rows rebuilt the list")
   | _ -> check false (name ^ ": list not kept"));
  (* a newest post: a list whose value determines the row follows the
     write (one new cell in front of the same list); otherwise the next page
     finds other rows and builds it again *)
  let before = colls !state in
  publish 500 100000;
  (match before, colls !state with
   | c :: _, d :: _ when patched ->
       check (match d with C.VCons (_, rest) -> rest == c | _ -> false) (name ^ ": write did not patch the list")
   | _ when not patched -> ()
   | _ -> check false (name ^ ": kept list after a write"));
  page 0; page 0; retract 500;
  page 0;
  (* posts changing between pages, ties in the time *)
  publish 100 0; page 0; page 1; retract 100; page 0;
  publish 101 1000; publish 102 1000; page 0; retract 3; page 2; page 0;
  (* several pages in one tick *)
  apply ["page", [v 900; v 0]; "page", [v 901; v 1]];
  (* random commands *)
  for _ = 1 to 250 do
    match pick 4 with
    | 0 -> publish (pick 120) (10 * pick 12)
    | 1 -> retract (pick 120)
    | _ -> page (pick 5 - 1)
  done;
  (* an empty feed *)
  List.iter (fun (_, xs) -> match xs with pid :: _ -> apply ["retract", [v !rid; pid]] | [] -> ())
    (List.filter (fun (r, _) -> r = "post") !reference);
  check (List.for_all (fun (r, _) -> r <> "post") !reference) (name ^ ": feed not emptied");
  page 0; page 1; publish 7 70; page 0;
  (* a restored state starts with nothing kept and still agrees *)
  let restored = C.ist_with !state !reference in
  check (colls restored = []) (name ^ ": restore kept lists");
  state := restored; page 0; page 0;
  if stores && !served = 0 then failwith ("topk_pages: " ^ name ^ ": the aggregate stores never served a stratum")

let () =
  run "feed" feed [0; 1; 2; 3; 4; -1] true true;
  run "times" times [0; 5; 13; 14; 15; 40; -2] false false;
  run "oldest" oldest [0; 1; 8; 9; 10; -1] false true;
  run ~stores:true "counted" counted [0; 1; 2; 3; 4; -1] true true;
  print_endline "topk_pages: ok"
