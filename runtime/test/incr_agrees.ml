(* Incremental ticks agree with full ones (OL_INCR, Server.incr_tick,
   IncrState.ist_tick_built): random events through the serial server path
   with and without incremental ticks give the same outcome for every tick
   (outputs, or why it was rolled back) and the same state after every tick,
   with rolled-back ticks, states set back and reloads in between. Programs:
   a todo list whose key check rolls ticks back (as in par_agrees), and
   bench/rooms.ol (keep rules with negation, aggregation, a clock that empties
   idle rooms). *)

open Oc_core
open Olc


let prog_src =
  {|
input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
state  todo(id: int, title: str)
state  slot(n: int, title: str)

checked key slot(n).

fn row(id: int, title: str) = "<li id=\"t" ++ show(id) ++ "\">" ++ escape(title) ++ "</li>".

view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, row(id, t)))) :- request(rid, "GET", "/"), todo(id, t).
view slots(rid: int, rows: list<str>)
slots(rid, collect(show(n) ++ "=" ++ t)) :- request(rid, "GET", "/"), slot(n, t).

fn page(rows: list<(int, str)>) = "<ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>".

response(rid, 200, "text/html", page(rows) ++ join(ss)) :- items(rid, rows), slots(rid, ss).
response(rid, 200, "text/html", page(rows)) :- items(rid, rows), not slots(rid, _).
response(rid, 200, "text/html", join(ss)) :- request(rid, "GET", "/"), not items(rid, _), slots(rid, ss).
response(rid, 200, "text/html", "empty") :- request(rid, "GET", "/"), not items(rid, _), not slots(rid, _).
response(rid, 404, "text/plain", "no") :- request(rid, "GET", p), p != "/".

next todo(id, t) :- todo(id, t).
next todo(rid, t) :- request(rid, "POST", "/add"), form(rid, "title", t).
// a second title for slot 1 breaks its key: the tick is rolled back
next slot(n, t) :- slot(n, t).
next slot(1, t) :- request(rid, "POST", "/slot"), form(rid, "title", t).
redirect(rid, "/") :- request(rid, "POST", _).
|}

let program = lazy (Elab.compile ~file:"par_agrees.ol" prog_src)
(* bench/rooms.ol (a copy): rooms of notes, partitioned by room *)
let rooms_src =
  {|
input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
input  tick(rid: int)
input  clock(rid: int)
input  ws_msg(rid: int, conn: int, text: str)
input  ws_arg(rid: int, pos: int, arg: str)
input  ws_close(rid: int, conn: int)

from client make(room: str).
from client enter(room: str).
from client add(text: str).
to client count(room: str, n: int).
to client nope(room: str, why: str).

state room(room: str, made: int)
state member(conn: int, room: str)
state note(room: str, id: int, text: str)
state stamp(room: str, last: int)
state made_n(n: int)

partition room, member, note, stamp by room.

init made_n(0).

key response(rid).

fn size(xs: list<int>) = fold xs from 0 with (x, n) => n + 1.

response(rid, 200, "text/plain", "rooms") :- request(rid, _, _).

// Making a room: it must not exist yet (in its partition), and the count of
// rooms is global, so these ticks run alone.
view making(room: str, rid: int)
making(r, rid) :- make(rid, _, r), not room(r, _).
next room(r, rid) :- making(r, rid).
next room(r, m) :- room(r, m).
next made_n(n + 1) :- made_n(n), making(_, _).
next made_n(n) :- made_n(n), not make(_, _, _).
next made_n(n) :- made_n(n), make(_, _, r), room(r, _).
nope(rid, c, r, "that room exists") :- make(rid, c, r), room(r, _).
count(rid, c, r, 0) :- making(r, rid), make(rid, c, r).

// Entering a room (one at a time per connection).
view gone(conn: int)
gone(c) :- ws_close(_, c).
view entering(conn: int, room: str)
entering(c, r) :- enter(_, c, r), room(r, _).
next member(c, r) :- entering(c, r).
next member(c, r) :- member(c, r), not gone(c), not enter(_, c, _).
nope(rid, c, r, "no such room") :- enter(rid, c, r), not room(r, _).

// Adding a note, in the sender's room; the reply counts the room's notes.
view adding(rid: int, conn: int, room: str, text: str)
adding(rid, c, r, t) :- add(rid, c, t), member(c, r), t != "".
view notes(room: str, ids: list<int>)
notes(r, collect(i)) :- note(r, i, _).
// A room keeps its last 64 notes or so (a note replaces the one in its slot).
next note(r, rid % 64, t) :- adding(rid, _, r, t).
next note(r, i, t) :- note(r, i, t), not stale(r), not replaced(r, i).
view replaced(room: str, slot: int)
replaced(r, rid % 64) :- adding(rid, _, r, _).
count(rid, c, r, size(ids)) :- adding(rid, c, r, _), notes(r, ids).
count(rid, c, r, 0) :- adding(rid, c, r, _), not notes(r, _).

// A room idle for a minute is emptied, on the clock: one tick, every room.
next stamp(r, rid) :- adding(rid, _, r, _).
next stamp(r, t) :- stamp(r, t), not adding(_, _, r, _), not stale(r).
view stale(room: str)
stale(r) :- clock(t), stamp(r, s), t - s > 60000.
|}

let rooms = lazy (Elab.compile ~file:"rooms.ol" rooms_src)

(* every tick's outcome and the state after it, one tick at a time; now and
   then the state is set back to an earlier one (as dev tools restore it) or
   the program is reloaded (Server.swap), between two ticks *)
let carried = ref 0 and failed_carried = ref 0

let run incr p evs =
  Server.incr_on := incr;
  let st = Server.load_state p ~db_path:None ~import:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := None;
  let out = ref [] in
  let past = ref [] in
  List.iteri
    (fun i mk ->
      past := Server.db_of st :: !past;
      if i mod 37 = 17 then Server.set_db st (List.nth !past 5)
      else if i mod 53 = 29 then Server.swap st ~db_path:None p;
      match mk st with
      | None -> st.Server.last_rid <- st.Server.last_rid + 61_000
      | Some ev ->
          let rid = Server.next_rid st in
          let had = Server.Cur.carried st.Server.cur in
          if incr && had then carried := !carried + 1;
          Server.enqueue st ~what:"" ~rid (ev rid) (fun res ->
              let shown =
                match res with
                | Server.Committed o -> List.sort compare (List.map Zint.show_fact (Server.mine rid o))
                | Server.Failed m ->
                    (* a rolled-back tick leaves the carried state as it was *)
                    if incr && had then begin
                      if not (Server.Cur.carried st.Server.cur) then (Printf.printf "incr_agrees: a rollback dropped the carried state\n"; exit 1);
                      failed_carried := !failed_carried + 1
                    end;
                    [ "failed: " ^ m ]
              in
              out := (shown, List.map Zint.show_fact (Server.db_of st)) :: !out);
          Server.drain st)
    evs;
  Server.incr_on := false;
  List.rev !out

let z = Zint.z_of_int

let todo_events n =
  List.init n (fun i ->
      let tag = string_of_int (Random.int 50) in
      match Random.int 10 with
      | 0 | 1 | 2 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/add", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
      | 3 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/slot", "application/x-www-form-urlencoded", "title=" ^ tag, [], ""))
      | 4 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "POST", "/noop", "", "", [], ""))
      | 5 -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "GET", "/x" ^ string_of_int i, "", "", [], ""))
      | _ -> fun _ -> Some (fun rid -> EvHttp (z rid, z rid, "GET", "/", "", "", [], "")))

let rooms_events n =
  List.init n (fun _ ->
      let room = Printf.sprintf "r%d" (Random.int 5) and c = 2 + Random.int 8 in
      let note = "note" ^ string_of_int (Random.int 100) in
      let msg name vs rid = EvWsMsg (z rid, z rid, z c, encode name vs) in
      match Random.int 30 with
      | 0 | 1 -> fun _ -> Some (msg "make" [ VStr room ])
      | 2 | 3 | 4 -> fun _ -> Some (msg "enter" [ VStr room ])
      | 5 -> fun _ -> Some (fun rid -> EvClock (z rid, z rid))
      | 6 -> fun _ -> Some (fun rid -> EvWsClose (z rid, z rid, z c))
      | 7 -> fun _ -> None
      | _ -> fun _ -> Some (msg "add" [ VStr note ]))

let check name p evs =
  let full = run false p evs and inc = run true p evs in
  let changed = ref 0 in
  ignore (List.fold_left (fun prev (_, s) -> if s <> prev then incr changed; s) [] full);
  if full <> inc then begin
    Printf.printf "incr_agrees: %s: incremental ticks differ from full ones\n" name;
    (try
       List.iteri
         (fun i ((o1, s1), (o2, s2)) ->
           if o1 <> o2 || s1 <> s2 then begin
             Printf.printf "first at tick %d:\n full: %s\n  [%s]\n incr: %s\n  [%s]\n" i (String.concat "; " o1)
               (String.concat "; " s1) (String.concat "; " o2) (String.concat "; " s2);
             raise Exit
           end)
         (List.combine full inc)
     with Exit | Invalid_argument _ -> ());
    exit 1
  end;
  Printf.printf "incr_agrees: %s: %d ticks agree (%d changed the state, %d incremental from a carried state, %d of them rolled back)\n"
    name (List.length full) !changed !carried !failed_carried;
  if !carried = 0 then (Printf.printf "incr_agrees: no tick ran from a carried state\n"; exit 1);
  carried := 0;
  failed_carried := 0

let () =
  Server.quiet := true;
  Random.init 11;
  for _ = 1 to 5 do check "todo" (Lazy.force program) (todo_events 120) done;
  for _ = 1 to 5 do check "rooms" (Lazy.force rooms) (rooms_events 200) done
