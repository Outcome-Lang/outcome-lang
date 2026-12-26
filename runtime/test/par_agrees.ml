(* Parallel ticks agree with serial ones (theories/Parallel.v, Server.drain).

   1. In process: random batches of reads, writes, read-only POSTs and ticks
      that a run-time check rolls back, drained with worker domains and one at
      a time, from the same state with the same rids: the same outcome for
      every tick and the same final state. Batches with a writer in the
      middle are included and counted.
   2. Over HTTP: a server with worker domains, recording its events, gets
      requests from concurrent clients; replaying the recording one tick at a
      time in rid order gives every client exactly the reply it got, and the
      server's SQLite database holds exactly the replay's final state.
   3. Partitions (theories/Partition.v): random runs of bench/rooms.ol's
      messages over several rooms (adds, a global step that makes a room,
      clock ticks that touch every room), drained with worker domains and one
      at a time: the same outputs for every tick and the same final state.
      Ticks brought up to date on the rooms that changed are counted.
   5. Partitions behind HTTP replies: a reply reads one room but has no
      column for it (Partition.proj_head); random requests, as in 3.
   4. The same program over WebSockets: a server with worker domains, and
      concurrent connections in several rooms; replaying its recording one
      tick at a time gives every connection exactly the replies it got.

   usage: par_agrees.exe OL_EXE *)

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

(* ---------- 1. in process ---------- *)

type kind = Get | Add | Noop | Slot

let event rid tag = function
  | Get -> EvHttp (Zint.z_of_int rid, Zint.z_of_int rid, "GET", "/?q=" ^ tag, "", "", [], "")
  | Add -> EvHttp (Zint.z_of_int rid, Zint.z_of_int rid, "POST", "/add", "application/x-www-form-urlencoded", "title=" ^ tag, [], "")
  | Noop -> EvHttp (Zint.z_of_int rid, Zint.z_of_int rid, "POST", "/noop", "", "", [], "")
  | Slot -> EvHttp (Zint.z_of_int rid, Zint.z_of_int rid, "POST", "/slot", "application/x-www-form-urlencoded", "title=" ^ tag, [], "")

(* Runs the events through [Server.drain] (with [pool]) from a fresh state:
   each tick's reply, and the final state. Rids are fixed (far in the future,
   so [next_rid] counts up from there). *)
let drain_all pool kinds =
  let p = Lazy.force program in
  let st = Server.load_state p ~db_path:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := pool;
  let out = ref [] in
  List.iteri
    (fun i k ->
      let rid = Server.next_rid st in
      Server.enqueue st ~what:"" ~rid (event rid (string_of_int i) k) (fun res -> out := (rid, Server.respond rid res) :: !out))
    kinds;
  Server.drain st;
  Server.pool := None;
  (List.rev !out, (Server.db_of st))

let in_process () =
  let pl = Pool.create 4 in
  Random.init 42;
  let pick () = match Random.int 10 with 0 | 1 -> Add | 2 -> Noop | 3 -> Slot | _ -> Get in
  let cases =
    (* the writer in the middle of a batch, and at its ends *)
    [ [ Get; Get; Add; Get; Get ]; [ Add; Get; Get; Get ]; [ Get; Get; Get; Add ]; [ Get; Add; Add; Get; Slot; Slot; Get ] ]
    @ List.init 300 (fun _ -> List.init (1 + Random.int 24) (fun _ -> pick ()))
  in
  let b0 = !Server.batches_n and r0 = !Server.rerun_n in
  let ticks = ref 0 and failed = ref 0 in
  List.iteri
    (fun n kinds ->
      let serial, st1 = drain_all None kinds in
      let par, st2 = drain_all (Some pl) kinds in
      ticks := !ticks + List.length kinds;
      failed := !failed + List.length (List.filter (fun (_, (s, _, _)) -> s = 500) serial);
      if serial <> par || not (db_eqb st1 st2) then begin
        Printf.printf "par_agrees: case %d differs from the serial run\n" n;
        List.iter2
          (fun (r1, (s1, _, b1)) (r2, (s2, _, b2)) ->
            if (r1, s1, b1) <> (r2, s2, b2) then Printf.printf "  rid %d: %d %S\n  vs rid %d: %d %S\n" r1 s1 b1 r2 s2 b2)
          serial par;
        exit 1
      end)
    cases;
  Printf.printf
    "parallel: %d batches of %d ticks (%d rolled back) agree with serial runs, replies and final state; %d batches, %d ticks run again after a writer\n%!"
    (List.length cases) !ticks !failed (!Server.batches_n - b0) (!Server.rerun_n - r0)

(* ---------- 2. over HTTP ---------- *)

let http port meth target body =
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  let req =
    Printf.sprintf "%s %s HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: %d\r\n\r\n%s"
      meth target (String.length body) body
  in
  Server.write_all s req;
  let b = Buffer.create 1024 and chunk = Bytes.create 4096 in
  let rec go () = match Unix.read s chunk 0 4096 with 0 -> () | k -> Buffer.add_subbytes b chunk 0 k; go () in
  go ();
  Unix.close s;
  let all = Buffer.contents b in
  let status = int_of_string (String.sub all 9 3) in
  let body = match Server.find_sub all "\r\n\r\n" with Some i -> String.sub all (i + 4) (String.length all - i - 4) | None -> "" in
  (status, body)

let rec wait_port port n =
  match http port "GET" "/?q=ready" "" with
  | _ -> ()
  | exception _ when n > 0 -> Unix.sleepf 0.1; wait_port port (n - 1)

let tag_of = function
  | EvHttp (_, _, _, target, _, body, _, _) -> (
      match String.index_opt target '=' with
      | Some i -> String.sub target (i + 1) (String.length target - i - 1)
      | None -> (match String.index_opt body '=' with Some i -> String.sub body (i + 1) (String.length body - i - 1) | None -> ""))
  | _ -> ""

let over_http ol =
  let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "par_agrees_%d" (Unix.getpid ())) in
  Unix.mkdir dir 0o755;
  let file = Filename.concat dir "app.ol" and db = Filename.concat dir "app.sqlite" and log = Filename.concat dir "app.log" in
  let oc = open_out_bin file in
  output_string oc prog_src;
  close_out oc;
  let port = 18000 + (Unix.getpid () mod 1000) in
  let srv_log = Filename.concat dir "server.out" in
  let out = Unix.openfile srv_log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o644 in
  let pid =
    Unix.create_process ol
      [| ol; "run"; file; "--port"; string_of_int port; "--db"; db; "--record"; log; "--workers"; "4" |]
      Unix.stdin out out
  in
  wait_port port 200;
  let clients = 8 and each = 60 in
  let work c () =
    Random.init c;
    List.init each (fun i ->
        let tag = Printf.sprintf "c%dn%d" c i in
        match Random.int 10 with
        | 0 -> (tag, http port "POST" "/add" ("title=" ^ tag))
        | 1 -> (tag, http port "POST" "/slot" ("title=" ^ tag))
        | 2 -> (tag, http port "POST" ("/noop?q=" ^ tag) "")
        | _ -> (tag, http port "GET" ("/?q=" ^ tag) ""))
  in
  let ds = List.init clients (fun c -> Domain.spawn (work c)) in
  let got = List.concat_map Domain.join ds in
  Unix.kill pid Sys.sigterm;
  ignore (Unix.waitpid [] pid);
  (* the server's count of batches and of ticks run again *)
  let ic = open_in_bin srv_log in
  let rec stats () =
    match input_line ic with
    | l when String.length l > 22 && String.sub l 0 22 = "parallel ticks: " ^ String.make 0 ' ' ^ "" -> stats ()
    | l -> if Server.find_sub l "batches" <> None then print_endline ("  server: " ^ l); stats ()
    | exception End_of_file -> close_in ic
  in
  stats ();
  (* the same events, one tick at a time, in rid order *)
  let p = Lazy.force program in
  let r = Devtools.load_recording log in
  let st = Server.load_state p ~db_path:None in
  Server.set_db st (add_facts r.Devtools.start []);
  Server.pool := None;
  let replies = Hashtbl.create 1024 in
  (* a client is told that its request failed; why is in the server's log *)
  let logged = Hashtbl.create 64 in
  let ic = open_in_bin srv_log in
  (try
     while true do
       let l = input_line ic in
       if String.starts_with ~prefix:"[request " l then
         match (String.index_opt l ']', Server.find_sub l " failed: ") with
         | Some i, Some j -> Hashtbl.replace logged (int_of_string (String.sub l 9 (i - 9))) (String.sub l (j + 9) (String.length l - j - 9))
         | _ -> ()
     done
   with End_of_file -> close_in ic);
  let why_differs = ref 0 in
  List.iter
    (fun (rid, ev) ->
      Server.enqueue st ~what:"" ~rid ev (fun res ->
          let s, _, b = Server.respond_public ~say:ignore ~what:"" rid res in
          (match (res, Server.respond rid res) with
           | Server.Failed _, (_, _, why) when Hashtbl.find_opt logged rid <> Some (Server.Metrics.one_line why) -> incr why_differs
           | _ -> ());
          Hashtbl.replace replies (tag_of ev) (s, b)))
    r.Devtools.events;
  Server.drain st;
  let bad =
    List.filter (fun (tag, (s, b)) -> match Hashtbl.find_opt replies tag with Some (s', b') -> s <> s' || b <> b' | None -> true) got
  in
  let _, stored, _, _ = Storage.open_db db p in
  let same_state = db_eqb (add_facts stored []) (Server.db_of st) in
  Printf.printf "parallel over HTTP: %d concurrent clients, %d requests: %d replies differ from a serial replay in rid order; stored state %s the replay's (%d facts)\n%!"
    clients (List.length got) (List.length bad) (if same_state then "equals" else "DIFFERS FROM") (List.length (Server.db_of st));
  List.iteri (fun i (tag, (s, b)) -> if i < 5 then Printf.printf "  %s: got %d %S\n" tag s b) bad;
  if !why_differs > 0 then Printf.printf "  %d reasons in the server's log differ from the replay's\n" !why_differs;
  if bad <> [] || not same_state || !why_differs > 0 then exit 1

(* ---------- 3. partitions, in process ---------- *)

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

type rev = Make of string | Enter of int * string | Add of int * string | Clock | Close of int | Idle

(* Runs the events through [Server.drain] from a fresh state: each tick's
   outputs (or why it failed), and the final state. *)
let drain_rooms pool evs =
  let p = Lazy.force rooms in
  let st = Server.load_state p ~db_path:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := pool;
  let out = ref [] in
  List.iter
    (fun e ->
      (* a minute and more without adding: rooms go stale on the next clock *)
      if e = Idle then st.Server.last_rid <- st.Server.last_rid + 61_000
      else begin
        let rid = Server.next_rid st in
        let z = Zint.z_of_int in
        let msg c name vs = EvWsMsg (z rid, z rid, z c, encode name vs) in
        let ev =
          match e with
          | Make r -> msg 1 "make" [ VStr r ]
          | Enter (c, r) -> msg c "enter" [ VStr r ]
          | Add (c, t) -> msg c "add" [ VStr t ]
          | Clock -> EvClock (z rid, z rid)
          | Close c -> EvWsClose (z rid, z rid, z c)
          | Idle -> assert false
        in
        Server.enqueue st ~what:"" ~rid ev (fun res ->
            let shown =
              match res with
              | Server.Committed o -> List.sort compare (List.map Zint.show_fact (Server.mine rid o))
              | Server.Failed m -> [ "failed: " ^ m ]
            in
            out := (rid, shown) :: !out)
      end)
    evs;
  Server.drain st;
  Server.pool := None;
  (List.rev !out, (Server.db_of st))

let partitioned () =
  let pl = Pool.create 4 in
  Random.init 7;
  let room () = Printf.sprintf "r%d" (Random.int 6) in
  let conn () = 2 + Random.int 12 in
  let pick () =
    match Random.int 40 with
    | 0 -> Make (room ())
    | 1 | 2 -> Enter (conn (), room ())
    | 3 -> Clock
    | 4 -> Close (conn ())
    | 5 -> Idle
    | n -> Add (conn (), Printf.sprintf "t%d" n)
  in
  (* rooms and members first, so that most ticks are adds in different rooms *)
  let setup = List.init 6 (fun i -> Make (Printf.sprintf "r%d" i)) @ List.init 12 (fun c -> Enter (c + 2, Printf.sprintf "r%d" (c mod 6))) in
  let cases =
    [ setup @ [ Add (2, "a"); Add (3, "b"); Add (2, "c"); Add (4, "d"); Clock; Add (5, "e") ] ]
    @ List.init 200 (fun _ -> setup @ List.init (1 + Random.int 40) (fun _ -> pick ()))
  in
  let b0 = !Server.batches_n and pa0 = !Server.patched_n and r0 = !Server.rerun_n in
  let ticks = ref 0 in
  List.iteri
    (fun n evs ->
      let serial, st1 = drain_rooms None evs in
      let par, st2 = drain_rooms (Some pl) evs in
      ticks := !ticks + List.length serial;
      if serial <> par || not (db_eqb st1 st2) then begin
        Printf.printf "partitions: case %d differs from the serial run%s\n" n (if db_eqb st1 st2 then "" else " (final state too)");
        List.iter2
          (fun (r1, a) (r2, b) ->
            if (r1, a) <> (r2, b) then
              Printf.printf "  rid %d: %s\n  vs rid %d: %s\n" r1 (String.concat " " a) r2 (String.concat " " b))
          serial par;
        exit 1
      end)
    cases;
  Printf.printf
    "partitions: %d runs of %d ticks (adds in 6 rooms, makes, enters, clocks, closes) agree with serial runs, outputs and final state; %d batches, %d ticks brought up to date on the rooms that changed, %d run again\n%!"
    (List.length cases) !ticks (!Server.batches_n - b0) (!Server.patched_n - pa0) (!Server.rerun_n - r0)

(* ---------- 3b. two groups of partitions, in process ---------- *)

(* examples/arena/arena.ol: players partitioned by connection, lobbies by
   lobby, independently *)
let arena_file =
  let rec up d n = if n = 0 then d else up (Filename.dirname d) (n - 1) in
  (* the test runs in runtime/_build/default/test *)
  Filename.concat (up (Sys.getcwd ()) 4) "examples/arena/arena.ol"

let arena = lazy (Elab.compile ~file:arena_file (Elab.read_text arena_file))

type aev = Name of int * string | Open of string | Say of int * string * string | Leave of int

let drain_arena pool evs =
  let p = Lazy.force arena in
  let st = Server.load_state p ~db_path:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := pool;
  let out = ref [] in
  List.iter
    (fun e ->
      let rid = Server.next_rid st in
      let z = Zint.z_of_int in
      let msg c name vs = EvWsMsg (z rid, z rid, z c, encode name vs) in
      let ev =
        match e with
        | Name (c, n) -> msg c "name" [ VStr n ]
        | Open l -> msg 1 "open" [ VStr l ]
        | Say (c, l, t) -> msg c "say" [ VStr l; VStr t ]
        | Leave c -> EvWsClose (z rid, z rid, z c)
      in
      Server.enqueue st ~what:"" ~rid ev (fun res ->
          let shown =
            match res with
            | Server.Committed o -> List.sort compare (List.map Zint.show_fact (Server.mine rid o))
            | Server.Failed m -> [ "failed: " ^ m ]
          in
          out := (rid, shown) :: !out))
    evs;
  Server.drain st;
  Server.pool := None;
  (List.rev !out, Server.db_of st)

let two_groups () =
  let pl = Pool.create 4 in
  Random.init 11;
  let lobby () = Printf.sprintf "l%d" (Random.int 5) in
  let conn () = 2 + Random.int 10 in
  let pick () =
    match Random.int 12 with
    | 0 -> Open (lobby ())
    | 1 -> Leave (conn ())
    | 2 | 3 | 4 -> Name (conn (), if Random.int 8 = 0 then "" else Printf.sprintf "p%d" (Random.int 100))
    | n -> Say (conn (), lobby (), Printf.sprintf "t%d" n)
  in
  let setup = List.init 5 (fun i -> Open (Printf.sprintf "l%d" i)) in
  let cases = List.init 200 (fun _ -> setup @ List.init (1 + Random.int 40) (fun _ -> pick ())) in
  let b0 = !Server.batches_n and pa0 = !Server.patched_n and r0 = !Server.rerun_n in
  let ticks = ref 0 in
  List.iteri
    (fun n evs ->
      let serial, st1 = drain_arena None evs in
      let par, st2 = drain_arena (Some pl) evs in
      ticks := !ticks + List.length serial;
      if serial <> par || not (db_eqb st1 st2) then begin
        Printf.printf "two partition groups: case %d differs from the serial run%s\n" n (if db_eqb st1 st2 then "" else " (final state too)");
        List.iter2
          (fun (r1, a) (r2, b) ->
            if (r1, a) <> (r2, b) then
              Printf.printf "  rid %d: %s\n  vs rid %d: %s\n" r1 (String.concat " " a) r2 (String.concat " " b))
          serial par;
        exit 1
      end)
    cases;
  Printf.printf
    "two partition groups (players by conn, lobbies by lobby): %d runs of %d ticks agree with serial runs, outputs and final state; %d batches, %d ticks brought up to date, %d run again\n%!"
    (List.length cases) !ticks (!Server.batches_n - b0) (!Server.patched_n - pa0) (!Server.rerun_n - r0)

(* ---------- 4. partitions over WebSockets ---------- *)

type wsc = { fd : Unix.file_descr; mutable wbuf : string }

let ws_connect port =
  let s = Unix.socket Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.connect s (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  Server.write_all s
    "GET / HTTP/1.1\r\nHost: x\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n";
  let w = { fd = s; wbuf = "" } and chunk = Bytes.create 4096 in
  let rec head () =
    match Server.find_sub w.wbuf "\r\n\r\n" with
    | Some i -> w.wbuf <- String.sub w.wbuf (i + 4) (String.length w.wbuf - i - 4)
    | None -> (
        match Unix.read s chunk 0 4096 with
        | 0 -> failwith "handshake"
        | k -> w.wbuf <- w.wbuf ^ Bytes.sub_string chunk 0 k; head ())
  in
  head ();
  w

let ws_send w text =
  let len = String.length text in
  assert (len < 126);
  Server.write_all w.fd (String.make 1 '\x81' ^ String.make 1 (Char.chr (0x80 lor len)) ^ "\000\000\000\000" ^ text)

let rec ws_recv w =
  let n = String.length w.wbuf in
  if n >= 2 && n >= 2 + (Char.code w.wbuf.[1] land 0x7F) then begin
    let len = Char.code w.wbuf.[1] land 0x7F in
    let text = String.sub w.wbuf 2 len in
    w.wbuf <- String.sub w.wbuf (2 + len) (n - 2 - len);
    text
  end
  else
    let chunk = Bytes.create 4096 in
    match Unix.read w.fd chunk 0 4096 with
    | 0 -> failwith "closed"
    | k -> w.wbuf <- w.wbuf ^ Bytes.sub_string chunk 0 k; ws_recv w

let rooms_over_ws ol =
  let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "par_rooms_%d" (Unix.getpid ())) in
  Unix.mkdir dir 0o755;
  let file = Filename.concat dir "rooms.ol" and log = Filename.concat dir "rooms.log" in
  let oc = open_out_bin file in
  output_string oc rooms_src;
  close_out oc;
  let port = 19000 + (Unix.getpid () mod 1000) in
  let srv_log = Filename.concat dir "server.out" in
  let out = Unix.openfile srv_log [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o644 in
  let pid =
    Unix.create_process ol [| ol; "run"; file; "--port"; string_of_int port; "--record"; log; "--workers"; "4" |] Unix.stdin out out
  in
  wait_port port 200;
  let nrooms = 6 and conns = 12 and each = 50 in
  let room c = Printf.sprintf "r%d" (c mod nrooms) in
  let msg name args = encode name (List.map (fun a -> VStr a) args) in
  let ws = Array.init conns (fun _ -> ws_connect port) in
  for c = 0 to nrooms - 1 do
    ws_send ws.(c) (msg "make" [ room c ]);
    ignore (ws_recv ws.(c))
  done;
  Array.iteri (fun c w -> ws_send w (msg "enter" [ room c ])) ws;
  let work c () =
    List.init each (fun i ->
        let text = msg "add" [ Printf.sprintf "c%dn%d" c i ] in
        ws_send ws.(c) text;
        (text, ws_recv ws.(c)))
  in
  let got = List.concat_map Domain.join (List.init conns (fun c -> Domain.spawn (work c))) in
  Unix.kill pid Sys.sigterm;
  ignore (Unix.waitpid [] pid);
  let ic = open_in_bin srv_log in
  let rec stats () =
    match input_line ic with
    | l -> if Server.find_sub l "batches" <> None then print_endline ("  server: " ^ l); stats ()
    | exception End_of_file -> close_in ic
  in
  stats ();
  (* the same events, one tick at a time, in rid order *)
  let p = Lazy.force rooms in
  let r = Devtools.load_recording log in
  let st = Server.load_state p ~db_path:None in
  Server.set_db st (add_facts r.Devtools.start []);
  Server.pool := None;
  let sent = Hashtbl.create 1024 in
  List.iter
    (fun (rid, ev) ->
      Server.enqueue st ~what:"" ~rid ev (fun res ->
          match (ev, res) with
          | EvWsMsg (_, _, _, text), Server.Committed o ->
              List.iter
                (fun (name, vs) ->
                  match vs with
                  | _ :: _ :: fields when List.mem_assoc name p.Elab.msgs_out -> Hashtbl.add sent text (encode name fields)
                  | _ -> ())
                (Server.mine rid o)
          | _ -> ()))
    r.Devtools.events;
  Server.drain st;
  let bad = List.filter (fun (text, reply) -> Hashtbl.find_all sent text <> [ reply ]) got in
  Printf.printf "partitions over WebSockets: %d connections in %d rooms, %d messages: %d replies differ from a serial replay in rid order\n%!"
    conns nrooms (List.length got) (List.length bad);
  List.iteri (fun i (t, rp) -> if i < 5 then Printf.printf "  %s: got %s\n" t rp) bad;
  if bad <> [] then exit 1

(* ---------- 5. partitions behind HTTP replies ---------- *)

(* Rooms of notes over HTTP: the reply to GET /r/ROOM reads one room, but a
   response has no column for it (an output made from one partition without
   naming it: Partition.proj_head). A global counter changes on POST /count. *)
let http_rooms_src =
  {|
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
state  note(room: str, id: int, text: str)
state  hits(n: int)

partition note by room.

init hits(0).

view room_of(rid: int, room: str)
room_of(rid, r) :- request(rid, _, _), segment(rid, 0, "r"), segment(rid, 1, r).

view listing(rid: int, room: str, rows: list<str>)
listing(rid, r, collect(t)) :- room_of(rid, r), request(rid, "GET", _), note(r, _, t).
response(rid, 200, "text/plain", join(rows)) :- listing(rid, r, rows).
response(rid, 200, "text/plain", "none") :- room_of(rid, r), request(rid, "GET", _), not listing(rid, r, _).

view cleared(room: str)
cleared(r) :- room_of(rid, r), request(rid, "POST", _), form(rid, "clear", _).
next note(r, rid, t) :- room_of(rid, r), request(rid, "POST", _), form(rid, "text", t).
next note(r, i, t) :- note(r, i, t), not cleared(r).
redirect(rid, "/") :- request(rid, "POST", _).

view counting(rid: int)
counting(rid) :- request(rid, "POST", "/count").
next hits(n + 1) :- hits(n), counting(_).
next hits(n) :- hits(n), not counting(_).
response(rid, 200, "text/plain", show(n)) :- request(rid, "GET", "/count"), hits(n).
|}

let http_rooms = lazy (Elab.compile ~file:"http_rooms.ol" http_rooms_src)

type hev = Get of string | Post of string * string | Clear of string | Count | Counted

let drain_http_rooms pool evs =
  let p = Lazy.force http_rooms in
  let st = Server.load_state p ~db_path:None in
  st.Server.last_rid <- 10_000_000_000_000;
  Server.pool := pool;
  let out = ref [] in
  List.iter
    (fun e ->
      let rid = Server.next_rid st in
      let z = Zint.z_of_int rid in
      let form = "application/x-www-form-urlencoded" in
      let ev =
        match e with
        | Get r -> EvHttp (z, z, "GET", "/r/" ^ r, "", "", [], "")
        | Post (r, t) -> EvHttp (z, z, "POST", "/r/" ^ r, form, "text=" ^ t, [], "")
        | Clear r -> EvHttp (z, z, "POST", "/r/" ^ r, form, "clear=1", [], "")
        | Count -> EvHttp (z, z, "POST", "/count", "", "", [], "")
        | Counted -> EvHttp (z, z, "GET", "/count", "", "", [], "")
      in
      Server.enqueue st ~what:"" ~rid ev (fun res -> out := (rid, Server.respond rid res) :: !out))
    evs;
  Server.drain st;
  Server.pool := None;
  (List.rev !out, (Server.db_of st))

let partitioned_http () =
  let p = Lazy.force http_rooms in
  if not (proj_head p.Elab.pspec p.Elab.prog "response") then begin
    print_endline "partitions behind HTTP replies: response is not an output made from one partition";
    exit 1
  end;
  let pl = Pool.create 4 in
  Random.init 11;
  let room () = Printf.sprintf "r%d" (Random.int 5) in
  let pick n =
    match Random.int 20 with
    | 0 -> Count
    | 1 -> Counted
    | 2 -> Clear (room ())
    | 3 | 4 | 5 | 6 | 7 | 8 -> Post (room (), Printf.sprintf "t%d" n)
    | _ -> Get (room ())
  in
  let cases = List.init 200 (fun _ -> List.init (1 + Random.int 40) pick) in
  let pa0 = !Server.patched_n and r0 = !Server.rerun_n in
  let ticks = ref 0 in
  List.iteri
    (fun n evs ->
      let serial, st1 = drain_http_rooms None evs in
      let par, st2 = drain_http_rooms (Some pl) evs in
      ticks := !ticks + List.length serial;
      if serial <> par || not (db_eqb st1 st2) then begin
        Printf.printf "partitions behind HTTP replies: case %d differs from the serial run\n" n;
        List.iter2
          (fun (r1, (s1, _, b1)) (r2, (s2, _, b2)) ->
            if (r1, s1, b1) <> (r2, s2, b2) then Printf.printf "  rid %d: %d %S\n  vs rid %d: %d %S\n" r1 s1 b1 r2 s2 b2)
          serial par;
        exit 1
      end)
    cases;
  Printf.printf
    "partitions behind HTTP replies: %d runs of %d requests in 5 rooms agree with serial runs, replies and final state; %d ticks brought up to date on the rooms that changed, %d run again\n%!"
    (List.length cases) !ticks (!Server.patched_n - pa0) (!Server.rerun_n - r0)

let () =
  Server.quiet := true;
  (* full batches, so that more ticks are brought up to date or run again *)
  Server.adaptive := false;
  in_process ();
  partitioned ();
  two_groups ();
  partitioned_http ();
  if Array.length Sys.argv > 1 then begin
    over_http Sys.argv.(1);
    rooms_over_ws Sys.argv.(1)
  end
