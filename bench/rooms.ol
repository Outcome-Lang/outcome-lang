// Benchmark app for partitioned state: rooms of notes over WebSockets.
// Every room is a partition (theories/Partition.v), so messages about
// different rooms are ticks that run in parallel. Making a room checks a
// global counter and runs alone. Used by bench/par.sh (rooms mode) and, in
// the same shape, by runtime/test/par_agrees.ml.

input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
input  tick(rid: int)
input  time(rid: int, ms: int)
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
next stamp(r, t) :- adding(rid, _, r, _), time(rid, t).
next stamp(r, t) :- stamp(r, t), not adding(_, _, r, _), not stale(r).
view stale(room: str)
stale(r) :- clock(c), time(c, t), stamp(r, s), t - s > 60000.
