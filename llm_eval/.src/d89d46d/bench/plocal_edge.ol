// Edge cases for ticks on the partitions they may touch (runtime/src/plocal.ml),
// checked against full ticks by runtime/bench/plcheck.ml. Each rule below is
// one way a partition can change, or make an output, without a message
// about it.

use "std/ws.ol".

input  clock(rid: int)

from client mk(l: str).
from client spawn(l: str).
from client enter(l: str).
from client poke().
from client ask(l: str).
from client census().
from client heat(l: str).
to client info(n: int).
to client lobbies(n: int).
to client poked(l: str).

state lob(l: str, n: int)
state cnt(l: str, k: int)
state member(conn: int, l: str)
state quiet_seen(l: str, t: int)
state total(n: int)
state hot(l: str)

partition lob, cnt, member, quiet_seen by l.

init total(0).

fn size(xs: list<str>) = fold xs from 0 with (x, n) => n + 1.

// Made from a message that names no partition's facts: the body is global,
// the head is in partition l. mk also changes the global count; spawn
// does not.
next lob(l, 0) :- mk(_, _, l), len(l) >= 1.
next cnt(l, 0) :- mk(_, _, l), len(l) >= 1.
next lob(l, 0) :- spawn(_, _, l), len(l) >= 1.
next total(n + 1) :- total(n), mk(_, _, _).
next total(n) :- total(n), not mk(_, _, _).

// Changes on every tick, with no input, until it settles (k = 3).
next cnt(l, k + 1) :- cnt(l, k), k < 3.
next cnt(l, k) :- cnt(l, k), k >= 3, not bump(l).
next cnt(l, 0) :- cnt(l, _), bump(l).

// On some ticks only, by the time: reads the tick's id, not a message.
view due(l: str)
due(l) :- now(t), lob(l, n), t % 13 == n % 13.
next lob(l, n + 1) :- due(l), lob(l, n), n < 20.
next lob(l, n) :- lob(l, n), not due(l), n != 99.
next lob(l, n) :- lob(l, n), n >= 20, n != 99.

// Only on ticks without a message: reads the inputs with "not".
next quiet_seen(l, t) :- lob(l, 7), not ws_msg(_, _, _), now(t).
next quiet_seen(l, t) :- quiet_seen(l, t), ws_msg(_, _, _).

// Through a join with the sender's connection.
next member(c, l) :- enter(_, c, l), lob(l, _).
next member(c, l) :- member(c, l), not conn_closed(c), not enter(_, c, _).
view bump(l: str)
bump(l) :- poke(_, c), member(c, l).
poked(rid, c, l) :- poke(rid, c), member(c, l).

// An output made from one partition without naming it.
info(rid, c, n) :- ask(rid, c, l), lob(l, n).

// Reads every partition, on its own message (so those ticks run alone).
view all_lobs(rid: int, ls: list<str>)
all_lobs(rid, collect(l)) :- census(rid, _), lob(l, _).
lobbies(rid, c, size(ls)) :- census(rid, c), all_lobs(rid, ls).

// On the clock, every partition with a member.
next quiet_seen(l, t) :- clock(t), member(_, l).

// A global fact that remakes a partition's fact, but only on ticks without
// a message: the partition is steady in its quiet tick, and changes on a
// message about something else.
next hot(l) :- heat(_, _, l).
next hot(l) :- hot(l).
next lob(l, 99) :- hot(l), not ws_msg(_, _, _).
