// Timers rung by the clock: a test and benchmark app for time-driven ticks
// (runtime/test/incr_agrees.ml has a copy). Each connection arms named
// timers that ring at the first clock tick at or after their deadline;
// each connection's lease runs out on its own; a countdown of every armed
// timer is recomputed on every tick.

input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
input  tick(rid: int)
input  clock(rid: int)
input  ws_msg(rid: int, conn: int, text: str)
input  ws_arg(rid: int, pos: int, arg: str)
input  ws_close(rid: int, conn: int)

from client arm(name: str, after: int).
from client disarm(name: str).
from client renew(ms: int).
to client rang(name: str, late: int).
to client left(name: str, ms: int).
to client leased(until: int).

state timer(name: str, conn: int, due: int)
state rung(name: str, n: int)
state lease(conn: int, until: int)

response(rid, 200, "text/plain", "timers") :- request(rid, _, _).

view now(t: int)
now(t) :- tick(t).

view gone(conn: int)
gone(c) :- ws_close(_, c).

// The timers due on a clock tick: their deadline has passed.
view due(name: str, conn: int, late: int)
due(n, c, t - d) :- clock(t), timer(n, c, d), t >= d.
rang(t, c, n, l) :- clock(t), due(n, c, l).

// Arming a name replaces its timer; a rung, disarmed or closed one is gone.
view arming(name: str, conn: int, due: int)
arming(n, c, t + a) :- arm(t, c, n, a), a >= 0, a <= 100000.
next timer(n, c, d) :- arming(n, c, d).
next timer(n, c, d) :- timer(n, c, d), not due(n, _, _), not disarm(_, _, n), not arming(n, _, _), not gone(c).

// How often each name rang.
next rung(n, 1) :- due(n, _, _), not rung(n, _).
next rung(n, k + 1) :- rung(n, k), due(n, _, _).
next rung(n, k) :- rung(n, k), not due(n, _, _).

// A countdown of every armed timer, as of this tick.
view remaining(name: str, ms: int)
remaining(n, d - t) :- now(t), timer(n, _, d), d > t.

// A lease lasts until its time has passed, unless renewed.
next lease(c, t + m) :- renew(t, c, m), m > 0, m <= 100000.
next lease(c, u) :- lease(c, u), now(t), u > t, not renew(_, c, _), not gone(c).
leased(t, c, t + m) :- renew(t, c, m), m > 0, m <= 100000.
left(t, c, n, ms) :- renew(t, c, _), timer(n, c, _), remaining(n, ms).
