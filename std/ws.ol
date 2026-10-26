// std/ws.ol: what a WebSocket server's rules usually start from.
//
//   use "std/ws.ol".
//
// said(rid, conn, what): the message of this tick, by its first word (its
// name, for typed messages). At most one per tick, so rules that react to
// different messages never fire together; write the reaction to a message
// as `..., said(rid, c, "join")` and the checker knows which one it is.
//
// now(t): the time of this tick, in milliseconds (never negative). A tick's
// id (rid) only names it: ids count up, and several ticks can share a time.
//
// conn_closed(conn): a connection that ended this tick. Every connection
// also ends when the server restarts, without a close (see below).

input tick(rid: int)
input time(rid: int, ms: int)
input ws_msg(rid: int, conn: int, text: str)
input ws_arg(rid: int, pos: int, arg: str)
input ws_close(rid: int, conn: int)

view said(rid: int, conn: int, what: str)
said(rid, c, w) :- ws_msg(rid, c, _), ws_arg(rid, 0, w).
key said().

view now(t: int)
now(t) :- time(_, t), t >= 0.
key now().

view conn_closed(conn: int)
conn_closed(c) :- ws_close(_, c).
key conn_closed().

// After a restart no connection is open: a program that keeps state per
// connection clears it on boot, for example
//
//   input boot(rid: int)
//   next at(c, l) :- at(c, l), not conn_closed(c), not boot(_).
