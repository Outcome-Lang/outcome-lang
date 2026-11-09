// Lobbies and players, partitioned independently: a player's ticks
// (renaming, leaving) touch only that player, a lobby's (opening it,
// talking in it) only that lobby, so ticks of different players and
// lobbies run in parallel (theories/Partition.v).
//
// Messages: name(name) renames this connection's player; open(lobby)
// opens a lobby; say(lobby, text) talks in it and answers with how many
// lines it keeps.

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid).
}
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
input  tick(rid: int)
input  ws_msg(rid: int, conn: int, text: str)
input  ws_arg(rid: int, pos: int, arg: str)
input  ws_close(rid: int, conn: int)

from client name(name: str).
from client open(lobby: str).
from client say(lobby: str, text: str).
to client named(name: str).
to client heard(lobby: str, lines: int).
to client nope(why: str).

state player(conn: int, name: str) {
  key conn.
  keep.
  prefer update.
  partition by conn.
}
state lobby(lobby: str, opened: int) {
  key lobby.
  keep.
}
state line(lobby: str, slot: int, text: str) {
  key lobby, slot.
  keep.
}

// Keep this declaration together: a lobby and its ring-buffer lines belong
// to the same partition group. The player group is independent.
partition lobby, line by lobby.

response(rid, 200, "text/plain", "arena: connect over a WebSocket\n") :- request(rid, _, _).

// players
view renaming(conn: int, name: str)
renaming(c, n) :- name(_, c, n), n != "", len(n) <= 24.
upsert player(c, n) :- renaming(c, n).
delete player(conn: c, ..) :- ws_close(_, c).
on name(rid, c, n) {
  named(rid, c, n)                         :- renaming(c, n).
  nope(rid, c, "a name is 1 to 24 bytes") :- not renaming(c, _).
}

// lobbies
add lobby(l, rid) :- open(rid, _, l), l != "".

// a lobby keeps its last 16 lines (a line replaces the one in its slot)
view talking(rid: int, conn: int, lobby: str, text: str)
on say(rid, c, l, t) {
  talking(rid, c, l, t)          :- lobby(l, _), t != "".
  nope(rid, c, "no such lobby") :- not lobby(l, _).
}
view writes(lobby: str, slot: int, text: str)
writes(l, rid % 16, t) :- talking(rid, _, l, t).
upsert line(l, i, t) :- writes(l, i, t).

// the lines the lobby keeps after this one
view kept(lobby: str, slot: int)
kept(l, i) :- line(l, i, _), talking(_, _, l, _).
kept(l, i) :- writes(l, i, _).
view lines(lobby: str, n: int)
lines(l, count()) :- kept(l, _).
heard(rid, c, l, n) :- talking(rid, c, l, _), lines(l, n).
