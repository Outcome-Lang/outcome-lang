// Benchmark app for partitioned state behind HTTP replies: rooms of notes.
// The reply to GET /r/ROOM reads one room, though a response has no column
// for it (theories/Partition.v, proj_head), so requests about different rooms
// run in parallel, reads and writes alike. Used by bench/par_rooms.sh (http
// mode) and, in the same shape, by runtime/test/par_agrees.ml.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
state  note(room: str, id: int, text: str)

partition note by room.

view room_of(rid: int, room: str)
room_of(rid, r) :- request(rid, _, _), segment(rid, 0, "r"), segment(rid, 1, r).

// a room keeps its last 64 notes or so
view listing(rid: int, room: str, rows: list<str>)
listing(rid, r, collect(t)) :- room_of(rid, r), request(rid, "GET", _), note(r, _, t).
response(rid, 200, "text/plain", join(rows)) :- listing(rid, r, rows).
response(rid, 200, "text/plain", "none") :- room_of(rid, r), request(rid, "GET", _), not listing(rid, r, _).
response(rid, 404, "text/plain", "no") :- request(rid, "GET", _), not room_of(rid, _).

view adding(rid: int, room: str, text: str)
adding(rid, r, t) :- room_of(rid, r), request(rid, "POST", _), form(rid, "text", t).
view replaced(room: str, slot: int)
replaced(r, rid % 64) :- adding(rid, r, _).
next note(r, rid % 64, t) :- adding(rid, r, t).
next note(r, i, t) :- note(r, i, t), not replaced(r, i).
redirect(rid, "/") :- request(rid, "POST", _).
