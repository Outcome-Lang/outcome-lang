// The voxel world's client, written as outcomes.
//
// It runs in the browser on the same verified core as the server (ol.js).
// The page's JavaScript only draws and reads the mouse and keyboard: it hands
// this program what the player did (join, dig, place, move, say) and the
// server's messages, and draws what the program's state says.

// ---------- the protocol (checked against the server's at compile time) ----------

to server hello(name: str).
to server move(x: int, y: int, z: int, yaw: int, pitch: int).
to server set(x: int, y: int, z: int, kind: int).
to server chat(text: str).

from server you(me: int).
from server here(who: int, name: str).
from server arrived(who: int, name: str).
from server left(who: int).
from server moved(who: int, x: int, y: int, z: int, yaw: int, pitch: int).
from server said(name: str, text: str).

// ---------- what the player does (from the page) ----------

input connected(rid: int)                     // the connection (re)opened
input join(rid: int, name: str)
input dig(rid: int, x: int, y: int, z: int)
input place(rid: int, x: int, y: int, z: int, kind: int)
input moving(rid: int, x: int, y: int, z: int, yaw: int, pitch: int)
input say(rid: int, text: str)

// ---------- what the page draws ----------

output reset(rid: int)                        // forget the edits: they are about to be resent
output ready(rid: int, me: int)               // in the game: draw the whole world
output line(rid: int, text: str)              // a line for the chat log

state name(name: str)
state me(id: int)
state other(who: int, name: str)
state at(who: int, x: int, y: int, z: int, yaw: int, pitch: int)

// The server's edits to the world, kept in sync by the platform
// (theories/Replica.v): exactly the server's current cell facts.
shared cell(x: int, y: int, z: int, kind: int)

// ---------- properties: proved by the compiler, for every run ----------

// What this client knows of the world is inside it. Not an assumption: the
// copy is exactly the server's state, and `ol check` proves this from the
// server's own proved property of cell.
always cell(x, y, z, k) =>
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40 && k >= 0 && k <= 8.

// Every request this client makes is one the server accepts (its rules for
// edits, names and chat ask for exactly these), and it only makes requests
// once it is in the game.
always set(rid, x, y, z, k) =>
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40 && k >= 0 && k <= 8 && me(_).
always hello(rid, n) => len(n) >= 1 && len(n) <= 16.
always chat(rid, t) => len(t) >= 1 && len(t) <= 300 && me(_).
always move(rid, x, y, z, yaw, pitch) => me(_).
always name(n) => len(n) >= 1 && len(n) <= 16.

// ---------- joining ----------

next name(n) :- join(_, n), len(n) >= 1, len(n) <= 16.
next name(n) :- name(n), not join(_, _).

hello(rid, n) :- connected(rid), name(n).

// A new connection starts over: the server resends everything.
reset(rid) :- connected(rid).

next me(i) :- you(_, i).
next me(i) :- me(i), not connected(_).
ready(rid, i) :- you(rid, i).

// ---------- the world ----------

fn in_world(x: int, y: int, z: int) =
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40.

set(rid, x, y, z, 0) :- dig(rid, x, y, z), in_world(x, y, z), me(_).
set(rid, x, y, z, k) :- place(rid, x, y, z, k), in_world(x, y, z), k >= 1, k <= 8, me(_).

// ---------- the others ----------

next other(w, n) :- here(_, w, n).
next other(w, n) :- arrived(_, w, n).
next other(w, n) :- other(w, n), not left(_, w), not connected(_).

view moved_now(who: int)
moved_now(w) :- moved(_, w, _, _, _, _, _).

next at(w, x, y, z, a, b) :- moved(_, w, x, y, z, a, b).
next at(w, x, y, z, a, b) :- at(w, x, y, z, a, b), not moved_now(w), not left(_, w), not connected(_).

move(rid, x, y, z, a, b) :- moving(rid, x, y, z, a, b), me(_).

// ---------- chat ----------

chat(rid, t) :- say(rid, t), len(t) >= 1, len(t) <= 300, me(_).

line(rid, "· " ++ n ++ " joined") :- arrived(rid, _, n).
line(rid, "· " ++ n ++ " left") :- left(rid, w), other(w, n).
line(rid, n ++ ": " ++ t) :- said(rid, n, t).
