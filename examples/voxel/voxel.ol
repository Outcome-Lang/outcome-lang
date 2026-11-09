// A multiplayer voxel world, written as outcomes.
//
// The world is a fixed terrain that every client computes the same way, plus
// the edits players make, which are the program's state (stored in SQLite).
// Every WebSocket event is one tick of the verified core: the rules below say
// who is in the game, which edits are allowed, and what each player is told.
//
// Clients and server speak typed messages (declared below with from client /
// to client). Their wire format is proved to round-trip (theories/Protocol.v):
// the facts the rules see are exactly what the client sent, and text that is
// not a well-formed message is not a message at all.

// The browser runs voxel_client.ol on the same verified core (ol.js); the
// compiler checks that the two agree on every message. The client draws the
// page as facts (ol-dom.js): the page below is only a shell with the styles.
// The 3D view is the client's one widget, voxel-view.js.
serve client "voxel_client.ol".

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid).
}
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

input  boot(rid: int)
input  ws_close(rid: int, conn: int)

// ---------- the protocol ----------

from client hello(name: str).
from client move(x: int, y: int, z: int, yaw: int, pitch: int).   // hundredths of a block, thousandths of a radian
from client set(x: int, y: int, z: int, kind: int).                // kind 0 digs
from client chat(text: str).

to client you(me: int).
to client here(who: int, name: str).
to client arrived(who: int, name: str).
to client left(who: int).
to client moved(who: int, x: int, y: int, z: int, yaw: int, pitch: int).
to client said(name: str, text: str).

// Edits to the terrain: KIND 0 is a dug-out block. Every client keeps an
// exact copy (theories/Replica.v): the platform sends the facts when it
// connects and what changed after each tick.
state cell(x: int, y: int, z: int, kind: int) {
  share.
  key x, y, z.
  keep.
}
// Who is connected, by connection.
state player(conn: int, name: str) {
  key conn.
  keep.
}

// ---------- properties: proved by the compiler, for every run ----------

// Every stored edit is inside the editable 96 x 96 world, below the sky
// limit, never on bedrock (y = 0), and a real block kind.
always cell(x, y, z, k) =>
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40 && k >= 0 && k <= 8.

// Names are 1 to 16 bytes.
always player(c, n) => len(n) >= 1 && len(n) <= 16.

// Messages only ever go to players, or to whoever is joining in that tick,
// and say only things that are true of the world.
always you(rid, c, me) => joined(rid, c, _) && me == c.
always here(rid, c, who, name) => joined(rid, c, _) && player(conn: who, ..) && len(name) <= 16.
always arrived(rid, c, who, name) => player(conn: c, ..) && joined(rid, who, _).
always left(rid, c, who) => player(conn: c, ..) && player(conn: who, ..) && c != who.
always moved(rid, c, who, x, y, z, yaw, pitch) => player(conn: c, ..) && player(conn: who, ..) && c != who.
always said(rid, c, name, text) => player(conn: c, ..) && len(name) <= 16 && len(text) >= 1 && len(text) <= 300.

// ---------- across ticks: what can change, and how ----------

// A cell only changes through an accepted edit: every cell of the new state
// was already a cell, or an edit of that very tick made it.
always next cell(x, y, z, k) => cell(x, y, z, k) || edit(_, x, y, z, k).

// Only someone who joined becomes a player, under the name they joined with.
always next player(c, n) => player(c, n) || joined(_, c, n).

// A sign floating over spawn, part of the initial world.
init cell(-3, 20, 12, 7). init cell(-3, 21, 12, 7). init cell(-3, 22, 12, 7).
init cell(-3, 23, 12, 7). init cell(-3, 24, 12, 7). init cell(-1, 20, 12, 7).
init cell(-1, 21, 12, 7). init cell(-1, 22, 12, 7). init cell(-1, 23, 12, 7).
init cell(-1, 24, 12, 7). init cell(-2, 20, 12, 7). init cell(-2, 24, 12, 7).
init cell(1, 20, 12, 7). init cell(1, 21, 12, 7). init cell(1, 22, 12, 7).
init cell(1, 23, 12, 7). init cell(1, 24, 12, 7). init cell(2, 20, 12, 7).
init cell(3, 20, 12, 7).

// ---------- joining and leaving ----------

view joined(rid: int, conn: int, name: str)
joined(rid, c, n) :- hello(rid, c, n), len(n) >= 1, len(n) <= 16, not player(conn: c, ..).

// Connections end on close; none survive a restart.
view gone(conn: int)
gone(c) :- ws_close(_, c).
gone(c) :- boot(_), player(conn: c, ..).

add player(c, n) :- joined(_, c, n).
delete player(conn: c, ..) :- gone(c).

// A new player hears who they are and who is here (the world itself is
// shared state, so it needs no messages).
on joined(rid, conn, _) {
  you(rid, conn, conn).
  here(rid, conn, other, name) :- player(other, name).
}

// Everyone else hears about arrivals and departures.
arrived(rid, o, c, n) :- joined(rid, c, n), player(conn: o, ..).
left(rid, o, c) :- ws_close(rid, c), player(conn: c, ..), player(conn: o, ..), o != c.

// ---------- moving ----------

// Positions are relayed, not stored: a client reports where it is often enough.
moved(rid, o, c, x, y, z, yaw, pitch) :-
  move(rid, c, x, y, z, yaw, pitch), player(conn: c, ..), player(conn: o, ..), o != c.

// ---------- building ----------

// The editable world: 96 x 96 columns, bedrock (y = 0) stays.
fn in_world(x: int, y: int, z: int) =
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40.

view edit(rid: int, x: int, y: int, z: int, k: int)
edit(rid, x, y, z, k) :-
  set(rid, c, x, y, z, k), player(conn: c, ..), in_world(x, y, z), k >= 0, k <= 8.

upsert cell(x, y, z, k) :- edit(_, x, y, z, k).

// ---------- chat ----------

said(rid, o, n, t) :- chat(rid, c, t), player(c, n), player(conn: o, ..), len(t) >= 1, len(t) <= 300.

// ---------- the page ----------

response(rid, 200, "text/html; charset=utf-8", client()) :- request(rid, "GET", "/").
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, _, p), p != "/".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, "/"), m != "GET".

fn client() = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>voxels · outcome-lang</title>
<link rel="icon" href="data:,">
<style>
*{box-sizing:border-box}
html,body{margin:0;height:100%;overflow:hidden;background:#9ccfff;font:14px/1.4 ui-sans-serif,system-ui,sans-serif;color:#fff}
canvas{display:block}
main .intro{position:fixed;inset:0;display:flex;align-items:center;justify-content:center;background:rgba(20,32,48,.55);z-index:5}
main .intro .card{background:#1b2230;padding:28px 32px;border-radius:14px;width:min(420px,90vw);box-shadow:0 10px 40px rgba(0,0,0,.35)}
main .intro h1{margin:0 0 4px;font:600 34px/1.1 ui-serif,Georgia,serif}
main .intro p{margin:0 0 16px;color:#a9b6c9}
main .intro .row{display:flex;gap:8px}
main .intro input{flex:1;min-width:0;font:inherit;padding:10px 12px;border-radius:8px;border:1px solid #39465c;background:#0f141d;color:#fff}
main .intro button{font:inherit;font-weight:600;padding:0 18px;border:0;border-radius:8px;background:#7cc39b;color:#0f141d;cursor:pointer}
main .intro .keys{margin:16px 0 0;font-size:12.5px;color:#8695ab}
main .cross{position:fixed;left:50%;top:50%;width:18px;height:18px;margin:-9px 0 0 -9px;pointer-events:none}
main .cross:before,main .cross:after{content:"";position:absolute;background:#fff;mix-blend-mode:difference}
main .cross:before{left:8px;top:0;width:2px;height:18px}main .cross:after{top:8px;left:0;height:2px;width:18px}
main .hotbar{position:fixed;bottom:14px;left:50%;transform:translateX(-50%);display:flex;gap:6px;padding:6px;background:rgba(0,0,0,.35);border-radius:10px}
main .hotbar div{width:40px;height:40px;border-radius:6px;border:2px solid transparent;position:relative}
main .hotbar div.on{border-color:#fff}
main .hotbar span{position:absolute;left:3px;top:1px;font-size:10px;text-shadow:0 1px 2px #000}
main .chat{position:fixed;left:12px;bottom:70px;width:min(420px,70vw)}
main .log div{background:rgba(0,0,0,.35);padding:3px 8px;margin-top:3px;border-radius:5px;width:fit-content;max-width:100%;overflow-wrap:anywhere}
main .chat input{width:100%;margin-top:6px;font:inherit;padding:7px 9px;border-radius:6px;border:0;background:rgba(0,0,0,.6);color:#fff}
main .who{position:fixed;right:12px;top:12px;background:rgba(0,0,0,.35);padding:8px 12px;border-radius:8px;min-width:140px}
main .who b{display:block;font-size:12px;color:#cfe0f5;margin-bottom:4px;font-weight:600}
main .status{position:fixed;left:12px;top:12px;background:rgba(0,0,0,.35);padding:6px 10px;border-radius:8px;font-size:12.5px}
main .fps{position:fixed;left:12px;top:46px;background:rgba(0,0,0,.35);padding:4px 10px;border-radius:8px;font:12px ui-monospace,monospace}
main .fps:empty{display:none}
main .hotbar div[data-click]{cursor:pointer}
</style></head><body>
<div id="app"></div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/three.js/r128/three.min.js"></script>
<script src="/ol.js"></script>
<script src="/ol-dom.js"></script>
</body></html>
""".
