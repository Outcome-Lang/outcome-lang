// The voxel world's client, written as outcomes.
//
// It runs in the browser on the same verified core as the server (ol.js), and
// draws its whole page as facts (ol-dom.js): the intro, the hotbar, the chat,
// who is online. Only the 3D view is JavaScript, a widget (voxel-view.js) that
// draws the world it is given and reports what the player did in it: dig,
// place, move, pick a block, open the chat.

widget "voxel-view.js".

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

// ---------- what the browser tells it ----------

input connected(rid: int)                              // the connection (re)opened
input now(rid: int, ms: int)
input stored(rid: int, key: str, value: str)
input random(rid: int, hex: str)
input keydown(rid: int, kind: str, key: int, combo: str)
input widget(rid: int, kind: str, key: int, name: str, value: str)
output store(rid: int, key: str, value: str)

// ---------- state ----------

state name(name: str) {
  key ().
}
state me(id: int) {
  key ().
}
state linked(on: int) {  // a connection has opened
  key ().
}
state other(who: int, name: str) {
  key who.
}
state at(who: int, x: int, y: int, z: int, yaw: int, pitch: int) {
  key who.
}
state picked(kind: int) {  // the block in hand
  key ().
}
state chatting(on: int) {  // the chat box is open
  key ().
}
state fps(n: int) {                                   // frames drawn per second, from the 3D view
  key ().
}
state log(id: int, text: str, until: int) {  // a tick's chat lines, until a time
  key id.
}

// The server's edits to the world, kept in sync by the platform
// (theories/Replica.v): exactly the server's current cell facts.
shared cell(x: int, y: int, z: int, kind: int)

// The block kinds: name, top colour and side colour.
view block(k: int, name: str, top: str, side: str) {
  key k.
}
block(1, "grass", "67b04e", "7d6a3e").
block(2, "dirt", "8b6a43", "8b6a43").
block(3, "stone", "8e9196", "8e9196").
block(4, "sand", "e2d39b", "e2d39b").
block(5, "wood", "b48a55", "8e5f33").
block(6, "leaves", "3f8a3c", "3f8a3c").
block(7, "brick", "b4523f", "b4523f").
block(8, "glass", "cfeef7", "cfeef7").
block(9, "bedrock", "3a3b40", "3a3b40").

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
always picked(k) => k >= 1 && k <= 8.

// ---------- reading what the 3D view reports ----------

// the i-th of the space-separated words of s (from 0)
fn word(s: str, i: int) =
  (fold rev(split(s, " ")) from (index: 0, found: "") with (word, acc) =>
    (index: acc.index + 1, found: if acc.index == i then word else acc.found)).found.

view dig(rid: int, x: int, y: int, z: int)
dig(rid, x, y, z) :-
  widget(rid, "world", 0, "dig", v),
  some(x) = int(word(v, 0)), some(y) = int(word(v, 1)), some(z) = int(word(v, 2)).

view place(rid: int, x: int, y: int, z: int)
place(rid, x, y, z) :-
  widget(rid, "world", 0, "place", v),
  some(x) = int(word(v, 0)), some(y) = int(word(v, 1)), some(z) = int(word(v, 2)).

view moving(rid: int, x: int, y: int, z: int, yaw: int, pitch: int)
moving(rid, x, y, z, a, b) :-
  widget(rid, "world", 0, "move", v),
  some(x) = int(word(v, 0)), some(y) = int(word(v, 1)), some(z) = int(word(v, 2)),
  some(a) = int(word(v, 3)), some(b) = int(word(v, 4)).

// ---------- joining ----------

// A name keeps letters, digits, _ and -, and at most 16 of them.
fn name_char(c: str) =
  (byte(c, 0) >= 48 && byte(c, 0) <= 57) || (byte(c, 0) >= 65 && byte(c, 0) <= 90) ||
  (byte(c, 0) >= 97 && byte(c, 0) <= 122) || c == "_" || c == "-".
fn clean(s: str) = slice(join(fold chars(s) from nil<str> with (c, acc) => if name_char(c) then c :: acc else acc), 0, 16).

// The name in the box: the one saved in this browser, or a random one.
view suggested(n: str) {
  key ().
}
suggested(n) :- stored(_, "voxel-name", n).
suggested("player-" ++ slice(h, 0, 4)) :- random(_, h), not stored(_, "voxel-name", _).
suggested("player") :- not random(_, _), not stored(_, "voxel-name", _).

view join(rid: int, name: str)
join(rid, n) :- submitted(rid, "intro", 0), field(rid, "name", raw),
  n = (if clean(raw) == "" then "player" else clean(raw)), len(n) >= 1, len(n) <= 16.
join(rid, "player") :- submitted(rid, "intro", 0), not field(rid, "name", _).

store(rid, "voxel-name", n) :- join(rid, n).

next name(n) :- join(_, n).
next name(n) :- name(n), not join(_, _).

next linked(1) :- connected(_).
next linked(1) :- linked(1).

// Say hello when the connection opens, or on joining over an open one.
hello(rid, n) :- connected(rid), name(n).
hello(rid, n) :- join(rid, n), linked(1), not connected(rid).

next me(i) :- you(_, i).
next me(i) :- me(i), not connected(_), not you(_, _).

// ---------- the world ----------

fn in_world(x: int, y: int, z: int) =
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40.

view hand(k: int) {
  key ().
}
hand(k) :- picked(k).
hand(1) :- not picked(_).

set(rid, x, y, z, 0) :- dig(rid, x, y, z), in_world(x, y, z), me(_).
set(rid, x, y, z, k) :- place(rid, x, y, z), hand(k), in_world(x, y, z), me(_).

// 1 to 8, the wheel, or a click on the hotbar picks a block.
view pick(rid: int, k: int)
pick(rid, k) :- widget(rid, "world", 0, "pick", v), some(k) = int(v), k >= 1, k <= 8.
pick(rid, k) :- click(rid, "slot", k), k >= 1, k <= 8.
view pick_now(k: int)
pick_now(max(k)) :- pick(_, k).
next picked(k) :- pick_now(k), k >= 1, k <= 8.
next picked(k) :- picked(k), not pick_now(_).

// The world's edits, for the 3D view: "x,y,z,k;..." (numbers only).
type CellEdit = (x: int, y: int, z: int, kind: int).
view edits(l: list<CellEdit>) {
  key ().
}
edits(collect((x: x, y: y, z: z, kind: k))) :- cell(x, y, z, k).
view cells(s: str) {
  key ().
}
cells(join(fold l from nil<str> with (c, acc) =>
  (show(c.x) ++ "," ++ show(c.y) ++ "," ++ show(c.z) ++ "," ++ show(c.kind) ++ ";") :: acc)) :- edits(l).
cells("") :- not edits(_).

// The kinds' colours, for the 3D view: "k:top:side;..."
type BlockColor = (kind: int, top: str, side: str).
view kinds(l: list<BlockColor>) {
  key ().
}
kinds(collect((kind: k, top: t, side: s))) :- block(k, _, t, s).
view palette(s: str) {
  key ().
}
palette(join(fold l from nil<str> with (b, acc) => (show(b.kind) ++ ":" ++ b.top ++ ":" ++ b.side ++ ";") :: acc)) :- kinds(l).

// ---------- the others ----------

next other(w, n) :- here(_, w, n).
next other(w, n) :- arrived(_, w, n), not here(_, w, _).
next other(w, n) :- other(w, n), not left(_, w), not connected(_), not here(_, w, _), not arrived(_, w, _).

view moved_now(who: int)
moved_now(w) :- moved(who: w, ..).

next at(w, x, y, z, a, b) :- moved(who: w, x: x, y: y, z: z, yaw: a, pitch: b, ..).
next at(w, x, y, z, a, b) :- at(w, x, y, z, a, b), not moved_now(w), not left(_, w), not connected(_).

move(rid, x, y, z, a, b) :- moving(rid, x, y, z, a, b), me(_).

view online(n: int) {
  key ().
}
online(count()) :- other(_, _).

// ---------- frames per second ----------

view fps_now(n: int)
fps_now(max(n)) :- widget(_, "world", 0, "fps", v), some(n) = int(v), n >= 0.
next fps(n) :- fps_now(n).
next fps(n) :- fps(n), not fps_now(_).

// ---------- chat ----------

// T (from the 3D view) opens the box; sending or Escape closes it.
view chat_sent(rid: int, text: str)
chat_sent(rid, t) :- submitted(rid, "say", 0), field(rid, "text", t).
view chat_closed(rid: int)
chat_closed(rid) :- submitted(rid, "say", 0).
chat_closed(rid) :- keydown(rid, "say_text", 0, "escape").

next chatting(1) :- widget(_, "world", 0, "chat", _), me(_).
next chatting(1) :- chatting(1), not chat_closed(_).

chat(rid, t) :- chat_sent(rid, t), len(t) >= 1, len(t) <= 300, me(_).

view line(rid: int, kind: int, text: str)
line(rid, 0, "· " ++ n ++ " joined") :- arrived(rid, _, n).
line(rid, 1, "· " ++ n ++ " left") :- left(rid, w), other(w, n).
line(rid, 2, n ++ ": " ++ t) :- said(rid, n, t).

// a line shows for 30 seconds
view tick_lines(rid: int, ts: list<(int, str)>)
tick_lines(rid, collect((c, t))) :- line(rid, c, t).
fn lines_text(ts: list<(int, str)>) = fold ts from "" with (l, acc) => if acc == "" then l.1 else l.1 ++ " · " ++ acc.
next log(rid, lines_text(ts), ms + 30000) :- tick_lines(rid, ts), now(rid, ms).
next log(i, t, u) :- log(i, t, u), now(_, ms), ms < u, not tick_lines(i, _).

// ---------- the page ----------

// for the 3D view: in the game, and typing in the chat box ("1" or "")
view in_game(s: str) {
  key ().
}
in_game("1") :- me(_).
in_game("") :- not me(_).
view typing(s: str) {
  key ().
}
typing("1") :- chatting(1).
typing("") :- not chatting(1).

page {
  <main>
    {for cells(cs)}{for palette(p)}{for hand(k)}{for in_game(j)}{for typing(t)}
      <ol-voxels #world[0] cells={cs} palette={p} kind={show(k)} joined={j} chatting={t}>
        {for at(w, x, y, z, a, b)}{for other(w, n)}
          <ol-player #player[w] who={show(w)} name={n} x={show(x)} y={show(y)} z={show(z)} yaw={show(a)} pitch={show(b)}></ol-player>
        {/for}{/for}
      </ol-voxels>
    {/for}{/for}{/for}{/for}{/for}

    {for not name(_)}
      <div #intro_box[0] class="intro"><div #card[0] class="card">
        <h1>voxels</h1>
        <p>A shared world. Its server and this page are programs in outcome-lang, run by a verified core.</p>
        <form #intro[0] class="row">
          {for suggested(s)}<input #name_box[0] name="name" value={s} placeholder="Your name" maxlength="16" autocomplete="off" autofocus>{/for}
          <button>Play</button>
        </form>
        <p class="keys">WASD move · Space jump · mouse look · left click dig · right click place · 1–8 or wheel pick a block · T chat · Esc release mouse</p>
      </div></div>
    {/for}

    <div #cross class="cross"></div>

    <div #hotbar class="hotbar">
      {for block(b, bn, top, _)}{if b <= 8}{for hand(k)}
        <div #slot[b] data-click="" title={bn} class={if b == k then "on" else ""} style={"background:#" ++ top}><span>{show(b)}</span></div>
      {/for}{/if}{/for}
    </div>

    <div #chat class="chat">
      <div #log class="log">
        {for log(i, t, _)}<div #line[i]>{t}</div>{/for}
      </div>
      {for chatting(1)}
        <form #say[0]><input #say_text[0] name="text" maxlength="200" placeholder="Say something, Enter to send" autocomplete="off" autofocus data-keys="escape"></form>
      {/for}
    </div>

    <div #who class="who"><b>Online</b>
      {for name(m)}<div #you[0]>{m} (you)</div>{/for}
      {for other(w, n)}<div #name[w]>{n}</div>{/for}
    </div>

    <div #fps class="fps">{for fps(n)}{show(n)} fps{/for}</div>

    <div #status class="status">
      {for me(_)}{for online(n)}{show(n + 1)} online{/for}{/for}
      {for not me(_)}{for name(_)}connecting…{/for}{/for}
    </div>
  </main>
}
