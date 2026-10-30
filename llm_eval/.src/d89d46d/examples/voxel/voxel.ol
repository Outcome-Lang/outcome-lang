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
// compiler checks that the two agree on every message.
serve client "voxel_client.ol".

input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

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
state cell(x: int, y: int, z: int, kind: int)
share cell.
// Who is connected, by connection.
state player(conn: int, name: str)

key cell(x, y, z).
key player(conn).
key response(rid).
answers request(rid) by response(rid).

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
always here(rid, c, who, name) => joined(rid, c, _) && player(who, _) && len(name) <= 16.
always arrived(rid, c, who, name) => player(c, _) && joined(rid, who, _).
always left(rid, c, who) => player(c, _) && player(who, _) && c != who.
always moved(rid, c, who, x, y, z, yaw, pitch) => player(c, _) && player(who, _) && c != who.
always said(rid, c, name, text) => player(c, _) && len(name) <= 16 && len(text) >= 1 && len(text) <= 300.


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
joined(rid, c, n) :- hello(rid, c, n), len(n) >= 1, len(n) <= 16, not player(c, _).

// Connections end on close; none survive a restart.
view gone(conn: int)
gone(c) :- ws_close(_, c).
gone(c) :- boot(_), player(c, _).

next player(c, n) :- joined(_, c, n).
next player(c, n) :- player(c, n), not gone(c), not joined(_, c, _).

// A new player hears who they are and who is here (the world itself is
// shared state, so it needs no messages).
you(rid, c, c) :- joined(rid, c, _).
here(rid, c, o, n) :- joined(rid, c, _), player(o, n).

// Everyone else hears about arrivals and departures.
arrived(rid, o, c, n) :- joined(rid, c, n), player(o, _).
left(rid, o, c) :- ws_close(rid, c), player(c, _), player(o, _), o != c.

// ---------- moving ----------

// Positions are relayed, not stored: a client reports where it is often enough.
moved(rid, o, c, x, y, z, yaw, pitch) :-
  move(rid, c, x, y, z, yaw, pitch), player(c, _), player(o, _), o != c.

// ---------- building ----------

// The editable world: 96 x 96 columns, bedrock (y = 0) stays.
fn in_world(x: int, y: int, z: int) =
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40.

view edit(rid: int, x: int, y: int, z: int, k: int)
edit(rid, x, y, z, k) :-
  set(rid, c, x, y, z, k), player(c, _), in_world(x, y, z), k >= 0, k <= 8.

view edited(x: int, y: int, z: int)
edited(x, y, z) :- edit(_, x, y, z, _).

next cell(x, y, z, k) :- edit(_, x, y, z, k).
next cell(x, y, z, k) :- cell(x, y, z, k), not edited(x, y, z).


// ---------- chat ----------

said(rid, o, n, t) :- chat(rid, c, t), player(c, n), player(o, _), len(t) >= 1, len(t) <= 300.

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
#intro{position:fixed;inset:0;display:flex;align-items:center;justify-content:center;background:rgba(20,32,48,.55);z-index:5}
#intro .card{background:#1b2230;padding:28px 32px;border-radius:14px;width:min(420px,90vw);box-shadow:0 10px 40px rgba(0,0,0,.35)}
#intro h1{margin:0 0 4px;font:600 34px/1.1 ui-serif,Georgia,serif}
#intro p{margin:0 0 16px;color:#a9b6c9}
#intro .row{display:flex;gap:8px}
#intro input{flex:1;min-width:0;font:inherit;padding:10px 12px;border-radius:8px;border:1px solid #39465c;background:#0f141d;color:#fff}
#intro button{font:inherit;font-weight:600;padding:0 18px;border:0;border-radius:8px;background:#7cc39b;color:#0f141d;cursor:pointer}
#intro .keys{margin:16px 0 0;font-size:12.5px;color:#8695ab}
#cross{position:fixed;left:50%;top:50%;width:18px;height:18px;margin:-9px 0 0 -9px;pointer-events:none}
#cross:before,#cross:after{content:"";position:absolute;background:#fff;mix-blend-mode:difference}
#cross:before{left:8px;top:0;width:2px;height:18px}#cross:after{top:8px;left:0;height:2px;width:18px}
#hotbar{position:fixed;bottom:14px;left:50%;transform:translateX(-50%);display:flex;gap:6px;padding:6px;background:rgba(0,0,0,.35);border-radius:10px}
#hotbar div{width:40px;height:40px;border-radius:6px;border:2px solid transparent;position:relative}
#hotbar div.on{border-color:#fff}
#hotbar span{position:absolute;left:3px;top:1px;font-size:10px;text-shadow:0 1px 2px #000}
#chat{position:fixed;left:12px;bottom:70px;width:min(420px,70vw)}
#log div{background:rgba(0,0,0,.35);padding:3px 8px;margin-top:3px;border-radius:5px;width:fit-content;max-width:100%;overflow-wrap:anywhere}
#say{display:none;width:100%;margin-top:6px;font:inherit;padding:7px 9px;border-radius:6px;border:0;background:rgba(0,0,0,.6);color:#fff}
#who{position:fixed;right:12px;top:12px;background:rgba(0,0,0,.35);padding:8px 12px;border-radius:8px;min-width:140px}
#who b{display:block;font-size:12px;color:#cfe0f5;margin-bottom:4px;font-weight:600}
#status{position:fixed;left:12px;top:12px;background:rgba(0,0,0,.35);padding:6px 10px;border-radius:8px;font-size:12.5px}
.tag{position:fixed;transform:translate(-50%,-100%);background:rgba(0,0,0,.45);padding:1px 6px;border-radius:4px;font-size:12px;pointer-events:none;white-space:nowrap}
</style></head><body>
<div id="intro"><div class="card">
<h1>voxels</h1>
<p>A shared world. Its server is a program in outcome-lang, run by a verified core.</p>
<div class="row"><input id="name" placeholder="Your name" maxlength="16" autocomplete="off"><button id="play">Play</button></div>
<p class="keys">WASD move · Space jump · mouse look · left click dig · right click place · 1–8 or wheel pick a block · T chat · Esc release mouse</p>
</div></div>
<div id="cross"></div><div id="hotbar"></div>
<div id="chat"><div id="log"></div><input id="say" maxlength="200" placeholder="Say something, Enter to send"></div>
<div id="who"><b>Online</b><div id="names"></div></div>
<div id="status">connecting…</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/three.js/r128/three.min.js"></script>
<script src="/ol.js"></script>
<script>
"use strict";
const lock = el => { try { const p = el.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch (e) {} };
// ---------- world ----------
const W = 48, H = 40, SX = 2 * W, CH = 16;
const KINDS = [null,
  { name: "grass", top: 0x67b04e, side: 0x7d6a3e },
  { name: "dirt", top: 0x8b6a43, side: 0x8b6a43 },
  { name: "stone", top: 0x8e9196, side: 0x8e9196 },
  { name: "sand", top: 0xe2d39b, side: 0xe2d39b },
  { name: "wood", top: 0xb48a55, side: 0x8e5f33 },
  { name: "leaves", top: 0x3f8a3c, side: 0x3f8a3c },
  { name: "brick", top: 0xb4523f, side: 0xb4523f },
  { name: "glass", top: 0xcfeef7, side: 0xcfeef7 },
  { name: "bedrock", top: 0x3a3b40, side: 0x3a3b40 }];
const blocks = new Uint8Array(SX * H * SX);
const idx = (x, y, z) => ((x + W) * H + y) * SX + (z + W);
const inside = (x, y, z) => x >= -W && x < W && z >= -W && z < W && y >= 0 && y < H;
const get = (x, y, z) => inside(x, y, z) ? blocks[idx(x, y, z)] : 0;
function hash(x, z) {
  let h = Math.imul(x, 374761393) + Math.imul(z, 668265263) | 0;
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}
const height = (x, z) => Math.max(3, Math.floor(9 + 3 * Math.sin(x / 9) + 3 * Math.cos(z / 11) + 2 * Math.sin((x + z) / 6)));
// The terrain every client builds; the server only stores the edits.
function terrain() {
  for (let x = -W; x < W; x++) for (let z = -W; z < W; z++) {
    const h = height(x, z);
    for (let y = 0; y <= h; y++)
      blocks[idx(x, y, z)] = y === 0 ? 9 : y < h - 3 ? 3 : y < h ? 2 : h <= 7 ? 4 : 1;
  }
  for (let x = -W + 3; x < W - 3; x++) for (let z = -W + 3; z < W - 3; z++) {
    const h = height(x, z);
    if (hash(x, z) > 0.012 || h <= 7 || Math.abs(x) + Math.abs(z) < 8) continue;
    const top = h + 5;
    for (let dx = -2; dx <= 2; dx++) for (let dz = -2; dz <= 2; dz++) for (let y = top - 2; y <= top + 1; y++) {
      const r = Math.abs(dx) + Math.abs(dz) + Math.max(0, y - top);
      if (r <= (y >= top ? 1 : 3) && inside(x + dx, y, z + dz) && !get(x + dx, y, z + dz)) blocks[idx(x + dx, y, z + dz)] = 6;
    }
    for (let y = h + 1; y < top; y++) blocks[idx(x, y, z)] = 5;
  }
}
terrain();

// ---------- rendering ----------
const renderer = new THREE.WebGLRenderer({ antialias: true });
renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
document.body.prepend(renderer.domElement);
const scene = new THREE.Scene();
scene.background = new THREE.Color(0x9ccfff);
scene.fog = new THREE.Fog(0x9ccfff, 40, 95);
const camera = new THREE.PerspectiveCamera(72, 1, 0.05, 200);
function resize() { renderer.setSize(innerWidth, innerHeight); camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); }
addEventListener("resize", resize); resize();
const material = new THREE.MeshBasicMaterial({ vertexColors: true });
const FACES = [ // normal, 4 corners, shade
  [[1, 0, 0], [[1, 0, 0], [1, 1, 0], [1, 1, 1], [1, 0, 1]], 0.80],
  [[-1, 0, 0], [[0, 0, 1], [0, 1, 1], [0, 1, 0], [0, 0, 0]], 0.80],
  [[0, 1, 0], [[0, 1, 1], [1, 1, 1], [1, 1, 0], [0, 1, 0]], 1.00],
  [[0, -1, 0], [[0, 0, 0], [1, 0, 0], [1, 0, 1], [0, 0, 1]], 0.55],
  [[0, 0, 1], [[1, 0, 1], [1, 1, 1], [0, 1, 1], [0, 0, 1]], 0.68],
  [[0, 0, -1], [[0, 0, 0], [0, 1, 0], [1, 1, 0], [1, 0, 0]], 0.68]];
const chunks = new Map();
const tmp = new THREE.Color();
function buildChunk(cx, cz) {
  const pos = [], col = [];
  for (let x = cx * CH - W; x < cx * CH - W + CH; x++) for (let z = cz * CH - W; z < cz * CH - W + CH; z++) for (let y = 0; y < H; y++) {
    const k = get(x, y, z); if (!k) continue;
    const tint = 0.94 + 0.12 * hash(x * 7 + y, z * 13 - y);
    for (const [n, corners, shade] of FACES) {
      if (get(x + n[0], y + n[1], z + n[2])) continue;
      tmp.setHex(n[1] === 1 ? KINDS[k].top : KINDS[k].side).multiplyScalar(shade * tint);
      for (const i of [0, 1, 2, 0, 2, 3]) {
        const c = corners[i]; pos.push(x + c[0], y + c[1], z + c[2]); col.push(tmp.r, tmp.g, tmp.b);
      }
    }
  }
  const key = cx + "," + cz, old = chunks.get(key);
  if (old) { scene.remove(old); old.geometry.dispose(); }
  const g = new THREE.BufferGeometry();
  g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3));
  g.setAttribute("color", new THREE.Float32BufferAttribute(col, 3));
  const m = new THREE.Mesh(g, material); scene.add(m); chunks.set(key, m);
}
function buildAll() { for (let cx = 0; cx < SX / CH; cx++) for (let cz = 0; cz < SX / CH; cz++) buildChunk(cx, cz); }
function setBlock(x, y, z, k) {
  if (!inside(x, y, z)) return;
  blocks[idx(x, y, z)] = k;
  const touched = new Set();
  for (const [dx, dz] of [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
    const ax = x + dx + W, az = z + dz + W;
    if (ax >= 0 && ax < SX && az >= 0 && az < SX) touched.add(Math.floor(ax / CH) + "," + Math.floor(az / CH));
  }
  for (const t of touched) { const [a, b] = t.split(",").map(Number); buildChunk(a, b); }
}
// Edits from the server, applied over the terrain.
const base = blocks.slice();
function applyEdit(x, y, z, k) { if (inside(x, y, z)) blocks[idx(x, y, z)] = k; }
buildAll();
const outline = new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(1.004, 1.004, 1.004)),
  new THREE.LineBasicMaterial({ color: 0x111111 }));
outline.visible = false; scene.add(outline);

// ---------- the player ----------
const me = { x: 0.5, y: height(0, 0) + 1.01, z: 0.5, vx: 0, vy: 0, vz: 0, yaw: Math.PI, pitch: -0.15, ground: false };
const solid = (x, y, z) => y < 0 || x < -W || x >= W || z < -W || z >= W ? true : get(x, y, z) > 0;
function hits(px, py, pz) {
  for (let x = Math.floor(px - 0.3); x <= Math.floor(px + 0.3); x++)
    for (let y = Math.floor(py); y <= Math.floor(py + 1.79); y++)
      for (let z = Math.floor(pz - 0.3); z <= Math.floor(pz + 0.3); z++)
        if (solid(x, y, z)) return true;
  return false;
}
function move(axis, d) {
  const steps = Math.ceil(Math.abs(d) / 0.25) || 1;
  for (let i = 0; i < steps; i++) {
    const before = me[axis]; me[axis] += d / steps;
    if (hits(me.x, me.y, me.z)) {
      me[axis] = before;
      if (axis === "y") { if (d < 0) me.ground = true; me.vy = 0; }
      return;
    }
  }
}
const keys = {};
let locked = false, chatting = false, selected = 1;
addEventListener("keydown", e => {
  if (chatting) return;
  keys[e.code] = true;
  if (e.code >= "Digit1" && e.code <= "Digit8") { selected = +e.code.slice(5); drawHotbar(); }
  if ((e.code === "KeyT" || e.code === "Enter") && joined) { e.preventDefault(); openChat(); }
});
addEventListener("keyup", e => { keys[e.code] = false; });
addEventListener("wheel", e => { selected = (selected + (e.deltaY > 0 ? 0 : 6)) % 8 + 1; drawHotbar(); });
document.addEventListener("pointerlockchange", () => { locked = document.pointerLockElement === renderer.domElement; });
renderer.domElement.addEventListener("click", () => { if (joined && !chatting && !locked) lock(renderer.domElement); });
addEventListener("mousemove", e => {
  if (!locked) return;
  me.yaw -= e.movementX * 0.0022;
  me.pitch = Math.max(-1.55, Math.min(1.55, me.pitch - e.movementY * 0.0022));
});
addEventListener("contextmenu", e => e.preventDefault());
// Finds the first block along the view ray (voxel traversal).
function aim() {
  const o = [me.x, me.y + 1.62, me.z];
  const d = [-Math.sin(me.yaw) * Math.cos(me.pitch), Math.sin(me.pitch), -Math.cos(me.yaw) * Math.cos(me.pitch)];
  const c = o.map(Math.floor), step = d.map(Math.sign);
  const tmax = d.map((v, i) => v === 0 ? Infinity : ((v > 0 ? c[i] + 1 - o[i] : o[i] - c[i]) / Math.abs(v)));
  const tdelta = d.map(v => v === 0 ? Infinity : 1 / Math.abs(v));
  let n = [0, 0, 0], t = 0;
  while (t < 7) {
    if (inside(c[0], c[1], c[2]) && get(c[0], c[1], c[2])) return { x: c[0], y: c[1], z: c[2], n };
    const a = tmax[0] < tmax[1] ? (tmax[0] < tmax[2] ? 0 : 2) : (tmax[1] < tmax[2] ? 1 : 2);
    t = tmax[a]; c[a] += step[a]; tmax[a] += tdelta[a]; n = [0, 0, 0]; n[a] = -step[a];
  }
  return null;
}
renderer.domElement.addEventListener("mousedown", e => {
  if (!locked) return;
  const h = aim(); if (!h) return;
  if (e.button === 0) act({ dig: [[h.x, h.y, h.z]] });
  if (e.button === 2) {
    const x = h.x + h.n[0], y = h.y + h.n[1], z = h.z + h.n[2];
    const px = Math.floor(me.x), pz = Math.floor(me.z);
    const mine = x >= Math.floor(me.x - 0.3) && x <= Math.floor(me.x + 0.3) && z >= Math.floor(me.z - 0.3) && z <= Math.floor(me.z + 0.3)
      && y >= Math.floor(me.y) && y <= Math.floor(me.y + 1.79);
    if (!mine) act({ place: [[x, y, z, selected]] });
  }
});

// ---------- other players ----------
const others = new Map();
const palette = [0xe0574a, 0x4a90e0, 0xf2b33d, 0x8e5bd6, 0x2fae8f, 0xe06fb0, 0x6c7a89, 0x9ccc3c];
function addPlayer(id, name) {
  if (id === myId || others.has(id)) return;
  const g = new THREE.Group();
  const color = palette[id % palette.length];
  const body = new THREE.Mesh(new THREE.BoxGeometry(0.6, 1.3, 0.35), new THREE.MeshBasicMaterial({ color }));
  body.position.y = 0.65; g.add(body);
  const head = new THREE.Mesh(new THREE.BoxGeometry(0.5, 0.5, 0.5), new THREE.MeshBasicMaterial({ color: 0xf1d2b0 }));
  head.position.y = 1.55; g.add(head);
  const eye = new THREE.Mesh(new THREE.BoxGeometry(0.3, 0.08, 0.02), new THREE.MeshBasicMaterial({ color: 0x222222 }));
  eye.position.set(0, 1.6, -0.26); g.add(eye);
  g.visible = false; scene.add(g);
  const tag = document.createElement("div"); tag.className = "tag"; tag.textContent = name; document.body.append(tag);
  others.set(id, { name, g, head, tag, target: null, yaw: 0, pitch: 0 });
  drawNames();
}
function removePlayer(id) {
  const p = others.get(id); if (!p) return;
  scene.remove(p.g); p.tag.remove(); others.delete(id); drawNames();
}

// ---------- the connection ----------
let ws = null, myId = -1, joined = false, myName = "";
const status = document.getElementById("status");
// The client's logic is voxel_client.ol, run by the verified core (ol.js):
// this page tells it what the player did and what the server said, and draws
// what it decides. Messages are encoded and decoded by the core as well.
let prog = null;
fetch("/client.olc").then(r => r.text()).then(text => {
  prog = OL.load(text); // compiled and its properties proved by ol before the server started
  console.info("voxel_client.ol\n" + prog.report().join("\n"));
});
let ready = false; // the server has said who we are
function handle(r) {
  for (const text of r.send || []) if (ws && ws.readyState === 1) ws.send(text);
  const o = r.out || {};
  if (o.reset) { ready = false; blocks.set(base); }
  const cells = r.synced && r.synced.cell;
  if (cells) {
    // the copy of the server's cell facts changed: a removed edit shows the terrain again
    for (const [x, y, z] of cells.del || []) if (inside(x, y, z)) { const b = base[idx(x, y, z)]; if (ready) setBlock(x, y, z, b); else applyEdit(x, y, z, b); }
    for (const [x, y, z, k] of cells.add || []) { if (ready) setBlock(x, y, z, k); else applyEdit(x, y, z, k); }
  }
  if (o.ready) { myId = o.ready[0][0]; ready = true; buildAll(); if (hits(me.x, me.y, me.z)) me.y = H; drawNames(); }
  if (o.line) for (const [t] of o.line) say(t);
  syncPlayers();
}
function act(inputs) { if (prog) handle(prog.tick(inputs)); }
function syncPlayers() {
  if (!ws || ws.readyState !== 1) return;
  const now = new Map(prog.state("other"));
  for (const id of [...others.keys()]) if (!now.has(id)) removePlayer(id);
  for (const [w, n] of now) if (!others.has(w)) addPlayer(w, n);
  for (const [w, x, y, z, a, b] of prog.state("at")) {
    const p = others.get(w); if (!p) continue;
    p.target = new THREE.Vector3(x / 100, y / 100, z / 100); p.yaw = a / 1000; p.pitch = b / 1000;
    if (!p.g.visible) { p.g.position.copy(p.target); p.g.visible = true; }
  }
}
function connect() {
  ws = new WebSocket((location.protocol === "https:" ? "wss://" : "ws://") + location.host + "/ws");
  status.textContent = "connecting…";
  ws.onopen = () => { status.textContent = "connected"; prog.reset(); act({ connected: [[]] }); };
  ws.onclose = () => {
    status.textContent = "disconnected, reconnecting…";
    for (const id of [...others.keys()]) removePlayer(id);
    setTimeout(connect, 2000);
  };
  ws.onmessage = e => handle(prog.receive(e.data));
}
let lastSent = "", lastTime = 0;
function report(now) {
  const f = [Math.round(me.x * 100), Math.round(me.y * 100), Math.round(me.z * 100), Math.round(me.yaw * 1000), Math.round(me.pitch * 1000)];
  const m = f.join(" ");
  if ((m !== lastSent && now - lastTime > 90) || now - lastTime > 1500) { act({ moving: [f] }); lastSent = m; lastTime = now; }
}

// ---------- interface ----------
const hotbar = document.getElementById("hotbar");
function drawHotbar() {
  hotbar.innerHTML = "";
  for (let k = 1; k <= 8; k++) {
    const d = document.createElement("div");
    d.style.background = "#" + KINDS[k].top.toString(16).padStart(6, "0");
    d.className = k === selected ? "on" : ""; d.title = KINDS[k].name;
    const s = document.createElement("span"); s.textContent = k; d.append(s); hotbar.append(d);
  }
}
drawHotbar();
const log = document.getElementById("log"), sayBox = document.getElementById("say");
function say(text) {
  const d = document.createElement("div"); d.textContent = text; log.append(d);
  while (log.children.length > 8) log.firstChild.remove();
  setTimeout(() => d.remove(), 30000);
}
function openChat() { chatting = true; for (const k in keys) keys[k] = false; document.exitPointerLock(); sayBox.style.display = "block"; sayBox.focus(); }
sayBox.addEventListener("keydown", e => {
  e.stopPropagation();
  if (e.key === "Enter") { const t = sayBox.value.trim(); if (t) act({ say: [[t]] }); }
  if (e.key === "Enter" || e.key === "Escape") { sayBox.value = ""; sayBox.style.display = "none"; chatting = false; lock(renderer.domElement); }
});
function drawNames() {
  const names = document.getElementById("names"); names.innerHTML = "";
  for (const n of [myName + " (you)", ...[...others.values()].map(p => p.name)]) {
    const d = document.createElement("div"); d.textContent = n; names.append(d);
  }
}
const nameBox = document.getElementById("name");
nameBox.value = (localStorage.getItem("voxel-name") || "player" + Math.floor(Math.random() * 1000));
function play() {
  if (!prog) return;
  myName = (nameBox.value.trim().replace(/[^A-Za-z0-9_-]/g, "") || "player").slice(0, 16);
  try { localStorage.setItem("voxel-name", myName); } catch (e) {}
  document.getElementById("intro").remove();
  act({ join: [[myName]] });
  joined = true; drawNames(); connect();
  lock(renderer.domElement);
}
document.getElementById("play").onclick = play;
nameBox.addEventListener("keydown", e => { if (e.key === "Enter") play(); });

// ---------- the loop ----------
let prev = performance.now();
const v = new THREE.Vector3();
function frame(now) {
  requestAnimationFrame(frame);
  const dt = Math.min(0.05, (now - prev) / 1000); prev = now;
  if (joined) {
    const f = (keys.KeyW ? 1 : 0) - (keys.KeyS ? 1 : 0), s = (keys.KeyD ? 1 : 0) - (keys.KeyA ? 1 : 0);
    const sp = keys.ShiftLeft ? 7.5 : 4.6, len = Math.hypot(f, s) || 1;
    const wx = (-Math.sin(me.yaw) * f + Math.cos(me.yaw) * s) / len * sp, wz = (-Math.cos(me.yaw) * f - Math.sin(me.yaw) * s) / len * sp;
    if (keys.Space && me.ground) { me.vy = 8.2; me.ground = false; }
    me.vy = Math.max(me.vy - 24 * dt, -40);
    me.ground = false;
    move("x", wx * dt); move("z", wz * dt); move("y", me.vy * dt);
    if (me.y < -10) { me.x = 0.5; me.z = 0.5; me.y = H; me.vy = 0; }
    report(now);
  }
  camera.position.set(me.x, me.y + 1.62, me.z);
  camera.rotation.set(me.pitch, me.yaw, 0, "YXZ");
  const h = locked ? aim() : null;
  outline.visible = !!h; if (h) outline.position.set(h.x + 0.5, h.y + 0.5, h.z + 0.5);
  for (const p of others.values()) {
    if (!p.target) continue;
    p.g.position.lerp(p.target, Math.min(1, dt * 12));
    p.g.rotation.y = p.yaw; p.head.rotation.x = p.pitch;
    v.copy(p.g.position); v.y += 2.1; v.project(camera);
    const show = v.z < 1 && p.g.visible;
    p.tag.style.display = show ? "block" : "none";
    if (show) { p.tag.style.left = (v.x + 1) / 2 * innerWidth + "px"; p.tag.style.top = (1 - v.y) / 2 * innerHeight + "px"; }
  }
  status.textContent = ws && ws.readyState === 1 ? (others.size + 1) + " online" : status.textContent;
  renderer.render(scene, camera);
}
requestAnimationFrame(frame);
</script>
</body></html>
""".
