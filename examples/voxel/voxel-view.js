// voxel-view.js: the voxel world's 3D view, a widget of voxel_client.ol.
//
// It draws what the client program gives it and reports what the player does;
// everything else (who is here, the hotbar, chat, names, the connection) is the
// program's, drawn by ol-dom.js. From the program, as attributes of <ol-voxels>:
//
//   cells     the server's edits, "x,y,z,k;..." (kind 0: dug out)
//   palette   the block kinds' colours, "k:top:side;..."
//   kind      the block in hand
//   joined    "1" once the server has let the player in
//   chatting  "1" while the chat box is open (keys go to it, not here)
//
// and the other players as <ol-player who name x y z yaw pitch> children
// (hundredths of a block, thousandths of a radian). To the program, as
// widget(rid, "world", 0, name, value) facts: dig "x y z", place "x y z",
// move "x y z yaw pitch", pick "k", chat "", and fps "n" (frames drawn in the
// last second, once a second).
//
// The terrain is computed here, the same way on every client; the server
// stores only the edits.

const W = 48, H = 40, SX = 2 * W, CH = 16;
const idx = (x, y, z) => ((x + W) * H + y) * SX + (z + W);
const inside = (x, y, z) => x >= -W && x < W && z >= -W && z < W && y >= 0 && y < H;
function hash(x, z) {
  let h = Math.imul(x, 374761393) + Math.imul(z, 668265263) | 0;
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}
const height = (x, z) => Math.max(3, Math.floor(9 + 3 * Math.sin(x / 9) + 3 * Math.cos(z / 11) + 2 * Math.sin((x + z) / 6)));
function terrain(blocks) {
  const get = (x, y, z) => inside(x, y, z) ? blocks[idx(x, y, z)] : 0;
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
const FACES = [ // normal, 4 corners, shade
  [[1, 0, 0], [[1, 0, 0], [1, 1, 0], [1, 1, 1], [1, 0, 1]], 0.80],
  [[-1, 0, 0], [[0, 0, 1], [0, 1, 1], [0, 1, 0], [0, 0, 0]], 0.80],
  [[0, 1, 0], [[0, 1, 1], [1, 1, 1], [1, 1, 0], [0, 1, 0]], 1.00],
  [[0, -1, 0], [[0, 0, 0], [1, 0, 0], [1, 0, 1], [0, 0, 1]], 0.55],
  [[0, 0, 1], [[1, 0, 1], [1, 1, 1], [0, 1, 1], [0, 0, 1]], 0.68],
  [[0, 0, -1], [[0, 0, 0], [0, 1, 0], [1, 1, 0], [1, 0, 0]], 0.68]];
const BODY = [0xe0574a, 0x4a90e0, 0xf2b33d, 0x8e5bd6, 0x2fae8f, 0xe06fb0, 0x6c7a89, 0x9ccc3c];

class OlVoxels extends HTMLElement {
  static get observedAttributes() { return ["cells", "palette", "chatting"]; }

  constructor() {
    super();
    const THREE = window.THREE;
    this.T = THREE;
    const root = this.attachShadow({ mode: "open" });
    const style = document.createElement("style");
    style.textContent = ":host{position:fixed;inset:0;display:block}canvas{display:block}" +
      ".tag{position:fixed;transform:translate(-50%,-100%);background:rgba(0,0,0,.45);color:#fff;padding:1px 6px;" +
      "border-radius:4px;font:12px ui-sans-serif,system-ui,sans-serif;pointer-events:none;white-space:nowrap}";
    root.append(style);

    // the world: the terrain, and the edits over it
    this.blocks = new Uint8Array(SX * H * SX);
    terrain(this.blocks);
    this.base = this.blocks.slice();
    this.edits = new Map(); // "x,y,z" -> kind
    this.colors = new Map(); // kind -> [top, side]

    const renderer = this.renderer = new THREE.WebGLRenderer({ antialias: true });
    renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    root.append(renderer.domElement);
    const scene = this.scene = new THREE.Scene();
    scene.background = new THREE.Color(0x9ccfff);
    scene.fog = new THREE.Fog(0x9ccfff, 40, 95);
    this.camera = new THREE.PerspectiveCamera(72, 1, 0.05, 200);
    this.resize = () => {
      renderer.setSize(innerWidth, innerHeight);
      this.camera.aspect = innerWidth / innerHeight; this.camera.updateProjectionMatrix();
    };
    addEventListener("resize", this.resize); this.resize();
    this.material = new THREE.MeshBasicMaterial({ vertexColors: true });
    this.chunks = new Map();
    this.outline = new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(1.004, 1.004, 1.004)),
      new THREE.LineBasicMaterial({ color: 0x111111 }));
    this.outline.visible = false; scene.add(this.outline);

    // the player
    this.me = { x: 0.5, y: height(0, 0) + 1.01, z: 0.5, vy: 0, yaw: Math.PI, pitch: -0.15, ground: false };
    this.keys = {};
    this.locked = false;
    this.others = new Map(); // who -> { g, head, tag, target, yaw, pitch }
    this.lastSent = ""; this.lastTime = 0;
    this.frames = 0; this.fpsSince = performance.now();
    this.input();
    this.players = new MutationObserver(() => this.syncPlayers());
  }

  connectedCallback() {
    this.players.observe(this, { childList: true, subtree: true, attributes: true });
    this.syncPlayers();
    if (!this.running) {
      this.running = true;
      this.prev = performance.now();
      const frame = now => { if (this.running) { requestAnimationFrame(frame); this.frame(now); } };
      requestAnimationFrame(frame);
    }
  }
  disconnectedCallback() { this.running = false; this.players.disconnect(); }

  attributeChangedCallback(name) {
    if (name === "palette") { this.readPalette(); this.buildAll(); }
    if (name === "cells") this.readCells();
    if (name === "chatting" && this.chatting()) {
      for (const k in this.keys) this.keys[k] = false;
      if (document.exitPointerLock) document.exitPointerLock();
    }
  }
  joined() { return this.getAttribute("joined") === "1"; }
  chatting() { return this.getAttribute("chatting") === "1"; }
  report(name, value) {
    this.dispatchEvent(new CustomEvent("ol", { bubbles: true, composed: true, detail: { name, value: String(value) } }));
  }

  // ---------- the world ----------
  get(x, y, z) { return inside(x, y, z) ? this.blocks[idx(x, y, z)] : 0; }
  readPalette() {
    this.colors.clear();
    for (const part of (this.getAttribute("palette") || "").split(";")) {
      const [k, top, side] = part.split(":");
      if (k) this.colors.set(+k, [parseInt(top, 16), parseInt(side, 16)]);
    }
  }
  // the edits now, against the ones drawn: what changed is redrawn, chunk by chunk
  readCells() {
    const now = new Map();
    for (const part of (this.getAttribute("cells") || "").split(";")) {
      const f = part.split(",");
      if (f.length === 4) now.set(f[0] + "," + f[1] + "," + f[2], +f[3]);
    }
    const touched = new Set();
    const put = (key, k) => {
      const [x, y, z] = key.split(",").map(Number);
      if (!inside(x, y, z)) return;
      this.blocks[idx(x, y, z)] = k;
      for (const [dx, dz] of [[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]]) {
        const ax = x + dx + W, az = z + dz + W;
        if (ax >= 0 && ax < SX && az >= 0 && az < SX) touched.add(Math.floor(ax / CH) + "," + Math.floor(az / CH));
      }
    };
    for (const [key] of this.edits) if (!now.has(key)) { const [x, y, z] = key.split(",").map(Number); if (inside(x, y, z)) put(key, this.base[idx(x, y, z)]); }
    for (const [key, k] of now) if (this.edits.get(key) !== k) put(key, k);
    this.edits = now;
    if (this.colors.size) for (const t of touched) { const [a, b] = t.split(",").map(Number); this.buildChunk(a, b); }
  }
  buildChunk(cx, cz) {
    const THREE = this.T, tmp = new THREE.Color(), pos = [], col = [];
    for (let x = cx * CH - W; x < cx * CH - W + CH; x++) for (let z = cz * CH - W; z < cz * CH - W + CH; z++) for (let y = 0; y < H; y++) {
      const k = this.get(x, y, z); if (!k) continue;
      const c = this.colors.get(k) || [0xff00ff, 0xff00ff];
      const tint = 0.94 + 0.12 * hash(x * 7 + y, z * 13 - y);
      for (const [n, corners, shade] of FACES) {
        if (this.get(x + n[0], y + n[1], z + n[2])) continue;
        tmp.setHex(n[1] === 1 ? c[0] : c[1]).multiplyScalar(shade * tint);
        for (const i of [0, 1, 2, 0, 2, 3]) {
          const p = corners[i]; pos.push(x + p[0], y + p[1], z + p[2]); col.push(tmp.r, tmp.g, tmp.b);
        }
      }
    }
    const key = cx + "," + cz, old = this.chunks.get(key);
    if (old) { this.scene.remove(old); old.geometry.dispose(); }
    const g = new THREE.BufferGeometry();
    g.setAttribute("position", new THREE.Float32BufferAttribute(pos, 3));
    g.setAttribute("color", new THREE.Float32BufferAttribute(col, 3));
    const m = new THREE.Mesh(g, this.material); this.scene.add(m); this.chunks.set(key, m);
  }
  buildAll() { for (let cx = 0; cx < SX / CH; cx++) for (let cz = 0; cz < SX / CH; cz++) this.buildChunk(cx, cz); }

  // ---------- the player ----------
  solid(x, y, z) { return y < 0 || x < -W || x >= W || z < -W || z >= W ? true : this.get(x, y, z) > 0; }
  hits(px, py, pz) {
    for (let x = Math.floor(px - 0.3); x <= Math.floor(px + 0.3); x++)
      for (let y = Math.floor(py); y <= Math.floor(py + 1.79); y++)
        for (let z = Math.floor(pz - 0.3); z <= Math.floor(pz + 0.3); z++)
          if (this.solid(x, y, z)) return true;
    return false;
  }
  move(axis, d) {
    const me = this.me, steps = Math.ceil(Math.abs(d) / 0.25) || 1;
    for (let i = 0; i < steps; i++) {
      const before = me[axis]; me[axis] += d / steps;
      if (this.hits(me.x, me.y, me.z)) {
        me[axis] = before;
        if (axis === "y") { if (d < 0) me.ground = true; me.vy = 0; }
        return;
      }
    }
  }
  // the first block along the view ray (voxel traversal)
  aim() {
    const me = this.me, o = [me.x, me.y + 1.62, me.z];
    const d = [-Math.sin(me.yaw) * Math.cos(me.pitch), Math.sin(me.pitch), -Math.cos(me.yaw) * Math.cos(me.pitch)];
    const c = o.map(Math.floor), step = d.map(Math.sign);
    const tmax = d.map((v, i) => v === 0 ? Infinity : ((v > 0 ? c[i] + 1 - o[i] : o[i] - c[i]) / Math.abs(v)));
    const tdelta = d.map(v => v === 0 ? Infinity : 1 / Math.abs(v));
    let n = [0, 0, 0], t = 0;
    while (t < 7) {
      if (inside(c[0], c[1], c[2]) && this.get(c[0], c[1], c[2])) return { x: c[0], y: c[1], z: c[2], n };
      const a = tmax[0] < tmax[1] ? (tmax[0] < tmax[2] ? 0 : 2) : (tmax[1] < tmax[2] ? 1 : 2);
      t = tmax[a]; c[a] += step[a]; tmax[a] += tdelta[a]; n = [0, 0, 0]; n[a] = -step[a];
    }
    return null;
  }
  input() {
    const canvas = this.renderer.domElement, me = this.me;
    const lock = () => { try { const p = canvas.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch (e) {} };
    addEventListener("keydown", e => {
      // keys typed into the page's own fields are theirs
      const t = e.composedPath()[0];
      if (this.chatting() || !this.joined() || (t && (t.tagName === "INPUT" || t.tagName === "TEXTAREA"))) return;
      this.keys[e.code] = true;
      if (e.code >= "Digit1" && e.code <= "Digit8") this.report("pick", e.code.slice(5));
      if (e.code === "KeyT" || e.code === "Enter") { e.preventDefault(); this.report("chat", ""); }
    });
    addEventListener("keyup", e => { this.keys[e.code] = false; });
    addEventListener("wheel", e => {
      if (!this.joined()) return;
      const k = +(this.getAttribute("kind") || 1);
      this.report("pick", (k + (e.deltaY > 0 ? 0 : 6)) % 8 + 1);
    });
    document.addEventListener("pointerlockchange", () => { this.locked = document.pointerLockElement === this; });
    canvas.addEventListener("click", () => { if (this.joined() && !this.chatting() && !this.locked) lock(); });
    addEventListener("mousemove", e => {
      if (!this.locked) return;
      me.yaw -= e.movementX * 0.0022;
      me.pitch = Math.max(-1.55, Math.min(1.55, me.pitch - e.movementY * 0.0022));
    });
    canvas.addEventListener("contextmenu", e => e.preventDefault());
    canvas.addEventListener("mousedown", e => {
      if (!this.locked) return;
      const h = this.aim(); if (!h) return;
      if (e.button === 0) this.report("dig", h.x + " " + h.y + " " + h.z);
      if (e.button === 2) {
        const x = h.x + h.n[0], y = h.y + h.n[1], z = h.z + h.n[2];
        const mine = x >= Math.floor(me.x - 0.3) && x <= Math.floor(me.x + 0.3) && z >= Math.floor(me.z - 0.3) && z <= Math.floor(me.z + 0.3)
          && y >= Math.floor(me.y) && y <= Math.floor(me.y + 1.79);
        if (!mine) this.report("place", x + " " + y + " " + z);
      }
    });
  }

  // ---------- the others: <ol-player> children ----------
  syncPlayers() {
    const THREE = this.T, seen = new Set();
    for (const el of this.querySelectorAll("ol-player")) {
      const id = el.getAttribute("who"); if (id === null) continue;
      seen.add(id);
      let p = this.others.get(id);
      if (!p) {
        const g = new THREE.Group();
        const body = new THREE.Mesh(new THREE.BoxGeometry(0.6, 1.3, 0.35), new THREE.MeshBasicMaterial({ color: BODY[Math.abs(+id) % BODY.length] }));
        body.position.y = 0.65; g.add(body);
        const head = new THREE.Mesh(new THREE.BoxGeometry(0.5, 0.5, 0.5), new THREE.MeshBasicMaterial({ color: 0xf1d2b0 }));
        head.position.y = 1.55; g.add(head);
        const eye = new THREE.Mesh(new THREE.BoxGeometry(0.3, 0.08, 0.02), new THREE.MeshBasicMaterial({ color: 0x222222 }));
        eye.position.set(0, 1.6, -0.26); g.add(eye);
        this.scene.add(g);
        const tag = document.createElement("div"); tag.className = "tag"; this.shadowRoot.append(tag);
        p = { g, head, tag, target: new THREE.Vector3(), yaw: 0, pitch: 0, placed: false };
        this.others.set(id, p);
      }
      p.tag.textContent = el.getAttribute("name") || "";
      p.target.set(+el.getAttribute("x") / 100, +el.getAttribute("y") / 100, +el.getAttribute("z") / 100);
      p.yaw = +el.getAttribute("yaw") / 1000; p.pitch = +el.getAttribute("pitch") / 1000;
      if (!p.placed) { p.g.position.copy(p.target); p.placed = true; }
    }
    for (const [id, p] of this.others) if (!seen.has(id)) { this.scene.remove(p.g); p.tag.remove(); this.others.delete(id); }
  }

  // ---------- the loop ----------
  frame(now) {
    const me = this.me, keys = this.keys, THREE = this.T;
    const dt = Math.min(0.05, (now - this.prev) / 1000); this.prev = now;
    if (this.joined()) {
      const f = (keys.KeyW ? 1 : 0) - (keys.KeyS ? 1 : 0), s = (keys.KeyD ? 1 : 0) - (keys.KeyA ? 1 : 0);
      const sp = keys.ShiftLeft ? 7.5 : 4.6, len = Math.hypot(f, s) || 1;
      const wx = (-Math.sin(me.yaw) * f + Math.cos(me.yaw) * s) / len * sp, wz = (-Math.cos(me.yaw) * f - Math.sin(me.yaw) * s) / len * sp;
      if (keys.Space && me.ground) { me.vy = 8.2; me.ground = false; }
      me.vy = Math.max(me.vy - 24 * dt, -40);
      me.ground = false;
      this.move("x", wx * dt); this.move("z", wz * dt); this.move("y", me.vy * dt);
      if (me.y < -10) { me.x = 0.5; me.z = 0.5; me.y = H; me.vy = 0; }
      const pos = [Math.round(me.x * 100), Math.round(me.y * 100), Math.round(me.z * 100), Math.round(me.yaw * 1000), Math.round(me.pitch * 1000)].join(" ");
      if ((pos !== this.lastSent && now - this.lastTime > 90) || now - this.lastTime > 1500) {
        this.report("move", pos); this.lastSent = pos; this.lastTime = now;
      }
    }
    const camera = this.camera;
    camera.position.set(me.x, me.y + 1.62, me.z);
    camera.rotation.set(me.pitch, me.yaw, 0, "YXZ");
    const h = this.locked ? this.aim() : null;
    this.outline.visible = !!h; if (h) this.outline.position.set(h.x + 0.5, h.y + 0.5, h.z + 0.5);
    const v = new THREE.Vector3();
    for (const p of this.others.values()) {
      p.g.position.lerp(p.target, Math.min(1, dt * 12));
      p.g.rotation.y = p.yaw; p.head.rotation.x = p.pitch;
      v.copy(p.g.position); v.y += 2.1; v.project(camera);
      const show = v.z < 1;
      p.tag.style.display = show ? "block" : "none";
      if (show) { p.tag.style.left = (v.x + 1) / 2 * innerWidth + "px"; p.tag.style.top = (1 - v.y) / 2 * innerHeight + "px"; }
    }
    this.renderer.render(this.scene, camera);
    this.frames++;
    if (now - this.fpsSince >= 1000) {
      this.report("fps", Math.round(this.frames * 1000 / (now - this.fpsSince)));
      this.frames = 0; this.fpsSince = now;
    }
  }
}
customElements.define("ol-voxels", OlVoxels);
