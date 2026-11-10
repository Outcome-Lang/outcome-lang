// OL on Cloudflare: a Worker and Durable Objects serve a program that
// `ol build cloudflare` compiled and proved.
//
// - A Durable Object (OLProgram) is the server: it holds the program's
//   state (its SQLite storage, one row per fact), runs every tick on
//   olserve.js (the verified core, as ol run runs it), keeps the WebSocket
//   connections, and sends each tick's messages and shared-state changes.
//   A Durable Object handles one event at a time, so ticks are serial, as in
//   ol run; each tick's state change is stored before anything is sent.
//   With `--instances`, there is one object per instance: /i/NAME/... goes
//   to the object NAME, which sees the path after the prefix and the header
//   x-ol-instance: NAME. Without it, one object ("main") serves everything.
// - The Worker serves the static files (ol.js, ol-dom.js, the compiled
//   client, widgets) itself, with ETags, and passes everything else to the
//   object. It also checks Cloudflare Access (when ACCESS_TEAM_DOMAIN and
//   ACCESS_AUD are set): the signed-in user's email reaches the program as
//   the header x-ol-user, which no client can set itself.
// - A cron trigger (every minute) delivers clock ticks, for programs that
//   declare clock(rid): a deadline is met within a minute, not a second.
//   With instances, an index object remembers which instances exist.
// - [to net] requests are made with fetch(), from the contract alone;
//   secrets are the Worker's secrets (wrangler secret put NAME).
// - The platform's ports: "%blobs" keeps files in R2 (the BLOBS binding),
//   outside the state: PUT /__blob?name=... stores a body under a fresh id
//   and the program learns of it as blob_stored(rid, id, user, name, ctype,
//   bytes, sha256); a request's tick that emits blob_send(rid, id) is
//   answered with that file as the body; blob_delete(rid, id) removes one.
//   "%access" tells a program who opened a WebSocket: ws_user(rid, conn,
//   user), right after ws_open.
//
// Written by `ol build cloudflare`; the files it imports are written next to
// it. See docs/language.md, "Hosting on Cloudflare".

import { pbkdf2Sync } from "node:crypto";
import { Buffer } from "node:buffer";
import * as olserve from "./olserve.js";
import { server as SERVER, files, config } from "./ol-files.js";

// password_hash's PBKDF2 at native speed (olserve.ml, use_host_crypto)
globalThis.OL_HOST_CRYPTO = {
  pbkdf2: (pw, salt, count) =>
    pbkdf2Sync(Buffer.from(pw, "latin1"), Buffer.from(salt, "latin1"), count, 32, "sha256").toString("hex"),
};
const OLServer = olserve.OLServer || olserve.default?.OLServer || globalThis.OLServer;

const INDEX = "__index";
const instanceOf = (env, name) => env.OL.get(env.OL.idFromName(name));

// ---------- the Worker: static files, Access, routing to an object ----------

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    // the instance, from the path (/i/NAME/...) or the one object
    let name = "main", path = url.pathname;
    if (config.instances) {
      const m = /^\/i\/([A-Za-z0-9_.-]{1,64})(\/.*)?$/.exec(url.pathname);
      if (!m) return new Response("not found (instances live at /i/NAME/)\n", { status: 404 });
      name = m[1];
      path = m[2] || "/";
      if (name === INDEX) return new Response("not found\n", { status: 404 });
    }
    if (path.startsWith("/__ol/")) return new Response("not found\n", { status: 404 });
    const f = files[path];
    if (f && request.method === "GET" && request.headers.get("Upgrade") !== "websocket") {
      const [ctype, body, etag] = f;
      const headers = { "Content-Type": ctype, ETag: etag, "Cache-Control": "public, max-age=60, must-revalidate" };
      if (request.headers.get("If-None-Match") === etag) return new Response(null, { status: 304, headers });
      return new Response(body, { headers });
    }
    // who is asking: Cloudflare Access's assertion, checked here; the
    // program sees the email as x-ol-user and nothing else
    const user = await accessUser(request, env);
    if (user === null) return new Response("forbidden (no valid Cloudflare Access assertion)\n", { status: 403 });
    const headers = new Headers(request.headers);
    headers.delete("x-ol-user");
    headers.delete("x-ol-instance");
    if (user) headers.set("x-ol-user", user);
    if (config.instances) headers.set("x-ol-instance", name);
    const target = new URL(request.url);
    target.pathname = path;
    const req = new Request(target.toString(), { method: request.method, headers, body: request.body, redirect: "manual" });
    if (config.instances && config.clock) await instanceOf(env, INDEX).fetch("https://ol.internal/__ol/register?name=" + encodeURIComponent(name), { method: "POST" });
    return instanceOf(env, name).fetch(req);
  },
  async scheduled(event, env, ctx) {
    if (!config.instances) {
      ctx.waitUntil(instanceOf(env, "main").fetch("https://ol.internal/__ol/clock", { method: "POST" }));
      return;
    }
    ctx.waitUntil((async () => {
      const r = await instanceOf(env, INDEX).fetch("https://ol.internal/__ol/instances");
      const names = await r.json();
      await Promise.all(names.map((n) => instanceOf(env, n).fetch("https://ol.internal/__ol/clock", { method: "POST" })));
    })());
  },
};

// ---------- Cloudflare Access: the user's email, from the signed assertion ----------

let jwks = { at: 0, keys: new Map() };

async function accessUser(request, env) {
  const team = env.ACCESS_TEAM_DOMAIN, aud = env.ACCESS_AUD;
  // Access not configured (wrangler dev): anonymous, or OL_DEV_USER (a var for
  // local development only: never set it on a deployed Worker)
  if (!team || !aud) return env.OL_DEV_USER || "";
  const token = request.headers.get("Cf-Access-Jwt-Assertion") || cookie(request, "CF_Authorization");
  if (!token) return null;
  try {
    const [h, p, s] = token.split(".");
    const header = JSON.parse(b64url(h)), payload = JSON.parse(b64url(p));
    if (header.alg !== "RS256") return null;
    const now = Math.floor(Date.now() / 1000);
    const auds = Array.isArray(payload.aud) ? payload.aud : [payload.aud];
    if (!auds.includes(aud) || payload.iss !== `https://${team}` || !(payload.exp > now) || (payload.nbf && payload.nbf > now + 60)) return null;
    const key = await accessKey(team, header.kid);
    if (!key) return null;
    const ok = await crypto.subtle.verify({ name: "RSASSA-PKCS1-v1_5" }, key, b64urlBytes(s), new TextEncoder().encode(h + "." + p));
    if (!ok) return null;
    const email = payload.email || payload.common_name || payload.sub;
    return typeof email === "string" && email !== "" ? email : null;
  } catch (e) {
    return null;
  }
}

async function accessKey(team, kid) {
  if (!jwks.keys.has(kid) || Date.now() - jwks.at > 3600_000) {
    const r = await fetch(`https://${team}/cdn-cgi/access/certs`);
    if (!r.ok) return null;
    const { keys } = await r.json();
    const m = new Map();
    for (const k of keys) {
      m.set(k.kid, await crypto.subtle.importKey("jwk", k, { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["verify"]));
    }
    jwks = { at: Date.now(), keys: m };
  }
  return jwks.keys.get(kid) || null;
}

const b64urlBytes = (s) => Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0));
const b64url = (s) => new TextDecoder().decode(b64urlBytes(s));
function cookie(request, name) {
  const c = request.headers.get("Cookie") || "";
  for (const part of c.split(";")) {
    const [k, ...v] = part.trim().split("=");
    if (k === name) return v.join("=");
  }
  return "";
}

// ---------- the wire format (Protocol.v), for port messages ----------

const utf8 = new TextEncoder();
const fromUtf8 = new TextDecoder();

function decodeMessage(text) {
  const data = utf8.encode(text);
  let i = data.indexOf(32);
  if (i < 0) return [text, []];
  const name = fromUtf8.decode(data.subarray(0, i));
  const fields = [];
  i += 1;
  while (i < data.length) {
    if ((data[i] === 116 || data[i] === 102) && (i + 1 === data.length || data[i + 1] === 32)) {
      fields.push(data[i] === 116);
      i += 2;
      continue;
    }
    let k = i;
    if (data[k] === 45) k++;
    while (k < data.length && data[k] >= 48 && data[k] <= 57) k++;
    const num = fromUtf8.decode(data.subarray(i, k));
    if (data[k] === 58) {
      const n = parseInt(num, 10);
      fields.push(fromUtf8.decode(data.subarray(k + 1, k + 1 + n)));
      i = k + 1 + n + 1;
    } else {
      fields.push(BigInt(num));
      i = k + 1;
    }
  }
  return [name, fields];
}

function encodeField(v) {
  if (typeof v === "boolean") return v ? "t" : "f";
  if (typeof v === "bigint" || typeof v === "number") return String(v);
  return utf8.encode(v).length + ":" + v;
}

const encodeMessage = (name, fields) => [name, ...fields.map(encodeField)].join(" ");

// ---------- the program ----------

const MAX_BODY = 1 << 20; // a reply from the network, and a request's body

// The relation a stored fact (Olart's s-expression, "(#4:post ...)") is of.
function relOf(fact) {
  const m = /^\(#(\d+):/.exec(fact);
  if (!m) return "";
  const start = m[0].length;
  return fact.slice(start, start + parseInt(m[1], 10));
}

const hex = (bytes) => [...new Uint8Array(bytes)].map((b) => b.toString(16).padStart(2, "0")).join("");
const randomHex = () => hex(crypto.getRandomValues(new Uint8Array(16)));

export class OLProgram {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;
    this.sql = ctx.storage.sql;
    this.sockets = new Map(); // connection id -> WebSocket
    this.replies = new Map(); // with config.cacheGets: GET target -> reply, until the state changes
    this.pending = new Map(); // rid of a request being answered -> its tick's port facts (blob_send)
    this.name = null; // the instance's name, once a request told it
    this.started = false;
    ctx.blockConcurrencyWhile(async () => this.start());
  }

  // The index object (with instances): the names of the instances that
  // exist, for the cron clock.
  isIndex() {
    return this.indexMode;
  }

  start() {
    this.indexMode = false;
    this.sql.exec("CREATE TABLE IF NOT EXISTS ol_meta (k TEXT PRIMARY KEY, v TEXT NOT NULL)");
    const meta = (k) => [...this.sql.exec("SELECT v FROM ol_meta WHERE k = ?", k)][0]?.v;
    if (meta("index") === "1") { this.indexMode = true; return; }
    const ol = (this.ol = OLServer.load(SERVER));
    this.nets = JSON.parse(ol.nets());
    this.portRels = JSON.parse(ol.ports()); // port name -> {out: [...], in: [...]}
    this.sql.exec("CREATE TABLE IF NOT EXISTS ol_facts (f TEXT PRIMARY KEY)");
    const decls = ol.stateRelations();
    const schema = JSON.stringify(decls);
    const stored = meta("schema");
    let facts;
    if (stored === undefined) {
      facts = ol.initial();
      this.ctx.storage.transactionSync(() => {
        for (const f of facts) this.sql.exec("INSERT OR IGNORE INTO ol_facts (f) VALUES (?)", f);
        this.sql.exec("INSERT OR REPLACE INTO ol_meta (k, v) VALUES ('schema', ?), ('last_rid', '0')", schema);
      });
      console.log(`ol: a new store, from the program's ${facts.length} initial facts`);
    } else {
      facts = [...this.sql.exec("SELECT f FROM ol_facts")].map((r) => r.f);
      if (stored !== schema) {
        // A new version of the program: the facts of relations it declares
        // as before are kept, those of changed or removed ones are dropped.
        const now = new Map(decls.map((d) => [relOf(d), d]));
        const before = new Map(JSON.parse(stored).map((d) => [relOf(d), d]));
        const keep = (r) => now.has(r) && now.get(r) === before.get(r);
        const dropped = facts.filter((f) => !keep(relOf(f)));
        facts = facts.filter((f) => keep(relOf(f)));
        this.ctx.storage.transactionSync(() => {
          for (const f of dropped) this.sql.exec("DELETE FROM ol_facts WHERE f = ?", f);
          this.sql.exec("INSERT OR REPLACE INTO ol_meta (k, v) VALUES ('schema', ?)", schema);
        });
        console.log(`ol: a new version of the program; ${dropped.length} facts of changed relations dropped`);
      }
    }
    this.version = meta("last_rid") || "0"; // changes with the state: ETags of cached replies
    ol.restore(facts, Number(this.version));
    console.log(`ol: ${facts.length} state facts; ${ol.report()[0]}`);
    this.started = true;
    // no connection survives a restart; boot(rid) is the first tick after it
    if (ol.declared("boot")) this.apply(ol.boot(Date.now()), "boot");
  }

  // A tick's result: store its state change, then send its messages and
  // hand its port facts on. A tick that failed changed nothing.
  apply(r, what) {
    if (!r.ok) {
      console.log(`ol: ${what} -> failed: ${r.error.split("\n")[0]}`);
      return r;
    }
    if (r.dels.length || r.adds.length) {
      this.ctx.storage.transactionSync(() => {
        for (const f of r.dels) this.sql.exec("DELETE FROM ol_facts WHERE f = ?", f);
        for (const f of r.adds) this.sql.exec("INSERT OR IGNORE INTO ol_facts (f) VALUES (?)", f);
        this.sql.exec("INSERT OR REPLACE INTO ol_meta (k, v) VALUES ('last_rid', ?)", String(this.ol.lastRid()));
      });
      this.version = String(this.ol.lastRid());
      this.replies.clear();
    }
    for (const [conn, text] of r.sends) {
      const ws = this.sockets.get(conn);
      if (ws) try { ws.send(text); } catch (e) { /* closed */ }
    }
    for (const [port, name, text] of r.ports) {
      const cmd = port === "%net" ? "%net" : config.ports[port];
      if (cmd === "%net") this.ctx.waitUntil(this.net(name, text));
      else if (cmd === "%blobs") this.blobCommand(r.rid, name, text);
      // "%access" has no outputs
    }
    return r;
  }

  async fetch(request) {
    const url = new URL(request.url);
    if (this.isIndex()) return this.index(request, url);
    if (url.pathname === "/__ol/clock") {
      if (this.ol.declared("clock")) this.apply(this.ol.clock(Date.now()), "clock");
      return new Response("ok\n");
    }
    this.name = request.headers.get("x-ol-instance") || "main";
    if (request.headers.get("Upgrade") === "websocket") return this.socket(request);
    if (url.pathname === "/__blob" || url.pathname.startsWith("/__blob/")) return this.blobUpload(request, url);
    const target = url.pathname + url.search;
    const cacheable = config.cacheGets && request.method === "GET";
    if (cacheable && this.replies.has(target)) return this.cached(request, this.replies.get(target));
    const body = request.method === "GET" || request.method === "HEAD" ? "" : await request.text();
    if (body.length > MAX_BODY) return new Response("the request body is too large\n", { status: 413 });
    const headers = [...request.headers].filter(([k]) => k !== "upgrade");
    const r = this.apply(
      this.ol.http(Date.now(), request.method, target, request.headers.get("Content-Type") || "", body, headers, randomHex()),
      `${request.method} ${target}`);
    const reply = { status: r.status, headers: r.headers, body: r.body };
    // a tick that said blob_send(rid, id): the file is the body
    const sent = this.pending.get(r.rid);
    this.pending.delete(r.rid);
    if (sent && r.ok) return this.blobReply(reply, sent);
    // only a GET that changed nothing: its reply is the same until the state changes
    if (cacheable && r.ok && !r.dels.length && !r.adds.length && !r.sends.length && !r.ports.length) {
      reply.etag = `W/"${config.build}-${this.version}"`;
      this.replies.set(target, reply);
      return this.cached(request, reply);
    }
    return this.reply(reply);
  }

  // A cached reply: the browser may keep it, and asks again (If-None-Match)
  // each time; until the state changes the answer is 304.
  cached(request, reply) {
    const headers = [...reply.headers, ["ETag", reply.etag], ["Cache-Control", "no-cache"]];
    if (request.headers.get("If-None-Match") === reply.etag) return new Response(null, { status: 304, headers });
    return this.reply({ ...reply, headers });
  }

  reply({ status, headers, body }) {
    const h = new Headers();
    for (const [k, v] of headers) h.append(k, v);
    return new Response(status === 303 || status === 304 ? null : body, { status, headers: h });
  }

  socket(request) {
    const [client, server] = Object.values(new WebSocketPair());
    server.accept();
    const r = this.ol.open(Date.now());
    const conn = r.conn;
    this.sockets.set(conn, server);
    this.apply(r, `ws #${conn} opened`);
    // who opened it, for programs with the access port
    const user = request.headers.get("x-ol-user") || "";
    if (this.portRels && Object.entries(config.ports).some(([p, cmd]) => cmd === "%access" && this.portRels[p]?.in.includes("ws_user"))) {
      this.apply(this.ol.extern(Date.now(), encodeMessage("ws_user", [BigInt(conn), user])), `ws #${conn} user`);
    }
    server.addEventListener("message", (e) => {
      if (typeof e.data === "string") this.apply(this.ol.message(Date.now(), conn, e.data), `ws #${conn} message`);
    });
    const closed = () => {
      if (!this.sockets.has(conn)) return;
      this.sockets.delete(conn);
      // answer the client's close frame, or its socket waits for one
      try { server.close(1000, "closed"); } catch (e) { /* already closed */ }
      this.apply(this.ol.close(Date.now(), conn), `ws #${conn} closed`);
    };
    server.addEventListener("close", closed);
    server.addEventListener("error", closed);
    return new Response(null, { status: 101, webSocket: client });
  }

  // ---------- the index object: which instances exist ----------

  index(request, url) {
    if (url.pathname === "/__ol/register") {
      this.sql.exec("CREATE TABLE IF NOT EXISTS ol_instances (name TEXT PRIMARY KEY)");
      this.sql.exec("INSERT OR IGNORE INTO ol_instances (name) VALUES (?)", url.searchParams.get("name"));
      return new Response("ok\n");
    }
    if (url.pathname === "/__ol/instances") {
      this.sql.exec("CREATE TABLE IF NOT EXISTS ol_instances (name TEXT PRIMARY KEY)");
      return Response.json([...this.sql.exec("SELECT name FROM ol_instances")].map((r) => r.name));
    }
    return new Response("not found\n", { status: 404 });
  }

  // ---------- the blobs port: files in R2, outside the state ----------

  blobKey(id) {
    return `${this.name || "main"}/${id}`;
  }

  // PUT /__blob?name=FILENAME with the file as the body, or a POST of a form
  // (multipart/form-data, any number of files): each is stored under a fresh
  // id (so nothing is ever overwritten), hashed, and the program is told, in
  // a tick of its own, and decides what the file is. A PUT is answered with
  // JSON; a form is sent back to the page it came from.
  async blobUpload(request, url) {
    const bucket = this.env.BLOBS;
    if (!bucket || !Object.values(config.ports).includes("%blobs")) return new Response("this program keeps no files\n", { status: 404 });
    if (request.method !== "PUT" && request.method !== "POST") return new Response("PUT a file here\n", { status: 405 });
    const user = request.headers.get("x-ol-user") || "";
    const ctype0 = request.headers.get("Content-Type") || "";
    if (ctype0.startsWith("multipart/form-data")) {
      const form = await request.formData();
      const stored = [];
      for (const [, value] of form) {
        if (!(value instanceof File) || value.size === 0 && value.name === "") continue;
        const bytes = await value.arrayBuffer();
        const sha256 = hex(await crypto.subtle.digest("SHA-256", bytes));
        const r = await this.storeBlob(bucket, value.name || "file", value.type || "application/octet-stream", user, bytes, bytes.byteLength, sha256);
        stored.push(r);
      }
      const failed = stored.filter((r) => r.error);
      if (failed.length) return new Response(`the program did not accept ${failed.length} file(s):\n${failed[0].error}`, { status: 500 });
      const back = request.headers.get("Referer") || "./";
      return new Response(null, { status: 303, headers: { Location: back } });
    }
    const name = url.searchParams.get("name") || decodeURIComponent(url.pathname.slice("/__blob/".length)) || "file";
    const ctype = ctype0 || "application/octet-stream";
    const digest = new crypto.DigestStream("SHA-256");
    const [toR2, toHash] = request.body ? request.body.tee() : [null, null];
    if (toHash) toHash.pipeTo(digest);
    const sha256p = toHash ? digest.digest.then(hex) : crypto.subtle.digest("SHA-256", new Uint8Array()).then(hex);
    const r = await this.storeBlob(bucket, name, ctype, user, toR2 || "", null, sha256p);
    if (r.error) return new Response(`the program did not accept the file:\n${r.error}`, { status: 500 });
    return Response.json({ id: r.id, name, bytes: r.bytes, sha256: r.sha256 });
  }

  // stores one file under a fresh id and tells the program; a tick that fails
  // removes the file again
  async storeBlob(bucket, name, ctype, user, body, size, sha256) {
    const id = randomHex();
    const put = await bucket.put(this.blobKey(id), body, { httpMetadata: { contentType: ctype }, customMetadata: { name, user } });
    const bytes = size ?? put.size;
    const digest = typeof sha256 === "string" ? sha256 : await sha256;
    const r = this.apply(
      this.ol.extern(Date.now(), encodeMessage("blob_stored", [id, user, name, ctype, BigInt(bytes), digest])),
      `blob ${id} (${bytes} bytes)`);
    if (!r.ok) {
      await bucket.delete(this.blobKey(id));
      return { id, error: r.error };
    }
    return { id, bytes, sha256: digest };
  }

  blobCommand(rid, name, text) {
    const [, fields] = decodeMessage(text);
    if (name === "blob_send") {
      // answers the request whose tick this is (an HTTP tick: others are logged)
      this.pending.set(rid, String(fields[0]));
    } else if (name === "blob_delete") {
      const id = String(fields[0]);
      if (this.env.BLOBS) this.ctx.waitUntil(this.env.BLOBS.delete(this.blobKey(id)));
    }
  }

  async blobReply(reply, id) {
    const obj = this.env.BLOBS ? await this.env.BLOBS.get(this.blobKey(id)) : null;
    if (!obj) return new Response("no such file\n", { status: 404 });
    const h = new Headers();
    for (const [k, v] of reply.headers) if (k.toLowerCase() !== "content-type") h.append(k, v);
    const ct = reply.headers.find(([k]) => k.toLowerCase() === "content-type");
    h.set("Content-Type", ct && ct[1] !== "" ? ct[1] : obj.httpMetadata?.contentType || "application/octet-stream");
    h.set("Content-Length", String(obj.size));
    h.set("ETag", obj.httpEtag);
    return new Response(obj.body, { status: reply.status, headers: h });
  }

  // ---------- the net port ----------

  // A [to net] request, built from its contract alone (runtime/ports/olnet.py
  // does the same for ol run); the reply comes back as the event NAME_reply,
  // and its JSON data (reply json(...)) is decoded by the verified decoder.
  async net(name, text) {
    const c = this.nets[name];
    const [, fields] = decodeMessage(text);
    const secrets = [];
    let status = 0, body = "";
    try {
      const values = c.fields.map((f, i) => [f, fields[i]]).concat(c.fixed);
      const headers = {};
      for (const [h, parts] of c.headers) {
        headers[h] = parts.map(([kind, x]) => {
          if (kind !== "secret") return x;
          const s = this.env[x];
          if (s === undefined) throw new Error(`the secret ${x} is not set (wrangler secret put ${x})`);
          secrets.push(s);
          return s;
        }).join("");
      }
      let url = c.url, data;
      const plain = (v) => (typeof v === "bigint" ? v.toString() : v);
      const byName = Object.fromEntries(values);
      const query = () => {
        const q = new URLSearchParams(values.map(([f, v]) => [f, typeof v === "boolean" ? JSON.stringify(v) : String(plain(v))])).toString();
        if (q) url += (url.includes("?") ? "&" : "?") + q;
      };
      if (c.blob) {
        // the body is a file of the blobs port; the fields go in the query string
        const obj = this.env.BLOBS ? await this.env.BLOBS.get(this.blobKey(String(byName[c.blob]))) : null;
        if (!obj) throw new Error(`no file ${byName[c.blob]} for the body of ${name}`);
        query();
        data = obj.body;
        headers["Content-Type"] = obj.httpMetadata?.contentType || "application/octet-stream";
        headers["Content-Length"] = String(obj.size);
      } else if (c.body !== null && c.body !== undefined) {
        // a template of the fields: each {{name}} is its value, JSON-encoded
        data = c.body.replace(/\{\{([A-Za-z_][A-Za-z0-9_]*)\}\}/g, (_, f) => JSON.stringify(plain(byName[f])));
        if (!Object.keys(headers).some((h) => h.toLowerCase() === "content-type")) headers["Content-Type"] = "application/json";
      } else if (c.method === "GET" || c.method === "DELETE") {
        query();
      } else {
        data = JSON.stringify(Object.fromEntries(values.map(([f, v]) => [f, plain(v)])));
        if (!Object.keys(headers).some((h) => h.toLowerCase() === "content-type")) headers["Content-Type"] = "application/json";
      }
      // a host NAME.internal is the Worker's binding NAME (a Durable Object or
      // Container namespace), one object per instance; anything else is the network
      const host = new URL(url).hostname;
      let send = (u, init) => fetch(u, init);
      if (host.endsWith(".internal")) {
        const binding = host.slice(0, -".internal".length).toUpperCase().replace(/-/g, "_");
        const ns = this.env[binding];
        if (!ns || typeof ns.idFromName !== "function") throw new Error(`no binding ${binding} for ${host} (wrangler.toml)`);
        const stub = ns.get(ns.idFromName(this.name || "main"));
        send = (u, init) => stub.fetch(u, init);
      }
      // no redirects: a request (and its secret) only ever goes to the contract's URL
      const res = await send(url, { method: c.method, headers, body: data, redirect: "manual" });
      status = res.status;
      body = (await res.text()).slice(0, MAX_BODY);
    } catch (e) {
      status = 0;
      body = String(e && e.message || e);
    }
    for (const s of secrets) if (s) body = body.split(s).join("*".repeat(s.length));
    this.apply(this.ol.extern(Date.now(), encodeMessage(name + "_reply", [...fields, status, body])), `${name}_reply`);
  }
}
