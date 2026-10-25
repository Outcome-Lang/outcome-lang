// OL on Cloudflare: a Worker and one Durable Object serve a program that
// `ol build cloudflare` compiled and proved.
//
// - The Durable Object (OLProgram) is the server: it holds the program's
//   state (its SQLite storage, one row per fact), runs every tick on
//   olserve.js (the verified core, as ol run runs it), keeps the WebSocket
//   connections, and sends each tick's messages and shared-state changes.
//   A Durable Object handles one event at a time, so ticks are serial, as in
//   ol run; each tick's state change is stored before anything is sent.
// - The Worker serves the static files (ol.js, ol-dom.js, the compiled
//   client, widgets) itself, with ETags, and passes everything else to the
//   Durable Object.
// - A cron trigger (every minute) delivers clock ticks, for programs that
//   declare clock(rid): a deadline is met within a minute, not a second.
// - [to net] requests are made with fetch(), from the contract alone;
//   secrets are the Worker's secrets (wrangler secret put NAME).
//
// Written by `ol build cloudflare`; the files it imports are written next to
// it. See LANGUAGE.md, "Hosting on Cloudflare".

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

const program = (env) => env.OL.get(env.OL.idFromName("main"));

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname.startsWith("/__ol/")) return new Response("not found\n", { status: 404 });
    const f = files[url.pathname];
    if (f && request.method === "GET" && request.headers.get("Upgrade") !== "websocket") {
      const [ctype, body, etag] = f;
      const headers = { "Content-Type": ctype, ETag: etag, "Cache-Control": "public, max-age=60, must-revalidate" };
      if (request.headers.get("If-None-Match") === etag) return new Response(null, { status: 304, headers });
      return new Response(body, { headers });
    }
    return program(env).fetch(request);
  },
  async scheduled(event, env, ctx) {
    ctx.waitUntil(program(env).fetch("https://ol.internal/__ol/clock", { method: "POST" }));
  },
};

// ---------- the wire format (Protocol.v), for [to net] requests and replies ----------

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

const MAX_BODY = 1 << 20;

// The relation a stored fact (Olart's s-expression, "(#4:post ...)") is of.
function relOf(fact) {
  const m = /^\(#(\d+):/.exec(fact);
  if (!m) return "";
  const start = m[0].length;
  return fact.slice(start, start + parseInt(m[1], 10));
}

export class OLProgram {
  constructor(ctx, env) {
    this.ctx = ctx;
    this.env = env;
    this.sql = ctx.storage.sql;
    this.sockets = new Map(); // connection id -> WebSocket
    this.replies = new Map(); // with config.cacheGets: GET target -> reply, until the state changes
    ctx.blockConcurrencyWhile(async () => this.start());
  }

  start() {
    const ol = (this.ol = OLServer.load(SERVER));
    this.nets = JSON.parse(ol.nets());
    this.sql.exec("CREATE TABLE IF NOT EXISTS ol_facts (f TEXT PRIMARY KEY)");
    this.sql.exec("CREATE TABLE IF NOT EXISTS ol_meta (k TEXT PRIMARY KEY, v TEXT NOT NULL)");
    const meta = (k) => [...this.sql.exec("SELECT v FROM ol_meta WHERE k = ?", k)][0]?.v;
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
    // no connection survives a restart; boot(rid) is the first tick after it
    if (ol.declared("boot")) this.apply(ol.boot(Date.now()), "boot");
  }

  // A tick's result: store its state change, then send its messages and
  // make its requests. A tick that failed changed nothing.
  apply(r, what) {
    if (!r.ok) {
      console.log(`ol: ${what} -> failed: ${r.error}`);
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
    for (const [name, text] of r.nets) this.ctx.waitUntil(this.net(name, text));
    return r;
  }

  async fetch(request) {
    const url = new URL(request.url);
    if (url.pathname === "/__ol/clock") {
      if (this.ol.declared("clock")) this.apply(this.ol.clock(Date.now()), "clock");
      return new Response("ok\n");
    }
    if (request.headers.get("Upgrade") === "websocket") return this.socket();
    const target = url.pathname + url.search;
    const cacheable = config.cacheGets && request.method === "GET";
    if (cacheable && this.replies.has(target)) return this.cached(request, this.replies.get(target));
    const body = request.method === "GET" || request.method === "HEAD" ? "" : await request.text();
    const r = this.apply(
      this.ol.http(Date.now(), request.method, target, request.headers.get("Content-Type") || "", body),
      `${request.method} ${target}`);
    const reply = { status: r.status, headers: r.headers, body: r.body };
    // only a GET that changed nothing: its reply is the same until the state changes
    if (cacheable && r.ok && !r.dels.length && !r.adds.length && !r.sends.length && !r.nets.length) {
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
    return new Response(status === 303 || status === 304 ? null : body, { status, headers: Object.fromEntries(headers) });
  }

  socket() {
    const [client, server] = Object.values(new WebSocketPair());
    server.accept();
    const r = this.ol.open(Date.now());
    const conn = r.conn;
    this.sockets.set(conn, server);
    this.apply(r, `ws #${conn} opened`);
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

  // A [to net] request, built from its contract alone (runtime/ports/olnet.py
  // does the same for ol run); the reply comes back as the event NAME_reply.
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
      if (c.method === "GET" || c.method === "DELETE") {
        const q = new URLSearchParams(values.map(([f, v]) => [f, typeof v === "boolean" ? JSON.stringify(v) : String(plain(v))])).toString();
        if (q) url += (url.includes("?") ? "&" : "?") + q;
      } else {
        data = JSON.stringify(Object.fromEntries(values.map(([f, v]) => [f, plain(v)])));
        if (!Object.keys(headers).some((h) => h.toLowerCase() === "content-type")) headers["Content-Type"] = "application/json";
      }
      // no redirects: a request (and its secret) only ever goes to the contract's URL
      const res = await fetch(url, { method: c.method, headers, body: data, redirect: "manual" });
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
