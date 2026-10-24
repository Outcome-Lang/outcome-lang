// ol-dom.js: draws a client program's page, and does nothing else.
//
// The client program (compiled and checked by ol; ol.js runs it) derives
// its whole page every tick, as facts:
//
//   node(kind, key, parent, pkey, pos, tag)  an element, under the element
//                                            (parent, pkey) or under "root",
//                                            ordered among its siblings by pos
//   text(kind, key, value)                   the element's text, before its children
//   attr(kind, key, name, value)             an attribute
//
// and this file makes the DOM match them. It turns a click on a button, link,
// checkbox or [data-click] element into click(kind, key), and a form's
// submission into submitted(kind, key) plus field(name, value) for each named
// field. Messages to and from the server go over the platform's WebSocket,
// encoded and decoded by the verified core (ol.js), not here.
//
// A program that declares them also gets, on every tick:
//
//   now(ms)              the browser's clock (and then a tick every second)
//   param(name, value)   the page URL's query parameters
//   random(hex)          128 fresh random bits from the browser's crypto
//   stored(key, value)   what it saved in this browser, with output
//                        store(key, value) (an empty value forgets the key)
//
// Trusted, like the server's HTTP code, and kept small: it holds no
// application logic. Text is always text (it never parses HTML); it refuses
// event-handler attributes, javascript: URLs and script-like elements; and it
// leaves out any element whose parents do not lead to the root. In a sandbox
// (ol run --sandbox, which sets OL_SANDBOX), a URL may only lead back to the
// server: the page then cannot send what it shows anywhere else.
(function () {
  "use strict";
  const ROOT = "root";
  const BLOCKED = new Set(["script", "iframe", "object", "embed", "base", "frame", "frameset", "style", "link", "meta"]);
  const URL_ATTRS = new Set(["href", "src", "action", "formaction", "xlink:href", "srcdoc", "srcset", "imagesrcset",
    "poster", "ping", "background", "cite", "data", "codebase", "manifest", "longdesc", "usemap"]);
  const SANDBOX = typeof OL_SANDBOX !== "undefined" && OL_SANDBOX === true;
  const app = document.getElementById("app");
  const ident = (kind, key) => kind + "\u0000" + key;
  const els = new Map(); // ident -> element
  let prog = null;
  let ws = null;

  // A path on this server: no scheme, no other host. Browsers drop tabs,
  // newlines and leading spaces from URLs and read "\" as "/", so this does too.
  function localUrl(value) {
    const u = value.replace(/[\u0000- ]/g, "");
    return !/^[a-z][a-z0-9+.-]*:/i.test(u) && !/^[\\/][\\/]/.test(u);
  }

  function attrAllowed(name, value) {
    const n = name.toLowerCase();
    if (n.startsWith("on") || n === "style" && /expression|url\s*\(/i.test(value)) return false;
    if (URL_ATTRS.has(n) && /^\s*(javascript|data|vbscript):/i.test(value)) return false;
    if (SANDBOX && URL_ATTRS.has(n) && (n === "srcdoc" || n === "srcset" || n === "imagesrcset" || n === "ping" || !localUrl(value)))
      return false;
    return /^[a-z][a-z0-9_:.-]*$/i.test(name);
  }

  function render(out) {
    // what the facts ask for
    const want = new Map();
    for (const [kind, key, parent, pkey, pos, tag] of out.node || []) {
      const t = String(tag).toLowerCase();
      if (!/^[a-z][a-z0-9-]*$/.test(t) || BLOCKED.has(t)) { console.warn("ol-dom: refused element", tag); continue; }
      want.set(ident(kind, key),
        { kind, key, parent: parent === ROOT ? ROOT : ident(parent, pkey), pos, tag: t, text: null, attrs: new Map() });
    }
    for (const [kind, key, value] of out.text || []) {
      const w = want.get(ident(kind, key));
      if (w) w.text = String(value);
    }
    for (const [kind, key, name, value] of out.attr || []) {
      const w = want.get(ident(kind, key));
      if (!w) continue;
      if (attrAllowed(String(name), String(value))) w.attrs.set(String(name), String(value));
      else console.warn("ol-dom: refused attribute", name);
    }
    // only elements whose parents lead to the root: no orphans, no cycles
    const reach = new Map();
    const reaches = (i, seen) => {
      if (reach.has(i)) return reach.get(i);
      const w = want.get(i);
      let r;
      if (!w) r = false;
      else if (w.parent === ROOT) r = true;
      else if (seen.has(i)) r = false;
      else { seen.add(i); r = reaches(w.parent, seen); }
      reach.set(i, r);
      return r;
    };
    for (const i of want.keys()) reaches(i, new Set());
    // elements that are gone, or became another tag
    for (const [i, el] of els) {
      const w = want.get(i);
      if (!w || !reach.get(i) || w.tag !== el.tagName.toLowerCase()) { el.remove(); els.delete(i); }
    }
    // create the new ones; bring text and attributes up to date
    for (const [i, w] of want) {
      if (!reach.get(i)) continue;
      let el = els.get(i);
      if (!el) { el = document.createElement(w.tag); el._ol = [w.kind, w.key]; els.set(i, el); }
      for (const a of [...el.attributes]) if (!w.attrs.has(a.name)) el.removeAttribute(a.name);
      for (const [n, v] of w.attrs) {
        if (n === "value" && "value" in el) { if (el.value !== v && document.activeElement !== el) el.value = v; }
        else if (n === "checked" && "checked" in el) el.checked = v !== "false";
        else if (el.getAttribute(n) !== v) el.setAttribute(n, v);
      }
      if (w.text !== null) {
        if (!el._olText) el._olText = document.createTextNode("");
        if (el._olText.data !== w.text) el._olText.data = w.text;
      } else if (el._olText) { el._olText.remove(); el._olText = null; }
    }
    // every element in its place: text first, then children by (pos, kind, key)
    const children = new Map();
    for (const [i, w] of want) {
      if (!reach.get(i)) continue;
      if (!children.has(w.parent)) children.set(w.parent, []);
      children.get(w.parent).push(i);
    }
    const order = (a, b) => {
      const x = want.get(a), y = want.get(b);
      return x.pos - y.pos || (x.kind < y.kind ? -1 : x.kind > y.kind ? 1 : x.key - y.key);
    };
    const place = (parentEl, pid) => {
      const list = (children.get(pid) || []).sort(order);
      const kids = [];
      if (parentEl._olText) kids.push(parentEl._olText);
      for (const i of list) kids.push(els.get(i));
      let at = 0;
      for (const k of kids) {
        if (parentEl.childNodes[at] !== k) parentEl.insertBefore(k, parentEl.childNodes[at] || null);
        at++;
      }
      while (parentEl.childNodes.length > at) parentEl.removeChild(parentEl.lastChild);
      for (const i of list) place(els.get(i), i);
    };
    place(app, ROOT);
  }

  // what the browser tells every tick, for the inputs the program declares
  let declared = new Set();
  const PREFIX = "ol:";
  function env() {
    const e = {};
    if (declared.has("now")) e.now = [[Date.now()]];
    if (declared.has("param")) e.param = [...new Map([...new URLSearchParams(location.search)].reverse())].reverse(); // first value of each
    if (declared.has("random")) {
      const b = crypto.getRandomValues(new Uint8Array(16));
      e.random = [[Array.from(b, x => x.toString(16).padStart(2, "0")).join("")]];
    }
    if (declared.has("stored")) {
      e.stored = [];
      try {
        for (let i = 0; i < localStorage.length; i++) {
          const k = localStorage.key(i);
          if (k && k.startsWith(PREFIX)) e.stored.push([k.slice(PREFIX.length), localStorage.getItem(k)]);
        }
      } catch (_) { /* storage blocked: nothing stored */ }
    }
    return e;
  }
  function save(rows) {
    for (const [k, v] of rows || [])
      try { if (v === "") localStorage.removeItem(PREFIX + k); else localStorage.setItem(PREFIX + k, String(v)); }
      catch (_) { /* storage blocked */ }
  }

  function handle(r) {
    save(r.out && r.out.store);
    for (const text of r.send || []) if (ws && ws.readyState === 1) ws.send(text);
    // the copy of the server's state changed without a tick: derive the page
    // again, once for a burst of changes (a snapshot is one message per fact)
    if (r.synced) {
      if (!resync) { resync = true; setTimeout(() => { resync = false; handle(prog.tick(env())); }, 0); }
      return;
    }
    render(r.out || {});
    // the program's own state changed in this tick (a toggle, a selection):
    // draw what it now shows at once, rather than at the next event
    if (r.changed && !again) { again = true; try { handle(prog.tick(env())); } finally { again = false; } }
  }
  let again = false;
  let resync = false;
  const act = inputs => { if (prog) handle(prog.tick(Object.assign(env(), inputs))); };

  app.addEventListener("click", e => {
    const t = e.target.closest("button, a, input[type=checkbox], input[type=radio], [data-click]");
    if (!t || !t._ol || !app.contains(t)) return;
    if (t.tagName === "A") e.preventDefault();
    if (t.tagName === "BUTTON" && t.form && t.type === "submit") return; // its form's submission follows
    act({ click: [[t._ol[0], t._ol[1]]] });
  });
  // a widget (a custom element the client program loads) reports what
  // happened as CustomEvent("ol", {detail: {name, value}}), which becomes
  // widget(kind, key, name, value) for the element ol drew it as
  app.addEventListener("ol", e => {
    let t = e.target;
    while (t && !t._ol && t !== app) t = t.parentNode || t.host;
    if (!t || !t._ol || !e.detail) return;
    act({ widget: [[t._ol[0], t._ol[1], String(e.detail.name), String(e.detail.value)]] });
  });
  app.addEventListener("submit", e => {
    const f = e.target;
    e.preventDefault();
    if (!f._ol) return;
    const fields = [];
    for (const el of f.elements)
      if (el.name && !el.disabled && ((el.type !== "checkbox" && el.type !== "radio") || el.checked))
        fields.push([el.name, String(el.value)]);
    act({ submitted: [[f._ol[0], f._ol[1]]], field: fields });
    f.reset();
  });

  // `ol run --dev`: the server says when the program changed (reload) and
  // how its proof is going; a small badge shows it, and a failure's text
  let dev = false;
  const DEV = "\u0001ol-dev ";
  let badge = null;
  function devMessage(m) {
    if (m.kind === "reload") { location.reload(); return; }
    if (!badge) {
      badge = document.createElement("div");
      badge.style.cssText = "position:fixed;right:12px;bottom:12px;z-index:2147483647;max-width:min(720px,90vw);" +
        "font:12px/1.4 ui-monospace,monospace;color:#fff;background:#1b1b1f;border:1px solid #444;padding:6px 10px;" +
        "box-shadow:0 4px 18px rgba(0,0,0,.4);cursor:pointer;white-space:pre-wrap;max-height:60vh;overflow:auto";
      badge.addEventListener("click", () => { badge.dataset.open = badge.dataset.open ? "" : "1"; show(); });
      document.body.appendChild(badge);
    }
    badge.state = m.state; badge.text = m.text || "";
    badge.dataset.open = (m.state === "failed" || m.state === "error") ? "1" : "";
    show();
  }
  function show() {
    const label = { proving: "ol: proving\u2026", proved: "ol: proved \u2713", failed: "ol: NOT proved (click)", error: "ol: does not compile" }[badge.state] || badge.state;
    badge.style.borderColor = { proving: "#b58900", proved: "#2aa198", failed: "#dc322f", error: "#dc322f" }[badge.state] || "#444";
    badge.textContent = badge.dataset.open && badge.text ? label + "\n\n" + badge.text : label;
  }

  function connect() {
    ws = new WebSocket((location.protocol === "https:" ? "wss://" : "ws://") + location.host + "/ws");
    ws.onopen = () => { prog.reset(); act({ connected: [[]] }); };
    ws.onmessage = e => {
      if (dev && typeof e.data === "string" && e.data.startsWith(DEV)) { devMessage(JSON.parse(e.data.slice(DEV.length))); return; }
      handle(prog.receive(e.data, env()));
    };
    ws.onclose = () => setTimeout(connect, 1000);
  }
  // compiled, and its properties proved, by ol before the server started: here it only runs
  fetch("/client.olc").then(r => { dev = r.headers.get("X-OL-Dev") === "1"; return r.text(); }).then(text => {
    try { prog = OL.load(text); }
    catch (e) { app.textContent = "client.olc: " + e.message; throw e; }
    console.info("client program\n" + prog.report().join("\n"));
    declared = new Set(prog.inputs());
    return fetch("/widgets.json").then(r => r.ok ? r.json() : []).catch(() => [])
      .then(urls => Promise.all(urls.map(u => import(u).catch(err => console.error("widget " + u, err)))));
  }).then(() => {
    if (declared.has("now")) setInterval(() => act({}), 1000);
    act({});
    connect();
  });
})();
