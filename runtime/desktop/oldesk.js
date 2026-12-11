// oldesk.js: the desktop host's side of the page, loaded before ol-dom.js.
//
// window.olhost is what ol-dom.js drives instead of ol.js and a server: a
// tick goes to the native host (the binding __ol_tick), which runs it on the
// verified core and sends the result back to olhost._result. Widgets reach
// the app's processes through olhost.pty; a terminal's bytes go straight
// between the process and its widget, never through a tick.
(function () {
  "use strict";
  const HIST_MAX = 2 * 1024 * 1024; // bytes of output kept per process, replayed to a new view
  const hist = new Map(); // pty id -> { chunks: Uint8Array[], size }
  const subs = new Map(); // pty id -> Set of callbacks
  const asked = new Set(); // the pty ids whose output this page asked the host for
  const texts = new Map(); // pipe id -> the text its command printed
  const watchers = new Map(); // pipe id -> Set of callbacks
  const decode = s => { const b = atob(s), u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return u; };

  const host = {
    inputs: () => OL_INPUTS,
    // a web page (http or https) in the system's browser
    open: url => { __ol_open(String(url)); },
    tick: inputs => { __ol_tick(inputs); },
    handle: null, // set by ol-dom.js
    act: null,    // set by ol-dom.js
    _result(r) { if (host.handle) host.handle(r); },
    _data(id, s) {
      const bytes = decode(s);
      let h = hist.get(id);
      if (!h) hist.set(id, h = { chunks: [], size: 0 });
      h.chunks.push(bytes); h.size += bytes.length;
      while (h.size > HIST_MAX && h.chunks.length > 1) h.size -= h.chunks.shift().length;
      for (const cb of subs.get(id) || []) cb(bytes);
    },
    _forget(id) { hist.delete(id); },
    // what a pipe(rid, id, cmd, cwd) printed: olhost.text.get(id), and
    // olhost.text.watch(id, cb) for each new output (returns a function that stops it)
    _text(id, s) {
      const b = decode(s);
      const t = new TextDecoder().decode(b);
      texts.set(id, t);
      for (const cb of watchers.get(id) || []) cb(t);
    },
    text: {
      get: id => texts.get(id),
      watch(id, cb) {
        if (!watchers.has(id)) watchers.set(id, new Set());
        watchers.get(id).add(cb);
        if (texts.has(id)) cb(texts.get(id));
        return () => { const s = watchers.get(id); if (s) s.delete(cb); };
      },
    },
    pty: {
      // cb(Uint8Array) for everything the process printed so far, then for each new chunk;
      // returns a function that stops it
      // (the host sends a process's output only to the pages that attach to
      // it: the first attach asks for it, and what was printed so far comes
      // then, as its first chunk)
      attach(id, cb) {
        if (!subs.has(id)) subs.set(id, new Set());
        subs.get(id).add(cb);
        if (!asked.has(id)) { asked.add(id); __ol_pty_attach(id); }
        for (const c of (hist.get(id) || { chunks: [] }).chunks) cb(c);
        return () => { const s = subs.get(id); if (s) s.delete(cb); };
      },
      write(id, text) { __ol_pty_input(id, String(text)); },
      resize(id, cols, rows) { __ol_pty_resize(id, cols | 0, rows | 0); },
      // the text a terminal shows (and its scrollback), as plain lines: kept
      // by the host, and shown again when the app next starts
      snapshot(id, text) { __ol_pty_snapshot(id, String(text)); },
    },
  };
  // Terminals drawn by the app's terminal program (terminal "std/term.ol"):
  // the host sends each one's page (olhost._term), drawn into the elements
  // with data-term="ID" by ol-dom.js's renderer; a key, a paste, focus and
  // the element's size in cells go back to the host (__ol_term).
  const termPages = new Map();
  let lastCell = null;
  const sizedExact = new WeakSet();
  host._term = (id, out) => {
    termPages.set(id, out);
    for (const el of document.querySelectorAll('[data-term="' + id + '"]')) {
      if (host.renderInto) host.renderInto(el, out);
      if (!sizedExact.has(el)) measure(el);
    }
  };
  // the size of a cell, in the font of the screen the program drew (before
  // the first draw, reuse the last measured cell so a new terminal can size
  // itself immediately instead of starting at a fallback size and redrawing)
  const cell = el => {
    const scr = el.firstElementChild;
    if (!scr) return lastCell;
    const cs = getComputedStyle(scr);
    const c = cell.canvas || (cell.canvas = document.createElement("canvas").getContext("2d"));
    c.font = cs.font;
    const w = c.measureText("MMMMMMMMMM").width / 10;
    const h = parseFloat(cs.lineHeight) || parseFloat(cs.fontSize) * 1.2;
    if (w > 0 && h > 0) { lastCell = { w, h }; return lastCell; }
    return lastCell;
  };
  const sized = new WeakMap();
  const measure = el => {
    if (!el.isConnected || !el.offsetWidth) return;
    const exact = !!el.firstElementChild;
    const c = cell(el);
    if (!c) return;
    const pad = parseFloat(getComputedStyle(el).paddingLeft) + parseFloat(getComputedStyle(el).paddingRight);
    const cols = Math.max(2, Math.floor((el.clientWidth - pad) / c.w)), rows = Math.max(1, Math.floor((el.clientHeight - 4) / c.h));
    if (exact) sizedExact.add(el);
    const key = cols + "x" + rows;
    if (sized.get(el) === key) return;
    sized.set(el, key);
    __ol_term(+el.dataset.term, "size", cols, rows);
  };
  // What this window shows: the terminals whose element can be seen (it has a
  // size, and it and what it is in are not hidden), and whether the window
  // itself can be (not minimized, not a hidden document). The host is told
  // when that changes: it draws a terminal only while a window shows it, and
  // a window's page only while the window can be seen; what comes to show is
  // drawn then.
  let minimized = false, shownKey = null;
  const seen = el => el.isConnected && el.offsetWidth > 0 && el.offsetHeight > 0 && getComputedStyle(el).visibility !== "hidden";
  const reportShown = () => {
    const visible = !minimized && !document.hidden;
    const ids = [];
    if (visible) for (const el of document.querySelectorAll("[data-term]")) { const id = +el.dataset.term; if (seen(el) && !ids.includes(id)) ids.push(id); }
    ids.sort((a, b) => a - b);
    const key = visible + ":" + ids.join(",");
    if (key === shownKey) return;
    shownKey = key;
    __ol_term(0, "shown", ids, visible);
  };
  host._minimized = m => { minimized = !!m; reportShown(); };
  document.addEventListener("visibilitychange", reportShown);
  const observer = typeof ResizeObserver === "function" ? new ResizeObserver(entries => { for (const e of entries) measure(e.target); reportShown(); }) : null;
  // after each page: the terminal elements it drew, filled and watched
  host.rendered = () => {
    for (const el of document.querySelectorAll("[data-term]")) {
      if (!el._olSub && termPages.has(+el.dataset.term) && host.renderInto) host.renderInto(el, termPages.get(+el.dataset.term));
      if (observer && !el._olObserved) { el._olObserved = true; observer.observe(el); }
      if (!sized.has(el)) measure(el);
    }
    reportShown();
  };
  const termOf = t => t && t.closest ? t.closest("[data-term]") : null;
  document.addEventListener("keydown", e => {
    const el = termOf(e.target);
    if (!el || e.isComposing || e.key === "Dead" || e.key === "Process") return;
    // the app's own keys (data-keys) are the app's
    let k = e.key.toLowerCase();
    if (k === " ") k = "space";
    const mod = e.ctrlKey || e.metaKey;
    const combo = (mod ? "mod+" : "") + (e.altKey ? "alt+" : "") + (e.shiftKey && (mod || e.altKey || k.length > 1) ? "shift+" : "") + k;
    if (el.dataset.keys && el.dataset.keys.split(/\s+/).includes(combo)) return;
    // copy what is selected; paste what is copied
    const sel = String(window.getSelection && window.getSelection());
    if (mod && k === "c" && sel) return;
    // (the host reads the system's clipboard: a page's clipboard API is
    // refused in some web views, macOS's among them)
    if ((mod && k === "v") || (e.shiftKey && k === "insert")) {
      e.preventDefault();
      __ol_term(+el.dataset.term, "paste_clipboard");
      return;
    }
    if (["Shift", "Control", "Alt", "Meta", "CapsLock"].includes(e.key)) return;
    e.preventDefault();
    const mods = (e.shiftKey ? 1 : 0) + (e.altKey ? 2 : 0) + (e.ctrlKey ? 4 : 0) + (e.metaKey ? 8 : 0);
    __ol_term(+el.dataset.term, "key", e.key, mods, e.key.length <= 2 ? e.key : "");
  }, true);
  document.addEventListener("paste", e => {
    const el = termOf(e.target);
    if (!el) return;
    e.preventDefault();
    __ol_term(+el.dataset.term, "paste", e.clipboardData ? e.clipboardData.getData("text") : "");
  }, true);
  // ctrl+click on a web address a terminal shows (drawn with data-url): opened in the browser
  document.addEventListener("click", e => {
    const u = e.target && e.target.closest ? e.target.closest("[data-term] [data-url]") : null;
    if (!u || !u.dataset.url || !(e.ctrlKey || e.metaKey)) return;
    e.preventDefault();
    e.stopPropagation();
    host.open(u.dataset.url);
  }, true);
  // An element with data-wheel-x (a row of tabs) scrolls sideways with the
  // wheel when it overflows.
  document.addEventListener("wheel", e => {
    const el = e.target && e.target.closest ? e.target.closest("[data-wheel-x]") : null;
    if (!el || el.scrollWidth <= el.clientWidth || !e.deltaY || e.deltaX) return;
    e.preventDefault();
    el.scrollLeft += e.deltaY;
  }, { capture: true, passive: false });
  // the wheel: lines up (positive) or down, at the cell under the mouse. A
  // trackpad sends many small moves: they add up, and a line goes once they
  // make one (a line and a half of pixels; a mouse's notch, about four).
  let wheelAcc = 0;
  document.addEventListener("wheel", e => {
    const el = termOf(e.target);
    if (!el || !e.deltaY) return;
    e.preventDefault();
    const c = cell(el) || { w: 8, h: 16 };
    const unit = c.h * 1.5;
    const px = e.deltaMode === 1 ? e.deltaY * c.h : e.deltaMode === 2 ? e.deltaY * el.clientHeight : e.deltaY;
    if (wheelAcc && Math.sign(wheelAcc) !== Math.sign(-px)) wheelAcc = 0;
    wheelAcc += -px;
    const lines = Math.trunc(wheelAcc / unit);
    if (!lines) return;
    wheelAcc -= lines * unit;
    const r = el.getBoundingClientRect(), cs = getComputedStyle(el);
    const col = Math.max(0, Math.floor((e.clientX - r.left - parseFloat(cs.paddingLeft)) / c.w));
    const row = Math.max(0, Math.floor((e.clientY - r.top - parseFloat(cs.paddingTop)) / c.h));
    __ol_term(+el.dataset.term, "wheel", lines, col, row);
  }, { capture: true, passive: false });
  document.addEventListener("focusin", e => { const el = termOf(e.target); if (el) __ol_term(+el.dataset.term, "focus", true); }, true);
  document.addEventListener("focusout", e => { const el = termOf(e.target); if (el) __ol_term(+el.dataset.term, "focus", false); }, true);
  window.olhost = host;
  // focus, from the start (ol-dom.js sets host.act as it loads, right after this)
  window.addEventListener("focus", () => host.act && host.act({ focused: [[true]] }));
  window.addEventListener("blur", () => host.act && host.act({ focused: [[false]] }));
  setTimeout(() => host.act && host.act({ focused: [[document.hasFocus()]] }), 0);

  // An element drawn with data-drag-out can be torn off: dragged out of the
  // window, it gives dragged_out(kind, key) as soon as the mouse leaves the
  // window (the app opens a window for it, which the host moves with the
  // mouse until it is let go). Inside the window, a label follows the mouse:
  // the element's data-drag-label, or its first line of text, and a hint
  // (its data-drag-hint, or one about a new window).
  //
  // Let go over an element drawn with data-drop, it gives
  // dropped(kind, key, onto, onto_key, at): data-drop lists where on it a
  // drop can land, "before after" (its left or right half) or "left center
  // right" (thirds); while the mouse is over it, the element has data-drop-at
  // set to where, for the page's CSS to show.
  let drag = null;
  let over = null;
  const setOver = (el, at) => {
    if (over && (over.el !== el || over.at !== at)) over.el.removeAttribute("data-drop-at");
    over = el ? { el, at } : null;
    if (over) el.setAttribute("data-drop-at", at);
  };
  const dropAt = (x, y) => {
    const t = document.elementFromPoint(x, y);
    const el = t && t.closest ? t.closest("[data-drop]") : null;
    if (!el || !el._ol || el === drag.el || drag.el.contains(el)) return null;
    const zones = el.getAttribute("data-drop").split(/\s+/).filter(Boolean);
    const r = el.getBoundingClientRect();
    const f = r.width > 0 ? (x - r.left) / r.width : 0.5;
    let at = null;
    if (zones.includes("before") || zones.includes("after")) at = f < 0.5 ? "before" : "after";
    else at = f < 1 / 3 ? "left" : f > 2 / 3 ? "right" : "center";
    if (!zones.includes(at)) return null;
    return { el, at };
  };
  const THRESHOLD = 6;
  const endDrag = e => {
    if (!drag) return;
    if (drag.moved && !drag.out && e && e.type === "pointerup") {
      const d = dropAt(e.clientX, e.clientY);
      if (d && host.act) host.act({ dropped: [[drag.k[0], drag.k[1], d.el._ol[0], d.el._ol[1], d.at]] });
    }
    setOver(null);
    if (drag.ghost) drag.ghost.remove();
    drag.el.classList.remove("ol-dragging");
    document.documentElement.classList.remove("ol-drag-active");
    if (drag.moved) {
      // the click that ends a drag is not a click
      const swallow = ev => { ev.stopPropagation(); ev.preventDefault(); };
      window.addEventListener("click", swallow, { capture: true, once: true });
      setTimeout(() => window.removeEventListener("click", swallow, { capture: true }), 0);
    }
    drag = null;
  };
  const ghostOf = el => {
    const g = document.createElement("div");
    g.className = "ol-drag-ghost";
    const label = el.dataset.dragLabel || (el.innerText || "").trim().split("\n")[0];
    g.innerHTML = '<div class="ol-drag-title"></div><div class="ol-drag-hint"></div>';
    g.firstChild.textContent = label;
    g.lastChild.textContent = el.dataset.dragHint || "Drop outside the window to open it in a new one";
    Object.assign(g.style, {
      position: "fixed", left: "0", top: "0", zIndex: "2147483647", pointerEvents: "none",
      padding: "9px 13px", borderRadius: "10px", maxWidth: "280px",
      background: "rgba(23,28,40,.96)", color: "#dfe4ec", border: "1px solid rgba(245,192,111,.55)",
      boxShadow: "0 14px 40px rgba(0,0,0,.5)", font: "600 13px system-ui, sans-serif",
      transform: "translate(-9999px,0) rotate(-2deg)", transition: "opacity .12s", whiteSpace: "nowrap",
    });
    Object.assign(g.lastChild.style, { font: "400 11px system-ui, sans-serif", color: "#9aa3b2", marginTop: "3px" });
    document.body.appendChild(g);
    return g;
  };
  document.addEventListener("pointerdown", e => {
    if (e.button !== 0 || drag) return;
    const el = e.target && e.target.closest ? e.target.closest("[data-drag-out]") : null;
    if (!el || !el._ol) return;
    // a field inside it does its own thing; a button inside still clicks
    // when the mouse does not move (the pointer is captured only once it does)
    const f = e.target.closest("input, textarea, select");
    if (f && el.contains(f)) return;
    drag = { el, k: el._ol, x: e.clientX, y: e.clientY, pid: e.pointerId, moved: false, out: false, ghost: null };
  }, true);
  document.addEventListener("pointermove", e => {
    if (!drag) return;
    if (!drag.moved) {
      if (Math.hypot(e.clientX - drag.x, e.clientY - drag.y) < THRESHOLD) return;
      drag.moved = true;
      try { drag.el.setPointerCapture(drag.pid); } catch (_) { /* gone */ }
      drag.ghost = ghostOf(drag.el);
      drag.el.classList.add("ol-dragging");
      document.documentElement.classList.add("ol-drag-active");
      window.getSelection && window.getSelection().removeAllRanges();
    }
    const out = e.clientX < 0 || e.clientY < 0 || e.clientX >= window.innerWidth || e.clientY >= window.innerHeight;
    if (out && !drag.out) {
      drag.out = true;
      drag.ghost.style.opacity = "0";
      setOver(null);
      if (host.act) host.act({ dragged_out: [[drag.k[0], drag.k[1]]] });
    }
    if (!drag.out) { const d = dropAt(e.clientX, e.clientY); setOver(d && d.el, d && d.at); }
    if (!drag.out) drag.ghost.style.transform = `translate(${e.clientX + 14}px, ${e.clientY + 12}px) rotate(-2deg)`;
  }, true);
  document.addEventListener("pointerup", endDrag, true);
  document.addEventListener("pointercancel", endDrag, true);
  document.addEventListener("lostpointercapture", e => { if (drag && drag.out) endDrag(); }, true);
  // A page's own title bar (with <meta name="ol-window" content="frameless">
  // in its shell, the host draws none): an element with data-window="drag"
  // moves the window (a double click maximizes it), and buttons with
  // data-window="min", "max" or "close" do that. While the window is
  // maximized, the page's root element has the class ol-maximized.
  // On macOS a frameless window keeps the OS's own buttons, over the page's
  // top left: the root has the class ol-mac, so a page's title bar leaves
  // them room and draws no min, max or close of its own.
  if (/Mac/.test(navigator.platform || navigator.userAgent)) document.documentElement.classList.add("ol-mac");
  host.maximized = false;
  host._maximized = m => { host.maximized = m; document.documentElement.classList.toggle("ol-maximized", m); };
  document.addEventListener("mousedown", e => {
    if (e.button !== 0) return;
    const t = e.target && e.target.closest ? e.target.closest("[data-window]") : null;
    if (!t || t.getAttribute("data-window") !== "drag" || e.target.closest("button, a, input")) return;
    e.preventDefault();
    __ol_window(e.detail === 2 ? "max" : "drag");
  }, true);
  document.addEventListener("click", e => {
    const t = e.target && e.target.closest ? e.target.closest("[data-window]") : null;
    const a = t && t.getAttribute("data-window");
    if (!a || a === "drag") return;
    e.stopPropagation();
    e.preventDefault();
    __ol_window(a);
  }, true);

  // a native drag would take the mouse away
  document.addEventListener("dragstart", e => {
    if (e.target && e.target.closest && e.target.closest("[data-drag-out]")) e.preventDefault();
  }, true);
})();
