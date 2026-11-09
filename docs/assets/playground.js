// The docs' examples, made live: every <figure class="ol"> holds a program
// (<script type="text/x-ol">) and, optionally, tick lines
// (<script type="text/x-ticks">, see ticks.js). Each becomes an editor and a
// ledger: what the compiler proved, or why it did not, and what each tick
// did. data-live draws the program's page (node, text and attr facts) with
// the real renderer, ol-dom.js, in a sandboxed frame.
//
// Compiling and running happen in play/worker.js, on the compiler built to
// WebAssembly; this file only draws.
(async function () {
  "use strict";
  const { formatCode } = await import('../content/code-style.mjs');

  // ---------- the worker ----------

  const worker = new Worker("play/worker.js");
  let nextId = 1;
  const waiting = new Map();
  worker.onmessage = e => {
    const done = waiting.get(e.data.id);
    waiting.delete(e.data.id);
    if (done) done(e.data);
    engineReady(e.data.engine);
  };
  worker.onerror = () => {
    for (const el of document.querySelectorAll("[data-engine]"))
      el.textContent = "The compiler did not load. Build it with docs/build.sh, then serve docs/ over HTTP.";
  };
  const ask = q => new Promise(resolve => { q.id = nextId++; waiting.set(q.id, resolve); worker.postMessage(q); });

  let engineShown = false;
  function engineReady(engine) {
    if (engineShown || !engine) return;
    engineShown = true;
    for (const el of document.querySelectorAll("[data-engine]")) {
      el.textContent = engine === "WebAssembly"
        ? "Compiler loaded: running on WebAssembly in this tab."
        : "Compiler loaded: running on JavaScript (this browser has no Wasm GC).";
      el.classList.add("ready");
    }
  }

  // ---------- highlighting ----------

  const KEYWORDS = new Set((
    "input output state view key keep rebuild add update upsert delete prefer next always answers by else " +
    "checked foreign references promise eventually on fn enum type newtype refine where route use as with " +
    "param export not if then else let in fold from match init page serve client to server shared own"
  ).split(" "));
  const BUILTINS = new Set("collect count sum min max true false none some nil ok err".split(" "));
  const TYPES = new Set("int str bool unit list option result html".split(" "));
  const TOKEN = /(\/\/[^\n]*)|("""[\s\S]*?(?:"""|$))|("(?:[^"\\\n]|\\.)*"?|'(?:[^'\\\n]|\\.)*'?)|(\d+)|([A-Za-z_][A-Za-z0-9_]*(?:#[a-z_]+)?)/g;
  const esc = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

  function highlight(src) {
    let out = "", last = 0, m;
    TOKEN.lastIndex = 0;
    while ((m = TOKEN.exec(src))) {
      out += esc(src.slice(last, m.index));
      const t = m[0];
      let cls = null;
      if (m[1]) cls = "c";
      else if (m[2] || m[3]) cls = "s";
      else if (m[4]) cls = "n";
      else if (KEYWORDS.has(t)) cls = "k";
      else if (BUILTINS.has(t)) cls = "b";
      else if (TYPES.has(t) || /^[A-Z]/.test(t)) cls = "t";
      else if (src[TOKEN.lastIndex] === "(") cls = "r";
      out += cls ? t.split('\n').map(text => '<span class="' + cls + '">' + esc(text) + "</span>").join('\n') : esc(t);
      last = TOKEN.lastIndex;
    }
    return out + esc(src.slice(last));
  }

  // ---------- values and facts ----------

  const show = v => typeof v === "string" ? JSON.stringify(v) : typeof v === "bigint" ? v.toString() : String(v);
  const fact = (name, row) => name + "(" + row.map(show).join(", ") + ")";
  const PAGE = new Set(["node", "text", "attr", "set_text"]);
  const el = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };

  // ---------- one example ----------

  let liveCount = 0;

  function setup(fig) {
    const srcEl = fig.querySelector('script[type="text/x-ol"]');
    const ticksEl = fig.querySelector('script[type="text/x-ticks"]');
    const original = formatCode(dedent(srcEl.textContent));
    const originalTicks = ticksEl ? dedent(ticksEl.textContent) : null;
    const live = fig.hasAttribute("data-live");
    const key = live ? "live" + ++liveCount : null;

    const bench = el("div", "bench");
    // the editor: a highlighted copy under a transparent textarea
    const editor = el("div", "editor");
    const gutter = el("pre", "gutter");
    gutter.setAttribute("aria-hidden", "true");
    const scroller = el("div", "code");
    const hl = el("pre", "hl");
    hl.setAttribute("aria-hidden", "true");
    const ta = el("textarea");
    ta.spellcheck = false;
    ta.setAttribute("autocapitalize", "off");
    ta.setAttribute("autocomplete", "off");
    ta.setAttribute("aria-label", "OL program" + (fig.dataset.name ? ": " + fig.dataset.name : ""));
    ta.value = original;
    scroller.append(hl, ta);
    editor.append(gutter, scroller);
    const tools = el("div", "tools");
    const reset = el("button", "quiet", "Reset");
    reset.type = "button";
    reset.hidden = true;
    tools.append(reset);

    const ledger = el("div", "ledger");
    ledger.setAttribute("aria-live", "polite");
    const verdict = el("p", "verdict", "Checking…");
    const proof = el("div", "proof");
    ledger.append(verdict, proof);

    let frame = null, frameWrap = null;
    if (live) {
      frameWrap = el("div", "frame");
      frame = document.createElement("iframe");
      // forms, so a submit reaches ol-dom.js (which cancels it); never same-origin
      frame.setAttribute("sandbox", "allow-scripts allow-forms");
      frame.title = "The program's page, drawn from its facts";
      frameWrap.append(frame);
    }

    let tickTa = null, trace = null;
    if (originalTicks !== null || live) {
      const runs = el("div", "runs");
      const head = el("div", "runs-head");
      head.append(el("h4", null, live ? "What each tick did" : "Ticks"));
      if (!live) {
        const hint = el("span", "hint", "one per line; edit and they run again");
        head.append(hint);
      }
      runs.append(head);
      if (!live) {
        tickTa = el("textarea", "ticks");
        tickTa.spellcheck = false;
        tickTa.value = originalTicks;
        tickTa.rows = Math.max(2, originalTicks.split("\n").length);
        tickTa.setAttribute("aria-label", "Tick lines");
        runs.append(tickTa);
      }
      trace = el("ol", "trace");
      runs.append(trace);
      ledger.append(runs);
    }

    bench.append(editor, ledger);
    const body = fig.querySelector("figcaption");
    fig.insertBefore(tools, body);
    fig.insertBefore(bench, tools);
    if (frameWrap) fig.insertBefore(frameWrap, bench);

    // ---- editing ----
    let badLine = 0; // the line the compiler's error points at, kept across redraws
    function sync() {
      hl.innerHTML = highlight(ta.value).split("\n").map(line => '<span class="source-line">' + (line || '\u200b') + '</span>').join('');
      const n = ta.value.split("\n").length;
      let g = "";
      for (let i = 1; i <= n; i++) g += '<span data-l="' + i + '"' + (i === badLine ? ' class="bad"' : "") + ">" + i + "</span>";
      gutter.innerHTML = g;
      [...hl.children].forEach((line, i) => { gutter.children[i].style.height = line.getBoundingClientRect().height + 'px'; });
      ta.style.height = Math.ceil(hl.getBoundingClientRect().height) + "px";
      ta.style.width = scroller.clientWidth + "px";
      if (tickTa) { tickTa.style.height = 'auto'; tickTa.style.height = (tickTa.scrollHeight + 2) + 'px'; }
      reset.hidden = ta.value === original && (!tickTa || tickTa.value === originalTicks);
    }
    ta.addEventListener("keydown", e => {
      if (e.key === "Tab" && !e.shiftKey) {
        e.preventDefault();
        const s = ta.selectionStart;
        ta.setRangeText("  ", s, ta.selectionEnd, "end");
        ta.dispatchEvent(new Event("input"));
      }
    });
    let timer = null;
    const soon = () => { clearTimeout(timer); timer = setTimeout(go, 350); };
    ta.addEventListener("input", () => { sync(); soon(); });
    if (tickTa) tickTa.addEventListener("input", () => { tickTa.rows = Math.max(2, tickTa.value.split("\n").length); sync(); soon(); });
    reset.addEventListener("click", () => {
      ta.value = original;
      if (tickTa) { tickTa.value = originalTicks; tickTa.rows = Math.max(2, originalTicks.split("\n").length); }
      sync();
      go();
    });
    new ResizeObserver(sync).observe(scroller);

    const jump = line => {
      const lines = ta.value.split("\n");
      let at = 0;
      for (let i = 0; i < line - 1 && i < lines.length; i++) at += lines[i].length + 1;
      ta.focus();
      ta.setSelectionRange(at, at + (lines[line - 1] || "").length);
    };

    // ---- the ledger ----
    function showCompile(r) {
      proof.textContent = "";
      for (const s of gutter.querySelectorAll(".bad")) s.classList.remove("bad");
      badLine = 0;
      fig.classList.toggle("failing", !r.ok);
      if (!r.ok) {
        const e = r.errors[0] || { line: 0, col: 0, msg: "it does not compile" };
        const first = e.msg.split("\n")[0];
        verdict.className = "verdict no";
        verdict.textContent = "";
        verdict.append(el("span", "mark", "✗"), document.createTextNode(" " + capital(first)));
        if (e.line > 0) {
          const a = el("button", "at", "line " + e.line);
          a.type = "button";
          a.addEventListener("click", () => jump(e.line));
          verdict.append(document.createTextNode(" "), a);
          badLine = e.line;
          const g = gutter.querySelector('[data-l="' + e.line + '"]');
          if (g) g.classList.add("bad");
        }
        const rest = e.msg.split("\n").slice(1).join("\n").replace(/^\n+/, "");
        if (rest.trim()) proof.append(el("pre", "why", rest));
        for (const l of r.printed || []) proof.append(el("pre", "note", l));
        return;
      }
      const warned = r.report.some(l => l.startsWith("WARNING"));
      verdict.className = "verdict " + (warned ? "warn" : "yes");
      verdict.textContent = "";
      const claims = r.report.filter(l => /^  (\d+ |proved|not proved|inferred)/.test(l) || /^\s+\d+\s/.test(l)).length;
      verdict.append(
        el("span", "mark", warned ? "!" : "✓"),
        document.createTextNode(" " + (warned
          ? "Compiles, with outcomes left to run-time checks"
          : claims ? "Compiles, and every claim is proved" : "Compiles: types, strata and termination checked"))
      );
      const list = el("ul", "claims");
      for (const line of r.report) {
        if (line.startsWith("ok:")) { proof.append(el("p", "summary", line.slice(4).replace("; verified checker accepted", ""))); continue; }
        if (/^\S.*:$/.test(line)) { list.append(el("li", "group", line.slice(0, -1))); continue; }
        const li = el("li", line.startsWith("WARNING") ? "warning" : /^\s*not proved/.test(line) ? "warning" : "claim");
        const m = /^\s+(\d+)\s+(.*)$/.exec(line);
        if (m) {
          const a = el("button", "at", "line " + m[1]);
          a.type = "button";
          a.addEventListener("click", () => jump(+m[1]));
          li.append(a, document.createTextNode(" " + m[2].replace(/\s+\((\d+) rules?\)$/, "")));
        } else li.textContent = line.trim().replace(/^proved: /, "");
        list.append(li);
      }
      if (list.childNodes.length) proof.append(list);
    }

    function stateDiff(before, after) {
      const lines = [];
      for (const name of Object.keys(after)) {
        const was = new Set((before[name] || []).map(r => fact(name, r)));
        const now = new Set(after[name].map(r => fact(name, r)));
        for (const f of now) if (!was.has(f)) lines.push(["add", f]);
        for (const f of was) if (!now.has(f)) lines.push(["del", f]);
      }
      return lines;
    }

    let tickNo = 100;
    function showStep(s, before, label) {
      const li = el("li", "step" + (s.error ? " refused" : ""));
      const id = el("span", "rid", s.parse ? "–" : "#" + ++tickNo);
      const what = el("div", "what");
      what.append(el("code", "in", label));
      if (s.error) {
        what.append(el("div", "err", (s.parse ? "Not a tick: " : "Refused: ") + s.error));
      } else {
        const outs = el("div", "outs");
        let page = 0;
        for (const [name, rows] of Object.entries(s.out || {})) {
          if (PAGE.has(name)) { page += rows.length; continue; }
          for (const row of rows) outs.append(el("code", "out", fact(name, row)));
        }
        for (const m of s.send || []) outs.append(el("code", "send", "to the server, encoded: " + m));
        if (page) outs.append(el("span", "page", page + " page facts, drawn above"));
        for (const [kind, f] of stateDiff(before, s.state)) outs.append(el("code", kind, (kind === "add" ? "+ " : "− ") + f));
        if (!outs.childNodes.length) outs.append(el("span", "nothing", "nothing derived, state unchanged"));
        what.append(outs);
      }
      li.append(id, what);
      trace.append(li);
      return s.state || before;
    }

    function finalState(st) {
      const names = Object.keys(st || {});
      if (!names.length) return;
      const li = el("li", "final");
      li.append(el("span", "rid", ""));
      const what = el("div", "what");
      what.append(el("span", "label", "State after the last tick"));
      const outs = el("div", "outs");
      for (const n of names) for (const row of st[n]) outs.append(el("code", "out", fact(n, row)));
      if (!outs.childNodes.length) outs.append(el("span", "nothing", "empty"));
      what.append(outs);
      li.append(what);
      trace.append(li);
    }

    // ---- live pages ----
    let liveState = {};
    function openFrame(inputs) {
      const ol = new URL("play/ol-dom.js", location.href).href;
      const css = new URL("assets/frame.css", location.href).href;
      frame.srcdoc =
        '<!doctype html><meta charset="utf-8"><link rel="stylesheet" href="' + css + '"><div id="app"></div>' +
        "<script>(function(){var K=" + JSON.stringify(key) + ",I=" + JSON.stringify(inputs) + ";" +
        "window.olhost={inputs:function(){return I},tick:function(i){parent.postMessage({olframe:K,inputs:i},'*')}};" +
        "addEventListener('message',function(e){var r=e.data&&e.data.olresult;if(r&&window.olhost.handle)window.olhost.handle(r)});" +
        "new ResizeObserver(function(){parent.postMessage({olframe:K,height:Math.ceil(document.body.getBoundingClientRect().height)},'*')}).observe(document.body);" +
        '})()<\/script><script src="' + ol + '"><\/script>';
    }
    if (live)
      window.addEventListener("message", async e => {
        const d = e.data;
        if (!d || d.olframe !== key || e.source !== frame.contentWindow) return;
        if (d.height) { frame.style.height = Math.min(Math.max(d.height, 120), 640) + "px"; return; }
        const r = await ask({ op: "tick", key, inputs: d.inputs });
        if (!r.steps) return;
        const label = describe(d.inputs);
        r.steps.forEach((s, i) => {
          if (!s.error) frame.contentWindow.postMessage({ olresult: { out: s.out, send: s.send } }, "*");
          // the page's own redraws show only when they did something
          const said = i === 0 ? label : "";
          if (said || s.error || (s.send || []).length || stateDiff(liveState, s.state || liveState).length)
            liveState = showStep(s, liveState, said || "a tick (the page drawing itself)");
          else { tickNo++; liveState = s.state || liveState; } // a tick all the same: it used an id
        });
        while (trace.childNodes.length > 12) trace.removeChild(trace.firstChild);
      });

    // ---- compile and run ----
    let generation = 0;
    async function go() {
      const g = ++generation;
      fig.classList.add("busy");
      let r;
      if (live) r = await ask({ op: "open", key, src: ta.value });
      else if (tickTa) r = await ask({ op: "run", src: ta.value, ticks: tickTa.value });
      else r = await ask({ op: "check", src: ta.value });
      if (g !== generation) return;
      fig.classList.remove("busy");
      showCompile(r);
      if (trace) {
        trace.textContent = "";
        tickNo = 100;
        if (!r.ok) trace.append(el("li", "nothing", "Fix the program to run its ticks."));
      }
      if (r.ok && tickTa) {
        let st = r.init || {};
        for (const s of r.steps || []) st = showStep(s, st, s.text);
        finalState(st);
      }
      if (live) {
        liveState = r.init || {};
        frameWrap.classList.toggle("stale", !r.ok);
        if (r.ok) openFrame(r.inputs);
      }
    }

    sync();
    go();
  }

  // what the page reported, as tick lines
  function describe(inputs) {
    const parts = [];
    for (const [name, rows] of Object.entries(inputs || {})) for (const row of rows) parts.push(fact(name, row));
    return parts.join("; ");
  }

  function dedent(s) {
    const lines = s.replace(/^\n+/, "").replace(/\s+$/, "").split("\n");
    const ind = Math.min(...lines.filter(l => l.trim()).map(l => /^ */.exec(l)[0].length));
    return lines.map(l => l.slice(ind)).join("\n");
  }
  const capital = s => s.charAt(0).toUpperCase() + s.slice(1);

  // the examples set up as they come into view, so the page opens fast
  const io = new IntersectionObserver(entries => {
    for (const en of entries) if (en.isIntersecting) { io.unobserve(en.target); setup(en.target); }
  }, { rootMargin: "600px 0px" });
  for (const fig of document.querySelectorAll("figure.ol")) io.observe(fig);

  // the contents: the section in view
  const links = new Map([...document.querySelectorAll(".toc a")].map(a => [a.getAttribute("href").slice(1), a]));
  const seen = new IntersectionObserver(entries => {
    for (const en of entries)
      if (en.isIntersecting) {
        for (const a of links.values()) a.removeAttribute("aria-current");
        const a = links.get(en.target.id);
        if (a) a.setAttribute("aria-current", "true");
      }
  }, { rootMargin: "-20% 0px -70% 0px" });
  for (const id of links.keys()) { const s = document.getElementById(id); if (s) seen.observe(s); }
})();
