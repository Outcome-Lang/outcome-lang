// The docs' compiler and runner, off the page's thread: the same parser,
// compiler, verified checkers and verified core as `ol check`, built by
// docs/build.sh (runtime/play/olplay.ml). WebAssembly when the browser has
// Wasm GC, JavaScript otherwise. Nothing is sent anywhere.
//
// Requests, each { id, op, ... }, answered with { id, ... }:
//   check { src }               the compile result
//   run   { src, ticks }        the compile result, the initial state, and
//                               each tick's outputs, messages and state
//                               (ticks: tick lines, docs/assets/ticks.js)
//   open  { key, src }          compile and keep the program as `key`, for a
//                               page drawn from facts (see tick)
//   tick  { key, inputs }       one tick of an open program; when it changed
//                               the program's own state, a second one drawn
//                               right after, as ol-dom.js would
"use strict";

let P = null;
let engine = "";
const open = new Map();

function waitFor(get, ms) {
  return new Promise((resolve, reject) => {
    const t0 = Date.now();
    const poll = () => {
      const v = get();
      if (v) resolve(v);
      else if (Date.now() - t0 > ms) reject(new Error("timed out"));
      else setTimeout(poll, 10);
    };
    poll();
  });
}

// A browser without Wasm GC or exceptions fails while instantiating: that
// rejection comes back here, and the JavaScript build takes over.
let wasmFailed = null;
self.addEventListener("unhandledrejection", e => { if (!P) { wasmFailed = e.reason || "failed"; e.preventDefault(); } });

const ready = (async () => {
  try {
    importScripts("olplay.bc.wasm.js");
    P = await waitFor(() => (wasmFailed ? Promise.reject(wasmFailed) : self.OLPlay), 30000);
    engine = "WebAssembly";
  } catch (_) {
    importScripts("olplay.bc.js");
    P = self.OLPlay;
    engine = "JavaScript";
  }
  importScripts("std.js", "../assets/ticks.js");
  for (const [f, text] of Object.entries(self.OL_STD)) P.addFile("std/" + f, text);
})();

function compiled(r) {
  return { ok: r.ok, errors: r.errors, report: r.report, printed: r.printed, rels: r.rels || [] };
}

function stateOf(prog, rels) {
  const st = {};
  for (const r of rels) if (r.role === "state") st[r.name] = prog.state(r.name);
  return st;
}

function step(prog, rels, inputs) {
  const t0 = performance.now();
  try {
    const r = prog.tick(inputs);
    return { out: r.out, send: r.send, changed: r.changed, state: stateOf(prog, rels), ms: performance.now() - t0 };
  } catch (e) {
    return { error: String(e && e.message ? e.message : e), state: stateOf(prog, rels) };
  }
}

self.onmessage = async ({ data: q }) => {
  let a;
  try {
    await ready;
    const t0 = performance.now();
    if (q.op === "check") {
      a = compiled(P.check(q.src));
    } else if (q.op === "run") {
      const r = P.load(q.src);
      a = compiled(r);
      if (r.ok) {
        a.init = stateOf(r.prog, r.rels);
        a.steps = self.OLTicks.parse(q.ticks, r.rels).map(t =>
          t.error ? { line: t.line, text: t.text, error: t.error, parse: true }
                  : Object.assign({ line: t.line, text: t.text }, step(r.prog, r.rels, t.inputs)));
      }
    } else if (q.op === "open") {
      const r = P.load(q.src);
      a = compiled(r);
      if (r.ok) {
        open.set(q.key, { prog: r.prog, rels: r.rels });
        a.inputs = r.prog.inputs();
        a.init = stateOf(r.prog, r.rels);
      }
      else open.delete(q.key);
    } else if (q.op === "close") {
      open.delete(q.key);
      a = { ok: true };
    } else if (q.op === "tick") {
      const o = open.get(q.key);
      if (!o) throw new Error("This page session ended. Run the program again.");
      const first = step(o.prog, o.rels, q.inputs);
      a = { steps: [first] };
      if (first.changed) a.steps.push(step(o.prog, o.rels, {}));
    }
    a.ms = performance.now() - t0;
  } catch (e) {
    a = { ok: false, unavailable: !P, errors: [{ line: 0, col: 0, msg: (!P ? "The compiler could not load. Build docs/play assets with npm run build:runtime, then retry. " : "The compiler failed: ") + (e && e.message ? e.message : e) }], report: [], printed: [], rels: [] };
  }
  a.id = q.id;
  a.engine = engine;
  self.postMessage(a);
};
