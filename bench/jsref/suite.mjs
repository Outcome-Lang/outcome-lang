// Idiomatic JavaScript versions of the suite benchmarks (same outputs as
// bench/rust/src/bin/suite.rs: checked by FNV-1a). Timed with the suite's
// method: adaptive batch, 11 samples, median. Run: node suite.mjs [NAME]
import { performance } from "node:perf_hooks";

const enc = new TextEncoder();
function fnv(bytes) {
  let h = 14695981039346656037n;
  const P = 1099511628211n, M = (1n << 64n) - 1n;
  for (const b of bytes) { h ^= BigInt(b); h = (h * P) & M; }
  return h.toString(16).padStart(16, "0");
}
function measure(name, op, expectFnv) {
  const out = op();
  const bytes = enc.encode(out);
  const got = fnv(bytes);
  const ok = expectFnv ? (got === expectFnv ? "EQUAL" : "DIFFERENT") : "";
  console.log(`js-suite ${name} hash bytes=${bytes.length} fnv=${got} ${ok}`);
  let reps = 1;
  for (;;) {
    const t0 = performance.now();
    for (let i = 0; i < reps; i++) op();
    if (performance.now() - t0 > 2 || reps > 1 << 30) break;
    reps *= 2;
  }
  const s = [];
  for (let k = 0; k < 11; k++) {
    const t0 = performance.now();
    for (let i = 0; i < reps; i++) op();
    s.push((performance.now() - t0) / reps * 1000);
  }
  s.sort((a, b) => a - b);
  console.log(`js-suite ${name} median_us=${s[5].toFixed(3)} min_us=${s[0].toFixed(3)}`);
}

// --- todo: render a list of todos as HTML with escaping ---
function todos(n) {
  const t = [];
  for (let i = 1; i <= n; i++) t.push({ id: i, title: `Task ${i} <x> & "q"`, done: i % 3 === 0 });
  return t;
}
const ESC = { "<": "&lt;", ">": "&gt;", "&": "&amp;", '"': "&quot;", "'": "&#39;" };
const escape = (s) => s.replace(/[<>&"']/g, (c) => ESC[c]);
function render(ts) {
  let out = "<ul>";
  for (const t of ts) {
    out += `<li id="t${t.id}" class="${t.done ? "done" : "open"}">${escape(t.title)}</li>`;
  }
  return out + "</ul>";
}

// --- reach: nodes reachable from node 1 by one or more edges ---
function adjacency(n) {
  const adj = Array.from({ length: n + 1 }, () => []);
  for (let i = 1; i <= n; i++) { if (i < n) adj[i].push(i + 1); adj[i].push((i * 7) % n + 1); }
  return adj;
}
function reach(adj) {
  const seen = new Set(); const queue = [];
  for (const y of adj[1]) if (!seen.has(y)) { seen.add(y); queue.push(y); }
  for (let h = 0; h < queue.length; h++) for (const y of adj[queue[h]]) if (!seen.has(y)) { seen.add(y); queue.push(y); }
  let sum = 0; for (const v of seen) sum += v;
  return `reachable=${seen.size} sum=${sum}`;
}

// --- report: totals per customer, lines in customer order ---
function reportData(c, m) {
  const customers = new Map(); for (let k = 1; k <= c; k++) customers.set(k, `cust${k}`);
  const orders = []; for (let o = 1; o <= m; o++) orders.push([o, (o * 13) % c + 1, (o * 37) % 100 + 1]);
  return { customers, orders };
}
function report({ customers, orders }) {
  const totals = new Map();
  for (const [, cid, amount] of orders) totals.set(cid, (totals.get(cid) || 0) + amount);
  const keys = [...totals.keys()].sort((a, b) => a - b);
  let out = "";
  for (const cid of keys) { const name = customers.get(cid); if (name !== undefined) out += `${name} ${totals.get(cid)}\n`; }
  return out;
}

// Expected hashes from the Rust suite (bench/wasmceiling/check.mjs).
const EXPECT = {
  "todo-get-10": "81b48c5489d81138", "todo-get-100": "1b2c615d5c494172", "todo-get-1000": "01519b348c895290",
  "reach-200": "6ff19184838e4cdc", "report-300x1500": "c19a650576cd9a77",
};
const only = process.argv[2];
const want = (n) => !only || only === n;
for (const n of [10, 100, 1000]) if (want(`todo-get-${n}`)) { const t = todos(n); measure(`todo-get-${n}`, () => render(t), EXPECT[`todo-get-${n}`]); }
if (want("todo-post-1000")) { const t = todos(1000); measure("todo-post-1000", () => { t.push({ id: 2000000000, title: "New item", done: false }); t.pop(); return "redirect /"; }, "3a16827d2bbad5e4"); }
if (want("reach-200")) { const adj = adjacency(200); measure("reach-200", () => reach(adj), EXPECT["reach-200"]); }
if (want("report-300x1500")) { const d = reportData(300, 1500); measure("report-300x1500", () => report(d), EXPECT["report-300x1500"]); }
