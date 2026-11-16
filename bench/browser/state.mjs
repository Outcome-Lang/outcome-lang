// Browser core (ol.js) with large state: load time, an empty tick, a keyed
// read, and the largest state that loads and ticks without a stack overflow;
// then a shared copy (Replica.apply_text) filled one message at a time.
//
//   bash scripts/wasmrt.sh 'cd runtime && dune build web/olweb.bc.js bench/browser_state.exe'
//   mkdir -p scratch/browser && runtime/_build/default/bench/browser_state.exe scratch/browser 4800 27000 100000
//   node bench/browser/state.mjs scratch/browser 4800 27000 100000
//
// OL_WEB_JS points at another ol.js build. Timings are medians over repeats
// in one process; run it through benchq (-Kind light or headless).
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";

const require = createRequire(import.meta.url);
const { OL } = require(resolve(process.env.OL_WEB_JS || "runtime/_build/default/web/olweb.bc.js"));
const [dir, ...sizes] = process.argv.slice(2);

const median = xs => { const s = [...xs].sort((a, b) => a - b); return s[s.length >> 1]; };
function time(f, reps) {
  const xs = [];
  for (let i = 0; i < reps; i++) { const t0 = performance.now(); f(); xs.push(performance.now() - t0); }
  return median(xs);
}
function attempt(label, f) {
  try { return f(); } catch (e) { console.log(`${label}: ${e instanceof RangeError ? "stack overflow (" + e.message + ")" : "error " + e.message}`); return undefined; }
}

for (const n of sizes.map(Number)) {
  const text = readFileSync(resolve(dir, `state-${n}.olc`), "utf8");
  const plan = readFileSync(resolve(dir, `state-${n}.plan`), "utf8");
  const nl = plan.indexOf("\n");
  const hash = plan.slice(0, nl), bytes = new Uint8Array(Buffer.from(plan.slice(nl + 1), "base64"));
  const t0 = performance.now();
  const prog = attempt(`state ${n}: load`, () => OL.load(text, hash, bytes));
  const loadMs = performance.now() - t0;
  if (!prog) continue;
  const first = attempt(`state ${n}: first tick`, () => { const t = performance.now(); prog.tick({}); return performance.now() - t; });
  if (first === undefined) continue;
  const reps = n > 50000 ? 21 : 101;
  const empty = attempt(`state ${n}: empty tick`, () => time(() => prog.tick({}), reps));
  let k = 0;
  const keyed = attempt(`state ${n}: keyed read`, () => time(() => {
    const r = prog.tick({ poke: [[(k++ * 7919) % n]] });
    if (r.out.got.length !== 1) throw new Error("keyed read lost its row");
  }, reps));
  console.log(`state ${n} facts: load ${loadMs.toFixed(1)} ms, first tick ${first.toFixed(2)} ms, empty tick ${empty?.toFixed(3)} ms, keyed read ${keyed?.toFixed(3)} ms (median of ${reps})`);
}

// A shared copy filled by n messages, then a tick that reads it.
for (const n of sizes.map(Number)) {
  const text = readFileSync(resolve(dir, `state-${sizes[0]}.olc`), "utf8");
  const prog = OL.load(text);
  const t0 = performance.now();
  const ok = attempt(`replica ${n}: receive`, () => { for (let i = 0; i < n; i++) prog.receive(`+cell ${i} ${i % 13}`); return true; });
  const ms = performance.now() - t0;
  if (!ok) continue;
  const tick = attempt(`replica ${n}: tick`, () => time(() => prog.tick({ peek: [[n >> 1]] }), 11));
  console.log(`replica ${n} rows: ${n} receives ${ms.toFixed(0)} ms (${(1000 * ms / n).toFixed(1)} us each), tick reading it ${tick?.toFixed(3)} ms`);
}
