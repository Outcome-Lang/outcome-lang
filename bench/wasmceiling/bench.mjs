// Rough V8 timing of the hand-written Wasm modules, same method as Rust `measure`:
// double reps until a batch takes > 2 ms, then 11 batches, report median and min per op.
// Usage: node bench.mjs [NAME]
import { load, benches } from './common.mjs';
import { performance } from 'node:perf_hooks';

const only = process.argv[2];

function measure(name, op) {
  op();
  let reps = 1;
  for (;;) {
    const t0 = performance.now();
    for (let i = 0; i < reps; i++) op();
    if (performance.now() - t0 > 2 || reps > (1 << 30)) break;
    reps *= 2;
  }
  const s = [];
  for (let k = 0; k < 11; k++) {
    const t0 = performance.now();
    for (let i = 0; i < reps; i++) op();
    s.push((performance.now() - t0) * 1000 / reps);
  }
  s.sort((a, b) => a - b);
  console.log(`v8 ${name} median_us=${s[5].toFixed(3)} min_us=${s[0].toFixed(3)}`);
}

let sink = 0;
for (const b of benches) {
  if (only && only !== b.name) continue;
  const ex = load(b.mod);
  ex.setup(b.n);
  const f = ex[b.op];
  measure(b.name, () => { sink += f(); });
}
if (sink === 42) console.log(sink);
