// Correctness check: run each module once and compare bytes/fnv with the Rust suite.
// Usage: node check.mjs   (after ./build.sh)
import { load, benches, fnv, output } from './common.mjs';

// Reference values from `cargo run --release --bin suite` in
// outcome-lang/bench/rust (the "rust-suite NAME hash bytes=.. fnv=.." lines), 2026-11-07.
const expected = {
  'todo-get-10':     { bytes: 671,   fnv: '81b48c5489d81138' },
  'todo-get-100':    { bytes: 6793,  fnv: '1b2c615d5c494172' },
  'todo-get-1000':   { bytes: 69795, fnv: '01519b348c895290' },
  'todo-post-1000':  { bytes: 10,    fnv: '3a16827d2bbad5e4' },
  'reach-200':       { bytes: 23,    fnv: '6ff19184838e4cdc' },
  'report-300x1500': { bytes: 3432,  fnv: 'c19a650576cd9a77' },
};

let bad = 0;
for (const b of benches) {
  const ex = load(b.mod);
  ex.setup(b.n);
  // run twice: the second tick must reuse the arena / cleared state correctly
  ex[b.op]();
  const out = output(ex, ex[b.op]());
  const h = fnv(out);
  const want = expected[b.name];
  const ok = out.length === want.bytes && h === want.fnv;
  if (!ok) bad++;
  console.log(`wasm ${b.name} hash bytes=${out.length} fnv=${h}${ok ? '' : '  MISMATCH (want bytes=' + want.bytes + ' fnv=' + want.fnv + ')'}`);
  if (!ok && process.env.SHOW) console.log(Buffer.from(out).toString('latin1'));
}
process.exit(bad ? 1 : 0);
