import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import { buildData } from './build-app.mjs';
const require = createRequire(import.meta.url);
const P = require(process.env.OL_PLAY_JS || './play/olplay.bc.js').OLPlay;
globalThis.self = globalThis;
require('./play/std.js');
for (const [f, text] of Object.entries(globalThis.OL_STD)) P.addFile('std/' + f, text);
const { parse } = require('./assets/ticks.js');
const show = x => JSON.stringify(x, (_, v) => typeof v === 'bigint' ? v.toString() : v);
let failed = 0;
for (const demo of buildData().demos) {
  try {
    const r = P.load(demo.source);
    if (demo.expectError) {
      assert.equal(r.ok, false, 'this example should be rejected');
      if (typeof demo.expectError === 'string') assert.ok(r.errors.some(e => e.msg.includes(demo.expectError)), show(r.errors));
    } else {
      assert.ok(r.ok, show(r.errors));
      const outputs = [], steps = parse(demo.ticks || '', r.rels);
      for (const [i, tick] of steps.entries()) {
        assert.ok(!tick.error, tick.error);
        let error, out;
        try { out = r.prog.tick(tick.inputs); } catch (e) { error = e; }
        if (demo.refused?.includes(i + 1)) assert.ok(error, `tick ${i + 1} should be refused`);
        else { assert.ok(!error, error?.message); outputs.push(out.out); }
      }
      const state = Object.fromEntries(r.rels.filter(r => r.role === 'state').map(s => [s.name, r.prog.state(s.name)]));
      if (demo.expected !== undefined && demo.expected !== null) assert.equal(String(outputs[0]?.value?.[0]?.at(-1)), String(demo.expected));
      if (demo.outputIncludes) assert.ok(show(outputs).includes(demo.outputIncludes), show(outputs));
      if (demo.outputExcludes) assert.ok(!show(outputs).includes(demo.outputExcludes), show(outputs));
      if (demo.stateIncludes) assert.ok(show(state).includes(demo.stateIncludes), show(state));
      if (demo.finalState) assert.deepEqual(state, demo.finalState);
    }
    console.log('ok  ' + demo.id);
  } catch (e) { failed++; console.error('FAIL ' + demo.id + ': ' + e.message); }
}
console.log(`${buildData().demos.length} demos, ${failed} failed`);
process.exitCode = failed ? 1 : 0;
