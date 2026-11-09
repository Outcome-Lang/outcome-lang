// Build play/olplay.bc.js, or set OL_PLAY_JS to the built browser compiler.
import test from 'node:test';
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {resolve} from 'node:path';
const require = createRequire(import.meta.url);
const {OLPlay} = require(resolve(process.env.OL_PLAY_JS || 'docs/play/olplay.bc.js'));
const forms = [
  'input num(rid: int, n: int)\nchecked num(n) => n > 0 && n < 100.',
  'input num(rid: int, n: int)\nchecked num(_, n) => n > 0 && n < 100.',
  'input num(rid: int, n: int) { checked n > 0. checked n < 100. }',
  'input num(rid: int, n: int) { checked always n > 0 && n < 100. }',
];
for (const source of forms) test(source, () => {
  const loaded = OLPlay.load(source + '\nstate accepted(n:int) { key n. keep. }\nadd accepted(n) :- num(_,n).\noutput out(rid:int,n:int)\nout(rid,n) :- num(rid,n).');
  assert.equal(loaded.ok, true, JSON.stringify(loaded.errors));
  for (const prog of [loaded.prog, loaded.prog.fresh()]) {
    prog.tick({num: [[1], [99]]});
    const before = prog.state('accepted');
    for (const rows of [[[0]], [[100]], [[-1]], [[2], [100]], [[100], [2]]]) {
      assert.throws(() => prog.tick({num: rows}), /checked input condition failed: num/);
      assert.deepEqual(prog.state('accepted'), before);
    }
    prog.tick({num: [[3]]});
    assert.equal(prog.state('accepted').length, 3);
  }
});

test('string checks combine with exclusive input keys', () => {
  const loaded = OLPlay.load('input instruct(rid:int, op:str) { checked op == "+" || op == "-". checked key rid. }');
  assert.equal(loaded.ok, true, JSON.stringify(loaded.errors));
  loaded.prog.tick({instruct: [['+']]});
  loaded.prog.tick({instruct: [['-']]});
  assert.throws(() => loaded.prog.tick({instruct: [['*']]}), /checked input condition failed: instruct/);
  assert.throws(() => loaded.prog.tick({instruct: [['+'], ['-']]}), /key instruct/);
});
