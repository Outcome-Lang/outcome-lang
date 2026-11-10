import test from 'node:test';
import assert from 'node:assert/strict';
import vm from 'node:vm';
import {readFileSync, readdirSync} from 'node:fs';
const context = vm.createContext({TextEncoder});
vm.runInContext(readFileSync(new URL('../dist/browser.js', import.meta.url), 'utf8'), context);
const {OLLanguage: language} = context;
const source = 'state total(n: int) { key (). init (0). keep. }\nupdate total(n + 1) :- click(_, "up", _), total(n).\npage { <button #up>+1</button> }';

test('browser reuses click hover documentation and highlights the active argument', () => {
  const at = source.indexOf('click(');
  const hover = language.inspect(source, at + 2, 'hover').hover;
  assert.match(hover.contents.value, /input click\(rid: int, kind: str, key: int\)/);
  assert.match(hover.contents.value, /at most one click per tick/);
  const {signature} = language.inspect(source, source.indexOf('"up"') + 1);
  assert.equal(signature.activeParameter, 1);
  assert.equal(signature.signatures[0].label, 'input click(rid: int, kind: str, key: int)');
});

test('incomplete calls retain signatures and completion offers user declarations', () => {
  const partial = source.replace('click(_, "up", _)', 'click(_, ');
  const {signature, completions} = language.inspect(partial, partial.indexOf('click(') + 9);
  assert.equal(signature.signatures[0].label, 'input click(rid: int, kind: str, key: int)');
  assert.ok(completions.some(item => item.label === 'total'));
});

test('bundled modules contribute function signatures without network or disk access', () => {
  language.setFiles({'std/example.ol': 'fn greeting(name: str) = "Hello " ++ name.'});
  const src = 'use "std/example.ol".\nfn message() = greeting("Ada").';
  const {signature} = language.inspect(src, src.indexOf('"Ada"') + 1);
  assert.match(signature.signatures[0].label, /fn greeting\(name: str\)/);
});

test('the standard library and Unicode pages work with only browser globals', () => {
  const std = new URL('../../../std/', import.meta.url);
  language.setFiles(Object.fromEntries(readdirSync(std).filter(name => name.endsWith('.ol'))
    .map(name => ['std/' + name, readFileSync(new URL(name, std), 'utf8')])));
  const src = source.replace('+1</button>', 'café 🌈</button>');
  const result = language.inspect(src, src.indexOf('"up"') + 1);
  assert.equal(result.signature.activeParameter, 1);
  assert.ok(result.completions.length > 0);
});

test('comments and strings do not invent implicit page inputs', () => {
  for (const src of ['// page { <p>hi</p> }\nfn f() = 0.\ncli', 'fn f() = "page { hi }".\ncli']) {
    assert.ok(!language.inspect(src, src.length).completions.some(item => item.label === 'click'));
  }
});
