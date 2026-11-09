import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { buildData } from './build-app.mjs';
import { formatCode } from './content/code-style.mjs';
const data = buildData(), ids = new Set(data.pages.map(p => p.id));
const special = new Set(['overview', 'demos', 'playground', 'coverage', 'stdlib']);
test('every language-reference section has an interactive coverage entry', () => {
  assert.equal(data.pages.filter(p => p.originalHeading).length, data.referenceSections);
  for (const p of data.pages.filter(p => p.originalHeading)) assert.ok(p.demos.length || p.lab, p.title);
  assert.equal(ids.size, data.pages.length);
  assert.equal(new Set(data.demos.map(d => d.id)).size, data.demos.length);
});
test('all internal document links resolve', () => {
  for (const p of data.pages) for (const [, href] of p.html.matchAll(/href="#\/([^"]+)"/g)) {
    const [target, anchor] = href.split('/'); const id = target.split('?')[0];
    assert.ok(ids.has(id) || special.has(id), `${p.id}: ${href}`);
    if (anchor) assert.ok(data.pages.find(p => p.id === id)?.html.includes(`id="${anchor}"`), `${p.id}: missing anchor ${href}`);
  }
});
test('standard library declarations and demos stay in sync with source', () => {
  const modules = readdirSync(new URL('../std/', import.meta.url)).filter(f => f.endsWith('.ol'));
  assert.equal(modules.length, data.modules.length);
  for (const file of modules) {
    const p = data.pages.find(p => p.id === 'std-' + file.slice(0, -3)); assert.ok(p?.demos.length, file);
    const source = readFileSync(new URL('../std/' + file, import.meta.url), 'utf8');
    for (const [, kind, name] of source.matchAll(/^(fn|type|enum|newtype|refine|input|output|state|view|param)\s+([A-Za-z_]\w*)/gm)) assert.ok(p.symbols.some(s => s.kind === kind && s.name === name), file + ': ' + name);
  }
});
test('every documented primitive has its own executable example', () => {
  for (const name of ['show','escape','len','starts_with','join','int','chars','lower','upper','length','slice','slice_chars','byte','from_byte','find','split','repeat','rev','enumerate','safe_div','safe_mod','sha256','hmac_sha256','password_hash','text','raw']) assert.ok(data.demos.some(d => d.expression?.includes(name + '(')), name);
});
test('deliberate failures and runtime rollbacks have executable expectations', () => {
  assert.ok(data.demos.filter(d => d.expectError).length >= 7);
  assert.ok(data.demos.filter(d => d.refused?.length).length >= 5);
  assert.ok(data.demos.filter(d => d.expected != null || d.finalState || d.outputIncludes).length >= 50);
});

test('omitted columns use rest syntax without changing constructors, strings or patterns', () => {
  const source = 'state todo(id: int, title: str, done: bool)\n';
  assert.equal(formatCode(source + 'not todo(id, _, _).'), source + 'not todo(id, ..).');
  assert.equal(formatCode(source + 'todo(_, _, false).'), source + 'todo(done: false, ..).');
  assert.equal(formatCode(source + 'todo(id, _, d).'), source + 'todo(id, done: d, ..).');
  assert.equal(formatCode(source + 'todo(_, _, _).'), source + 'todo(..).');
  const untouched = 'some(_) = value. Shape(_, _)\n(_, _) in pairs.\n"todo(_, _, _)"\n// todo(_, _, _)';
  assert.equal(formatCode(untouched), untouched);
  const styled = source + 'todo(done: false, ..).';
  assert.equal(formatCode(styled), styled);
  const message = 'from client toggle(id: int).\n';
  assert.equal(formatCode(message + 'toggle(_, _, id).'), message + 'toggle(id: id, ..).');
});
