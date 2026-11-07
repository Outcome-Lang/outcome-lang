// Shared loader for check.mjs and bench.mjs.
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));

export function load(name) {
  const bytes = readFileSync(join(process.env.WASM_DIR || here, name + '.wasm'));
  const mod = new WebAssembly.Module(bytes);
  const inst = new WebAssembly.Instance(mod, {});
  return inst.exports;
}

// The benchmark set: name, module, setup arg, which export produces the response.
export const benches = [
  { name: 'todo-get-10',     mod: 'todo',   n: 10,   op: 'tick' },
  { name: 'todo-get-100',    mod: 'todo',   n: 100,  op: 'tick' },
  { name: 'todo-get-1000',   mod: 'todo',   n: 1000, op: 'tick' },
  { name: 'todo-post-1000',  mod: 'todo',   n: 1000, op: 'post' },
  { name: 'reach-200',       mod: 'reach',  n: 200,  op: 'tick' },
  { name: 'report-300x1500', mod: 'report', n: 0,    op: 'tick' },
];

export function fnv(bytes) {
  let h = 14695981039346656037n;
  const mask = 0xffffffffffffffffn;
  for (const b of bytes) {
    h ^= BigInt(b);
    h = (h * 1099511628211n) & mask;
  }
  return h.toString(16).padStart(16, '0');
}

export function output(ex, ptr) {
  return new Uint8Array(ex.memory.buffer, ptr, ex.tick_len());
}
