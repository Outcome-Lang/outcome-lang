// Execute the actual carried-state Wasm module. No OL interpreter fallback.
// This is a correctness/linear-memory probe, not a whole-player RAM benchmark.
import fs from 'node:fs';
import assert from 'node:assert/strict';

const [modulePath, tracePath, resultPath, reclaimArg] = process.argv.slice(2);
if (!resultPath) throw new Error('usage: node check.mjs MODULE.wasm TRACE.json RESULT.json [reclaim-bytes]');
const trace = JSON.parse(fs.readFileSync(tracePath, 'utf8'));
const bytes = fs.readFileSync(modulePath);
const module = new WebAssembly.Module(bytes); // Fails on an invalid module.
const imports = WebAssembly.Module.imports(module);
assert.equal(imports.length, 0, 'probe expects a module with no imports');
const instance = new WebAssembly.Instance(module, {});
const e = instance.exports;
const memory = e.memory;
assert(memory instanceof WebAssembly.Memory);
const align = (n, a) => Math.ceil(n / a) * a;
const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });
const layout = schemas => schemas.map(types => {
  let size = 0;
  const cols = types.map(type => {
    size = align(size, type === 'i' ? 8 : ['s', 'b'].includes(type) ? 4 : 1);
    const off = size;
    size += ['i', 's'].includes(type) ? 8 : type === 'b' ? 4 : 0;
    return { type, off };
  });
  return { cols, size: align(size, 8) };
});
const inputLayout = layout(trace.inputsSchema);
const stateLayout = layout(trace.statesSchema);
const outputLayout = layout(trace.outputsSchema);
const reserve = end => {
  if (end > memory.buffer.byteLength) memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
};

function write(tables, layouts, base) {
  assert.equal(tables.length, layouts.length);
  let total = 8 * layouts.length;
  const strings = tables.map((rows, i) => {
    let strSize = 0;
    const encoded = rows.map(row => row.map((v, j) => {
      if (layouts[i].cols[j].type !== 's') return null;
      const s = encoder.encode(v); strSize += s.length; return s;
    }));
    total += align(rows.length * layouts[i].size + strSize, 8);
    return encoded;
  });
  reserve(base + total);
  const data = new DataView(memory.buffer);
  const mem = new Uint8Array(memory.buffer);
  mem.fill(0, base, base + total);
  let at = base + 8 * layouts.length;
  tables.forEach((rows, i) => {
    const l = layouts[i], start = at;
    let sp = at + rows.length * l.size;
    data.setUint32(base + 8 * i, start, true);
    data.setUint32(base + 8 * i + 4, rows.length, true);
    rows.forEach((row, r) => {
      assert.equal(row.length, l.cols.length);
      l.cols.forEach(({ type, off }, j) => {
        const p = start + r * l.size + off, v = row[j];
        if (type === 'i') data.setBigInt64(p, BigInt(v), true);
        else if (type === 'b') data.setUint32(p, v ? 1 : 0, true);
        else if (type === 's') {
          const s = strings[i][r][j];
          data.setUint32(p, sp, true); data.setUint32(p + 4, s.length, true);
          mem.set(s, sp); sp += s.length;
        } else assert.equal(type, 'u', 'nonflat nonempty input is unsupported');
      });
    });
    at = start + align(sp - start, 8);
  });
  assert.equal(at, base + total);
  e.hp.value = at;
  return base;
}

function read(layouts, header) {
  header >>>= 0;
  const data = new DataView(memory.buffer);
  const mem = new Uint8Array(memory.buffer);
  return layouts.map(l => {
    const start = data.getUint32(header, true), count = data.getUint32(header + 4, true);
    header += 8;
    assert(count < 1000000 && start + count * l.size <= mem.length, 'invalid row table');
    return Array.from({ length: count }, (_, r) => l.cols.map(({ type, off }) => {
      const p = start + r * l.size + off;
      if (type === 'i') return data.getBigInt64(p, true).toString();
      if (type === 'b') return data.getUint32(p, true) !== 0;
      if (type === 's') {
        const s = data.getUint32(p, true), n = data.getUint32(p + 4, true);
        assert(s + n <= mem.length, 'invalid string pointer');
        return decoder.decode(mem.subarray(s, s + n));
      }
      assert.equal(type, 'u'); return null;
    }));
  });
}
const canonical = rows => [...new Set(rows.map(row => JSON.stringify(row)))].sort();
function same(actual, expected, names, where) {
  assert.equal(actual.length, expected.length);
  actual.forEach((rows, i) => assert.deepEqual(canonical(rows), canonical(expected[i]), `${where}: ${names[i]} [${i}]`));
}
let bottom, live, reclaims = 0;
function load(tables) {
  bottom = e.clear() >>> 0;
  e.load(write(tables, stateLayout, bottom));
  live = (e.reset() >>> 0) - bottom;
}
load(trace.initial);
const frames = [];
for (let i = 0; i < trace.frames.length; i++) {
  const f = trace.frames[i];
  const at = (e.ctop.value >>> 0) + Math.max(65536, 2 * live);
  const h = e.step(write(f.inputs, inputLayout, at));
  same(read(outputLayout, h), f.expected, trace.outputNames, `frame ${i}, outputs/adds/deletes`);
  const stepHp = e.hp.value >>> 0;
  const carriedTop = e.ctop.value >>> 0;
  const carriedBytes = carriedTop - bottom;
  e.reset();
  const state = read(stateLayout, e.dump());
  same(state, f.state, trace.stateNames, `frame ${i}, state`);
  const threshold = reclaimArg === undefined ? Math.max(4 * 1048576, 2 * live) : Number(reclaimArg);
  if (carriedTop - bottom > threshold) { load(state); reclaims++; }
  frames.push({ frame: i, linearBytes: memory.buffer.byteLength, stepHp, carriedBytes });
}
const result = {
  modulePath, tracePath, engine: process.versions, moduleBytes: bytes.length,
  imports, framesChecked: frames.length, reclaims,
  peakLinearBytes: Math.max(...frames.map(f => f.linearBytes)), frames,
  note: 'Actual Wasm execution; outputs, state additions/deletions and full state match the OL reference as sets. Linear memory is capacity, not process RAM. Node host uses GC.'
};
fs.writeFileSync(resultPath, JSON.stringify(result, null, 2) + '\n');
console.log(JSON.stringify({ framesChecked: frames.length, reclaims, moduleBytes: bytes.length, peakLinearBytes: result.peakLinearBytes }));
