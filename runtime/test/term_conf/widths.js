// The character widths xterm.js uses with Unicode 11 (the reference of
// term_conform), written as std/term.ol's tables (the functions at the end
// of term.ol: wide_t, zero_t and w_line):
//   XTERM_DIR=... node widths.js > tables.ol
// wide_t and zero_t: the ranges of two cells and of none, each two numbers
// of 7 digits (1000000 more than the code point), 8 ranges to a line.
// w_line(i, k): the class of the 16 code points from (i * 128 + k) * 16 (1
// all one cell, 2 all two, 0 all none, m some of each), a string for each
// 2048 of the BMP (or the class, when they are all alike), in an if tree.
const path = require('path');
const dir = process.env.XTERM_DIR;
const need = (m) => require(dir ? path.join(dir, 'node_modules', m) : m);
const { Terminal } = need('@xterm/headless');
const { Unicode11Addon } = need('@xterm/addon-unicode11');
const term = new Terminal({ allowProposedApi: true });
term.loadAddon(new Unicode11Addon());
term.unicode.activeVersion = '11';
const us = term._core.unicodeService;

const w = new Uint8Array(0x110000).fill(1);
for (let u = 0xa0; u <= 0x10ffff; u++) if (u < 0xd800 || u > 0xdfff) w[u] = us.wcwidth(u);
const ranges = (k) => {
  const out = [];
  for (let u = 0xa0; u <= 0x10ffff; u++) {
    if (w[u] !== k || (u >= 0xd800 && u <= 0xdfff)) continue;
    if (out.length && out[out.length - 1][1] === u - 1) out[out.length - 1][1] = u;
    else out.push([u, u]);
  }
  return out;
};
const table = (rs) => rs.map(([a, b], i) => String(a + 1000000) + String(b + 1000000) + (i % 8 === 7 ? '\n' : '')).join('');
const wide = ranges(2), zero = ranges(0);

const lines = [];
for (let i = 0; i < 32; i++) {
  let l = '';
  for (let k = 0; k < 128; k++) {
    const set = new Set();
    for (let u = (i * 128 + k) * 16; u < (i * 128 + k + 1) * 16; u++) set.add(u < 0xa0 ? 1 : w[u]);
    l += set.size > 1 ? 'm' : String([...set][0]);
  }
  lines.push(l);
}
const leaf = (i) => (/^(.)\1*$/.test(lines[i]) ? `"${lines[i][0]}"` : `slice("${lines[i]}", k, 1)`);
const tree = (lo, hi, ind) => {
  if (hi - lo === 1) return leaf(lo);
  const mid = (lo + hi) >> 1;
  return `if i < ${mid} then\n${ind}  ${tree(lo, mid, ind + '  ')}\n${ind}else\n${ind}  ${tree(mid, hi, ind + '  ')}`;
};
process.stdout.write(
  `// ${wide.length} ranges\nfn wide_t() = """\n${table(wide)}""".\n// ${zero.length} ranges\nfn zero_t() = """\n${table(zero)}""".\n` +
    `fn w_line(i: int, k: int) =\n  ${tree(0, 32, '  ')}.\n`
);
