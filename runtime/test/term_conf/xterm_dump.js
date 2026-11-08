// The reference side of term_conform: replays a case through xterm.js
// (headless, with Unicode 11 widths) and writes the screen it ends with in
// the dump format term_conform.ml writes for std/term.ol.
//
//   node xterm_dump.js CASE... (writes CASE's golden next to it: x.case -> x.golden)
//
// Needs @xterm/headless 6.0.0 and @xterm/addon-unicode11 0.9.0 (pinned; in
// a directory of its own, given as XTERM_DIR, or on node's path):
//   mkdir xt && cd xt && npm install --save-exact @xterm/headless@6.0.0 @xterm/addon-unicode11@0.9.0
//
// A case: a first line "COLS ROWS", then chunks, each its length in decimal,
// a newline and its bytes (what ol-desktop records with OL_DESKTOP_RECORD).
//
// The dump (one fact per line; text quoted with \\ \" \xNN, a wide
// character's second cell as \z; trailing blanks left out):
//   size C R / cursor X Y / pendwrap 0|1 / alt 0|1 / region TOP BOT
//   modes cursor=. wrap=. appcur=. paste=. insert=. origin=. mouse=. sgrmouse=. focus=. keypad=.
//   title "..." / bell N (the chunks that rang it) / reply "..."
//   row Y "text" / style Y A-B FL:FG:BG ... (the runs not in the default pen)
//   sbcount N / sb K "text" / sbstyle K ...
// FL is term.ol's flags (bold 1, dim 2, italic 4, underline 8, blink 16,
// inverse 32, hidden 64, strike 128); colors -1 default, 0..255, 256+0xRRGGBB.

const fs = require('fs');
const path = require('path');
const dir = process.env.XTERM_DIR;
const need = (m) => require(dir ? path.join(dir, 'node_modules', m) : m);
const { Terminal } = need('@xterm/headless');
const { Unicode11Addon } = need('@xterm/addon-unicode11');

function readCase(file) {
  const buf = fs.readFileSync(file);
  let i = buf.indexOf(10);
  const [cols, rows] = buf.slice(0, i).toString().trim().split(/\s+/).map(Number);
  i++;
  const chunks = [];
  while (i < buf.length) {
    const j = buf.indexOf(10, i);
    const n = Number(buf.slice(i, j).toString());
    chunks.push(buf.slice(j + 1, j + 1 + n));
    i = j + 1 + n;
  }
  return { cols, rows, chunks };
}

function quote(s) {
  let o = '"';
  for (const ch of s) {
    const c = ch.codePointAt(0);
    if (ch === '\\') o += '\\\\';
    else if (ch === '"') o += '\\"';
    else if (c < 32 || c === 127) o += '\\x' + c.toString(16).padStart(2, '0');
    else o += ch;
  }
  return o + '"';
}

function color(mode, isDef, isRGB, v) {
  if (isDef) return -1;
  if (isRGB) return 256 + v;
  return v;
}

function cellPen(c) {
  let fl = 0;
  if (c.isBold()) fl += 1;
  if (c.isDim()) fl += 2;
  if (c.isItalic()) fl += 4;
  if (c.isUnderline()) fl += 8;
  if (c.isBlink()) fl += 16;
  if (c.isInverse()) fl += 32;
  if (c.isInvisible()) fl += 64;
  if (c.isStrikethrough()) fl += 128;
  const fg = color(0, c.isFgDefault(), c.isFgRGB(), c.getFgColor());
  const bg = color(0, c.isBgDefault(), c.isBgRGB(), c.getBgColor());
  return fl + ':' + fg + ':' + bg;
}

// a line: its text (as cells, \z for a wide character's second) and its styled runs
function lineDump(line, cols) {
  let t = '';
  const pens = [];
  for (let x = 0; x < cols; x++) {
    const c = line.getCell(x);
    if (!c) { t += ' '; pens.push('0:-1:-1'); continue; }
    if (c.getWidth() === 0) t += '\u0000z';
    else { const ch = c.getChars(); t += ch === '' ? ' ' : ch; }
    pens.push(cellPen(c));
  }
  return { t, pens };
}

function quoteCells(t) {
  // \u0000z marks a wide character's second cell
  return quote(t.replace(/ +$/, '')).replace(/\\x00z/g, '\\z');
}

function runs(pens) {
  const out = [];
  let a = 0;
  for (let x = 1; x <= pens.length; x++) {
    if (x === pens.length || pens[x] !== pens[a]) {
      if (pens[a] !== '0:-1:-1') out.push(a + '-' + (x - 1) + ' ' + pens[a]);
      a = x;
    }
  }
  return out.join(' ');
}

async function dump(file) {
  const { cols, rows, chunks } = readCase(file);
  const term = new Terminal({ cols, rows, scrollback: 5000, allowProposedApi: true });
  term.loadAddon(new Unicode11Addon());
  term.unicode.activeVersion = '11';
  let reply = '', title = '', bell = 0;
  term.onData((d) => { reply += d; });
  term.onBinary((d) => { reply += d; });
  term.onTitleChange((t) => { title = t; });
  term.onBell(() => { bell++; });
  // bell: the chunks that rang it (term.ol rings once a tick)
  let rang = 0;
  for (const c of chunks) {
    const b0 = bell;
    await new Promise((res) => term.write(new Uint8Array(c), res));
    if (bell > b0) rang++;
  }
  const core = term._core;
  const b = term.buffer.active;
  const m = term.modes;
  const ib = core.buffer;
  const out = [];
  out.push(`size ${cols} ${rows}`);
  out.push(`cursor ${Math.min(b.cursorX, cols - 1)} ${b.cursorY}`);
  out.push(`pendwrap ${b.cursorX >= cols && m.wraparoundMode ? 1 : 0}`);
  out.push(`alt ${b.type === 'alternate' ? 1 : 0}`);
  out.push(`region ${ib.scrollTop} ${ib.scrollBottom}`);
  const bit = (v) => (v ? 1 : 0);
  out.push(
    `modes cursor=${bit(!core.coreService.isCursorHidden)} wrap=${bit(m.wraparoundMode)} appcur=${bit(m.applicationCursorKeysMode)}` +
      ` paste=${bit(m.bracketedPasteMode)} insert=${bit(m.insertMode)} origin=${bit(m.originMode)}` +
      ` mouse=${bit(m.mouseTrackingMode !== 'none')} sgrmouse=${bit(core.coreMouseService.activeEncoding === 'SGR')}` +
      ` focus=${bit(m.sendFocusMode)} keypad=${bit(m.applicationKeypadMode)}`
  );
  out.push(`title ${quote(title)}`);
  out.push(`bell ${rang}`);
  out.push(`reply ${quote(reply)}`);
  for (let y = 0; y < rows; y++) {
    const d = lineDump(b.getLine(b.baseY + y), cols);
    out.push(`row ${y} ${quoteCells(d.t)}`);
    const r = runs(d.pens);
    if (r) out.push(`style ${y} ${r}`);
  }
  // the scrollback (the main screen's, also while the alternate one is shown)
  const nb = term.buffer.normal;
  out.push(`sbcount ${nb.baseY}`);
  for (let k = 0; k < nb.baseY; k++) {
    const d = lineDump(nb.getLine(k), cols);
    out.push(`sb ${k} ${quoteCells(d.t)}`);
    const r = runs(d.pens);
    if (r) out.push(`sbstyle ${k} ${r}`);
  }
  fs.writeFileSync(file.replace(/\.case$/, '.golden'), out.join('\n') + '\n');
}

(async () => {
  for (const f of process.argv.slice(2)) await dump(f);
})();
