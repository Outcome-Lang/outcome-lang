// Zarith for wasm_of_ocaml: the JavaScript half (see zarith_wasm.wat).
// Only integers too large for an OCaml int reach here, as BigInts; every
// function takes and returns BigInts (i64 arguments arrive as BigInts).

//Provides: olz_of_i64
function olz_of_i64(x) { return x; }

//Provides: olz_small
function olz_small(b) { return b >= -1073741824n && b <= 1073741823n ? 1 : 0; }

//Provides: olz_to_i32
function olz_to_i32(b) { return Number(b); }

//Provides: olz_fits64
function olz_fits64(b) { return b >= -9223372036854775808n && b <= 9223372036854775807n ? 1 : 0; }

//Provides: olz_to_i64
function olz_to_i64(b) { return b; }

//Provides: olz_op2
function olz_op2(op, a, b) {
  switch (op) {
    case 0: return a + b;
    case 1: return a - b;
    case 2: return a * b;
    case 3: return a / b;
    case 4: return a % b;
    case 5: { const q = a / b; return a % b !== 0n && (a < 0n) !== (b < 0n) ? q - 1n : q; }
    default: { const q = a / b; return a % b !== 0n && (a < 0n) === (b < 0n) ? q + 1n : q; }
  }
}

//Provides: olz_op1
function olz_op1(op, a) {
  switch (op) {
    case 0: return -a;
    case 1: return a < 0n ? -a : a;
    case 2: return a + 1n;
    default: return a - 1n;
  }
}

//Provides: olz_shift
function olz_shift(right, a, n) { return right ? a >> BigInt(n) : a << BigInt(n); }

//Provides: olz_cmp
function olz_cmp(a, b) { return a < b ? -1 : a > b ? 1 : 0; }

//Provides: olz_sign
function olz_sign(a) { return a < 0n ? -1 : a > 0n ? 1 : 0; }

//Provides: olz_numbits
function olz_numbits(a) { if (a < 0n) a = -a; return a === 0n ? 0 : a.toString(2).length; }

//Provides: olz_of_f64
function olz_of_f64(f) { return BigInt(Math.trunc(f)); }

//Provides: olz_hash
function olz_hash(a) {
  let h = 0;
  for (let x = a < 0n ? -a : a; x > 0n; x >>= 32n) h = (Math.imul(h, 31) + Number(x & 0xffffffffn)) | 0;
  return a < 0n ? ~h : h;
}

//Provides: olz_to_dec
function olz_to_dec(a) { return a.toString(); }

// Z.format: "%[flags][width][conversion]", flags among - + space 0 #,
// conversions d i u x X o b
//Provides: olz_format
function olz_format(fmt, a) {
  const m = /^%([-+ 0#]*)(\d*)([diuxXob]?)$/.exec(fmt);
  if (!m) return a.toString();
  const flags = m[1], width = m[2] ? parseInt(m[2], 10) : 0, conv = m[3] || "d";
  const base = { x: 16, X: 16, o: 8, b: 2 }[conv] || 10;
  const neg = a < 0n;
  let digits = (neg ? -a : a).toString(base);
  if (conv === "X") digits = digits.toUpperCase();
  const prefix = flags.includes("#") && base !== 10 ? (conv === "X" ? "0X" : { 16: "0x", 8: "0o", 2: "0b" }[base]) : "";
  const sign = neg ? "-" : flags.includes("+") ? "+" : flags.includes(" ") ? " " : "";
  const len = sign.length + prefix.length + digits.length;
  if (len >= width) return sign + prefix + digits;
  if (flags.includes("-")) return sign + prefix + digits + " ".repeat(width - len);
  if (flags.includes("0")) return sign + prefix + "0".repeat(width - len) + digits;
  return " ".repeat(width - len) + sign + prefix + digits;
}

// Z.of_substring_base: an optional sign, then (base 0) an optional 0x 0o 0b
// prefix, then digits, underscores allowed between them; null if invalid
//Provides: olz_parse
function olz_parse(base, s, pos, len) {
  let t = s.substr(pos, len), neg = false;
  if (t[0] === "-" || t[0] === "+") { neg = t[0] === "-"; t = t.slice(1); }
  if (base === 0) {
    const p = t.slice(0, 2).toLowerCase();
    if (p === "0x") { base = 16; t = t.slice(2); }
    else if (p === "0o") { base = 8; t = t.slice(2); }
    else if (p === "0b") { base = 2; t = t.slice(2); }
    else base = 10;
  }
  t = t.replace(/_/g, "");
  if (t === "" || base < 2 || base > 16) return null;
  let v = 0n;
  const B = BigInt(base);
  for (const c of t.toLowerCase()) {
    const d = parseInt(c, 16);
    if (Number.isNaN(d) || d >= base) return null;
    v = v * B + BigInt(d);
  }
  return neg ? -v : v;
}
