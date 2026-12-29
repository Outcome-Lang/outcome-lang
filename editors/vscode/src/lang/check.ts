// Type checking and the compiler's other checks: a port of runtime/lang/elab.ml,
// for instant feedback while typing.
//
// Messages and positions match the compiler's. The compiler stops at its first
// error; this keeps going, one declaration at a time, so its first error is the
// compiler's and the rest are a bonus. Proving properties (always, always next) and
// the verified checker itself are not ported: those come from running the real
// compiler (see olcheck.ts).

import { PAGE_RELS, PartUse, pageSignature, templateRules } from "./page";
import { namedColumns, resolveNamed } from "./named";
import { partitionError } from "./partition";
import { BodyLit, alternatives, checkOneSided } from "./formulas";
import {
  Column, Decl, EnumCase, Expr, Head, Literal, MAX_TYPE_PARTS, Name, Param, Role, RuleDecl, Span, TBool, TInt, TStr, TUnit, Ty, showTy, tyEq,
  StackStmt, childExprs, mapStack, unchecked,
} from "./ast";

export interface CheckError {
  /** Where the compiler reports the error. */
  pos: number;
  start: number;
  end: number;
  message: string;
}

export interface RelInfo {
  name: Name;
  role: Role;
  cols: Column[];
  decl: Decl & { d: "rel" };
  /** Declared by a [use]d module (its positions are in that file). */
  imported?: boolean;
  /** The module's file, when it is known. */
  from?: Source;
}

/** A file of the program: its path (when it has one) and text. */
export interface Source {
  file?: string;
  src: string;
}

/** A part of a page ([part changes-tab(p: int) { ... }]), and the file it is written in. */
export interface PartInfo extends Source {
  decl: Decl & { d: "part" };
}

export interface FnInfo {
  name: Name;
  tparams?: Name[];
  params: Param[];
  body: Expr;
  decl: Decl & { d: "fn" };
  /** Its result type, when its body type-checks. */
  ret?: Ty;
  /** Declared by a [use]d module (its positions are in that file). */
  imported?: boolean;
  /** The module's file, when it is known. */
  from?: Source;
  /** Its result type is [ret], without looking at the body: a module's parameter, or a function of a module instance. */
  fixed?: boolean;
}

/** A newtype or refinement: its base type, and a refinement's condition on [value]. */
export interface NominalInfo {
  name: Name;
  base: Ty;
  pred?: Expr;
  decl: Decl & { d: "nominal" };
}

/** An enum whose cases carry values. */
export interface UnionInfo {
  name: Name;
  cases: EnumCase[];
  decl: Decl & { d: "enum" };
}

export interface CheckResult {
  errors: CheckError[];
  rels: Map<string, RelInfo>;
  fns: Map<string, FnInfo>;
  /** The type of each variable occurrence, by its start offset. */
  varTypes: Map<number, Ty>;
  /** Each enum and its cases. */
  enums: Map<string, string[]>;
  /** Newtypes and refinements. */
  nominals: Map<string, NominalInfo>;
  /** Enums with values. */
  unions: Map<string, UnionInfo>;
  /** [type name = T.], in the program and its modules. */
  aliases: Map<string, Ty>;
  /** The parts of the program's pages, in its files and the modules it uses. */
  parts: Map<string, PartInfo>;
  /** The program has a widget (widget "x.js"): a tag with a - that names no part is one of its elements. */
  widgets: boolean;
}

class Fail extends Error {
  constructor(public err: CheckError) {
    super(err.message);
  }
}

type Env = [string, Ty][];

const lookup = (env: Env, x: string): Ty | undefined => env.find(([y]) => y === x)?.[1];

export const BUILTINS: Record<string, { sig: string; doc: string }> = {
  show: { sig: "show(n: int): str", doc: "The decimal text of an integer." },
  escape: { sig: "escape(s: str): str", doc: "HTML-escapes text. Proved never to output `<`." },
  len: { sig: "len(s: str): int", doc: "The length of a string, in bytes." },
  join: { sig: "join(parts: list<str>): str", doc: "Concatenates a list of strings (or of html, into html). Use it instead of a `++` chain inside a fold." },
  int: {
    sig: "int(s: str): option<int>",
    doc: "Parses a decimal integer: `some(n)` only when `s` is `n`'s own decimal text (`show(n) == s`), otherwise `none`.",
  },
  length: { sig: "length(s: str): int", doc: "The number of characters (Unicode code points) of a string." },
  text: { sig: "text(s: str): html", doc: "Text as HTML: escaped, so it can only ever be text." },
  raw: { sig: "raw(s: str): html", doc: "Text that is HTML you trust, as it is." },
  some: { sig: "some(x)", doc: "An option that holds `x`. In a rule body, `some(x) = e` matches when `e` holds a value, and names it `x`." },
  safe_div: { sig: "safe_div(x: int, d: int): option<int>", doc: "`x / d`, or `none` when `d` is 0 (`x / 0` itself is 0)." },
  safe_mod: { sig: "safe_mod(x: int, d: int): option<int>", doc: "`x % d`, or `none` when `d` is 0 (`x % 0` itself is `x`)." },
  starts_with: { sig: "starts_with(s: str, prefix: str): bool", doc: "Whether `s` starts with `prefix`." },
  chars: { sig: "chars(s: str): list<str>", doc: "The characters (bytes) of a string, in order." },
  lower: { sig: "lower(s: str): str", doc: "ASCII lower-casing." },
  upper: { sig: "upper(s: str): str", doc: "ASCII upper-casing." },
  sha256: { sig: "sha256(s: str): str", doc: "SHA-256 of the string's bytes, as 64 lower-case hexadecimal digits." },
  hmac_sha256: { sig: "hmac_sha256(key: str, message: str): str", doc: "HMAC-SHA256 as lower-case hexadecimal digits." },
  password_hash: { sig: "password_hash(password: str, salt: str): str", doc: "PBKDF2-HMAC-SHA256 with 210000 iterations and a 32-byte result, as lower-case hexadecimal digits." },
  slice: {
    sig: "slice(s: str, i: int, n: int): str",
    doc: "The bytes at positions `i` to `i + n - 1` that `s` has (positions from 0): out of range gives `\"\"`.",
  },
  slice_chars: {
    sig: "slice_chars(s: str, i: int, n: int): str",
    doc: "Like `slice`, counted in characters (code points, as `length` counts them); never cuts a character of valid UTF-8 in half.",
  },
  byte: { sig: "byte(s: str, i: int): int", doc: "The byte at position `i`, 0 to 255, or -1 if there is none." },
  u8_at: { sig: "u8_at([bytes...], i: int): int", doc: "Index a compile-time byte table. Returns -1 outside the table." },
  bounded_iter: { sig: "bounded_iter(limit, initial, accumulator, done, next)", doc: "Return the accumulator when done is true or the literal step limit (1–64) is reached." },
  from_byte: { sig: "from_byte(n: int): str", doc: "The one-byte string of `n` for 0 to 255; `\"\"` otherwise." },
  find: {
    sig: "find(s: str, sub: str, from: int = 0): int",
    doc: "The first position `>= from` where `sub` occurs in `s`, or -1. A negative `from` searches from 0; `\"\"` occurs at every position up to `len(s)`.",
  },
  split: {
    sig: "split(s: str, sep: str): list<str>",
    doc: "The pieces between occurrences of `sep`, left to right. `split(\"\", sep)` is `[\"\"]`; an empty `sep` gives `[s]`.",
  },
  repeat: { sig: "repeat(s: str, n: int): str", doc: "`s`, `n` times; `\"\"` for `n <= 0`." },
  rev: { sig: "rev(l: list<T>): list<T>", doc: "The list reversed. `fold rev(l) ...` takes `l` from its first element." },
  enumerate: {
    sig: "enumerate(l: list<T>): list<(int, T)>",
    doc: "The elements with their positions from 0: `[(0, a), (1, b)]`. In a rule body, `(k, x) in enumerate(l)` gives one solution per element; the key checker knows a position determines its element.",
  },
  collect: {
    sig: "collect(e)",
    doc: "Only as the last argument of a rule head: groups the body's solutions by the other head arguments and gives each group the sorted, duplicate-free list of `e` values. An empty group produces no fact.",
  },
  collect0: {
    sig: "collect0(e)",
    doc: "Total empty-default `collect(e)`: emits `nil<T>` when no solutions match for a group bound by leading group literals.",
  },
  count: {
    sig: "count()",
    doc: "Only as the last argument of a rule head: the number of the body's solutions in each group of the other head arguments (an int). Without other head arguments, 0 when nothing matches.",
  },
  count0: {
    sig: "count0()",
    doc: "Total empty-default `count()`: emits `0` when no solutions match for a group bound by leading group literals.",
  },
  sum: {
    sig: "sum(e)",
    doc: "Only as the last argument of a rule head: the sum of the int `e` over the body's solutions in each group (each solution counts once, equal values too). Without other head arguments, 0 when nothing matches.",
  },
  sum0: {
    sig: "sum0(e)",
    doc: "Total empty-default `sum(e)`: emits `0` when no solutions match for a group bound by leading group literals.",
  },
  min: { sig: "min(e)", doc: "Only as the last argument of a rule head: the least int `e` over the body's solutions in each group." },
  max: { sig: "max(e)", doc: "Only as the last argument of a rule head: the greatest int `e` over the body's solutions in each group." },
  checked_add: { sig: "checked_add(a: int, b: int): option<int>", doc: "Adds `a + b`, returning `some(r)` if within Wasm 62-bit integer range `[-2^62, 2^62 - 1]`, or `none` on overflow." },
  checked_sub: { sig: "checked_sub(a: int, b: int): option<int>", doc: "Subtracts `a - b`, returning `some(r)` if within Wasm 62-bit integer range `[-2^62, 2^62 - 1]`, or `none` on overflow." },
  checked_mul: { sig: "checked_mul(a: int, b: int): option<int>", doc: "Multiplies `a * b`, returning `some(r)` if within Wasm 62-bit integer range `[-2^62, 2^62 - 1]`, or `none` on overflow." },
  checked_neg: { sig: "checked_neg(a: int): option<int>", doc: "Negates `-a`, returning `some(-a)` if within Wasm 62-bit integer range `[-2^62, 2^62 - 1]`, or `none` on overflow." },
};

/** Builtins that are only aggregates in a rule head: a program may name its own functions so. */
export const AGGREGATES = ["count", "count0", "sum", "sum0", "min", "max"];

/** The names the compiler takes as built-ins before the program's functions: a function cannot have one. */
export const BUILTIN_NAMES = [
  "show", "escape", "len", "join", "text", "raw", "int", "some", "chars", "lower", "upper", "length",
  "starts_with", "collect", "collect0", "count0", "sum0", "enumerate", "slice", "slice_chars", "byte", "u8_at", "bounded_iter", "from_byte", "find", "split", "repeat", "rev",
  "sha256", "hmac_sha256", "password_hash", "checked_add", "checked_sub", "checked_mul", "checked_neg",
];

/** The HTTP platform's relations, as a program declares them (docs/language.md, The HTTP platform). */
export const PLATFORM_DECLS: Record<string, string> = {
  request: "input  request(rid: int, method: str, path: str)",
  segment: "input  segment(rid: int, pos: int, seg: str)",
  form: "input  form(rid: int, key: str, value: str)",
  header: "input  header(rid: int, name: str, value: str)",
  cookie: "input  cookie(rid: int, name: str, value: str)",
  random: "input  random(rid: int, hex: str)",
  tick: "input  tick(rid: int)",
  response: "output response(rid: int, status: int, ctype: str, body: str)",
  redirect: "output redirect(rid: int, location: str)",
  response_header: "output response_header(rid: int, name: str, value: str)",
};

/** [e] is text made only of string literals (joined, or chosen by if): the program's own text, trusted as HTML. */
function literalText(e: Expr): boolean {
  switch (e.k) {
    case "str": return true;
    case "if": return literalText(e.a) && literalText(e.b);
    case "bin": return e.op === "++" && literalText(e.a) && literalText(e.b);
    default: return false;
  }
}

/** [e], of type [have], can stand where [want] is expected. */
const fits = (e: Expr, have: Ty, want: Ty): boolean => tyEq(have, want) || (want.t === "html" && have.t === "str" && literalText(e));

/** What to say when a str stands where html is expected. */
const htmlHint = (want: Ty, have: Ty): string =>
  want.t === "html" && have.t === "str"
    ? ": write text(...) to put it in as text (escaped), or raw(...) to say it is HTML you trust"
    : "";

const hasTy = (t: Ty, p: (t: Ty) => boolean): boolean => {
  if (p(t)) return true;
  switch (t.t) {
    case "list": case "opt": return hasTy(t.elem, p);
    case "pair": return hasTy(t.a, p) || hasTy(t.b, p);
    case "result": return hasTy(t.ok, p) || hasTy(t.err, p);
    case "rec": return t.fs.some(([, x]) => hasTy(x, p));
    default: return false;
  }
};

const plural = (n: number, one: string, many: string) => (n === 1 ? one : many);

interface RuleInfo {
  head: string;
  pos: number;
  span: { start: number; end: number };
  bodyRels: [string, boolean][];
  agg: boolean;
  generative: boolean;
  /** The expressions read for it, every fn call written out. */
  nodes: number;
}

/** A relation the compiler makes (a route's view, R#updated, answer_response): declared at [at]. */
const madeRel = (name: string, role: Role, cols: [string, Ty][], at: Decl, what: string): Decl & { d: "rel" } => {
  const n = { name, start: at.start, end: at.start };
  return {
    d: "rel", role, name: n, cols: cols.map(([c, ty]) => ({ name: { name: c, start: at.start, end: at.start }, ty })),
    via: { kind: "made", what, decl: at }, pos: at.pos, start: at.start, end: at.end,
  };
};

/**
 * What the compiler writes out for a rule, a program and a property at most, in expression
 * nodes: a fn is written out at each call, so a few dozen lines can stand for any number.
 * Here they are the steps the checker takes, which are about as many.
 */
const MAX_RULE_NODES = 1_000_000;
const MAX_PROGRAM_NODES = 25_000_000;
const MAX_PROPERTY_NODES = 20_000;

/** Inputs that bundle many elements, and the column that names one: a contract says which it means. */
const ELEMENT_KEYS: Record<string, string> = { request: "path", form: "key", segment: "pos", ws_arg: "pos", header: "name", cookie: "name" };

/** Headers that frame or route a request, which a contract does not set (- for _, small letters). */
const RESERVED_HEADERS = [
  "host", "content-length", "transfer-encoding", "connection", "keep-alive", "upgrade", "te", "trailer", "expect",
  "forwarded", "x-forwarded-for", "x-forwarded-host", "x-forwarded-proto", "x-real-ip",
];

/** Where the compiler puts an error it has no declaration for: line 1, column 1. */
const FILE_START: Span & { pos: number } = { pos: 0, start: 0, end: 1 };

class Checker {
  rels = new Map<string, RelInfo>();
  fns = new Map<string, FnInfo>();
  calling: string[] = [];
  varTypes = new Map<number, Ty>();
  errors: CheckError[] = [];
  /** Each enum and its cases. */
  enums = new Map<string, string[]>();
  nominals = new Map<string, NominalInfo>();
  unions = new Map<string, UnionInfo>();
  aliases = new Map<string, Ty>();
  /** Names of module instances that their module does not export (m.NAME). */
  privateNames = new Set<string>();
  private seen = new Set<string>();
  /** Fresh variables of the compiler's own, numbered as it numbers them. */
  private fresh = 0;
  /** What every file of the whole program declares (see declContext). */
  context?: Context;
  /** The expressions [elab] may still read, and what to say when that is not enough. */
  private left = MAX_RULE_NODES;
  private tooMuch = (e: Expr): never =>
    this.fail(e.pos, e,
      `with every fn call written out, this comes to more than ${MAX_RULE_NODES} expression nodes (a fn that calls another twice doubles it at each level): keep the results of parts of it in views`);

  constructor(private src: string) {}

  fail(pos: number, span: { start: number; end: number }, message: string): never {
    throw new Fail({ pos, start: span.start, end: Math.max(span.end, span.start + 1), message });
  }

  /** Runs [f], recording its error instead of stopping. */
  attempt<T>(f: () => T): T | undefined {
    try {
      return f();
    } catch (e) {
      if (!(e instanceof Fail)) throw e;
      const key = `${e.err.pos}:${e.err.start}:${e.err.message}`;
      if (!this.seen.has(key)) {
        this.seen.add(key);
        this.errors.push(e.err);
      }
      return undefined;
    }
  }

  // ---------- types ----------

  nominalOf(n: string): NominalInfo | undefined { return this.nominals.get(n); }
  unionOf(n: string): UnionInfo | undefined { return this.unions.get(n); }

  /** The union and the position of a case of it. */
  unionCase(x: string): { union: UnionInfo; index: number; fields: Column[] } | undefined {
    for (const u of this.unions.values()) {
      const index = u.cases.findIndex((c) => c.name.name === x);
      if (index >= 0) return { union: u, index, fields: u.cases[index].fields };
    }
    return undefined;
  }

  /** The enum a case belongs to. */
  enumOf(x: string): string | undefined {
    for (const [n, cs] of this.enums) if (cs.includes(x)) return n;
    return undefined;
  }

  /** A case of an enum, with values or without: a constant. */
  isCase(x: string): boolean {
    return !!this.enumOf(x) || !!this.unionCase(x);
  }

  /** Capitalized names are enum cases, never variables. */
  notACase(pos: number, span: Span, x: string): void {
    if (x !== "" && x[0] >= "A" && x[0] <= "Z" && !this.enumOf(x) && !this.unionCase(x)) {
      const near = [...this.enums].find(([, cs]) => cs.some((y) => y.toLowerCase() === x.toLowerCase()));
      this.fail(pos, span,
        `${x} is not a case of any enum${near ? `; ${near[0]} has ${near[1].join(", ")}` : ""} (names that start with a capital letter are enum cases; variables start lower-case)`);
    }
  }

  private typeSizes = new Map<string, number>();

  /** The parts of a type with its newtypes and enums written out; one that contains itself would have no end. */
  typeSize(pos: number, span: Span, t: Ty): number {
    const go = (inside: string[], t: Ty): number => {
      const sum = (ts: Ty[]): number =>
        ts.reduce((n, x) => {
          const k = n + go(inside, x);
          if (k > MAX_TYPE_PARTS) this.fail(pos, span, `this type has more than ${MAX_TYPE_PARTS} parts with the types it names written out`);
          return k;
        }, 1);
      switch (t.t) {
        case "enum": {
          const known = this.typeSizes.get(t.name);
          if (known !== undefined) return known;
          if (inside.includes(t.name))
            this.fail(pos, span,
              `the type ${t.name} contains itself (${[...inside, t.name].join(" -> ")}): a value has a fixed size here; keep its parts as facts, each with the id of what it is part of`);
          const nom = this.nominalOf(t.name), un = this.unionOf(t.name);
          const k = go([...inside, t.name],
            nom ? nom.base : un ? { t: "rec", fs: un.cases.flatMap((c): [string, Ty][] => [["", TUnit], ...c.fields.map((f): [string, Ty] => [f.name.name, f.ty])]) } : TStr);
          this.typeSizes.set(t.name, k);
          return k;
        }
        case "list": case "opt": return sum([t.elem]);
        case "pair": return sum([t.a, t.b]);
        case "result": return sum([t.ok, t.err]);
        case "rec": return sum(t.fs.map(([, x]) => x));
        default: return 1;
      }
    };
    return go([], t);
  }

  /** A type a program writes: its enums must be declared. */
  checkTy(pos: number, span: Span, t: Ty): void {
    this.typeSize(pos, span, t);
    this.checkTyNames(pos, span, t);
  }

  private checkTyNames(pos: number, span: Span, t: Ty): void {
    switch (t.t) {
      case "enum":
        if (!this.enums.has(t.name) && !this.nominalOf(t.name) && !this.unionOf(t.name))
          this.fail(pos, span, `unknown type ${t.name} (declare it: enum ${t.name} = A | B., or newtype ${t.name} = int.)`);
        return;
      case "list": case "opt": this.checkTyNames(pos, span, t.elem); return;
      case "result": this.checkTyNames(pos, span, t.ok); this.checkTyNames(pos, span, t.err); return;
      case "pair": this.checkTyNames(pos, span, t.a); this.checkTyNames(pos, span, t.b); return;
      case "rec": t.fs.forEach(([, x]) => this.checkTyNames(pos, span, x)); return;
    }
  }

  /** A type with a refinement in it. */
  refinedIn(t: Ty): boolean {
    switch (t.t) {
      case "enum": {
        const n = this.nominalOf(t.name);
        return n ? (n.pred ? true : this.refinedIn(n.base)) : false;
      }
      case "list": case "opt": return this.refinedIn(t.elem);
      case "pair": return this.refinedIn(t.a) || this.refinedIn(t.b);
      case "result": return this.refinedIn(t.ok) || this.refinedIn(t.err);
      case "rec": return t.fs.some(([, x]) => this.refinedIn(x));
      default: return false;
    }
  }

  // ---------- expressions ----------

  /** What to say when a str stands where html is expected, or a newtype where its base is (and the other way round). */
  hint(want: Ty, have: Ty): string {
    const h = htmlHint(want, have);
    if (h) return h;
    if (have.t === "enum") {
      const n = this.nominalOf(have.name);
      if (n && tyEq(n.base, want)) return `: a ${have.name} is not a ${showTy(want)}; write x.value for the ${showTy(want)} it holds`;
    }
    if (want.t === "enum") {
      const n = this.nominalOf(want.name);
      if (n && tyEq(n.base, have)) return `: write ${want.name}(x) to make a ${want.name} from a ${showTy(have)}`;
    }
    return "";
  }

  /**
   * What the compiler takes as a fact when it reads a body's formulas (expand_formulas, right
   * after parsing): any call that is not a function's name, a builtin's, a newtype's or a case's.
   */
  isFact(f: string): boolean {
    return !(BUILTIN_NAMES.includes(f) || ["ok", "err", "safe_div", "safe_mod"].includes(f) || this.fns.has(f) || this.fnNames.has(f) ||
      this.nominals.has(f) || !!this.unionCase(f) || f.startsWith("%"));
  }

  /** The program's own functions, by name (for isFact before they are elaborated). */
  fnNames = new Set<string>();

  fitsTy(have: Ty, want: Ty): boolean {
    if (tyEq(have, want)) return true;
    if (have.t === "enum") {
      const n = this.nominalOf(have.name);
      if (n?.pred && this.fitsTy(n.base, want)) return true;
    }
    if (have.t === "list" && want.t === "list") return this.fitsTy(have.elem, want.elem);
    if (have.t === "opt" && want.t === "opt") return this.fitsTy(have.elem, want.elem);
    if (have.t === "pair" && want.t === "pair") return this.fitsTy(have.a, want.a) && this.fitsTy(have.b, want.b);
    if (have.t === "result" && want.t === "result") return this.fitsTy(have.ok, want.ok) && this.fitsTy(have.err, want.err);
    if (have.t === "rec" && want.t === "rec") {
      return have.fs.length === want.fs.length &&
        have.fs.every(([k, ty], i) => k === want.fs[i][0] && this.fitsTy(ty, want.fs[i][1]));
    }
    return false;
  }

  fits(e: Expr, have: Ty, want: Ty): boolean {
    return this.fitsTy(have, want) || fits(e, have, want);
  }

  want(t: Ty, got: Ty, what: Expr): void {
    if (!this.fits(what, got, t))
      this.fail(what.pos, what, `expected ${showTy(t)} here but this has type ${showTy(got)}${this.hint(t, got)}`);
  }

  elab(env: Env, e: Expr, expect?: Ty): Ty {
    if (--this.left < 0) this.tooMuch(e);
    switch (e.k) {
      case "int": return TInt;
      case "str": return TStr;
      case "bool": return TBool;
      case "unit": return TUnit;
      case "var": {
        const en = this.enumOf(e.name);
        if (en) return { t: "enum", name: en };
        if (this.unionCase(e.name)) return this.elabCall(env, { k: "call", f: { name: e.name, start: e.start, end: e.end }, args: [], pos: e.pos, start: e.start, end: e.end });
        const t = lookup(env, e.name);
        if (!t) {
          this.notACase(e.pos, e, e.name);
          this.fail(e.pos, e,
            `unbound variable ${e.name}: in a rule, a name is bound by a fact (rel(..., ${e.name}, ...)) or by ${e.name} = expr before it is used in a condition, a not, or the head; in a fn, only its parameters and let names are bound`);
        }
        this.varTypes.set(e.start, t);
        return t;
      }
      case "wild": this.fail(e.pos, e, "_ can only be an argument of a relation");
      case "named": case "rest": this.fail(e.pos, e, "col: e and .. are only arguments of an atom of a declared relation");
      case "record": {
        const expMap = expect?.t === "rec" ? new Map(expect.fs) : undefined;
        const fs = e.fs.map((f): [string, Ty] => [f.name.name, this.elab(env, f.e, expMap?.get(f.name.name))]);
        return { t: "rec", fs };
      }
      case "with": {
        // r with (f: e, ...): the record whose fields are r's, except those given
        const t = this.elab(env, e.a, expect);
        if (t.t !== "rec") this.fail(e.pos, e, `only a record can be changed with \`with\`, but this is a ${showTy(t)}`);
        for (const f of e.fs)
          if (!t.fs.some(([g]) => g === f.name.name))
            this.fail(e.pos, e, `${showTy(t)} has no field ${f.name.name} (its fields: ${t.fs.map(([g]) => g).join(", ")})`);
        const fs = t.fs.map(([g, tg]): [string, Ty] => {
          const u = e.fs.find((f) => f.name.name === g);
          return [g, u ? this.elab(env, u.e, tg) : tg];
        });
        return { t: "rec", fs };
      }
      case "field": {
        const ta = this.elab(env, e.a);
        // n.value: a newtype's or refinement's value, as its base type
        if (e.f.name === "value" && ta.t === "enum" && this.nominalOf(ta.name)) return this.nominalOf(ta.name)!.base;
        if (ta.t !== "rec") this.fail(e.pos, e.f, `only records have fields, but this is a ${showTy(ta)}`);
        const f = ta.fs.find(([g]) => g === e.f.name);
        if (!f) this.fail(e.pos, e.f, `${showTy(ta)} has no field ${e.f.name} (its fields: ${ta.fs.map(([g]) => g).join(", ")})`);
        return f[1];
      }
      case "none": {
        if (e.ty) {
          this.checkTy(e.pos, e, e.ty);
          return { t: "opt", elem: e.ty };
        }
        if (expect?.t === "opt") return expect;
        this.fail(e.pos, e, "cannot infer the type of none here; write none<T>");
      }
      case "ok": {
        if (e.ty) {
          this.checkTy(e.pos, e, e.ty);
          const ta = this.elab(env, e.a, expect?.t === "result" ? expect.ok : undefined);
          return { t: "result", ok: ta, err: e.ty };
        }
        if (expect?.t === "result") {
          const ta = this.elab(env, e.a, expect.ok);
          return { t: "result", ok: ta, err: expect.err };
        }
        this.fail(e.pos, e, "cannot infer the error type of ok(...) here; write ok<E>(...)");
      }
      case "err": {
        if (e.ty) {
          this.checkTy(e.pos, e, e.ty);
          const ta = this.elab(env, e.a, expect?.t === "result" ? expect.err : undefined);
          return { t: "result", ok: e.ty, err: ta };
        }
        if (expect?.t === "result") {
          const ta = this.elab(env, e.a, expect.err);
          return { t: "result", ok: expect.ok, err: ta };
        }
        this.fail(e.pos, e, "cannot infer the ok type of err(...) here; write err<T>(...)");
      }
      case "match": {
        const tx = this.elab(env, e.e);
        if (tx.t !== "opt") this.fail(e.e.pos, e.e, `match needs an option, but this is a ${showTy(tx)}`);
        const inferOnly = (x: Expr) => (x.k === "nil" || x.k === "none" || x.k === "ok" || x.k === "err") && !x.ty;
        this.varTypes.set(e.x.start, tx.elem);
        const senv: Env = [[e.x.name, tx.elem], ...env];
        let ta: Ty;
        let tb: Ty;
        if (!expect && inferOnly(e.none) && !inferOnly(e.some)) {
          tb = this.elab(senv, e.some);
          ta = this.elab(env, e.none, tb);
        } else {
          ta = this.elab(env, e.none, expect);
          tb = this.elab(senv, e.some, expect ?? ta);
        }
        if (!tyEq(ta, tb))
          this.fail(e.some.pos, e.some, `the cases of a match must have one type, but none gives ${showTy(ta)} and some gives ${showTy(tb)}`);
        return ta;
      }
      case "matchCases": return this.elabMatchCases(env, e, expect);
      case "un": {
        if (e.op === "!") { this.want(TBool, this.elab(env, e.a), e.a); return TBool; }
        if (e.op === "-") { this.want(TInt, this.elab(env, e.a), e.a); return TInt; }
        if (e.op === "not")
          this.fail(e.pos, e, "not is for facts in a rule body (not fact(...), or not (a(x), b(x))); in an expression write !(condition)");
        this.fail(e.pos, e, `unknown operator ${e.op}`);
      }
      case "bin": {
        const inferOnly = (x: Expr) => (x.k === "nil" || x.k === "none" || x.k === "ok" || x.k === "err") && !x.ty;
        if (e.op === "::") {
          const ta = this.elab(env, e.a, expect?.t === "list" ? expect.elem : undefined);
          const tb = this.elab(env, e.b, { t: "list", elem: ta });
          if (!tyEq(tb, { t: "list", elem: ta }))
            this.fail(e.b.pos, e.b, `the tail of :: must be a list<${showTy(ta)}>, but this is a ${showTy(tb)}`);
          return tb;
        }
        if (e.op === "==" || e.op === "!=") {
          let ta: Ty;
          let tb: Ty;
          if (inferOnly(e.a) && !inferOnly(e.b)) {
            tb = this.elab(env, e.b);
            ta = this.elab(env, e.a, tb);
          } else {
            ta = this.elab(env, e.a);
            tb = this.elab(env, e.b, ta);
          }
          if (!tyEq(ta, tb)) this.fail(e.pos, e, `cannot compare a ${showTy(ta)} with a ${showTy(tb)}`);
          return TBool;
        }
        const ta = this.elab(env, e.a);
        const tb = this.elab(env, e.b);
        const both = (t: Ty) => { this.want(t, tb, e.b); this.want(t, ta, e.a); };
        switch (e.op) {
          case "+": case "-": case "*": case "/": case "%":
            if (e.op === "+" && (ta.t === "str" || tb.t === "str"))
              this.fail(e.pos, e, "+ adds numbers; join strings with ++ (and turn a number into a string with show(n))");
            both(TInt);
            return TInt;
          case "++":
            if (ta.t === "html" || tb.t === "html") {
              // html ++ html is html; a literal joins html as html; anything else must be made html first
              for (const [x, t] of [[e.a, ta], [e.b, tb]] as [Expr, Ty][])
                if (!fits(x, t, { t: "html" }))
                  this.fail(x.pos, x,
                    `this is a ${showTy(t)}, joined to html: write text(...) to put it in as text (escaped), or raw(...) to say it is HTML you trust`);
              return { t: "html" };
            }
            both(TStr);
            return TStr;
          case "&&": case "||": both(TBool); return TBool;
          case "<": case "<=": case ">": case ">=": both(TInt); return TBool;
        }
        this.fail(e.pos, e, `unknown operator ${e.op}`);
      }
      case "tuple": {
        let cur = expect;
        const ts = e.es.map((a, i) => {
          const last = i === e.es.length - 1;
          const ex = cur ? (last ? cur : cur.t === "pair" ? cur.a : undefined) : undefined;
          cur = !last && cur?.t === "pair" ? cur.b : undefined;
          return this.elab(env, a, ex);
        });
        let t = ts[ts.length - 1];
        for (let i = ts.length - 2; i >= 0; i--) t = { t: "pair", a: ts[i], b: t };
        return t;
      }
      case "proj": {
        const ta = this.elab(env, e.a);
        if (ta.t === "pair") {
          if (e.n === 0) return ta.a;
          if (e.n === 1) return ta.b;
          this.fail(e.pos, e, "pairs only have .0 and .1 (tuples nest: (a, b, c) is (a, (b, c)))");
        }
        this.fail(e.pos, e, `only pairs have .${e.n}, but this is a ${showTy(ta)}`);
      }
      case "list": {
        const elemExp = expect?.t === "list" ? expect.elem : undefined;
        const ts = e.es.map((a) => this.elab(env, a, elemExp));
        const t = ts[0];
        ts.forEach((t2, i) => {
          if (!tyEq(t2, t))
            this.fail(e.es[i].pos, e.es[i], `list elements must all be ${showTy(t)}, but this one is ${showTy(t2)}`);
        });
        return { t: "list", elem: t };
      }
      case "nil": {
        if (e.ty) return { t: "list", elem: e.ty };
        if (expect?.t === "list") return expect;
        this.fail(e.pos, e, "cannot infer the element type of [] here; write nil<T>");
      }
      case "if": {
        this.want(TBool, this.elab(env, e.c), e.c);
        const inferOnly = (x: Expr) =>
          ((x.k === "nil" || x.k === "none" || x.k === "ok" || x.k === "err") && !x.ty) ||
          (x.k === "call" && (x.f.name === "ok" || x.f.name === "err") && x.args.length === 1 && !this.fns.has(x.f.name));
        let ta: Ty;
        let tb: Ty;
        if (!expect && inferOnly(e.a) && !inferOnly(e.b)) {
          tb = this.elab(env, e.b);
          ta = this.elab(env, e.a, tb);
        } else if (!expect && e.a.k === "call" && e.a.f.name === "ok" && e.a.args.length === 1 && !this.fns.has("ok") &&
                   e.b.k === "call" && e.b.f.name === "err" && e.b.args.length === 1 && !this.fns.has("err")) {
          const rt: Ty = { t: "result", ok: this.elab(env, e.a.args[0]), err: this.elab(env, e.b.args[0]) };
          ta = this.elab(env, e.a, rt);
          tb = this.elab(env, e.b, rt);
        } else if (!expect && e.a.k === "call" && e.a.f.name === "err" && e.a.args.length === 1 && !this.fns.has("err") &&
                   e.b.k === "call" && e.b.f.name === "ok" && e.b.args.length === 1 && !this.fns.has("ok")) {
          const rt: Ty = { t: "result", ok: this.elab(env, e.b.args[0]), err: this.elab(env, e.a.args[0]) };
          ta = this.elab(env, e.a, rt);
          tb = this.elab(env, e.b, rt);
        } else {
          ta = this.elab(env, e.a, expect);
          tb = this.elab(env, e.b, expect ?? ta);
        }
        // the branches have one type; a literal branch beside an html one is html
        const t = fits(e.b, tb, ta) ? ta : fits(e.a, ta, tb) ? tb : ta;
        this.want(t, tb, e.b);
        this.want(t, ta, e.a);
        return t;
      }
      case "slot":
        this.want(TInt, this.elab(env, e.index), e.index);
        return TInt;
      case "stack": {
        const returns: { value: Expr; ty: Ty }[] = [];
        const walk = (stmts: StackStmt[], locals: Env): Env => {
          for (const s of stmts) {
            if (s.k === "local") {
              const ty = this.elab(locals, s.value);
              this.varTypes.set(s.name.start, ty);
              locals = [[s.name.name, ty], ...locals];
            } else if (s.k === "loop") {
              this.varTypes.set(s.name.start, TInt);
              walk(s.body, [[s.name.name, TInt], ...locals]);
            } else if (s.k === "store") {
              this.want(TInt, this.elab(locals, s.index), s.index);
              this.want(TInt, this.elab(locals, s.value), s.value);
            } else {
              this.want(TBool, this.elab(locals, s.condition), s.condition);
              returns.push({ value: s.value, ty: this.elab(locals, s.value) });
            }
          }
          return locals;
        };
        const final = this.elab(walk(e.statements, env), e.result);
        for (const r of returns) this.want(final, r.ty, r.value);
        return final;
      }
      case "let": {
        const ta = this.elab(env, e.a);
        this.varTypes.set(e.x.start, ta);
        return this.elab([[e.x.name, ta], ...env], e.b, expect);
      }
      case "fold":
      case "foldl": {
        const tl = this.elab(env, e.l);
        if (tl.t !== "list") this.fail(e.l.pos, e.l, `${e.k} needs a list, but this is a ${showTy(tl)}`);
        const ti = this.elab(env, e.init, expect);
        this.varTypes.set(e.x.start, tl.elem);
        this.varTypes.set(e.acc.start, ti);
        this.want(ti, this.elab([[e.x.name, tl.elem], [e.acc.name, ti], ...env], e.body, ti), e.body);
        return ti;
      }
      case "call": return this.elabCall(env, e, expect);
    }
  }

  /**
   * match e with Toggle => a | Rect(w, h) => b | ok(x) => c | _ => d: every case of the
   * type gets its branch, the one written for it or the [_] one (the compiler's match_plan).
   */
  elabMatchCases(env: Env, e: Expr & { k: "matchCases" }, expect?: Ty): Ty {
    const tx = this.elab(env, e.e);
    const p = e.e.pos;
    let what: string;
    let names: string[];
    /** the names a case binds, with their types */
    let tysOf: (x: string) => Ty[];
    if (tx.t === "enum" && this.enums.has(tx.name)) {
      what = `enum ${tx.name}`;
      names = this.enums.get(tx.name)!;
      tysOf = () => [];
    } else if (tx.t === "enum" && this.unionOf(tx.name)) {
      const u = this.unionOf(tx.name)!;
      what = `enum ${tx.name}`;
      names = u.cases.map((c) => c.name.name);
      tysOf = (x) => u.cases.find((c) => c.name.name === x)!.fields.map((f) => f.ty);
    } else if (tx.t === "result") {
      what = "result";
      names = ["ok", "err"];
      tysOf = (x) => [x === "ok" ? tx.ok : tx.err];
    } else if (tx.t === "opt") {
      what = "option";
      names = ["none", "some"];
      tysOf = (x) => (x === "some" ? [tx.elem] : []);
    } else this.fail(p, e.e, `match by cases needs an enum, an option or a result, but this is a ${showTy(tx)}`);
    // every case once, nothing after _, and _ only for cases not written
    const seen = new Set<string>();
    e.cases.forEach((c, i) => {
      const x = c.name.name;
      const q = c.name;
      if (x === "_") {
        if (c.vars.length) this.fail(q.start, q, "_ takes no values");
        const rest = e.cases[i + 1];
        if (rest) this.fail(rest.name.start, rest.name, "this case is never reached: _ before it matches everything");
        if (names.every((n) => seen.has(n))) this.fail(q.start, q, `_ is never reached: every case of ${what} is matched before it`);
        return;
      }
      if (!names.includes(x)) this.fail(q.start, q, `${x} is not a case of ${what} (its cases: ${names.join(", ")})`);
      if (seen.has(x)) this.fail(q.start, q, `${x} is matched twice`);
      seen.add(x);
    });
    const wild = e.cases.find((c) => c.name.name === "_");
    const missing = names.filter((n) => !seen.has(n));
    if (missing.length && !wild)
      this.fail(p, e.e, `this match on ${what} misses ${missing.join(", ")}: match every case (or say what the rest do with _ => ...)`);
    // the branches: each case's, with its names bound to its values
    const branches: { body: Expr; binds: Env }[] = [];
    for (const x of names) {
      const c = e.cases.find((k) => k.name.name === x);
      const tys = tysOf(x);
      if (!c) continue;
      if (c.vars.length !== tys.length)
        this.fail(c.name.start, c.name,
          `${x} has ${tys.length} ${plural(tys.length, "value", "values")}, but ${c.vars.length} ${plural(c.vars.length, "name is", "names are")} given`);
      const binds: Env = [];
      c.vars.forEach((v, j) => {
        if (v.name === "_") return;
        binds.push([v.name, tys[j]]);
        this.varTypes.set(v.start, tys[j]);
      });
      branches.push({ body: c.body, binds });
    }
    if (wild && missing.length) branches.push({ body: wild.body, binds: [] });
    // the branches have one type (a literal branch beside an html one is html)
    const inferOnly = (x: Expr) => (x.k === "nil" || x.k === "none" || x.k === "ok" || x.k === "err") && !x.ty;
    let known = expect;
    if (!known) {
      const firstConcrete = branches.find((b) => !inferOnly(b.body));
      if (firstConcrete) known = this.elab([...firstConcrete.binds, ...env], firstConcrete.body);
    }
    const typed = branches.map((b) => ({ body: b.body, ty: this.elab([...b.binds, ...env], b.body, known) }));
    const t = typed.reduce((acc: Ty, b) => (fits(b.body, b.ty, acc) ? acc : b.ty), typed[0].ty);
    for (const b of typed)
      if (!fits(b.body, b.ty, t))
        this.fail(b.body.pos, b.body, `the cases of a match must have one type, but this one is a ${showTy(b.ty)} and another a ${showTy(t)}`);
    return t;
  }

  elabCall(env: Env, e: Expr & { k: "call" }, expect?: Ty): Ty {
    const f = e.f.name;
    const args = e.args;
    const arity = (n: number) => {
      if (args.length !== n)
        this.fail(e.pos, e, `${f} takes ${n} argument${n === 1 ? "" : "s"} but ${args.length} were given`);
    };
    const arg = (i: number, t: Ty) => {
      const a = args[i];
      const ta = this.elab(env, a, t);
      if (!this.fits(a, ta, t)) this.fail(a.pos, a, `${f} expects a ${showTy(t)} here but this is a ${showTy(ta)}${this.hint(t, ta)}`);
    };
    const uc = this.unionCase(f);
    if (uc) {
      // Rect(2, 3): a case with its values
      if (args.length !== uc.fields.length)
        this.fail(e.pos, e,
          `${f} has ${uc.fields.length} ${plural(uc.fields.length, "value", "values")} (${uc.fields.map((x) => x.name.name).join(", ")}) but ${args.length} ${plural(args.length, "was", "were")} given`);
      uc.fields.forEach((x, j) => arg(j, x.ty));
      return { t: "enum", name: uc.union.name.name };
    }
    const nom = this.nominalOf(f);
    if (nom) {
      // UserId(5), Title(t): a value of the base type, as the newtype
      arity(1);
      arg(0, nom.base);
      return { t: "enum", name: f };
    }
    switch (f) {
      case "show": arity(1); arg(0, TInt); return TStr;
      case "escape": arity(1); arg(0, TStr); return TStr;
      case "sha256": arity(1); arg(0, TStr); return TStr;
      case "hmac_sha256": case "password_hash": arity(2); arg(0, TStr); arg(1, TStr); return TStr;
      case "len": {
        arity(1);
        const ta = this.elab(env, args[0]);
        if (ta.t === "str" || ta.t === "list") return TInt;
        this.fail(args[0].pos, args[0], `expected str or list<T> here but this has type ${showTy(ta)}`);
      }
      case "join": {
        arity(1);
        // a list of html joins into html
        const tl = this.elab(env, args[0]);
        if (tl.t === "list" && tl.elem.t === "html") return { t: "html" };
        arg(0, { t: "list", elem: TStr });
        return TStr;
      }
      case "text": arity(1); arg(0, TStr); return { t: "html" };
      case "raw": arity(1); arg(0, TStr); return { t: "html" };
      case "int": arity(1); arg(0, TStr); return { t: "opt", elem: TInt };
      case "some": arity(1); return { t: "opt", elem: this.elab(env, args[0], expect?.t === "opt" ? expect.elem : undefined) };
      case "ok":
        if (!this.fns.has("ok")) {
          arity(1);
          if (expect?.t === "result") {
            const ta = this.elab(env, args[0], expect.ok);
            this.want(expect.ok, ta, args[0]);
            return expect;
          }
          this.fail(e.pos, e, "cannot infer the error type of ok(...) here; write ok<E>(...)");
        }
        break;
      case "err":
        if (!this.fns.has("err")) {
          arity(1);
          if (expect?.t === "result") {
            const ta = this.elab(env, args[0], expect.err);
            this.want(expect.err, ta, args[0]);
            return expect;
          }
          this.fail(e.pos, e, "cannot infer the ok type of err(...) here; write err<T>(...)");
        }
        break;
      case "chars": arity(1); arg(0, TStr); return { t: "list", elem: TStr };
      case "lower": arity(1); arg(0, TStr); return TStr;
      case "upper": arity(1); arg(0, TStr); return TStr;
      case "length": arity(1); arg(0, TStr); return TInt;
      case "safe_div": case "safe_mod": arity(2); arg(0, TInt); arg(1, TInt); return { t: "opt", elem: TInt };
      case "starts_with": arity(2); arg(0, TStr); arg(1, TStr); return TBool;
      case "slice": arity(3); arg(0, TStr); arg(1, TInt); arg(2, TInt); return TStr;
      case "slice_chars": arity(3); arg(0, TStr); arg(1, TInt); arg(2, TInt); return TStr;
      case "byte": arity(2); arg(0, TStr); arg(1, TInt); return TInt;
      case "bounded_iter": {
        arity(5);
        const [limit, seed, acc, done, next] = args;
        if (limit.k !== "int" || limit.n < 1 || limit.n > 64)
          this.fail(limit.pos, limit, "bounded_iter needs a literal limit between 1 and 64");
        if (acc.k !== "var") this.fail(acc.pos, acc, "expected an accumulator name");
        const t = this.elab(env, seed);
        this.varTypes.set(acc.start, t);
        const inner: Env = [[acc.name, t], ...env];
        this.want(TBool, this.elab(inner, done), done);
        this.want(t, this.elab(inner, next), next);
        return t;
      }
      case "u8_at": {
        arity(2);
        const table = args[0];
        if (table.k === "list") {
          let outOfRange = false;
          for (const v of table.es) {
            if (v.k !== "int")
              this.fail(v.pos, v, "a u8_at table needs literal integers from 0 to 255");
            else if (v.n < 0 || v.n > 255)
              outOfRange = true;
          }
          if (outOfRange)
            this.fail(table.pos, table, "a u8_at table entry is outside 0 to 255");
        } else if (table.k !== "nil" || !table.ty || table.ty.t !== "int") {
          this.fail(table.pos, table, "u8_at expects a literal byte array and an integer index");
        }
        arg(1, TInt);
        return TInt;
      }
      case "from_byte": arity(1); arg(0, TInt); return TStr;
      case "find":
        if (args.length !== 2 && args.length !== 3)
          this.fail(e.pos, e, `find takes 2 or 3 arguments but ${args.length} were given`);
        arg(0, TStr); arg(1, TStr);
        if (args.length === 3) arg(2, TInt);
        return TInt;
      case "split": arity(2); arg(0, TStr); arg(1, TStr); return { t: "list", elem: TStr };
      case "repeat": arity(2); arg(0, TStr); arg(1, TInt); return TStr;
      case "rev": {
        arity(1);
        const tl = this.elab(env, args[0]);
        if (tl.t !== "list") this.fail(e.pos, e, `rev takes a list, but this is a ${showTy(tl)}`);
        return tl;
      }
      case "checked_add":
      case "checked_sub":
      case "checked_mul":
        arity(2); arg(0, TInt); arg(1, TInt); return { t: "opt", elem: TInt };
      case "checked_neg":
        arity(1); arg(0, TInt); return { t: "opt", elem: TInt };
      case "collect": this.fail(e.pos, e, "collect(...) can only be the last argument of a rule head");
      case "enumerate": {
        arity(1);
        const tl = this.elab(env, args[0]);
        if (tl.t !== "list") this.fail(e.pos, e, `enumerate takes a list, but this is a ${showTy(tl)}`);
        return { t: "list", elem: { t: "pair", a: TInt, b: tl.elem } };
      }
    }
    this.privateName(e.pos, e.f);
    if (this.rels.has(f))
      this.fail(e.pos, e, `${f} is a relation; relations can only appear as literals in a rule body`);
    const fn = this.fns.get(f);
    if (!fn)
      this.fail(e.pos, e.f,
        `unknown function ${f}: no fn, builtin or declared relation has this name (a relation must be declared, e.g. view ${f}(rid: int, x: str), and is used only as a literal in a rule body, never inside an expression)`);
    if (this.calling.includes(f)) this.fail(e.pos, e, `function ${f} calls itself; functions cannot recurse`);
    arity(fn.params.length);
    if (fn.tparams && fn.tparams.length > 0) {
      const actuals = args.map((a) => this.elab(env, a));
      const subst = new Map<string, Ty>();
      const unify = (pat: Ty, act: Ty): boolean => {
        if (pat.t === "var") {
          const prev = subst.get(pat.name);
          if (prev) return tyEq(prev, act);
          subst.set(pat.name, act);
          return true;
        }
        if (pat.t === "list" && act.t === "list") return unify(pat.elem, act.elem);
        if (pat.t === "opt" && act.t === "opt") return unify(pat.elem, act.elem);
        if (pat.t === "pair" && act.t === "pair") return unify(pat.a, act.a) && unify(pat.b, act.b);
        if (pat.t === "result" && act.t === "result") return unify(pat.ok, act.ok) && unify(pat.err, act.err);
        if (pat.t === "rec" && act.t === "rec" && pat.fs.length === act.fs.length)
          return pat.fs.every(([k, t], j) => k === act.fs[j][0] && unify(t, act.fs[j][1]));
        if (tyEq(pat, act)) return true;
        if (act.t === "enum") {
          const n = this.nominalOf(act.name);
          if (n?.pred && tyEq(n.base, pat)) return true;
        }
        return false;
      };
      const subTy = (t: Ty): Ty => {
        switch (t.t) {
          case "var": return subst.get(t.name) ?? t;
          case "list": return { t: "list", elem: subTy(t.elem) };
          case "opt": return { t: "opt", elem: subTy(t.elem) };
          case "pair": return { t: "pair", a: subTy(t.a), b: subTy(t.b) };
          case "result": return { t: "result", ok: subTy(t.ok), err: subTy(t.err) };
          case "rec": return { t: "rec", fs: t.fs.map(([k, x]): [string, Ty] => [k, subTy(x)]) };
          default: return t;
        }
      };
      const subEx = (ex: Expr): Expr => {
        switch (ex.k) {
          case "nil": case "none": return ex.ty ? { ...ex, ty: subTy(ex.ty) } : ex;
          case "ok": case "err": return ex.ty ? { ...ex, ty: subTy(ex.ty), a: subEx(ex.a) } : { ...ex, a: subEx(ex.a) };
          case "call": return { ...ex, args: ex.args.map(subEx) };
          case "bin": return { ...ex, a: subEx(ex.a), b: subEx(ex.b) };
          case "un": case "proj": case "field": return { ...ex, a: subEx(ex.a) };
          case "tuple": case "list": return { ...ex, es: ex.es.map(subEx) };
          case "if": return { ...ex, c: subEx(ex.c), a: subEx(ex.a), b: subEx(ex.b) };
          case "let": return { ...ex, a: subEx(ex.a), b: subEx(ex.b) };
          case "fold": case "foldl": return { ...ex, l: subEx(ex.l), init: subEx(ex.init), body: subEx(ex.body) };
          case "record": return { ...ex, fs: ex.fs.map((fld) => ({ ...fld, e: subEx(fld.e) })) };
          case "with": return { ...ex, a: subEx(ex.a), fs: ex.fs.map((fld) => ({ ...fld, e: subEx(fld.e) })) };
          case "match": return { ...ex, e: subEx(ex.e), none: subEx(ex.none), some: subEx(ex.some) };
          case "matchCases": return { ...ex, e: subEx(ex.e), cases: ex.cases.map((c) => ({ ...c, body: subEx(c.body) })) };
          default: return ex;
        }
      };
      fn.params.forEach((p, i) => {
        if (!unify(p.ty, actuals[i]))
          this.fail(e.pos, args[i], `${f} expects ${showTy(subTy(p.ty))} here, but got ${showTy(actuals[i])}`);
      });
      for (const tp of fn.tparams)
        if (!subst.has(tp.name)) this.fail(e.pos, e, `cannot infer type parameter ${tp.name} in call to ${f}`);
      const instParams: Param[] = fn.params.map((p) => ({ name: p.name, ty: subTy(p.ty) }));
      const instBody = subEx(fn.body);
      this.calling.push(f);
      try {
        return this.elab(paramEnv(instParams), instBody);
      } finally {
        this.calling.pop();
      }
    }
    fn.params.forEach((p, i) => arg(i, p.ty));
    if (fn.fixed) return fn.ret ?? TUnit;
    this.calling.push(f);
    try {
      return this.elab(paramEnv(fn.params), fn.body);
    } finally {
      this.calling.pop();
    }
  }

  /** constant_value, minus evaluating it: the compiler only fails there on a type error. */
  constant(e: Expr, t: Ty): void {
    const t2 = this.elab([], e);
    if (!fits(e, t2, t)) this.fail(e.pos, e, `expected ${showTy(t)} here but this has type ${showTy(t2)}`);
  }

  /** What a module instance does not export, only the module itself names. */
  privateName(pos: number, name: Name): void {
    if (this.privateNames.has(name.name))
      this.fail(pos, name, `${name.name} is private to its module (it exports only what it lists in export ...)`);
  }

  // ---------- rule bodies ----------

  unknownRelation(pos: number, span: Span, name: string): never {
    const d = PLATFORM_DECLS[name];
    if (d) this.fail(pos, span, `unknown relation ${name}: the platform's relations are used only when the program declares them; add\n  ${d}`);
    this.fail(pos, span, `unknown relation ${name}: declare it first, e.g. view ${name}(rid: int, x: str)`);
  }

  relInfo(name: Name, pos: number): RelInfo {
    this.privateName(pos, name);
    const ri = this.rels.get(name.name);
    if (ri) return ri;
    if (this.fns.has(name.name))
      this.fail(pos, name,
        `${name.name} is a fn, not a relation: use it as a condition, ${name.name}(x), or negate it with !${name.name}(x) (not is only for relations)`);
    this.unknownRelation(pos, name, name.name);
  }

  elabBody(lits: BodyLit[], env0: Env = []): { env: Env; bodyRels: [string, boolean][]; binds: boolean } {
    let env: Env = env0;
    const bodyRels: [string, boolean][] = [];
    let binds = false;
    const atomArgs = (rel: Name, args: Expr[], p: number, negated: boolean, span: { start: number; end: number }) => {
      const ri = this.relInfo(rel, p);
      const nc = ri.cols.length;
      if (nc !== args.length)
        this.fail(p, span,
          `${rel.name} has ${nc} column${nc === 1 ? "" : "s"} but ${args.length} argument${args.length === 1 ? " was" : "s were"} given`);
      const env0 = env;
      ri.cols.forEach(({ name: cn, ty: t }, i) => {
        const a = args[i];
        switch (a.k) {
          case "wild": return;
          case "var": {
            if (this.enumOf(a.name) || this.unionCase(a.name)) {
              this.constant(a, t);
              return;
            }
            const t2 = lookup(env, a.name);
            if (t2) {
              if (!tyEq(t2, t))
                this.fail(a.pos, a, `${a.name} is a ${showTy(t2)}, but column ${cn.name} of ${rel.name} is a ${showTy(t)}`);
            } else {
              this.notACase(a.pos, a, a.name);
              if (negated)
                this.fail(a.pos, a,
                  `${a.name} must be bound by an earlier literal before it is used under 'not' (use _ for "any value")`);
              env = [[a.name, t], ...env];
            }
            this.varTypes.set(a.start, t);
            return;
          }
          case "int": case "str": case "bool": case "unit":
            this.constant(a, t);
            return;
          default: {
            if (a.k === "un" && a.op === "-" && a.a.k === "int") {
              this.constant(a, t);
              return;
            }
            // A case with values as a pattern (win(w, Project(p))): only facts with
            // that case; its values bound, or compared when bound already or constant
            const uc = a.k === "call" && t.t === "enum" ? this.unionCase(a.f.name) : undefined;
            if (a.k === "call" && uc && t.t === "enum" && uc.union.name.name === t.name && uc.fields.length > 0 &&
                a.args.some((x) => x.k === "wild" || (x.k === "var" && !this.enumOf(x.name) && !this.unionCase(x.name) && !lookup(env, x.name)))) {
              const k = a.f.name, nf = uc.fields.length, ns = a.args.length;
              if (nf !== ns)
                this.fail(a.pos, a, `${k} has ${nf} value${nf === 1 ? "" : "s"} but ${ns} ${ns === 1 ? "is" : "are"} given`);
              if (negated)
                this.fail(a.pos, a,
                  `under 'not', a case gives every value, each bound already (not ${rel.name}(..., ${k}(x), ...) with x bound): to say no fact has the case at all, use a view`);
              a.args.forEach((x, j) => {
                const ft = uc.fields[j].ty;
                if (x.k === "wild") return;
                if (x.k === "var" && !this.enumOf(x.name) && !this.unionCase(x.name)) {
                  const bound = lookup(env, x.name);
                  if (bound) {
                    if (!tyEq(bound, ft)) this.fail(x.pos, x, `${x.name} is a ${showTy(bound)} but is compared with a ${showTy(ft)}`);
                    this.varTypes.set(x.start, bound);
                  } else {
                    this.notACase(x.pos, x, x.name);
                    env = [[x.name, ft], ...env];
                    this.varTypes.set(x.start, ft);
                  }
                  return;
                }
                const tx = this.elab(env, x);
                if (!fits(x, tx, ft)) this.fail(x.pos, x, `expected ${showTy(ft)} here but this has type ${showTy(tx)}`);
              });
              binds = true;
              return;
            }
            // An expression argument: computed first, then joined on.
            const ta = this.elab(env0, a);
            if (!fits(a, ta, t))
              this.fail(a.pos, a, `column ${cn.name} of ${rel.name} is a ${showTy(t)}, but this is a ${showTy(ta)}${this.hint(t, ta)}`);
            binds = true;
          }
        }
      });
      bodyRels.push([rel.name, negated]);
    };
    for (const l of lits) {
      if (l.l === "notall") {
        // not of a group: each alternative checked in the bindings so far; what it binds is its own
        for (const alt of l.alts) for (const [x] of this.elabBody(alt, env).bodyRels) bodyRels.push([x, true]);
        continue;
      }
      if (l.l === "not") {
        atomArgs(l.rel, l.args, l.pos, true, l);
      } else if (l.l === "bind") {
        const t = this.elab(env, l.e);
        const t2 = lookup(env, l.x.name);
        if (t2) {
          if (!tyEq(t, t2)) this.fail(l.pos, l, `${l.x.name} is a ${showTy(t2)} but is compared with a ${showTy(t)}`);
          this.varTypes.set(l.x.start, t2);
        } else {
          this.notACase(l.pos, l.x, l.x.name);
          binds = true;
          env = [[l.x.name, t], ...env];
          this.varTypes.set(l.x.start, t);
        }
      } else if (l.l === "some" || l.l === "ok" || l.l === "err") {
        // some(pat) = e / ok(pat) = e / err(pat) = e
        const t = this.elab(env, l.e);
        let elem: Ty;
        if (l.l === "some") {
          if (t.t !== "opt") this.fail(l.pos, l, `some(x) = e needs an option, but this is a ${showTy(t)}`);
          elem = t.elem;
        } else if (l.l === "ok") {
          if (t.t !== "result") this.fail(l.pos, l, `ok(x) = e needs a result, but this is a ${showTy(t)}`);
          elem = t.ok;
        } else {
          if (t.t !== "result") this.fail(l.pos, l, `err(e) = expr needs a result, but this is a ${showTy(t)}`);
          elem = t.err;
        }
        const bindPat = (xs: Name[], te: Ty) => {
          const freshName = (x: Name) => {
            if (x.name === "_") return;
            this.notACase(l.pos, x, x.name);
            if (lookup(env, x.name)) this.fail(l.pos, x, `${x.name} is already bound; ${l.l}(...) = e names a new variable`);
          };
          if (xs.length === 1) {
            freshName(xs[0]);
            if (xs[0].name !== "_") {
              env = [[xs[0].name, te], ...env];
              this.varTypes.set(xs[0].start, te);
            }
          } else {
            xs.forEach(freshName);
            const parts = (ty: Ty, n: number): Ty[] => {
              if (n === 1) return [ty];
              if (ty.t === "pair") return [ty.a, ...parts(ty.b, n - 1)];
              if (ty.t === "rec" && ty.fs.length >= 2) {
                const [, a] = ty.fs[0];
                const rest = ty.fs.slice(1);
                return [a, ...parts(rest.length === 1 ? rest[0][1] : { t: "rec", fs: rest }, n - 1)];
              }
              this.fail(l.pos, l, `${xs.map((x) => x.name).join(", ")} has ${xs.length} parts, but the value is ${showTy(te)}`);
            };
            const ts = parts(te, xs.length);
            xs.forEach((x, i) => {
              if (x.name !== "_") {
                env = [[x.name, ts[i]], ...env];
                this.varTypes.set(x.start, ts[i]);
              }
            });
          }
        };
        binds = true;
        bindPat(l.xs, elem);
      } else if (l.l === "in") {
        // x in e: one solution per element of a list; (k, x) in e names the parts of each element
        const t = this.elab(env, l.e);
        const freshName = (x: Name) => {
          if (x.name === "_") return;
          this.notACase(l.pos, x, x.name);
          if (lookup(env, x.name)) this.fail(l.pos, x, `${x.name} is already bound; x in e names a new variable`);
        };
        if (t.t !== "list") this.fail(l.pos, l, `x in e needs a list, but this is a ${showTy(t)}`);
        binds = true;
        if (l.xs.length === 1) {
          freshName(l.xs[0]);
          if (l.xs[0].name !== "_") {
            env = [[l.xs[0].name, t.elem], ...env];
            this.varTypes.set(l.xs[0].start, t.elem);
          }
        } else {
          l.xs.forEach(freshName);
          // the parts of a tuple (or record), which nest to the right
          const parts = (te: Ty, n: number): Ty[] => {
            if (n === 1) return [te];
            if (te.t === "pair") return [te.a, ...parts(te.b, n - 1)];
            if (te.t === "rec" && te.fs.length >= 2) {
              const [, a] = te.fs[0];
              const rest = te.fs.slice(1);
              return [a, ...parts(rest.length === 1 ? rest[0][1] : { t: "rec", fs: rest }, n - 1)];
            }
            this.fail(l.pos, l, `${l.xs.map((x) => x.name).join(", ")} has ${l.xs.length} parts, but the elements are ${showTy(t.elem)}`);
          };
          const ts = parts(t.elem, l.xs.length);
          l.xs.forEach((x, i) => {
            if (x.name !== "_") {
              env = [[x.name, ts[i]], ...env];
              this.varTypes.set(x.start, ts[i]);
            }
          });
        }
      } else if (l.e.k === "call" && this.rels.has(l.e.f.name)) {
        atomArgs(l.e.f, l.e.args, l.e.pos, false, l.e);
      } else {
        const t = this.elab(env, l.e);
        if (!tyEq(t, TBool)) this.fail(l.e.pos, l.e, `a condition must be a bool, but this is a ${showTy(t)}`);
      }
    }
    return { env, bodyRels, binds };
  }

  elabRule(next: boolean, h: Head, lits: Literal[], span: { start: number; end: number }, onlyCols?: number[]): RuleInfo {
    const ri = this.relInfo(h.name, h.pos);
    const role = ri.role;
    const n = h.name.name;
    if (!((!next && (role === "view" || role === "output")) || (next && role === "state"))) {
      if (!next && role === "state") this.fail(h.pos, h.name, `${n} is state; rules that change it start with 'next'`);
      if (role === "input") this.fail(h.pos, h.name, `${n} is an input; only the platform provides its facts`);
      this.fail(h.pos, h.name, `'next' rules can only write state, and ${n} is not state`);
    }
    // a body with || is one rule per alternative (formulas.ts): each is checked
    const isRel = (f: string) => this.isFact(f);
    const alts = alternatives(lits, isRel, (p, sp, m) => this.fail(p, sp, m));
    checkOneSided(alts, h.agg ? [...h.args, h.agg] : h.args, isRel, (x) => this.isCase(x), (p, sp, m) => this.fail(p, sp, m));
    this.left = MAX_RULE_NODES * alts.length;
    const bodies = alts.map((alt) => this.elabBody(alt));
    const bodyRels = bodies.flatMap((b) => b.bodyRels);
    const binds = bodies.some((b) => b.binds);
    const copies = h.args.every((a) => a.k === "var" || a.k === "int" || a.k === "str" || a.k === "bool" || a.k === "unit");
    const agg = !!h.aggCall;
    for (const { env } of bodies) this.checkHead(h, ri, env, onlyCols);
    return { head: n, pos: h.pos, span: h.name, bodyRels, agg, generative: !copies || binds || agg, nodes: MAX_RULE_NODES * alts.length - this.left };
  }

  checkHead(h: Head, ri: RelInfo, env: Env, onlyCols?: number[]): void {
    const n = h.name.name;
    const ncols = ri.cols.length;
    const args = (cols: RelInfo["cols"]) =>
      cols.forEach(({ name: cn, ty: t }, i) => {
        // [delete R(k, _)]: only its key columns are written
        if (onlyCols && !onlyCols.includes(i)) return;
        const a = h.args[i];
        const ta = this.elab(env, a, t);
        if (!this.fits(a, ta, t)) this.fail(a.pos, a, `column ${cn.name} of ${n} is a ${showTy(t)}, but this is a ${showTy(ta)}${this.hint(t, ta)}`);
      });
    if (!h.aggCall) {
      if (h.args.length !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length}`);
      args(ri.cols);
    } else if (h.aggKind !== "collect" && h.aggKind !== "collect0") {
      // count(), count0(), sum(e), sum0(e), min(e), max(e): an int, over every solution of the body
      const what = h.aggKind!;
      if (h.args.length + 1 !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length + 1}`);
      const last = ri.cols[ncols - 1];
      if (last.ty.t !== "int")
        this.fail(h.aggCall.pos, h.aggCall, `${what}(...) gives an int, but column ${last.name.name} of ${n} is a ${showTy(last.ty)}`);
      if (h.agg) {
        const ta = this.elab(env, h.agg);
        if (ta.t !== "int") this.fail(h.agg.pos, h.agg, `${what}(...) adds up or compares ints, but this is a ${showTy(ta)}`);
      }
      args(ri.cols.slice(0, ncols - 1));
    } else if (h.agg) {
      if (h.args.length + 1 !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length + 1}`);
      const last = ri.cols[ncols - 1];
      const ta = this.elab(env, h.agg);
      if (!this.fitsTy({ t: "list", elem: ta }, last.ty))
        this.fail(h.agg.pos, h.agg,
          `collect gives a list<${showTy(ta)}>, but column ${last.name.name} of ${n} is a ${showTy(last.ty)}`);
      args(ri.cols.slice(0, ncols - 1));
    }
  }

  // ---------- strata ----------

  /** Rejects recursion through negation, aggregation or computed values. */
  stratify(rules: RuleInfo[]): void {
    const defined = [...new Set(rules.map((r) => r.head))].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
    const idx = new Map(defined.map((x, i) => [x, i]));
    const edges: { a: number; b: number; why?: string; rule: RuleInfo }[] = [];
    for (const r of rules) {
      const h = idx.get(r.head)!;
      for (const [x, neg] of r.bodyRels) {
        const xi = idx.get(x);
        if (xi === undefined) continue;
        const why = neg ? "negation" : r.agg ? "aggregation" : r.generative ? "a computed value" : undefined;
        edges.push({ a: xi, b: h, why, rule: r });
      }
    }
    const comp = scc(defined.length, edges);
    // The compiler reports the last offending edge first (it walks a list built by consing).
    const reported = new Set<RuleInfo>();
    for (const e of [...edges].reverse()) {
      if (!e.why || comp[e.a] !== comp[e.b] || reported.has(e.rule)) continue;
      reported.add(e.rule);
      const members = defined.filter((_, i) => comp[i] === comp[e.b]);
      this.attempt(() =>
        this.fail(e.rule.pos, e.rule.span,
          `${defined[e.b]} depends on itself through ${e.why} (cycle: ${members.join(", ")}); that has no well-defined meaning`));
    }
  }

  // ---------- properties ----------

  mentionsRel(e: Expr): boolean {
    return mentions(e, (f) => this.rels.has(f));
  }

  elabProp(d: Decl & { d: "prop" }, checkedInput = false): void {
    const ri = this.relInfo(d.rel, d.pos);
    const r = d.rel.name;
    if (checkedInput) {
      if (ri.role !== "input" || ri.decl.via?.kind === "shared") this.fail(d.pos, d.rel, `checked conditions require an input relation; ${r} is not one`);
      if (d.next) this.fail(d.pos, d.rel, "checked input conditions describe this tick, not next state");
      const vars = d.args.flatMap(a => a.k === "var" ? [a.name] : []);
      if (new Set(vars).size !== vars.length) this.fail(d.pos, d.rel, "a checked input condition names a column twice; compare its values after =>");
      if (d.args.length < ri.cols.length && d.args.every(a => a.k === "var" && ri.cols.some(c => c.name.name === a.name)))
        d = {...d, args: ri.cols.map(c => d.args.find(a => a.k === "var" && a.name === c.name.name) ?? {k: "wild", pos: d.pos, start: d.start, end: d.start})};
      if (this.mentionsRel(d.rhs)) this.fail(d.pos, d.rhs, "a checked input condition only constrains its own columns");
    }
    if (!checkedInput && ri.role === "input" && ri.decl.via?.kind !== "shared" && !ri.decl.port?.incoming && !ri.decl.stored)
      this.fail(d.pos, d.rel,
        `${r} is an input: the platform produces it, and what is known about it is what the platform proves (ol check lists it); a program cannot add assumptions`);
    if (d.args.length !== ri.cols.length)
      this.fail(d.pos, d.rel, `${r} has ${ri.cols.length} columns but the property names ${d.args.length}`);
    const names = d.args.map((a, i) => {
      if (a.k === "var" && !this.enumOf(a.name)) return a.name;
      if (a.k === "wild") return `%w${i}`;
      if (a.k === "int" || a.k === "str" || a.k === "bool" || a.k === "unit" ||
          (a.k === "var" && this.enumOf(a.name)) || (a.k === "un" && a.op === "-" && a.a.k === "int")) {
        this.constant(a, ri.cols[i].ty);
        return `%c${i}`;
      }
      this.fail(a.pos, a, `name the columns of ${r} with variables, constants or _; conditions go after =>`);
    });
    names.forEach((x, i) => {
      if (names.slice(0, i).includes(x))
        this.fail(d.pos, d.args[i], `${x} names two columns; use a condition (x == y) to say they are equal`);
    });
    const env: Env = names.map((x, i) => [x, ri.cols[i].ty]);
    d.args.forEach((a, i) => this.varTypes.set(a.start, ri.cols[i].ty));
    const toPf = (e: Expr): void => {
      if (e.k === "bin" && (e.op === "&&" || e.op === "||") && this.mentionsRel(e)) {
        toPf(e.a);
        toPf(e.b);
      } else if (e.k === "call" && this.rels.has(e.f.name)) {
        const ri2 = this.relInfo(e.f, e.pos);
        if (e.args.length !== ri2.cols.length)
          this.fail(e.pos, e, `${e.f.name} has ${ri2.cols.length} columns but ${e.args.length} are given`);
        ri2.cols.forEach(({ name: cn, ty: t }, i) => {
          const a = e.args[i];
          if (a.k === "wild") return;
          if ((a.k === "var" && this.enumOf(a.name)) || (a.k === "un" && a.op === "-" && a.a.k === "int")) {
            this.constant(a, t);
          } else if (a.k === "var") {
            const t2 = lookup(env, a.name);
            if (!t2) this.fail(a.pos, a, `${a.name} is not a column of ${r} here; use _ for any value`);
            if (!tyEq(t2, t))
              this.fail(a.pos, a, `${a.name} is a ${showTy(t2)}, but column ${cn.name} of ${e.f.name} is a ${showTy(t)}`);
            this.varTypes.set(a.start, t2);
          } else if (a.k === "int" || a.k === "str" || a.k === "bool" || a.k === "unit") {
            this.constant(a, t);
          } else {
            this.fail(a.pos, a, "the arguments of a required fact are columns of the property, constants or _");
          }
        });
      } else if (this.mentionsRel(e)) {
        this.fail(e.pos, e, "facts in a property can only be combined with && and || (not negated or computed with)");
      } else {
        this.left = MAX_PROPERTY_NODES;
        const rule = this.tooMuch;
        this.tooMuch = () => this.fail(e.pos, e, `with every fn and let written out, this property comes to more than ${MAX_PROPERTY_NODES} expression nodes: say it of a view's column instead`);
        let t: Ty;
        try {
          t = this.elab(env, e);
        } finally {
          this.tooMuch = rule;
          this.left = MAX_RULE_NODES;
        }
        if (!tyEq(t, TBool)) this.fail(e.pos, e, `a property's condition must be a bool, but this is a ${showTy(t)}`);
      }
    };
    // The compiler builds the property before checking this, so its errors come first.
    toPf(d.rhs);
    if (d.next && ri.role !== "state")
      this.fail(d.pos, d.rel, `always next is about the next state; ${r} is not state`);
    if (ri.role === "state" && !d.next && this.mentionsRel(d.rhs))
      this.fail(d.pos, d.rel,
        "a property of state can only constrain its own columns: state carries over to the next tick, the other facts of this tick do not");
  }

  /** [eventually R(xs), conds => goals by deadline [on EVENT].]: the compiler's checks before the proof */
  elabEventually(d: Decl & { d: "eventually" }): void {
    const ri = this.relInfo(d.rel, d.pos);
    if (ri.role !== "state") this.fail(d.pos, d.rel, `eventually starts from a fact of the state; ${d.rel.name} is not state`);
    if (d.args.length !== ri.cols.length) this.fail(d.pos, d.rel, `${d.rel.name} has ${ri.cols.length} columns`);
    const env: Env = [];
    // a case is a constant the column is compared with
    const names = (a: Expr): a is Expr & { k: "var" } => a.k === "var" && !this.isCase(a.name);
    d.args.forEach((a, i) => {
      if (names(a) && !lookup(env, a.name)) {
        env.unshift([a.name, ri.cols[i].ty]);
        this.varTypes.set(a.start, ri.cols[i].ty);
      }
    });
    d.args.forEach((a, i) => {
      if (names(a) || a.k === "wild") return;
      const t = this.elab(env, a);
      if (!tyEq(t, ri.cols[i].ty)) this.fail(a.pos, a, `expected ${showTy(ri.cols[i].ty)} here but this has type ${showTy(t)}`);
    });
    for (const c of d.conds) {
      const t = this.elab(env, c);
      if (!tyEq(t, TBool)) this.fail(c.pos, c, `a condition must be a bool, but this is a ${showTy(t)}`);
    }
    const dt = this.elab(env, d.deadline);
    if (!tyEq(dt, TInt)) this.fail(d.deadline.pos, d.deadline, `the deadline is a time in ms (an int), not a ${showTy(dt)}`);
    for (const g of d.goals) {
      const gi = this.relInfo(g.rel, g.rel.start);
      if (g.args.length !== gi.cols.length) this.fail(g.rel.start, g.rel, `${g.rel.name} has ${gi.cols.length} columns`);
      gi.cols.forEach((c, i) => {
        const a = g.args[i];
        if (a.k === "wild") return;
        const t = this.elab(env, a);
        if (!tyEq(t, c.ty)) this.fail(a.pos, a, `column ${c.name.name} of ${g.rel.name} is a ${showTy(c.ty)}, not a ${showTy(t)}`);
      });
    }
    const trigOk = (r: string) => {
      const x = this.rels.get(r);
      return !!x && x.role === "input" && x.cols.length === 1 && x.cols[0].ty.t === "int";
    };
    if (!trigOk("tick")) this.fail(d.pos, d.rel, "eventually needs the platform's tick: declare input tick(rid: int)");
    const time = this.rels.get("time");
    if (!time || time.role !== "input" || time.cols.length !== 2 || time.cols.some((c) => c.ty.t !== "int"))
      this.fail(d.pos, d.rel, "eventually needs the platform's time (a deadline is a time): declare input time(rid: int, ms: int)");
    if (d.trig && !trigOk(d.trig.name)) this.fail(d.pos, d.trig, `${d.trig.name} must be an input with one column, the tick (rid: int)`);
  }

  colIndex(rel: Name, col: Name, pos: number): void {
    const ri = this.relInfo(rel, pos);
    if (!ri.cols.some((c) => c.name.name === col.name)) this.fail(pos, col, `${rel.name} has no column ${col.name}`);
  }

  // ---------- the program's own types: enums, enums with values, newtypes and refinements ----------

  declareTypes(decls: Decl[]): void {
    const taken = new Map<string, string>();
    const nameOnce = (pos: number, span: Span, what: string, n: string) => {
      if (taken.has(n)) this.fail(pos, span, `${what} ${n} is declared twice (or is already a type or case)`);
      taken.set(n, what);
    };
    for (const d of decls) {
      if (d.d === "enum") {
        this.attempt(() => {
          nameOnce(d.pos, d.name, "type", d.name.name);
          const plain = d.cases.every((c) => !c.fields.length);
          for (const c of d.cases) {
            nameOnce(d.pos, c.name, "case", c.name.name);
            const seen = new Set<string>();
            for (const f of c.fields) {
              if (seen.has(f.name.name)) this.fail(d.pos, f.name, `${c.name.name} has two values named ${f.name.name}`);
              seen.add(f.name.name);
            }
          }
          if (plain) {
            if (!this.enums.has(d.name.name)) this.enums.set(d.name.name, d.cases.map((x) => x.name.name));
          } else this.unions.set(d.name.name, { name: d.name, cases: d.cases, decl: d });
        });
      } else if (d.d === "nominal") {
        this.attempt(() => {
          nameOnce(d.pos, d.name, "type", d.name.name);
          if (d.base.t === "enum" && d.base.name === d.name.name) this.fail(d.pos, d.name, `${d.name.name} cannot be defined as itself`);
          if (d.base.t === "html") this.fail(d.pos, d.name, `${d.name.name}: html cannot be a newtype's base (html is checked as it is made)`);
          this.nominals.set(d.name.name, { name: d.name, base: d.base, pred: d.pred, decl: d });
        });
      }
    }
    // a type that contains itself, or has more parts than a machine holds, is no type
    for (const d of decls)
      if ((d.d === "enum" && d.cases.some((c) => c.fields.length)) || d.d === "nominal")
        this.attempt(() => this.typeSize(d.pos, d.name, { t: "enum", name: d.name.name }));
    for (const n of [...this.nominals.keys(), ...this.unions.keys()]) {
      try {
        this.typeSize(0, FILE_START, { t: "enum", name: n });
      } catch (e) {
        if (!(e instanceof Fail)) throw e;
        this.nominals.delete(n);
        this.unions.delete(n);
      }
    }
    for (const d of decls) {
      if (d.d !== "enum") continue;
      for (const c of d.cases)
        for (const f of c.fields)
          if (this.refinedIn(f.ty))
            this.attempt(() =>
              this.fail(d.pos, f.name, `${c.name.name}'s value ${f.name.name} of enum ${d.name.name} cannot be a refinement (${showTy(f.ty)}): only a relation's column is checked`));
    }
  }

  // ---------- update, upsert, delete, add, keep, rebuild, prefer and own ----------

  /**
   * The compiler's desugar_updates: its checks, and the views it makes (R#updated, R#deleted,
   * R#missing, R#exists, O#next). [others]: the declarations of the program's other files
   * (a relation may be kept in one file and updated in another); only this file's are checked.
   */
  desugarUpdates(decls: Decl[], stateCols: (r: string) => Column[] | undefined, declared: (n: string) => boolean, others: Decl[] = []): void {
    const updates = decls.flatMap((d) => (d.d === "rule" && d.update ? [d] : []));
    const kept = decls.flatMap((d) => (d.d === "keep" ? [d] : []));
    const rebuilt = decls.flatMap((d) => (d.d === "rebuild" ? [d] : []));
    const prefers = decls.flatMap((d) => (d.d === "prefer" ? [d] : []));
    const owns = decls.flatMap((d) => (d.d === "own" ? [d] : []));
    if (!updates.length && !kept.length && !rebuilt.length && !prefers.length && !owns.length) return;
    // the whole program's, to look things up in
    const all = [...decls, ...others];
    const updatesAll = all.flatMap((d) => (d.d === "rule" && d.update ? [d] : []));
    const keptAll = all.flatMap((d) => (d.d === "keep" ? [d] : []));
    const rebuiltAll = all.flatMap((d) => (d.d === "rebuild" ? [d] : []));
    const keyCols = (r: string): Name[] | undefined => {
      for (const d of all.map(unchecked)) if (d.d === "key" && d.name.name === r) return d.cols;
      return undefined;
    };
    const keyOf = (r: string, pos: number, span: Span): Name[] => {
      const ks = keyCols(r);
      if (!ks) this.fail(pos, span, `update, upsert, delete, add and keep need a key of ${r}: declare one (key ${r}(...).)`);
      return ks;
    };
    const colsOr = (pos: number, span: Span, r: string): Column[] => {
      const c = stateCols(r);
      if (!c) this.fail(pos, span, `${r} is not a state relation`);
      return c;
    };
    const keyArgs = (pos: number, span: Span, r: string, nargs: number) => {
      const cols = colsOr(pos, span, r);
      if (nargs !== cols.length) this.fail(pos, span, `${r} has ${cols.length} columns`);
      for (const k of keyOf(r, pos, span))
        if (!cols.some((c) => c.name.name === k.name)) this.fail(pos, k, `${r} has no column ${k.name}`);
    };
    const keyTys = (r: string): [string, Ty][] => {
      const cols = stateCols(r) ?? [];
      return (keyCols(r) ?? []).map((k): [string, Ty] => [k.name, cols.find((c) => c.name.name === k.name)?.ty ?? TInt]);
    };
    const has = (kind: string, r: string) => updatesAll.some((u) => u.update!.kind === kind && u.head.name.name === r);
    const isUpdated = (r: string) => has("update", r) || has("upsert", r);
    // the names the program's rules read
    const read = new Set<string>();
    const readExpr = (x: Expr): void => {
      if (x.k === "call") {
        read.add(x.f.name);
        x.args.forEach(readExpr);
      }
    };
    for (const d of all)
      if (d.d === "rule")
        for (const l of d.body) {
          if (l.l === "expr") readExpr(l.e);
          else if (l.l === "not") read.add(l.rel.name);
        }
    const rels = [...new Set([...updates.map((u) => u.head.name.name), ...kept.map((k) => k.name.name), ...rebuilt.map((k) => k.name.name), ...prefers.map((k) => k.name.name)])].sort();
    // each relation written this way says what happens to untouched facts, once
    for (const r of rels) {
      this.attempt(() => {
        const at = kept.find((k) => k.name.name === r) ?? rebuilt.find((k) => k.name.name === r);
        const pos = at ? at.pos : FILE_START.pos;
        const span = at ? at.name : FILE_START;
        colsOr(pos, span, r);
        const nk = keptAll.filter((k) => k.name.name === r).length;
        const nr = rebuiltAll.filter((k) => k.name.name === r).length;
        if (nk + nr > 1) this.fail(pos, span, `${r} says what happens to its untouched facts more than once (keep or rebuild, once)`);
        // no next rules of its own beside these, except a migration's
        for (const d of decls) {
          if (d.d !== "rule" || !d.next || d.update || d.head.name.name !== r) continue;
          const migration = d.body.some((l) =>
            l.l === "expr" && l.e.k === "call" && decls.some((s) => s.d === "rel" && s.stored?.table.name === r && s.name.name === (l.e as Expr & { k: "call" }).f.name));
          if (!migration)
            this.fail(d.head.pos, d.head.name,
              `${r} is written with update, upsert, delete and add, so it cannot also have \`next ${r}\` rules: use those (or drop them for next rules only)`);
        }
        // prefer is permissive when only one of update/delete is present (no error)
      });
    }
    // [own R(cs) by O(ks).]: R's columns cs name a key of O, column by column
    for (const o of owns) {
      this.attempt(() => {
        const r = o.name.name;
        const ow = o.owner.name;
        const rc = stateCols(r);
        if (!rc) this.fail(o.pos, o.name, `own ${r}: ${r} is not a state relation (only state is owned)`);
        const oc = stateCols(ow);
        if (!oc) {
          if (declared(ow)) this.fail(o.pos, o.owner, `own ${r} by ${ow}: the owner must be a state relation, and ${ow} is not`);
          this.fail(o.pos, o.owner, `own ${r} by ${ow}: there is no relation ${ow}`);
        }
        if (r === ow) this.fail(o.pos, o.owner, `${r} cannot own itself`);
        const oks = keyCols(ow);
        if (!oks) this.fail(o.pos, o.owner, `own ${r} by ${ow}: the owner needs a key (key ${ow}(...).), and own names it`);
        const cs = o.cols.map((c) => c.name);
        const ocs = o.ownerCols.map((c) => c.name);
        if (!cs.length || cs.length !== ocs.length)
          this.fail(o.pos, o.name, `own ${r}(...) by ${ow}(...): name as many columns of ${r} as of ${ow}'s key, at least one`);
        const okNames = oks.map((k) => k.name);
        if ([...ocs].sort().join() !== [...okNames].sort().join() || new Set(ocs).size !== ocs.length)
          this.fail(o.pos, o.owner, `own ${r} by ${ow}(${ocs.join(", ")}): the owner's columns must be its key, ${ow}(${okNames.join(", ")})`);
        if (new Set(cs).size !== cs.length) this.fail(o.pos, o.name, `own ${r}(${cs.join(", ")}): a column is named twice`);
        cs.forEach((c, i) => {
          const t = rc.find((x) => x.name.name === c)?.ty;
          if (!t) this.fail(o.pos, o.cols[i], `own ${r}: ${r} has no column ${c}`);
          const t2 = oc.find((x) => x.name.name === ocs[i])!.ty;
          if (!tyEq(t, t2))
            this.fail(o.pos, o.cols[i], `own ${r}(${c}) by ${ow}(${ocs[i]}): ${c} is a ${showTy(t)} but ${ow}.${ocs[i]} is a ${showTy(t2)}`);
        });
        const hasNextRaw = all.some((d) => d.d === "rule" && d.next && !d.update && d.head.name.name === r);
        if (hasNextRaw && !keptAll.some((k) => k.name.name === r) && !rebuiltAll.some((k) => k.name.name === r))
          this.fail(o.pos, o.name,
            `own ${r}: ${r} must be written with add, update, upsert and delete (and keep ${r}. or rebuild ${r}.), so its facts can go with their owner's`);
      });
    }
    // the views that say which keys are updated, deleted, missing or taken
    for (const r of rels) {
      const at = kept.find((k) => k.name.name === r) ?? rebuilt.find((k) => k.name.name === r) ?? updates.find((u) => u.head.name.name === r) ??
        prefers.find((k) => k.name.name === r)!;
      if (!stateCols(r)) continue;
      const add = (suffix: string, cols: [string, Ty][]) => {
        const n = `${r}#${suffix}`;
        const what = suffix === "missing" ? `the keys an update or delete of ${r} names that have no fact`
          : suffix === "exists" ? `the keys an add of ${r} names that have a fact already`
          : `the keys of ${r} ${suffix} this tick`;
        const made = madeRel(n, "view", cols, at, what);
        if (!this.rels.has(n)) this.rels.set(n, { name: made.name, role: "view", cols: made.cols, decl: made });
      };
      const ks = keyTys(r);
      if (isUpdated(r)) add("updated", ks);
      if (has("delete", r)) add("deleted", ks);
      if (read.has(`${r}#missing`) && (has("update", r) || has("delete", r))) add("missing", ks);
      if (read.has(`${r}#exists`) && has("add", r)) add("exists", ks);
    }
    // the key, needed for the views made of the relation: reported at its keep (the compiler's position)
    for (const r of rels) {
      if (!stateCols(r) || keyCols(r)) continue;
      const needs = isUpdated(r) || has("delete", r) || (read.has(`${r}#missing`) && (has("update", r) || has("delete", r))) || (read.has(`${r}#exists`) && has("add", r));
      if (!needs) continue;
      const k = kept.find((x) => x.name.name === r);
      this.attempt(() => keyOf(r, k ? k.pos : FILE_START.pos, k ? k.name : FILE_START));
    }
    // each update rule: the key's columns, and its head's arity
    for (const u of updates) this.attempt(() => keyArgs(u.head.pos, u.head.name, u.head.name.name, u.head.args.length + (u.head.aggCall ? 1 : 0)));
    for (const k of kept) this.attempt(() => keyArgs(k.pos, k.name, k.name.name, (stateCols(k.name.name) ?? []).length));
    // O#next(k): O's key k has a fact in the next state; the owner's next rules cannot aggregate
    for (const ow of [...new Set(owns.map((o) => o.owner.name))]) {
      if (!stateCols(ow) || !keyCols(ow)) continue;
      const o = owns.find((x) => x.owner.name === ow)!;
      const n = `${ow}#next`;
      const d = madeRel(n, "view", keyTys(ow), o, `${ow} has a fact with this key in the next state`);
      if (!this.rels.has(n)) this.rels.set(n, { name: d.name, role: "view", cols: d.cols, decl: d });
      for (const r of decls)
        if (r.d === "rule" && r.next && r.head.name.name === ow && r.head.aggCall)
          this.attempt(() => this.fail(r.head.pos, r.head.name, `${ow} is an owner (own ... by ${ow}), so its next rules cannot aggregate`));
    }
    // the initial facts: an owned one needs its owner's
    const same = (a: Expr, b: Expr): boolean => {
      if (a.k === "int" && b.k === "int") return (a.text ?? String(a.n)) === (b.text ?? String(b.n));
      if (a.k === "str" && b.k === "str") return a.s === b.s;
      if (a.k === "bool" && b.k === "bool") return a.b === b.b;
      if (a.k === "unit" && b.k === "unit") return true;
      if (a.k === "var" && b.k === "var") return a.name === b.name;
      if (a.k === "un" && b.k === "un" && a.op === "-" && b.op === "-") return same(a.a, b.a);
      return false;
    };
    for (const o of owns) {
      const r = o.name.name;
      const ow = o.owner.name;
      const rcols = (stateCols(r) ?? []).map((c) => c.name.name);
      const ocols = (stateCols(ow) ?? []).map((c) => c.name.name);
      if (!rcols.length || !ocols.length || !keyCols(ow)) continue;
      const inits = (n: string) => decls.flatMap((d) => (d.d === "init" && d.name.name === n ? [d] : []));
      for (const i of inits(r)) {
        if (i.args.length !== rcols.length) continue;
        const arg = (names: string[], args: Expr[], c: string) => args[names.indexOf(c)];
        const owned = inits(ow).some((j) =>
          j.args.length === ocols.length && o.cols.every((c, k) => same(arg(rcols, i.args, c.name), arg(ocols, j.args, o.ownerCols[k].name))));
        if (!owned) this.attempt(() => this.fail(i.pos, i.name, `this initial ${r} fact has no initial ${ow} fact to own it (own ${r} by ${ow})`));
      }
    }
  }

  // ---------- routes ----------

  /** The compiler's expand_routes: its checks, and the views it makes (a route's requests, its #bad ones, unrouted). */
  expandRoutes(decls: Decl[]): void {
    const routes = decls.flatMap((d) => (d.d === "route" ? [d] : []));
    if (!routes.length) return;
    const declared = (n: string) => decls.some((d) => d.d === "rel" && d.name.name === n);
    const first = routes[0];
    for (const r of ["request", "segment"])
      if (!declared(r))
        this.attempt(() =>
          this.fail(first.pos, first, `routes read ${r}: declare it, with the other HTTP relations the program uses:\n  ${PLATFORM_DECLS[r]}`));
    const decodes = (t: Ty): boolean => {
      if (t.t === "str" || t.t === "int") return true;
      if (t.t === "enum" && this.nominalOf(t.name)) return decodes(this.nominalOf(t.name)!.base);
      return false;
    };
    for (const r of routes) {
      this.attempt(() => {
        const name = r.name.name;
        for (const n of [name, `${name}#bad`]) if (declared(n)) this.fail(r.pos, r.name, `${n} is a route's; it cannot be declared too`);
        const params: { name: Name; ty: Ty }[] = [
          ...r.segs.flatMap((s) => ("param" in s ? [{ name: s.param, ty: s.ty }] : [])),
          ...r.form.map((c) => ({ name: c.name, ty: c.ty })),
        ];
        const seen = new Set<string>();
        for (const x of params) {
          if (x.name.name === "rid" || seen.has(x.name.name)) this.fail(r.pos, x.name, `route ${name} names ${x.name.name} twice (rid is the request's)`);
          seen.add(x.name.name);
        }
        if (r.form.length && !declared("form")) this.fail(r.pos, r.form[0].name, `route ${name} reads form fields: declare input form(...)`);
        for (const x of params)
          if (!decodes(x.ty)) this.fail(r.pos, x.name, `a route decodes int, str, and newtypes and refinements of them; not ${showTy(x.ty)}`);
        const carried = r.segs.flatMap((s) => ("param" in s && s.ty.t === "str" ? [s.param] : []));
        const view = madeRel(name, "view", [["rid", TInt], ...params.map((x): [string, Ty] => [x.name.name, x.ty])], r, `the ${r.method.name} ${r.path} requests this route decodes`);
        view.name = r.name;
        view.cols.forEach((c, i) => { if (i > 0) c.name = params[i - 1].name; });
        const badCols: [string, Ty][] = [["rid", TInt], ...carried.map((x): [string, Ty] => [x.name, TStr])];
        const badView = madeRel(`${name}#bad`, "view", badCols, r, `requests of the route's shape whose values do not decode`);
        if (!this.rels.has(name)) this.rels.set(name, { name: r.name, role: "view", cols: view.cols, decl: view });
        if (!this.rels.has(`${name}#bad`)) this.rels.set(`${name}#bad`, { name: badView.name, role: "view", cols: badView.cols, decl: badView });
        const rawCols: [string, Ty][] = params.map((x) => [`raw_${x.name.name}`, TStr]);
        const badRawView = madeRel(`${name}#bad_raw`, "view", [...badCols, ...rawCols], r, `bad requests of route ${r.method.name} ${r.path} with raw parameter text`);
        if (!this.rels.has(`${name}#bad_raw`)) this.rels.set(`${name}#bad_raw`, { name: badRawView.name, role: "view", cols: badRawView.cols, decl: badRawView });
      });
    }
    for (const n of ["unrouted", "route#any"])
      if (declared(n)) this.attempt(() => this.fail(first.pos, first, `${n} is the routes': it cannot be declared too`));
    for (const d of decls)
      if (d.d === "rule" && !d.update && d.head.name.name === "unrouted")
        this.attempt(() =>
          this.fail(d.head.pos, d.head.name, "unrouted is the routes': it holds for the requests of no route's shape, and no other rule adds to it"));
    for (const n of ["route#any", "unrouted"]) {
      const d = madeRel(n, "view", [["rid", TInt]], first, n === "unrouted" ? "requests of no route's shape" : "requests of some route's shape");
      if (!this.rels.has(n)) this.rels.set(n, { name: d.name, role: "view", cols: d.cols, decl: d });
    }
    const unroutedReq = madeRel("unrouted#req", "view", [["rid", TInt], ["method", TStr], ["path", TStr]], first, "requests of no route's shape, with method and path");
    if (!this.rels.has("unrouted#req")) this.rels.set("unrouted#req", { name: unroutedReq.name, role: "view", cols: unroutedReq.cols, decl: unroutedReq });
  }

  // ---------- answers ... else ----------

  /** The compiler's answers_else: its checks, the answer_T views, and the default answer's rule. */
  answersElse(decls: Decl[]): void {
    const defaults = decls.map(unchecked).flatMap((d) => (d.d === "answers" && d.dflt ? [d] : []));
    if (!defaults.length) return;
    if (defaults.length > 1) {
      this.attempt(() => this.fail(defaults[1].pos, defaults[1], "only one answers ... else ... per program"));
      return;
    }
    const d = defaults[0];
    const dflt = d.dflt!;
    this.attempt(() => {
      const cols = (name: Name): Column[] => {
        const r = decls.find((x): x is Decl & { d: "rel" } => x.d === "rel" && x.name.name === name.name);
        if (!r) this.unknownRelation(d.pos, name, name.name);
        return r.cols;
      };
      for (const t of d.targets) {
        const v = `answer_${t.rel.name}`;
        if (decls.some((x) => x.d === "rel" && x.name.name === v))
          this.fail(d.pos, t.rel, `answers ... else ... names its answers view ${v}, but the program declares ${v} too`);
      }
      for (const r of decls)
        if (r.d === "rule" && !r.update && d.targets.some((t) => r.head.name.name === `answer_${t.rel.name}`))
          this.fail(r.head.pos, r.head.name, `${r.head.name.name} is the view answers ... else makes: write a rule for its target instead`);
      const target = d.targets.find((t) => t.rel.name === dflt.name.name);
      if (!target) this.fail(dflt.pos, dflt.name, `the default answer must be a fact of one of the targets (${d.targets.map((t) => t.rel.name).join(", ")})`);
      const tcols = cols(target.rel);
      const index = tcols.findIndex((c) => c.name.name === target.col.name);
      if (index < 0) this.fail(d.pos, target.col, `${target.rel.name} has no column ${target.col.name}`);
      const karg = dflt.args[index];
      if (!karg || karg.k !== "var") this.fail(dflt.pos, dflt.name, `the default answer's ${target.col.name} must be a name, like the request's`);
      // the answer_T views, which the program's rules for T become
      for (const t of d.targets) {
        const v = `answer_${t.rel.name}`;
        const r = decls.find((x): x is Decl & { d: "rel" } => x.d === "rel" && x.name.name === t.rel.name);
        if (!r) continue;
        const made = madeRel(v, "view", r.cols.map((c): [string, Ty] => [c.name.name, c.ty]), d, `the program's own ${t.rel.name} answers; ${t.rel.name} copies them`);
        if (!this.rels.has(v)) this.rels.set(v, { name: made.name, role: "view", cols: made.cols, decl: made });
      }
      // the default: D(...) :- SRC(..., k, ...), not answer_T(...): typed like any rule
      const scols = cols(d.src);
      const kidx = scols.findIndex((c) => c.name.name === d.key.name);
      if (kidx < 0) this.fail(d.pos, d.key, `${d.src.name} has no column ${d.key.name}`);
      const at = { pos: dflt.pos, start: dflt.name.start, end: dflt.name.end };
      const body: Literal[] = [{
        l: "expr",
        e: {
          k: "call", f: { name: d.src.name, ...at }, synthetic: true, ...at,
          args: scols.map((c): Expr => (c.name.name === d.key.name ? { k: "var", name: karg.name, ...at } : { k: "wild", ...at })),
        },
      }];
      this.elabRule(false, dflt, body, at);
    });
  }

  // ---------- programs ----------

  /**
   * A name with a # is a view the compiler makes (todo#missing, tab#next, a route's toggle#bad): a program
   * reads these, and never writes them or names anything so. The compiler's no_made_names.
   */
  madeName(d: Decl): void {
    const own = (pos: number, n: Name) => {
      if (n.name.includes("#"))
        this.fail(pos, n,
          `${n.name} is a view the compiler makes, and only the compiler's rules say what is in it: read it in a rule's body, but do not declare it, write a rule for it or name anything else with a #`);
    };
    switch (d.d) {
      case "rel": case "init": case "fn": case "type": case "extern": case "route": case "nominal": case "net": own(d.pos, d.name); break;
      case "rule": own(d.head.pos, d.head.name); break;
      case "answers": if (d.dflt) own(d.dflt.pos, d.dflt.name); break;
      case "enum": own(d.pos, d.name); d.cases.forEach((c) => own(d.pos, c.name)); break;
      case "checked": this.madeName(d.inner); break;
    }
  }

  /**
   * A case of an enum is a constant wherever it is read, so it cannot also name a value: Admin = role(u)
   * would name the role and test nothing, where Admin == role(u) was meant. The compiler's no_case_names.
   */
  caseNames(d: Decl): void {
    const own = (pos: number, x: Name) => {
      if (this.isCase(x.name))
        this.fail(pos, x, `${x.name} is a case of an enum, a constant, so it cannot name a value here: test for it with ==, or start the name with a small letter`);
    };
    const ex = (e: Expr): void => {
      if (e.k === "let" || e.k === "match") own(e.pos, e.x);
      else if (e.k === "fold") { own(e.pos, e.x); own(e.pos, e.acc); }
      else if (e.k === "matchCases") e.cases.forEach((c) => c.vars.forEach((v) => own(c.name.start, v)));
      childExprs(e).forEach(ex);
    };
    const head = (h: Head) => { h.args.forEach(ex); if (h.agg) ex(h.agg); };
    switch (d.d) {
      case "rule":
        head(d.head);
        for (const l of d.body) {
          if (l.l === "not") { l.args.forEach(ex); continue; }
          if (l.l === "bind") own(l.pos, l.x);
          else if (l.l === "some" || l.l === "ok" || l.l === "err" || l.l === "in") l.xs.forEach((x) => own(l.pos, x));
          ex(l.e);
        }
        break;
      case "answers": if (d.dflt) head(d.dflt); break;
      case "fn": d.params.forEach((p) => own(d.pos, p.name)); ex(d.body); break;
      case "prop":
        for (const a of d.args) if (a.k === "var") own(a.pos, { name: a.name, start: a.start, end: a.end });
        ex(d.rhs);
        break;
      case "nominal": if (d.pred) ex(d.pred); break;
      case "checked": this.caseNames(d.inner); break;
    }
  }

  /**
   * The value of a function without parameters (or of a module's value parameter) is read as admin(). The bare
   * name would be a new name, which matches anything: role(u, admin) would hold for every role. So in a rule or a
   * property it is an error, unless the rule gives it the constant (admin = admin()) or an expression names a value
   * of its own with it. The compiler's no_constant_names.
   */
  constantNames(d: Decl, constants: Set<string>): void {
    const name = (env: string[], pos: number, span: Span, x: string) => {
      if (constants.has(x) && !env.includes(x))
        this.fail(pos, span,
          `${x} is a constant here (a function without parameters, or a value the module is given): write ${x}() for its value, or call the value named here something else`);
    };
    const ex = (env: string[], e: Expr): void => {
      switch (e.k) {
        case "var": name(env, e.pos, e, e.name); return;
        case "let": ex(env, e.a); ex([e.x.name, ...env], e.b); return;
        case "fold": ex(env, e.l); ex(env, e.init); ex([e.x.name, e.acc.name, ...env], e.body); return;
        case "match": ex(env, e.e); ex(env, e.none); ex([e.x.name, ...env], e.some); return;
        case "matchCases": ex(env, e.e); e.cases.forEach((c) => ex([...c.vars.map((v) => v.name), ...env], c.body)); return;
        case "stack": {
          const own = (ss: StackStmt[]): string[] => ss.flatMap((s) => (s.k === "local" ? [s.name.name] : s.k === "loop" ? [s.name.name, ...own(s.body)] : []));
          const inner = [...own(e.statements), ...env];
          childExprs(e).forEach((x) => ex(inner, x));
          return;
        }
        default: childExprs(e).forEach((x) => ex(env, x));
      }
    };
    const body = (lits: BodyLit[], outer: string[]): string[] => {
      const env = [...outer, ...lits.flatMap((l) => (l.l === "bind" && l.e.k === "call" && l.e.f.name === l.x.name && !l.e.args.length ? [l.x.name] : []))];
      for (const l of lits) {
        if (l.l === "notall") { l.alts.forEach((a) => body(a, env)); continue; }
        if (l.l === "not") { l.args.forEach((a) => ex(env, a)); continue; }
        if (l.l === "bind") name(env, l.pos, l.x, l.x.name);
        else if (l.l === "some" || l.l === "ok" || l.l === "err" || l.l === "in") l.xs.forEach((x) => name(env, l.pos, x, x.name));
        ex(env, l.e);
      }
      return env;
    };
    switch (d.d) {
      case "rule":
        for (const alt of alternatives(d.body, (f) => this.isFact(f), (p, sp, m) => this.fail(p, sp, m))) {
          const env = body(alt, []);
          [...d.head.args, ...(d.head.agg ? [d.head.agg] : [])].forEach((a) => ex(env, a));
        }
        break;
      case "prop": d.args.forEach((a) => ex([], a)); ex([], d.rhs); break;
      case "eventually": [...d.args, ...d.conds, d.deadline, ...d.goals.flatMap((g) => g.args)].forEach((a) => ex([], a)); break;
      case "checked": this.constantNames(d.inner, constants); break;
    }
  }

  /** What can be told of a request's contract without its rules: the compiler's net_contract says the rest. */
  netContract(d: Decl & { d: "net" }): void {
    const host = (/^[^:]*:\/\/([^/?#]*)/.exec(d.url)?.[1] ?? "").replace(/^.*@/, "").toLowerCase();
    if (d.url.startsWith("http://") && d.headers.some((h) => h.secret) && !["localhost", "127.0.0.1", "[::1]"].includes(host.replace(/:[0-9]*$/, ""))) {
      const allowed = typeof process === "undefined" ? undefined : process.env.OL_NET_ALLOW_HTTP_SECRETS;
      if (allowed !== "1" && !(allowed ?? "").split(",").some((h) => h.trim().toLowerCase() === host))
        this.fail(d.pos, d.name,
          `a request that carries a secret goes over https:// (http:// is for this machine: localhost). If ${host} is a private address that never crosses a network, say so with OL_NET_ALLOW_HTTP_SECRETS=${host}`);
    }
    for (const h of d.headers) {
      const n = h.name.toLowerCase().replace(/_/g, "-");
      if (n.startsWith("proxy-") || RESERVED_HEADERS.includes(n))
        this.fail(d.pos, h.span, `a contract does not set the header ${h.name}: the platform frames and routes the request`);
    }
    for (const s of d.sources) {
      const r = s.rel.name, k = Object.hasOwn(ELEMENT_KEYS, r) ? ELEMENT_KEYS[r] : undefined, ri = this.rels.get(r);
      if (!k || s.elem || ri?.role !== "input" || (s.col?.name === "rid" && ri.cols[0]?.name.name === "rid")) continue;
      this.fail(s.rel.start, s.rel, `${r} holds many elements; say which: ${r}[${k} = ...] (for example ${r}[${k} = "q"])`);
    }
  }

  /** [declOnly]: only what the program declares, for the other files of the program it is in (declContext). */
  program(decls: Decl[], modules: Module[] = [], declOnly = false): void {
    const self = decls;
    // the same declaration again is one declaration; two that differ are an error (and the first counts)
    const again = repeated(decls.map((d) => ({ d })));
    for (const [d, r] of again)
      if (r.differs) this.attempt(() => this.fail(d.pos, nameOf(d), twice(r.what, at(this.src, r.first.d.pos))));
    decls = decls.filter((d) => !again.has(d));
    for (const d of decls) this.attempt(() => this.madeName(d));
    // a page is its rules (written out by expandPages, with the errors found doing so);
    // a part is in the pages whose tags use it
    for (const d of decls)
      if (d.d === "page" || d.d === "part") for (const e of d.errors) this.attempt(() => this.fail(e.pos, e, e.message));
    decls = decls.flatMap((d) => (d.d === "page" ? d.rules : d.d === "part" || d.d === "test" ? [] : [d]));
    // the program's types first: enums, enums with values, newtypes and refinements
    for (const d of decls) if (d.d === "type") this.aliases.set(d.name.name, d.ty);
    // the names the other files of the program declare: the compiler merges a program's files
    if (this.context) this.seed(self);
    // what [use]d modules declare (their own errors are shown where they are)
    for (const m of modules) {
      if (m.use.as) continue;
      const c = new Checker(m.src);
      c.context = this.context;
      c.program(m.decls, m.modules);
      if (c.errors.length)
        this.attempt(() => this.fail(m.use.pos, m.use.fileSpan, `${m.use.file}: ${c.errors[0].message}`));
      if (m.decls.some((d) => d.d === "param" || d.d === "paramConst" || d.d === "export"))
        this.attempt(() =>
          this.fail(m.use.pos, m.use.fileSpan, `${m.use.file} has parameters: use it as an instance (use ${JSON.stringify(m.use.file)} as NAME with ...)`));
      const from = { file: m.file, src: m.src };
      for (const [n, ri] of c.rels) if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true, from: ri.from ?? from });
      for (const [n, fi] of c.fns) if (!this.fns.has(n)) this.fns.set(n, { ...fi, imported: true, from: fi.from ?? from });
      for (const [n, cs] of c.enums) if (!this.enums.has(n)) this.enums.set(n, cs);
      for (const [n, u] of c.unions) if (!this.unions.has(n)) this.unions.set(n, u);
      for (const [n, x] of c.nominals) if (!this.nominals.has(n)) this.nominals.set(n, x);
      for (const [n, t] of c.aliases) if (!this.aliases.has(n)) this.aliases.set(n, t);
    }
    // a module's names for types are its users' too (a declaration with a type that has no end is left out)
    const typeFail = (p: number, sp: Span, m: string) => this.fail(p, sp, m);
    for (const d of decls)
      if (d.d === "type" && !this.attempt(() => resolveTypes([{ ...d, ty: { t: "enum", name: d.name.name } }], this.aliases, typeFail)))
        this.aliases.delete(d.name.name);
    decls = decls.flatMap((d) => this.attempt(() => resolveTypes([d], this.aliases, typeFail)) ?? []);
    this.declareTypes(decls);
    // module instances: [use FILE as m with ...]
    const instances = new Set<string>();
    const paramChecks: (() => void)[] = [];
    for (const m of modules) if (m.use.as) this.instance(m, instances, paramChecks);
    // columns by name: each atom put back in column order (a declaration with a mistake in them is left out)
    if (!declOnly) {
      const cols = namedColumns(decls, [...this.rels].map(([n, ri]): [string, string[]] => [n, ri.cols.map((c) => c.name.name)]));
      decls = decls.flatMap((d) => {
        const r = this.attempt(() => resolveNamed(d, cols, (pos, span, msg) => this.fail(pos, span, msg)));
        return r ? [r] : [];
      });
    }
    if (!declOnly)
      decls = decls.filter((d) => this.attempt(() => { this.caseNames(d); return true; }) || !(d.d === "rule" || unchecked(d).d === "prop"));
    for (const d of decls) if (d.d === "fn" || d.d === "paramConst") this.fnNames.add(d.name.name);
    for (const d of declOnly ? [] : decls) {
      if (d.d !== "rule") continue;
      this.attempt(() => {
        const isRel = (f: string) => this.isFact(f);
        const alts = alternatives(d.body, isRel, (p, sp, m) => this.fail(p, sp, m));
        checkOneSided(alts, d.head.agg ? [...d.head.args, d.head.agg] : d.head.args, isRel, (x) => this.isCase(x), (p, sp, m) => this.fail(p, sp, m));
      });
    }
    if (!declOnly) {
      const constants = new Set([
        ...[...this.fns.values()].flatMap((f) => (f.params.length ? [] : [f.name.name])),
        ...decls.flatMap((d) => (d.d === "paramConst" || (d.d === "fn" && !d.params.length) ? [d.name.name] : [])),
      ]);
      if (constants.size) for (const d of decls) this.attempt(() => this.constantNames(d, constants));
    }
    // instances whose module could not be read (an unsaved file, a missing module):
    // what names them is not checked here
    const loaded = new Set(modules.map((m) => m.use));
    const unread = new Set(decls.flatMap((d) => (d.d === "use" && d.as && !loaded.has(d) ? [d.as.name] : [])));
    const namesUnread = (e: Expr): boolean => mentions(e, (f) => unread.has(f.split(".")[0]) && f.includes("."));
    const ruleUnread = (d: RuleDecl): boolean =>
      unread.size > 0 &&
      ([...d.head.args, ...(d.head.aggCall ? [d.head.aggCall] : [])].some(namesUnread) ||
        d.body.some((l) => (l.l === "not" ? unread.has(l.rel.name.split(".")[0]) && l.rel.name.includes(".") || l.args.some(namesUnread) : namesUnread(l.e))));
    // an outbound request is an output; its reply comes back as the input NAME_reply,
    // and with [reply json(...)] its JSON fields as the input NAME_data. A streamed
    // reply comes in piece by piece as the input NAME_chunk (its JSON fields as
    // NAME_event), and the output NAME_stop closes it
    const netRels = decls.flatMap((d): (Decl & { d: "rel" })[] => {
      if (d.d !== "net") return [];
      const free = d.fields.flatMap((f): Column[] => (f.ty ? [{ name: f.name, ty: f.ty }] : []));
      const imp = (c: string, ty: Ty): Column => ({ name: { name: c, start: d.name.start, end: d.name.end }, ty, implicit: true });
      const span = { pos: d.pos, start: d.start, end: d.end };
      const reply = { name: d.name.name + "_reply", start: d.name.start, end: d.name.end };
      const data = { name: d.name.name + (d.stream ? "_event" : "_data"), start: d.name.start, end: d.name.end };
      const seq = d.stream ? [imp("seq", TInt)] : [];
      const out: (Decl & { d: "rel" })[] = [
        { d: "rel", role: "output", name: d.name, cols: [imp("rid", TInt), ...free], ...span },
        { d: "rel", role: "input", name: reply, cols: [imp("rid", TInt), ...free, imp("status", TInt), imp("body", TStr)], ...span },
      ];
      if (d.stream)
        out.push(
          { d: "rel", role: "input", name: { ...data, name: d.name.name + "_chunk" }, cols: [imp("rid", TInt), ...free, ...seq, imp("status", TInt), imp("body", TStr)], ...span },
          { d: "rel", role: "output", name: { ...data, name: d.name.name + "_stop" }, cols: [imp("rid", TInt), ...free], ...span });
      if (d.reply)
        out.push({ d: "rel", role: "input", name: data, cols: [imp("rid", TInt), ...free, ...seq, ...d.reply.fields.map((f) => ({ name: f.name, ty: f.ty }))], ...span });
      return out;
    });
    for (const d of decls) {
      if (d.d !== "net") continue;
      for (const f of d.fields) {
        this.attempt(() => {
          if (["rid", "status", "body"].includes(f.name.name))
            this.fail(f.name.start, f.name, "a request's fields cannot be called rid, status or body (its reply has those)");
          if (d.stream && f.name.name === "seq")
            this.fail(f.name.start, f.name, "a streamed request's fields cannot be called seq (each piece of its reply has that)");
          if (f.ty && f.ty.t !== "int" && f.ty.t !== "str" && f.ty.t !== "bool")
            this.fail(f.name.start, f.name, `a request's fields are int, str or bool; ${f.name.name} is a ${showTy(f.ty)}`);
        });
      }
      this.attempt(() => {
        if (!d.body) return;
        if ("template" in d.body) {
          for (const [, hole] of d.body.template.matchAll(/\{\{([A-Za-z_][A-Za-z0-9_]*)\}\}/g))
            if (!d.fields.some((f) => f.name.name === hole))
              this.fail(d.pos, d.name, `the body template of ${d.name.name} has {{${hole}}}, which is not one of its fields`);
          if (["GET", "DELETE"].includes(d.method))
            this.fail(d.pos, d.name, `${d.name.name} is a ${d.method} request, which has no body`);
        } else {
          const blob = d.body.blob;
          const field = d.fields.find((f) => f.ty && f.name.name === blob.name);
          if (!field)
            this.fail(d.pos, blob, `the blob body of ${d.name.name} names ${blob.name}, which is not one of its fields`);
          else if (field.ty!.t !== "str")
            this.fail(d.pos, blob, `the blob body of ${d.name.name} is its field ${blob.name}, which is a ${showTy(field.ty!)}; a file id is a str`);
        }
      });
      const reply = d.reply;
      if (!reply) continue;
      const data = d.name.name + (d.stream ? "_event" : "_data");
      reply.fields.forEach((f, i) => {
        this.attempt(() => {
          if (f.name.name === "rid" || (d.stream && f.name.name === "seq") || d.fields.some((g) => g.ty && g.name.name === f.name.name))
            this.fail(reply.pos, f.name, `the reply's field ${f.name.name} has the name of a column of ${data} (rid, ${d.stream ? "seq, " : ""}or a request field)`);
          const scalar = (ty: Ty) => ["int", "str", "bool"].includes(ty.t);
          const spine = (ty: Ty): Ty[] => ty.t === "pair" ? [ty.a, ...spine(ty.b)] : [ty];
          if (scalar(f.ty)) {
            if (f.parts !== undefined)
              this.fail(reply.pos, f.name, `${f.name.name} is a ${showTy(f.ty)}, not a list: it is read at a path, not from an array ([])`);
          } else if (f.ty.t === "list") {
            if (f.parts === undefined)
              this.fail(reply.pos, f.name, `${f.name.name} is a list: say which array it is read from, ${f.name.name}: ${showTy(f.ty)} from PATH[] (or PATH[] (key, key) for each element's parts)`);
            const parts = spine(f.ty.elem);
            if (!parts.every(scalar))
              this.fail(reply.pos, f.name, `a list field's elements are int, str, bool or tuples of them; ${f.name.name} is a ${showTy(f.ty)}`);
            if (parts.length !== f.parts)
              this.fail(reply.pos, f.name, `${f.name.name}'s elements are ${showTy(f.ty.elem)}, ${parts.length} part${parts.length === 1 ? "" : "s"}, but ${f.parts} path${f.parts === 1 ? "" : "s"} into each element ${f.parts === 1 ? "is" : "are"} given`);
          } else
            this.fail(reply.pos, f.name, `a reply's JSON fields are int, str, bool or lists of them; ${f.name.name} is a ${showTy(f.ty)}`);
          if (reply.fields.slice(0, i).some((g) => g.name.name === f.name.name))
            this.fail(reply.pos, f.name, `the reply names ${f.name.name} twice`);
        });
      });
    }
    // in a module: its relation parameters are relations it reads
    const paramRels = decls.flatMap((d): (Decl & { d: "rel" })[] =>
      d.d === "param" ? [{ d: "rel", role: "input", name: d.name, cols: d.cols, pos: d.pos, start: d.start, end: d.end }] : []);
    // the program's other files (see declContext)
    const others = this.context ? this.context.files.filter((f) => f.decls !== self).flatMap((f) => f.decls) : [];
    const declaredNames = new Set([...decls, ...others].flatMap((d) => (d.d === "rel" ? [d.name.name] : [])));
    // update, upsert, delete, add, keep, rebuild, prefer and own: the compiler writes them out first
    const stateCols = (r: string): Column[] | undefined => {
      const d = [...decls, ...others].find((x): x is Decl & { d: "rel" } => x.d === "rel" && !x.via && x.role === "state" && x.name.name === r);
      // a column's type may be a name another file gives a type
      return d && (this.attempt(() => resolveTypes([d], this.aliases, typeFail)[0]) as (Decl & { d: "rel" }) | undefined)?.cols;
    };
    this.desugarUpdates(decls, stateCols, (n) => declaredNames.has(n), others);
    // routes: the views of their requests
    this.expandRoutes(decls);
    for (const d of [...decls, ...netRels, ...paramRels]) {
      if (d.d !== "rel") continue;
      this.attempt(() => {
        if (this.rels.has(d.name.name) && !this.rels.get(d.name.name)!.imported)
          this.fail(d.pos, d.name, `${d.name.name} is declared twice`);
        if (d.via?.kind === "msg") {
          for (const c of d.cols) {
            if (c.implicit) continue;
            if (c.name.name === "rid" || c.name.name === "conn")
              this.fail(d.pos, c.name, "a message's fields cannot be called rid or conn (those come first, implicitly)");
            this.flatColumn(d.pos, c, "message fields");
          }
        } else if (d.via?.kind === "shared") {
          for (const c of d.cols) this.flatColumn(d.pos, c, "shared columns");
        } else {
          const seen = new Set<string>();
          for (const c of d.cols) {
            if (seen.has(c.name.name)) this.fail(d.pos, c.name, `column ${c.name.name} of ${d.name.name} appears twice`);
            seen.add(c.name.name);
          }
        }
        this.rels.set(d.name.name, { name: d.name, role: d.role, cols: d.cols, decl: d });
      });
    }
    // a program that reads requests (and makes no requests to the network) has the platform's tick
    {
      const req = this.rels.get("request");
      const reqDecl = decls.find((d): d is Decl & { d: "rel" } => d.d === "rel" && d.name.name === "request" && d.role === "input");
      if (req && reqDecl && !this.rels.has("tick") && !decls.some((d) => d.d === "net")) {
        const made = madeRel("tick", "input", [["rid", TInt]], reqDecl, "the platform's tick, which the compiler adds beside request(x, ...)");
        this.rels.set("tick", { name: made.name, role: "input", cols: made.cols, decl: made });
      }
    }
    // a call of a built-in's name is the built-in, so a function of that name could never be called
    for (const d of decls) {
      if (d.d !== "fn") continue;
      const n = d.name.name;
      this.attempt(() => {
        if ([...BUILTIN_NAMES, "safe_div", "safe_mod"].includes(n)) this.fail(d.pos, d.name, `${n} is a built-in function; name this function differently`);
        if (this.unionCase(n) || this.nominalOf(n))
          this.fail(d.pos, d.name, `${n} is already a type or a case of an enum, which a call of it makes; name this function differently`);
      });
    }
    // node, text, attr, click, submitted and field are the page's, even without a page block
    for (const pr of PAGE_RELS) {
      const ri = this.rels.get(pr.name);
      if (!ri) continue;
      const same = ri.cols.length === pr.cols.length && ri.cols.every((c, k) => c.ty.t === pr.cols[k][1]);
      if (ri.role !== pr.role || !same)
        this.attempt(() => this.fail(ri.decl.pos, ri.name, `${pr.name} is the page's relation; declare it as ${pageSignature(pr.name)}`));
    }
    // every type a declaration writes is known; enums and html are not inputs
    for (const d of [...decls, ...netRels, ...paramRels]) {
      if (d.d !== "rel") continue;
      this.attempt(() => {
        for (const c of d.cols) {
          this.checkTy(d.pos, c.name, c.ty);
          // a newtype has no condition: any value of its base type is one
          const hasEnum = (t: Ty): boolean => {
            switch (t.t) {
              case "enum": { const n = this.nominalOf(t.name); return n && !n.pred ? hasEnum(n.base) : true; }
              case "list": case "opt": return hasEnum(t.elem);
              case "result": return hasEnum(t.ok) || hasEnum(t.err);
              case "pair": return hasEnum(t.a) || hasEnum(t.b);
              case "rec": return t.fs.some(([, x]) => hasEnum(x));
              default: return false;
            }
          };
          if (d.role === "input" && hasEnum(c.ty)) {
            const nom = c.ty.t === "enum" ? this.nominalOf(c.ty.name) : undefined;
            const hint = nom && c.ty.t === "enum" ? ` (read it as a ${showTy(nom.base)}, and make a ${c.ty.name} of it where the condition is checked)` : "";
            this.fail(d.pos, c.name,
              `${d.name.name} is an input, so its column ${c.name.name} cannot be an enum (${showTy(c.ty)}): inputs come from outside the program${hint}`);
          }
          if (d.role === "input" && hasTy(c.ty, (t) => t.t === "html"))
            this.fail(d.pos, c.name,
              `${d.name.name} is an input, so its column ${c.name.name} cannot be html: its text comes from outside, unescaped (make html of it with text(...))`);
        }
      });
    }
    // Refinements can call functions from this file, including when a module is
    // checked in the context of a caller's generated route relations.
    for (const d of decls) {
      if (d.d === "fn" && (!this.fns.has(d.name.name) || this.fns.get(d.name.name)!.imported))
        this.fns.set(d.name.name, { name: d.name, tparams: d.tparams, params: d.params, body: d.body, decl: d });
      if (d.d === "fn") for (const p of d.params) this.attempt(() => this.checkTy(d.pos, p.name, p.ty));
    }
    // Check every refinement predicate inside every non-input relation column (including
    // inside option<T>, list<T>, result<T, E>, tuples, and records).
    const checkRefinedTy = (t: Ty): void => {
      switch (t.t) {
        case "enum": {
          const nom = this.nominalOf(t.name);
          if (nom?.pred) {
            const rt = this.elab([["value", nom.base]], nom.pred);
            if (!tyEq(rt, TBool)) this.fail(nom.pred.pos, nom.pred, `a property's condition must be a bool, but this is a ${showTy(rt)}`);
          } else if (nom) checkRefinedTy(nom.base);
          return;
        }
        case "list": case "opt": checkRefinedTy(t.elem); return;
        case "pair": checkRefinedTy(t.a); checkRefinedTy(t.b); return;
        case "result": checkRefinedTy(t.ok); checkRefinedTy(t.err); return;
        case "rec": t.fs.forEach(([, ft]) => checkRefinedTy(ft)); return;
      }
    };
    for (const d of [...decls, ...[...this.rels.values()].filter((r) => r.decl.via?.kind === "made").map((r) => r.decl)]) {
      if (d.d !== "rel" || d.role === "input") continue;
      this.attempt(() => {
        for (const c of d.cols) checkRefinedTy(c.ty);
      });
    }
    // the relations given to module instances have the columns their modules expect
    for (const f of paramChecks) this.attempt(f);
    // an input that reads a stored table, when the database is migrated
    for (const d of decls) {
      if (d.d !== "rel" || !d.stored) continue;
      const table = d.stored.table;
      const myCols = (this.rels.get(d.name.name)?.cols ?? []).map((c) => `${c.name}:${showTy(c.ty)}`).join(",");
      if (decls.some((e) => e.d === "rel" && e !== d && e.stored?.table.name === table.name &&
          (this.rels.get(e.name.name)?.cols ?? []).map((c) => `${c.name}:${showTy(c.ty)}`).join(",") === myCols))
        this.attempt(() => this.fail(d.pos, table, `two inputs read the stored table ${table.name} with the same columns`));
    }
    // in a module: [param limit: int = 5.] is a function limit() of that type
    for (const d of decls) {
      if (d.d !== "paramConst") continue;
      const body: Expr = d.dflt ?? { k: "unit", pos: d.pos, start: d.name.start, end: d.name.end };
      const decl: Decl & { d: "fn" } = { d: "fn", name: d.name, params: [], body, pos: d.pos, start: d.start, end: d.end };
      this.fns.set(d.name.name, { name: d.name, params: [], body, decl, ret: d.ty, fixed: true });
      this.attempt(() => {
        this.checkTy(d.pos, d.name, d.ty);
        if (d.dflt) this.want(d.ty, this.elab([], d.dflt), d.dflt);
      });
    }
    if (declOnly) return;
    for (const d of decls) {
      if (d.d !== "fn") continue;
      for (const p of d.params) this.varTypes.set(p.name.start, p.ty);
      this.left = MAX_RULE_NODES;
      const ret = this.attempt(() => this.elab(paramEnv(d.params), d.body));
      const fn = this.fns.get(d.name.name)!;
      if (fn.decl === d) fn.ret = ret;
    }
    // in a module: what it exports, it declares
    const owned = (n: string) => {
      const ri = this.rels.get(n);
      return (!!ri && (ri.role === "state" || ri.role === "view")) || this.fns.has(n);
    };
    for (const d of decls) {
      if (d.d !== "export") continue;
      for (const n of d.names)
        if (!owned(n.name))
          this.attempt(() => this.fail(d.pos, n, `this module exports ${n.name}, which it does not declare (a state, a view or a function)`));
    }
    // answers ... else: the default answer, and the answer_ views
    this.answersElse(decls);
    const nowRules: RuleInfo[] = [];
    let nodes = 0;
    for (const d of decls) {
      if (d.d !== "rule" || ruleUnread(d)) continue;
      let only: number[] | undefined;
      if (d.update) {
        const ri = this.rels.get(d.head.name.name);
        const ks = decls.map(unchecked).find((k): k is Decl & { d: "key" } => k.d === "key" && k.name.name === d.head.name.name)?.cols;
        if (!ri || ri.role !== "state" || !ks) continue; // reported by desugarUpdates
        if (d.update.kind === "delete") only = ks.map((k) => ri.cols.findIndex((c) => c.name.name === k.name)).filter((i) => i >= 0);
      }
      const info = this.attempt(() => this.elabRule(d.next, d.head, d.body, d, only));
      if (info && !d.next) nowRules.push(info);
      nodes += info?.nodes ?? 0;
      if (nodes > MAX_PROGRAM_NODES) {
        this.attempt(() =>
          this.fail(d.head.pos, d.head.name,
            `with every fn call written out, this program comes to more than ${MAX_PROGRAM_NODES} expression nodes: keep the results of its largest fns in views`));
        break;
      }
    }
    this.left = MAX_RULE_NODES;
    this.stratify(nowRules);
    for (const d of decls) {
      if (d.d !== "init") continue;
      this.attempt(() => {
        const ri = this.relInfo(d.name, d.pos);
        if (ri.role !== "state")
          this.fail(d.pos, d.name, `init facts must be for state relations; ${d.name.name} is not`);
        if (d.args.length !== ri.cols.length) this.fail(d.pos, d.name, `${d.name.name} has ${ri.cols.length} columns`);
        ri.cols.forEach((c, i) => this.constant(d.args[i], c.ty));
      });
    }
    const checkedProps = new Set(decls.flatMap(d => d.d === "checked" && d.inner.d === "prop" ? [d.inner] : []));
    for (const d of decls)
      if (d.d === "checked" && d.inner.d !== "key" && d.inner.d !== "answers" && d.inner.d !== "prop")
        this.attempt(() => this.fail(d.pos, d.kw, "only key and answers can be checked at run time"));
    decls = decls.map(unchecked);
    for (const d of decls) {
      if (d.d === "key") this.attempt(() => d.cols.forEach((c) => this.colIndex(d.name, c, d.pos)));
    }
    for (const d of decls) {
      if (d.d !== "answers") continue;
      this.attempt(() => {
        this.colIndex(d.src, d.key, d.pos);
        d.targets.forEach((t) => this.colIndex(t.rel, t.col, d.pos));
      });
    }
    for (const d of decls) {
      if (d.d === "prop") this.attempt(() => this.elabProp(d, checkedProps.has(d)));
    }
    // Talking to clients or to a server, and what is shared.
    const peers = decls.flatMap((d) => (d.d === "rel" && d.via?.kind === "msg" ? [{ d, pc: d.via.peerClient }] : []));
    const other = peers.find((p) => p.pc !== peers[0].pc);
    if (other)
      this.attempt(() =>
        this.fail(other.d.pos, other.d.via?.kind === "msg" ? other.d.via.peer : other.d.name,
          "a program talks either to clients (it is a server) or to a server, not both"));
    const serves = decls.filter((d) => d.d === "serve");
    if (serves.length > 1) this.attempt(() => this.fail(serves[1].pos, serves[1], "only one client program can be served"));
    for (const d of decls) {
      if (d.d !== "share") continue;
      this.attempt(() => {
        const ri = this.rels.get(d.name.name);
        if (!ri) this.unknownRelation(d.pos, d.name, d.name.name);
        if (ri.role !== "state") this.fail(d.pos, d.name, `only state can be shared; ${d.name.name} is not state`);
        for (const c of ri.cols) this.flatColumn(d.pos, c, "shared columns", d.name);
        if (!d.to) return;
        const { viewer, col } = d.to;
        const c = ri.cols.find((x) => x.name.name === col.name);
        if (!c) this.fail(d.pos, col, `${d.name.name} has no column ${col.name}`);
        const vi = this.rels.get(viewer.name);
        if (!vi) this.unknownRelation(d.pos, viewer, viewer.name);
        if (vi.role !== "state") this.fail(d.pos, viewer, `the viewer ${viewer.name} must be state`);
        if (vi.cols.length !== 2 || vi.cols[0].ty.t !== "int" || !tyEq(vi.cols[1].ty, c.ty))
          this.fail(d.pos, viewer,
            `the viewer ${viewer.name} must have the columns (conn: int, ${col.name}: ${showTy(c.ty)}), naming a connection and what it sees`);
      });
    }
    for (const d of decls) if (d.d === "eventually") this.attempt(() => this.elabEventually(d));
    // a limit is a state relation's
    for (const d of decls) {
      if (d.d !== "limit") continue;
      this.attempt(() => {
        const ri = this.rels.get(d.name.name);
        if (!ri) this.fail(d.pos, d.name, `limit ${d.name.name}: there is no relation ${d.name.name}`);
        if (ri.role !== "state") this.fail(d.pos, d.name, `limit ${d.name.name}: only a state relation has a limit`);
      });
    }
    for (const d of decls) if (d.d === "net") this.attempt(() => this.netContract(d));
    // The compiler checks partitions last, after the proofs.
    const pe = partitionError(decls, decls.filter((d): d is RuleDecl => d.d === "rule"), this.rels, this.src);
    if (pe) this.attempt(() => this.fail(pe.pos, pe.span, pe.message));
  }

  /**
   * An instance [m] of a module ([use FILE as m with ...]): its state, views and
   * functions are the program's m.NAME (only those it exports can be named), its
   * relation parameters the relations the program gives, its constant parameters
   * functions m.NAME() of the values given; its inputs and outputs keep their names.
   * The module is checked on its own, with its parameters as declared; its errors
   * are shown at the use.
   */
  instance(m: Module, instances: Set<string>, paramChecks: (() => void)[]): void {
    const use = m.use;
    const as = use.as!;
    const args = use.args ?? [];
    const here = (msg: string) => this.attempt(() => this.fail(use.pos, use.fileSpan, `${use.file}: ${msg}`));
    this.attempt(() => {
      if (instances.has(as.name)) this.fail(use.pos, as, `there is already an instance called ${as.name}`);
    });
    instances.add(as.name);
    const decls = m.decls.flatMap((d) => (d.d === "page" ? d.rules : [d]));
    const from = { file: m.file, src: m.src };
    for (const d of decls) {
      const what =
        d.d === "rel" && d.via?.kind === "msg" ? "messages"
        : d.d === "serve" ? "a client"
        : d.d === "share" || (d.d === "rel" && d.via?.kind === "shared") ? "shared state"
        : d.d === "net" ? "requests to the network"
        : d.d === "extern" || (d.d === "rel" && d.port) ? "ports"
        : d.d === "widget" ? "widgets"
        : d.d === "rel" && d.stored ? "inputs from stored tables"
        : d.d === "enum" ? "enums (declare them in the program)"
        : d.d === "nominal" ? "newtypes and refinements (declare them in the program)"
        : d.d === "route" ? "routes (declare them in the program)"
        : undefined;
      if (what) here(`a module used as an instance (${as.name}) cannot declare ${what}`);
    }
    const c = new Checker(m.src);
    for (const [n, cs] of this.enums) c.enums.set(n, cs);
    for (const [n, u] of this.unions) c.unions.set(n, u);
    for (const [n, x] of this.nominals) c.nominals.set(n, x);
    for (const [n, t] of this.aliases) c.aliases.set(n, t);
    c.program(m.decls, m.modules);
    if (c.errors.length) here(c.errors[0].message);
    const params = decls.flatMap((d) => (d.d === "param" ? [d] : []));
    const consts = decls.flatMap((d) => (d.d === "paramConst" ? [d] : []));
    const exports = new Set(decls.flatMap((d) => (d.d === "export" ? d.names.map((n) => n.name) : [])));
    const paramNames = [...params, ...consts].map((p) => p.name.name);
    for (const a of args)
      if (!paramNames.includes(a.name.name))
        this.attempt(() =>
          this.fail(a.name.start, a.name,
            `module ${as.name} has no parameter ${a.name.name} (its parameters: ${paramNames.length ? paramNames.join(", ") : "none"})`));
    const given = (n: string) => args.find((a) => a.name.name === n);
    const showCols = (cols: Column[]) => cols.map((x) => `${x.name.name}: ${showTy(x.ty)}`).join(", ");
    for (const p of params) {
      const a = given(p.name.name);
      this.attempt(() => {
        if (!a)
          this.fail(use.pos, as,
            `${as.name} needs ${p.name.name} = RELATION (a relation of the program with the columns of param ${p.name.name})`);
        const e = a.e;
        if (e.k !== "var") this.fail(a.name.start, e, `parameter ${p.name.name} of ${as.name} is a relation: give its name`);
        // checked once the program's relations are known
        paramChecks.push(() => {
          const want = showCols(p.cols);
          const ri = this.rels.get(e.name);
          if (!ri)
            this.fail(a.name.start, e, `the module's parameter is ${e.name}, which the program does not declare (it needs ${e.name}(${want}))`);
          if (ri.cols.length !== p.cols.length || ri.cols.some((x, i) => !tyEq(x.ty, p.cols[i].ty)))
            this.fail(a.name.start, e, `the module's parameter ${e.name} must have the columns (${want}), but it has (${showCols(ri.cols)})`);
        });
      });
    }
    const qualified = (n: Name): Name => ({ ...n, name: `${as.name}.${n.name}` });
    for (const p of consts) {
      const a = given(p.name.name);
      const q = qualified(p.name);
      if (!a && !p.dflt) {
        here(`${as.name} needs ${p.name.name} = VALUE (param ${p.name.name} has no default)`);
        continue;
      }
      if (!exports.has(p.name.name)) {
        this.privateNames.add(q.name);
        continue;
      }
      const body = a ? a.e : p.dflt!;
      const decl: Decl & { d: "fn" } = { d: "fn", name: q, params: [], body, pos: p.pos, start: p.start, end: p.end };
      this.fns.set(q.name, { name: q, params: [], body, decl, ret: p.ty, fixed: true, imported: !a });
    }
    // what the module declares, as the program sees it
    for (const [n, ri] of c.rels) {
      if (paramNames.includes(n)) continue;
      if (ri.role === "state" || ri.role === "view") {
        const q = qualified(ri.name);
        if (exports.has(n)) this.rels.set(q.name, { ...ri, name: q, imported: true, from: ri.from ?? from });
        else this.privateNames.add(q.name);
      } else if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true, from: ri.from ?? from });
    }
    for (const [n, fi] of c.fns) {
      if (paramNames.includes(n)) continue;
      const q = qualified(fi.name);
      if (exports.has(n)) this.fns.set(q.name, { ...fi, name: q, imported: true, fixed: true, from: fi.from ?? from });
      else this.privateNames.add(q.name);
    }
    for (const [n, t] of c.aliases) if (!this.aliases.has(n)) this.aliases.set(n, t);
  }

  /** What the program's other files declare, as if the program used them ([self]: this file's declarations). */
  seed(self: Decl[]): void {
    for (const f of this.context!.files) {
      if (f.decls === self) continue;
      for (const [n, ri] of f.c.rels) if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true, from: ri.from ?? f.from });
      for (const [n, fi] of f.c.fns) if (!this.fns.has(n)) this.fns.set(n, { ...fi, imported: true, from: fi.from ?? f.from });
      for (const [n, cs] of f.c.enums) if (!this.enums.has(n)) this.enums.set(n, cs);
      for (const [n, u] of f.c.unions) if (!this.unions.has(n)) this.unions.set(n, u);
      for (const [n, x] of f.c.nominals) if (!this.nominals.has(n)) this.nominals.set(n, x);
      for (const [n, t] of f.c.aliases) if (!this.aliases.has(n)) this.aliases.set(n, t);
    }
  }

  /** Messages and shared relations hold only ints, strings and bools. */
  flatColumn(pos: number, c: { name: Name; ty: Ty }, what: string, at: Span = c.name): void {
    if (c.ty.t !== "int" && c.ty.t !== "str" && c.ty.t !== "bool")
      this.fail(pos, at, `${what} are int, str or bool; ${c.name.name} is a ${showTy(c.ty)}`);
  }
}

/** Whether [e] calls something whose name satisfies [p]. */
function mentions(e: Expr, p: (f: string) => boolean): boolean {
  const m = (x: Expr) => mentions(x, p);
  switch (e.k) {
    case "call": return p(e.f.name) || e.args.some(m);
    case "bin": return m(e.a) || m(e.b);
    case "let": return m(e.a) || m(e.b);
    case "un": case "proj": case "field": case "ok": case "err": return m(e.a);
    case "tuple": case "list": return e.es.some(m);
    case "record": return e.fs.some((f) => m(f.e));
    case "with": return m(e.a) || e.fs.some((f) => m(f.e));
    case "if": return m(e.c) || m(e.a) || m(e.b);
    case "stack": case "slot": return childExprs(e).some(m);
    case "fold": case "foldl": return m(e.l) || m(e.init) || m(e.body);
    case "match": return m(e.e) || m(e.none) || m(e.some);
    case "matchCases": return m(e.e) || e.cases.some((c) => m(c.body));
    default: return false;
  }
}

function paramEnv(params: Param[]): Env {
  return params.map((p) => [p.name.name, p.ty]);
}

/**
 * [type name = T.] across files: a module's names for types are its users' too. The
 * parser resolves a name declared earlier in the same file; what is left (a name from
 * a module) is resolved here, in every declaration's types and the types written in
 * expressions (nil<T>, none<T>, ok<T>(x)).
 */
export function resolveTypes(decls: Decl[], aliases: Map<string, Ty>, fail: (pos: number, span: Span, message: string) => never): Decl[] {
  if (!aliases.size) return decls;
  // where the type being resolved is
  let pos = 0, span: Span = FILE_START;
  const ty = (t: Ty): Ty => {
    let parts = 0;
    const go = (inside: string[], t: Ty): Ty => {
      if (++parts > MAX_TYPE_PARTS) fail(pos, span, `this type has more than ${MAX_TYPE_PARTS} parts with the types it names written out`);
      switch (t.t) {
        case "enum": {
          if (inside.includes(t.name)) fail(pos, span, `the type ${t.name} contains itself (${[...inside, t.name].join(" -> ")})`);
          const a = aliases.get(t.name);
          return a ? go([...inside, t.name], a) : t;
        }
        case "list": return { t: "list", elem: go(inside, t.elem) };
        case "opt": return { t: "opt", elem: go(inside, t.elem) };
        case "result": return { t: "result", ok: go(inside, t.ok), err: go(inside, t.err) };
        case "pair": return { t: "pair", a: go(inside, t.a), b: go(inside, t.b) };
        case "rec": return { t: "rec", fs: t.fs.map(([f, x]): [string, Ty] => [f, go(inside, x)]) };
        default: return t;
      }
    };
    return go([], t);
  };
  const tyOf = (e: Expr, t: Ty): Ty => { pos = e.pos; span = e; return ty(t); };
  const ex = (e: Expr): Expr => {
    switch (e.k) {
      case "stack": return { ...e, statements: mapStack(e.statements, ex), result: ex(e.result) };
      case "slot": return { ...e, index: ex(e.index) };
      case "call": return { ...e, args: e.args.map(ex) };
      case "bin": return { ...e, a: ex(e.a), b: ex(e.b) };
      case "un": case "proj": case "field": return { ...e, a: ex(e.a) };
      case "named": return { ...e, e: ex(e.e) };
      case "ok": case "err": return { ...e, ty: e.ty ? tyOf(e, e.ty) : undefined, a: ex(e.a) };
      case "tuple": case "list": return { ...e, es: e.es.map(ex) };
      case "nil": case "none": return { ...e, ty: e.ty ? tyOf(e, e.ty) : undefined };
      case "if": return { ...e, c: ex(e.c), a: ex(e.a), b: ex(e.b) };
      case "let": return { ...e, a: ex(e.a), b: ex(e.b) };
      case "fold": case "foldl": return { ...e, l: ex(e.l), init: ex(e.init), body: ex(e.body) };
      case "record": return { ...e, fs: e.fs.map((f) => ({ ...f, e: ex(f.e) })) };
      case "with": return { ...e, a: ex(e.a), fs: e.fs.map((f) => ({ ...f, e: ex(f.e) })) };
      case "match": return { ...e, e: ex(e.e), none: ex(e.none), some: ex(e.some) };
      case "matchCases": return { ...e, e: ex(e.e), cases: e.cases.map((c) => ({ ...c, body: ex(c.body) })) };
      default: return e;
    }
  };
  const lit = (l: Literal): Literal => {
    switch (l.l) {
      case "not": return { ...l, args: l.args.map(ex) };
      case "bind": case "some": case "ok": case "err": case "in": return { ...l, e: ex(l.e) };
      case "expr": return { ...l, e: ex(l.e) };
    }
  };
  const head = (h: Head): Head => ({ ...h, args: h.args.map(ex), agg: h.agg && ex(h.agg) });
  const cols = (cs: Column[]): Column[] => cs.map((c) => ({ ...c, ty: ty(c.ty) }));
  return decls.map((d): Decl => {
    pos = d.pos;
    span = nameOf(d);
    switch (d.d) {
      case "rel": return { ...d, cols: cols(d.cols) };
      case "rule": return { ...d, head: head(d.head), body: d.body.map(lit) };
      case "init": return { ...d, args: d.args.map(ex) };
      case "fn": return { ...d, params: d.params.map((p) => ({ ...p, ty: ty(p.ty) })), body: ex(d.body) };
      case "param": return { ...d, cols: cols(d.cols) };
      case "paramConst": return { ...d, ty: ty(d.ty), dflt: d.dflt && ex(d.dflt) };
      case "type": return { ...d, ty: ty(d.ty) };
      case "enum": return { ...d, cases: d.cases.map((c) => ({ ...c, fields: cols(c.fields) })) };
      case "nominal": return { ...d, base: ty(d.base), pred: d.pred && ex(d.pred) };
      case "route": return { ...d, segs: d.segs.map((s) => ("param" in s ? { ...s, ty: ty(s.ty) } : s)), form: cols(d.form) };
      case "prop": return { ...d, args: d.args.map(ex), rhs: ex(d.rhs) };
      default: return d;
    }
  });
}

/** The name a declaration declares, or all of it when it has none. */
const nameOf = (d: Decl): Span => ("name" in d && typeof d.name !== "string" ? d.name : d);

/** What a declaration declares, when a program may declare it again, and all it says of it. */
function repeatable(d: Decl): { what: string; says: unknown }[] {
  switch (d.d) {
    case "rel":
      if (d.via) return [];
      return [
        { what: d.name.name, says: [d.role, d.cols] },
        ...(d.port ? [{ what: `the port of ${d.name.name}`, says: d.port.name.name }] : []),
      ];
    case "fn": return [{ what: `fn ${d.name.name}`, says: [d.tparams ?? [], d.params, d.body] }];
    case "type": return [{ what: `type ${d.name.name}`, says: d.ty }];
    case "extern": return [{ what: `extern ${d.name.name}`, says: d.cmd }];
    case "share": return [{ what: `share ${d.name.name}`, says: d.to ?? null }];
    case "prefer": return [{ what: `prefer for ${d.name.name}`, says: d.kind }];
    case "transient": return [{ what: `transient ${d.name.name}`, says: true }];
    case "limit": return [{ what: `limit ${d.name.name}`, says: d.n }];
    default: return [];
  }
}

/**
 * The declarations of [all] that declare what an earlier one does: a module declares the
 * relations it reads, so the same declaration may come again (positions aside). Two that
 * differ would give one file's rules a meaning that file does not say. The end of the
 * compiler's expand_uses.
 */
function repeated<T extends { d: Decl }>(all: T[]): Map<Decl, { what: string; differs: boolean; first: T }> {
  const text = (x: unknown) => JSON.stringify(x, (k, v) => (k === "pos" || k === "start" || k === "end" ? undefined : v));
  const firsts = new Map<string, { says: unknown; first: T }>();
  const out = new Map<Decl, { what: string; differs: boolean; first: T }>();
  for (const x of all)
    for (const { what, says } of repeatable(x.d)) {
      const f = firsts.get(what);
      if (!f) firsts.set(what, { says, first: x });
      else if (!out.get(x.d)?.differs) out.set(x.d, { what, differs: text(f.says) !== text(says), first: f.first });
    }
  return out;
}

const twice = (what: string, where: string) =>
  `${what} is declared twice, and the two differ (the other is at ${where}): give one of them another name`;

/** "line:col", the way the compiler counts (columns in UTF-8 bytes). */
function at(src: string, pos: number): string {
  const line = src.lastIndexOf("\n", pos - 1) + 1;
  return `${src.slice(0, line).split("\n").length}:${new TextEncoder().encode(src.slice(line, pos)).length + 1}`;
}

/**
 * Two files of a program that declare one name differently: an error in this file ([self]) if one of
 * the two is here, else, for a program, at the [use] that brings the second.
 */
function differing(c: Checker, prog: Program, self: Decl[]): void {
  interface From extends Source { use?: Decl & { d: "use" } }
  const all: { d: Decl; from: From }[] = [];
  const visit = (ds: Decl[], from: From, ms: Module[]) => {
    for (const d of ds) {
      const m = d.d === "use" ? ms.find((x) => x.use === d) : undefined;
      if (!m) all.push({ d, from });
      // an instance's names are its own (m.NAME)
      else if (!m.use.as) visit(m.decls, { file: m.file, src: m.src, use: from.use ?? m.use }, m.modules);
    }
  };
  visit(prog.decls, { file: prog.file, src: prog.src }, prog.modules);
  const here = new Set(self);
  for (const [d, r] of repeated(all)) {
    const second = all.find((x) => x.d === d)!;
    if (!r.differs || r.first.from === second.from) continue;
    const other = here.has(d) || !here.has(r.first.d) ? r.first : second;
    const mine = here.has(d) ? d : here.has(r.first.d) ? r.first.d : prog.decls === self ? second.from.use : undefined;
    if (!mine) continue;
    const where = `${other.from.file ? `${other.from.file}:` : ""}${at(other.from.src, other.d.pos)}`;
    c.attempt(() => c.fail(mine.pos, mine.d === "use" ? mine.fileSpan : nameOf(mine), twice(r.what, where)));
  }
}

/** Strongly connected components (Tarjan); returns a component number per node. */
function scc(n: number, edges: { a: number; b: number }[]): number[] {
  const succ: number[][] = Array.from({ length: n }, () => []);
  for (const e of edges) succ[e.a].push(e.b);
  const index = new Array(n).fill(-1);
  const low = new Array(n).fill(0);
  const on = new Array(n).fill(false);
  const comp = new Array(n).fill(-1);
  const stack: number[] = [];
  let counter = 0;
  let ncomp = 0;
  const visit = (v: number) => {
    index[v] = low[v] = counter++;
    stack.push(v);
    on[v] = true;
    for (const w of succ[v]) {
      if (index[w] < 0) {
        visit(w);
        low[v] = Math.min(low[v], low[w]);
      } else if (on[w]) low[v] = Math.min(low[v], index[w]);
    }
    if (low[v] === index[v]) {
      for (;;) {
        const w = stack.pop()!;
        on[w] = false;
        comp[w] = ncomp;
        if (w === v) break;
      }
      ncomp++;
    }
  };
  for (let v = 0; v < n; v++) if (index[v] < 0) visit(v);
  return comp;
}

/** A [use]d module, parsed: its declarations and the modules it uses in turn. */
export interface Module {
  use: Decl & { d: "use" };
  /** Where it is, when it was read from a file. */
  file?: string;
  src: string;
  decls: Decl[];
  modules: Module[];
}

/**
 * The pages of a program and of the modules it uses, written out into rules (each page's
 * [rules] and [errors]), each part a tag names in its place: the compiler's expand_pages,
 * which runs once modules are merged, so a part may be declared in any file the program
 * uses. Returns the program's parts.
 */
export function expandPages(decls: Decl[], src: string, modules: Module[], file?: string): { parts: Map<string, PartInfo>; widgets: boolean } {
  // the program as the compiler merges it: a module's declarations where it is used
  const all: { d: Decl; from: Source }[] = [];
  const visit = (ds: Decl[], from: Source, ms: Module[]) => {
    for (const d of ds) {
      const m = d.d === "use" ? ms.find((x) => x.use === d) : undefined;
      if (m) visit(m.decls, { file: m.file, src: m.src }, m.modules);
      else all.push({ d, from });
    }
  };
  visit(decls, { file, src }, modules);
  const parts = new Map<string, PartInfo>();
  for (const { d, from } of all) {
    if (d.d !== "part") continue;
    const same = parts.get(d.name.name);
    // (a file read again for an instance)
    if (same && same.decl !== d && from.file && same.file === from.file && same.decl.pos === d.pos) continue;
    if (same) d.errors = [{ pos: d.pos, start: d.name.start, end: d.name.end, message: `there is already a part called ${d.name.name}` }];
    else parts.set(d.name.name, { decl: d, ...from });
  }
  // the names in a part that are not its variables: enum cases and constants
  const globals = new Set(all.flatMap(({ d }) => (d.d === "enum" ? d.cases.map((c) => c.name.name) : d.d === "paramConst" ? [d.name.name] : [])));
  const widgets = all.some(({ d }) => d.d === "widget");
  for (const { d, from } of all) {
    if (d.d !== "page") continue;
    const uses = new Map<string, PartUse>(
      [...parts].map(([n, p]): [string, PartUse] => [n, { params: p.decl.params.map((x) => x.name.name), items: p.decl.items, foreign: p.src !== from.src || p.file !== from.file }]));
    const r = templateRules(d.items, d.base, from.src, { parts: uses, widgets, isVar: (x) => x !== "_" && !globals.has(x) });
    d.rules = r.rules;
    d.errors = r.errors;
  }
  return { parts, widgets };
}

/**
 * What each file of a program declares. The compiler merges the files a program uses
 * into one program, so a module may name what another file of it declares (a relation
 * of the program, or of a module the program uses); each file is checked with these.
 */
interface Context {
  files: { decls: Decl[]; from: Source; c: Checker }[];
}

function declContext(prog: Program): Context {
  const files: Context["files"] = [];
  const add = (decls: Decl[], from: Source) => {
    const c = new Checker(from.src);
    c.program(decls, [], true);
    files.push({ decls, from, c });
  };
  add(prog.decls, { file: prog.file, src: prog.src });
  const visit = (ms: Module[]) => {
    for (const m of ms) {
      // an instance's names are its own (m.NAME)
      if (m.use.as) continue;
      add(m.decls, { file: m.file, src: m.src });
      visit(m.modules);
    }
  };
  visit(prog.modules);
  return { files };
}

/** A program: its declarations, text, file and the modules it uses. */
export interface Program {
  decls: Decl[];
  src: string;
  file?: string;
  modules: Module[];
}

/**
 * Checks [decls]. [user]: the program this file is a module of (whose modules include
 * it), so what the program's other files declare is known here, as the compiler knows it.
 */
export function check(decls: Decl[], src = "", modules: Module[] = [], file?: string, user?: Program): CheckResult {
  const prog = user ?? { decls, src, file, modules };
  const { parts, widgets } = expandPages(prog.decls, prog.src, prog.modules, prog.file);
  const c = new Checker(src);
  if (prog.modules.length) c.context = declContext(prog);
  differing(c, prog, decls);
  c.program(decls, modules);
  return {
    errors: c.errors, rels: c.rels, fns: c.fns, varTypes: c.varTypes, enums: c.enums, nominals: c.nominals, unions: c.unions, aliases: c.aliases,
    parts, widgets,
  };
}
