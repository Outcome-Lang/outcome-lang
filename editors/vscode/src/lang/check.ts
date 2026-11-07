// Type checking and the compiler's other checks: a port of runtime/lang/elab.ml,
// for instant feedback while typing.
//
// Messages and positions match the compiler's. The compiler stops at its first
// error; this keeps going, one declaration at a time, so its first error is the
// compiler's and the rest are a bonus. Proving properties (always, always next) and
// the verified checker itself are not ported: those come from running the real
// compiler (see olcheck.ts).

import { PAGE_RELS, pageSignature } from "./page";
import { partitionError } from "./partition";
import { BodyLit, alternatives, checkOneSided } from "./formulas";
import { Column, Decl, Expr, Head, Literal, Name, Param, Role, RuleDecl, Span, TBool, TInt, TStr, TUnit, Ty, showTy, tyEq, unchecked } from "./ast";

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
}

export interface FnInfo {
  name: Name;
  params: Param[];
  body: Expr;
  decl: Decl & { d: "fn" };
  /** Its result type, when its body type-checks. */
  ret?: Ty;
  /** Declared by a [use]d module (its positions are in that file). */
  imported?: boolean;
  /** Its result type is [ret], without looking at the body: a module's parameter, or a function of a module instance. */
  fixed?: boolean;
}

export interface CheckResult {
  errors: CheckError[];
  rels: Map<string, RelInfo>;
  fns: Map<string, FnInfo>;
  /** The type of each variable occurrence, by its start offset. */
  varTypes: Map<number, Ty>;
  /** Each enum and its cases. */
  enums: Map<string, string[]>;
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
  len: { sig: "len(s: str): int", doc: "The length of a string." },
  join: { sig: "join(parts: list<str>): str", doc: "Concatenates a list of strings. Use it instead of a `++` chain inside a fold." },
  int: {
    sig: "int(s: str): option<int>",
    doc: "Parses a decimal integer: `some(n)` only when `s` is `n`'s own decimal text (`show(n) == s`), otherwise `none`.",
  },
  length: { sig: "length(s: str): int", doc: "The number of characters (Unicode code points) of a string." },
  text: { sig: "text(s: str): html", doc: "Text as HTML: escaped, so it can only ever be text." },
  raw: { sig: "raw(s: str): html", doc: "Text that is HTML you trust, as it is." },
  some: { sig: "some(x)", doc: "An option that holds `x`. In a rule body, `some(x) = e` matches when `e` holds a value, and names it `x`." },
  starts_with: { sig: "starts_with(s: str, prefix: str): bool", doc: "Whether `s` starts with `prefix`." },
  chars: { sig: "chars(s: str): list<str>", doc: "The characters (bytes) of a string, in order." },
  lower: { sig: "lower(s: str): str", doc: "ASCII lower-casing." },
  upper: { sig: "upper(s: str): str", doc: "ASCII upper-casing." },
  slice: {
    sig: "slice(s: str, i: int, n: int): str",
    doc: "The bytes at positions `i` to `i + n - 1` that `s` has (positions from 0): out of range gives `\"\"`.",
  },
  slice_chars: {
    sig: "slice_chars(s: str, i: int, n: int): str",
    doc: "Like `slice`, counted in characters (code points, as `length` counts them); never cuts a character of valid UTF-8 in half.",
  },
  byte: { sig: "byte(s: str, i: int): int", doc: "The byte at position `i`, 0 to 255, or -1 if there is none." },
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
  collect: {
    sig: "collect(e)",
    doc: "Only as the last argument of a rule head: groups the body's solutions by the other head arguments and gives each group the sorted, duplicate-free list of `e` values. An empty group produces no fact.",
  },
  count: {
    sig: "count()",
    doc: "Only as the last argument of a rule head: the number of the body's solutions in each group of the other head arguments (an int). Without other head arguments, 0 when nothing matches.",
  },
  sum: {
    sig: "sum(e)",
    doc: "Only as the last argument of a rule head: the sum of the int `e` over the body's solutions in each group (each solution counts once, equal values too). Without other head arguments, 0 when nothing matches.",
  },
  min: { sig: "min(e)", doc: "Only as the last argument of a rule head: the least int `e` over the body's solutions in each group." },
  max: { sig: "max(e)", doc: "Only as the last argument of a rule head: the greatest int `e` over the body's solutions in each group." },
};

/** Builtins that are only aggregates in a rule head: a program may name its own functions so. */
export const AGGREGATES = ["count", "sum", "min", "max"];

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
    case "rec": return t.fs.some(([, x]) => hasTy(x, p));
    default: return false;
  }
};

interface RuleInfo {
  head: string;
  pos: number;
  span: { start: number; end: number };
  bodyRels: [string, boolean][];
  agg: boolean;
  generative: boolean;
}

class Checker {
  rels = new Map<string, RelInfo>();
  fns = new Map<string, FnInfo>();
  calling: string[] = [];
  varTypes = new Map<number, Ty>();
  errors: CheckError[] = [];
  /** Each enum and its cases. */
  enums = new Map<string, string[]>();
  /** Names of module instances that their module does not export (m.NAME). */
  privateNames = new Set<string>();
  private seen = new Set<string>();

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

  // ---------- expressions ----------

  want(t: Ty, got: Ty, what: Expr): void {
    if (!fits(what, got, t))
      this.fail(what.pos, what, `expected ${showTy(t)} here but this has type ${showTy(got)}${htmlHint(t, got)}`);
  }

  /** The enum a case belongs to. */
  enumOf(x: string): string | undefined {
    for (const [n, cs] of this.enums) if (cs.includes(x)) return n;
    return undefined;
  }

  /** Capitalized names are enum cases, never variables. */
  notACase(pos: number, span: Span, x: string): void {
    if (x !== "" && x[0] >= "A" && x[0] <= "Z" && !this.enumOf(x)) {
      const near = [...this.enums].find(([, cs]) => cs.some((y) => y.toLowerCase() === x.toLowerCase()));
      this.fail(pos, span,
        `${x} is not a case of any enum${near ? `; ${near[0]} has ${near[1].join(", ")}` : ""} (names that start with a capital letter are enum cases; variables start lower-case)`);
    }
  }

  /** A type a program writes: its enums must be declared. */
  checkTy(pos: number, span: Span, t: Ty): void {
    switch (t.t) {
      case "enum":
        if (!this.enums.has(t.name)) this.fail(pos, span, `unknown type ${t.name} (declare it: enum ${t.name} = A | B.)`);
        return;
      case "list": case "opt": this.checkTy(pos, span, t.elem); return;
      case "pair": this.checkTy(pos, span, t.a); this.checkTy(pos, span, t.b); return;
      case "rec": t.fs.forEach(([, x]) => this.checkTy(pos, span, x)); return;
    }
  }

  elab(env: Env, e: Expr): Ty {
    switch (e.k) {
      case "int": return TInt;
      case "str": return TStr;
      case "bool": return TBool;
      case "unit": return TUnit;
      case "var": {
        const en = this.enumOf(e.name);
        if (en) return { t: "enum", name: en };
        const t = lookup(env, e.name);
        if (!t) {
          this.notACase(e.pos, e, e.name);
          this.fail(e.pos, e, `unbound variable ${e.name}`);
        }
        this.varTypes.set(e.start, t);
        return t;
      }
      case "wild": this.fail(e.pos, e, "_ can only be an argument of a relation");
      case "record": {
        const fs = e.fs.map((f): [string, Ty] => [f.name.name, this.elab(env, f.e)]);
        return { t: "rec", fs };
      }
      case "field": {
        const ta = this.elab(env, e.a);
        if (ta.t !== "rec") this.fail(e.pos, e.f, `only records have fields, but this is a ${showTy(ta)}`);
        const f = ta.fs.find(([g]) => g === e.f.name);
        if (!f) this.fail(e.pos, e.f, `${showTy(ta)} has no field ${e.f.name} (its fields: ${ta.fs.map(([g]) => g).join(", ")})`);
        return f[1];
      }
      case "none":
        this.checkTy(e.pos, e, e.ty);
        return { t: "opt", elem: e.ty };
      case "match": {
        const tx = this.elab(env, e.e);
        if (tx.t !== "opt") this.fail(e.e.pos, e.e, `match needs an option, but this is a ${showTy(tx)}`);
        const ta = this.elab(env, e.none);
        this.varTypes.set(e.x.start, tx.elem);
        const tb = this.elab([[e.x.name, tx.elem], ...env], e.some);
        if (!tyEq(ta, tb))
          this.fail(e.some.pos, e.some, `the cases of a match must have one type, but none gives ${showTy(ta)} and some gives ${showTy(tb)}`);
        return ta;
      }
      case "un": {
        if (e.op === "!") { this.want(TBool, this.elab(env, e.a), e.a); return TBool; }
        if (e.op === "-") { this.want(TInt, this.elab(env, e.a), e.a); return TInt; }
        if (e.op === "not")
          this.fail(e.pos, e, "not is for facts in a rule body (not fact(...), or not (a(x), b(x))); in an expression write !(condition)");
        this.fail(e.pos, e, `unknown operator ${e.op}`);
      }
      case "bin": {
        const ta = this.elab(env, e.a);
        const tb = this.elab(env, e.b);
        const both = (t: Ty) => { this.want(t, ta, e.a); this.want(t, tb, e.b); };
        switch (e.op) {
          case "+": case "-": case "*": case "/": case "%": both(TInt); return TInt;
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
          case "==": case "!=":
            if (!tyEq(ta, tb)) this.fail(e.pos, e, `cannot compare a ${showTy(ta)} with a ${showTy(tb)}`);
            return TBool;
          case "::":
            if (!tyEq(tb, { t: "list", elem: ta }))
              this.fail(e.b.pos, e.b, `the tail of :: must be a list<${showTy(ta)}>, but this is a ${showTy(tb)}`);
            return tb;
          case "<": case "<=": case ">": case ">=": both(TInt); return TBool;
        }
        this.fail(e.pos, e, `unknown operator ${e.op}`);
      }
      case "tuple": {
        const ts = e.es.map((a) => this.elab(env, a));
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
        const ts = e.es.map((a) => this.elab(env, a));
        const t = ts[0];
        ts.forEach((t2, i) => {
          if (!tyEq(t2, t))
            this.fail(e.es[i].pos, e.es[i], `list elements must all be ${showTy(t)}, but this one is ${showTy(t2)}`);
        });
        return { t: "list", elem: t };
      }
      case "nil": return { t: "list", elem: e.ty };
      case "if": {
        this.want(TBool, this.elab(env, e.c), e.c);
        const ta = this.elab(env, e.a);
        const tb = this.elab(env, e.b);
        // the branches have one type; a literal branch beside an html one is html
        const t = fits(e.b, tb, ta) ? ta : fits(e.a, ta, tb) ? tb : ta;
        this.want(t, tb, e.b);
        this.want(t, ta, e.a);
        return t;
      }
      case "let": {
        const ta = this.elab(env, e.a);
        this.varTypes.set(e.x.start, ta);
        return this.elab([[e.x.name, ta], ...env], e.b);
      }
      case "fold": {
        const tl = this.elab(env, e.l);
        if (tl.t !== "list") this.fail(e.l.pos, e.l, `fold needs a list, but this is a ${showTy(tl)}`);
        const ti = this.elab(env, e.init);
        this.varTypes.set(e.x.start, tl.elem);
        this.varTypes.set(e.acc.start, ti);
        this.want(ti, this.elab([[e.x.name, tl.elem], [e.acc.name, ti], ...env], e.body), e.body);
        return ti;
      }
      case "call": return this.elabCall(env, e);
    }
  }

  elabCall(env: Env, e: Expr & { k: "call" }): Ty {
    const f = e.f.name;
    const args = e.args;
    const arity = (n: number) => {
      if (args.length !== n)
        this.fail(e.pos, e, `${f} takes ${n} argument${n === 1 ? "" : "s"} but ${args.length} were given`);
    };
    const arg = (i: number, t: Ty) => {
      const a = args[i];
      const ta = this.elab(env, a);
      if (!fits(a, ta, t)) this.fail(a.pos, a, `${f} expects a ${showTy(t)} here but this is a ${showTy(ta)}${htmlHint(t, ta)}`);
    };
    switch (f) {
      case "show": arity(1); arg(0, TInt); return TStr;
      case "escape": arity(1); arg(0, TStr); return TStr;
      case "len": arity(1); arg(0, TStr); return TInt;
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
      case "some": arity(1); return { t: "opt", elem: this.elab(env, args[0]) };
      case "starts_with": arity(2); arg(0, TStr); arg(1, TStr); return TBool;
      case "chars": arity(1); arg(0, TStr); return { t: "list", elem: TStr };
      case "lower": arity(1); arg(0, TStr); return TStr;
      case "upper": arity(1); arg(0, TStr); return TStr;
      case "length": arity(1); arg(0, TStr); return TInt;
      case "slice": arity(3); arg(0, TStr); arg(1, TInt); arg(2, TInt); return TStr;
      case "slice_chars": arity(3); arg(0, TStr); arg(1, TInt); arg(2, TInt); return TStr;
      case "byte": arity(2); arg(0, TStr); arg(1, TInt); return TInt;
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
        if (tl.t !== "list") this.fail(args[0].pos, args[0], `rev takes a list, but this is a ${showTy(tl)}`);
        return tl;
      }
      case "collect": this.fail(e.pos, e, "collect(...) can only be the last argument of a rule head");
    }
    this.privateName(e.pos, e.f);
    if (this.rels.has(f))
      this.fail(e.pos, e, `${f} is a relation; relations can only appear as literals in a rule body`);
    const fn = this.fns.get(f);
    if (!fn) this.fail(e.pos, e.f, `unknown function ${f}`);
    if (this.calling.includes(f)) this.fail(e.pos, e, `function ${f} calls itself; functions cannot recurse`);
    arity(fn.params.length);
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

  relInfo(name: Name, pos: number): RelInfo {
    this.privateName(pos, name);
    const ri = this.rels.get(name.name);
    if (!ri) this.fail(pos, name, `unknown relation ${name.name}`);
    return ri;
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
            if (this.enumOf(a.name)) {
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
            // An expression argument: computed first, then joined on.
            const ta = this.elab(env0, a);
            if (!fits(a, ta, t))
              this.fail(a.pos, a, `column ${cn.name} of ${rel.name} is a ${showTy(t)}, but this is a ${showTy(ta)}${htmlHint(t, ta)}`);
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
      } else if (l.l === "some") {
        // some(x) = e: no solution when e is none
        this.notACase(l.pos, l.x, l.x.name);
        const t = this.elab(env, l.e);
        if (t.t !== "opt") this.fail(l.pos, l, `some(x) = e needs an option, but this is a ${showTy(t)}`);
        if (lookup(env, l.x.name)) this.fail(l.pos, l.x, `${l.x.name} is already bound; some(x) = e names a new variable`);
        binds = true;
        env = [[l.x.name, t.elem], ...env];
        this.varTypes.set(l.x.start, t.elem);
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
    const isRel = (f: string) => this.rels.has(f);
    const alts = alternatives(lits, isRel, (p, sp, m) => this.fail(p, sp, m));
    checkOneSided(alts, h.agg ? [...h.args, h.agg] : h.args, isRel, (x) => !!this.enumOf(x), (p, sp, m) => this.fail(p, sp, m));
    const bodies = alts.map((alt) => this.elabBody(alt));
    const bodyRels = bodies.flatMap((b) => b.bodyRels);
    const binds = bodies.some((b) => b.binds);
    const ncols = ri.cols.length;
    const copies = h.args.every((a) => a.k === "var" || a.k === "int" || a.k === "str" || a.k === "bool" || a.k === "unit");
    const agg = !!h.aggCall;
    const info = { head: n, pos: h.pos, span: h.name, bodyRels, agg, generative: !copies || binds || agg };
    for (const { env } of bodies) this.checkHead(h, ri, env, onlyCols);
    return info;
  }

  checkHead(h: Head, ri: RelInfo, env: Env, onlyCols?: number[]): void {
    const n = h.name.name;
    const ncols = ri.cols.length;
    const args = (cols: RelInfo["cols"]) =>
      cols.forEach(({ name: cn, ty: t }, i) => {
        // [delete R(k, _)]: only its key columns are written
        if (onlyCols && !onlyCols.includes(i)) return;
        const a = h.args[i];
        const ta = this.elab(env, a);
        if (!fits(a, ta, t)) this.fail(a.pos, a, `column ${cn.name} of ${n} is a ${showTy(t)}, but this is a ${showTy(ta)}${htmlHint(t, ta)}`);
      });
    if (!h.aggCall) {
      if (h.args.length !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length}`);
      args(ri.cols);
    } else if (h.aggKind !== "collect") {
      // count(), sum(e), min(e), max(e): an int, over every solution of the body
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
      if (!tyEq(last.ty, { t: "list", elem: ta }))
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
    switch (e.k) {
      case "call": return this.rels.has(e.f.name) || e.args.some((a) => this.mentionsRel(a));
      case "bin": return this.mentionsRel(e.a) || this.mentionsRel(e.b);
      case "let": return this.mentionsRel(e.a) || this.mentionsRel(e.b);
      case "un": case "proj": case "field": return this.mentionsRel(e.a);
      case "tuple": case "list": return e.es.some((a) => this.mentionsRel(a));
      case "record": return e.fs.some((f) => this.mentionsRel(f.e));
      case "if": return this.mentionsRel(e.c) || this.mentionsRel(e.a) || this.mentionsRel(e.b);
      case "fold": return this.mentionsRel(e.l) || this.mentionsRel(e.init) || this.mentionsRel(e.body);
      case "match": return this.mentionsRel(e.e) || this.mentionsRel(e.none) || this.mentionsRel(e.some);
      default: return false;
    }
  }

  elabProp(d: Decl & { d: "prop" }): void {
    const ri = this.relInfo(d.rel, d.pos);
    const r = d.rel.name;
    if (ri.role === "input" && ri.decl.via?.kind !== "shared" && !ri.decl.port?.incoming && !ri.decl.stored)
      this.fail(d.pos, d.rel,
        `${r} is an input: the platform produces it, and what is known about it is what the platform proves (ol check lists it); a program cannot add assumptions`);
    if (d.args.length !== ri.cols.length)
      this.fail(d.pos, d.rel, `${r} has ${ri.cols.length} columns but the property names ${d.args.length}`);
    const names = d.args.map((a, i) => {
      if (a.k === "var") return a.name;
      if (a.k === "wild") return `%w${i}`;
      this.fail(a.pos, a, `name the columns of ${r} with variables (or _); conditions go after =>`);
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
        const t = this.elab(env, e);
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
    d.args.forEach((a, i) => {
      if (a.k === "var" && !lookup(env, a.name)) {
        env.unshift([a.name, ri.cols[i].ty]);
        this.varTypes.set(a.start, ri.cols[i].ty);
      }
    });
    d.args.forEach((a, i) => {
      if (a.k === "var" || a.k === "wild") return;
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
    if (d.trig && !trigOk(d.trig.name))
      this.fail(d.pos, d.trig, `${d.trig.name} must be an input with one column, the tick (rid: int)`);
  }

  colIndex(rel: Name, col: Name, pos: number): void {
    const ri = this.relInfo(rel, pos);
    if (!ri.cols.some((c) => c.name.name === col.name)) this.fail(pos, col, `${rel.name} has no column ${col.name}`);
  }

  // ---------- programs ----------

  program(decls: Decl[], modules: Module[] = []): void {
    // enums first: types name them
    for (const d of decls) {
      if (d.d !== "enum") continue;
      this.attempt(() => {
        if (this.enums.has(d.name.name)) this.fail(d.pos, d.name, `enum ${d.name.name} is declared twice`);
        d.cases.forEach((x, i) => {
          const other = this.enumOf(x.name);
          if (other) this.fail(d.pos, x, `${x.name} is already a case of enum ${other}`);
          if (d.cases.slice(0, i).some((y) => y.name === x.name)) this.fail(d.pos, x, `${x.name} is named twice`);
        });
        this.enums.set(d.name.name, d.cases.map((x) => x.name));
      });
    }
    // what [use]d modules declare (their own errors are shown where they are)
    for (const m of modules) {
      if (m.use.as) continue;
      const c = new Checker(m.src);
      c.program(m.decls.flatMap((d) => (d.d === "page" ? d.rules : [d])), m.modules);
      if (c.errors.length)
        this.attempt(() => this.fail(m.use.pos, m.use.fileSpan, `${m.use.file}: ${c.errors[0].message}`));
      if (m.decls.some((d) => d.d === "param" || d.d === "paramConst" || d.d === "export"))
        this.attempt(() =>
          this.fail(m.use.pos, m.use.fileSpan, `${m.use.file} has parameters: use it as an instance (use ${JSON.stringify(m.use.file)} as NAME with ...)`));
      for (const [n, ri] of c.rels) if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true });
      for (const [n, fi] of c.fns) if (!this.fns.has(n)) this.fns.set(n, { ...fi, imported: true });
      for (const [n, cs] of c.enums) if (!this.enums.has(n)) this.enums.set(n, cs);
    }
    // module instances: [use FILE as m with ...]
    const instances = new Set<string>();
    const paramChecks: (() => void)[] = [];
    for (const m of modules) if (m.use.as) this.instance(m, instances, paramChecks);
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
    // and with [reply json(...)] its JSON fields as the input NAME_data
    const netRels = decls.flatMap((d): (Decl & { d: "rel" })[] => {
      if (d.d !== "net") return [];
      const free = d.fields.flatMap((f): Column[] => (f.ty ? [{ name: f.name, ty: f.ty }] : []));
      const imp = (c: string, ty: Ty): Column => ({ name: { name: c, start: d.name.start, end: d.name.end }, ty, implicit: true });
      const span = { pos: d.pos, start: d.start, end: d.end };
      const reply = { name: d.name.name + "_reply", start: d.name.start, end: d.name.end };
      const data = { name: d.name.name + "_data", start: d.name.start, end: d.name.end };
      const out: (Decl & { d: "rel" })[] = [
        { d: "rel", role: "output", name: d.name, cols: [imp("rid", TInt), ...free], ...span },
        { d: "rel", role: "input", name: reply, cols: [imp("rid", TInt), ...free, imp("status", TInt), imp("body", TStr)], ...span },
      ];
      if (d.reply)
        out.push({ d: "rel", role: "input", name: data, cols: [imp("rid", TInt), ...free, ...d.reply.fields.map((f) => ({ name: f.name, ty: f.ty }))], ...span });
      return out;
    });
    for (const d of decls) {
      if (d.d !== "net") continue;
      for (const f of d.fields) {
        this.attempt(() => {
          if (["rid", "status", "body"].includes(f.name.name))
            this.fail(f.name.start, f.name, "a request's fields cannot be called rid, status or body (its reply has those)");
          if (f.ty && f.ty.t !== "int" && f.ty.t !== "str" && f.ty.t !== "bool")
            this.fail(f.name.start, f.name, `a request's fields are int, str or bool; ${f.name.name} is a ${showTy(f.ty)}`);
        });
      }
      const reply = d.reply;
      if (!reply) continue;
      const data = d.name.name + "_data";
      reply.fields.forEach((f, i) => {
        this.attempt(() => {
          if (f.name.name === "rid" || d.fields.some((g) => g.ty && g.name.name === f.name.name))
            this.fail(reply.pos, f.name, `the reply's field ${f.name.name} has the name of a column of ${data} (rid, or a request field)`);
          if (f.ty.t !== "int" && f.ty.t !== "str" && f.ty.t !== "bool")
            this.fail(reply.pos, f.name, `a reply's JSON fields are int, str or bool; ${f.name.name} is a ${showTy(f.ty)}`);
          if (reply.fields.slice(0, i).some((g) => g.name.name === f.name.name))
            this.fail(reply.pos, f.name, `the reply names ${f.name.name} twice`);
        });
      });
    }
    // in a module: its relation parameters are relations it reads
    const paramRels = decls.flatMap((d): (Decl & { d: "rel" })[] =>
      d.d === "param" ? [{ d: "rel", role: "input", name: d.name, cols: d.cols, pos: d.pos, start: d.start, end: d.end }] : []);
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
          if (d.role === "input" && hasTy(c.ty, (t) => t.t === "enum"))
            this.fail(d.pos, c.name,
              `${d.name.name} is an input, so its column ${c.name.name} cannot be an enum (${showTy(c.ty)}): inputs come from outside the program`);
          if (d.role === "input" && hasTy(c.ty, (t) => t.t === "html"))
            this.fail(d.pos, c.name,
              `${d.name.name} is an input, so its column ${c.name.name} cannot be html: its text comes from outside, unescaped (make html of it with text(...))`);
        }
      });
    }
    // the relations given to module instances have the columns their modules expect
    for (const f of paramChecks) this.attempt(f);
    // an input that reads a stored table, when the database is migrated
    for (const d of decls) {
      if (d.d !== "rel" || !d.stored) continue;
      const table = d.stored.table;
      if (decls.some((e) => e.d === "rel" && e !== d && e.stored?.table.name === table.name))
        this.attempt(() => this.fail(d.pos, table, `two inputs read the stored table ${table.name}`));
    }
    for (const d of decls) {
      if (d.d === "fn" && (!this.fns.has(d.name.name) || this.fns.get(d.name.name)!.imported))
        this.fns.set(d.name.name, { name: d.name, params: d.params, body: d.body, decl: d });
      if (d.d === "fn") for (const p of d.params) this.attempt(() => this.checkTy(d.pos, p.name, p.ty));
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
    for (const d of decls) {
      if (d.d !== "fn") continue;
      for (const p of d.params) this.varTypes.set(p.name.start, p.ty);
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
    // change, delete, add and keep: the usual next rules of a state relation with a key
    const keyCols = (r: string): Name[] | undefined => {
      for (const d of decls.map(unchecked)) if (d.d === "key" && d.name.name === r) return d.cols;
      return undefined;
    };
    const keyIndexes = (r: Name, pos: number, nargs?: number): number[] => {
      const ri = this.rels.get(r.name);
      if (!ri || ri.role !== "state") this.fail(pos, r, `${r.name} is not a state relation`);
      if (nargs !== undefined && nargs !== ri.cols.length) this.fail(pos, r, `${r.name} has ${ri.cols.length} columns`);
      const ks = keyCols(r.name);
      if (!ks) this.fail(pos, r, `change, delete, add and keep need a key of ${r.name}: declare one (key ${r.name}(...).)`);
      return ks.map((k) => {
        const i = ri.cols.findIndex((c) => c.name.name === k.name);
        if (i < 0) this.fail(pos, k, `${r.name} has no column ${k.name}`);
        return i;
      });
    };
    for (const d of decls) if (d.d === "keep") this.attempt(() => keyIndexes(d.name, d.pos));
    const nowRules: RuleInfo[] = [];
    for (const d of decls) {
      if (d.d !== "rule" || ruleUnread(d)) continue;
      let only: number[] | undefined;
      if (d.update) {
        const u = d.update;
        const ks = this.attempt(() => keyIndexes(d.head.name, d.head.pos, d.head.args.length + (d.head.aggCall ? 1 : 0)));
        if (!ks) continue;
        if (u.kind === "delete") only = ks;
      }
      const info = this.attempt(() => this.elabRule(d.next, d.head, d.body, d, only));
      if (info && !d.next) nowRules.push(info);
    }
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
    for (const d of decls)
      if (d.d === "checked" && d.inner.d !== "key" && d.inner.d !== "answers")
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
      if (d.d === "prop") this.attempt(() => this.elabProp(d));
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
        if (!ri) this.fail(d.pos, d.name, `unknown relation ${d.name.name}`);
        if (ri.role !== "state") this.fail(d.pos, d.name, `only state can be shared; ${d.name.name} is not state`);
        for (const c of ri.cols) this.flatColumn(d.pos, c, "shared columns", d.name);
        if (!d.to) return;
        const { viewer, col } = d.to;
        const c = ri.cols.find((x) => x.name.name === col.name);
        if (!c) this.fail(d.pos, col, `${d.name.name} has no column ${col.name}`);
        const vi = this.rels.get(viewer.name);
        if (!vi) this.fail(d.pos, viewer, `unknown relation ${viewer.name}`);
        if (vi.role !== "state") this.fail(d.pos, viewer, `the viewer ${viewer.name} must be state`);
        if (vi.cols.length !== 2 || vi.cols[0].ty.t !== "int" || !tyEq(vi.cols[1].ty, c.ty))
          this.fail(d.pos, viewer,
            `the viewer ${viewer.name} must have the columns (conn: int, ${col.name}: ${showTy(c.ty)}), naming a connection and what it sees`);
      });
    }
    for (const d of decls) if (d.d === "eventually") this.attempt(() => this.elabEventually(d));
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
        : undefined;
      if (what) here(`a module used as an instance (${as.name}) cannot declare ${what}`);
    }
    const c = new Checker(m.src);
    for (const [n, cs] of this.enums) c.enums.set(n, cs);
    c.program(decls, m.modules);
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
        if (exports.has(n)) this.rels.set(q.name, { ...ri, name: q, imported: true });
        else this.privateNames.add(q.name);
      } else if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true });
    }
    for (const [n, fi] of c.fns) {
      if (paramNames.includes(n)) continue;
      const q = qualified(fi.name);
      if (exports.has(n)) this.fns.set(q.name, { ...fi, name: q, imported: true, fixed: true });
      else this.privateNames.add(q.name);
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
    case "un": case "proj": case "field": return m(e.a);
    case "tuple": case "list": return e.es.some(m);
    case "record": return e.fs.some((f) => m(f.e));
    case "if": return m(e.c) || m(e.a) || m(e.b);
    case "fold": return m(e.l) || m(e.init) || m(e.body);
    case "match": return m(e.e) || m(e.none) || m(e.some);
    default: return false;
  }
}

function paramEnv(params: Param[]): Env {
  return params.map((p) => [p.name.name, p.ty]);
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
  src: string;
  decls: Decl[];
  modules: Module[];
}

export function check(decls: Decl[], src = "", modules: Module[] = []): CheckResult {
  const c = new Checker(src);
  // a page is its rules
  c.program(decls.flatMap((d) => (d.d === "page" ? d.rules : [d])), modules);
  return { errors: c.errors, rels: c.rels, fns: c.fns, varTypes: c.varTypes, enums: c.enums };
}
