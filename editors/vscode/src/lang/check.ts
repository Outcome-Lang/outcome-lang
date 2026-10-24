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
}

export interface CheckResult {
  errors: CheckError[];
  rels: Map<string, RelInfo>;
  fns: Map<string, FnInfo>;
  /** The type of each variable occurrence, by its start offset. */
  varTypes: Map<number, Ty>;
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
  int: { sig: "int(s: str): int", doc: "Parses a decimal integer." },
  starts_with: { sig: "starts_with(s: str, prefix: str): bool", doc: "Whether `s` starts with `prefix`." },
  chars: { sig: "chars(s: str): list<str>", doc: "The characters (bytes) of a string, in order." },
  lower: { sig: "lower(s: str): str", doc: "ASCII lower-casing." },
  upper: { sig: "upper(s: str): str", doc: "ASCII upper-casing." },
  collect: {
    sig: "collect(e)",
    doc: "Only as the last argument of a rule head: groups the body's solutions by the other head arguments and gives each group the sorted, duplicate-free list of `e` values. An empty group produces no fact.",
  },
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
    if (!tyEq(t, got)) this.fail(what.pos, what, `expected ${showTy(t)} here but this has type ${showTy(got)}`);
  }

  elab(env: Env, e: Expr): Ty {
    switch (e.k) {
      case "int": return TInt;
      case "str": return TStr;
      case "bool": return TBool;
      case "unit": return TUnit;
      case "var": {
        const t = lookup(env, e.name);
        if (!t) this.fail(e.pos, e, `unbound variable ${e.name}`);
        this.varTypes.set(e.start, t);
        return t;
      }
      case "wild": this.fail(e.pos, e, "_ can only be an argument of a relation");
      case "un": {
        if (e.op === "!") { this.want(TBool, this.elab(env, e.a), e.a); return TBool; }
        if (e.op === "-") { this.want(TInt, this.elab(env, e.a), e.a); return TInt; }
        this.fail(e.pos, e, `unknown operator ${e.op}`);
      }
      case "bin": {
        const ta = this.elab(env, e.a);
        const tb = this.elab(env, e.b);
        const both = (t: Ty) => { this.want(t, ta, e.a); this.want(t, tb, e.b); };
        switch (e.op) {
          case "+": case "-": case "*": case "/": case "%": both(TInt); return TInt;
          case "++": both(TStr); return TStr;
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
        this.want(ta, this.elab(env, e.b), e.b);
        return ta;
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
      if (!tyEq(ta, t)) this.fail(a.pos, a, `${f} expects a ${showTy(t)} here but this is a ${showTy(ta)}`);
    };
    switch (f) {
      case "show": arity(1); arg(0, TInt); return TStr;
      case "escape": arity(1); arg(0, TStr); return TStr;
      case "len": arity(1); arg(0, TStr); return TInt;
      case "join": arity(1); arg(0, { t: "list", elem: TStr }); return TStr;
      case "int": arity(1); arg(0, TStr); return TInt;
      case "starts_with": arity(2); arg(0, TStr); arg(1, TStr); return TBool;
      case "chars": arity(1); arg(0, TStr); return { t: "list", elem: TStr };
      case "lower": arity(1); arg(0, TStr); return TStr;
      case "upper": arity(1); arg(0, TStr); return TStr;
      case "collect": this.fail(e.pos, e, "collect(...) can only be the last argument of a rule head");
    }
    if (this.rels.has(f))
      this.fail(e.pos, e, `${f} is a relation; relations can only appear as literals in a rule body`);
    const fn = this.fns.get(f);
    if (!fn) this.fail(e.pos, e.f, `unknown function ${f}`);
    if (this.calling.includes(f)) this.fail(e.pos, e, `function ${f} calls itself; functions cannot recurse`);
    arity(fn.params.length);
    fn.params.forEach((p, i) => arg(i, p.ty));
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
    if (!tyEq(t2, t)) this.fail(e.pos, e, `expected ${showTy(t)} here but this has type ${showTy(t2)}`);
  }

  // ---------- rule bodies ----------

  relInfo(name: Name, pos: number): RelInfo {
    const ri = this.rels.get(name.name);
    if (!ri) this.fail(pos, name, `unknown relation ${name.name}`);
    return ri;
  }

  elabBody(lits: Literal[]): { env: Env; bodyRels: [string, boolean][]; binds: boolean } {
    let env: Env = [];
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
            const t2 = lookup(env, a.name);
            if (t2) {
              if (!tyEq(t2, t))
                this.fail(a.pos, a, `${a.name} is a ${showTy(t2)}, but column ${cn.name} of ${rel.name} is a ${showTy(t)}`);
            } else {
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
            // An expression argument: computed first, then joined on.
            const ta = this.elab(env0, a);
            if (!tyEq(ta, t))
              this.fail(a.pos, a, `column ${cn.name} of ${rel.name} is a ${showTy(t)}, but this is a ${showTy(ta)}`);
            binds = true;
          }
        }
      });
      bodyRels.push([rel.name, negated]);
    };
    for (const l of lits) {
      if (l.l === "not") {
        atomArgs(l.rel, l.args, l.pos, true, l);
      } else if (l.l === "bind") {
        const t = this.elab(env, l.e);
        const t2 = lookup(env, l.x.name);
        if (t2) {
          if (!tyEq(t, t2)) this.fail(l.pos, l, `${l.x.name} is a ${showTy(t2)} but is compared with a ${showTy(t)}`);
          this.varTypes.set(l.x.start, t2);
        } else {
          binds = true;
          env = [[l.x.name, t], ...env];
          this.varTypes.set(l.x.start, t);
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

  elabRule(next: boolean, h: Head, lits: Literal[], span: { start: number; end: number }): RuleInfo {
    const ri = this.relInfo(h.name, h.pos);
    const role = ri.role;
    const n = h.name.name;
    if (!((!next && (role === "view" || role === "output")) || (next && role === "state"))) {
      if (!next && role === "state") this.fail(h.pos, h.name, `${n} is state; rules that change it start with 'next'`);
      if (role === "input") this.fail(h.pos, h.name, `${n} is an input; only the platform provides its facts`);
      this.fail(h.pos, h.name, `'next' rules can only write state, and ${n} is not state`);
    }
    const { env, bodyRels, binds } = this.elabBody(lits);
    const ncols = ri.cols.length;
    const args = (cols: RelInfo["cols"]) =>
      cols.forEach(({ name: cn, ty: t }, i) => {
        const a = h.args[i];
        const ta = this.elab(env, a);
        if (!tyEq(ta, t)) this.fail(a.pos, a, `column ${cn.name} of ${n} is a ${showTy(t)}, but this is a ${showTy(ta)}`);
      });
    const copies = h.args.every((a) => a.k === "var" || a.k === "int" || a.k === "str" || a.k === "bool" || a.k === "unit");
    const info = { head: n, pos: h.pos, span: h.name, bodyRels, agg: !!h.agg, generative: !copies || binds || !!h.agg };
    if (!h.agg) {
      if (h.args.length !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length}`);
      args(ri.cols);
    } else {
      if (h.args.length + 1 !== ncols) this.fail(h.pos, h.name, `${n} has ${ncols} columns but the head gives ${h.args.length + 1}`);
      const last = ri.cols[ncols - 1];
      const ta = this.elab(env, h.agg);
      if (!tyEq(last.ty, { t: "list", elem: ta }))
        this.fail(h.agg.pos, h.agg,
          `collect gives a list<${showTy(ta)}>, but column ${last.name.name} of ${n} is a ${showTy(last.ty)}`);
      args(ri.cols.slice(0, ncols - 1));
    }
    return info;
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
      case "un": case "proj": return this.mentionsRel(e.a);
      case "tuple": case "list": return e.es.some((a) => this.mentionsRel(a));
      case "if": return this.mentionsRel(e.c) || this.mentionsRel(e.a) || this.mentionsRel(e.b);
      case "fold": return this.mentionsRel(e.l) || this.mentionsRel(e.init) || this.mentionsRel(e.body);
      default: return false;
    }
  }

  elabProp(d: Decl & { d: "prop" }): void {
    const ri = this.relInfo(d.rel, d.pos);
    const r = d.rel.name;
    if (ri.role === "input" && ri.decl.via?.kind !== "shared" && !ri.decl.port?.incoming)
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
          if (a.k === "var") {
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
    if (d.trig && !trigOk(d.trig.name))
      this.fail(d.pos, d.trig, `${d.trig.name} must be an input with one column, the tick (rid: int)`);
  }

  colIndex(rel: Name, col: Name, pos: number): void {
    const ri = this.relInfo(rel, pos);
    if (!ri.cols.some((c) => c.name.name === col.name)) this.fail(pos, col, `${rel.name} has no column ${col.name}`);
  }

  // ---------- programs ----------

  program(decls: Decl[], modules: Module[] = []): void {
    // what [use]d modules declare (their own errors are shown where they are)
    for (const m of modules) {
      const c = new Checker(m.src);
      c.program(m.decls.flatMap((d) => (d.d === "page" ? d.rules : [d])), m.modules);
      if (c.errors.length)
        this.attempt(() => this.fail(m.use.pos, m.use.fileSpan, `${m.use.file}: ${c.errors[0].message}`));
      for (const [n, ri] of c.rels) if (!this.rels.has(n)) this.rels.set(n, { ...ri, imported: true });
      for (const [n, fi] of c.fns) if (!this.fns.has(n)) this.fns.set(n, { ...fi, imported: true });
    }
    // an outbound request is an output; its reply comes back as the input NAME_reply
    const netRels = decls.flatMap((d): (Decl & { d: "rel" })[] => {
      if (d.d !== "net") return [];
      const free = d.fields.flatMap((f): Column[] => (f.ty ? [{ name: f.name, ty: f.ty }] : []));
      const imp = (c: string, ty: Ty): Column => ({ name: { name: c, start: d.name.start, end: d.name.end }, ty, implicit: true });
      const span = { pos: d.pos, start: d.start, end: d.end };
      const reply = { name: d.name.name + "_reply", start: d.name.start, end: d.name.end };
      return [
        { d: "rel", role: "output", name: d.name, cols: [imp("rid", TInt), ...free], ...span },
        { d: "rel", role: "input", name: reply, cols: [imp("rid", TInt), ...free, imp("status", TInt), imp("body", TStr)], ...span },
      ];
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
    }
    for (const d of [...decls, ...netRels]) {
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
    for (const d of decls) {
      if (d.d === "fn" && (!this.fns.has(d.name.name) || this.fns.get(d.name.name)!.imported))
        this.fns.set(d.name.name, { name: d.name, params: d.params, body: d.body, decl: d });
    }
    for (const d of decls) {
      if (d.d !== "fn") continue;
      for (const p of d.params) this.varTypes.set(p.name.start, p.ty);
      const ret = this.attempt(() => this.elab(paramEnv(d.params), d.body));
      const fn = this.fns.get(d.name.name)!;
      if (fn.decl === d) fn.ret = ret;
    }
    const nowRules: RuleInfo[] = [];
    for (const d of decls) {
      if (d.d !== "rule") continue;
      const info = this.attempt(() => this.elabRule(d.next, d.head, d.body, d));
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

  /** Messages and shared relations hold only ints, strings and bools. */
  flatColumn(pos: number, c: { name: Name; ty: Ty }, what: string, at: Span = c.name): void {
    if (c.ty.t !== "int" && c.ty.t !== "str" && c.ty.t !== "bool")
      this.fail(pos, at, `${what} are int, str or bool; ${c.name.name} is a ${showTy(c.ty)}`);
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
  return { errors: c.errors, rels: c.rels, fns: c.fns, varTypes: c.varTypes };
}
