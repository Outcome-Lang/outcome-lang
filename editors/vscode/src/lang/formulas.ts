// Facts combined with &&, || and not in a rule body: a port of
// runtime/lang/elab.ml's expand_formulas, for the editor.
//
// The compiler turns such a body into one rule per alternative (and a `not` of
// a group into a view it reads). The editor does not make those rules: it
// checks each alternative as a body of its own, and a `not` of a group as a
// body checked in the bindings before it, whose own bindings are dropped.
// Messages are the compiler's.

import { Expr, Literal, Span, StackStmt, childExprs } from "./ast";

/** not of a group: no values make any of its alternatives hold */
export interface NotAll {
  l: "notall";
  alts: BodyLit[][];
  pos: number;
  start: number;
  end: number;
}

export type BodyLit = Literal | NotAll;

export type Fail = (pos: number, span: Span, message: string) => never;

export const MAX_ALTERNATIVES = 64;
/** The compiler makes a view for each not of a group, in each alternative: a rule's most. */
export const MAX_NOT_VIEWS = 1_000;

const span = (e: Expr): Span => ({ start: e.start, end: e.end });

/** whether [e] names a fact (or a not), anywhere inside */
export function hasAtom(e: Expr, isRel: (f: string) => boolean): boolean {
  const h = (x: Expr) => hasAtom(x, isRel);
  switch (e.k) {
    case "call": return isRel(e.f.name) || e.args.some(h);
    case "un": return e.op === "not" || h(e.a);
    case "bin": case "let": return h(e.a) || h(e.b);
    case "proj": case "field": return h(e.a);
    case "tuple": case "list": return e.es.some(h);
    case "record": return e.fs.some((f) => h(f.e));
    case "with": return h(e.a) || e.fs.some((f) => h(f.e));
    case "if": return h(e.c) || h(e.a) || h(e.b);
    case "fold": case "foldl": return h(e.l) || h(e.init) || h(e.body);
    case "match": return h(e.e) || h(e.none) || h(e.some);
    case "matchCases": return h(e.e) || e.cases.some((c) => h(c.body));
    case "stack": case "slot": return childExprs(e).some(h);
    case "ok": case "err": return h(e.a);
    default: return false;
  }
}

/** a literal that combines facts, rather than being one fact or a condition */
export function isFormula(l: Literal, isRel: (f: string) => boolean): l is { l: "expr"; e: Expr } {
  return l.l === "expr" && hasAtom(l.e, isRel) && !(l.e.k === "call" && isRel(l.e.f.name));
}

/** The alternatives of a body: each a list of literals, as the compiler's rules for it. */
export function alternatives(lits: Literal[], isRel: (f: string) => boolean, fail: Fail): BodyLit[][] {
  if (!lits.some((l) => isFormula(l, isRel))) return [lits];
  const product = (e: Span & { pos: number }, xs: BodyLit[][], ys: BodyLit[][]): BodyLit[][] => {
    const r = xs.flatMap((x) => ys.map((y) => [...x, ...y]));
    if (r.length > MAX_ALTERNATIVES)
      fail(e.pos, e, `this body has more than ${MAX_ALTERNATIVES} alternatives (each || multiplies them); name parts of it as views`);
    return r;
  };
  const atomArgs = (args: Expr[]) => {
    const a = args.find((x) => hasAtom(x, isRel));
    if (a) fail(a.pos, a, "a fact's arguments are values; a fact (or not) cannot be one");
  };
  const dnf = (e: Expr): BodyLit[][] => {
    if (!hasAtom(e, isRel)) return [[{ l: "expr", e }]];
    switch (e.k) {
      case "bin":
        if (e.op === "||") {
          const r = [...dnf(e.a), ...dnf(e.b)];
          if (r.length > MAX_ALTERNATIVES)
            fail(e.pos, e, `this body has more than ${MAX_ALTERNATIVES} alternatives; name parts of it as views`);
          return r;
        }
        if (e.op === "&&") return product(e, dnf(e.a), dnf(e.b));
        break;
      case "tuple":
        return e.es.reduce((acc: BodyLit[][], x) => product(e, acc, dnf(x)), [[]]);
      case "call":
        if (isRel(e.f.name)) {
          atomArgs(e.args);
          return [[{ l: "expr", e }]];
        }
        break;
      case "un":
        if (e.op === "not") {
          if (!hasAtom(e.a, isRel))
            fail(e.pos, e, `not takes facts, like not form(rid, "title", _) or not (a(x), b(x)); for a condition write !(...)`);
          return neg(e, e.a);
        }
        if (e.op === "!")
          fail(e.pos, e, "! is for conditions; to say that facts are absent write not, like not a(x) or not (a(x), b(x))");
        break;
    }
    fail(e.pos, span(e), "facts combine only with &&, || and not (and parentheses); this one is inside another expression");
  };
  const neg = (at: Expr, g: Expr): BodyLit[][] => {
    if (g.k === "call" && isRel(g.f.name)) {
      atomArgs(g.args);
      return [[{ l: "not", rel: g.f, args: g.args, pos: at.pos, start: at.start, end: g.end }]];
    }
    if (g.k === "bin" && g.op === "||") {
      // not (a || b) is not a, not b
      const part = (x: Expr): BodyLit[][] =>
        hasAtom(x, isRel) ? neg(at, x) : [[{ l: "expr", e: { k: "un", op: "!", a: x, pos: x.pos, start: x.start, end: x.end } }]];
      return product(at, part(g.a), part(g.b));
    }
    return [[{ l: "notall", alts: dnf(g), pos: at.pos, start: at.start, end: at.end }]];
  };
  const alts = lits.map((l): BodyLit[][] => (isFormula(l, isRel) ? dnf(l.e) : [[l]]));
  const first = lits[0];
  const at = first.l === "expr" ? first.e : first;
  const all = alts.reduce((acc: BodyLit[][], a) => product(at, acc, a), [[]]);
  // the views its nots need (one that several alternatives share is counted in each)
  const views = new Map<NotAll, number>();
  const count = (alts: BodyLit[][]): number => {
    let n = 0;
    for (const l of alts.flat()) {
      if (l.l !== "notall") continue;
      if (!views.has(l)) views.set(l, 1 + count(l.alts));
      n += views.get(l)!;
      if (n > MAX_NOT_VIEWS)
        fail(l.pos, l, `this rule needs more than ${MAX_NOT_VIEWS} views for its nots of groups (each || doubles them): name parts of it as views`);
    }
    return n;
  };
  count(all);
  return all;
}

/** Every fact a body names, inside formulas too, and whether under not. */
export function bodyAtoms(lits: Literal[], isRel: (f: string) => boolean): { rel: Expr & { k: "call" }; negated: boolean }[] {
  const out: { rel: Expr & { k: "call" }; negated: boolean }[] = [];
  const walk = (e: Expr, negated: boolean): void => {
    switch (e.k) {
      case "call":
        if (isRel(e.f.name)) out.push({ rel: e, negated });
        e.args.forEach((a) => walk(a, negated));
        return;
      case "un": walk(e.a, negated || e.op === "not"); return;
      case "bin": walk(e.a, negated); walk(e.b, negated); return;
      case "tuple": case "list": e.es.forEach((a) => walk(a, negated)); return;
      default: return;
    }
  };
  for (const l of lits) {
    if (l.l === "not") out.push({ rel: { k: "call", f: l.rel, args: l.args, pos: l.pos, start: l.start, end: l.end }, negated: true });
    else if (l.l === "expr") walk(l.e, false);
  }
  return out;
}

/** the variables an expression reads, first occurrence first */
function varsOf(e: Expr, isCase: (x: string) => boolean): { name: string; at: Expr }[] {
  const acc: { name: string; at: Expr }[] = [];
  const go = (bound: string[], e: Expr): void => {
    const g = (x: Expr) => go(bound, x);
    switch (e.k) {
      case "var":
        if (!bound.includes(e.name) && !isCase(e.name) && !acc.some((v) => v.name === e.name)) acc.push({ name: e.name, at: e });
        return;
      case "slot": g(e.index); return;
      case "stack": {
        const walk = (ss: StackStmt[], names: string[]): string[] => {
          for (const s of ss) {
            if (s.k === "local") { go(names, s.value); names = [s.name.name, ...names]; }
            else if (s.k === "loop") walk(s.body, [s.name.name, ...names]);
            else { go(names, s.k === "early" ? s.condition : s.index); go(names, s.value); }
          }
          return names;
        };
        go(walk(e.statements, bound), e.result); return;
      }
      case "call": e.args.forEach(g); return;
      case "tuple": case "list": e.es.forEach(g); return;
      case "bin": g(e.a); g(e.b); return;
      case "un": case "proj": case "field": case "ok": case "err": g(e.a); return;
      case "if": g(e.c); g(e.a); g(e.b); return;
      case "let": g(e.a); go([e.x.name, ...bound], e.b); return;
      case "fold": case "foldl": g(e.l); g(e.init); go([e.x.name, e.acc.name, ...bound], e.body); return;
      case "match": g(e.e); g(e.none); go([e.x.name, ...bound], e.some); return;
      case "matchCases": g(e.e); e.cases.forEach((c) => go([...c.vars.map((v) => v.name), ...bound], c.body)); return;
      case "record": e.fs.forEach((f) => g(f.e)); return;
      case "with": g(e.a); e.fs.forEach((f) => g(f.e)); return;
      default: return;
    }
  };
  go([], e);
  return acc;
}

/**
 * A variable the rest of the rule reads must be bound on every side of an ||
 * (the compiler's message, at the first read that some alternative leaves unbound).
 */
export function checkOneSided(alts: BodyLit[][], head: Expr[], isRel: (f: string) => boolean, isCase: (x: string) => boolean, fail: Fail): void {
  if (alts.length < 2) return;
  const plain = (a: Expr) => (a.k === "var" && !isCase(a.name) ? a.name : undefined);
  const binds = (bound: string[], l: BodyLit): string[] => {
    if (l.l === "expr" && l.e.k === "call" && isRel(l.e.f.name))
      return l.e.args.map(plain).filter((x): x is string => !!x && !bound.includes(x));
    if (l.l === "bind" && !bound.includes(l.x.name)) return [l.x.name];
    if (l.l === "some" || l.l === "ok" || l.l === "err" || l.l === "in")
      return l.xs.map((x) => x.name).filter((x) => x !== "_" && !bound.includes(x));
    return [];
  };
  const uses = (l: BodyLit): { name: string; at: Expr }[] => {
    if (l.l === "notall") return [];
    if (l.l === "not") return l.args.flatMap((a) => varsOf(a, isCase));
    if (l.l === "expr" && l.e.k === "call" && isRel(l.e.f.name)) return l.e.args.filter((a) => !plain(a)).flatMap((a) => varsOf(a, isCase));
    return varsOf(l.e, isCase);
  };
  const bindsAll = (alt: BodyLit[]) => alt.reduce((b: string[], l) => [...b, ...binds(b, l)], []);
  const somewhere = new Set(alts.flatMap(bindsAll));
  for (const alt of alts) {
    let bound: string[] = [];
    const check = (xs: { name: string; at: Expr }[]) => {
      for (const { name, at } of xs)
        if (!bound.includes(name) && somewhere.has(name))
          fail(at.pos, at,
            `${name} is bound on one side of || but not on another: each alternative must bind the variables the rest of the rule uses (bind ${name} on every side, or before the ||)`);
    };
    for (const l of alt) {
      check(uses(l));
      bound = [...bound, ...binds(bound, l)];
    }
    check(head.flatMap((a) => varsOf(a, isCase)));
  }
}
