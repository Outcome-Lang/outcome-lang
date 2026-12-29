// Columns by name in atoms: automation(id: a, prio: p, ..). A port of
// named_columns, place_named and resolve_named in runtime/lang/elab.ml.
//
// Positional arguments come first, then col: e for any column, then .. for the
// columns not given (each _). It is only notation: every atom is put back in
// column order before anything is checked.

import { Decl, Expr, Head, Literal, Name, Span, mapStack } from "./ast";

type Fail = (pos: number, span: Span, message: string) => never;

/** The edit distance of two names (for "did you mean"). */
export function editDistance(a: string, b: string): number {
  const d: number[][] = Array.from({ length: a.length + 1 }, (_, i) => Array.from({ length: b.length + 1 }, (_, j) => (i === 0 ? j : j === 0 ? i : 0)));
  for (let i = 1; i <= a.length; i++)
    for (let j = 1; j <= b.length; j++)
      d[i][j] = Math.min(d[i - 1][j] + 1, d[i][j - 1] + 1, d[i - 1][j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
  return d[a.length][b.length];
}

/**
 * The columns of every relation the program declares, by name: declared relations,
 * messages (rid, and conn on a server, first), shared copies, module parameters,
 * outbound requests (and their replies) and the views of routes; then [known], the
 * relations of the modules it uses.
 */
export function namedColumns(decls: Decl[], known: Iterable<[string, string[]]> = []): Map<string, string[]> {
  const t = new Map<string, string[]>();
  const add = (n: string, cols: string[]) => {
    if (!t.has(n)) t.set(n, cols);
  };
  for (const d of decls) {
    switch (d.d) {
      case "rel": case "param": add(d.name.name, d.cols.map((c) => c.name.name)); break;
      case "net": {
        const free = d.fields.flatMap((f) => (f.ty ? [f.name.name] : []));
        add(d.name.name, ["rid", ...free]);
        add(`${d.name.name}_reply`, ["rid", ...free, "status", "body"]);
        if (d.stream) {
          add(`${d.name.name}_chunk`, ["rid", ...free, "seq", "status", "body"]);
          add(`${d.name.name}_stop`, ["rid", ...free]);
          if (d.reply) add(`${d.name.name}_event`, ["rid", ...free, "seq", ...d.reply.fields.map((f) => f.name.name)]);
        } else if (d.reply) add(`${d.name.name}_data`, ["rid", ...free, ...d.reply.fields.map((f) => f.name.name)]);
        break;
      }
      case "route":
        add(d.name.name, ["rid", ...d.segs.flatMap((s) => ("param" in s ? [s.param.name] : [])), ...d.form.map((c) => c.name.name)]);
        break;
      default: break;
    }
  }
  for (const [n, cols] of known) add(n, cols);
  return t;
}

/** Whether [x] (a declaration or any part of one) gives a column by name or ends an atom with "..". */
export function hasNamed(x: unknown): boolean {
  if (Array.isArray(x)) return x.some(hasNamed);
  if (x === null || typeof x !== "object") return false;
  const o = x as Record<string, unknown>;
  if (o.k === "named" || o.k === "rest") return true;
  return Object.values(o).some((v) => typeof v === "object" && hasNamed(v));
}

/**
 * [args] of an atom of [rel] (at [p]) in column order: positional arguments first, then
 * [col: e] for any column, then [..] for every column not given yet ([_]). [head]: the
 * atom makes facts, so it gives every column and [..] is an error. [aggCol]: a head's
 * aggregate, named; an aggregate makes the last column.
 */
export function placeNamed(
  colsOf: Map<string, string[]>, fail: Fail, head: boolean, rel: Name, p: number, args: Expr[],
  agg?: { has: boolean; col?: Name },
): Expr[] {
  const named = (a: Expr) => a.k === "named" || a.k === "rest";
  if (!args.some(named) && !agg?.col) return args;
  const all = colsOf.get(rel.name);
  if (!all)
    fail(p, rel, `${rel.name} has no declared columns to name: named columns (col: e) and .. are for relations the program declares`);
  if (agg?.col) {
    const last = all[all.length - 1];
    if (agg.col.name !== last) fail(agg.col.start, agg.col, `the aggregate of ${rel.name} makes its last column, ${last}: write ${last}: ...`);
  }
  const cols = all.slice(0, all.length - (agg?.has ? 1 : 0));
  const k = args.findIndex(named);
  const positional = k < 0 ? args : args.slice(0, k);
  const rest = k < 0 ? [] : args.slice(k);
  const npos = positional.length;
  if (npos > cols.length) fail(p, rel, `${rel.name} has ${cols.length} columns but is given ${npos} before its named ones`);
  const given = new Map<string, Expr>();
  positional.forEach((a, i) => given.set(cols[i], a));
  let sawRest: Expr | undefined;
  rest.forEach((a, i) => {
    if (a.k === "rest") {
      if (head) fail(a.pos, a, `a fact of ${rel.name} that a rule makes needs every column: .. is for atoms a rule reads`);
      if (i < rest.length - 1) fail(a.pos, a, ".. comes last: it stands for the columns not given before it");
      sawRest = a;
    } else if (a.k === "named") {
      const f = a.col.name;
      if (!cols.includes(f)) {
        const close = cols.find((c) => editDistance(c, f) <= Math.max(1, Math.floor(f.length / 3)));
        fail(a.pos, a.col, `${rel.name} has no column ${f}${close ? `; did you mean ${close}?` : ""} (its columns: ${cols.join(", ")})`);
      }
      if (given.has(f)) {
        const i = cols.indexOf(f);
        fail(a.pos, a.col, `the column ${f} of ${rel.name} is given twice${i < npos ? ` (it is column ${i + 1}, given by position)` : ""}`);
      }
      given.set(f, a.e);
    } else fail(a.pos, a, `a positional argument of ${rel.name} comes after a named one: name it (col: e) or move it first`);
  });
  const missing = cols.filter((c) => !given.has(c));
  if (missing.length && !sawRest)
    fail(p, rel,
      `${rel.name} is missing the column${missing.length > 1 ? "s" : ""} ${missing.join(", ")}${head ? "" : " (end with .. to match any value in the columns not named)"}`);
  const wild = sawRest ?? rel;
  return cols.map((c) => given.get(c) ?? { k: "wild", pos: p, start: wild.start, end: wild.end });
}

/**
 * Every atom with named columns or ".." as the plain atom it stands for, in column order
 * with _ for the columns ".." leaves out ([d] itself when it has none).
 */
export function resolveNamed(d: Decl, colsOf: Map<string, string[]>, fail: Fail): Decl {
  if (!hasNamed(d)) return d;
  const atom = (rel: Name, p: number, args: Expr[], head = false) => placeNamed(colsOf, fail, head, rel, p, args);
  const ex = (e: Expr): Expr => {
    switch (e.k) {
      case "stack": return { ...e, statements: mapStack(e.statements, ex), result: ex(e.result) };
      case "slot": return { ...e, index: ex(e.index) };
      case "call": return { ...e, args: atom(e.f, e.pos, e.args).map(ex) };
      case "named": return fail(e.pos, e, `${e.col.name}: ... names a column of a relation: it is only an argument of an atom`);
      case "rest": return fail(e.pos, e, ".. stands for a relation's other columns: it only ends an atom's arguments");
      case "bin": return { ...e, a: ex(e.a), b: ex(e.b) };
      case "un": case "proj": case "field": case "ok": case "err": return { ...e, a: ex(e.a) };
      case "tuple": case "list": return { ...e, es: e.es.map(ex) };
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
      case "not": return { ...l, args: atom(l.rel, l.pos, l.args).map(ex) };
      case "bind": case "some": case "ok": case "err": case "in": return { ...l, e: ex(l.e) };
      case "expr": return { ...l, e: ex(l.e) };
    }
  };
  const head = (h: Head, restOk = false): Head => {
    const args = placeNamed(colsOf, fail, !restOk, h.name, h.pos, h.args, { has: !!h.aggCall, col: h.aggCol });
    return { ...h, args: args.map(ex), agg: h.agg && ex(h.agg), aggCol: undefined };
  };
  const decl = (d: Decl): Decl => {
    switch (d.d) {
      // [delete R(k, ..)]: a delete names only the key, so it may end with ..
      case "rule": return { ...d, head: head(d.head, d.update?.kind === "delete"), body: d.body.map(lit) };
      case "init": return { ...d, args: atom(d.name, d.pos, d.args, true).map(ex) };
      case "fn": return { ...d, body: ex(d.body) };
      case "checked": return { ...d, inner: decl(d.inner) };
      case "answers": return d.dflt ? { ...d, dflt: head(d.dflt) } : d;
      case "prop": return { ...d, args: atom(d.rel, d.pos, d.args).map(ex), rhs: ex(d.rhs) };
      case "eventually":
        return {
          ...d,
          args: atom(d.rel, d.pos, d.args).map(ex),
          conds: d.conds.map(ex),
          goals: d.goals.map((g) => ({ ...g, args: atom(g.rel, g.rel.start, g.args).map(ex) })),
          deadline: ex(d.deadline),
        };
      default: return d;
    }
  };
  return decl(d);
}
