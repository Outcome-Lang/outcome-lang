// What every name in a program refers to: relations, columns, functions,
// builtins, types and variables. Purely syntactic (it follows the scoping rules
// of elab.ml), so it works on programs that do not type-check.

import { Decl, Expr, Literal, Name, Role, Span, Ty } from "./ast";
import { existsSync, readFileSync } from "fs";
import * as path from "path";
import { AGGREGATES, BUILTINS, CheckResult, Module, check } from "./check";
import { Comment, Token } from "./lexer";
import { SyntaxError, parseProgram } from "./parser";

export type OccKind = "rel" | "col" | "fn" | "builtin" | "var" | "param" | "type";

export interface Occurrence extends Span {
  kind: OccKind;
  name: string;
  /** Identity of the thing named: occurrences with the same target name the same thing. */
  target?: string;
  /** This occurrence is where the thing is introduced. */
  isDef: boolean;
}

/** A relation applied to arguments: atoms, rule heads, init facts. */
export interface Application {
  rel: Name;
  args: Expr[];
}

export interface Analysis {
  src: string;
  decls: Decl[];
  tokens: Token[];
  comments: Comment[];
  syntaxErrors: SyntaxError[];
  /** What the program says in a discouraged way. */
  warnings: SyntaxError[];
  check: CheckResult;
  occurrences: Occurrence[];
  /** Definition span of each target. */
  defs: Map<string, Span>;
  applications: Application[];
}

type Scope = { name: string; target: string }[];

class Resolver {
  occ: Occurrence[] = [];
  defs = new Map<string, Span>();
  apps: Application[] = [];
  constructor(
    private rels: Set<string>,
    private fns: Set<string>,
    /** the cases of enums (with or without values): constants, never variables */
    private cases: Set<string> = new Set(),
    /** newtypes, refinements, enums and names for types */
    private types: Set<string> = new Set(),
  ) {}

  /** occurrences already recorded: a relation block's lines name the relation once, in its header */
  private seen = new Set<string>();

  add(kind: OccKind, n: Name, target: string | undefined, isDef: boolean): void {
    const key = `${kind}:${n.start}:${n.end}`;
    if (this.seen.has(key)) return;
    this.seen.add(key);
    this.occ.push({ kind, name: n.name, start: n.start, end: n.end, target, isDef });
    if (isDef && target && !this.defs.has(target)) this.defs.set(target, { start: n.start, end: n.end });
  }

  rel(n: Name): void {
    this.add("rel", n, this.rels.has(n.name) ? `rel:${n.name}` : undefined, false);
  }

  type(n: Name, isDef: boolean): void {
    this.add("type", n, this.types.has(n.name) ? `type:${n.name}` : undefined, isDef);
  }

  /** The names a type mentions: enums, newtypes, names for types. */
  ty(t: Ty): void {
    // types carry no spans of their own: nothing to record (their declarations are the definitions)
    void t;
  }

  bindVar(scope: Scope, n: Name, kind: OccKind = "var", quiet = false): Scope {
    const target = `var:${n.start}`;
    if (!quiet) this.add(kind, n, target, true);
    return [{ name: n.name, target }, ...scope];
  }

  useVar(scope: Scope, n: Name): void {
    const s = scope.find((v) => v.name === n.name);
    this.add(s && this.paramTargets.has(s.target) ? "param" : "var", n, s?.target, false);
  }

  /** Variables that are function parameters. */
  paramTargets = new Set<string>();

  expr(scope: Scope, e: Expr): void {
    switch (e.k) {
      case "var":
        // an enum's case is a constant
        if (!this.cases.has(e.name)) this.useVar(scope, { name: e.name, start: e.start, end: e.end });
        return;
      case "call": {
        const f = e.f.name;
        if (this.types.has(f) || this.cases.has(f)) this.type(e.f, false);
        else if (f in BUILTINS && !(AGGREGATES.includes(f) && this.fns.has(f))) this.add("builtin", e.f, `builtin:${f}`, false);
        else if (this.rels.has(f)) {
          this.rel(e.f);
          this.apps.push({ rel: e.f, args: e.args });
        } else this.add("fn", e.f, this.fns.has(f) ? `fn:${f}` : undefined, false);
        e.args.forEach((a) => this.expr(scope, a));
        return;
      }
      case "bin": this.expr(scope, e.a); this.expr(scope, e.b); return;
      case "un": case "proj": case "field": case "ok": case "err": this.expr(scope, e.a); return;
      case "tuple": case "list": e.es.forEach((a) => this.expr(scope, a)); return;
      case "record": e.fs.forEach((f) => this.expr(scope, f.e)); return;
      case "with": this.expr(scope, e.a); e.fs.forEach((f) => this.expr(scope, f.e)); return;
      case "match":
        this.expr(scope, e.e);
        this.expr(scope, e.none);
        this.expr(this.bindVar(scope, e.x), e.some);
        return;
      case "matchCases":
        this.expr(scope, e.e);
        for (const c of e.cases) {
          if (c.name.name !== "_" && c.name.name !== "none" && c.name.name !== "some" && c.name.name !== "ok" && c.name.name !== "err") this.type(c.name, false);
          let s = scope;
          for (const v of c.vars) if (v.name !== "_") s = this.bindVar(s, v);
          this.expr(s, c.body);
        }
        return;
      case "if": this.expr(scope, e.c); this.expr(scope, e.a); this.expr(scope, e.b); return;
      case "let": this.expr(scope, e.a); this.expr(this.bindVar(scope, e.x), e.b); return;
      case "fold": {
        this.expr(scope, e.l);
        this.expr(scope, e.init);
        this.expr(this.bindVar(this.bindVar(scope, e.x), e.acc), e.body);
        return;
      }
      default: return;
    }
  }

  /**
   * Atom arguments: a new variable is bound by the atom, unless negated. A synthetic atom
   * (what a block's rules start with) is not written: only its names that are (a route's
   * values, in its path or form) are recorded.
   */
  atom(scope: Scope, rel: Name, args: Expr[], negated: boolean, synthetic = false): Scope {
    if (!synthetic) {
      this.rel(rel);
      this.apps.push({ rel, args });
    }
    const before = scope;
    for (const a of args) {
      if (a.k === "var" && this.cases.has(a.name)) continue;
      if (a.k === "var") {
        const n = { name: a.name, start: a.start, end: a.end };
        const quiet = synthetic && a.start === rel.start && a.end === rel.end;
        if (scope.some((v) => v.name === a.name) || negated) {
          if (!quiet) this.useVar(scope, n);
        } else scope = this.bindVar(scope, n, "var", quiet);
      } else if (!synthetic) this.expr(before, a);
    }
    return scope;
  }

  body(lits: Literal[]): Scope {
    let scope: Scope = [];
    for (const l of lits) {
      if (l.l === "not") scope = this.atom(scope, l.rel, l.args, true);
      else if (l.l === "bind") {
        this.expr(scope, l.e);
        if (scope.some((v) => v.name === l.x.name)) this.useVar(scope, l.x);
        else scope = this.bindVar(scope, l.x);
      } else if (l.l === "some") {
        this.expr(scope, l.e);
        scope = this.bindVar(scope, l.x);
      } else if (l.l === "in") {
        this.expr(scope, l.e);
        for (const x of l.xs) scope = this.bindVar(scope, x);
      } else if (l.e.k === "call" && this.rels.has(l.e.f.name)) scope = this.atom(scope, l.e.f, l.e.args, false, l.e.synthetic);
      else scope = this.formula(scope, l.e);
    }
    return scope;
  }

  /**
   * Facts combined with &&, || and not (formulas.ts): each side of || binds from the
   * scope before it (a name bound on both sides refers to the first); what a not binds
   * is its own.
   */
  formula(scope: Scope, e: Expr): Scope {
    if (e.k === "call" && this.rels.has(e.f.name)) return this.atom(scope, e.f, e.args, false);
    if (e.k === "bin" && e.op === "&&") return this.formula(this.formula(scope, e.a), e.b);
    if (e.k === "bin" && e.op === "||") {
      const a = this.formula(scope, e.a);
      const b = this.formula(scope, e.b);
      return [...b.filter((v) => !a.some((w) => w.name === v.name)), ...a];
    }
    if (e.k === "tuple") return e.es.reduce((sc, x) => this.formula(sc, x), scope);
    if (e.k === "un" && e.op === "not") {
      this.formula(scope, e.a);
      return scope;
    }
    this.expr(scope, e);
    return scope;
  }

  col(rel: Name, col: Name, isDef: boolean): void {
    this.add("col", col, this.rels.has(rel.name) ? `col:${rel.name}.${col.name}` : undefined, isDef);
  }

  decl(d: Decl): void {
    switch (d.d) {
      case "checked":
        this.decl(d.inner);
        return;
      case "page":
        // The rules made from the template: what is written in it ({for ...},
        // {expressions}, keys) resolves like a rule's body and head.
        for (const r of d.rules) {
          const scope = this.body(r.body);
          r.head.args.forEach((a) => this.expr(scope, a));
        }
        return;
      case "rel":
        if (d.via?.kind === "page") {
          // declared by the page block: its definition is the page keyword
          if (!this.defs.has(`rel:${d.name.name}`)) this.defs.set(`rel:${d.name.name}`, d.via.kw);
          return;
        }
        this.add("rel", d.name, `rel:${d.name.name}`, true);
        d.cols.forEach((c) => c.implicit || this.col(d.name, c.name, true));
        return;
      case "share":
        this.rel(d.name);
        if (d.to) {
          this.rel(d.to.viewer);
          this.col(d.name, d.to.col, false);
        }
        return;
      case "use":
        // [with attempt = tries, limit = 5]: relations and values given to an instance
        for (const a of d.args ?? []) {
          if (a.e.k === "var" && this.rels.has(a.e.name)) this.rel({ name: a.e.name, start: a.e.start, end: a.e.end });
          else this.expr([], a.e);
        }
        return;
      case "param":
        this.add("rel", d.name, `rel:${d.name.name}`, true);
        d.cols.forEach((c) => this.col(d.name, c.name, true));
        return;
      case "paramConst":
        this.add("fn", d.name, `fn:${d.name.name}`, true);
        if (d.dflt) this.expr([], d.dflt);
        return;
      case "export":
        for (const n of d.names) {
          if (this.rels.has(n.name)) this.rel(n);
          else this.add("fn", n, this.fns.has(n.name) ? `fn:${n.name}` : undefined, false);
        }
        return;
      case "keep":
      case "rebuild":
      case "limit":
        this.rel(d.name);
        return;
      case "prefer":
        this.rel(d.name);
        return;
      case "own":
        this.rel(d.name);
        d.cols.forEach((c) => this.col(d.name, c, false));
        this.rel(d.owner);
        d.ownerCols.forEach((c) => this.col(d.owner, c, false));
        return;
      case "enum":
        this.type(d.name, true);
        return;
      case "type":
        this.type(d.name, true);
        return;
      case "nominal":
        this.type(d.name, true);
        if (d.pred) this.expr(this.bindVar([], { name: "value", start: d.name.start, end: d.name.end }, "var", true), d.pred);
        return;
      case "route":
        // the view of the route's requests: rid, then the path's values and the form's fields
        this.add("rel", d.name, `rel:${d.name.name}`, true);
        for (const s of d.segs) if ("param" in s) this.col(d.name, s.param, true);
        for (const c of d.form) this.col(d.name, c.name, true);
        return;
      case "widget":
      case "extern":
      case "desktop":
      case "terminal":
        return;
      case "net":
        this.add("rel", d.name, `rel:${d.name.name}`, true);
        for (const f of d.fields) {
          if (f.ty) this.col(d.name, f.name, true);
          if (f.value) this.expr([], f.value);
        }
        for (const src of d.sources) {
          this.rel(src.rel);
          if (src.col) this.col(src.rel, src.col, false);
          if (src.elem) {
            this.col(src.rel, src.elem.key, false);
            this.expr([], src.elem.value);
          }
        }
        return;
      case "eventually": {
        this.rel(d.rel);
        this.apps.push({ rel: d.rel, args: d.args });
        let scope: Scope = [];
        for (const a of d.args) {
          if (a.k === "var" && !scope.some((v) => v.name === a.name)) scope = this.bindVar(scope, { name: a.name, start: a.start, end: a.end });
          else this.expr(scope, a);
        }
        d.conds.forEach((c) => this.expr(scope, c));
        for (const g of d.goals) {
          this.rel(g.rel);
          this.apps.push({ rel: g.rel, args: g.args });
          g.args.forEach((a) => this.expr(scope, a));
        }
        this.expr(scope, d.deadline);
        if (d.trig) this.rel(d.trig);
        return;
      }
      case "partition":
        d.rels.forEach((r) => this.rel(r));
        // the column of every relation named; it resolves to the first one's
        if (d.rels.length > 0) this.col(d.rels[0], d.col, false);
        return;
      case "serve":
        return;
      case "fn": {
        this.add("fn", d.name, `fn:${d.name.name}`, true);
        let scope: Scope = [];
        for (const p of d.params) {
          scope = this.bindVar(scope, p.name, "param");
          this.paramTargets.add(scope[0].target);
        }
        this.expr(scope, d.body);
        return;
      }
      case "rule": {
        const scope = this.body(d.body);
        this.rel(d.head.name);
        // The collect(...) call stands for the last column.
        const args = d.head.aggCall ? [...d.head.args, d.head.aggCall] : d.head.args;
        this.apps.push({ rel: d.head.name, args });
        d.head.args.forEach((a) => this.expr(scope, a));
        if (d.head.aggCall && d.head.aggCall.k === "call") this.add("builtin", d.head.aggCall.f, `builtin:${d.head.aggKind}`, false);
        if (d.head.agg) this.expr(scope, d.head.agg);
        return;
      }
      case "init":
        this.rel(d.name);
        this.apps.push({ rel: d.name, args: d.args });
        d.args.forEach((a) => this.expr([], a));
        return;
      case "key":
        this.rel(d.name);
        d.cols.forEach((c) => this.col(d.name, c, false));
        return;
      case "answers": {
        this.rel(d.src);
        this.col(d.src, d.key, false);
        for (const t of d.targets) {
          this.rel(t.rel);
          this.col(t.rel, t.col, false);
        }
        if (d.dflt) {
          // the default answer: the request's key names the request, the rest are constants
          const h = d.dflt;
          this.rel(h.name);
          this.apps.push({ rel: h.name, args: h.args });
          const target = d.targets.find((t) => t.rel.name === h.name.name);
          let scope: Scope = [];
          for (const a of h.args) {
            if (a.k === "var" && target && !this.cases.has(a.name) && !scope.some((v) => v.name === a.name))
              scope = this.bindVar(scope, { name: a.name, start: a.start, end: a.end });
            else this.expr(scope, a);
          }
        }
        return;
      }
      case "prop": {
        this.rel(d.rel);
        this.apps.push({ rel: d.rel, args: d.args });
        let scope: Scope = [];
        for (const a of d.args) if (a.k === "var") scope = this.bindVar(scope, { name: a.name, start: a.start, end: a.end });
        this.propRhs(scope, d.rhs);
        return;
      }
    }
  }

  /** In a property, facts that must exist do not bind: their variables are the property's columns. */
  propRhs(scope: Scope, e: Expr): void {
    if (e.k === "call" && this.rels.has(e.f.name)) {
      this.rel(e.f);
      this.apps.push({ rel: e.f, args: e.args });
      e.args.forEach((a) => this.expr(scope, a));
    } else if (e.k === "bin" && (e.op === "&&" || e.op === "||")) {
      this.propRhs(scope, e.a);
      this.propRhs(scope, e.b);
    } else this.expr(scope, e);
  }
}

/**
 * Where [use "path"] points: "std/..." is the outcome-lang checkout's std/
 * (the nearest one above [dir], or beside a directory above it, as
 * friendzi-ol sits beside outcome-lang); other paths are relative to [dir].
 */
export function modulePath(file: string, dir: string, root?: string): string | undefined {
  if (!file.startsWith("std/")) {
    const p = path.resolve(dir, file);
    return existsSync(p) ? p : undefined;
  }
  if (root && existsSync(path.join(root, file))) return path.join(root, file);
  for (let d = dir; ; d = path.dirname(d)) {
    for (const c of [path.join(d, file), path.join(d, "outcome-lang", file)]) if (existsSync(c)) return c;
    if (path.dirname(d) === d) return undefined;
  }
}

/** The modules [decls] use, parsed (each file once). */
function loadModules(decls: Decl[], dir: string, root: string | undefined, seen: Set<string>, stack: string[]): Module[] {
  const out: Module[] = [];
  for (const d of decls) {
    if (d.d !== "use") continue;
    const p = modulePath(d.file, dir, root);
    // an instance ([use FILE as NAME]) is a copy of its module each time
    if (!p || (seen.has(p) && !d.as)) continue;
    seen.add(p);
    let msrc: string;
    try {
      msrc = readFileSync(p, "utf8");
    } catch {
      continue;
    }
    const parsed = parseProgram(msrc);
    // (a module that uses itself as an instance is not read again)
    if (stack.includes(p)) continue;
    out.push({ use: d, src: msrc, decls: parsed.decls, modules: loadModules(parsed.decls, path.dirname(p), root, seen, [...stack, p]) });
  }
  return out;
}

/** [file]: where the program is, so the modules it uses can be read; [root]: the outcome-lang checkout. */
export function analyze(src: string, file?: string, root?: string): Analysis {
  const parsed = parseProgram(src);
  const self = file ? path.resolve(file) : "";
  const modules = file ? loadModules(parsed.decls, path.dirname(file), root, new Set([self]), [self]) : [];
  const result = check(parsed.decls, src, modules);
  // a use that names a missing module, as the compiler reports it
  if (file)
    for (const d of parsed.decls)
      if (d.d === "use" && !modulePath(d.file, path.dirname(file), root))
        result.errors.unshift({ pos: d.pos, start: d.fileSpan.start, end: d.fileSpan.end, message: `no module ${d.file}` });
  const rels = new Set([
    ...result.rels.keys(),
    ...parsed.decls.flatMap((d) => (d.d === "rel" ? [d.name.name] : d.d === "route" ? [d.name.name, `${d.name.name}#bad`] : [])),
  ]);
  const fns = new Set([...result.fns.keys(), ...parsed.decls.flatMap((d) => (d.d === "fn" ? [d.name.name] : []))]);
  const cases = new Set([
    ...[...result.enums.values()].flat(),
    ...[...result.unions.values()].flatMap((u) => u.cases.map((c) => c.name.name)),
    ...parsed.decls.flatMap((d) => (d.d === "enum" ? d.cases.map((c) => c.name.name) : [])),
  ]);
  const types = new Set([
    ...result.enums.keys(), ...result.unions.keys(), ...result.nominals.keys(), ...result.aliases.keys(),
    ...parsed.decls.flatMap((d) => (d.d === "enum" || d.d === "type" || d.d === "nominal" ? [d.name.name] : [])),
  ]);
  const r = new Resolver(rels, fns, cases, types);
  parsed.decls.forEach((d) => r.decl(d));
  // the program's types where a declaration names them (a column's type, a parameter's)
  for (const t of parsed.typeRefs) if (types.has(t.name)) r.type(t, false);
  r.occ.sort((a, b) => a.start - b.start);
  // A page template's {for ...} is the body of every rule made from the elements inside it: once each.
  r.occ = r.occ.filter((o, k) => k === 0 || o.start !== r.occ[k - 1].start || o.end !== r.occ[k - 1].end);
  r.apps = r.apps.filter((x, k) => r.apps.findIndex((y) => y.rel.start === x.rel.start) === k);
  return {
    src,
    decls: parsed.decls,
    tokens: parsed.tokens,
    comments: parsed.comments,
    syntaxErrors: parsed.errors,
    warnings: parsed.warnings,
    check: result,
    occurrences: r.occ,
    defs: r.defs,
    applications: r.apps,
  };
}

export function occurrenceAt(a: Analysis, offset: number): Occurrence | undefined {
  // Prefer a name the cursor is inside; at its very end, still count it.
  return a.occurrences.find((o) => o.start <= offset && offset < o.end) ??
    a.occurrences.find((o) => o.start <= offset && offset <= o.end);
}

export function declAt(a: Analysis, offset: number): Decl | undefined {
  return a.decls.find((d) => d.start <= offset && offset <= d.end);
}

/** The comment lines directly above [start], as documentation. */
export function docComment(a: Analysis, start: number): string | undefined {
  const lines: string[] = [];
  let pos = lineStart(a.src, start);
  for (let k = a.comments.length - 1; k >= 0; k--) {
    const c = a.comments[k];
    if (c.end > pos) continue;
    // Only white space between this comment and what follows it, on adjacent lines.
    const between = a.src.slice(c.end, pos);
    if (!/^[ \t\r]*\n?[ \t\r]*$/.test(between)) break;
    if (a.src.slice(lineStart(a.src, c.start), c.start).trim() !== "") break;
    const text = c.text.replace(/^ ?/, "");
    if (/^-{3,}/.test(text.trim())) break;
    lines.unshift(text);
    pos = lineStart(a.src, c.start);
  }
  return lines.length ? lines.join("\n") : undefined;
}

function lineStart(src: string, offset: number): number {
  return src.lastIndexOf("\n", offset - 1) + 1;
}

export function roleOf(a: Analysis, rel: string): Role | undefined {
  return a.check.rels.get(rel)?.role;
}

export function relSignature(a: Analysis, rel: string): string | undefined {
  const ri = a.check.rels.get(rel);
  if (!ri) return undefined;
  const via = ri.decl.via;
  const head = via?.kind === "msg" ? `${via.dir.name} ${via.peer.name}` : via?.kind === "shared" ? "shared" : ri.role;
  const cols = ri.cols.filter((c) => !c.implicit);
  return `${head} ${rel}(${cols.map((c) => `${c.name.name}: ${showTyShort(c.ty)}`).join(", ")})`;
}

export function showTyShort(t: Ty): string {
  switch (t.t) {
    case "list": return `list<${showTyShort(t.elem)}>`;
    case "pair": {
      // Show nested pairs the way they are written: (a, b, c).
      const parts: Ty[] = [];
      let cur: Ty = t;
      while (cur.t === "pair") {
        parts.push(cur.a);
        cur = cur.b;
      }
      parts.push(cur);
      return `(${parts.map(showTyShort).join(", ")})`;
    }
    case "opt": return `option<${showTyShort(t.elem)}>`;
    case "result": return `result<${showTyShort(t.ok)}, ${showTyShort(t.err)}>`;
    case "rec": return `(${t.fs.map(([f, x]) => `${f}: ${showTyShort(x)}`).join(", ")})`;
    case "enum": return t.name;
    default: return t.t;
  }
}
