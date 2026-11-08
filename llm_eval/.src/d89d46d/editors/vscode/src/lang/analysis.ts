// What every name in a program refers to: relations, columns, functions,
// builtins and variables. Purely syntactic (it follows the scoping rules of
// elab.ml), so it works on programs that do not type-check.

import { Decl, Expr, Literal, Name, Role, Span, Ty } from "./ast";
import { existsSync, readFileSync } from "fs";
import * as path from "path";
import { BUILTINS, CheckResult, Module, check } from "./check";
import { Comment, Token } from "./lexer";
import { SyntaxError, parseProgram } from "./parser";

export type OccKind = "rel" | "col" | "fn" | "builtin" | "var" | "param";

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
  constructor(private rels: Set<string>, private fns: Set<string>) {}

  add(kind: OccKind, n: Name, target: string | undefined, isDef: boolean): void {
    this.occ.push({ kind, name: n.name, start: n.start, end: n.end, target, isDef });
    if (isDef && target && !this.defs.has(target)) this.defs.set(target, { start: n.start, end: n.end });
  }

  rel(n: Name): void {
    this.add("rel", n, this.rels.has(n.name) ? `rel:${n.name}` : undefined, false);
  }

  bindVar(scope: Scope, n: Name, kind: OccKind = "var"): Scope {
    const target = `var:${n.start}`;
    this.add(kind, n, target, true);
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
      case "var": this.useVar(scope, { name: e.name, start: e.start, end: e.end }); return;
      case "call": {
        const f = e.f.name;
        if (f in BUILTINS) this.add("builtin", e.f, `builtin:${f}`, false);
        else if (this.rels.has(f)) {
          this.rel(e.f);
          this.apps.push({ rel: e.f, args: e.args });
        } else this.add("fn", e.f, this.fns.has(f) ? `fn:${f}` : undefined, false);
        e.args.forEach((a) => this.expr(scope, a));
        return;
      }
      case "bin": this.expr(scope, e.a); this.expr(scope, e.b); return;
      case "un": case "proj": this.expr(scope, e.a); return;
      case "tuple": case "list": e.es.forEach((a) => this.expr(scope, a)); return;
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

  /** Atom arguments: a new variable is bound by the atom, unless negated. */
  atom(scope: Scope, rel: Name, args: Expr[], negated: boolean): Scope {
    this.rel(rel);
    this.apps.push({ rel, args });
    const before = scope;
    for (const a of args) {
      if (a.k === "var") {
        const n = { name: a.name, start: a.start, end: a.end };
        if (scope.some((v) => v.name === a.name) || negated) this.useVar(scope, n);
        else scope = this.bindVar(scope, n);
      } else this.expr(before, a);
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
      } else if (l.e.k === "call" && this.rels.has(l.e.f.name)) scope = this.atom(scope, l.e.f, l.e.args, false);
      else this.expr(scope, l.e);
    }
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
      case "widget":
      case "extern":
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
        if (d.head.aggCall && d.head.aggCall.k === "call") this.add("builtin", d.head.aggCall.f, "builtin:collect", false);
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
      case "answers":
        this.rel(d.src);
        this.col(d.src, d.key, false);
        for (const t of d.targets) {
          this.rel(t.rel);
          this.col(t.rel, t.col, false);
        }
        return;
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
function loadModules(decls: Decl[], dir: string, root: string | undefined, seen: Set<string>): Module[] {
  const out: Module[] = [];
  for (const d of decls) {
    if (d.d !== "use") continue;
    const p = modulePath(d.file, dir, root);
    if (!p || seen.has(p)) continue;
    seen.add(p);
    let msrc: string;
    try {
      msrc = readFileSync(p, "utf8");
    } catch {
      continue;
    }
    const parsed = parseProgram(msrc);
    out.push({ use: d, src: msrc, decls: parsed.decls, modules: loadModules(parsed.decls, path.dirname(p), root, seen) });
  }
  return out;
}

/** [file]: where the program is, so the modules it uses can be read; [root]: the outcome-lang checkout. */
export function analyze(src: string, file?: string, root?: string): Analysis {
  const parsed = parseProgram(src);
  const modules = file ? loadModules(parsed.decls, path.dirname(file), root, new Set([path.resolve(file)])) : [];
  const result = check(parsed.decls, src, modules);
  // a use that names a missing module, as the compiler reports it
  if (file)
    for (const d of parsed.decls)
      if (d.d === "use" && !modulePath(d.file, path.dirname(file), root))
        result.errors.push({ pos: d.pos, start: d.fileSpan.start, end: d.fileSpan.end, message: `no module ${d.file}` });
  const rels = new Set([...result.rels.keys(), ...parsed.decls.flatMap((d) => (d.d === "rel" ? [d.name.name] : []))]);
  const fns = new Set([...result.fns.keys(), ...parsed.decls.flatMap((d) => (d.d === "fn" ? [d.name.name] : []))]);
  const r = new Resolver(rels, fns);
  parsed.decls.forEach((d) => r.decl(d));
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
    default: return t.t;
  }
}
