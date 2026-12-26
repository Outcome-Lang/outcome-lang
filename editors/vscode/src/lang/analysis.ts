// What every name in a program refers to: relations, columns, functions,
// builtins, types and variables. Purely syntactic (it follows the scoping rules
// of elab.ml), so it works on programs that do not type-check.

import { Decl, Expr, Literal, Name, Role, Span, StackStmt, TElem, TItem, Ty } from "./ast";
import { existsSync, readFileSync, readdirSync, statSync } from "fs";
import * as path from "path";
import { AGGREGATES, BUILTINS, CheckResult, Module, PartInfo, Program, check } from "./check";
import { Comment, Token } from "./lexer";
import { SyntaxError, parseProgram } from "./parser";

export type OccKind = "rel" | "col" | "fn" | "builtin" | "var" | "param" | "type" | "part";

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
  /** The parts of the program's pages, in its files and the modules it uses. */
  parts: Map<string, PartInfo>;
  /** Where the program is (when it is a file). */
  file?: string;
  /** The program's other files: the modules it uses, and when it is a module, the program that uses it and its modules. */
  others: { file?: string; src: string; decls: Decl[] }[];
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
    /** the parts of the program's pages, in all its files */
    private parts: Map<string, PartInfo> = new Map(),
    /** the program has a widget: a tag with a - that names no part is one of its elements */
    private widgets = false,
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
      case "slot":
        this.add("var", e.frame, scope.find((v) => v.name === "[" + e.frame.name + "]")?.target, false);
        this.expr(scope, e.index); return;
      case "stack": {
        // Keep the array namespace separate while preserving source names for rename and hover.
        const array = (locals: Scope, n: Name) => locals.find((v) => v.name === "[" + n.name + "]");
        const frameTarget = "var:" + e.frame.start;
        this.add("var", e.frame, frameTarget, true);
        const walk = (stmts: StackStmt[], locals: Scope): Scope => {
          for (const s of stmts) {
            if (s.k === "local") { this.expr(locals, s.value); locals = this.bindVar(locals, s.name); }
            else if (s.k === "loop") walk(s.body, this.bindVar(locals, s.name));
            else if (s.k === "early") { this.expr(locals, s.condition); this.expr(locals, s.value); }
            else { this.add("var", s.frame, array(locals, s.frame)?.target, false); this.expr(locals, s.index); this.expr(locals, s.value); }
          }
          return locals;
        };
        this.expr(walk(e.statements, [{ name: "[" + e.frame.name + "]", target: frameTarget }, ...scope]), e.result);
        return;
      }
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
        if (f === "bounded_iter" && e.args.length === 5 && e.args[2].k === "var") {
          const [limit, seed, acc, done, next] = e.args;
          this.expr(scope, limit);
          this.expr(scope, seed);
          const inner = this.bindVar(scope, { name: e.args[2].name, start: acc.start, end: acc.end });
          this.expr(inner, done);
          this.expr(inner, next);
        } else this.args(scope, e.f, e.args);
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
      case "fold":
      case "foldl": {
        this.expr(scope, e.l);
        this.expr(scope, e.init);
        this.expr(this.bindVar(this.bindVar(scope, e.x), e.acc), e.body);
        return;
      }
      default: return;
    }
  }

  /** Arguments that bind nothing: a named one ([col: e]) names a column of [rel]. */
  args(scope: Scope, rel: Name, args: Expr[]): void {
    for (const a of args) {
      if (a.k === "named") {
        this.col(rel, a.col, false);
        this.expr(scope, a.e);
      } else this.expr(scope, a);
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
    for (const arg of args) {
      // [col: e]: the column, and its value as if written in the column's place
      if (arg.k === "named" && !synthetic) this.col(rel, arg.col, false);
      const a = arg.k === "named" ? arg.e : arg;
      if (a.k === "rest") continue;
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

  body(lits: Literal[], scope: Scope = []): Scope {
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

  /** A template's tree: what it binds ({for ...}, {with ...}, {if ...}) is known inside. */
  items(scope: Scope, items: TItem[]): void {
    for (const it of items) {
      switch (it.k) {
        case "elem": this.elem(scope, it.el); break;
        case "textExpr": this.expr(scope, it.e); break;
        case "for": case "with": this.items(this.body(it.lits, scope), it.body); break;
        case "if": this.items(this.body([{ l: "expr", e: it.e }], scope), it.body); break;
        case "text": break;
      }
    }
  }

  elem(scope: Scope, el: TElem): void {
    if (el.tag.includes("-") && (this.parts.has(el.tag) || !this.widgets)) {
      // <changes-tab p={p}/>: the part, and its parameters by name
      const pt = this.parts.get(el.tag);
      this.add("part", { name: el.tag, ...el.tagSpan }, pt ? `part:${el.tag}` : undefined, false);
      for (const [a, v] of el.attrs) {
        const known = pt?.decl.params.some((x) => x.name.name === a.name);
        this.add("param", a, known ? `partparam:${el.tag}.${a.name}` : undefined, false);
        if (v.k === "expr") this.expr(scope, v.e);
      }
      return;
    }
    if (el.key) this.expr(scope, el.key);
    for (const [, v] of el.attrs) if (v.k === "expr") this.expr(scope, v.e);
    this.items(scope, el.kids);
  }

  decl(d: Decl): void {
    switch (d.d) {
      case "checked":
        this.decl(d.inner);
        return;
      case "page":
        // what is written in the template ({for ...}, {expressions}, keys) resolves
        // like the bodies and heads of the rules it stands for
        this.items([], d.items);
        return;
      case "part": {
        // its parameters are known in its tree, and named by the tags that use it
        this.add("part", d.name, `part:${d.name.name}`, true);
        const scope: Scope = d.params.map((x) => {
          const target = `partparam:${d.name.name}.${x.name.name}`;
          this.add("param", x.name, target, true);
          this.paramTargets.add(target);
          return { name: x.name.name, target };
        });
        this.items(scope.reverse(), d.items);
        return;
      }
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
        for (const arg of d.args) {
          if (arg.k === "named") this.col(d.rel, arg.col, false);
          const a = arg.k === "named" ? arg.e : arg;
          if (a.k === "var" && !scope.some((v) => v.name === a.name)) scope = this.bindVar(scope, { name: a.name, start: a.start, end: a.end });
          else this.expr(scope, a);
        }
        d.conds.forEach((c) => this.expr(scope, c));
        for (const g of d.goals) {
          this.rel(g.rel);
          this.apps.push({ rel: g.rel, args: g.args });
          this.args(scope, g.rel, g.args);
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
        this.args(scope, d.head.name, d.head.args);
        if (d.head.aggCol) this.col(d.head.name, d.head.aggCol, false);
        if (d.head.aggCall && d.head.aggCall.k === "call") this.add("builtin", d.head.aggCall.f, `builtin:${d.head.aggKind}`, false);
        if (d.head.agg) this.expr(scope, d.head.agg);
        return;
      }
      case "init":
        this.rel(d.name);
        this.apps.push({ rel: d.name, args: d.args });
        this.args([], d.name, d.args);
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
          for (const arg of h.args) {
            if (arg.k === "named") this.col(h.name, arg.col, false);
            const a = arg.k === "named" ? arg.e : arg;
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
        for (const arg of d.args) {
          if (arg.k === "named") this.col(d.rel, arg.col, false);
          const a = arg.k === "named" ? arg.e : arg;
          if (a.k === "var") scope = this.bindVar(scope, { name: a.name, start: a.start, end: a.end });
        }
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
      this.args(scope, e.f, e.args);
    } else if (e.k === "bin" && (e.op === "&&" || e.op === "||")) {
      this.propRhs(scope, e.a);
      this.propRhs(scope, e.b);
    } else this.expr(scope, e);
  }
}

/**
 * Where [use "path"] points: "std/..." is the outcome-lang checkout's std/
 * ([root], OL_STD, the nearest one above [dir], or beside a directory above it,
 * as friendzi-ol sits beside outcome-lang), else the std/ the extension was
 * built with; other paths are relative to [dir].
 */
export function modulePath(file: string, dir: string, root?: string): string | undefined {
  if (!file.startsWith("std/")) {
    const p = path.resolve(dir, file);
    return !elsewhere(p, dir) && existsSync(p) ? p : undefined;
  }
  if (root && existsSync(path.join(root, file))) return path.join(root, file);
  // OL_STD, as the compiler reads it
  const env = process.env.OL_STD;
  if (env && existsSync(path.join(env, file.slice(4)))) return path.join(env, file.slice(4));
  for (let d = dir; ; d = path.dirname(d)) {
    for (const c of [path.join(d, file), path.join(d, "outcome-lang", file)]) if (existsSync(c)) return c;
    if (path.dirname(d) === d) break;
  }
  // the std/ the extension was built with (dist/std, beside the server)
  const bundled = path.join(__dirname, "std", file.slice(4));
  return existsSync(bundled) ? bundled : undefined;
}

/**
 * Whether [p] is on another machine than [dir]: a Windows path \\HOST\SHARE\...
 * Only to look for such a file connects to HOST, and signs in there, and this
 * looks as soon as a program is opened.
 */
export function elsewhere(p: string, dir: string, paths: Pick<typeof path, "parse" | "resolve"> = path): boolean {
  const root = (f: string) => paths.parse(paths.resolve(f)).root.toLowerCase();
  return root(p).startsWith("\\\\") && root(p) !== root(dir);
}

/** The most files read for one program: instances of modules that use instances multiply. */
const MAX_MODULES = 1_000;

/**
 * The modules [decls] use, parsed: each file once, and once more for each instance
 * ([use FILE as NAME]), which has its own copy of the files its module uses.
 */
function loadModules(
  decls: Decl[], dir: string, root: string | undefined, seen: Set<string>, stack: string[], read = { files: 0 },
): Module[] {
  const out: Module[] = [];
  for (const d of decls) {
    if (d.d !== "use") continue;
    const p = modulePath(d.file, dir, root);
    if (!p || (seen.has(p) && !d.as) || read.files >= MAX_MODULES) continue;
    if (!d.as) seen.add(p);
    read.files++;
    let msrc: string;
    try {
      msrc = readFileSync(p, "utf8");
    } catch {
      continue;
    }
    const parsed = parseProgram(msrc);
    // (a module that uses itself as an instance is not read again)
    if (stack.includes(p)) continue;
    out.push({ use: d, file: p, src: msrc, decls: parsed.decls, modules: loadModules(parsed.decls, path.dirname(p), root, d.as ? new Set([...stack, p]) : seen, [...stack, p], read) });
  }
  return out;
}

/** The files userOf has read, by path, while they are unchanged. */
const fileCache = new Map<string, { mtime: number; src: string }>();

function readCached(p: string): string | undefined {
  try {
    const mtime = statSync(p).mtimeMs;
    const hit = fileCache.get(p);
    if (hit && hit.mtime === mtime) return hit.src;
    const src = readFileSync(p, "utf8");
    fileCache.set(p, { mtime, src });
    return src;
  } catch {
    return undefined;
  }
}

/**
 * A program that uses [file] as a module: a .ol file in its directory, or the one or two
 * above it, with a [use] that names it. A module opened on its own is checked as part of
 * that program, whose other files declare what it names.
 */
export function userOf(file: string, root?: string): { file: string; src: string } | undefined {
  let dir = path.dirname(file);
  for (let up = 0; up < 3; up++) {
    let names: string[] = [];
    try {
      names = readdirSync(dir).filter((f) => f.endsWith(".ol")).sort();
    } catch {
      names = [];
    }
    for (const f of names) {
      const p = path.join(dir, f);
      if (p === file) continue;
      const src = readCached(p);
      if (src === undefined) continue;
      for (const m of src.matchAll(/^\s*use\s+"([^"]+)"/gm))
        if (modulePath(m[1], dir, root) === file) return { file: p, src };
    }
    const parent = path.dirname(dir);
    if (parent === dir) break;
    dir = parent;
  }
  return undefined;
}

/** The module read from [file] among [ms] and the modules they use. */
function findModule(ms: Module[], file: string): Module | undefined {
  for (const m of ms) {
    if (m.file === file) return m;
    const sub = findModule(m.modules, file);
    if (sub) return sub;
  }
  return undefined;
}

/** [file]: where the program is, so the modules it uses can be read; [root]: the outcome-lang checkout. */
export function analyze(src: string, file?: string, root?: string): Analysis {
  const parsed = parseProgram(src);
  const self = file ? path.resolve(file) : "";
  let modules = file ? loadModules(parsed.decls, path.dirname(file), root, new Set([self]), [self]) : [];
  // a module of a program: checked with what the program's other files declare (this
  // file as it is in the editor, in place of the one on disk)
  let user: Program | undefined;
  const u = file ? userOf(self, root) : undefined;
  if (u) {
    const up = parseProgram(u.src);
    const umods = loadModules(up.decls, path.dirname(u.file), root, new Set([u.file]), [u.file]);
    const me = findModule(umods, self);
    if (me) {
      me.decls = parsed.decls;
      me.src = src;
      modules = me.modules;
      user = { decls: up.decls, src: u.src, file: u.file, modules: umods };
    }
  }
  const result = check(parsed.decls, src, modules, file && self, user);
  const others: Analysis["others"] = [];
  const collect = (ms: Module[]) => {
    for (const m of ms) {
      if (m.file !== self) others.push({ file: m.file, src: m.src, decls: m.decls });
      collect(m.modules);
    }
  };
  if (user) others.push({ file: user.file, src: user.src, decls: user.decls });
  collect(user ? user.modules : modules);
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
  const r = new Resolver(rels, fns, cases, types, result.parts, result.widgets);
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
    parts: result.parts,
    file: file && self,
    others,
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
