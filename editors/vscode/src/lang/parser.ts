// Recursive-descent parser for .ol programs: a port of runtime/lang/parser.ml.
//
// The OCaml parser stops at the first error. This one records it and skips to
// the next declaration, so the rest of the file can still be navigated.

import {
  Column, Decl, EnumCase, Expr, ExprDesc, Head, Literal, MAX_TYPE_PARTS, MatchCase, Name, Param, Role, RouteSeg, Span, TBool, THtml, TInt,
  StackStmt, TStr, TUnit, Ty, UpdateKind, childExprs,
} from "./ast";
import { Comment, LexError, Token, showToken, tokenize } from "./lexer";
import { SubParser, pageRelDecls, parseTemplate } from "./page";
import { ParseError } from "./parseError";

export interface SyntaxError {
  start: number;
  end: number;
  message: string;
}

export interface ParseResult {
  decls: Decl[];
  tokens: Token[];
  comments: Comment[];
  errors: SyntaxError[];
  /** The program means what it says, but says it in a way that is discouraged. */
  warnings: SyntaxError[];
  /** Where the program names its own types in type positions (a column's, a parameter's). */
  typeRefs: Name[];
}

type WithoutSpan<T> = T extends unknown ? Omit<T, "pos" | "start" | "end"> : never;

const DECL_KWS = new Set(["input", "state", "view", "output", "init", "fn", "answers", "next", "from", "enum"]);

/** What a program parses with, shared by the parsers of its pieces (templates, a relation block's lines). */
interface Shared {
  /** [type name = T.]: names for types, each from its declaration to the end of its file. */
  aliases: Map<string, Ty>;
  /** The views of route blocks named after their routes, in this program. */
  routeNames: Set<string>;
  warnings: SyntaxError[];
  /** Where the program names its own types (enums, newtypes, names for types) in type positions. */
  typeRefs: Name[];
}

class Parser {
  i = 0;
  private frames: { name: string; capacity: number }[] = [];
  private expanded = 0;
  private activeTparams: string[] = [];
  constructor(private toks: Token[], private src: string, private shared: Shared) {}

  peek(): Token { return this.toks[this.i]; }
  peek2(): Token { return this.toks[Math.min(this.i + 1, this.toks.length - 1)]; }
  peekAt(k: number): Token { return this.toks[Math.min(this.i + k, this.toks.length - 1)]; }
  advance(): Token { const t = this.toks[this.i]; if (t.kind !== "eof") this.i++; return t; }
  prevEnd(): number { return this.i > 0 ? this.toks[this.i - 1].end : 0; }

  isSym(s: string, t = this.peek()): boolean { return t.kind === "sym" && t.text === s; }
  isKw(s: string, t = this.peek()): boolean { return t.kind === "kw" && t.text === s; }
  isIdent(s: string, t = this.peek()): boolean { return t.kind === "ident" && t.text === s; }

  fail(msg: string, t = this.peek()): never {
    throw new ParseError(t.start, Math.max(t.end, t.start + 1), msg);
  }

  expectSym(s: string): Token {
    if (this.isSym(s)) return this.advance();
    this.fail(`expected ${s} but found ${showToken(this.peek())}`);
  }

  expectKw(s: string): Token {
    if (this.isKw(s)) return this.advance();
    this.fail(`expected ${s} but found ${showToken(this.peek())}`);
  }

  /** The "." that ends a rule, fn, init, key or property. */
  expectDot(what: string): Token {
    if (this.isSym(".")) return this.advance();
    this.fail(`expected . to end the ${what}, but found ${showToken(this.peek())} (rules, fn, init, key, answers and always end with .)`);
  }

  private static readonly SOFT_KW = new Set([
    "from", "by", "match", "state", "input", "output", "view", "init",
    "next", "answers", "fold", "foldl", "with", "enum",
  ]);
  private static readonly SOFT_EXPR_KW = new Set([
    "from", "by", "state", "input", "output", "view", "init",
    "next", "answers", "enum",
  ]);
  private isNameTok(t: Token): boolean {
    return t.kind === "ident" || (t.kind === "kw" && Parser.SOFT_KW.has(t.text));
  }
  private kwAsVarFollow(): boolean {
    const t = this.peek2();
    if (t.kind === "proj" || t.kind === "field" || t.kind === "eof") return true;
    if (t.kind === "sym")
      return [",", ")", "]", ".", "==", "!=", "+", "-", "*", "/", "%", "++",
        "<", "<=", ">", ">=", "&&", "||", "::", ":", ";", "}"].includes(t.text);
    if (t.kind === "kw") return ["then", "else", "in", "from", "with", "by"].includes(t.text);
    return false;
  }

  ident(): Name {
    const t = this.peek();
    if (this.isNameTok(t)) {
      this.advance();
      return { name: t.text, start: t.start, end: t.end };
    }
    this.fail(`expected a name but found ${showToken(t)}`);
  }

  /** A column or parameter's name, up to its type: [name:]. */
  typedName(what: string): Name {
    const x = this.ident();
    if (this.isSym(":")) this.advance();
    else if (this.isSym(",") || this.isSym(")")) this.fail(`the ${what} ${x.name} needs a type, like ${x.name}: int or ${x.name}: str`);
    else this.fail(`expected : and a type after ${x.name} but found ${showToken(this.peek())}`);
    return x;
  }

  sepBy<T>(f: () => T, sep: string): T[] {
    const out = [f()];
    while (this.isSym(sep)) {
      this.advance();
      out.push(f());
    }
    return out;
  }

  listUntil<T>(f: () => T, close: string): T[] {
    return this.isSym(close) ? [] : this.sepBy(f, ",");
  }

  /** At "(", the parts that follow are named ("(id: ..."): a record. */
  namedParts(at = this.i): boolean {
    const a = this.toks[at + 1];
    const b = this.toks[at + 2];
    return !!a && !!b && this.isNameTok(a) && b.kind === "sym" && b.text === ":";
  }

  recordNames(at: Token, fs: string[]): void {
    fs.forEach((f, i) => {
      if (fs.slice(0, i).includes(f)) this.fail(`the record names ${f} twice`, at);
    });
  }

  /** [ok<T>(], [err<T>(]: a result constructor, not a comparison ok < x. */
  resultCtor(): boolean {
    const save = this.i;
    try {
      this.advance();
      this.advance();
      this.parseType();
      return this.isSym(">") && this.isSym("(", this.peek2());
    } catch (e) {
      if (e instanceof ParseError) return false;
      throw e;
    } finally {
      this.i = save;
    }
  }

  parseType(): Ty {
    const t = this.peek();
    if (t.kind === "ident") {
      switch (t.text) {
        case "int": this.advance(); return TInt;
        case "str": this.advance(); return TStr;
        case "bool": this.advance(); return TBool;
        case "unit": this.advance(); return TUnit;
        case "html": this.advance(); return THtml;
        case "list":
        case "option": {
          this.advance();
          this.expectSym("<");
          const elem = this.parseType();
          this.expectSym(">");
          return { t: t.text === "list" ? "list" : "opt", elem };
        }
        case "result":
          if (this.isSym("<", this.peek2())) {
            this.advance();
            this.expectSym("<");
            const ok = this.parseType();
            this.expectSym(",");
            const err = this.parseType();
            this.expectSym(">");
            return { t: "result", ok, err };
          }
      }
      // a declared enum, type variable, or a name for a type
      this.advance();
      if (this.activeTparams.includes(t.text)) return { t: "var", name: t.text };
      this.shared.typeRefs.push({ name: t.text, start: t.start, end: t.end });
      return this.shared.aliases.get(t.text) ?? { t: "enum", name: t.text };
    } else if (this.isSym("(") && !this.namedParts()) {
      this.advance();
      const ts = this.listUntil(() => this.parseType(), ")");
      this.expectSym(")");
      return nest(ts);
    } else if (this.isSym("(")) {
      // (id: int, title: str): a record
      this.advance();
      const fs = this.listUntil((): [string, Ty] => {
        const f = this.ident();
        this.expectSym(":");
        return [f.name, this.parseType()];
      }, ")");
      this.expectSym(")");
      this.recordNames(t, fs.map(([f]) => f));
      return { t: "rec", fs };
    }
    this.fail(`expected a type but found ${showToken(t)}`);
  }

  mk(desc: ExprDesc, pos: number, start: number): Expr {
    return { ...desc, pos, start, end: this.prevEnd() } as Expr;
  }

  parseExpr(): Expr {
    const t = this.peek();
    const p = t.start;
    if (this.isKw("if")) {
      this.advance();
      const c = this.parseExpr();
      this.expectKw("then");
      const a = this.parseExpr();
      this.expectKw("else");
      const b = this.parseExpr();
      return this.mk({ k: "if", c, a, b }, p, p);
    }
    if (this.isKw("let")) {
      this.advance();
      const x = this.ident();
      this.expectSym("=");
      const a = this.parseExpr();
      this.expectKw("in");
      const b = this.parseExpr();
      return this.mk({ k: "let", x, a, b }, p, p);
    }
    if (this.isKw("match") && !this.kwAsVarFollow()) {
      // match e with none => a | some(x) => b   (either case first), and by
      // cases: Toggle => a | Rect(w, h) => b | ok(x) => c | _ => d
      this.advance();
      const e = this.parseExpr();
      this.expectKw("with");
      const kase = (): MatchCase => {
        const c = this.peek();
        let name: Name;
        if (this.isKw("none")) {
          this.advance();
          name = { name: "none", start: c.start, end: c.end };
        } else if (c.kind === "ident") name = this.ident();
        else this.fail(`expected a case (a name, Name(x, ...), none, some(x), ok(x), err(e) or _) but found ${showToken(c)}`);
        let vars: Name[] = [];
        if (this.isSym("(")) {
          this.advance();
          vars = this.listUntil(() => this.ident(), ")");
          this.expectSym(")");
        }
        this.expectSym("=>");
        return { name, vars, body: this.parseExpr() };
      };
      const cases = [kase()];
      while (this.isSym("|")) {
        this.advance();
        cases.push(kase());
      }
      if (cases.length === 2) {
        const [c1, c2] = cases;
        const isNone = (c: MatchCase) => c.name.name === "none" && c.vars.length === 0;
        const isSome = (c: MatchCase) => c.name.name === "some" && c.vars.length === 1;
        const n = isNone(c1) && isSome(c2) ? c1 : isSome(c1) && isNone(c2) ? c2 : undefined;
        const s = n === c1 ? c2 : n === c2 ? c1 : undefined;
        if (n && s) return this.mk({ k: "match", e, none: n.body, x: s.vars[0], some: s.body }, p, p);
      }
      return this.mk({ k: "matchCases", e, cases }, p, p);
    }
    if ((this.isKw("fold") || this.isKw("foldl")) && !this.kwAsVarFollow()) {
      const k = this.advance().text as "fold" | "foldl";
      const l = this.parseExpr();
      this.expectKw("from");
      const init = this.parseExpr();
      this.expectKw("with");
      this.expectSym("(");
      const x = this.ident();
      this.expectSym(",");
      const acc = this.ident();
      this.expectSym(")");
      this.expectSym("=>");
      const body = this.parseExpr();
      return this.mk({ k, l, init, x, acc, body }, p, p);
    }
    return this.parseOr();
  }

  binary(next: () => Expr, ops: string[]): Expr {
    let a = next();
    for (;;) {
      const t = this.peek();
      if (t.kind === "sym" && ops.includes(t.text)) {
        this.advance();
        const b = next();
        a = this.mk({ k: "bin", op: t.text, a, b }, t.start, a.start);
      } else return a;
    }
  }

  parseOr = (): Expr => this.binary(this.parseAnd, ["||"]);
  parseAnd = (): Expr => this.binary(this.parseCmp, ["&&"]);

  parseCmp = (): Expr => {
    const a = this.parseCons();
    const t = this.peek();
    if (t.kind === "sym" && ["==", "!=", "<", "<=", ">", ">="].includes(t.text)) {
      this.advance();
      const b = this.parseCons();
      return this.mk({ k: "bin", op: t.text, a, b }, t.start, a.start);
    }
    return a;
  };

  // x :: xs, right-associative
  parseCons = (): Expr => {
    const a = this.parseAdd();
    const t = this.peek();
    if (this.isSym("::")) {
      this.advance();
      const b = this.parseCons();
      return this.mk({ k: "bin", op: "::", a, b }, t.start, a.start);
    }
    return a;
  };

  parseAdd = (): Expr => this.binary(this.parseMul, ["+", "-", "++"]);
  parseMul = (): Expr => this.binary(this.parseUnary, ["*", "/", "%"]);

  parseUnary = (): Expr => {
    const t = this.peek();
    if (this.isSym("!") || this.isSym("-")) {
      this.advance();
      const a = this.parseUnary();
      return this.mk({ k: "un", op: t.text, a }, t.start, t.start);
    }
    if (this.isKw("not")) {
      // not fact(...), not (a(x), b(x)): only in rule bodies (formulas.ts)
      this.advance();
      const a = this.parseUnary();
      return this.mk({ k: "un", op: "not", a }, t.start, t.start);
    }
    if (this.isKw("if") || this.isKw("let")) return this.parseExpr();
    if ((this.isKw("fold") || this.isKw("foldl") || this.isKw("match")) && !this.kwAsVarFollow()) return this.parseExpr();
    return this.parsePostfix();
  };

  parsePostfix(): Expr {
    let a = this.parsePrimary();
    for (;;) {
      const t = this.peek();
      if (t.kind === "field") {
        this.advance();
        a = this.mk({ k: "field", a, f: { name: t.text, start: t.start + 1, end: t.end } }, t.start, a.start);
        continue;
      }
      if (t.kind === "proj") {
        this.advance();
        a = this.mk({ k: "proj", a, n: t.num! }, t.start, a.start);
        continue;
      }
      if (this.isKw("with") && this.isSym("(", this.peek2()) && this.namedParts(this.i + 1)) {
        // r with (title: "y"): a record with some of its fields changed
        this.advance();
        this.advance();
        const fs = this.sepBy(() => {
          const name = this.ident();
          this.expectSym(":");
          return { name, e: this.parseExpr() };
        }, ",");
        this.expectSym(")");
        this.recordNames(t, fs.map((f) => f.name.name));
        a = this.mk({ k: "with", a, fs }, t.start, a.start);
        continue;
      }
      return a;
    }
  }

  private charge(n: number, at: Token): void {
    if (n > 65536 - this.expanded) this.fail("exceeds the 65536-token source expansion budget", at);
    this.expanded += n;
  }

  private frame(t: Token): number {
    const f = this.frames.find((item) => item.name === t.text);
    if (!f) this.fail(`no scratch array named ${t.text} in this scope`, t);
    return f.capacity;
  }

  private staticIndex(e: Expr): boolean {
    return e.k === "int" || (e.k === "un" && e.op === "-" && e.a.k === "int");
  }

  private stackLimit(what: string): number {
    const t = this.peek();
    if (t.kind !== "int" || t.num! < 1 || t.num! > 64) this.fail(`${what} needs a literal bound from 1 through 64`);
    this.advance(); return t.num!;
  }

  private parseStack(): Expr {
    const start = this.advance(), frame = this.ident();
    if (frame.name === "return") this.fail("return cannot be the name of a scratch array", start);
    this.expectSym("["); const capacity = this.stackLimit("stack"); this.expectSym("]"); this.expectSym("{");
    const before = this.i + this.expanded, previous = this.frames;
    this.frames = [{ name: frame.name, capacity }, ...previous];
    let result: Expr | undefined;
    const statements = (top: boolean, names: Set<string>): StackStmt[] => {
      const out: StackStmt[] = [];
      const expr = () => {
        const t = this.peek(), e = this.parseExpr();
        const literalSlot = e.k === "slot" && this.staticIndex(e.index);
        if (!literalSlot && !this.staticIndex(e) && !["str", "bool", "unit", "var"].includes(e.k)) {
          this.charge(3 * names.size, t);
        }
        return e;
      };
      for (;;) {
        const t = this.peek();
        if (!top && this.isSym("}")) { this.advance(); return out; }
        if (this.isIdent("return")) {
          if (!top) this.fail("use 'if condition return value.' inside a stack loop");
          this.advance(); result = expr(); this.expectSym("."); this.expectSym("}"); return out;
        }
        if (this.isKw("let")) {
          this.advance(); const name = this.ident(); this.expectSym("=");
          const value = expr(); this.expectSym("."); out.push({ k: "local", name, value }); names.add(name.name);
        } else if (this.isKw("if")) {
          this.advance(); const condition = expr();
          if (!this.isIdent("return")) this.fail("expected return");
          this.advance(); const value = expr(); this.expectSym("."); out.push({ k: "early", condition, value });
        } else if (this.isIdent("for") && this.peek2().kind === "ident") {
          this.advance(); const name = this.ident(); this.expectKw("in");
          const count = this.stackLimit("stack for"); this.expectSym("{");
          const from = this.i + this.expanded;
          const body = statements(false, new Set(names).add(name.name));
          this.charge(count * (3 + this.i + this.expanded - from), t);
          out.push({ k: "loop", name, count, body });
        } else if (t.kind === "ident" && this.isSym("[", this.peek2())) {
          const n = this.frame(t), dest = this.ident(); this.expectSym("["); const index = expr();
          this.expectSym("]"); this.expectSym("="); const value = expr(); this.expectSym(".");
          this.charge(8 + (this.staticIndex(index) ? 1 : 8 * n), t);
          out.push({ k: "store", frame: dest, index, value });
        } else this.fail("expected a scratch assignment, let, for, conditional return or final return");
      }
    };
    try {
      const body = statements(true, new Set());
      this.charge(3 * capacity, start);
      if (this.i + this.expanded - before > 4096) this.fail("stack block exceeds the 4096-token expansion limit", start);
      return this.mk({ k: "stack", frame, capacity, statements: body, result: result! }, start.start, start.start);
    } finally { this.frames = previous; }
  }

  parsePrimary(): Expr {
    const t = this.peek();
    const p = t.start;
    switch (t.kind) {
      case "int": this.advance(); return this.mk({ k: "int", n: t.num!, text: t.text }, p, p);
      case "string": this.advance(); return this.mk({ k: "str", s: t.text }, p, p);
      case "kw":
        if (t.text === "true" || t.text === "false") {
          this.advance();
          return this.mk({ k: "bool", b: t.text === "true" }, p, p);
        }
        if (t.text === "nil") {
          this.advance();
          if (!this.isSym("<")) this.fail("write an empty list with its element type, like nil<str> or nil<(int, str)>");
          this.expectSym("<");
          const ty = this.parseType();
          this.expectSym(">");
          return this.mk({ k: "nil", ty }, p, p);
        }
        if (t.text === "none") {
          this.advance();
          if (this.isSym("<")) {
            this.expectSym("<");
            const ty = this.parseType();
            this.expectSym(">");
            return this.mk({ k: "none", ty }, p, p);
          }
          return this.mk({ k: "none" }, p, p);
        }
        if (t.text === "not") this.fail("not is for rule bodies (not fact(...)); in an expression write !(condition)");
        if (Parser.SOFT_EXPR_KW.has(t.text) || (Parser.SOFT_KW.has(t.text) && this.kwAsVarFollow())) {
          this.advance();
          if (this.isSym("(")) {
            this.advance();
            const args = this.listUntil(() => this.parseArg(), ")");
            this.expectSym(")");
            return this.mk({ k: "call", f: { name: t.text, start: t.start, end: t.end }, args }, p, p);
          }
          return this.mk({ k: "var", name: t.text }, p, p);
        }
        break;
      case "ident": {
        if (t.text === "stack" && this.peek2().kind === "ident" && this.isSym("[", this.peekAt(2))) return this.parseStack();
        if (this.isSym("[", this.peek2())) {
          const n = this.frame(t), frame = this.ident(); this.expectSym("[");
          const index = this.parseExpr(); this.expectSym("]"); this.charge(this.staticIndex(index) ? 1 : 6 * n + 3, t);
          return this.mk({ k: "slot", frame, index }, p, p);
        }
        if ((t.text === "ok" || t.text === "err") && this.isSym("<", this.peek2()) && this.resultCtor()) {
          // ok<E>(x), err<T>(e): the other side's type is written, as for none<T>
          this.advance();
          this.expectSym("<");
          const ty = this.parseType();
          this.expectSym(">");
          this.expectSym("(");
          const a = this.parseExpr();
          this.expectSym(")");
          return this.mk({ k: t.text === "ok" ? "ok" : "err", ty, a }, p, p);
        }
        const f2 = this.peek2();
        const paren = this.toks[this.i + 2];
        if (t.text !== "_" && f2.kind === "field" && paren && paren.kind === "sym" && paren.text === "(") {
          // [login.allowed(rid, k)]: a relation or function of a module instance
          this.advance();
          this.advance();
          this.advance();
          const args = this.listUntil(() => this.parseArg(), ")");
          this.expectSym(")");
          return this.mk({ k: "call", f: { name: `${t.text}.${f2.text}`, start: t.start, end: f2.end }, args }, p, p);
        }
        this.advance();
        if (t.text === "_") return this.mk({ k: "wild" }, p, p);
        if (this.isSym("(")) {
          const start = this.i + this.expanded;
          this.advance();
          const args = this.listUntil(() => this.parseArg(), ")");
          this.expectSym(")");
          if (t.text === "bounded_iter" && args.length === 5 && args[0].k === "int" &&
              args[0].n >= 1 && args[0].n <= 64 && args[2].k === "var") {
            this.charge(args[0].n * (this.i + this.expanded - start), t);
          }
          return this.mk({ k: "call", f: { name: t.text, start: t.start, end: t.end }, args }, p, p);
        }
        return this.mk({ k: "var", name: t.text }, p, p);
      }
      case "sym":
        if (t.text === "(" && this.namedParts()) {
          // (id: 1, title: "x"): a record
          this.advance();
          const fs = this.listUntil(() => {
            const name = this.ident();
            this.expectSym(":");
            return { name, e: this.parseExpr() };
          }, ")");
          this.expectSym(")");
          this.recordNames(t, fs.map((f) => f.name.name));
          return this.mk({ k: "record", fs }, p, p);
        }
        if (t.text === "(") {
          this.advance();
          const es = this.listUntil(() => this.parseExpr(), ")");
          this.expectSym(")");
          if (es.length === 0) return this.mk({ k: "unit" }, p, p);
          if (es.length === 1) return es[0];
          return this.mk({ k: "tuple", es }, p, p);
        }
        if (t.text === "[") {
          this.advance();
          if (this.isSym("]")) {
            this.advance();
            return this.mk({ k: "nil" }, p, p);
          }
          const es = this.sepBy(() => this.parseExpr(), ",");
          this.expectSym("]");
          return this.mk({ k: "list", es }, p, p);
        }
        break;
    }
    this.fail(`unexpected ${showToken(t)} in an expression`);
  }

  /**
   * An argument of a call: an expression, [col: e] (the column [col] of a relation) or
   * [..] (its other columns); the checker puts them in place (check.ts, resolveNamed).
   */
  parseArg(): Expr {
    const t = this.peek();
    const p = t.start;
    if (this.isNameTok(t) && this.isSym(":", this.peek2())) {
      this.advance();
      this.advance();
      const e = this.parseExpr();
      return { k: "named", col: nameOf(t), e, pos: p, start: p, end: e.end };
    }
    if (this.isSym(".") && this.isSym(".", this.peek2())) {
      const q = this.peek2();
      if (q.start !== t.end) this.fail("write the other columns as .. (two dots together)");
      this.advance();
      this.advance();
      return { k: "rest", pos: p, start: p, end: q.end };
    }
    return this.parseExpr();
  }

  parseHead(): Head {
    const p = this.peek().start;
    const name = this.ident();
    this.expectSym("(");
    const args = this.listUntil(() => this.parseArg(), ")");
    this.expectSym(")");
    // [n: count()]: the aggregate, named (the checker checks the name)
    const lastArg = args[args.length - 1];
    const named = lastArg?.k === "named" ? lastArg : undefined;
    const last = named ? named.e : lastArg;
    const agg = (h: Omit<Head, "name" | "args" | "pos">): Head => ({ name, args: args.slice(0, -1), ...h, aggCol: named?.col, pos: p });
    if (last && last.k === "call" && (last.f.name === "collect" || last.f.name === "collect0") && last.args.length === 1)
      return agg({ agg: last.args[0], aggCall: last, aggKind: last.f.name as "collect" | "collect0" });
    // count(), count0(), sum(e), sum0(e), min(e), max(e): aggregates over the body's solutions
    if (last && last.k === "call" && (last.f.name === "count" || last.f.name === "count0") && last.args.length === 0)
      return agg({ aggCall: last, aggKind: last.f.name as "count" | "count0" });
    if (last && last.k === "call" && ["sum", "sum0", "min", "max"].includes(last.f.name) && last.args.length === 1)
      return agg({ agg: last.args[0], aggCall: last, aggKind: last.f.name as "sum" | "sum0" | "min" | "max" });
    return { name, args, pos: p };
  }

  /** At "(": a list of names, ")" and "in" follow ([(k, x) in e]). */
  namesIn(): boolean {
    for (let k = 1; ; k += 2) {
      const a = this.toks[this.i + k];
      const b = this.toks[this.i + k + 1];
      if (!a || !this.isNameTok(a) || !b || b.kind !== "sym") return false;
      if (b.text === ",") continue;
      if (b.text === ")") return this.isKw("in", this.peekAt(k + 2));
      return false;
    }
  }

  /** At `some(` / `ok(` / `err(`: checks whether `pat) =` follows, returning the bound names if so. */
  private ctorBindPat(): { kind: "some" | "ok" | "err"; xs: Name[]; endIdx: number } | undefined {
    const t = this.peek();
    if (t.kind !== "ident" || (t.text !== "some" && t.text !== "ok" && t.text !== "err")) return undefined;
    if (!this.isSym("(", this.peek2())) return undefined;
    const at = (k: number) => this.toks[this.i + k];
    const a2 = at(2);
    if (!a2) return undefined;
    if (this.isNameTok(a2) && this.isSym(")", at(3)) && this.isSym("=", at(4))) {
      return { kind: t.text, xs: [nameOf(a2)], endIdx: this.i + 5 };
    }
    if (this.isSym("(", a2)) {
      const xs: Name[] = [];
      let k = 3;
      for (;;) {
        const nm = at(k);
        const sep = at(k + 1);
        if (!nm || !this.isNameTok(nm) || !sep || sep.kind !== "sym") return undefined;
        xs.push(nameOf(nm));
        if (sep.text === ",") { k += 2; continue; }
        if (sep.text === ")") {
          if (this.isSym(")", at(k + 2)) && this.isSym("=", at(k + 3))) {
            return { kind: t.text, xs, endIdx: this.i + k + 4 };
          }
          return undefined;
        }
        return undefined;
      }
    }
    return undefined;
  }

  parseLiteral(): Literal {
    const t = this.peek();
    const p = t.start;
    if (this.isKw("not")) {
      // not fact(...) on its own, or not as part of a formula over facts (formulas.ts)
      const e = this.parseExpr();
      if (e.k === "un" && e.op === "not" && e.a.k === "call") return { l: "not", rel: e.a.f, args: e.a.args, pos: p, start: p, end: e.a.end };
      return { l: "expr", e };
    }
    if (this.isNameTok(t) && this.isSym("=", this.peek2())) {
      const x = this.ident();
      this.advance();
      const e = this.parseExpr();
      return { l: "bind", x, e, pos: p, start: p, end: e.end };
    }
    const cb = this.ctorBindPat();
    if (cb) {
      this.i = cb.endIdx;
      const e = this.parseExpr();
      return { l: cb.kind, xs: cb.xs, e, pos: p, start: p, end: e.end };
    }
    if (this.isNameTok(t) && this.isKw("in", this.peek2())) {
      // x in e: one solution per element of the list e
      const x = this.ident();
      this.advance();
      const e = this.parseExpr();
      return { l: "in", xs: [x], e, pos: p, start: p, end: e.end };
    }
    if (this.isSym("(") && this.isNameTok(this.peek2()) && this.namesIn()) {
      // (k, x) in e: the parts of each element
      this.advance();
      const xs = this.sepBy(() => this.ident(), ",");
      this.expectSym(")");
      this.expectKw("in");
      const e = this.parseExpr();
      return { l: "in", xs, e, pos: p, start: p, end: e.end };
    }
    return { l: "expr", e: this.parseExpr() };
  }

  /** The declaration's text from [start] to its final ".", white space collapsed. */
  endDecl(start: number): string {
    const dot = this.expectSym(".");
    return collapse(this.src.slice(start, dot.end));
  }

  /** The body and the "." of a rule, after its head. */
  ruleRest(p: number, next: boolean, head: Head, update?: { kind: UpdateKind; kw: Name }): Decl {
    let body: Literal[] = [];
    if (this.isSym(":-")) {
      this.advance();
      body = this.sepBy(() => this.parseLiteral(), ",");
    }
    if (!this.isSym(".")) this.fail(`expected . to end the rule, but found ${showToken(this.peek())} (a rule is head :- literal, literal, ... .)`);
    this.advance();
    return { d: "rule", next, head, body, update, pos: p, start: p, end: this.prevEnd() };
  }

  /**
   * A declaration, or a block's declarations (docs/archive/research/blocks.md): on A { rules } and
   * otherwise { rules } are their rules with A (or unrouted(rid)) first in each body, a route
   * block is the route and its rules reading the route's view, and R(cols) { outcomes } is R's
   * declaration and the outcomes its lines stand for.
   */
  parseDecls(): Decl[] {
    const t = this.peek();
    if (this.isIdent("on") && this.peek2().kind === "ident") {
      // on say(rid, conn, room, text) { rules }: each rule with the fact first in its body
      this.advance();
      const a = this.parsePrimary();
      if (a.k !== "call") throw new ParseError(a.pos, Math.max(a.end, a.pos + 1), "on takes one fact, like on say(rid, conn, room, text) { ... }");
      const simple = (x: Expr): void => {
        if (x.k === "named") return simple(x.e);
        if (!(x.k === "var" || x.k === "wild" || x.k === "int" || x.k === "str" || x.k === "bool" || x.k === "unit" || x.k === "rest" ||
              (x.k === "un" && x.op === "-" && x.a.k === "int")))
          throw new ParseError(x.pos, Math.max(x.end, x.pos + 1), "the fact of an on block takes names, _ or constants; put conditions in its rules");
      };
      a.args.forEach(simple);
      const rules = this.blockRules(`the block on ${collapse(this.src.slice(a.start, a.end))}`, a, () => {});
      if (!rules.length) this.fail("this on block has no rules", t);
      return rules;
    }
    if (this.isIdent("otherwise") && this.isSym("{", this.peek2())) {
      // otherwise { rules }: for requests of no route's shape, unrouted(rid)
      // (or unrouted#req(rid, method, path) when method/path are referenced).
      this.advance();
      const at = { pos: t.start, start: t.start, end: t.end };
      const rid: Expr = {
        k: "call", f: { name: "unrouted", start: t.start, end: t.end }, args: [{ k: "var", name: "rid", ...at }], synthetic: true, ...at,
      };
      const rawRules = this.blockRules("otherwise", rid, () => {});
      if (!rawRules.length) this.fail("this otherwise block has no rules", t);
      const anyMp = rawRules.some((d) => {
        if (d.d !== "rule") return false;
        const names = declNames(d).map((x) => x.name);
        const hasReq = d.body.some((l) => l.l === "expr" && l.e.k === "call" && l.e.f.name === "request");
        return !hasReq && (names.includes("method") || names.includes("path"));
      });
      if (!anyMp) return rawRules;
      return rawRules.map((d) => {
        if (d.d !== "rule") return d;
        const names = declNames(d).map((x) => x.name);
        const hdReq: Expr = {
          k: "call", f: { name: "unrouted#req", start: t.start, end: t.end }, synthetic: true, ...at,
          args: [
            { k: "var", name: "rid", ...at },
            names.includes("method") ? { k: "var", name: "method", ...at } : { k: "wild", ...at },
            names.includes("path") ? { k: "var", name: "path", ...at } : { k: "wild", ...at },
          ],
        };
        return { ...d, body: [{ l: "expr" as const, e: hdReq }, ...d.body.slice(1)] };
      });
    }
    if (this.isIdent("route") && this.peek2().kind === "ident") return this.parseRoute();
    const d = this.parseDecl();
    if (d.d === "rel" && this.isSym("{")) return [d, ...this.relationBlock(d.name, d.cols.map((c) => c.name))];
    return [d];
  }

  /** One rule (or nested on-block) of a block, [atom] first in its body. */
  blockRuleOrOn(where: string, atom: Expr): Decl[] {
    const t = this.peek();
    if (this.isIdent("on") && this.peek2().kind === "ident") {
      this.advance();
      const a = this.parsePrimary();
      if (a.k !== "call") throw new ParseError(a.pos, Math.max(a.end, a.pos + 1), "on takes one fact, like on say(rid, conn, room, text) { ... }");
      const simple = (x: Expr): void => {
        if (x.k === "named") return simple(x.e);
        if (!(x.k === "var" || x.k === "wild" || x.k === "int" || x.k === "str" || x.k === "bool" || x.k === "unit" || x.k === "rest" ||
              (x.k === "un" && x.op === "-" && x.a.k === "int")))
          throw new ParseError(x.pos, Math.max(x.end, x.pos + 1), "the fact of an on block takes names, _ or constants; put conditions in its rules");
      };
      a.args.forEach(simple);
      const inner = this.blockRules(`the block on ${collapse(this.src.slice(a.start, a.end))}`, a, () => {});
      if (!inner.length) this.fail("this on block has no rules", t);
      return inner.map((d) => (d.d === "rule" ? { ...d, body: [{ l: "expr" as const, e: atom }, ...d.body], block: where } : d));
    }
    if ((this.isIdent("otherwise") && this.isSym("{", this.peek2())) ||
        (this.isIdent("route") && this.peek2().kind === "ident"))
      this.fail(`blocks do not nest: write this one outside ${where}`, t);
    const d = this.parseDecl();
    if (d.d === "rel" && this.isSym("{")) this.fail(`only rules go inside ${where}; write this declaration outside the block`, t);
    if (d.d !== "rule") this.fail(`only rules go inside ${where}; write this declaration outside the block`, t);
    return [{ ...d, body: [{ l: "expr", e: atom }, ...d.body], block: where }];
  }

  /** One rule of a block, [atom] first in its body. */
  blockRule(where: string, atom: Expr): Decl {
    const ds = this.blockRuleOrOn(where, atom);
    return ds[0];
  }

  /** { rule ... }, each rule with [atom] first in its body */
  blockRules(where: string, atom: Expr, check: (d: Decl) => void): Decl[] {
    this.expectSym("{");
    const out: Decl[] = [];
    while (!this.isSym("}")) {
      const t = this.peek();
      if (t.kind === "eof") this.fail(`${where} has no closing }`, t);
      for (const d of this.blockRuleOrOn(where, atom)) {
        check(d);
        out.push(d);
      }
    }
    this.advance();
    return out;
  }

  /** route METHOD "PATH" [form(...)] (=> NAME. | [as NAME] { rules; bad: rule; bad { rules } }) */
  parseRoute(): Decl[] {
    const p = this.peek().start;
    this.advance();
    const method = this.ident();
    const q = this.peek();
    if (q.kind !== "string") this.fail(`expected the route's path, a string, but found ${showToken(q)}`, q);
    this.advance();
    const path = q.text;
    if (path.length === 0 || path[0] !== "/") this.fail("a route's path starts with /", q);
    // where each segment's text is in the file (the path has no escapes, or the offsets are only close)
    let at = q.start + 1;
    const segs: RouteSeg[] = [];
    for (const seg of path.split("/")) {
      const segStart = at;
      at += seg.length + 1;
      if (seg === "") continue;
      const n = seg.length;
      if (n >= 2 && seg[0] === "{" && seg[n - 1] === "}") {
        const colon = seg.indexOf(":");
        if (colon < 0) this.fail("a path value is written {name: type}", q);
        const rawName = seg.slice(1, colon);
        const name = rawName.trim();
        const tyText = seg.slice(colon + 1, n - 1).trim();
        let ty: Ty;
        try {
          const lex = tokenize(tyText);
          if (lex.errors.length) throw new ParseError(0, 0, lex.errors[0].message);
          const sub = new Parser(lex.tokens, tyText, this.shared);
          ty = sub.parseType();
        } catch (e) {
          if (!(e instanceof ParseError)) throw e;
          this.fail(`${tyText} is not a type`, q);
        }
        const ns = segStart + 1 + (rawName.length - rawName.trimStart().length);
        segs.push({ param: { name, start: ns, end: ns + name.length }, ty });
      } else if (seg.includes("{") || seg.includes("}")) this.fail("a path segment is all text or one {name: type}", q);
      else segs.push({ lit: seg });
    }
    let form: Column[] = [];
    if (this.isIdent("form") && this.isSym("(", this.peek2())) {
      this.advance();
      this.expectSym("(");
      form = this.listUntil((): Column => {
        const f = this.ident();
        this.expectSym(":");
        return { name: f, ty: this.parseType() };
      }, ")");
      this.expectSym(")");
    }
    const route = (name: Name, named: boolean, block: boolean): Decl & { d: "route" } => ({
      d: "route", method, path, pathSpan: { start: q.start, end: q.end }, segs, form, name, named, block, pos: p, start: p, end: this.prevEnd(),
    });
    if (this.isSym("=>")) {
      this.advance();
      const name = this.ident();
      this.expectSym(".");
      return [route(name, true, false)];
    }
    if (this.isIdent("as") && this.peek2().kind === "ident") {
      this.advance();
      const name = this.ident();
      return this.routeBlock(route(name, true, true));
    }
    if (this.isSym("{")) {
      const name = this.routeName(method.name, segs);
      return this.routeBlock(route({ name, start: p, end: p + "route".length }, false, true));
    }
    this.fail(`expected => NAME. or a block { ... } after the route, but found ${showToken(this.peek())}`);
  }

  /** The view of a route block without [as NAME]: route_post_notes_id_pin. */
  routeName(method: string, segs: RouteSeg[]): string {
    const clean = (x: string) => x.toLowerCase().replace(/[^a-z0-9]/g, "_");
    const parts = segs.map((s) => ("lit" in s ? clean(s.lit) : s.param.name));
    const base = ["route", method.toLowerCase(), ...parts].join("_");
    for (let k = 1; ; k++) {
      const n = k === 1 ? base : `${base}_${k}`;
      if (!this.shared.routeNames.has(n)) {
        this.shared.routeNames.add(n);
        return n;
      }
    }
  }

  /** The rules of a route block: each reads the route's view, or (bad: / bad { }) its #bad view. */
  routeBlock(r: Decl & { d: "route" }): Decl[] {
    const where = `route ${r.method.name} ${r.path}`;
    const nameAt = r.name;
    const v = (n: Name): Expr => ({ k: "var", name: n.name, pos: n.start, start: n.start, end: n.end });
    const rid: Name = { name: "rid", start: nameAt.start, end: nameAt.end };
    const params: Name[] = [...r.segs.flatMap((s) => ("param" in s ? [s.param] : [])), ...r.form.map((c) => c.name)];
    const carried: Name[] = r.segs.flatMap((s) => ("param" in s && s.ty.t === "str" ? [s.param] : []));
    const atom = (name: string, args: Name[]): Expr => ({
      k: "call", f: { name, start: nameAt.start, end: nameAt.end }, args: args.map(v), synthetic: true,
      pos: nameAt.start, start: nameAt.start, end: nameAt.end,
    });
    const view = atom(r.name.name, [rid, ...params]);
    const bad = atom(`${r.name.name}#bad`, [rid, ...carried]);
    // in a bad request rid, the path's str values, and raw_<param> for any path segment or form field are known
    const rawParams = params.map((x) => `raw_${x.name}`);
    const lost = params.filter((x) => !carried.some((c) => c.name === x.name));
    const checkBad = (d: Decl) => {
      const hit = declNames(d).find((x) => lost.some((l) => l.name === x.name));
      if (hit)
        throw new ParseError(hit.start, Math.max(hit.end, hit.start + 1),
          `${hit.name} did not decode in a bad request: only rid${carried.map((c) => `, ${c.name}`).join("")} ${carried.length ? "are" : "is"} known here (use raw_${hit.name} for its raw text, or name another value differently)`);
    };
    const badOk = (t: Token) => {
      if (!params.length) this.fail("this route has no values to decode, so no request of its shape is bad", t);
    };
    this.expectSym("{");
    const tagged: { isBad: boolean; decl: Decl }[] = [];
    for (;;) {
      const t = this.peek();
      if (this.isSym("}")) { this.advance(); break; }
      if (t.kind === "eof") this.fail(`${where} has no closing }`, t);
      if (this.isIdent("bad") && this.isSym(":", this.peek2())) {
        badOk(t);
        this.advance();
        this.advance();
        const d = this.blockRule(`${where}, a bad request`, bad);
        checkBad(d);
        tagged.push({ isBad: true, decl: d });
      } else if (this.isIdent("bad") && this.isSym("{", this.peek2())) {
        badOk(t);
        this.advance();
        for (const d of this.blockRules(`${where}, a bad request`, bad, checkBad)) tagged.push({ isBad: true, decl: d });
      } else for (const d of this.blockRuleOrOn(where, view)) tagged.push({ isBad: false, decl: d });
    }
    const anyRaw = tagged.some(({ isBad, decl }) => isBad && declNames(decl).some((x) => rawParams.includes(x.name)));
    const rules = tagged.map(({ isBad, decl }) => {
      if (!(isBad && anyRaw) || decl.d !== "rule") return decl;
      const used = declNames(decl).map((x) => x.name);
      const rawArgs: Expr[] = rawParams.map((rn) =>
        used.includes(rn)
          ? { k: "var", name: rn, pos: nameAt.start, start: nameAt.start, end: nameAt.end }
          : { k: "wild", pos: nameAt.start, start: nameAt.start, end: nameAt.end });
      const hdRaw: Expr = {
        k: "call", f: { name: `${r.name.name}#bad_raw`, start: nameAt.start, end: nameAt.end },
        args: [v(rid), ...carried.map(v), ...rawArgs], synthetic: true,
        pos: nameAt.start, start: nameAt.start, end: nameAt.end,
      };
      return { ...decl, body: [{ l: "expr" as const, e: hdRaw }, ...decl.body.slice(1)] };
    });
    return [{ ...r, end: this.prevEnd() }, ...rules];
  }

  /**
   * key id. keep. always text != "". ...: each line read as the declaration it stands for
   * (key note(id). keep note. always note(id, text) => ...). The relation's name and columns
   * written into a line take their places in the declaration, so a rename finds each once.
   */
  relationBlock(name: Name, cols: Name[]): Decl[] {
    this.expectSym("{");
    const out: Decl[] = [];
    while (!this.isSym("}")) {
      const first = this.peek();
      if (first.kind === "eof") this.fail(`the block of ${name.name} has no closing }`, first);
      const item: Token[] = [];
      let depth = 0;
      while (this.peek().kind !== "eof" && (depth > 0 || !(this.isSym(".") || this.isSym("}")))) {
        if (this.isSym("{")) depth++;
        else if (this.isSym("}")) depth--;
        item.push(this.advance());
      }
      if (!this.isSym(".")) this.fail(`expected . to end this line of ${name.name}'s block`);
      item.push(this.advance());
      const toks = this.relationItem(name, cols, first, item);
      const sub = new Parser([...toks, { kind: "eof", text: "", start: first.start, end: first.start }], this.src, this.shared);
      sub.expanded = this.expanded;
      let d = sub.parseDecl();
      this.expanded = sub.expanded;
      if (sub.peek().kind !== "eof") sub.fail(`unexpected ${showToken(sub.peek())} in ${name.name}'s block`);
      const allowed = (x: Decl): boolean =>
        ["key", "keep", "rebuild", "transient", "prefer", "limit", "share", "partition", "own", "answers", "prop", "init"].includes(x.d) ||
        (x.d === "checked" && allowed(x.inner));
      if (!allowed(d)) this.fail("this does not go in a relation's block", first);
      if (d.d === "prop") {
        // the property as it reads written out: always note(id, text) => ...
        const cond = d.text.replace(/^always /, "").replace(/^next /, "");
        d = { ...d, text: `always ${d.next ? "next " : ""}${name.name}(${cols.map((c) => c.name).join(", ")}) => ${cond}` };
      }
      if (d.d === "checked" && d.inner.d === "prop") {
        const cond = d.inner.text.replace(/^checked /, "").replace(/^always /, "");
        d = {...d, inner: {...d.inner, text: `checked ${name.name}(${cols.map(c => c.name).join(", ")}) => ${cond}`}};
      }
      out.push(d);
    }
    this.advance();
    return out;
  }

  /** A relation block's line as the declaration it stands for. */
  relationItem(name: Name, cols: Name[], first: Token, item: Token[]): Token[] {
    const nm: Token = { kind: "ident", text: name.name, start: name.start, end: name.end };
    const sym = (text: string): Token => ({ kind: "sym", text, start: first.start, end: first.start });
    const colToks = cols.flatMap((c, i): Token[] => [...(i > 0 ? [sym(",")] : []), { kind: "ident", text: c.name, start: c.start, end: c.end }]);
    const [k, ...rest] = item;
    const is = (t: Token | undefined, kind: string, ...texts: string[]) => !!t && t.kind === kind && texts.includes(t.text);
    const untilDot = (ts: Token[]) => (ts.length && is(ts[ts.length - 1], "sym", ".") ? ts.slice(0, -1) : ts);
    const dot = sym(".");
    if (is(k, "ident", "key")) {
      if (is(rest[0], "sym", "(")) return [k, nm, ...rest];
      return [k, nm, sym("("), ...untilDot(rest), sym(")"), dot];
    }
    if (is(k, "ident", "checked")) {
      if (is(rest[0], "ident", "key", "always") || is(rest[0], "kw", "answers"))
        return [k, ...this.relationItem(name, cols, first, rest)];
      return [k, nm, sym("("), ...colToks, sym(")"), sym("=>"), ...rest];
    }
    if (is(k, "ident", "keep", "rebuild", "transient", "limit", "share", "partition")) return [k, nm, ...rest];
    if (is(k, "ident", "prefer") && rest.length) return [k, rest[0], nm, ...rest.slice(1)];
    if (is(k, "ident", "own") && is(rest[0], "sym", "(")) return [k, nm, ...rest];
    if (is(k, "ident", "own") && is(rest[0], "kw", "by") && is(rest[2], "sym", "(")) {
      // own by tab(id): the columns of the same names
      const inner = rest.slice(3);
      const close = inner.findIndex((t) => is(t, "sym", ")"));
      const keys = close < 0 ? inner : inner.slice(0, close);
      return [k, nm, sym("("), ...keys, sym(")"), ...rest];
    }
    if ((is(k, "kw", "answers") || is(k, "ident", "foreign", "promise")) && rest.length)
      return [k, nm, sym("("), rest[0], sym(")"), ...rest.slice(1)];
    if (is(k, "ident", "always")) {
      const next = is(rest[0], "kw", "next") ? [rest[0]] : [];
      return [k, ...next, nm, sym("("), ...colToks, sym(")"), sym("=>"), ...rest.slice(next.length)];
    }
    if (is(k, "kw", "init")) return [k, nm, ...rest];
    if (!k) this.fail(`an empty line in ${name.name}'s block`, first);
    this.fail(
      "a relation's block holds what is true of it: key, keep, rebuild, prefer, limit, share, partition, own, answers, foreign, promise, always and init. Rules go at the top level or in an on block",
      k);
  }

  parseDecl(): Decl {
    const t = this.peek();
    const p = t.start;
    const done = (d: WithoutSpan<Decl>): Decl => ({ ...d, pos: p, start: p, end: this.prevEnd() }) as Decl;
    const peek2Ident = this.peek2().kind === "ident";
    const word2 = peek2Ident ? this.peek2().text : undefined;
    const columns = (what: string): Column[] =>
      this.listUntil((): Column => {
        const c = this.typedName(what);
        return { name: c, ty: this.parseType() };
      }, ")");
    const plainColumns = (): Column[] =>
      this.listUntil((): Column => {
        const c = this.ident();
        this.expectSym(":");
        return { name: c, ty: this.parseType() };
      }, ")");

    if (t.kind === "kw" && (t.text === "input" || t.text === "state" || t.text === "view" || t.text === "output")) {
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = columns("column");
      this.expectSym(")");
      // a port: [input r(...) from media], [output r(...) to media]
      const w2 = this.peek2();
      const portName = w2.kind === "ident" && !["client", "server", "net"].includes(w2.text);
      let rel: Decl & { d: "rel" };
      if (this.isKw("from") && w2.kind === "ident" && w2.text === "stored") {
        // [input old_todo(...) from stored todo]: a stored table, read in its old shape when the database is migrated
        this.advance();
        const kw = nameOf(this.advance());
        const table = this.ident();
        if (t.text !== "input") this.fail("only an input reads a stored table", t);
        rel = done({ d: "rel", role: "input", name, cols, stored: { kw, table } }) as Decl & { d: "rel" };
      } else if (portName && (this.isKw("from") || this.isIdent("to"))) {
        const kw = nameOf(this.advance());
        const port = this.ident();
        rel = done({ d: "rel", role: t.text as Role, name, cols, port: { incoming: kw.name === "from", kw, name: port } }) as Decl & { d: "rel" };
      } else rel = done({ d: "rel", role: t.text as Role, name, cols }) as Decl & { d: "rel" };
      if (this.isSym(".")) this.advance(); // optional, like the other declarations'
      return { ...rel, end: this.prevEnd() };
    }
    if (this.isIdent("widget") && this.peek2().kind === "string") {
      // [widget "pad.js".]
      this.advance();
      const f = this.advance();
      this.endDecl(p);
      return done({ d: "widget", file: f.text, fileSpan: { start: f.start, end: f.end } });
    }
    if (this.isIdent("extern") && peek2Ident) {
      // [extern media = "node media.js".]
      this.advance();
      const name = this.ident();
      this.expectSym("=");
      const c = this.peek();
      if (c.kind !== "string") this.fail(`expected the handler's command (a string) but found ${showToken(c)}`);
      this.advance();
      this.endDecl(p);
      return done({ d: "extern", name, cmd: c.text });
    }
    if (this.isKw("init")) {
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseArg(), ")");
      this.expectSym(")");
      this.expectDot("init");
      return done({ d: "init", name, args });
    }
    if (this.isIdent("type") && peek2Ident && this.isSym("=", this.peekAt(2))) {
      // type point = (x: int, y: int).
      this.advance();
      const name = this.ident();
      this.expectSym("=");
      const ty = this.parseType();
      this.expectSym(".");
      if (this.shared.aliases.has(name.name)) this.fail(`the type ${name.name} is named twice`, t);
      // the types it names are written out in it: not without end
      let parts = 0;
      const count = (ty: Ty): void => {
        if (++parts > MAX_TYPE_PARTS) this.fail(`the type ${name.name} has more than 10000 parts with the types it names written out`, t);
        switch (ty.t) {
          case "list": case "opt": count(ty.elem); break;
          case "pair": count(ty.a); count(ty.b); break;
          case "result": count(ty.ok); count(ty.err); break;
          case "rec": ty.fs.forEach(([, x]) => count(x)); break;
        }
      };
      count(ty);
      this.shared.aliases.set(name.name, ty);
      return done({ d: "type", name, ty });
    }
    if (this.isKw("enum")) {
      // enum action = Toggle | Delete | Clear.
      // enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.  (cases with values)
      this.advance();
      const name = this.ident();
      this.expectSym("=");
      const cases: EnumCase[] = [];
      for (;;) {
        const q = this.peek();
        const c = this.ident();
        if (!(c.name[0] >= "A" && c.name[0] <= "Z"))
          this.fail(`the cases of an enum start with a capital letter (${capitalize(c.name)}), so they never look like variables`, q);
        let fields: Column[] = [];
        if (this.isSym("(")) {
          this.advance();
          fields = plainColumns();
          this.expectSym(")");
          if (!fields.length) this.fail(`${c.name}() has no values: write it ${c.name}`, q);
        }
        cases.push({ name: c, fields });
        if (!this.isSym("|")) break;
        this.advance();
      }
      this.expectSym(".");
      return done({ d: "enum", name, cases });
    }
    if ((this.isIdent("newtype") || this.isIdent("refine")) && peek2Ident) {
      // newtype UserId = int.   refine Title = str where len(value) > 0 && len(value) <= 200.
      const kw = nameOf(this.advance());
      const q = this.peek();
      const name = this.ident();
      if (!(name.name[0] >= "A" && name.name[0] <= "Z"))
        this.fail(`a ${kw.name}'s name starts with a capital letter (${capitalize(name.name)}), like a type of its own`, q);
      this.expectSym("=");
      const base = this.parseType();
      let pred: Expr | undefined;
      if (kw.name === "refine") {
        if (this.isIdent("where")) this.advance();
        else this.fail(`expected where (the condition its values meet) but found ${showToken(this.peek())}`);
        pred = this.parseExpr();
      }
      this.expectSym(".");
      return done({ d: "nominal", kw, name, base, pred });
    }
    if (this.isIdent("test") && this.peek2().kind === "string") {
      this.advance();
      const name = this.advance().text;
      this.expectSym("{");
      let depth = 1;
      while (depth > 0 && this.peek().kind !== "eof") {
        if (this.isSym("{")) depth++;
        else if (this.isSym("}")) depth--;
        this.advance();
      }
      if (depth !== 0) this.fail(`test ${JSON.stringify(name)} has no closing }`);
      return done({ d: "test", name });
    }
    if (this.isKw("fn")) {
      this.advance();
      const name = this.ident();
      let tparams: Name[] | undefined;
      if (this.isSym("<")) {
        this.advance();
        tparams = this.sepBy(() => this.ident(), ",");
        this.expectSym(">");
        tparams.forEach((tp, idx) => {
          if (tparams!.slice(0, idx).some((x) => x.name === tp.name))
            this.fail(`fn ${name.name} names type parameter ${tp.name} twice`, { kind: "ident", text: tp.name, start: tp.start, end: tp.end });
        });
      }
      const saved = this.activeTparams;
      this.activeTparams = (tparams ?? []).map((x) => x.name);
      try {
        this.expectSym("(");
        const params = this.listUntil((): Param => {
          const x = this.typedName("parameter");
          return { name: x, ty: this.parseType() };
        }, ")");
        this.expectSym(")");
        this.expectSym("=");
        const body = this.parseExpr();
        this.expectDot("fn");
        return done({ d: "fn", name, tparams, params, body });
      } finally {
        this.activeTparams = saved;
      }
    }
    if (this.isIdent("checked") && (this.isIdent("key", this.peek2()) || this.isIdent("always", this.peek2()) || this.isKw("answers", this.peek2()))) {
      // an outcome allowed to stay a run-time check when the compiler cannot prove it
      const kw = this.advance();
      const inner = this.parseDecl();
      return done({ d: "checked", kw: nameOf(kw), inner });
    }
    if (this.isIdent("checked") && peek2Ident) {
      const kw = this.advance();
      const rel = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseArg(), ")");
      this.expectSym(")");
      this.expectSym("=>");
      const rhs = this.parseExpr();
      const text = this.endDecl(p);
      const inner = done({d: "prop", next: false, rel, args, rhs, text});
      return done({d: "checked", kw: nameOf(kw), inner});
    }
    if (this.isIdent("key") && peek2Ident) {
      // "key" is only a keyword at the start of a declaration
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = this.listUntil(() => this.ident(), ")");
      this.expectSym(")");
      this.expectDot("key");
      return done({ d: "key", name, cols });
    }
    if (this.isIdent("limit") && peek2Ident) {
      // like "key", only a keyword at the start of a declaration
      this.advance();
      const name = this.ident();
      const k = this.peek();
      if (k.kind !== "int" || !(BigInt(k.text) <= 4611686018427387903n))
        this.fail(`a limit is a nonnegative machine-sized number of facts, not ${showToken(k)}`);
      this.advance();
      this.expectSym(".");
      return done({ d: "limit", name, n: k.num! });
    }
    if (this.isKw("answers")) {
      this.advance();
      const src = this.ident();
      this.expectSym("(");
      const key = this.ident();
      this.expectSym(")");
      this.expectKw("by");
      // the targets are alternatives: by response(rid) || redirect(rid). A comma between
      // them, the older spelling, still works but reads as "and" next to rule bodies, so it is a warning.
      const target = () => {
        const rel = this.ident();
        this.expectSym("(");
        const col = this.ident();
        this.expectSym(")");
        return { rel, col };
      };
      const targets = [target()];
      while (this.isSym("||") || this.isSym(",")) {
        const sep = this.advance();
        if (sep.text === ",")
          this.shared.warnings.push({ start: sep.start, end: sep.end, message: 'write the targets of answers with || between them (by a(rid) || b(rid)): a comma reads as "and"' });
        targets.push(target());
      }
      if (this.isKw("else")) {
        this.advance();
        const dflt = this.parseHead();
        if (dflt.aggCall) throw new ParseError(dflt.pos, dflt.name.end, "the default answer is one fact, without collect");
        this.expectDot("answers");
        return done({ d: "answers", src, key, targets, dflt });
      }
      this.expectDot("answers");
      return done({ d: "answers", src, key, targets });
    }
    if (this.isIdent("promise") && peek2Ident) {
      // promise created(rid) => next todo(rid).: every created fact of a tick has a todo
      // fact with its rid in the next state (checked on every tick)
      const kw = nameOf(this.advance());
      const src = this.ident();
      this.expectSym("(");
      const key = this.ident();
      this.expectSym(")");
      this.expectSym("=>");
      this.expectKw("next");
      const rel = this.ident();
      this.expectSym("(");
      const col = this.ident();
      this.expectSym(")");
      this.expectSym(".");
      const inner = done({ d: "answers", src, key, targets: [{ rel, col }] });
      return done({ d: "checked", kw, inner, form: "promise" });
    }
    if (this.isIdent("foreign") && peek2Ident) {
      // foreign tag(id) references todo(id).: every tag fact of the next state has a todo fact with its id
      const kw = nameOf(this.advance());
      const src = this.ident();
      this.expectSym("(");
      const key = this.ident();
      this.expectSym(")");
      if (this.isIdent("references")) this.advance();
      else this.fail(`expected references but found ${showToken(this.peek())}`);
      const rel = this.ident();
      this.expectSym("(");
      const col = this.ident();
      this.expectSym(")");
      this.expectSym(".");
      const inner = done({ d: "answers", src, key, targets: [{ rel, col }] });
      return done({ d: "checked", kw, inner, form: "foreign" });
    }
    if (this.isIdent("share") && peek2Ident) {
      this.advance();
      const name = this.ident();
      let to: { viewer: Name; col: Name } | undefined;
      if (this.isIdent("to")) {
        // [share player to viewer by lobby.]: each connection sees the lobbies it views
        this.advance();
        const viewer = this.ident();
        this.expectKw("by");
        to = { viewer, col: this.ident() };
      }
      this.endDecl(p);
      return done({ d: "share", name, to });
    }
    if (this.isIdent("partition") && peek2Ident) {
      // like "share", only a keyword at the start of a declaration
      this.advance();
      const rels = this.sepBy(() => this.ident(), ",");
      this.expectKw("by");
      const col = this.ident();
      this.endDecl(p);
      return done({ d: "partition", rels, col });
    }
    if (this.isIdent("shared") && peek2Ident) {
      const kw = this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = columns("column");
      this.expectSym(")");
      if (this.isSym(".")) this.advance();
      return done({ d: "rel", role: "input", name, cols, via: { kind: "shared", kw: nameOf(kw) } });
    }
    if (this.isIdent("use") && this.peek2().kind === "string") {
      this.advance();
      const f = this.advance();
      if (this.isIdent("as")) {
        // [use "std/ratelimit.ol" as login with attempt = tries, limit = 5.]: an instance of a module
        this.advance();
        const as = this.ident();
        let args: { name: Name; e: Expr }[] = [];
        if (this.isKw("with")) {
          this.advance();
          args = this.sepBy(() => {
            const name = this.ident();
            this.expectSym("=");
            return { name, e: this.parseExpr() };
          }, ",");
        }
        this.endDecl(p);
        return done({ d: "use", file: f.text, fileSpan: { start: f.start, end: f.end }, as, args });
      }
      // [use "std/ws.ol".]
      this.endDecl(p);
      return done({ d: "use", file: f.text, fileSpan: { start: f.start, end: f.end } });
    }
    if (this.isIdent("param") && peek2Ident) {
      this.advance();
      const name = this.ident();
      if (this.isSym("(")) {
        // [param attempt(rid: int, key: str).]
        this.advance();
        const cols = plainColumns();
        this.expectSym(")");
        this.endDecl(p);
        return done({ d: "param", name, cols });
      }
      // [param limit: int = 5.]
      this.expectSym(":");
      const ty = this.parseType();
      let dflt: Expr | undefined;
      if (this.isSym("=")) {
        this.advance();
        dflt = this.parseExpr();
      }
      this.endDecl(p);
      return done({ d: "paramConst", name, ty, dflt });
    }
    if (this.isIdent("export") && peek2Ident) {
      this.advance();
      const names = this.sepBy(() => this.ident(), ",");
      this.endDecl(p);
      return done({ d: "export", names });
    }
    if (this.isIdent("serve") && word2 === "client") {
      this.advance();
      this.advance();
      const f = this.peek();
      if (f.kind !== "string") this.fail(`expected the client program's file name (a string) but found ${showToken(f)}`);
      this.advance();
      this.endDecl(p);
      return done({ d: "serve", file: f.text, fileSpan: { start: f.start, end: f.end } });
    }
    if (this.isIdent("to") && word2 === "net") return this.parseNet(p, done);
    if ((this.isKw("from") || this.isIdent("to")) && (word2 === "client" || word2 === "server")) {
      // [from client m(x: int, ...)], [to server m(...)], ...: a typed message
      const dir = this.advance();
      const peer = this.ident();
      const name = this.ident();
      this.expectSym("(");
      const fields = columns("column");
      this.expectSym(")");
      this.endDecl(p);
      const incoming = dir.text === "from";
      const peerClient = peer.name === "client";
      // A message is a relation: the tick (rid), on a server the connection (conn), then its fields.
      const implicit = (c: string): Column => ({ name: { name: c, start: name.start, end: name.end }, ty: TInt, implicit: true });
      const cols = [implicit("rid"), ...(peerClient ? [implicit("conn")] : []), ...fields];
      return done({
        d: "rel", role: incoming ? "input" : "output", name, cols,
        via: { kind: "msg", incoming, peerClient, dir: nameOf(dir), peer },
      });
    }
    if (this.isIdent("assume") && peek2Ident)
      this.fail("there is no assume: what is known about inputs is what the platform proves (ol check lists it)");
    if (this.isIdent("eventually") && peek2Ident) {
      // [eventually R(xs), conds => G1(...) || G2(...) by deadline [on clock].]
      this.advance();
      const rel = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseArg(), ")");
      this.expectSym(")");
      const conds: Expr[] = [];
      while (this.isSym(",")) {
        this.advance();
        conds.push(this.parseExpr());
      }
      this.expectSym("=>");
      const goals: { rel: Name; args: Expr[] }[] = [];
      for (;;) {
        const g = this.ident();
        this.expectSym("(");
        const gargs = this.listUntil(() => this.parseArg(), ")");
        this.expectSym(")");
        goals.push({ rel: g, args: gargs });
        if (!this.isSym("||")) break;
        this.advance();
      }
      this.expectKw("by");
      const deadline = this.parseExpr();
      let trig: Name | undefined;
      if (this.isIdent("on")) {
        this.advance();
        trig = this.ident();
      }
      const text = this.endDecl(p);
      return done({ d: "eventually", rel, args, conds, goals, deadline, trig, text });
    }
    if (this.isIdent("always") && (peek2Ident || this.isKw("next", this.peek2()))) {
      // like "key", only a keyword at the start of a declaration
      this.advance();
      const next = this.isKw("next");
      if (next) this.advance();
      const rel = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseArg(), ")");
      this.expectSym(")");
      this.expectSym("=>");
      const rhs = this.parseExpr();
      const text = this.endDecl(p);
      return done({ d: "prop", next, rel, args, rhs, text });
    }
    if (this.isKw("next")) {
      this.advance();
      return this.ruleRest(p, true, this.parseHead());
    }
    // update R(...) :- ..., upsert ..., delete ..., add ..., keep R., rebuild R., prefer delete R.
    if (this.isIdent("change") && peek2Ident)
      this.fail("change is now update (the key must have a fact: an update of a missing key does nothing, and R#missing says so) or upsert (makes the fact if the key has none)");
    if (t.kind === "ident" && ["update", "upsert", "delete", "add"].includes(t.text) && peek2Ident) {
      const kw = nameOf(this.advance());
      return this.ruleRest(p, true, this.parseHead(), { kind: t.text as UpdateKind, kw });
    }
    if ((this.isIdent("keep") || this.isIdent("rebuild") || this.isIdent("transient")) && peek2Ident) {
      this.advance();
      const name = this.ident();
      this.expectSym(".");
      return done({ d: t.text === "keep" ? "keep" : t.text === "rebuild" ? "rebuild" : "transient", name });
    }
    if (this.isIdent("prefer") && (word2 === "delete" || word2 === "update")) {
      this.advance();
      const kind = this.ident();
      const name = this.ident();
      this.expectSym(".");
      return done({ d: "prefer", kind, name });
    }
    if (this.isIdent("own") && peek2Ident) {
      // own agent(id) by tab(id).
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = this.listUntil(() => this.ident(), ")");
      this.expectSym(")");
      this.expectKw("by");
      const owner = this.ident();
      this.expectSym("(");
      const ownerCols = this.listUntil(() => this.ident(), ")");
      this.expectSym(")");
      const text = this.endDecl(p);
      return done({ d: "own", name, cols, owner, ownerCols, text });
    }
    if (t.kind === "ident") return this.ruleRest(p, false, this.parseHead());
    this.fail(`expected a declaration or a rule but found ${showToken(t)}`);
  }

  /** [to net ask(fields) METHOD "URL" header ... FIELD from ... when ... .] */
  parseNet(p: number, done: (d: WithoutSpan<Decl>) => Decl): Decl {
    this.advance();
    this.advance();
    const name = this.ident();
    this.expectSym("(");
    const fields = this.listUntil(() => {
      const f = this.ident();
      if (this.isSym(":")) {
        this.advance();
        return { name: f, ty: this.parseType() };
      }
      this.expectSym("=");
      return { name: f, value: this.parseExpr() };
    }, ")");
    this.expectSym(")");
    const sources: { rel: Name; col?: Name; elem?: { key: Name; value: Expr } }[] = [];
    const elem = (): { key: Name; value: Expr } | undefined => {
      if (!this.isSym("[")) return undefined;
      this.advance();
      const key = this.ident();
      this.expectSym("=");
      const value = this.parseExpr();
      this.expectSym("]");
      return { key, value };
    };
    const source = (): void => {
      const t = this.peek();
      if (t.kind === "string") { this.advance(); return; }
      if (t.kind !== "ident") this.fail(`expected a source (an input relation, relation.column, or a string) but found ${showToken(t)}`);
      const rel = this.ident();
      // [rel.col] only when written together: "when chat." ends the declaration
      const dot = this.peek();
      const c = this.peek2();
      if (dot.kind === "field") {
        this.advance();
        const col = { name: dot.text, start: dot.start + 1, end: dot.end };
        sources.push({ rel, col, elem: elem() });
      } else if (this.isSym(".") && dot.start === rel.end && c.kind === "ident" && c.start === dot.end) {
        this.advance();
        const col = this.ident();
        sources.push({ rel, col, elem: elem() });
      } else sources.push({ rel, elem: elem() });
    };
    const headers: { name: string; span: Span; secret: boolean }[] = [];
    /** a part of a header's value: whether it is a secret */
    const part = (): boolean => {
      const t = this.peek();
      if (t.kind === "string") { this.advance(); return false; }
      if (this.isIdent("secret")) { this.advance(); this.ident(); return true; }
      this.fail(`expected a string or secret NAME but found ${showToken(t)}`);
    };
    let meth: string | undefined;
    let url = "";
    let when = false;
    let body: { template: string } | { blob: Name } | undefined;
    let reply: { fields: { name: Name; ty: Ty; parts?: number }[]; pos: number } | undefined;
    let stream: "sse" | "lines" | undefined;
    let stop = false;
    for (;;) {
      const t = this.peek();
      const t2 = this.peek2();
      if (this.isSym(".")) break;
      if (this.isIdent("reply") && (this.isIdent("json", t2) || this.isIdent("stream", t2))) {
        // [reply json(text: str, n: int)]: a 2xx reply's JSON body has these fields;
        // [reply stream sse|lines [json(...)]]: it comes in piece by piece
        if (reply || stream) this.fail(`${name.name} has one reply clause`);
        this.advance();
        this.advance();
        if (this.isIdent("stream", t2)) {
          const k = this.peek();
          if (k.kind !== "ident" || (k.text !== "sse" && k.text !== "lines"))
            this.fail(`expected how the stream is cut into pieces, sse (server-sent events) or lines, but found ${showToken(k)}`);
          stream = k.text as "sse" | "lines";
          this.advance();
          if (!this.isIdent("json")) continue;
          this.advance();
        }
        this.expectSym("(");
        // Paths follow the runtime parser: keys, indices and embedded JSON.
        const jsonPath = (): void => {
          const first = this.peek();
          if (first.kind !== "ident" && first.kind !== "string")
            this.fail(`expected a path into the reply's body (key.key[0]...) but found ${showToken(first)}`);
          this.advance();
          for (;;) {
            if (this.peek().kind === "field") this.advance();
            else if (this.isSym(".") && this.peek2().kind === "ident") { this.advance(); this.advance(); }
            else if (this.isSym("[") && ["int", "string"].includes(this.peek2().kind)) {
              this.advance();
              const index = this.advance();
              this.expectSym("]");
              if (index.kind === "int" && BigInt(index.text) < 0n)
                this.fail("an index into a reply's array is 0 or more", index);
            } else if (this.isSym("(") && this.isIdent("json", this.peek2())) {
              this.advance(); this.advance(); this.expectSym(")");
            } else break;
          }
        };
        const fields = this.listUntil(() => {
          const f = this.ident();
          this.expectSym(":");
          const ty = this.parseType();
          if (this.isKw("from")) { this.advance(); jsonPath(); }
          let parts: number | undefined;
          if (this.isSym("[") && this.isSym("]", this.peek2())) {
            this.advance(); this.advance();
            parts = 1;
            if (this.isSym("(")) {
              this.advance();
              parts = this.listUntil(jsonPath, ")").length;
              this.expectSym(")");
              if (!parts) this.fail("a list field's element paths: (key, key.key, ...)");
            }
          }
          return { name: f, ty, parts };
        }, ")");
        this.expectSym(")");
        reply = { fields, pos: t.start };
        continue;
      }
      if (t.kind === "ident" && ["get", "post", "put", "patch", "delete"].includes(t.text) && t2.kind === "string") {
        if (meth) this.fail(`${name.name} has one method and URL`);
        meth = t.text.toUpperCase();
        url = t2.text;
        this.advance();
        this.advance();
      } else if (this.isIdent("header") && t2.kind === "string") {
        this.advance();
        this.advance();
        this.expectSym("=");
        headers.push({ name: t2.text, span: { start: t2.start, end: t2.end }, secret: this.sepBy(part, "++").some((secret) => secret) });
      } else if (this.isIdent("body") && (t2.kind === "string" || this.isIdent("blob", t2))) {
        if (body) this.fail(`${name.name} has one body clause`);
        this.advance();
        this.advance();
        body = t2.kind === "string" ? { template: t2.text } : { blob: this.ident() };
      } else if (this.isIdent("stop") && this.isIdent("when", t2)) {
        if (stop) this.fail(`${name.name} has one stop when clause`);
        stop = true;
        this.advance();
        this.advance();
        this.sepBy(source, ",");
      } else if (this.isIdent("when")) {
        if (when) this.fail(`${name.name} has one when clause`);
        when = true;
        this.advance();
        this.sepBy(source, ",");
      } else if (t.kind === "ident" && this.isKw("from", t2)) {
        this.advance();
        this.advance();
        this.sepBy(source, ",");
      } else
        this.fail(`expected get/post/put/patch/delete "URL", header "Name" = ..., body "..." or body blob FIELD, FIELD from ..., when ..., reply json(...), reply stream sse|lines [json(...)], stop when ..., or the end (.) but found ${showToken(t)}`);
    }
    this.endDecl(p);
    if (!meth) throw new ParseError(p, name.end, `${name.name} needs a method and URL, like post "https://..."`);
    if (stop && !stream)
      throw new ParseError(p, name.end, `${name.name} has a stop when clause, but its reply is not a stream (reply stream sse, or reply stream lines)`);
    return done({ d: "net", name, fields, sources, method: meth, url, headers, body, reply, stream });
  }

  atLineStart(t: Token): boolean {
    for (let k = t.start - 1; k >= 0; k--) {
      const c = this.src[k];
      if (c === "\n") return true;
      if (c !== " " && c !== "\t" && c !== "\r") return false;
    }
    return true;
  }

  /** After an error: skip past the next "." or to the next line that starts a declaration. */
  recover(from: number): void {
    if (this.i <= from) this.advance();
    while (this.peek().kind !== "eof") {
      const t = this.peek();
      if (this.isSym(".")) {
        this.advance();
        return;
      }
      const startsDecl = (t.kind === "kw" && DECL_KWS.has(t.text)) || t.kind === "ident";
      if (startsDecl && this.atLineStart(t)) return;
      this.advance();
    }
  }

  program(errors: SyntaxError[]): Decl[] {
    const decls: Decl[] = [];
    let pageKw: Token | undefined;
    while (this.peek().kind !== "eof") {
      const from = this.i;
      try {
        const t = this.peek();
        if (this.isIdent("page") && this.peek2().kind === "template") {
          pageKw = this.advance();
          const raw = this.advance();
          const { items, elements } = this.template(raw, errors);
          const end = Math.min(raw.end + 1, this.src.length);
          decls.push({ d: "page", kw: { start: t.start, end: t.end }, base: raw.start, items, elements, rules: [], errors: [], pos: t.start, start: t.start, end });
        } else if (this.isIdent("part") && this.peek2().kind === "ident") {
          // [part changes-tab(p: int) { ... }]: a piece of a page, used as <changes-tab p={...}/>
          const kw = this.advance();
          let name = this.ident();
          while (this.isSym("-")) {
            this.advance();
            const more = this.ident();
            name = { name: `${name.name}-${more.name}`, start: name.start, end: more.end };
          }
          if (!name.name.includes("-"))
            throw new ParseError(kw.start, name.end,
              `a part's name has a - in it (like changes-tab), so it is never taken for an HTML tag: ${name.name}`);
          this.expectSym("(");
          const params = this.listUntil((): Param => {
            const x = this.typedName("parameter");
            return { name: x, ty: this.parseType() };
          }, ")");
          this.expectSym(")");
          const raw = this.peek();
          if (raw.kind !== "template") this.fail(`expected { ... } (the part's elements) but found ${showToken(raw)}`);
          this.advance();
          const { items, elements } = this.template(raw, errors);
          const end = Math.min(raw.end + 1, this.src.length);
          decls.push({ d: "part", kw: { start: kw.start, end: kw.end }, name, params, base: raw.start, items, elements, errors: [], pos: kw.start, start: kw.start, end });
        } else decls.push(...this.parseDecls());
      } catch (e) {
        if (!(e instanceof ParseError)) throw e;
        errors.push({ start: e.start, end: e.end, message: e.message });
        this.recover(from);
      }
    }
    // a page block declares the page's relations (unless the program does)
    if (!pageKw) return decls;
    const declared = new Set(decls.flatMap((d) => (d.d === "rel" && !d.via ? [d.name.name] : [])));
    return [...pageRelDecls({ start: pageKw.start, end: pageKw.end }, declared), ...decls];
  }

  /** The tree of a page's or part's template: its error is recorded, and the rest of the file is still read. */
  template(raw: Token, errors: SyntaxError[]): ReturnType<typeof parseTemplate> {
    try {
      return parseTemplate(raw.text, raw.start, (text, at) => this.sub(text, at));
    } catch (e) {
      if (!(e instanceof ParseError)) throw e;
      errors.push({ start: e.start, end: e.end, message: e.message });
      return { items: [], elements: [] };
    }
  }

  /** A parser for a piece of a page template that starts at offset [at]. */
  sub(text: string, at: number): SubParser {
    const lex = tokenize(text);
    if (lex.errors.length) {
      const e = lex.errors[0];
      throw new ParseError(e.start + at, e.end + at, e.message);
    }
    const toks = lex.tokens.map((t) => ({ ...t, start: t.start + at, end: t.end + at }));
    const p = new Parser(toks, this.src, this.shared);
    return {
      parseExpr: () => p.parseExpr(),
      parseLiteral: () => p.parseLiteral(),
      sepBy: (f, sep) => p.sepBy(f, sep),
      skip: () => void p.advance(),
      atEnd: (what) => {
        if (p.peek().kind !== "eof") p.fail(`unexpected ${showToken(p.peek())} in ${what}`);
      },
      ifBlock: () => {
        // {if cond} ends after the condition; {if c then a else b} is an expression
        // (the condition may itself hold an if-expression, so look past it)
        const q = new Parser(toks, this.src, this.shared);
        q.advance();
        q.parseExpr();
        return q.peek().kind === "eof";
      },
    };
  }
}

const nameOf = (t: Token): Name => ({ name: t.text, start: t.start, end: t.end });

const capitalize = (s: string) => s.charAt(0).toUpperCase() + s.slice(1);

const collapse = (s: string) => s.split(/[ \n\r\t]+/).filter((x) => x !== "").join(" ");

function nest(ts: Ty[]): Ty {
  if (ts.length === 0) return TUnit;
  if (ts.length === 1) return ts[0];
  return { t: "pair", a: ts[0], b: nest(ts.slice(1)) };
}

/** The names a rule mentions, with where, in order (the compiler's decl_names). */
export function declNames(d: Decl): Name[] {
  const acc: Name[] = [];
  const ex = (e: Expr): void => {
    switch (e.k) {
      case "var": acc.push({ name: e.name, start: e.start, end: e.end }); return;
      case "call": case "tuple": case "list": (e.k === "call" ? e.args : e.es).forEach(ex); return;
      case "bin": case "let": ex(e.a); ex(e.b); return;
      case "un": case "proj": case "field": case "ok": case "err": ex(e.a); return;
      case "named": ex(e.e); return;
      case "if": ex(e.c); ex(e.a); ex(e.b); return;
      case "fold": case "foldl": ex(e.l); ex(e.init); ex(e.body); return;
      case "stack": case "slot": childExprs(e).forEach(ex); return;
      case "match": ex(e.e); ex(e.none); ex(e.some); return;
      case "record": e.fs.forEach((f) => ex(f.e)); return;
      case "with": ex(e.a); e.fs.forEach((f) => ex(f.e)); return;
      case "matchCases": ex(e.e); e.cases.forEach((c) => ex(c.body)); return;
      default: return;
    }
  };
  if (d.d !== "rule") return [];
  d.head.args.forEach(ex);
  if (d.head.agg) ex(d.head.agg);
  for (const l of d.body) {
    if (l.l === "not") l.args.forEach(ex);
    else if (l.l === "bind") { acc.push(l.x); ex(l.e); }
    else if (l.l === "some" || l.l === "ok" || l.l === "err" || l.l === "in") { acc.push(...l.xs); ex(l.e); }
    else ex(l.e);
  }
  return acc;
}

export function parseProgram(src: string): ParseResult {
  const lex = tokenize(src);
  const errors: SyntaxError[] = lex.errors.map((e: LexError) => ({ ...e }));
  const shared: Shared = { aliases: new Map(), routeNames: new Set(), warnings: [], typeRefs: [] };
  const parser = new Parser(lex.tokens, src, shared);
  // Lexer errors first: the compiler tokenizes the whole file before parsing.
  const decls = parser.program(errors);
  return { decls, tokens: lex.tokens, comments: lex.comments, errors, warnings: shared.warnings, typeRefs: shared.typeRefs };
}
