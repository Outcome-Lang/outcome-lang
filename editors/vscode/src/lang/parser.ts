// Recursive-descent parser for .ol programs: a port of runtime/lang/parser.ml.
//
// The OCaml parser stops at the first error. This one records it and skips to
// the next declaration, so the rest of the file can still be navigated.

import { Column, Decl, Expr, ExprDesc, Head, Literal, Name, Param, Role, TBool, THtml, TInt, TStr, TUnit, Ty } from "./ast";
import { Comment, LexError, Token, showToken, tokenize } from "./lexer";
import { SubParser, pageRelDecls, parsePage } from "./page";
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
}

type WithoutSpan<T> = T extends unknown ? Omit<T, "pos" | "start" | "end"> : never;

const DECL_KWS = new Set(["input", "state", "view", "output", "init", "fn", "answers", "next", "from", "enum"]);

class Parser {
  i = 0;
  constructor(private toks: Token[], private src: string) {}

  peek(): Token { return this.toks[this.i]; }
  peek2(): Token { return this.toks[Math.min(this.i + 1, this.toks.length - 1)]; }
  advance(): Token { const t = this.toks[this.i]; if (t.kind !== "eof") this.i++; return t; }
  prevEnd(): number { return this.i > 0 ? this.toks[this.i - 1].end : 0; }

  isSym(s: string, t = this.peek()): boolean { return t.kind === "sym" && t.text === s; }
  isKw(s: string, t = this.peek()): boolean { return t.kind === "kw" && t.text === s; }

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

  ident(): Name {
    const t = this.peek();
    if (t.kind === "ident") {
      this.advance();
      return { name: t.text, start: t.start, end: t.end };
    }
    this.fail(`expected a name but found ${showToken(t)}`);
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
  namedParts(): boolean {
    const a = this.toks[this.i + 1];
    const b = this.toks[this.i + 2];
    return !!a && !!b && a.kind === "ident" && b.kind === "sym" && b.text === ":";
  }

  recordNames(at: Token, fs: string[]): void {
    fs.forEach((f, i) => {
      if (fs.slice(0, i).includes(f)) this.fail(`the record names ${f} twice`, at);
    });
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
      }
      // a declared enum
      this.advance();
      return { t: "enum", name: t.text };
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
    if (this.isKw("match")) {
      // match e with none => a | some(x) => b   (either case first)
      this.advance();
      const e = this.parseExpr();
      this.expectKw("with");
      type Case = { none: Expr } | { x: Name; some: Expr };
      const kase = (): Case => {
        const c = this.peek();
        if (this.isKw("none")) {
          this.advance();
          this.expectSym("=>");
          return { none: this.parseExpr() };
        }
        if (c.kind === "ident" && c.text === "some") {
          this.advance();
          this.expectSym("(");
          const x = this.ident();
          this.expectSym(")");
          this.expectSym("=>");
          return { x, some: this.parseExpr() };
        }
        this.fail(`expected none => ... or some(x) => ... but found ${showToken(c)}`);
      };
      const c1 = kase();
      this.expectSym("|");
      const c2 = kase();
      const n = "none" in c1 ? c1 : "none" in c2 ? c2 : undefined;
      const s = "some" in c1 ? c1 : "some" in c2 ? c2 : undefined;
      if (!n || !s) this.fail("a match has one none case and one some case", t);
      return this.mk({ k: "match", e, none: n.none, x: s.x, some: s.some }, p, p);
    }
    if (this.isKw("fold")) {
      this.advance();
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
      return this.mk({ k: "fold", l, init, x, acc, body }, p, p);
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
      if (t.kind !== "proj") return a;
      this.advance();
      a = this.mk({ k: "proj", a, n: t.num! }, t.start, a.start);
    }
  }

  parsePrimary(): Expr {
    const t = this.peek();
    const p = t.start;
    switch (t.kind) {
      case "int": this.advance(); return this.mk({ k: "int", n: t.num! }, p, p);
      case "string": this.advance(); return this.mk({ k: "str", s: t.text }, p, p);
      case "kw":
        if (t.text === "true" || t.text === "false") {
          this.advance();
          return this.mk({ k: "bool", b: t.text === "true" }, p, p);
        }
        if (t.text === "nil") {
          this.advance();
          this.expectSym("<");
          const ty = this.parseType();
          this.expectSym(">");
          return this.mk({ k: "nil", ty }, p, p);
        }
        if (t.text === "none") {
          this.advance();
          this.expectSym("<");
          const ty = this.parseType();
          this.expectSym(">");
          return this.mk({ k: "none", ty }, p, p);
        }
        break;
      case "ident": {
        const f2 = this.peek2();
        const paren = this.toks[this.i + 2];
        if (t.text !== "_" && f2.kind === "field" && paren && paren.kind === "sym" && paren.text === "(") {
          // [login.allowed(rid, k)]: a relation or function of a module instance
          this.advance();
          this.advance();
          this.advance();
          const args = this.listUntil(() => this.parseExpr(), ")");
          this.expectSym(")");
          return this.mk({ k: "call", f: { name: `${t.text}.${f2.text}`, start: t.start, end: f2.end }, args }, p, p);
        }
        this.advance();
        if (t.text === "_") return this.mk({ k: "wild" }, p, p);
        if (this.isSym("(")) {
          this.advance();
          const args = this.listUntil(() => this.parseExpr(), ")");
          this.expectSym(")");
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
          if (this.isSym("]")) throw new ParseError(t.start, this.peek().end, "write an empty list as nil<T>");
          const es = this.sepBy(() => this.parseExpr(), ",");
          this.expectSym("]");
          return this.mk({ k: "list", es }, p, p);
        }
        break;
    }
    this.fail(`unexpected ${showToken(t)} in an expression`);
  }

  parseHead(): Head {
    const p = this.peek().start;
    const name = this.ident();
    this.expectSym("(");
    let args = this.listUntil(() => this.parseExpr(), ")");
    this.expectSym(")");
    const last = args[args.length - 1];
    if (last && last.k === "call" && last.f.name === "collect" && last.args.length === 1) {
      return { name, args: args.slice(0, -1), agg: last.args[0], aggCall: last, aggKind: "collect", pos: p };
    }
    // count(), sum(e), min(e), max(e): aggregates over the body's solutions
    if (last && last.k === "call" && last.f.name === "count" && last.args.length === 0)
      return { name, args: args.slice(0, -1), aggCall: last, aggKind: "count", pos: p };
    if (last && last.k === "call" && ["sum", "min", "max"].includes(last.f.name) && last.args.length === 1)
      return { name, args: args.slice(0, -1), agg: last.args[0], aggCall: last, aggKind: last.f.name as "sum" | "min" | "max", pos: p };
    return { name, args, pos: p };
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
    if (t.kind === "ident" && this.isSym("=", this.peek2())) {
      this.advance();
      this.advance();
      const e = this.parseExpr();
      return { l: "bind", x: { name: t.text, start: t.start, end: t.end }, e, pos: p, start: p, end: e.end };
    }
    const at = (k: number) => this.toks[this.i + k];
    if (
      t.kind === "ident" && t.text === "some" && this.isSym("(", this.peek2()) && at(4) &&
      at(2).kind === "ident" && this.isSym(")", at(3)) && this.isSym("=", at(4))
    ) {
      // some(x) = e
      this.advance();
      this.advance();
      const x = this.ident();
      this.advance();
      this.advance();
      const e = this.parseExpr();
      return { l: "some", x, e, pos: p, start: p, end: e.end };
    }
    return { l: "expr", e: this.parseExpr() };
  }

  /** The declaration's text from [start] to its final ".", white space collapsed. */
  endDecl(start: number): string {
    const dot = this.expectSym(".");
    return this.src.slice(start, dot.end).split(/[ \n\r\t]+/).filter((s) => s !== "").join(" ");
  }

  /**
   * A declaration, or a block's declarations (research_notes/blocks.md): on A { rules } and
   * otherwise { rules } are their rules with A (or unrouted(rid)) first in each body, and
   * R(cols) { outcomes } is R's declaration and the outcomes its lines stand for.
   */
  parseDecls(): Decl[] {
    const t = this.peek();
    if (t.kind === "ident" && t.text === "on" && this.peek2().kind === "ident") {
      this.advance();
      const a = this.parsePrimary();
      if (a.k !== "call") throw new ParseError(a.pos, Math.max(a.end, a.pos + 1), "on takes one fact, like on say(rid, conn, room, text) { ... }");
      for (const x of a.args)
        if (!(x.k === "var" || x.k === "wild" || x.k === "int" || x.k === "str" || x.k === "bool" || x.k === "unit" ||
              (x.k === "un" && x.op === "-" && x.a.k === "int")))
          throw new ParseError(x.pos, Math.max(x.end, x.pos + 1), "the fact of an on block takes names, _ or constants; put conditions in its rules");
      const rules = this.blockRules(`the block on ${this.src.slice(a.start, a.end)}`, a);
      if (!rules.length) this.fail("this on block has no rules", t);
      return rules;
    }
    if (t.kind === "ident" && t.text === "otherwise" && this.isSym("{", this.peek2())) {
      this.advance();
      const at = { pos: t.start, start: t.start, end: t.end };
      const rid: Expr = { k: "call", f: { name: "unrouted", start: t.start, end: t.end }, args: [{ k: "var", name: "rid", ...at }], ...at };
      const rules = this.blockRules("otherwise", rid);
      if (!rules.length) this.fail("this otherwise block has no rules", t);
      return rules;
    }
    const d = this.parseDecl();
    if (d.d === "rel" && this.isSym("{")) return [d, ...this.relationBlock(d.name, d.cols.map((c) => c.name))];
    return [d];
  }

  /** { rule ... }, each rule with [atom] first in its body */
  blockRules(where: string, atom: Expr): Decl[] {
    this.expectSym("{");
    const out: Decl[] = [];
    while (!this.isSym("}")) {
      const t = this.peek();
      if (t.kind === "eof") this.fail(`${where} has no closing }`, t);
      if (t.kind === "ident" && ((t.text === "on" && this.peek2().kind === "ident") || (t.text === "otherwise" && this.isSym("{", this.peek2())) ||
          (t.text === "route" && this.peek2().kind === "ident")))
        this.fail(`blocks do not nest: write this one outside ${where}`, t);
      const d = this.parseDecl();
      if (d.d !== "rule") this.fail(`only rules go inside ${where}; write this declaration outside the block`, t);
      out.push({ ...d, body: [{ l: "expr", e: atom }, ...d.body] });
    }
    this.advance();
    return out;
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
      while (!(this.isSym(".") || this.isSym("}") || this.peek().kind === "eof")) item.push(this.advance());
      if (!this.isSym(".")) this.fail(`expected . to end this line of ${name.name}'s block`);
      item.push(this.advance());
      const toks = this.relationItem(name, cols, first, item);
      const sub = new Parser([...toks, { kind: "eof", text: "", start: first.start, end: first.start }], this.src);
      const d = sub.parseDecl();
      if (sub.peek().kind !== "eof") sub.fail(`unexpected ${showToken(sub.peek())} in ${name.name}'s block`);
      const allowed = (x: Decl): boolean =>
        ["key", "keep", "share", "partition", "answers", "prop", "init"].includes(x.d) || (x.d === "checked" && allowed(x.inner));
      if (!allowed(d)) this.fail("this does not go in a relation's block", first);
      out.push(d);
    }
    this.advance();
    return out;
  }

  relationItem(name: Name, cols: Name[], first: Token, item: Token[]): Token[] {
    const nm: Token = { kind: "ident", text: name.name, start: name.start, end: name.end };
    const sym = (text: string): Token => ({ kind: "sym", text, start: first.start, end: first.start });
    const colToks = cols.flatMap((c, i): Token[] => [...(i > 0 ? [sym(",")] : []), { kind: "ident", text: c.name, start: c.start, end: c.end }]);
    const [k, ...rest] = item;
    const is = (t: Token | undefined, kind: string, ...texts: string[]) => !!t && t.kind === kind && texts.includes(t.text);
    if (is(k, "ident", "key")) {
      if (is(rest[0], "sym", "(")) return [k, nm, ...rest];
      return [k, nm, sym("("), ...rest.slice(0, -1), sym(")"), rest[rest.length - 1]];
    }
    if (is(k, "ident", "checked")) return [k, ...this.relationItem(name, cols, first, rest)];
    if (is(k, "ident", "keep", "rebuild", "limit", "share", "partition")) return [k, nm, ...rest];
    if (is(k, "ident", "prefer") && rest.length) return [k, rest[0], nm, ...rest.slice(1)];
    if ((is(k, "kw", "answers") || is(k, "ident", "foreign", "promise")) && rest.length)
      return [k, nm, sym("("), rest[0], sym(")"), ...rest.slice(1)];
    if (is(k, "ident", "always")) {
      const next = is(rest[0], "kw", "next") ? [rest[0]] : [];
      return [k, ...next, nm, sym("("), ...colToks, sym(")"), sym("=>"), ...rest.slice(next.length)];
    }
    if (is(k, "kw", "init")) return [k, nm, ...rest];
    this.fail(
      "a relation's block holds what is true of it: key, keep, rebuild, prefer, limit, share, partition, own, answers, foreign, promise, always and init. Rules go at the top level or in an on block",
      k);
  }

  parseDecl(): Decl {
    const t = this.peek();
    const p = t.start;
    const done = (d: WithoutSpan<Decl>): Decl => ({ ...d, pos: p, start: p, end: this.prevEnd() }) as Decl;

    if (t.kind === "kw" && (t.text === "input" || t.text === "state" || t.text === "view" || t.text === "output")) {
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = this.listUntil((): Column => {
        const c = this.ident();
        this.expectSym(":");
        return { name: c, ty: this.parseType() };
      }, ")");
      this.expectSym(")");
      // a port: [input r(...) from media], [output r(...) to media]
      const w2 = this.peek2();
      const portName = w2.kind === "ident" && !["client", "server", "net"].includes(w2.text);
      if (this.isKw("from") && w2.kind === "ident" && w2.text === "stored") {
        // [input old_todo(...) from stored todo]: a stored table, read in its old shape when the database is migrated
        this.advance();
        const kw = nameOf(this.advance());
        const table = this.ident();
        if (t.text !== "input") this.fail("only an input reads a stored table", t);
        return done({ d: "rel", role: "input", name, cols, stored: { kw, table } });
      }
      if (portName && (this.isKw("from") || (this.peek().kind === "ident" && this.peek().text === "to"))) {
        const kw = nameOf(this.advance());
        const port = this.ident();
        return done({ d: "rel", role: t.text as Role, name, cols, port: { incoming: kw.name === "from", kw, name: port } });
      }
      return done({ d: "rel", role: t.text as Role, name, cols });
    }
    if (t.kind === "ident" && t.text === "use" && this.peek2().kind === "string" && this.toks[this.i + 2]?.kind === "ident" && this.toks[this.i + 2].text === "as") {
      // [use "std/ratelimit.ol" as login with attempt = tries, limit = 5.]: an instance of a module
      this.advance();
      const f = this.advance();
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
    if (t.kind === "ident" && t.text === "param" && this.peek2().kind === "ident") {
      this.advance();
      const name = this.ident();
      if (this.isSym("(")) {
        // [param attempt(rid: int, key: str).]
        this.advance();
        const cols = this.listUntil((): Column => {
          const c = this.ident();
          this.expectSym(":");
          return { name: c, ty: this.parseType() };
        }, ")");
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
    if (t.kind === "ident" && t.text === "export" && this.peek2().kind === "ident") {
      this.advance();
      const names = this.sepBy(() => this.ident(), ",");
      this.endDecl(p);
      return done({ d: "export", names });
    }
    if (this.isKw("enum")) {
      // enum action = Toggle | Delete | Clear.
      this.advance();
      const name = this.ident();
      this.expectSym("=");
      const cases: Name[] = [];
      for (;;) {
        const q = this.peek();
        const c = this.ident();
        if (!(c.name[0] >= "A" && c.name[0] <= "Z"))
          this.fail(`the cases of an enum start with a capital letter (${c.name[0].toUpperCase() + c.name.slice(1)}), so they never look like variables`, q);
        cases.push(c);
        if (!this.isSym("|")) break;
        this.advance();
      }
      this.expectSym(".");
      return done({ d: "enum", name, cases });
    }
    if (t.kind === "ident" && ["change", "delete", "add"].includes(t.text) && this.peek2().kind === "ident") {
      // change R(...) :- ..., delete R(...) :- ..., add R(...) :- ...
      const kw = nameOf(this.advance());
      const head = this.parseHead();
      let body: Literal[] = [];
      if (this.isSym(":-")) {
        this.advance();
        body = this.sepBy(() => this.parseLiteral(), ",");
      }
      this.endDecl(p);
      return done({ d: "rule", next: true, head, body, update: { kind: t.text as "change" | "delete" | "add", kw } });
    }
    if (t.kind === "ident" && t.text === "keep" && this.peek2().kind === "ident") {
      this.advance();
      const name = this.ident();
      this.expectSym(".");
      return done({ d: "keep", name });
    }
    if (t.kind === "ident" && (t.text === "use" || t.text === "widget") && this.peek2().kind === "string") {
      // [use "std/ws.ol".], [widget "pad.js".]
      this.advance();
      const f = this.advance();
      this.endDecl(p);
      return done({ d: t.text === "use" ? "use" : "widget", file: f.text, fileSpan: { start: f.start, end: f.end } });
    }
    if (t.kind === "ident" && t.text === "extern" && this.peek2().kind === "ident") {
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
    if (t.kind === "ident" && t.text === "to" && this.peek2().kind === "ident" && this.peek2().text === "net") return this.parseNet(p, done);
    if (t.kind === "ident" && t.text === "eventually" && this.peek2().kind === "ident") {
      // [eventually R(xs), conds => G1(...) || G2(...) by deadline [on clock].]
      this.advance();
      const rel = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseExpr(), ")");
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
        const gargs = this.listUntil(() => this.parseExpr(), ")");
        this.expectSym(")");
        goals.push({ rel: g, args: gargs });
        if (!this.isSym("||")) break;
        this.advance();
      }
      this.expectKw("by");
      const deadline = this.parseExpr();
      let trig: Name | undefined;
      if (this.peek().kind === "ident" && this.peek().text === "on") {
        this.advance();
        trig = this.ident();
      }
      const text = this.endDecl(p);
      return done({ d: "eventually", rel, args, conds, goals, deadline, trig, text });
    }
    if (this.isKw("init")) {
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseExpr(), ")");
      this.expectSym(")");
      this.expectSym(".");
      return done({ d: "init", name, args });
    }
    if (this.isKw("fn")) {
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const params = this.listUntil((): Param => {
        const x = this.ident();
        this.expectSym(":");
        return { name: x, ty: this.parseType() };
      }, ")");
      this.expectSym(")");
      this.expectSym("=");
      const body = this.parseExpr();
      this.expectSym(".");
      return done({ d: "fn", name, params, body });
    }
    if (t.kind === "ident" && t.text === "checked" && (this.peek2().text === "key" && this.peek2().kind === "ident" || this.isKw("answers", this.peek2()))) {
      // an outcome allowed to stay a run-time check when the compiler cannot prove it
      const kw = this.advance();
      const inner = this.parseDecl();
      return done({ d: "checked", kw: nameOf(kw), inner });
    }
    if (t.kind === "ident" && t.text === "key" && this.peek2().kind === "ident") {
      // "key" is only a keyword at the start of a declaration
      this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = this.listUntil(() => this.ident(), ")");
      this.expectSym(")");
      this.expectSym(".");
      return done({ d: "key", name, cols });
    }
    if (this.isKw("answers")) {
      this.advance();
      const src = this.ident();
      this.expectSym("(");
      const key = this.ident();
      this.expectSym(")");
      this.expectKw("by");
      // the targets are alternatives: by response(rid) || redirect(rid) (a comma, the older spelling, too)
      const target = () => {
        const rel = this.ident();
        this.expectSym("(");
        const col = this.ident();
        this.expectSym(")");
        return { rel, col };
      };
      const targets = [target()];
      while (this.isSym("||") || this.isSym(",")) {
        this.advance();
        targets.push(target());
      }
      this.expectSym(".");
      return done({ d: "answers", src, key, targets });
    }
    const peek2Ident = this.peek2().kind === "ident";
    const word2 = peek2Ident ? this.peek2().text : undefined;
    const columns = (): Column[] =>
      this.listUntil((): Column => {
        const c = this.ident();
        this.expectSym(":");
        return { name: c, ty: this.parseType() };
      }, ")");
    if (t.kind === "ident" && t.text === "share" && peek2Ident) {
      this.advance();
      const name = this.ident();
      let to: { viewer: Name; col: Name } | undefined;
      if (this.peek().kind === "ident" && this.peek().text === "to") {
        // [share player to viewer by lobby.]: each connection sees the lobbies it views
        this.advance();
        const viewer = this.ident();
        this.expectKw("by");
        to = { viewer, col: this.ident() };
      }
      this.endDecl(p);
      return done({ d: "share", name, to });
    }
    if (t.kind === "ident" && t.text === "partition" && peek2Ident) {
      // like "share", only a keyword at the start of a declaration
      this.advance();
      const rels = this.sepBy(() => this.ident(), ",");
      this.expectKw("by");
      const col = this.ident();
      this.endDecl(p);
      return done({ d: "partition", rels, col });
    }
    if (t.kind === "ident" && t.text === "shared" && peek2Ident) {
      const kw = this.advance();
      const name = this.ident();
      this.expectSym("(");
      const cols = columns();
      this.expectSym(")");
      return done({ d: "rel", role: "input", name, cols, via: { kind: "shared", kw: nameOf(kw) } });
    }
    if (t.kind === "ident" && t.text === "serve" && word2 === "client") {
      this.advance();
      this.advance();
      const f = this.peek();
      if (f.kind !== "string") this.fail(`expected the client program's file name (a string) but found ${showToken(f)}`);
      this.advance();
      this.endDecl(p);
      return done({ d: "serve", file: f.text, fileSpan: { start: f.start, end: f.end } });
    }
    if ((this.isKw("from") || (t.kind === "ident" && t.text === "to")) && (word2 === "client" || word2 === "server")) {
      // [from client m(x: int, ...)], [to server m(...)], ...: a typed message
      const dir = this.advance();
      const peer = this.ident();
      const name = this.ident();
      this.expectSym("(");
      const fields = columns();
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
    if (t.kind === "ident" && t.text === "assume" && peek2Ident)
      this.fail("there is no assume: what is known about inputs is what the platform proves (ol check lists it)");
    if (t.kind === "ident" && t.text === "always" && (peek2Ident || this.isKw("next", this.peek2()))) {
      // like "key", only a keyword at the start of a declaration
      this.advance();
      const next = this.isKw("next");
      if (next) this.advance();
      const rel = this.ident();
      this.expectSym("(");
      const args = this.listUntil(() => this.parseExpr(), ")");
      this.expectSym(")");
      this.expectSym("=>");
      const rhs = this.parseExpr();
      const text = this.endDecl(p);
      return done({ d: "prop", next, rel, args, rhs, text });
    }
    if (this.isKw("next") || t.kind === "ident") {
      const next = this.isKw("next");
      if (next) this.advance();
      const head = this.parseHead();
      let body: Literal[] = [];
      if (this.isSym(":-")) {
        this.advance();
        body = this.sepBy(() => this.parseLiteral(), ",");
      }
      this.endDecl(p);
      return done({ d: "rule", next, head, body });
    }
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
    const part = (): void => {
      const t = this.peek();
      if (t.kind === "string") this.advance();
      else if (t.kind === "ident" && t.text === "secret") { this.advance(); this.ident(); }
      else this.fail(`expected a string or secret NAME but found ${showToken(t)}`);
    };
    let meth = false;
    let when = false;
    let reply: { fields: { name: Name; ty: Ty }[]; pos: number } | undefined;
    for (;;) {
      const t = this.peek();
      const t2 = this.peek2();
      if (this.isSym(".")) break;
      if (t.kind === "ident" && t.text === "reply" && t2.kind === "ident" && t2.text === "json") {
        // [reply json(text: str, n: int)]: a 2xx reply's JSON body has these fields
        if (reply) this.fail(`${name.name} has one reply clause`);
        this.advance();
        this.advance();
        this.expectSym("(");
        const fields = this.listUntil(() => {
          const f = this.ident();
          this.expectSym(":");
          return { name: f, ty: this.parseType() };
        }, ")");
        this.expectSym(")");
        reply = { fields, pos: t.start };
        continue;
      }
      if (t.kind === "ident" && ["get", "post", "put", "patch", "delete"].includes(t.text) && t2.kind === "string") {
        if (meth) this.fail(`${name.name} has one method and URL`);
        meth = true;
        this.advance();
        this.advance();
      } else if (t.kind === "ident" && t.text === "header" && t2.kind === "string") {
        this.advance();
        this.advance();
        this.expectSym("=");
        this.sepBy(part, "++");
      } else if (t.kind === "ident" && t.text === "when") {
        if (when) this.fail(`${name.name} has one when clause`);
        when = true;
        this.advance();
        this.sepBy(source, ",");
      } else if (t.kind === "ident" && this.isKw("from", t2)) {
        this.advance();
        this.advance();
        this.sepBy(source, ",");
      } else
        this.fail(`expected get/post/put/patch/delete "URL", header "Name" = ..., FIELD from ..., when ..., reply json(...), or the end (.) but found ${showToken(t)}`);
    }
    this.endDecl(p);
    if (!meth) throw new ParseError(p, name.end, `${name.name} needs a method and URL, like post "https://..."`);
    return done({ d: "net", name, fields, sources, reply });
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
      const startsDecl =
        (t.kind === "kw" && DECL_KWS.has(t.text)) || t.kind === "ident";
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
        if (t.kind === "ident" && t.text === "page" && this.peek2().kind === "template") {
          pageKw = this.advance();
          const raw = this.advance();
          let page: ReturnType<typeof parsePage> = { rules: [], elements: [] };
          try {
            page = parsePage(raw.text, raw.start, this.src, (text, at) => this.sub(text, at));
          } catch (e) {
            // the rest of the file is still read: the template ends at its brace
            if (!(e instanceof ParseError)) throw e;
            errors.push({ start: e.start, end: e.end, message: e.message });
          }
          const { rules, elements } = page;
          const end = Math.min(raw.end + 1, this.src.length);
          decls.push({ d: "page", kw: { start: t.start, end: t.end }, rules, elements, pos: t.start, start: t.start, end });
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

  /** A parser for a piece of a page template that starts at offset [at]. */
  sub(text: string, at: number): SubParser {
    const lex = tokenize(text);
    if (lex.errors.length) {
      const e = lex.errors[0];
      throw new ParseError(e.start + at, e.end + at, e.message);
    }
    const toks = lex.tokens.map((t) => ({ ...t, start: t.start + at, end: t.end + at }));
    const p = new Parser(toks, this.src);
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
        const q = new Parser(toks, this.src);
        q.advance();
        q.parseExpr();
        return q.peek().kind === "eof";
      },
    };
  }
}

const nameOf = (t: Token): Name => ({ name: t.text, start: t.start, end: t.end });

function nest(ts: Ty[]): Ty {
  if (ts.length === 0) return TUnit;
  if (ts.length === 1) return ts[0];
  return { t: "pair", a: ts[0], b: nest(ts.slice(1)) };
}

export function parseProgram(src: string): ParseResult {
  const lex = tokenize(src);
  const errors: SyntaxError[] = lex.errors.map((e: LexError) => ({ ...e }));
  const parser = new Parser(lex.tokens, src);
  // Lexer errors first: the compiler tokenizes the whole file before parsing.
  const decls = parser.program(errors);
  return { decls, tokens: lex.tokens, comments: lex.comments, errors };
}
