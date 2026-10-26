// Surface syntax of .ol programs: a port of runtime/lang/ast.ml, with source
// ranges on every node so the editor can point at things.
//
// [pos] is where the OCaml compiler reports errors about a node (for a binary
// operator that is the operator, not its left operand); [start, end] is the
// node's full extent.

export interface Span {
  start: number;
  end: number;
}

export type Ty =
  | { t: "int" }
  | { t: "str" }
  | { t: "bool" }
  | { t: "unit" }
  | { t: "list"; elem: Ty }
  | { t: "pair"; a: Ty; b: Ty }
  /** (id: int, title: str): parts with names */
  | { t: "rec"; fs: [string, Ty][] }
  /** a declared enum: [enum action = Toggle | Delete.] */
  | { t: "enum"; name: string }
  /** option<T>: none or some(x) */
  | { t: "opt"; elem: Ty }
  /** text that is HTML: built from literals, text(s) (escaped), raw(s) and ++ */
  | { t: "html" };

export const TInt: Ty = { t: "int" };
export const TStr: Ty = { t: "str" };
export const TBool: Ty = { t: "bool" };
export const TUnit: Ty = { t: "unit" };
export const THtml: Ty = { t: "html" };

export function showTy(ty: Ty): string {
  switch (ty.t) {
    case "list": return `list<${showTy(ty.elem)}>`;
    case "pair": return `(${showTy(ty.a)}, ${showTy(ty.b)})`;
    case "rec": return `(${ty.fs.map(([f, t]) => `${f}: ${showTy(t)}`).join(", ")})`;
    case "enum": return ty.name;
    case "opt": return `option<${showTy(ty.elem)}>`;
    default: return ty.t;
  }
}

export function tyEq(a: Ty, b: Ty): boolean {
  if (a.t !== b.t) return false;
  if (a.t === "list" || a.t === "opt") return tyEq(a.elem, (b as typeof a).elem);
  if (a.t === "pair") return tyEq(a.a, (b as typeof a).a) && tyEq(a.b, (b as typeof a).b);
  if (a.t === "enum") return a.name === (b as typeof a).name;
  if (a.t === "rec") {
    const fs = (b as typeof a).fs;
    return a.fs.length === fs.length && a.fs.every(([f, t], i) => f === fs[i][0] && tyEq(t, fs[i][1]));
  }
  return true;
}

/** A name as written, e.g. a relation or variable occurrence. */
export interface Name extends Span {
  name: string;
}

export type ExprDesc =
  | { k: "int"; n: number }
  | { k: "str"; s: string }
  | { k: "bool"; b: boolean }
  | { k: "unit" }
  | { k: "var"; name: string }
  | { k: "wild" }
  | { k: "call"; f: Name; args: Expr[] }
  | { k: "bin"; op: string; a: Expr; b: Expr }
  | { k: "un"; op: string; a: Expr }
  | { k: "tuple"; es: Expr[] }
  | { k: "proj"; a: Expr; n: number }
  | { k: "list"; es: Expr[] }
  | { k: "nil"; ty: Ty }
  | { k: "if"; c: Expr; a: Expr; b: Expr }
  | { k: "let"; x: Name; a: Expr; b: Expr }
  | { k: "fold"; l: Expr; init: Expr; x: Name; acc: Name; body: Expr }
  /** (id: 1, title: "x") */
  | { k: "record"; fs: { name: Name; e: Expr }[] }
  /** r.title */
  | { k: "field"; a: Expr; f: Name }
  /** none<T> */
  | { k: "none"; ty: Ty }
  /** match e with none => a | some(x) => b */
  | { k: "match"; e: Expr; none: Expr; x: Name; some: Expr };

export type Expr = ExprDesc & Span & { pos: number };

export type Literal =
  | { l: "not"; rel: Name; args: Expr[]; pos: number; start: number; end: number }
  | { l: "bind"; x: Name; e: Expr; pos: number; start: number; end: number }
  /** some(x) = e: e is some(v), and x is v */
  | { l: "some"; x: Name; e: Expr; pos: number; start: number; end: number }
  | { l: "expr"; e: Expr };

export type AggKind = "collect" | "count" | "sum" | "min" | "max";

export interface Head {
  name: Name;
  args: Expr[];
  /** The argument of collect(e), sum(e), min(e) or max(e) (count() has none). */
  agg?: Expr;
  /** The collect(...), count(), sum(...), min(...) or max(...) call, when there is one. */
  aggCall?: Expr;
  aggKind?: AggKind;
  pos: number;
}

export type Role = "input" | "state" | "view" | "output";

export interface Column {
  name: Name;
  ty: Ty;
  /** Not written: a message's rid and conn columns (their span is the message's name). */
  implicit?: boolean;
}

export interface Param {
  name: Name;
  ty: Ty;
}

export type Decl =
  | {
      d: "rel"; role: Role; name: Name; cols: Column[]; via?: RelVia;
      /** [input r(...) from media] / [output r(...) to media]: the port it comes from or goes to */
      port?: { incoming: boolean; kw: Name; name: Name };
      /** [input old_todo(...) from stored todo]: the stored table it reads when the database is migrated */
      stored?: { kw: Name; table: Name };
      pos: number; start: number; end: number;
    }
  /**
   * [use "std/ws.ol".]: the declarations of another file;
   * [use "std/ratelimit.ol" as login with attempt = tries, limit = 5.]: an instance of a module
   */
  | {
      d: "use"; file: string; fileSpan: Span;
      as?: Name;
      args?: { name: Name; e: Expr }[];
      pos: number; start: number; end: number;
    }
  /** in a module, [param attempt(rid: int, key: str).]: a relation its user gives */
  | { d: "param"; name: Name; cols: Column[]; pos: number; start: number; end: number }
  /** in a module, [param limit: int = 5.] */
  | { d: "paramConst"; name: Name; ty: Ty; dflt?: Expr; pos: number; start: number; end: number }
  /** in a module, [export allowed, refused.]: what its users may name */
  | { d: "export"; names: Name[]; pos: number; start: number; end: number }
  /** [enum action = Toggle | Delete.] */
  | { d: "enum"; name: Name; cases: Name[]; pos: number; start: number; end: number }
  /** [keep R.]: carry over the facts of R that no change or delete rule touches */
  | { d: "keep"; name: Name; pos: number; start: number; end: number }
  /** [extern media = "node media.js".]: a port's handler process */
  | { d: "extern"; name: Name; cmd: string; pos: number; start: number; end: number }
  /** [widget "pad.js".]: a client's custom elements, in JavaScript */
  | { d: "widget"; file: string; fileSpan: Span; pos: number; start: number; end: number }
  /** [eventually R(xs), conds => G1(...) || G2(...) by deadline [on clock].] */
  | {
      d: "eventually";
      rel: Name;
      args: Expr[];
      conds: Expr[];
      goals: { rel: Name; args: Expr[] }[];
      deadline: Expr;
      trig?: Name;
      pos: number;
      start: number;
      end: number;
      text: string;
    }
  /** [to net ask(prompt: str, model = "x") post "URL" ... .]: an outbound request (output [ask], input [ask_reply]) */
  | {
      d: "net";
      name: Name;
      fields: { name: Name; ty?: Ty; value?: Expr }[];
      /** the relations and columns its contract names (prompt from chat.text, when chat) */
      sources: { rel: Name; col?: Name; elem?: { key: Name; value: Expr } }[];
      /** [reply json(text: str, n: int)]: a 2xx reply's JSON fields, which come in as NAME_data */
      reply?: { fields: { name: Name; ty: Ty }[]; pos: number };
      pos: number;
      start: number;
      end: number;
    }
  /** [serve client "file.ol".] */
  | { d: "serve"; file: string; fileSpan: Span; pos: number; start: number; end: number }
  /** [share cell.]: replicate a state relation to clients */
  | { d: "share"; name: Name; to?: { viewer: Name; col: Name }; pos: number; start: number; end: number }
  /** [partition lobby, stage by l.]: state relations partitioned by their column [l] */
  | { d: "partition"; rels: Name[]; col: Name; pos: number; start: number; end: number }
  | {
      d: "rule";
      next: boolean;
      head: Head;
      body: Literal[];
      /** Made from an element of a page template (its head is not written). */
      page?: boolean;
      /** [change R(...) :- ...], [delete R(...) :- ...], [add R(...) :- ...]: a next rule for a keyed state relation */
      update?: { kind: "change" | "delete" | "add"; kw: Name };
      pos: number;
      start: number;
      end: number;
    }
  /** [page { ... }]: the rules for the page's node, attr and text facts. */
  | { d: "page"; kw: Span; rules: RuleDecl[]; elements: PageElement[]; pos: number; start: number; end: number }
  /** [checked key ...] / [checked answers ...]: may stay a run-time check */
  | { d: "checked"; kw: Name; inner: Decl; pos: number; start: number; end: number }
  | { d: "init"; name: Name; args: Expr[]; pos: number; start: number; end: number }
  | { d: "fn"; name: Name; params: Param[]; body: Expr; pos: number; start: number; end: number }
  | { d: "key"; name: Name; cols: Name[]; pos: number; start: number; end: number }
  | {
      d: "answers";
      src: Name;
      key: Name;
      targets: { rel: Name; col: Name }[];
      pos: number;
      start: number;
      end: number;
    }
  | {
      d: "prop";
      /** [always next R(...) => ...]: about the next state and the tick before */
      next: boolean;
      rel: Name;
      args: Expr[];
      rhs: Expr;
      pos: number;
      start: number;
      end: number;
      /** The declaration as written, white space collapsed (for messages). */
      text: string;
    };

/**
 * How a relation is declared when it is not [input r(...)] and the like:
 * [from client m(...)] / [to server m(...)] (a message: an input if it comes
 * in, an output if it goes out), or [shared r(...)] (a client's copy of
 * server state, an input).
 */
export type RelVia =
  | { kind: "msg"; incoming: boolean; peerClient: boolean; dir: Name; peer: Name }
  | { kind: "shared"; kw: Name }
  /** The page's relations (node, text, attr, click, submitted, field), declared by a page block. */
  | { kind: "page"; kw: Span };

export type RuleDecl = Decl & { d: "rule" };

/** An element of a page template, for the editor. */
export interface PageElement {
  /** The tag name in the opening tag. */
  tag: Span;
  /** [#name]: the element's kind, as click and submitted facts name it. */
  kind?: Name;
}

/** A [checked] outcome is the outcome itself, for everything but the proof. */
export const unchecked = (d: Decl): Decl => (d.d === "checked" ? d.inner : d);

export function litSpan(l: Literal): Span {
  return l.l === "expr" ? l.e : l;
}
