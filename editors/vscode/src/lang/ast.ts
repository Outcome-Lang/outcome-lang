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
  /** a declared enum: [enum action = Toggle | Delete.]; also a newtype, a refinement, or an enum with values */
  | { t: "enum"; name: string }
  /** option<T>: none or some(x) */
  | { t: "opt"; elem: Ty }
  /** result<T, E>: ok(x) or err(e) */
  | { t: "result"; ok: Ty; err: Ty }
  /** text that is HTML: built from literals, text(s) (escaped), raw(s) and ++ */
  | { t: "html" }
  /** type parameter inside a generic [fn f<T>(...)] */
  | { t: "var"; name: string };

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
    case "var": return ty.name;
    case "opt": return `option<${showTy(ty.elem)}>`;
    case "result": return `result<${showTy(ty.ok)}, ${showTy(ty.err)}>`;
    default: return ty.t;
  }
}

export function tyEq(a: Ty, b: Ty): boolean {
  if (a.t !== b.t) return false;
  if (a.t === "list" || a.t === "opt") return tyEq(a.elem, (b as typeof a).elem);
  if (a.t === "pair") return tyEq(a.a, (b as typeof a).a) && tyEq(a.b, (b as typeof a).b);
  if (a.t === "result") return tyEq(a.ok, (b as typeof a).ok) && tyEq(a.err, (b as typeof a).err);
  if (a.t === "enum" || a.t === "var") return a.name === (b as typeof a).name;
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

export type StackStmt =
  | { k: "store"; frame: Name; index: Expr; value: Expr }
  | { k: "local"; name: Name; value: Expr }
  | { k: "loop"; name: Name; count: number; body: StackStmt[] }
  | { k: "early"; condition: Expr; value: Expr };

export type ExprDesc =
  | { k: "stack"; frame: Name; capacity: number; statements: StackStmt[]; result: Expr }
  | { k: "slot"; frame: Name; index: Expr }
  | { k: "int"; n: number; text?: string }
  | { k: "str"; s: string }
  | { k: "bool"; b: boolean }
  | { k: "unit" }
  | { k: "var"; name: string }
  | { k: "wild" }
  /** [automation(id: a, ..)]: an atom's argument for the column [col]; gone once the checker puts it in place */
  | { k: "named"; col: Name; e: Expr }
  /** [..]: an atom's remaining columns, each _ */
  | { k: "rest" }
  | { k: "call"; f: Name; args: Expr[]; /** made by the parser for a block's rules: not written */ synthetic?: boolean }
  | { k: "bin"; op: string; a: Expr; b: Expr }
  | { k: "un"; op: string; a: Expr }
  | { k: "tuple"; es: Expr[] }
  | { k: "proj"; a: Expr; n: number }
  | { k: "list"; es: Expr[] }
  | { k: "nil"; ty?: Ty }
  | { k: "if"; c: Expr; a: Expr; b: Expr }
  | { k: "let"; x: Name; a: Expr; b: Expr }
  | { k: "fold"; l: Expr; init: Expr; x: Name; acc: Name; body: Expr }
  | { k: "foldl"; l: Expr; init: Expr; x: Name; acc: Name; body: Expr }
  /** (id: 1, title: "x") */
  | { k: "record"; fs: { name: Name; e: Expr }[] }
  /** r with (title: "y"): r, some fields changed */
  | { k: "with"; a: Expr; fs: { name: Name; e: Expr }[] }
  /** r.title */
  | { k: "field"; a: Expr; f: Name }
  /** none<T> or bidirectional none */
  | { k: "none"; ty?: Ty }
  /** match e with none => a | some(x) => b */
  | { k: "match"; e: Expr; none: Expr; x: Name; some: Expr }
  /** match e with Toggle => a | Rect(w, h) => b | ok(x) => c | _ => d: by cases */
  | { k: "matchCases"; e: Expr; cases: MatchCase[] }
  /** ok<E>(x) or bidirectional ok(x): a result<T, E> */
  | { k: "ok"; ty?: Ty; a: Expr }
  /** err<T>(e) or bidirectional err(e): a result<T, E> */
  | { k: "err"; ty?: Ty; a: Expr };

export interface MatchCase {
  /** The case's name ("_" for the rest). */
  name: Name;
  /** The names bound to its values ("_" for one not used). */
  vars: Name[];
  body: Expr;
}

export type Expr = ExprDesc & Span & { pos: number };

export type Literal =
  | { l: "not"; rel: Name; args: Expr[]; pos: number; start: number; end: number }
  | { l: "bind"; x: Name; e: Expr; pos: number; start: number; end: number }
  /** some(x) = e / some((a, b)) = e: e is some(v) */
  | { l: "some"; xs: Name[]; e: Expr; pos: number; start: number; end: number }
  /** ok(x) = e / ok((a, b)) = e: e is ok(v) */
  | { l: "ok"; xs: Name[]; e: Expr; pos: number; start: number; end: number }
  /** err(e) = expr / err((a, b)) = expr: expr is err(v) */
  | { l: "err"; xs: Name[]; e: Expr; pos: number; start: number; end: number }
  /** [x in e], [(k, x) in e]: one solution per element of the list e (a tuple's parts named) */
  | { l: "in"; xs: Name[]; e: Expr; pos: number; start: number; end: number }
  | { l: "expr"; e: Expr };

export type AggKind = "collect" | "collect0" | "count" | "count0" | "sum" | "sum0" | "min" | "max";

export interface Head {
  name: Name;
  args: Expr[];
  /** The argument of collect(e), sum(e), min(e) or max(e) (count() has none). */
  agg?: Expr;
  /** The collect(...), count(), sum(...), min(...) or max(...) call, when there is one. */
  aggCall?: Expr;
  aggKind?: AggKind;
  /** [n: count()]: the column the aggregate is written for, by name (the last one). */
  aggCol?: Name;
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

export type UpdateKind = "update" | "upsert" | "delete" | "add";

/** A path segment of a route: written out, or a value of a type ({id: TodoId}). */
export type RouteSeg = { lit: string } | { param: Name; ty: Ty };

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
  /** [enum action = Toggle | Delete.]; with values, [enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.] */
  | { d: "enum"; name: Name; cases: EnumCase[]; pos: number; start: number; end: number }
  /** [type point = (x: int, y: int).]: a name for a type, in this file */
  | { d: "type"; name: Name; ty: Ty; pos: number; start: number; end: number }
  /** [newtype UserId = int.], [refine Title = str where len(value) > 0.] */
  | { d: "nominal"; kw: Name; name: Name; base: Ty; pred?: Expr; pos: number; start: number; end: number }
  /** [keep R.]: carry over the facts of R that no update or delete rule touches */
  | { d: "keep"; name: Name; pos: number; start: number; end: number }
  /** [rebuild R.]: untouched facts are dropped */
  | { d: "rebuild"; name: Name; pos: number; start: number; end: number }
  /** [transient R.]: in-memory state not persisted across restarts */
  | { d: "transient"; name: Name; pos: number; start: number; end: number }
  /** [prefer delete R.] / [prefer update R.] */
  | { d: "prefer"; kind: Name; name: Name; pos: number; start: number; end: number }
  /** [limit todo 1000.]: the state holds at most 1000 todo facts */
  | { d: "limit"; name: Name; n: number; pos: number; start: number; end: number }
  /** [own agent(id) by tab(id).]: an owned fact lives only while its owner does */
  | { d: "own"; name: Name; cols: Name[]; owner: Name; ownerCols: Name[]; text: string; pos: number; start: number; end: number }
  /**
   * [route POST "/toggle/{id: TodoId}" form(note: str) => toggle.]: method, path, form fields and the view
   * of the requests it decodes. A route block's rules follow it, each reading the view (or its #bad view).
   */
  | {
      d: "route"; method: Name; path: string; pathSpan: Span; segs: RouteSeg[]; form: Column[];
      /** The view's name: [=> toggle] / [as toggle], or made from the method and path (its span is then the route keyword). */
      name: Name; named: boolean; block: boolean;
      pos: number; start: number; end: number;
    }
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
      method: string;
      url: string;
      /** its headers, and whether each carries a secret */
      headers: { name: string; span: Span; secret: boolean }[];
      body?: { template: string } | { blob: Name };
      /** [reply json(text: str, n: int)]: a 2xx reply's JSON fields, which come in as NAME_data */
      reply?: { fields: { name: Name; ty: Ty; parts?: number }[]; pos: number };
      /** [reply stream sse] / [reply stream lines]: the reply comes in piece by piece, as NAME_chunk
       *  (and its JSON fields as NAME_event, not NAME_data); the output NAME_stop closes it */
      stream?: "sse" | "lines";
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
      /** [update R(...) :- ...], [upsert ...], [delete ...], [add ...]: a next rule for a keyed state relation */
      update?: { kind: UpdateKind; kw: Name };
      /** Inside a block (on, route, otherwise): what its body starts with, for messages. */
      block?: string;
      pos: number;
      start: number;
      end: number;
    }
  /**
   * [page { ... }]: the template's tree, and the rules for the page's node, attr and text facts
   * once the program's parts are known ([rules] and [errors] are filled by page.expandPages).
   */
  | {
      d: "page"; kw: Span; /** where the template starts (after its brace) */ base: number; items: TItem[]; elements: PageElement[]; rules: RuleDecl[]; errors: PageError[];
      pos: number; start: number; end: number;
    }
  /** [part changes-tab(p: int) { ... }]: a piece of a page, drawn by <changes-tab p={...}/> */
  | {
      d: "part"; kw: Span; name: Name; params: Param[]; base: number; items: TItem[]; elements: PageElement[]; errors: PageError[];
      pos: number; start: number; end: number;
    }
  /**
   * [checked key ...] / [checked answers ...] / checked input conditions: may stay a run-time check. Also what
   * [promise R(c) => next T(d).] and [foreign S(c) references T(d).] stand for (checked answers).
   */
  | { d: "checked"; kw: Name; inner: Decl; form?: "promise" | "foreign"; pos: number; start: number; end: number }
  | { d: "init"; name: Name; args: Expr[]; pos: number; start: number; end: number }
  | { d: "fn"; name: Name; tparams?: Name[]; params: Param[]; body: Expr; pos: number; start: number; end: number }
  | { d: "test"; name: string; pos: number; start: number; end: number }
  | { d: "key"; name: Name; cols: Name[]; pos: number; start: number; end: number }
  | {
      d: "answers";
      src: Name;
      key: Name;
      targets: { rel: Name; col: Name }[];
      /** [answers ... else response(rid, 404, ...)]: the default answer */
      dflt?: Head;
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

export interface EnumCase {
  name: Name;
  /** [Circle(r: int)]: the values the case carries (none for a plain case). */
  fields: Column[];
}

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
  | { kind: "page"; kw: Span }
  /** A view the compiler makes: a route's requests (and its #bad ones), unrouted, R#updated and the like. */
  | { kind: "made"; what: string; decl: Decl };

export type RuleDecl = Decl & { d: "rule" };

/** An error found when a page is written out into rules (positions in its file). */
export interface PageError {
  pos: number;
  start: number;
  end: number;
  message: string;
}

// A page template's tree (page.parseTemplate). It becomes rules once the
// program's parts are known (page.templateRules).
export type TAttr = { k: "str"; s: string } | { k: "expr"; e: Expr } | { k: "flag" };

export type TItem =
  | { k: "elem"; el: TElem }
  | { k: "text"; s: string }
  | { k: "textExpr"; e: Expr }
  /** {for literals} ... {/for}: once per solution */
  | { k: "for"; lits: Literal[]; body: TItem[] }
  /** {with literals} ... {/with}: at most once */
  | { k: "with"; lits: Literal[]; body: TItem[] }
  /** {if cond} ... {else} ... {/if}: at most once */
  | { k: "if"; e: Expr; body: TItem[]; elseBody?: TItem[] };

export interface TElem {
  tag: string;
  tagSpan: Span;
  kind?: Name;
  key?: Expr;
  /** Each attribute's name (with where it is written) and value. */
  attrs: [Name, TAttr][];
  kids: TItem[];
  /** Offset of its "<". */
  pos: number;
  /** Where the opening tag ends (after its ">"). */
  end: number;
}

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

/** The most parts a type has with the types it names written out, as the compiler limits it. */
export const MAX_TYPE_PARTS = 10_000;

/** Every sub-expression of [e], [e] first. */
export function subExprs(e: Expr): Expr[] {
  return [e, ...childExprs(e).flatMap(subExprs)];
}

export function mapStack(stmts: StackStmt[], f: (e: Expr) => Expr, name = (n: Name) => n): StackStmt[] {
  return stmts.map((s) => {
    switch (s.k) {
      case "local": return { ...s, name: name(s.name), value: f(s.value) };
      case "loop": return { ...s, name: name(s.name), body: mapStack(s.body, f, name) };
      case "early": return { ...s, condition: f(s.condition), value: f(s.value) };
      case "store": return { ...s, frame: name(s.frame), index: f(s.index), value: f(s.value) };
    }
  });
}

function stackExprs(statements: StackStmt[]): Expr[] {
  return statements.flatMap((s) => {
    switch (s.k) {
      case "local": return [s.value];
      case "loop": return stackExprs(s.body);
      case "early": return [s.condition, s.value];
      case "store": return [s.index, s.value];
    }
  });
}

/** The direct sub-expressions of [e]. */
export function childExprs(e: Expr): Expr[] {
  switch (e.k) {
    case "stack": return [...stackExprs(e.statements), e.result];
    case "slot": return [e.index];
    case "call": return e.args;
    case "tuple": case "list": return e.es;
    case "bin": return [e.a, e.b];
    case "un": case "proj": case "field": case "ok": case "err": return [e.a];
    case "named": return [e.e];
    case "if": return [e.c, e.a, e.b];
    case "let": return [e.a, e.b];
    case "fold": case "foldl": return [e.l, e.init, e.body];
    case "record": return e.fs.map((f) => f.e);
    case "with": return [e.a, ...e.fs.map((f) => f.e)];
    case "match": return [e.e, e.none, e.some];
    case "matchCases": return [e.e, ...e.cases.map((c) => c.body)];
    default: return [];
  }
}
