// Page templates: a port of parse_template and template_rules in
// runtime/lang/parser.ml.
//
//   page {
//     <ul>
//       {for todo(i, t, d)}
//         <li #row[i] class={if d then "done" else "open"}>{t}</li>
//       {/for}
//     </ul>
//   }
//
// is a set of rules for the page's facts: each element is a node fact, each
// attribute an attr fact, and the text inside an element its text fact. The
// rules are checked like any others; positions are offsets into the file.
//
// A template is read into a tree first (parseTemplate), and written out into
// rules once the program's parts are known (templateRules): a tag like
// <changes-tab p={p}/> stands for the part's tree, its variables renamed apart.

import { Column, Decl, Expr, Literal, Name, PageElement, PageError, RuleDecl, Span, TAttr, TElem, TInt, TItem, TStr, mapStack } from "./ast";
import { ParseError } from "./parseError";

/** Parsing a piece of the template ({...}, [...], {for ...}) with the program's parser. */
export interface SubParser {
  parseExpr(): Expr;
  parseLiteral(): Literal;
  sepBy<T>(f: () => T, sep: string): T[];
  /** Skips the first token ("for", "with", "if"). */
  skip(): void;
  /** Fails unless every token was used: "unexpected X in [what]". */
  atEnd(what: string): void;
  /** Whether the piece is an {if cond} block (rather than an if-expression). */
  ifBlock(): boolean;
}

const VOID_TAGS = ["input", "br", "hr", "img", "area", "col", "source", "wbr"];

/** The page's relations, declared by a program that has a page block. */
export const PAGE_RELS: { role: "input" | "output"; name: string; cols: [string, "int" | "str"][] }[] = [
  { role: "output", name: "node", cols: [["kind", "str"], ["key", "int"], ["parent", "str"], ["pkey", "int"], ["pos", "int"], ["tag", "str"]] },
  { role: "output", name: "text", cols: [["kind", "str"], ["key", "int"], ["value", "str"]] },
  { role: "output", name: "attr", cols: [["kind", "str"], ["key", "int"], ["name", "str"], ["value", "str"]] },
  { role: "input", name: "click", cols: [["rid", "int"], ["kind", "str"], ["key", "int"]] },
  { role: "input", name: "submitted", cols: [["rid", "int"], ["kind", "str"], ["key", "int"]] },
  { role: "input", name: "field", cols: [["rid", "int"], ["name", "str"], ["value", "str"]] },
];

export const pageSignature = (name: string): string | undefined => {
  const r = PAGE_RELS.find((p) => p.name === name);
  return r && `${r.role} ${r.name}(${r.cols.map(([c, t]) => `${c}: ${t}`).join(", ")})`;
};

/** Shared by VS Code and the browser playground's hover/signature help. */
export const PAGE_DOCS: Record<string, string> = {
  click: '`rid` identifies this tick. `kind` is the element name after `#`, for example "up" for `<button #up>`. `key` is its optional `[key]`, or 0 when omitted. The browser delivers at most one click per tick; rapid clicks are separate ticks.',
  submitted: '`rid` identifies this tick. `kind` and `key` identify the submitted form (`<form #name[key]>`). At most one submission arrives per tick, together with its named `field` facts.',
  field: '`rid` identifies the submission tick. `name` is a form control\'s name attribute and `value` is its submitted text. A submission can have several fields, with one value per name.',
};

/** Declarations of the page's relations, at the [page] keyword. */
export function pageRelDecls(kw: Span, declared: Set<string>): Decl[] {
  return PAGE_RELS.filter((r) => !declared.has(r.name)).map((r) => ({
    d: "rel",
    role: r.role,
    name: { name: r.name, start: kw.start, end: kw.end },
    cols: r.cols.map(([c, t]): Column => ({ name: { name: c, start: kw.start, end: kw.end }, ty: t === "int" ? TInt : TStr })),
    via: { kind: "page", kw },
    // the compiler declares them at 1:1
    pos: 0,
    start: kw.start,
    end: kw.end,
  }));
}


/**
 * The tree of a template. [raw] is the text inside the braces, starting at
 * offset [base] of the file; [sub] parses a piece of it that starts at an offset.
 */
export function parseTemplate(
  raw: string, base: number, sub: (text: string, at: number) => SubParser,
): { items: TItem[]; elements: PageElement[] } {
  const n = raw.length;
  let i = 0;
  const here = () => base + i;
  const fail = (at: number, msg: string): never => {
    throw new ParseError(at, Math.min(at + 1, base + n + 1), msg);
  };
  const adv = () => {
    if (i < n) i++;
  };
  const peekc = (k: number): string | undefined => (i + k < n ? raw[i + k] : undefined);
  const skipWs = () => {
    while (i < n && " \n\t\r".includes(raw[i])) adv();
  };
  const name = (): string => {
    const start = i;
    while (i < n && /[a-zA-Z0-9\-_:]/.test(raw[i])) adv();
    if (i === start) fail(here(), "expected a name");
    return raw.slice(start, i);
  };
  // up to the matching close, past it; returns the text inside and where it starts
  const delimited = (opening: string, closing: string): [string, number] => {
    adv();
    const p = here();
    const start = i;
    let depth = 1;
    while (depth > 0) {
      if (i >= n) fail(p, `unclosed ${opening}`);
      const c = raw[i];
      if (c === '"' || c === "'") {
        const q = c;
        adv();
        while (i < n && raw[i] !== q) {
          if (raw[i] === "\\") adv();
          adv();
        }
      } else if (c === opening) depth++;
      else if (c === closing) depth--;
      if (depth > 0) adv();
    }
    const text = raw.slice(start, i);
    adv();
    return [text, p];
  };
  const exprOf = (text: string, p: number): Expr => {
    const s = sub(text, p);
    const e = s.parseExpr();
    s.atEnd("{...}");
    return e;
  };
  const elements: PageElement[] = [];

  const isAsciiAlpha = (ch: string | undefined) => !!ch && ((ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z"));

  const itemsIf = (e: Expr): TItem => {
    const { out: thenBody, stop } = itemsEx(true, "{/if}");
    if (stop.k === "end") return { k: "if", e, body: thenBody };
    if (stop.k === "else") {
      const { out: elseBody } = itemsEx(false, "{/if}");
      return { k: "if", e, body: thenBody, elseBody };
    }
    const s = sub(stop.body, stop.p);
    const e2 = s.parseExpr();
    s.atEnd("{else if ...}");
    return { k: "if", e, body: thenBody, elseBody: [itemsIf(e2)] };
  };

  const items = (close: string): TItem[] => itemsEx(false, close).out;

  const itemsEx = (allowElse: boolean, close: string): { out: TItem[]; stop: { k: "end" } | { k: "else" } | { k: "elseif"; body: string; p: number } } => {
    // close: "" at the end of the template, "</tag>", "{/for}", "{/with}" or "{/if}"
    const acc: TItem[] = [];
    let stop: { k: "end" } | { k: "else" } | { k: "elseif"; body: string; p: number } = { k: "end" };
    let text = "";
    const flush = () => {
      if (text.length > 0) {
        acc.push({ k: "text", s: text });
        text = "";
      }
    };
    for (;;) {
      if (i >= n) {
        if (close !== "") fail(here(), `missing ${close}`);
        break;
      } else if (raw[i] === "<" && peekc(1) === "/" && isAsciiAlpha(peekc(2))) {
        flush();
        const p = here();
        adv();
        adv();
        const t = name().toLowerCase();
        skipWs();
        if (peekc(0) !== ">") fail(here(), `expected > after </${t}`);
        adv();
        if (close !== `</${t}>`)
          fail(p, `</${t}> does not close anything here${close === "" ? "" : ` (expected ${close})`}`);
        break;
      } else if (raw[i] === "<" && isAsciiAlpha(peekc(1))) {
        flush();
        acc.push({ k: "elem", el: element() });
      } else if (raw[i] === "{") {
        flush();
        const [body, p] = delimited("{", "}");
        const t = body.trim();
        const starts = (kw: string) => t.length > kw.length && t.startsWith(kw);
        if (t === "/for" || t === "/if" || t === "/with") {
          if (close !== `{${t}}`) fail(p, `{${t}} does not close anything here`);
          break;
        } else if (t === "else") {
          if (!allowElse) fail(p, "{else} is only valid inside an {if ...} block");
          stop = { k: "else" };
          break;
        } else if (starts("else if ") || starts("else if\n")) {
          if (!allowElse) fail(p, "{else if ...} is only valid inside an {if ...} block");
          stop = { k: "elseif", body: t.slice(7), p };
          break;
        } else if (starts("for ") || starts("for\n")) {
          const s = sub(body, p);
          s.skip();
          const lits = s.sepBy(() => s.parseLiteral(), ",");
          s.atEnd("{for ...}");
          acc.push({ k: "for", lits, body: items("{/for}") });
        } else if (starts("with ") || starts("with\n")) {
          const s = sub(body, p);
          s.skip();
          const lits = s.sepBy(() => s.parseLiteral(), ",");
          s.atEnd("{with ...}");
          acc.push({ k: "with", lits, body: items("{/with}") });
        } else if ((starts("if ") || starts("if\n")) && sub(body, p).ifBlock()) {
          // {if cond} ... {/if}; an {if c then a else b} is an expression
          const s = sub(body, p);
          s.skip();
          const e = s.parseExpr();
          s.atEnd("{if ...}");
          acc.push(itemsIf(e));
        } else acc.push({ k: "textExpr", e: exprOf(body, p) });
      } else {
        text += raw[i];
        adv();
      }
    }
    flush();
    return { out: acc, stop };
  };

  const element = (): TElem => {
    const p = here();
    adv();
    const tagStart = here();
    const tag = name().toLowerCase();
    const tagSpan = { start: tagStart, end: here() };
    let kind: Name | undefined;
    let key: Expr | undefined;
    const attrs: [Name, TAttr][] = [];
    const attributes = (): boolean => {
      for (;;) {
        skipWs();
        const c = peekc(0);
        if (c === ">") {
          adv();
          return false;
        } else if (c === "/" && peekc(1) === ">") {
          adv();
          adv();
          return true;
        } else if (c === "#") {
          adv();
          const ks = here();
          kind = { name: name(), start: ks, end: here() };
          if (peekc(0) === "[") {
            const [t, kp] = delimited("[", "]");
            key = exprOf(t, kp);
          }
        } else if (c !== undefined) {
          const as = here();
          const a: Name = { name: name(), start: as, end: here() };
          skipWs();
          if (peekc(0) === "=") {
            adv();
            skipWs();
            const v = peekc(0);
            if (v === '"') {
              adv();
              let b = "";
              while (i < n && raw[i] !== '"') {
                b += raw[i];
                adv();
              }
              if (i >= n) fail(p, `unclosed " in <${tag}>`);
              adv();
              attrs.push([a, { k: "str", s: b }]);
            } else if (v === "{") {
              const [t, tp] = delimited("{", "}");
              attrs.push([a, { k: "expr", e: exprOf(t, tp) }]);
            } else fail(here(), `expected "..." or {...} after ${a.name}=`);
          } else attrs.push([a, { k: "flag" }]);
        } else fail(p, `unclosed <${tag}`);
      }
    };
    const selfClosed = attributes();
    const end = here();
    elements.push({ tag: tagSpan, kind });
    const kids = selfClosed || VOID_TAGS.includes(tag) ? [] : items(`</${tag}>`);
    return { tag, tagSpan, kind, key, attrs, kids, pos: p, end };
  };

  return { items: items(""), elements };
}

// ---------- parts: a use's variables, renamed apart ----------

/** [e] with each variable [x] named [rn(x)] ([rn] leaves enum cases and constants). */
export function renameExpr(rn: (x: string) => string, e: Expr): Expr {
  const r = (x: Expr) => renameExpr(rn, x);
  const nm = (x: Name): Name => ({ ...x, name: rn(x.name) });
  switch (e.k) {
    case "stack": return { ...e, frame: nm(e.frame), statements: mapStack(e.statements, r, nm), result: r(e.result) };
    case "slot": return { ...e, frame: nm(e.frame), index: r(e.index) };
    case "var": return { ...e, name: rn(e.name) };
    case "named": return { ...e, e: r(e.e) };
    case "call": return { ...e, args: e.args.map(r) };
    case "bin": return { ...e, a: r(e.a), b: r(e.b) };
    case "un": case "proj": case "field": case "ok": case "err": return { ...e, a: r(e.a) };
    case "tuple": case "list": return { ...e, es: e.es.map(r) };
    case "if": return { ...e, c: r(e.c), a: r(e.a), b: r(e.b) };
    case "let": return { ...e, x: nm(e.x), a: r(e.a), b: r(e.b) };
    case "fold": case "foldl": return { ...e, l: r(e.l), init: r(e.init), x: nm(e.x), acc: nm(e.acc), body: r(e.body) };
    case "record": return { ...e, fs: e.fs.map((f) => ({ ...f, e: r(f.e) })) };
    case "with": return { ...e, a: r(e.a), fs: e.fs.map((f) => ({ ...f, e: r(f.e) })) };
    case "match": return { ...e, e: r(e.e), none: r(e.none), x: nm(e.x), some: r(e.some) };
    case "matchCases": return { ...e, e: r(e.e), cases: e.cases.map((c) => ({ ...c, vars: c.vars.map(nm), body: r(c.body) })) };
    default: return e;
  }
}

export function renameLiteral(rn: (x: string) => string, l: Literal): Literal {
  const nm = (x: Name): Name => ({ ...x, name: rn(x.name) });
  switch (l.l) {
    case "not": return { ...l, args: l.args.map((a) => renameExpr(rn, a)) };
    case "bind": return { ...l, x: nm(l.x), e: renameExpr(rn, l.e) };
    case "some": case "ok": case "err": case "in": return { ...l, xs: l.xs.map(nm), e: renameExpr(rn, l.e) };
    case "expr": return { ...l, e: renameExpr(rn, l.e) };
  }
}

export function renameItem(rn: (x: string) => string, t: TItem): TItem {
  switch (t.k) {
    case "elem": {
      const el = t.el;
      return {
        k: "elem",
        el: {
          ...el,
          key: el.key && renameExpr(rn, el.key),
          attrs: el.attrs.map(([a, v]): [Name, TAttr] => [a, v.k === "expr" ? { k: "expr", e: renameExpr(rn, v.e) } : v]),
          kids: el.kids.map((k) => renameItem(rn, k)),
        },
      };
    }
    case "text": return t;
    case "textExpr": return { k: "textExpr", e: renameExpr(rn, t.e) };
    case "for": case "with": return { k: t.k, lits: t.lits.map((l) => renameLiteral(rn, l)), body: t.body.map((b) => renameItem(rn, b)) };
    case "if": return { k: "if", e: renameExpr(rn, t.e), body: t.body.map((b) => renameItem(rn, b)), elseBody: t.elseBody?.map((b) => renameItem(rn, b)) };
  }
}

/** A copy of [x] with every position at [at]: a part from another file, shown where its tag is. */
export function placeAt<T>(x: T, at: { pos: number; start: number; end: number }): T {
  if (Array.isArray(x)) return x.map((y) => placeAt(y, at)) as T;
  if (x === null || typeof x !== "object") return x;
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(x as Record<string, unknown>)) {
    if (typeof v === "number" && (k === "pos" || k === "start" || k === "end")) out[k] = at[k];
    else out[k] = placeAt(v, at);
  }
  return out as T;
}

// ---------- the rules ----------

/** A part as a page's tags use it: its parameters and tree, and whether it is written in another file. */
export interface PartUse {
  params: string[];
  items: TItem[];
  /** Declared in another file than the page: its positions are shown at the tag. */
  foreign: boolean;
}

class PageFail extends Error {
  constructor(public err: PageError) {
    super(err.message);
  }
}

/**
 * The rules of a template ([items], at offset [base] of [src]): each element a node fact,
 * each attribute an attr fact, the text inside an element its text fact, and each part a
 * tag like <changes-tab p={p}/> names written out in its place. [parts]: the program's
 * parts, in the order they are declared. [widgets]: the program has a widget, so a tag
 * with a - that names no part is one of its custom elements. [isVar]: the names in a part
 * that are its variables (not enum cases or constants). The errors are the compiler's; an
 * element with one is left out and the rest are still written.
 */
export function templateRules(
  items: TItem[], base: number, src: string,
  opts: { parts?: Map<string, PartUse>; widgets?: boolean; isVar?: (x: string) => boolean } = {},
): { rules: RuleDecl[]; errors: PageError[] } {
  const parts = opts.parts ?? new Map<string, PartUse>();
  const widgets = opts.widgets ?? false;
  const isVar = opts.isVar ?? (() => true);
  const errors: PageError[] = [];
  const rules: RuleDecl[] = [];
  const fail = (at: number, msg: string, span: Span = { start: at, end: at + 1 }): never => {
    throw new PageFail({ pos: at, start: span.start, end: span.end, message: msg });
  };
  // Made-up parts of a rule are shown at the element's tag.
  const add = (rel: string, args: Expr[], conds: Literal[], el: { pos: number; tagSpan: Span }) => {
    const p = el.pos;
    rules.push({
      d: "rule", next: false, page: true,
      head: { name: { name: rel, start: el.tagSpan.start, end: el.tagSpan.end }, args, pos: p },
      body: conds, pos: p, start: p, end: el.tagSpan.end,
    });
  };
  const str = (s: string, el: { pos: number; tagSpan: Span }): Expr => ({ k: "str", s, pos: el.pos, start: el.tagSpan.start, end: el.tagSpan.end });
  const int = (v: number, at: number, span: Span): Expr => ({ k: "int", n: v, pos: at, start: span.start, end: span.end });
  // the text inside an element: runs of white space are one space, and the
  // ends are trimmed; text under {for} / {with} / {if} is a text fact of its own
  const squeeze = (s: string): string => {
    let b = "";
    let sp = false;
    for (const c of s) {
      if (" \n\t\r".includes(c)) sp = true;
      else {
        if (sp) b += " ";
        sp = false;
        b += c;
      }
    }
    if (sp) b += " ";
    return b;
  };
  const texts = (me: [Expr, Expr], conds: Literal[], kids: TItem[], el: TElem) => {
    // white space across a line break is layout, not text
    const layout = (s: string) => s.trim() === "" && s.includes("\n");
    let pieces: ({ s: string } | { e: Expr })[] = [];
    for (const k of kids) {
      if (k.k === "text" && !layout(k.s)) pieces.push({ s: squeeze(k.s) });
      else if (k.k === "textExpr") pieces.push({ e: k.e });
    }
    const first = pieces[0];
    if (first && "s" in first && first.s.startsWith(" ")) pieces[0] = { s: first.s.slice(1) };
    // a space before a child element is part of the text ("use <b>x</b>")
    const last = pieces[pieces.length - 1];
    if (!kids.some((k) => k.k === "elem") && last && "s" in last && last.s.endsWith(" "))
      pieces[pieces.length - 1] = { s: last.s.slice(0, -1) };
    pieces = pieces.filter((x) => !("s" in x && x.s === ""));
    if (pieces.length > 0) {
      const ex = (x: { s: string } | { e: Expr }) => ("s" in x ? str(x.s, el) : x.e);
      const e = pieces.slice(1).reduce<Expr>(
        (acc, x) => ({ k: "bin", op: "++", a: acc, b: ex(x), pos: el.pos, start: el.tagSpan.start, end: el.tagSpan.end }),
        ex(pieces[0]),
      );
      add("text", [me[0], me[1], e], conds, el);
    }
    for (const k of kids) {
      if (k.k === "for" || k.k === "with") texts(me, [...conds, ...k.lits], k.body, el);
      else if (k.k === "if") {
        texts(me, [...conds, { l: "expr", e: k.e }], k.body, el);
        if (k.elseBody && k.elseBody.length > 0) {
          const neg: Expr = { k: "un", op: "!", a: k.e, pos: k.e.pos, start: k.e.start, end: k.e.end };
          texts(me, [...conds, { l: "expr", e: neg }], k.elseBody, el);
        }
      }
    }
  };
  let counter = 0;
  let uses = 0;
  const partNames = [...parts.keys()];
  // a part: its tree in the tag's place, its parameters bound to the tag's values
  const part = (el: TElem, stack: string[]): { binds: Literal[]; body: TItem[] } => {
    const p = el.pos;
    const name = el.tag;
    const at = el.tagSpan;
    const pt = parts.get(name);
    if (!pt)
      return fail(p, `no part <${name}>${partNames.length === 0 ? `: declare it with part ${name}(...) { ... }` : ` (the parts: ${partNames.join(", ")})`}`, at);
    if (stack.includes(name))
      fail(p, `the part <${name}> uses itself (${[...stack].reverse().concat(name).join(" -> ")}): parts cannot recurse`, at);
    if (el.kind || el.key) fail(p, `<${name}> is a part: its elements have names (#...), the tag has none`, el.kind ?? at);
    if (el.kids.some((k) => k.k !== "text" || k.s.trim() !== ""))
      fail(p, `<${name}> is a part: it takes its parameters, not contents (write <${name} .../>)`, at);
    for (const [a] of el.attrs)
      if (!pt.params.includes(a.name)) fail(p, `the part <${name}> has no parameter ${a.name} (its parameters: ${pt.params.join(", ")})`, a);
    uses++;
    if (uses > 20_000) {
      if (uses === 20_001)
        fail(p, "the page uses its parts more than 20000 times (a part that uses another twice doubles it at each level): repeat with {for} instead", at);
      return { binds: [], body: [] };
    }
    const u = uses;
    const rn = (x: string) => (isVar(x) ? `${x}'${u}` : x);
    const tag = { pos: p, start: at.start, end: at.end };
    const binds = pt.params.map((x): Literal => {
      const v = el.attrs.find(([a]) => a.name === x);
      if (!v) return fail(p, `<${name}> needs its parameter ${x}`, at);
      const val = v[1];
      const e: Expr = val.k === "expr" ? val.e : val.k === "str" ? str(val.s, el) : fail(p, `the parameter ${x} of <${name}> needs a value: ${x}={...}`, v[0]);
      return { l: "bind", x: { name: rn(x), start: v[0].start, end: v[0].end }, e, ...tag };
    });
    const body = (pt.foreign ? placeAt(pt.items, tag) : pt.items).map((t) => renameItem(rn, t));
    return { binds, body };
  };
  const walk = (stack: string[], inside: boolean, parent: [Expr, Expr], keyed: boolean, conds: Literal[], kids: TItem[]) => {
    for (const item of kids) {
      try {
        if (item.k === "elem" && item.el.tag.includes("-") && (parts.has(item.el.tag) || !widgets)) {
          // a tag with a - is a part when the program has one of that name; with a
          // widget (widget "x.js"), any other is one of its custom elements
          const { binds, body } = part(item.el, stack);
          walk([item.el.tag, ...stack], inside, parent, keyed, [...conds, ...binds], body);
        } else if (item.k === "elem") {
          const el = item.el;
          const kind = el.kind?.name ?? `${el.tag}@${lineCol(src, el.pos)}`;
          if (kind === "root") fail(el.pos, "#root is the page's own name (its elements' parent); give the element another");
          const key = el.key ?? parent[1];
          const isKeyed = el.key ? true : keyed;
          if (!isKeyed) fail(el.pos, `<${el.tag}> is repeated by {for ...}: give it a key, like <${el.tag} #item[i]>`);
          const me: [Expr, Expr] = [str(kind, el), key];
          // order={e} (0 to 999999) orders repeated elements among themselves; otherwise they follow their keys
          const order = el.attrs.find(([a]) => a.name === "order")?.[1];
          if (order && order.k !== "expr") fail(el.pos, "order takes an expression: order={...}");
          const base = int(counter * 1000000, el.pos, el.tagSpan);
          const place: Expr = order?.k === "expr"
            ? { k: "bin", op: "+", a: base, b: order.e, pos: el.pos, start: el.tagSpan.start, end: el.tagSpan.end }
            : base;
          add("node", [me[0], key, parent[0], parent[1], place, str(el.tag, el)], conds, el);
          counter++;
          for (const [a, v] of el.attrs) {
            if (a.name === "order") continue;
            const ve = v.k === "str" ? str(v.s, el) : v.k === "expr" ? v.e : str("", el);
            add("attr", [me[0], key, str(a.name, el), ve], conds, el);
          }
          texts(me, conds, el.kids, el);
          walk(stack, true, me, isKeyed, conds, el.kids);
        } else if (item.k === "for") walk(stack, inside, parent, false, [...conds, ...item.lits], item.body);
        // a {with} draws what it holds at most once, and an {if} does not repeat
        // it: a key from above still names it
        else if (item.k === "with") walk(stack, inside, parent, keyed, [...conds, ...item.lits], item.body);
        else if (item.k === "if") {
          walk(stack, inside, parent, keyed, [...conds, { l: "expr", e: item.e }], item.body);
          if (item.elseBody && item.elseBody.length > 0) {
            const neg: Expr = { k: "un", op: "!", a: item.e, pos: item.e.pos, start: item.e.start, end: item.e.end };
            walk(stack, inside, parent, keyed, [...conds, { l: "expr", e: neg }], item.elseBody);
          }
        }
        // an element's text is its text fact (see texts)
        else if (item.k === "text") {
          if (!inside && item.s.trim() !== "") fail(base, `text outside an element: ${item.s.trim()}`);
        } else if (!inside) fail(item.e.pos, "text outside an element", item.e);
      } catch (e) {
        if (!(e instanceof PageFail)) throw e;
        errors.push(e.err);
      }
    }
  };
  const root = { pos: base, tagSpan: { start: base, end: base } };
  walk([], false, [str("root", root), int(0, base, root.tagSpan)], true, [], items);
  return { rules, errors };
}

/** "line:col" of an offset, the way the compiler counts (columns in UTF-8 bytes). */
function lineCol(src: string, at: number): string {
  const ls = src.lastIndexOf("\n", at - 1) + 1;
  const line = src.slice(0, ls).split("\n").length;
  return `${line}:${new TextEncoder().encode(src.slice(ls, at)).length + 1}`;
}
