// Page templates: a port of parse_page in runtime/lang/parser.ml.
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

import { Column, Decl, Expr, Literal, Name, PageElement, RuleDecl, Span, TInt, TStr } from "./ast";
import { ParseError } from "./parseError";

/** Parsing a piece of the template ({...}, [...], {for ...}) with the program's parser. */
export interface SubParser {
  parseExpr(): Expr;
  parseLiteral(): Literal;
  sepBy<T>(f: () => T, sep: string): T[];
  /** Skips the first token ("for", "if"). */
  skip(): void;
  /** Fails unless every token was used: "unexpected X in [what]". */
  atEnd(what: string): void;
  /** Whether the piece is an {if cond} block (rather than an if-expression). */
  ifBlock(): boolean;
}

type TAttr = { k: "str"; s: string } | { k: "expr"; e: Expr } | { k: "flag" };

type TItem =
  | { k: "elem"; el: TElem }
  | { k: "text"; s: string }
  | { k: "textExpr"; e: Expr }
  | { k: "for"; lits: Literal[]; body: TItem[] }
  | { k: "if"; e: Expr; body: TItem[] };

interface TElem {
  tag: string;
  tagSpan: Span;
  kind?: Name;
  key?: Expr;
  attrs: [string, TAttr][];
  kids: TItem[];
  /** Offset of its "<". */
  pos: number;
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
 * [raw] is the text inside the braces, starting at offset [base] of [src].
 * [sub] parses a piece of it that starts at an offset.
 */
export function parsePage(
  raw: string, base: number, src: string, sub: (text: string, at: number) => SubParser,
): { rules: RuleDecl[]; elements: PageElement[] } {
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
      if (c === '"') {
        adv();
        while (i < n && raw[i] !== '"') {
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

  const items = (close: string): TItem[] => {
    // close: "" at the end of the page, "</tag>", "{/for}" or "{/if}"
    const acc: TItem[] = [];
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
      } else if (raw[i] === "<" && peekc(1) === "/") {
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
      } else if (raw[i] === "<") {
        flush();
        acc.push({ k: "elem", el: element() });
      } else if (raw[i] === "{") {
        flush();
        const [body, p] = delimited("{", "}");
        const t = body.trim();
        const starts = (kw: string) => t.length > kw.length && t.startsWith(kw);
        if (t === "/for" || t === "/if") {
          if (close !== `{${t}}`) fail(p, `{${t}} does not close anything here`);
          break;
        } else if (starts("for ") || starts("for\n")) {
          const s = sub(body, p);
          s.skip();
          const lits = s.sepBy(() => s.parseLiteral(), ",");
          s.atEnd("{for ...}");
          acc.push({ k: "for", lits, body: items("{/for}") });
        } else if ((starts("if ") || starts("if\n")) && sub(body, p).ifBlock()) {
          // {if cond} ... {/if}; an {if c then a else b} is an expression
          const s = sub(body, p);
          s.skip();
          const e = s.parseExpr();
          s.atEnd("{if ...}");
          acc.push({ k: "if", e, body: items("{/if}") });
        } else acc.push({ k: "textExpr", e: exprOf(body, p) });
      } else {
        text += raw[i];
        adv();
      }
    }
    flush();
    return acc;
  };

  const element = (): TElem => {
    const p = here();
    adv();
    const tagStart = here();
    const tag = name().toLowerCase();
    const tagSpan = { start: tagStart, end: here() };
    let kind: Name | undefined;
    let key: Expr | undefined;
    const attrs: [string, TAttr][] = [];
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
          const a = name();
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
            } else fail(here(), `expected "..." or {...} after ${a}=`);
          } else attrs.push([a, { k: "flag" }]);
        } else fail(p, `unclosed <${tag}`);
      }
    };
    const selfClosed = attributes();
    elements.push({ tag: tagSpan, kind });
    const kids = selfClosed || VOID_TAGS.includes(tag) ? [] : items(`</${tag}>`);
    return { tag, tagSpan, kind, key, attrs, kids, pos: p };
  };

  const top = items("");

  // ---- the rules ----
  const rules: RuleDecl[] = [];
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
  // ends are trimmed; text under {for} / {if} is a text fact of its own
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
    const last = pieces[pieces.length - 1];
    if (last && "s" in last && last.s.endsWith(" ")) pieces[pieces.length - 1] = { s: last.s.slice(0, -1) };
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
      if (k.k === "for") texts(me, [...conds, ...k.lits], k.body, el);
      else if (k.k === "if") texts(me, [...conds, { l: "expr", e: k.e }], k.body, el);
    }
  };
  let counter = 0;
  const walk = (inside: boolean, parent: [Expr, Expr], keyed: boolean, conds: Literal[], kids: TItem[]) => {
    for (const item of kids) {
      if (item.k === "elem") {
        const el = item.el;
        const kind = el.kind?.name ?? `${el.tag}@${lineCol(src, el.pos)}`;
        const key = el.key ?? parent[1];
        const isKeyed = el.key ? true : keyed;
        if (!isKeyed) fail(el.pos, `<${el.tag}> is repeated by {for ...}: give it a key, like <${el.tag} #item[i]>`);
        const me: [Expr, Expr] = [str(kind, el), key];
        // order={e} (0 to 999999) orders repeated elements among themselves; otherwise they follow their keys
        const order = el.attrs.find(([a]) => a === "order")?.[1];
        if (order && order.k !== "expr") fail(el.pos, "order takes an expression: order={...}");
        const base = int(counter * 1000000, el.pos, el.tagSpan);
        const place: Expr = order?.k === "expr"
          ? { k: "bin", op: "+", a: base, b: order.e, pos: el.pos, start: el.tagSpan.start, end: el.tagSpan.end }
          : base;
        add("node", [me[0], key, parent[0], parent[1], place, str(el.tag, el)], conds, el);
        counter++;
        for (const [a, v] of el.attrs) {
          if (a === "order") continue;
          const ve = v.k === "str" ? str(v.s, el) : v.k === "expr" ? v.e : str("", el);
          add("attr", [me[0], key, str(a, el), ve], conds, el);
        }
        texts(me, conds, el.kids, el);
        walk(true, me, isKeyed, conds, el.kids);
      } else if (item.k === "for") walk(inside, parent, false, [...conds, ...item.lits], item.body);
      // an {if} does not repeat what it holds: a key from above still names it
      else if (item.k === "if") walk(inside, parent, keyed, [...conds, { l: "expr", e: item.e }], item.body);
      // an element's text is its text fact (see texts)
      else if (item.k === "text") {
        if (!inside && item.s.trim() !== "") fail(base, `text outside an element: ${item.s.trim()}`);
      } else if (!inside) fail(item.e.pos, "text outside an element");
    }
  };
  const root = { pos: base, tagSpan: { start: base, end: base } };
  walk(false, [str("root", root), int(0, base, root.tagSpan)], true, [], top);
  return { rules, elements };
}

/** "line:col" of an offset, the way the compiler counts (columns in UTF-8 bytes). */
function lineCol(src: string, at: number): string {
  const ls = src.lastIndexOf("\n", at - 1) + 1;
  const line = src.slice(0, ls).split("\n").length;
  return `${line}:${Buffer.byteLength(src.slice(ls, at), "utf8") + 1}`;
}
