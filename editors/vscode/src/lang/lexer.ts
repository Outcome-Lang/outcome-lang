// Tokens for .ol programs: a port of runtime/lang/lexer.ml.
//
// Offsets and columns count UTF-16 code units (what editors use); the OCaml
// lexer counts bytes, so columns differ only on lines with non-ASCII text.

export type TokKind = "ident" | "kw" | "int" | "string" | "proj" | "field" | "sym" | "template" | "eof";

export interface Token {
  kind: TokKind;
  /** Name, keyword, symbol, the decoded string contents, or a field's name (without its "."). */
  text: string;
  /** For a "template" (the text inside page { ... }): where its "{" is. */
  open?: number;
  /** For "int" and "proj" (an int beyond 2^53 is rounded here; [text] is exact). */
  num?: number;
  start: number;
  end: number;
}

export interface Comment {
  start: number;
  end: number;
  /** The text after "//". */
  text: string;
}

export interface LexError {
  start: number;
  end: number;
  message: string;
}

export const KEYWORDS = [
  "input", "state", "view", "output", "init", "next", "not", "if", "then", "else",
  "let", "in", "fold", "foldl", "from", "with", "true", "false", "fn", "answers", "by", "nil",
  "none", "match", "enum",
];

/** Keywords only at the start of a declaration (followed by a name). */
export const SOFT_KEYWORDS = [
  "key", "always", "assume", "limit", "share", "partition", "shared", "use", "param", "export", "widget", "extern",
  "serve", "eventually", "checked", "promise", "route", "foreign", "update", "upsert", "delete", "add", "keep",
  "rebuild", "transient", "prefer", "own", "on", "otherwise", "type", "newtype", "refine", "test",
];

/** The largest literal a program may write: a native OCaml int's (2^62 - 1), the same everywhere. */
export const MAX_LITERAL = 4611686018427387903n;

// Longest first, so that "==" wins over "=".
// "{" and "}" are blocks (on a(x) { ... }, state r(...) { ... }); a page's braces are a template
const SYMBOLS = ["{", "}",
  ":-", "::", "==", "!=", "<=", ">=", "=>", "++", "&&", "||", "(", ")", "[", "]", ",",
  ".", ":", "=", "<", ">", "+", "-", "*", "/", "%", "!", "|",
];

const kwSet = new Set(KEYWORDS);

export function showToken(t: Token): string {
  switch (t.kind) {
    case "string": return JSON.stringify(t.text);
    case "proj": return "." + t.num;
    case "field": return "." + t.text;
    case "template": return "a page template";
    case "eof": return "end of file";
    default: return t.text;
  }
}

const isIdentStart = (c: string) => (c >= "a" && c <= "z") || (c >= "A" && c <= "Z") || c === "_";
const isDigit = (c: string) => c >= "0" && c <= "9";
const isIdent = (c: string) => isIdentStart(c) || isDigit(c);

/**
 * [part changes-tab(p: int) {]: the declaration so far starts with part and a
 * name, so this brace opens the part's template (back to the end of the
 * previous declaration).
 */
function partHeader(tokens: Token[]): boolean {
  let k = tokens.length;
  while (k > 0) {
    const t = tokens[k - 1];
    if ((t.kind === "sym" && (t.text === "." || t.text === "}")) || t.kind === "template") break;
    k--;
  }
  const a = tokens[k];
  const b = tokens[k + 1];
  return !!a && !!b && a.kind === "ident" && a.text === "part" && b.kind === "ident";
}

export interface LexResult {
  tokens: Token[];
  comments: Comment[];
  errors: LexError[];
}

const BACKSLASH_OUTSIDE =
  "a backslash outside a string: the string before it probably ended early. " +
  "Inside \"...\" write \\\" for a quote, or use single quotes: '<a href=\"/x\">'";

export function tokenize(src: string): LexResult {
  const n = src.length;
  const tokens: Token[] = [];
  const comments: Comment[] = [];
  const errors: LexError[] = [];
  let i = 0;
  // Strip leading UTF-8 BOM if present
  if (i < n && src.charCodeAt(i) === 0xfeff) i++;
  while (i < n) {
    const c = src[i];
    if (c === "\n" || c === " " || c === "\t" || c === "\r") {
      i++;
    } else if (c === "/" && src[i + 1] === "/") {
      const start = i;
      while (i < n && src[i] !== "\n") i++;
      comments.push({ start, end: i, text: src.slice(start + 2, i) });
    } else if (isDigit(c)) {
      const start = i;
      while (i < n && isDigit(src[i])) i++;
      const text = src.slice(start, i);
      // the same limit everywhere: a native OCaml int's (2^62 - 1)
      if (BigInt(text) > MAX_LITERAL)
        errors.push({ start, end: i, message: `the number ${text} is too large to write here; compute it (for example 4611686018427387903 * 4)` });
      tokens.push({ kind: "int", text, num: Number(text), start, end: i });
    } else if (isIdentStart(c)) {
      const start = i;
      while (i < n && isIdent(src[i])) i++;
      // todo#missing: a view the compiler makes for todo
      if (i + 1 < n && src[i] === "#" && isIdentStart(src[i + 1])) {
        i++;
        while (i < n && isIdent(src[i])) i++;
      }
      const s = src.slice(start, i);
      tokens.push({ kind: kwSet.has(s) ? "kw" : "ident", text: s, start, end: i });
    } else if (c === '"' && src[i + 1] === '"' && src[i + 2] === '"' && i + 2 < n) {
      // """raw string""": no escapes, may span lines
      const start = i;
      i += 3;
      const body = i;
      while (i + 2 < n && !(src[i] === '"' && src[i + 1] === '"' && src[i + 2] === '"')) i++;
      if (i + 2 >= n) {
        errors.push({ start, end: start + 3, message: "unterminated raw string" });
        tokens.push({ kind: "string", text: src.slice(body), start, end: n });
        i = n;
      } else {
        tokens.push({ kind: "string", text: src.slice(body, i), start, end: i + 3 });
        i += 3;
      }
    } else if (c === '"' || c === "'") {
      // "..." or '...': the same string either way, so HTML can be written
      // '<a href="/x">' without escaping its quotes
      const q = c;
      const start = i;
      let out = "";
      i++;
      while (i < n && src[i] !== q) {
        const ch = src[i];
        if (ch === "\\" && i + 1 < n) {
          const e = src[i + 1];
          if (e === "n") out += "\n";
          else if (e === "t") out += "\t";
          else if (e === "r") out += "\r";
          else if (e === "e") out += "\x1b"; // escape, for terminal sequences
          else if (e === '"') out += '"';
          else if (e === "'") out += "'";
          else if (e === "\\") out += "\\";
          else errors.push({ start: i, end: i + 2, message: `unknown escape \\${e} (the escapes are \\n \\t \\r \\e \\" \\' \\\\)` });
          i += 2;
        } else {
          out += ch;
          i++;
        }
      }
      if (i >= n) {
        errors.push({ start, end: start + 1, message: "unterminated string" });
        tokens.push({ kind: "string", text: out, start, end: n });
      } else {
        i++;
        tokens.push({ kind: "string", text: out, start, end: i });
      }
    } else if (c === "{" && ((tokens.length > 0 && tokens[tokens.length - 1].kind === "ident" && tokens[tokens.length - 1].text === "page") || partHeader(tokens))) {
      // page { ... } and part name(...) { ... }: everything up to the matching brace,
      // braces inside double-quoted strings aside. The token is the text inside the braces.
      const open = i;
      i++;
      const start = i;
      let depth = 1;
      while (depth > 0) {
        if (i >= n) break;
        const ch = src[i];
        if (ch === '"' || (ch === "'" && depth > 1)) {
          const q = ch;
          i++;
          while (i < n && src[i] !== q) {
            if (src[i] === "\\") i++;
            i++;
          }
        } else if (ch === "{") depth++;
        else if (ch === "}") depth--;
        if (depth > 0) i++;
      }
      if (depth > 0) {
        errors.push({ start, end: start + 1, message: "unclosed page { ... }" });
        tokens.push({ kind: "template", text: src.slice(start), start, end: n, open });
        i = n;
      } else {
        tokens.push({ kind: "template", text: src.slice(start, i), start, end: i, open });
        i++;
      }
    } else if (c === "." && isDigit(src[i + 1] ?? "")) {
      const start = i;
      i++;
      while (i < n && isDigit(src[i])) i++;
      const part = src.slice(start + 1, i);
      if (BigInt(part) > MAX_LITERAL)
        errors.push({ start, end: i, message: `there is no part .${part.length > 20 ? part.slice(0, 20) + "..." : part}: a tuple's parts are .1, .2 and so on` });
      tokens.push({ kind: "proj", text: src.slice(start, i), num: Number(part), start, end: i });
    } else if (c === "." && i > 0 && isIdentStart(src[i + 1] ?? "") && (isIdent(src[i - 1]) || src[i - 1] === ")")) {
      // r.title: a field, written right after what it is a field of (a "."
      // that ends a declaration is followed by a space or a line break)
      const start = i;
      i++;
      const fs = i;
      while (i < n && isIdent(src[i])) i++;
      tokens.push({ kind: "field", text: src.slice(fs, i), start, end: i });
    } else {
      const sym = SYMBOLS.find((s) => src.startsWith(s, i));
      if (sym) {
        tokens.push({ kind: "sym", text: sym, start: i, end: i + sym.length });
        i += sym.length;
      } else {
        // OCaml's %C shows the character quoted, e.g. '@'
        const cp = src.codePointAt(i)!;
        const len = cp > 0xffff ? 2 : 1;
        const message = c === "\\" ? BACKSLASH_OUTSIDE : `unexpected character '${src.slice(i, i + len)}'`;
        errors.push({ start: i, end: i + len, message });
        i += len;
      }
    }
  }
  tokens.push({ kind: "eof", text: "", start: n, end: n });
  return { tokens, comments, errors };
}
