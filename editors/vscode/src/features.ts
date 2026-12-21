// Editor features over an analyzed program: hover, navigation, completion,
// symbols, semantic tokens, inlay hints. Pure functions of the document, so the
// tests can call them without a running server.

import {
  CompletionItem, CompletionItemKind, DocumentHighlight, DocumentSymbol, FoldingRange, Hover, InlayHint,
  InlayHintKind, InsertTextFormat, Location, MarkupKind, Range, SignatureHelp, SymbolKind, TextEdit,
} from "vscode-languageserver/node";
import { TextDocument } from "vscode-languageserver-textdocument";
import * as path from "path";
import { pathToFileURL } from "url";
import { Decl, Expr, Span, TItem, showTy, unchecked } from "./lang/ast";
import { Analysis, Occurrence, declAt, docComment, occurrenceAt, relSignature, showTyShort } from "./lang/analysis";
import { BUILTINS, PartInfo, Source } from "./lang/check";
import { bodyAtoms } from "./lang/formulas";
import { KEYWORDS, Token } from "./lang/lexer";
import { PAGE_DOCS } from "./lang/page";

export const range = (doc: TextDocument, s: Span): Range => ({ start: doc.positionAt(s.start), end: doc.positionAt(s.end) });

const code = (s: string) => "```outcome-lang\n" + s + "\n```";

// ---------- hover ----------

export function hover(doc: TextDocument, a: Analysis, offset: number): Hover | null {
  const o = occurrenceAt(a, offset);
  if (!o) return null;
  const parts = describe(a, o);
  if (!parts) return null;
  return { contents: { kind: MarkupKind.Markdown, value: parts.join("\n\n---\n\n") }, range: range(doc, o) };
}

/** part changes-tab(p: int, g: int) */
const partSignature = (p: PartInfo) => `part ${p.decl.name.name}(${p.decl.params.map((x) => `${x.name.name}: ${showTyShort(x.ty)}`).join(", ")})`;

/** Whether [from] is the file [a] is the analysis of. */
const isHere = (a: Analysis, from: Source) => (from.file && a.file ? from.file === a.file : from.src === a.src);

/** Where [from] is, said from the program's file. */
function whereIs(a: Analysis, from: Source): string {
  if (!from.file) return "another file";
  return "`" + (a.file ? path.relative(path.dirname(a.file), from.file) : from.file).split(path.sep).join("/") + "`";
}

function describe(a: Analysis, o: Occurrence): string[] | undefined {
  if (o.target?.startsWith("partparam:")) {
    // a part's parameter, in its declaration or as a tag's attribute
    const [part, x] = splitLast(o.target.slice(10));
    const p = a.parts.get(part);
    const prm = p?.decl.params.find((y) => y.name.name === x);
    if (!p || !prm) return undefined;
    return [code(`${x}: ${showTyShort(prm.ty)}`), `A parameter of \`${partSignature(p)}\`${o.isDef ? "." : ": the tag gives its value."}`];
  }
  switch (o.kind) {
    case "part": {
      const p = a.parts.get(o.name);
      if (!p) return [code(`<${o.name}>`), "No part has this name."];
      const out = [code(partSignature(p))];
      const doc = isHere(a, p) ? docComment(a, p.decl.start) : undefined;
      if (doc) out.push(doc);
      out.push(`A part of a page${isHere(a, p) ? "" : `, declared in ${whereIs(a, p)}`}: \`<${o.name} .../>\` draws its elements in the tag's place, its parameters bound to the tag's values.`);
      return out;
    }
    case "rel": {
      const ri = a.check.rels.get(o.name);
      if (!ri) return [code(o.name), "Not declared."];
      const out = [code(relSignature(a, o.name)!)];
      const doc = docComment(a, ri.decl.start);
      if (doc) out.push(doc);
      const facts = outcomesOf(a, o.name);
      if (facts.length) out.push(code(facts.join("\n")));
      const { writers, readers } = usage(a, o.name);
      const via = ri.decl.via;
      const asRel = "`" + `${o.name}(${ri.cols.map((c) => c.name.name).join(", ")})` + "`";
      if (via?.kind === "msg")
        out.push(
          `A message ${via.incoming ? "received from" : "sent to"} ${via.peerClient ? "a client" : "the server"}. ` +
            `In rules it is the relation ${asRel}: \`rid\` is the tick${via.peerClient ? ", `conn` the connection" : ""}.`);
      else if (via?.kind === "shared") out.push("A copy of the server's shared state, kept exactly in sync.");
      else if (via?.kind === "page") {
        out.push("Declared by the page block: the page's elements, their attributes and text, and what the user does.");
        if (PAGE_DOCS[o.name]) out.push(PAGE_DOCS[o.name]);
      }
      else if (via?.kind === "made") out.push(`A view the compiler makes: ${via.what}.`);
      out.push(`${roleBlurb(ri.role)} Written by ${plural(writers, "rule")}, read by ${plural(readers, "rule")}.`);
      return out;
    }
    case "type": {
      const nom = a.check.nominals.get(o.name);
      if (nom) {
        const out = [code(`${nom.decl.kw.name} ${o.name} = ${showTyShort(nom.base)}${nom.pred ? " where " + a.src.slice(nom.pred.start, nom.pred.end) : ""}`)];
        const doc = docComment(a, nom.decl.start);
        if (doc) out.push(doc);
        out.push(nom.pred
          ? `A refinement of ${showTyShort(nom.base)}: \`${o.name}(x)\` only where the condition of \`x\` is proved, and the condition is proved of every column of type \`${o.name}\`. \`v.value\` is the ${showTyShort(nom.base)} again.`
          : `A newtype: a ${showTyShort(nom.base)} kept apart from other ${showTyShort(nom.base)}s. \`${o.name}(x)\` makes one, \`v.value\` is the ${showTyShort(nom.base)} again.`);
        return out;
      }
      const u = a.check.unions.get(o.name);
      if (u) {
        const cases = u.cases.map((c) => (c.fields.length ? `${c.name.name}(${c.fields.map((f) => `${f.name.name}: ${showTyShort(f.ty)}`).join(", ")})` : c.name.name));
        const out = [code(`enum ${o.name} = ${cases.join(" | ")}`)];
        const doc = docComment(a, u.decl.start);
        if (doc) out.push(doc);
        out.push("An enum whose cases carry values; a `match` on it names every case.");
        return out;
      }
      const cases = a.check.enums.get(o.name);
      if (cases) return [code(`enum ${o.name} = ${cases.join(" | ")}`)];
      const alias = a.check.aliases.get(o.name);
      if (alias) return [code(`type ${o.name} = ${showTyShort(alias)}`), "A name for a type, in this file (and the files that use it)."];
      const uc = [...a.check.unions.values()].find((x) => x.cases.some((c) => c.name.name === o.name));
      if (uc) {
        const c = uc.cases.find((x) => x.name.name === o.name)!;
        return [code(`${o.name}(${c.fields.map((f) => `${f.name.name}: ${showTyShort(f.ty)}`).join(", ")})`), `A case of \`enum ${uc.name.name}\`.`];
      }
      return [code(o.name), "Not a declared type."];
    }
    case "col": {
      const rel = o.target && splitLast(o.target.slice(4))[0];
      const ri = rel ? a.check.rels.get(rel) : undefined;
      const col = ri?.cols.find((c) => c.name.name === o.name);
      if (!ri || !col) return undefined;
      return [code(`${o.name}: ${showTyShort(col.ty)}`), `Column ${ri.cols.indexOf(col) + 1} of \`${relSignature(a, rel!)}\`.`];
    }
    case "fn": {
      const fn = a.check.fns.get(o.name);
      if (!fn) return [code(o.name), "Not a declared function."];
      const params = fn.params.map((p) => `${p.name.name}: ${showTyShort(p.ty)}`).join(", ");
      const out = [code(`fn ${o.name}(${params})${fn.ret ? ": " + showTyShort(fn.ret) : ""}`)];
      const doc = docComment(a, fn.decl.start);
      if (doc) out.push(doc);
      return out;
    }
    case "builtin": {
      const b = BUILTINS[o.name];
      return [code(b.sig), b.doc];
    }
    case "var":
    case "param": {
      const ty = a.check.varTypes.get(o.start) ?? (o.target ? a.check.varTypes.get(Number(o.target.slice(4))) : undefined);
      const what = o.kind === "param" ? "parameter" : "variable";
      if (!o.target) return [code(o.name), `Unbound ${what}.`];
      return [code(`${o.name}${ty ? ": " + showTyShort(ty) : ""}`), o.isDef ? `Bound here.` : `A ${what}.`];
    }
  }
}

const roleBlurb = (role: string) =>
  ({
    input: "Filled by the platform each tick.",
    state: "Carried between ticks: exactly what the `next` rules derive.",
    view: "Derived inside a tick.",
    output: "Read by the platform after each tick.",
  })[role] ?? "";

const plural = (n: number, w: string) => `${n} ${w}${n === 1 ? "" : "s"}`;

function outcomesOf(a: Analysis, rel: string): string[] {
  const out: string[] = [];
  // written out as the flat declarations (a relation block's lines leave the name out)
  const answers = (d: Decl & { d: "answers" }) =>
    `answers ${d.src.name}(${d.key.name}) by ${d.targets.map((t) => `${t.rel.name}(${t.col.name})`).join(" || ")}${
      d.dflt ? ` else ${a.src.slice(d.dflt.name.start, d.end).replace(/\s+/g, " ").replace(/\.$/, "")}` : ""}.`;
  for (const d of a.decls) {
    const u = unchecked(d);
    const checked = d.d === "checked" && !d.form ? "checked " : "";
    if (u.d === "key" && u.name.name === rel) out.push(`${checked}key ${rel}(${u.cols.map((c) => c.name).join(", ")}).`);
    if (u.d === "answers" && (u.src.name === rel || u.targets.some((t) => t.rel.name === rel))) {
      const t = u.targets[0];
      if (d.d === "checked" && d.form === "promise") out.push(`promise ${u.src.name}(${u.key.name}) => next ${t.rel.name}(${t.col.name}).`);
      else if (d.d === "checked" && d.form === "foreign") out.push(`foreign ${u.src.name}(${u.key.name}) references ${t.rel.name}(${t.col.name}).`);
      else out.push(checked + answers(u));
    }
    if (u.d === "prop" && u.rel.name === rel) out.push(u.text);
    if (u.d === "share" && u.name.name === rel) out.push(`share ${rel}${u.to ? ` to ${u.to.viewer.name} by ${u.to.col.name}` : ""}.`);
    if (u.d === "eventually" && u.rel.name === rel) out.push(u.text);
    if (u.d === "partition" && u.rels.some((r) => r.name === rel)) out.push(`partition ${u.rels.map((r) => r.name).join(", ")} by ${u.col.name}.`);
    if ((u.d === "keep" || u.d === "rebuild" || u.d === "transient") && u.name.name === rel) out.push(`${u.d} ${rel}.`);
    if (u.d === "limit" && u.name.name === rel) out.push(`limit ${rel} ${u.n}.`);
    if (u.d === "index" && u.name.name === rel) out.push(`index ${rel}(${u.cols.map((c) => c.name).join(", ")}).`);
    if (u.d === "cold" && u.name.name === rel) out.push(`cold ${rel}.`);
    if (u.d === "prefer" && u.name.name === rel) out.push(`prefer ${u.kind.name} ${rel}.`);
    if (u.d === "own" && (u.name.name === rel || u.owner.name === rel))
      out.push(`own ${u.name.name}(${u.cols.map((c) => c.name).join(", ")}) by ${u.owner.name}(${u.ownerCols.map((c) => c.name).join(", ")}).`);
  }
  return out;
}

function usage(a: Analysis, rel: string): { writers: number; readers: number } {
  let writers = 0;
  let readers = 0;
  for (const d of a.decls.flatMap((d) => (d.d === "page" ? d.rules : [d]))) {
    if (d.d !== "rule") continue;
    if (d.head.name.name === rel) writers++;
    if (bodyAtoms(d.body, (f) => f === rel).some((a) => a.rel.f.name === rel)) readers++;
  }
  return { writers, readers };
}

// ---------- navigation ----------

/** "a.b.c" as ["a.b", "c"]. */
function splitLast(s: string): [string, string] {
  const i = s.lastIndexOf(".");
  return i < 0 ? [s, ""] : [s.slice(0, i), s.slice(i + 1)];
}

/** [span] of the file [from]. */
function locationIn(from: Source, span: Span): Location | null {
  if (!from.file) return null;
  const d = TextDocument.create(pathToFileURL(from.file).toString(), "outcome-lang", 0, from.src);
  return { uri: d.uri, range: range(d, span) };
}

/** Where [target] is declared when that is in another file of the program: a module's relation, column or function, or a part. */
function declaredElsewhere(a: Analysis, target: string): Location | null {
  const k = target.indexOf(":");
  const kind = target.slice(0, k);
  const name = target.slice(k + 1);
  switch (kind) {
    case "part": {
      const p = a.parts.get(name);
      return p ? locationIn(p, p.decl.name) : null;
    }
    case "partparam": {
      const [part, x] = splitLast(name);
      const p = a.parts.get(part);
      const prm = p?.decl.params.find((y) => y.name.name === x);
      return p && prm ? locationIn(p, prm.name) : null;
    }
    case "rel": {
      const ri = a.check.rels.get(name);
      return ri?.from ? locationIn(ri.from, ri.name) : null;
    }
    case "col": {
      const [rel, col] = splitLast(name);
      const ri = a.check.rels.get(rel);
      const c = ri?.cols.find((x) => x.name.name === col);
      return ri?.from && c ? locationIn(ri.from, c.name) : null;
    }
    case "fn": {
      const fi = a.check.fns.get(name);
      return fi?.from ? locationIn(fi.from, fi.name) : null;
    }
    default:
      return null;
  }
}

export function definition(doc: TextDocument, a: Analysis, offset: number): Location | null {
  const o = occurrenceAt(a, offset);
  if (!o?.target) return null;
  const def = a.defs.get(o.target);
  return def ? { uri: doc.uri, range: range(doc, def) } : declaredElsewhere(a, o.target);
}

/**
 * A part's tags (or a parameter's attributes on them) and its declaration in the program's
 * other files, for [target] (part:NAME or partparam:NAME.P); [isDef] marks the declaration.
 */
function partsElsewhere(a: Analysis, target: string): { loc: Location; isDef: boolean }[] {
  const part = target.startsWith("part:") ? target.slice(5) : undefined;
  const [pp, x] = target.startsWith("partparam:") ? splitLast(target.slice(10)) : ["", ""];
  if (!part && !pp) return [];
  const out: { loc: Location; isDef: boolean }[] = [];
  for (const f of a.others) {
    if (!f.file) continue;
    const d = TextDocument.create(pathToFileURL(f.file).toString(), "outcome-lang", 0, f.src);
    const at = (s: Span, isDef: boolean) => out.push({ loc: { uri: d.uri, range: range(d, s) }, isDef });
    const walk = (items: TItem[]) => {
      for (const it of items) {
        if (it.k === "elem") {
          if (part && it.el.tag === part) at(it.el.tagSpan, false);
          if (pp && it.el.tag === pp) for (const [n] of it.el.attrs) if (n.name === x) at(n, false);
          walk(it.el.kids);
        } else if (it.k === "for" || it.k === "with" || it.k === "if") walk(it.body);
      }
    };
    for (const decl of f.decls) {
      if (decl.d !== "page" && decl.d !== "part") continue;
      if (decl.d === "part" && part === decl.name.name) at(decl.name, true);
      if (decl.d === "part" && pp === decl.name.name) for (const y of decl.params) if (y.name.name === x) at(y.name, true);
      walk(decl.items);
    }
  }
  return out;
}

function sameTarget(a: Analysis, offset: number): Occurrence[] {
  const o = occurrenceAt(a, offset);
  if (!o?.target) return [];
  return a.occurrences.filter((x) => x.target === o.target);
}

export function references(doc: TextDocument, a: Analysis, offset: number, includeDecl: boolean): Location[] {
  const here = sameTarget(a, offset)
    .filter((o) => includeDecl || !o.isDef)
    .map((o) => ({ uri: doc.uri, range: range(doc, o) }));
  // a part's uses may be in any file of the program
  const target = occurrenceAt(a, offset)?.target;
  const there = target ? partsElsewhere(a, target).filter((r) => includeDecl || !r.isDef).map((r) => r.loc) : [];
  return [...here, ...there];
}

export function highlights(doc: TextDocument, a: Analysis, offset: number): DocumentHighlight[] {
  return sameTarget(a, offset).map((o) => ({ range: range(doc, o), kind: o.isDef ? 3 : 2 }));
}

export function prepareRename(doc: TextDocument, a: Analysis, offset: number): Range | null {
  const o = occurrenceAt(a, offset);
  // a part's tags may be in other files, which a rename here does not reach
  return o?.target && o.kind !== "builtin" && o.kind !== "part" && !o.target.startsWith("partparam:") ? range(doc, o) : null;
}

export function rename(doc: TextDocument, a: Analysis, offset: number, newName: string): TextEdit[] | string {
  if (!prepareRename(doc, a, offset)) return "this cannot be renamed here";
  if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(newName) || newName === "_") return `${newName} is not a valid name`;
  if (KEYWORDS.includes(newName)) return `${newName} is a keyword`;
  const o = occurrenceAt(a, offset);
  if (o?.kind === "fn" && newName in BUILTINS) return `${newName} is a builtin function`;
  return sameTarget(a, offset).map((x) => TextEdit.replace(range(doc, x), newName));
}

// ---------- symbols and folding ----------

export function symbols(doc: TextDocument, a: Analysis): DocumentSymbol[] {
  return a.decls.flatMap((d): DocumentSymbol[] => {
    const one = symbol(doc, a, d);
    return one ? [one] : [];
  });
}

function symbol(doc: TextDocument, a: Analysis, d: Decl): DocumentSymbol | undefined {
  {
    const full = range(doc, d);
    const text = summary(a, d);
    switch (d.d) {
      case "rel":
        if (d.via?.kind === "page") return undefined;
        return {
          name: d.name.name, detail: d.role, kind: SymbolKind.Struct, range: full, selectionRange: range(doc, d.name),
          children: d.cols.filter((c) => !c.implicit).map((c) => ({
            name: c.name.name, detail: showTyShort(c.ty), kind: SymbolKind.Field,
            range: range(doc, c.name), selectionRange: range(doc, c.name),
          })),
        };
      case "fn":
        return { name: d.name.name, detail: "fn", kind: SymbolKind.Function, range: full, selectionRange: range(doc, d.name) };
      case "rule":
        return { name: text, detail: d.update ? d.update.kind : d.next ? "next" : "", kind: SymbolKind.Method, range: full, selectionRange: range(doc, d.head.name) };
      case "keep":
      case "rebuild":
      case "transient":
      case "limit":
      case "prefer":
        return { name: text, detail: d.d, kind: SymbolKind.Method, range: full, selectionRange: range(doc, d.name) };
      case "index":
        return { name: text, kind: SymbolKind.Key, range: full, selectionRange: range(doc, d.name) };
      case "cold":
        return { name: text, detail: "cold", kind: SymbolKind.Method, range: full, selectionRange: range(doc, d.name) };
      case "own":
        return { name: text, detail: "own", kind: SymbolKind.Key, range: full, selectionRange: range(doc, d.name) };
      case "enum":
        return {
          name: d.name.name, detail: "enum", kind: SymbolKind.Enum, range: full, selectionRange: range(doc, d.name),
          children: d.cases.map((c) => ({
            name: c.name.name, detail: c.fields.length ? `(${c.fields.map((f) => `${f.name.name}: ${showTyShort(f.ty)}`).join(", ")})` : undefined,
            kind: SymbolKind.EnumMember, range: range(doc, c.name), selectionRange: range(doc, c.name),
          })),
        };
      case "type":
        return { name: d.name.name, detail: `type = ${showTyShort(d.ty)}`, kind: SymbolKind.TypeParameter, range: full, selectionRange: range(doc, d.name) };
      case "nominal":
        return { name: d.name.name, detail: `${d.kw.name} = ${showTyShort(d.base)}`, kind: SymbolKind.Class, range: full, selectionRange: range(doc, d.name) };
      case "route":
        return {
          name: `${d.method.name} ${d.path}`, detail: d.named ? d.name.name : "route", kind: SymbolKind.Struct, range: full,
          selectionRange: range(doc, d.named ? d.name : d.pathSpan),
          children: [
            ...d.segs.flatMap((s) => ("param" in s ? [{ name: s.param.name, detail: showTyShort(s.ty), kind: SymbolKind.Field, range: range(doc, s.param), selectionRange: range(doc, s.param) }] : [])),
            ...d.form.map((c) => ({ name: c.name.name, detail: `form ${showTyShort(c.ty)}`, kind: SymbolKind.Field, range: range(doc, c.name), selectionRange: range(doc, c.name) })),
          ],
        };
      case "desktop":
        return { name: text, kind: SymbolKind.File, range: full, selectionRange: range(doc, d.shellSpan) };
      case "terminal":
        return { name: text, kind: SymbolKind.File, range: full, selectionRange: range(doc, d.fileSpan) };
      case "param":
        return { name: d.name.name, detail: "param", kind: SymbolKind.Struct, range: full, selectionRange: range(doc, d.name) };
      case "paramConst":
        return { name: d.name.name, detail: `param: ${showTyShort(d.ty)}`, kind: SymbolKind.Constant, range: full, selectionRange: range(doc, d.name) };
      case "export":
        return { name: text, kind: SymbolKind.Namespace, range: full, selectionRange: range(doc, d.names[0] ?? d) };
      case "init":
        return { name: text, kind: SymbolKind.Constant, range: full, selectionRange: range(doc, d.name) };
      case "key":
        return { name: text, kind: SymbolKind.Key, range: full, selectionRange: range(doc, d.name) };
      case "answers":
        return { name: text, kind: SymbolKind.Boolean, range: full, selectionRange: range(doc, d.src) };
      case "prop":
        return { name: text, kind: SymbolKind.Boolean, range: full, selectionRange: range(doc, d.rel) };
      case "share":
        return { name: text, kind: SymbolKind.Event, range: full, selectionRange: range(doc, d.name) };
      case "partition":
        return { name: text, kind: SymbolKind.Namespace, range: full, selectionRange: range(doc, d.col) };
      case "serve":
      case "use":
      case "widget":
        return { name: text, kind: SymbolKind.File, range: full, selectionRange: range(doc, d.fileSpan) };
      case "extern":
        return { name: text, kind: SymbolKind.Interface, range: full, selectionRange: range(doc, d.name) };
      case "net":
        return { name: d.name.name, detail: "to net", kind: SymbolKind.Interface, range: full, selectionRange: range(doc, d.name) };
      case "eventually":
        return { name: text, kind: SymbolKind.Boolean, range: full, selectionRange: range(doc, d.rel) };
      case "checked":
        return { name: text, kind: d.form ? SymbolKind.Boolean : SymbolKind.Key, range: full, selectionRange: range(doc, d.kw) };
      case "part":
        return {
          name: d.name.name, detail: `part(${d.params.map((x) => `${x.name.name}: ${showTyShort(x.ty)}`).join(", ")})`, kind: SymbolKind.Class,
          range: full, selectionRange: range(doc, d.name),
          children: d.elements.flatMap((e) => (e.kind ? [{
            name: "#" + e.kind.name, detail: "<" + a.src.slice(e.tag.start, e.tag.end) + ">", kind: SymbolKind.Field,
            range: range(doc, e.tag), selectionRange: range(doc, e.kind),
          }] : [])),
        };
      case "page":
        return {
          name: "page", detail: `${d.elements.length} elements`, kind: SymbolKind.Module, range: full, selectionRange: range(doc, d.kw),
          children: d.elements.flatMap((e) => (e.kind ? [{
            name: "#" + e.kind.name, detail: "<" + a.src.slice(e.tag.start, e.tag.end) + ">", kind: SymbolKind.Field,
            range: range(doc, e.tag), selectionRange: range(doc, e.kind),
          }] : [])),
        };
    }
  }
}

function summary(a: Analysis, d: Decl): string {
  let end = d.end;
  if (d.d === "rule") {
    const neck = a.tokens.find((t) => t.start >= d.head.name.start && t.kind === "sym" && t.text === ":-" && t.start < d.end);
    if (neck) end = neck.start;
  }
  const s = a.src.slice(d.start, end).replace(/\s+/g, " ").trim().replace(/\.$/, "");
  return s.length > 80 ? s.slice(0, 77) + "…" : s;
}

export function folding(doc: TextDocument, a: Analysis): FoldingRange[] {
  const out: FoldingRange[] = [];
  for (const d of a.decls) {
    const s = doc.positionAt(d.start).line;
    const e = doc.positionAt(d.end).line;
    if (e > s) out.push({ startLine: s, endLine: e });
  }
  let runStart = -1;
  let prev = -2;
  for (const c of a.comments) {
    const line = doc.positionAt(c.start).line;
    if (line !== prev + 1) {
      if (runStart >= 0 && prev > runStart) out.push({ startLine: runStart, endLine: prev, kind: "comment" });
      runStart = line;
    }
    prev = line;
  }
  if (runStart >= 0 && prev > runStart) out.push({ startLine: runStart, endLine: prev, kind: "comment" });
  return out;
}

// ---------- semantic tokens ----------

export const tokenTypes = ["relation", "function", "variable", "parameter", "property", "type"];
export const tokenModifiers = ["declaration", "defaultLibrary", "input", "state", "view", "output"];

export function semanticTokens(doc: TextDocument, a: Analysis): number[] {
  const data: number[] = [];
  let line = 0;
  let char = 0;
  for (const o of a.occurrences) {
    let type: number;
    let mods = o.isDef ? 1 : 0;
    switch (o.kind) {
      case "rel": {
        type = 0;
        const role = a.check.rels.get(o.name)?.role;
        if (role) mods |= 1 << tokenModifiers.indexOf(role);
        break;
      }
      case "fn": type = 1; break;
      case "builtin": type = 1; mods |= 2; break;
      case "var": type = 2; break;
      case "param": type = 3; break;
      case "col": type = 4; break;
      case "type": type = 5; break;
      // a part's tag, coloured like a type: it stands for the part's elements
      case "part": type = 5; break;
    }
    const p = doc.positionAt(o.start);
    data.push(p.line - line, p.line === line ? p.character - char : p.character, o.end - o.start, type, mods);
    line = p.line;
    char = p.character;
  }
  return data;
}

// ---------- inlay hints ----------

export type ColumnHints = "off" | "nonVariables" | "all";

export function inlayHints(doc: TextDocument, a: Analysis, r: Range, mode: ColumnHints): InlayHint[] {
  if (mode === "off") return [];
  const from = doc.offsetAt(r.start);
  const to = doc.offsetAt(r.end);
  const out: InlayHint[] = [];
  for (const app of a.applications) {
    if (app.rel.end < from || app.rel.start > to) continue;
    const ri = a.check.rels.get(app.rel.name);
    // an atom with columns by name says which they are
    if (!ri || ri.cols.length !== app.args.length || app.args.some((x) => x.k === "named" || x.k === "rest")) continue;
    app.args.forEach((arg: Expr, i) => {
      const col = ri.cols[i].name.name;
      if (arg.k === "var" && (mode === "nonVariables" || arg.name === col)) return;
      out.push({ position: doc.positionAt(arg.start), label: `${col}:`, kind: InlayHintKind.Parameter, paddingRight: true });
    });
  }
  return out;
}

// ---------- signature help ----------

/**
 * The call [offset] is inside: its name, the argument (by commas) and, for an argument
 * given by name (col: e), the name.
 */
function callAt(a: Analysis, offset: number): { name: string; commas: number; named?: string; argStart: number } | null {
  const toks = a.tokens;
  let depth = 0;
  let commas = 0;
  let argStart = -1;
  for (let k = toks.length - 1; k >= 0; k--) {
    const t = toks[k];
    if (t.start >= offset || t.kind === "eof") continue;
    if (t.kind !== "sym") continue;
    if (t.text === ")" || t.text === "]") depth++;
    else if (t.text === "[") depth > 0 ? depth-- : (depth = -1);
    else if (t.text === "," && depth === 0) {
      if (argStart < 0) argStart = k + 1;
      commas++;
    } else if (t.text === "." && !(toks[k + 1]?.text === "." || toks[k - 1]?.text === ".")) return null;
    else if (t.text === "(") {
      if (depth > 0) { depth--; continue; }
      const f = toks[k - 1];
      if (!f || f.kind !== "ident") return null;
      if (argStart < 0) argStart = k + 1;
      const first = toks[argStart];
      const colon = toks[argStart + 1];
      const named = first?.kind === "ident" && colon?.kind === "sym" && colon.text === ":" && colon.start < offset ? first.text : undefined;
      return { name: f.text, commas, named, argStart };
    }
    if (depth < 0) return null;
  }
  return null;
}

export function signatureHelp(a: Analysis, offset: number): SignatureHelp | null {
  const tag = partTagAt(a, offset);
  if (tag) {
    const p = a.parts.get(tag.tag)!;
    const params = p.decl.params.map((x) => `${x.name.name}: ${showTyShort(x.ty)}`);
    const k = p.decl.params.findIndex((x) => x.name.name === tag.attr);
    return withParams(partSignature(p), params, isHere(a, p) ? docComment(a, p.decl.start) : undefined, Math.max(k, 0));
  }
  const c = callAt(a, offset);
  if (!c) return null;
  // col: e is the argument for that column
  const ri = a.check.rels.get(c.name);
  const k = c.named && ri ? ri.cols.findIndex((x) => x.name.name === c.named) : -1;
  return signatureFor(a, c.name, k >= 0 ? k : c.commas);
}

function signatureFor(a: Analysis, name: string, active: number): SignatureHelp | null {
  const ri = a.check.rels.get(name);
  let label: string;
  let params: string[];
  let doc: string | undefined;
  if (ri) {
    params = ri.cols.map((c) => `${c.name.name}: ${showTyShort(c.ty)}`);
    label = `${ri.decl.via?.kind === "msg" ? "message" : ri.role} ${name}(${params.join(", ")})`;
    doc = ri.decl.via?.kind === "page" ? PAGE_DOCS[name] : docComment(a, ri.decl.start);
  } else if (a.check.fns.has(name)) {
    const fn = a.check.fns.get(name)!;
    params = fn.params.map((p) => `${p.name.name}: ${showTyShort(p.ty)}`);
    label = `fn ${name}(${params.join(", ")})${fn.ret ? ": " + showTyShort(fn.ret) : ""}`;
    doc = docComment(a, fn.decl.start);
  } else if (name in BUILTINS) {
    const b = BUILTINS[name];
    label = b.sig;
    const m = /\((.*)\)/.exec(b.sig);
    params = m && m[1] ? m[1].split(", ") : [];
    doc = b.doc;
  } else return null;
  return withParams(label, params, doc, active);
}

function withParams(label: string, params: string[], doc: string | undefined, active: number): SignatureHelp {
  // Parameters by their offsets in the label, so repeated names highlight the right one.
  const open = label.indexOf("(") + 1;
  let at = open;
  const parameters = params.map((p) => {
    const r: [number, number] = [at, at + p.length];
    at += p.length + 2;
    return { label: r };
  });
  return {
    signatures: [{ label, documentation: doc ? { kind: MarkupKind.Markdown, value: doc } : undefined, parameters }],
    activeSignature: 0,
    activeParameter: Math.min(active, Math.max(params.length - 1, 0)),
  };
}

// ---------- completion ----------

const TYPES = ["int", "str", "bool", "unit", "list", "option", "result", "html"];
const DECL_SNIPPETS: [string, string, string][] = [
  ["input", "input ${1:name}(${2:rid}: ${3:int})", "an input relation, filled by the platform"],
  ["state", "state ${1:name}(${2:id}: ${3:int})", "a state relation, carried between ticks"],
  ["view", "view ${1:name}(${2:rid}: ${3:int})", "a view, derived inside a tick"],
  ["output", "output ${1:name}(${2:rid}: ${3:int})", "an output relation, read by the platform"],
  ["fn", "fn ${1:name}(${2:x}: ${3:int}) =\n  ${0}.", "a function (inlined; no recursion)"],
  ["next", "next ${1:rel}(${2}) :- ${0}.", "a rule for the next tick's state"],
  ["init", "init ${1:rel}(${0}).", "an initial state fact"],
  ["key", "key ${1:rel}(${2:col}).", "at most one fact per key"],
  ["answers", "answers ${1:request}(${2:rid}) by ${3:response}(${4:rid}).", "every fact gets a matching one"],
  ["always", "always ${1:rel}(${2:x}) => ${0}.", "a property, proved for every run"],
  ["always next", "always next ${1:state}(${2:x}) => ${0}.", "a property across ticks, proved on the next rules"],
  ["checked key", "checked key ${1:rel}(${2:col}).", "a key checked on every tick if it cannot be proved"],
  ["checked input", "checked ${1:input}(${2:col}) => ${0}.", "an input condition; a violating fact refuses the whole tick"],
  ["checked answers", "checked answers ${1:request}(${2:rid}) by ${3:response}(${4:rid}).", "answers checked on every tick if it cannot be proved"],
  ["page", "page {\n  <main>\n    ${0}\n  </main>\n}", "the page: elements, attributes and text are facts"],
  ["part", "part ${1:name}-${2:part}(${3:p}: ${4:int}) {\n  ${0}\n}", "a piece of a page, drawn by <name-part p={...}/> (in any file the program uses)"],
  ["from client", "from client ${1:name}(${2:field}: ${3:int}).", "a message from clients (an input: rid, conn, then its fields)"],
  ["to client", "to client ${1:name}(${2:field}: ${3:int}).", "a message to a client (an output: rid, conn, then its fields)"],
  ["from server", "from server ${1:name}(${2:field}: ${3:int}).", "a message from the server (an input: rid, then its fields)"],
  ["to server", "to server ${1:name}(${2:field}: ${3:int}).", "a message to the server (an output: rid, then its fields)"],
  ["serve client", "serve client \"${1:client.ol}\".", "the client program this server serves"],
  ["share", "share ${1:state}.", "replicate a state relation to clients"],
  ["partition", "partition ${1:state} by ${2:col}.", "ticks of different partitions run in parallel"],
  ["shared", "shared ${1:name}(${2:x}: ${3:int})", "a client's copy of the server's shared state"],
  ["enum", "enum ${1:name} = ${2:A} | ${0:B}.", "a type with these cases"],
  ["enum with values", "enum ${1:shape} = ${2:Circle}(${3:r}: ${4:int}) | ${0:Empty}.", "a type whose cases carry values"],
  ["type", "type ${1:name} = (${2:x}: ${3:int}).", "a name for a type, in this file"],
  ["newtype", "newtype ${1:UserId} = ${2:int}.", "a type kept apart from its base type"],
  ["refine", "refine ${1:Title} = ${2:str} where ${0:len(value) > 0}.", "a base type and a condition on its value, proved of every column"],
  ["route", "route ${1|GET,POST,PUT,PATCH,DELETE|} \"/${2:path}\" {\n  ${0}\n}", "the rules for the requests of one endpoint, its values decoded"],
  ["route form", "route POST \"/${1:path}\" form(${2:field}: ${3:str}) {\n  ${4}\n  bad: ${0}\n}", "a route with form fields, and a reply for a request that does not decode"],
  ["otherwise", "otherwise {\n  ${0}\n}", "the rules for a request of no route's shape"],
  ["on", "on ${1:event}(${2:rid}) {\n  ${0}\n}", "the rules for each fact of an event, its names known in all of them"],
  ["update", "update ${1:state}(${2}) :- ${0}.", "replace the fact of a key that has one (a keyed state relation)"],
  ["upsert", "upsert ${1:state}(${2}) :- ${0}.", "replace the fact of a key, or make it (a keyed state relation)"],
  ["add", "add ${1:state}(${2}) :- ${0}.", "add a fact for a key no fact has (a keyed state relation)"],
  ["delete", "delete ${1:state}(${2}) :- ${0}.", "remove the fact with this key (a keyed state relation)"],
  ["keep", "keep ${1:state}.", "carry over the facts no update or delete touches (what state does unless it says rebuild)"],
  ["rebuild", "rebuild ${1:state}.", "carry nothing over: the next state is only what the rules make this tick"],
  ["transient", "transient ${1:state}.", "a desktop app never writes this relation to its saved state"],
  ["index", "index ${1:state}(${2:column}).", "a way to find this relation's facts, besides its keys"],
  ["cold", "cold ${1:state}.", "a host may leave this relation's facts in its database and read them by a key or an index"],
  ["prefer", "prefer ${1|delete,update|} ${2:state}.", "which wins when an update and a delete meet on a key"],
  ["limit", "limit ${1:state} ${2:1000}.", "at most this many facts in the state"],
  ["own", "own ${1:state}(${2:id}) by ${3:owner}(${4:id}).", "a fact that goes when its owner's does"],
  ["promise", "promise ${1:request}(${2:rid}) => next ${3:state}(${4:id}).", "every fact of a tick makes the fact it names in the next state"],
  ["foreign", "foreign ${1:state}(${2:col}) references ${3:state}(${4:id}).", "every fact of the next state has the one it names"],
  ["desktop", "desktop \"${1:name}\" page \"${2:shell.html}\".", "a desktop app, run by the native host"],
  ["use", "use \"${1:std/text.ol}\".", "the declarations of another file"],
  ["use as", "use \"${1:std/ratelimit.ol}\" as ${2:name} with ${0}.", "an instance of a module, its names qualified (name.x)"],
];
const EXPR_KEYWORDS: [string, string][] = [
  ["if", "if ${1:c} then ${2:a} else ${0:b}"],
  ["let", "let ${1:x} = ${2:e} in ${0}"],
  ["fold", "fold ${1:list} from ${2:init} with (${3:x}, ${4:acc}) => ${0}"],
  ["nil", "nil<${1:int}>"],
  ["none", "none<${1:int}>"],
  ["match", "match ${1:e} with none => ${2:a} | some(${3:x}) => ${0:b}"],
  ["match cases", "match ${1:e} with ${2:A} => ${3:a} | _ => ${0:b}"],
  ["match result", "match ${1:e} with ok(${2:x}) => ${3:a} | err(${4:e}) => ${0:b}"],
  ["with", "with (${1:field}: ${0:value})"],
  ["ok", "ok<${1:str}>(${0:x})"],
  ["err", "err<${1:int}>(${0:e})"],
  ["not", "not "],
  ["true", "true"],
  ["false", "false"],
];

/**
 * Inside a page's or part's template, in the opening tag of a part (<changes-tab p={p} ...):
 * the part, and the attribute being written, if any.
 */
function partTagAt(a: Analysis, offset: number): { tag: string; attr?: string; given: string[]; inExpr: boolean } | undefined {
  const tpl = a.tokens.find((t) => t.kind === "template" && t.start <= offset && offset <= t.end);
  if (!tpl) return undefined;
  const before = a.src.slice(tpl.start, offset);
  const m = /<([A-Za-z][A-Za-z0-9_:-]*)(\s[^<>]*)$/.exec(before);
  if (!m || !a.parts.has(m[1].toLowerCase())) return undefined;
  const rest = m[2];
  const inExpr = (rest.match(/\{/g) ?? []).length > (rest.match(/\}/g) ?? []).length;
  const given = [...rest.matchAll(/([A-Za-z_][A-Za-z0-9_-]*)\s*=/g)].map((x) => x[1]);
  const last = /([A-Za-z_][A-Za-z0-9_-]*)(\s*=\s*(\{[^}]*|"[^"]*)?)?$/.exec(rest);
  return { tag: m[1].toLowerCase(), attr: last?.[1], given, inExpr };
}

/** In a template: after "<", the program's parts; in a part's tag, the parameters it does not give yet. */
function templateCompletion(doc: TextDocument, a: Analysis, offset: number): CompletionItem[] | undefined {
  const tpl = a.tokens.find((t) => t.kind === "template" && t.start <= offset && offset <= t.end);
  if (!tpl) return undefined;
  const before = a.src.slice(tpl.start, offset);
  const open = /<([A-Za-z][A-Za-z0-9_:-]*)?$/.exec(before);
  if (open) {
    const typed = open[1] ?? "";
    const r = range(doc, { start: offset - typed.length, end: offset });
    return [...a.parts.values()].map((p): CompletionItem => {
      const name = p.decl.name.name;
      const attrs = p.decl.params.map((x, i) => ` ${x.name.name}={\${${i + 1}:${x.name.name}}}`).join("");
      return {
        label: name, kind: CompletionItemKind.Class, detail: partSignature(p), filterText: name, sortText: "0" + name,
        documentation: isHere(a, p) ? docComment(a, p.decl.start) : `Declared in ${whereIs(a, p)}.`,
        textEdit: TextEdit.replace(r, `${name}${attrs}/>`), insertTextFormat: InsertTextFormat.Snippet,
      };
    });
  }
  const tag = partTagAt(a, offset);
  if (tag && !tag.inExpr) {
    const p = a.parts.get(tag.tag)!;
    return p.decl.params.filter((x) => !tag.given.includes(x.name.name)).map((x): CompletionItem => ({
      label: x.name.name, kind: CompletionItemKind.Property, detail: showTyShort(x.ty), sortText: "0" + x.name.name,
      insertText: `${x.name.name}={\${1:${x.name.name}}}`, insertTextFormat: InsertTextFormat.Snippet,
    }));
  }
  return undefined;
}

export function completion(doc: TextDocument, a: Analysis, offset: number): CompletionItem[] {
  const inTemplate = templateCompletion(doc, a, offset);
  if (inTemplate) return inTemplate;
  const toks = a.tokens.filter((t) => t.kind !== "eof");
  // The word being typed, if any, and the token before it.
  let k = toks.findIndex((t) => t.end >= offset);
  if (k < 0) k = toks.length;
  const cur = toks[k] && toks[k].start < offset && (toks[k].kind === "ident" || toks[k].kind === "kw") ? toks[k] : undefined;
  const prevIdx = cur ? k - 1 : toks[k] && toks[k].start < offset ? k : k - 1;
  const prev = toks[prevIdx];
  const prev2 = toks[prevIdx - 1];
  const wordStart = cur ? cur.start : offset;

  const isSym = (t: Token | undefined, s: string) => t?.kind === "sym" && t.text === s;
  const typePosition =
    (isSym(prev, ":") && isTypeContext(toks, prevIdx)) ||
    (isSym(prev, "<") && ["list", "nil", "option", "none", "result", "ok", "err"].includes(prev2?.text ?? "")) ||
    (isSym(prev, "=") && ["type", "newtype", "refine"].includes(toks[prevIdx - 2]?.text ?? "") && prev2?.kind === "ident");
  if (typePosition) return TYPES.map((t) => ({ label: t, kind: CompletionItemKind.TypeParameter }));

  const items: CompletionItem[] = [];
  const nextChar = doc.getText().charAt(cur ? cur.end : offset);
  const afterNot = prev?.kind === "kw" && prev.text === "not";
  const lineBefore = doc.getText().slice(doc.getText().lastIndexOf("\n", wordStart - 1) + 1, wordStart);
  // A new line after a finished declaration (relation declarations end at their ")").
  const atDeclStart =
    lineBefore.trim() === "" && (!prev || isSym(prev, ".") || isSym(prev, ")") || isSym(prev, ">") || isSym(prev, "}")) &&
    !insideParens(toks, prevIdx);

  // an argument of an atom: its columns by name (col: e), and .. for the rest
  if (isSym(prev, "(") || isSym(prev, ",")) {
    const call = callAt(a, wordStart);
    const ri = call && a.check.rels.get(call.name);
    if (call && ri) {
      const named = new Set<string>();
      for (let j = call.argStart; j < toks.length && toks[j].start < wordStart; j++)
        if (toks[j].kind === "ident" && isSym(toks[j + 1], ":")) named.add(toks[j].text);
      for (const c of ri.cols)
        if (!named.has(c.name.name))
          items.push({ label: `${c.name.name}:`, kind: CompletionItemKind.Field, detail: showTyShort(c.ty), insertText: `${c.name.name}: `, sortText: "0" + c.name.name, filterText: c.name.name });
      items.push({ label: "..", kind: CompletionItemKind.Keyword, detail: "the columns not given (each _)", insertText: "..", sortText: "0~" });
    }
  }

  if (atDeclStart)
    for (const [label, snippet, detail] of DECL_SNIPPETS)
      items.push({ label, kind: CompletionItemKind.Keyword, detail, insertText: snippet, insertTextFormat: InsertTextFormat.Snippet, sortText: "0" + label });

  for (const [name, ri] of a.check.rels) {
    const sig = relSignature(a, name)!;
    const item: CompletionItem = {
      label: name, kind: CompletionItemKind.Struct, detail: sig,
      documentation: docComment(a, ri.decl.start), sortText: "1" + name,
    };
    if (nextChar !== "(") {
      item.insertText = `${name}(${ri.cols.map((c, i) => `\${${i + 1}:${c.name.name}}`).join(", ")})`;
      item.insertTextFormat = InsertTextFormat.Snippet;
    }
    items.push(item);
  }
  if (afterNot) return items;

  for (const [name, fn] of a.check.fns) {
    const params = fn.params.map((p) => `${p.name.name}: ${showTyShort(p.ty)}`).join(", ");
    const item: CompletionItem = {
      label: name, kind: CompletionItemKind.Function, detail: `fn ${name}(${params})${fn.ret ? ": " + showTyShort(fn.ret) : ""}`,
      documentation: docComment(a, fn.decl.start), sortText: "2" + name,
    };
    if (nextChar !== "(") {
      item.insertText = `${name}(${fn.params.map((p, i) => `\${${i + 1}:${p.name.name}}`).join(", ")})`;
      item.insertTextFormat = InsertTextFormat.Snippet;
    }
    items.push(item);
  }
  for (const [name, b] of Object.entries(BUILTINS)) {
    items.push({
      label: name, kind: CompletionItemKind.Function, detail: b.sig, documentation: { kind: MarkupKind.Markdown, value: b.doc },
      sortText: "3" + name,
      ...(nextChar !== "(" ? { insertText: `${name}($1)`, insertTextFormat: InsertTextFormat.Snippet } : {}),
    });
  }
  for (const [label, snippet] of EXPR_KEYWORDS)
    items.push({ label, kind: CompletionItemKind.Keyword, insertText: snippet, insertTextFormat: InsertTextFormat.Snippet, sortText: "4" + label });

  for (const [name, ty] of variablesInScope(a, toks, prevIdx, wordStart))
    items.push({ label: name, kind: CompletionItemKind.Variable, detail: ty, sortText: "00" + name });
  return items;
}

/** Inside the parentheses of a relation declaration or a function's parameters. */
function isTypeContext(toks: Token[], idx: number): boolean {
  for (let k = idx; k >= 0; k--) {
    const t = toks[k];
    if (t.kind === "sym" && t.text === ".") return false;
    if (t.kind === "kw" && ["input", "state", "view", "output", "fn", "enum"].includes(t.text)) return true;
    if (t.kind === "ident" && ["param", "form", "shared"].includes(t.text)) return true;
    // message and shared-copy declarations: [from client m(x: ...)], [shared r(x: ...)]
    const next = toks[k + 1];
    if (["from", "to"].includes(t.text) && (next?.text === "client" || next?.text === "server")) return true;
  }
  return false;
}

function insideParens(toks: Token[], idx: number): boolean {
  let depth = 0;
  for (let k = idx; k >= 0; k--) {
    const t = toks[k];
    if (t.kind !== "sym") continue;
    if (t.text === ")") depth++;
    else if (t.text === "(") {
      if (depth === 0) return true;
      depth--;
    } else if (t.text === ".") return false;
  }
  return false;
}

/** Variables written earlier in the declaration being edited, with types where known. */
function variablesInScope(a: Analysis, toks: Token[], idx: number, wordStart: number): Map<string, string> {
  const out = new Map<string, string>();
  const d = declAt(a, wordStart);
  if (d) {
    for (const o of a.occurrences)
      if ((o.kind === "var" || o.kind === "param") && o.isDef && o.start >= d.start && o.end <= wordStart && !out.has(o.name)) {
        const ty = a.check.varTypes.get(o.start);
        out.set(o.name, ty ? showTy(ty) : "");
      }
    return out;
  }
  // The declaration does not parse yet: fall back to the names written since the last ".".
  const known = new Set([...a.check.rels.keys(), ...a.check.fns.keys(), ...Object.keys(BUILTINS)]);
  for (let k = idx; k >= 0; k--) {
    const t = toks[k];
    if (t.kind === "sym" && t.text === ".") break;
    const next = toks[k + 1];
    if (t.kind === "ident" && t.text !== "_" && !known.has(t.text) && !(next?.kind === "sym" && (next.text === "(" || next.text === ":")))
      if (!out.has(t.text)) out.set(t.text, "");
  }
  return out;
}
