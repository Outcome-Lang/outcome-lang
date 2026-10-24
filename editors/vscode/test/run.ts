// Tests: the built-in checker against the real compiler, the editor features,
// and the server over LSP.
//
//   npm test                 everything that needs no Docker
//   npm test -- --parity     also compare against `ol check` (needs Docker and a built runtime)

import { spawn } from "child_process";
import { readFileSync, readdirSync, statSync } from "fs";
import * as path from "path";
import { pathToFileURL } from "url";
import { TextDocument } from "vscode-languageserver-textdocument";
import * as F from "../src/features";
import { analyze } from "../src/lang/analysis";
import { CompilerResult, offsetOf, runCompiler } from "../src/olcheck";

const repo = path.resolve(__dirname, "../../../..");
let failures = 0;
let passes = 0;
const ok = (cond: unknown, what: string) => {
  if (cond) passes++;
  else {
    failures++;
    console.log(`FAIL ${what}`);
  }
};

function olFiles(dir: string): string[] {
  const out: string[] = [];
  for (const f of readdirSync(dir)) {
    const p = path.join(dir, f);
    if (f === "node_modules" || f === "_build" || f === "scratch" || f.startsWith(".")) continue;
    if (statSync(p).isDirectory()) out.push(...olFiles(p));
    else if (f.endsWith(".ol")) out.push(p);
  }
  return out;
}

/** The first error the built-in checker reports, as the compiler would show it. */
function firstError(src: string): { line: number; col: number; message: string } | undefined {
  const a = analyze(src);
  const e = a.syntaxErrors[0] ? { pos: a.syntaxErrors[0].start, message: a.syntaxErrors[0].message } : a.check.errors[0];
  if (!e) return undefined;
  const doc = TextDocument.create("file:///x.ol", "outcome-lang", 1, src);
  const p = doc.positionAt(e.pos);
  return { line: p.line + 1, col: p.character + 1, message: e.message };
}

// ---------- the corpus ----------

const BASE = `input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
state  todo(id: int, title: str, done: bool)
view   item(id: int, html: str)
view   items(rid: int, rows: list<(int, str)>)
key todo(id).
key response(rid).
answers request(rid) by response(rid).
init todo(1, "a", false).
fn row(id: int, t: str) = "<li>" ++ escape(t) ++ show(id).
item(id, row(id, t)) :- todo(id, t, _).
items(rid, collect((id, h))) :- request(rid, "GET", "/"), item(id, h).
response(rid, 200, "text/html", join(fold rows from nil<str> with (r, acc) => r.1 :: acc)) :- items(rid, rows).
response(rid, 404, "text/plain", "no") :- request(rid, "GET", p), p != "/".
next todo(id, t, d) :- todo(id, t, d).
next todo(rid, t, false) :- request(rid, "POST", "/add"), form(rid, "title", t), t != "".
`;

const MUTATIONS: string[] = [
  "",
  // syntax
  "foo(x :- bar(x).",
  "state s(a int)",
  "item(1, \"x\") :- request(.",
  "item(1, \"unterminated) :- request(_, _, _).",
  "item(1, \"x\") :- request(_, _, _) @",
  "item(1, \"\\q\") :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = [].",
  "item(1, \"x\") :- not 1.",
  "item(1, \"x\") :- request(r, _, _), y = if r then 1.",
  "fn f(x: int) = x",
  "item(1, \"x\") :- request(r, _, _), r == 1",
  "view v(x: lst<int>)",
  "key todo id.",
  "answers request(rid) response(rid).",
  "always todo(i, t, d) i > 0.",
  ": foo.",
  "item(1, \"x\") :- request(r, _, _), y = \"\"\"raw",
  // names and arity
  "item(1, \"x\") :- nope(1).",
  "item(id, t) :- todo(id, t).",
  "item(id) :- todo(id, _, _).",
  "nope(1) :- todo(_, _, _).",
  // types
  "item(t, \"x\") :- todo(id, t, _).",
  "item(id, \"x\") :- todo(id, _, _), form(id2, id, _).",
  "item(1, \"x\") :- not todo(z, _, _).",
  "item(id, \"x\") :- todo(id, _, _), id + 1.",
  "item(id, zz) :- todo(id, _, _).",
  "item(id, \"x\") :- todo(id, t, _), id == t.",
  "item(1, \"x\") :- request(r, _, _), xs = 1 :: 2.",
  "item(1, \"x\") :- request(r, _, _), y = r.0.",
  "item(1, \"x\") :- request(r, _, _), y = (r, r).2.",
  "item(1, \"x\") :- request(r, _, _), y = [1, \"a\"].",
  "item(1, if true then \"a\" else 2) :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = fold r from 0 with (a, b) => a.",
  "item(1, show(1, 2)) :- request(_, _, _).",
  "item(1, show(\"a\")) :- request(_, _, _).",
  "item(1, nope(1)) :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = todo(1).",
  "fn f(x: int) = f(x).",
  "fn f(x: int) = g(x).\nfn g(x: int) = f(x).",
  "fn g(x: int) = x ++ \"a\".",
  "item(1, row(1)) :- request(_, _, _).",
  "item(1, row(\"a\", \"b\")) :- request(_, _, _).",
  "item(1, collect(1)) :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = collect(r).",
  "item(1, \"x\") :- request(r, _, _), y = _.",
  "item(id, \"x\") :- todo(id, t, _), t = 1.",
  "item(1, \"x\") :- form(1, 2 + 2, _).",
  "item(1, \"x\") :- todo(\"a\", _, _).",
  "item(1, \"x\") :- request(r, _, _), y = -\"a\".",
  "item(1, \"x\") :- request(r, _, _), y = !r.",
  "item(1, \"x\") :- request(r, m, _), y = starts_with(m, 1).",
  "item(1, \"x\") :- request(r, m, _), y = let z = m in z + 1.",
  "items(1, collect(1)) :- request(_, _, _).",
  "items(1) :- request(_, _, _).",
  // roles
  "todo(1, \"a\", true) :- request(_, _, _).",
  "next item(1, \"a\") :- request(_, _, _).",
  "request(1, \"a\", \"b\") :- todo(1, _, _).",
  // strata
  "view a(x: int)\nview b(x: int)\na(x) :- request(x, _, _), not b(x).\nb(x) :- a(x), not a(x).",
  "view c(x: int)\nc(x) :- request(x, _, _).\nc(y) :- c(x), y = x + 1.",
  "view c(x: int)\nc(x) :- request(x, _, _).\nc(x + 1) :- c(x).",
  "view e(x: int, ys: list<int>)\ne(x, collect(y)) :- e(x, _), request(y, _, _).",
  "view r(x: int, y: int)\nr(x, y) :- request(x, _, _), request(y, _, _).\nr(x, z) :- r(x, y), r(y, z).",
  // init, key, answers
  "init item(1, \"a\").",
  "init todo(1).",
  "init todo(\"a\", \"b\", true).",
  "init todo(x, \"a\", true).",
  "init nope(1).",
  "key todo(nope).",
  "key nope(x).",
  "answers request(nope) by response(rid).",
  "answers request(rid) by response(nope).",
  // declarations
  "view item(x: int)",
  "view zz(a: int, a: int)",
  // properties: their form is checked here, proofs only by the compiler
  "assume todo(a, b, c) => a > 0.",
  "assume request(a, b, c) => a > 0.",
  "always request(a, b, c) => a > 0.",
  "always todo(a, b) => a > 0.",
  "always todo(a, a, c) => true.",
  "always todo(a + 1, b, c) => true.",
  "always item(i, h) => !todo(i, _, _).",
  "always todo(a, b, c) => item(a, _).",
  "always item(i, h) => todo(z, _, _).",
  "always item(i, h) => i.",
  "always item(i, h) => todo(i, _) || true.",
  "always item(i, h) => todo(i + 1, _, _) || true.",
  "always nope(i) => true.",
  "assume form(r, k, v) => len(k) <= 16.",
  "always item(i, h) => len(h) >= 0.",
  "always todo(i, t, d) => i > 0.",
  // messages, serving a client, shared state
  "from client hi(x: int).\nto client yo(s: str).\nitem(x, s) :- hi(r, c, x), s = show(x).\nyo(r, c, \"a\") :- hi(r, c, _).",
  "from client hi(x: int).\nitem(x, \"a\") :- hi(r, x).",
  "from client hi(rid: int).",
  "from client hi(x: int, conn: str).",
  "from client hi(x: list<int>).",
  "to server hi(x: (int, str)).",
  "from client hi(x: int).\nto server yo(x: int).",
  "from server hi(x: int).\nto server yo(x: int).\nitem(x, \"a\") :- hi(r, x).",
  "from client todo(x: int).",
  "from client hi(x: int, x: int).",
  "from client hi x: int).",
  "from client hi(x: int)",
  "to client 3(x: int).",
  "from client hi(x: int).\nalways hi(r, c, x) => x > 0.",
  "to client yo(x: int).\nyo(r, 1, 2) :- request(r, _, _).\nalways yo(r, c, x) => x > 0.",
  "share todo.",
  "share item.",
  "share nope.",
  "share todo",
  "state s2(a: list<int>)\nshare s2.",
  "shared c(x: int)\nalways c(x) => x > 0.",
  "shared c(x: list<int>)",
  "shared todo(x: int)",
  "shared c(x: int)\nnext c(1) :- request(_, _, _).",
  "serve client 3.",
  "serve client \"nope.ol\".",
  "serve client \"a.ol\".\nserve client \"b.ol\".",
  "serve client \"a.ol\"",
  "share todo.\nalways todo(i, t, d) => i > 0.",
  // properties across ticks
  "always next todo(i, t, d) => todo(i, t, _) || form(i, \"title\", t).",
  "always next todo(i, t, d) => todo(i, _, _).",
  "always next item(i, h) => true.",
  "always next todo(i, t) => true.",
  "always next todo(i, t, d) => len(t).",
  "always next (i) => true.",
];

async function parity(): Promise<void> {
  const settings = { command: [], root: repo, timeoutMs: 60000 };
  const progs = [
    ...olFiles(repo).map((f) => ({ name: path.relative(repo, f), src: readFileSync(f, "utf8"), file: f as string | undefined })),
    ...MUTATIONS.map((m, i) => ({ name: `mutation ${i}: ${m.split("\n").join(" / ")}`, src: BASE + m + "\n", file: undefined })),
  ];
  const results: CompilerResult[] = new Array(progs.length);
  let next = 0;
  await Promise.all(
    Array.from({ length: 4 }, async () => {
      while (next < progs.length) {
        const i = next++;
        results[i] = await runCompiler(progs[i].src, progs[i].file, settings);
      }
    }),
  );
  let proofOnly = 0;
  progs.forEach((p, i) => {
    const r = results[i];
    const mine = firstError(p.src);
    if (r.kind === "unavailable") return ok(false, `${p.name}: compiler unavailable: ${r.message}`);
    if (r.kind === "ok") return ok(!mine, `${p.name}: compiler accepts, built-in says ${JSON.stringify(mine)}`);
    // Columns: the compiler counts bytes.
    const col = offsetOf(p.src, r.line, r.col) - offsetOf(p.src, r.line, 1) + 1;
    // Only the compiler proves properties and reads the client program a server serves.
    const compilerOnly = ["cannot prove", "this initial fact breaks", "no client program", "the server and its client"];
    if (!mine && (r.other || compilerOnly.some((m) => r.message.startsWith(m)))) {
      proofOnly++;
      return ok(true, "");
    }
    ok(
      mine && mine.line === r.line && mine.col === col && mine.message === r.message,
      `${p.name}\n    compiler: ${r.line}:${col}: ${r.message}\n    built-in: ${mine ? `${mine.line}:${mine.col}: ${mine.message}` : "no error"}`,
    );
  });
  console.log(`parity: ${progs.length} programs (${proofOnly} with errors only the compiler can find: proofs, the served client)`);
}

// ---------- features ----------

function at(src: string, needle: string, nth = 0, delta = 0): number {
  let i = -1;
  for (let k = 0; k <= nth; k++) i = src.indexOf(needle, i + 1);
  if (i < 0) throw new Error(`no ${needle}`);
  return i + delta;
}

function features(): void {
  const src = readFileSync(path.join(__dirname, "../../test/fixtures/todo.ol"), "utf8");
  const doc = TextDocument.create("file:///todo.ol", "outcome-lang", 1, src);
  const a = analyze(src);

  const h = F.hover(doc, a, at(src, "todo(id, t, d) :-", 0, 1));
  const hv = (h?.contents as { value: string }).value;
  ok(hv.includes("state todo(id: int, title: str, done: bool)"), `hover on a relation: ${hv}`);
  ok(hv.includes("key todo(id)."), "hover on a relation lists its outcomes");

  const hf = (F.hover(doc, a, at(src, "page(rows)) :-", 0, 1))?.contents as { value: string }).value;
  ok(hf.includes("fn page(rows: list<(int, bool, str)>): str"), `hover on a function: ${hf}`);

  const hvv = (F.hover(doc, a, at(src, "title, done)))))", 0, 1))?.contents as { value: string }).value;
  ok(hvv.includes("title: str"), `hover on a variable: ${hvv}`);

  const hb = (F.hover(doc, a, at(src, "escape(title)", 0, 1))?.contents as { value: string }).value;
  ok(hb.includes("never to output `<`"), "hover on a builtin");

  const hc = (F.hover(doc, a, at(src, "key todo(id)", 0, 10))?.contents as { value: string }).value;
  ok(hc.includes("id: int"), `hover on a key column: ${hc}`);

  // Definition of a variable: the atom that binds it.
  const use = at(src, "not touched(id)", 0, 12);
  const def = F.definition(doc, a, use);
  ok(def && doc.offsetAt(def.range.start) === at(src, "next todo(id, t, d) :- todo(id", 0, 28), "definition of a variable");

  // Definition of a relation and a function.
  const dr = F.definition(doc, a, at(src, "touched(id) :- target"));
  ok(dr && doc.offsetAt(dr.range.start) === at(src, "view touched", 0, 5), "definition of a relation");
  const df = F.definition(doc, a, at(src, "count_open(rows) in", 0, 2));
  ok(df && doc.offsetAt(df.range.start) === at(src, "fn count_open", 0, 3), "definition of a function");

  const refs = F.references(doc, a, at(src, "state  todo", 0, 7), true);
  ok(refs.length === 15, `references of todo: ${refs.length}`);

  const edits = F.rename(doc, a, at(src, "view touched", 0, 5), "affected");
  ok(Array.isArray(edits) && edits.length === 4, `rename a relation: ${JSON.stringify(edits).slice(0, 80)}`);
  ok(F.rename(doc, a, at(src, "view touched", 0, 5), "if") === "if is a keyword", "rename to a keyword is refused");
  ok(F.prepareRename(doc, a, at(src, "escape(title)")) === null, "builtins cannot be renamed");

  const colEdits = F.rename(doc, a, at(src, "state  todo(id", 0, 12), "key_id");
  ok(Array.isArray(colEdits) && colEdits.length === 2, "rename a column also renames it in key");

  const syms = F.symbols(doc, a);
  ok(syms.length === a.decls.length && syms.some((s) => s.name === "todo" && s.children?.length === 3), "document symbols");

  const toks = F.semanticTokens(doc, a);
  ok(toks.length === a.occurrences.length * 5, "semantic tokens");

  const hints = F.inlayHints(doc, a, { start: { line: 0, character: 0 }, end: doc.positionAt(src.length) }, "nonVariables");
  const labels = hints.map((x) => `${doc.positionAt(doc.offsetAt(x.position)).line + 1}:${x.label}`);
  ok(labels.includes("65:status:"), `inlay hints name the columns of constants: ${labels.slice(0, 8).join(" ")}`);
  ok(!hints.some((x) => doc.offsetAt(x.position) === at(src, "segment(rid", 0, 8)), "no hints for variables in nonVariables mode");

  const sig = F.signatureHelp(a, at(src, "todo(id, title, done).", 0, 9));
  ok(sig && sig.signatures[0].label === "state todo(id: int, title: str, done: bool)" && sig.activeParameter === 1, "signature help");

  // Completion inside a rule body, at a fresh position.
  const csrc = src.replace("redirect(rid, \"/\") :- request(rid, \"POST\", _).", "redirect(rid, \"/\") :- request(rid, \"POST\", _), ");
  const cdoc = TextDocument.create("file:///c.ol", "outcome-lang", 1, csrc);
  const ca = analyze(csrc);
  const items = F.completion(cdoc, ca, at(csrc, "\"POST\", _), ", 0, 11));
  const names = items.map((i) => i.label);
  ok(names.includes("todo") && names.includes("rid") && names.includes("escape"), `completion: ${names.slice(0, 12).join(" ")}`);
  ok(!names.includes("state"), "no declaration keywords inside a rule");

  const tsrc = "state s(a: ";
  const tdoc = TextDocument.create("file:///t.ol", "outcome-lang", 1, tsrc);
  ok(F.completion(tdoc, analyze(tsrc), tsrc.length).map((i) => i.label).join() === "int,str,bool,unit,list", "type completion");

  // Error recovery: a broken rule does not hide the rest of the file.
  const bsrc = src.replace("view cleared(id: int)", "view cleared(id: int)\ncleared(id :- oops.");
  const ba = analyze(bsrc);
  ok(ba.syntaxErrors.length >= 1 && ba.decls.filter((d) => d.d === "rel").length === 10, "parse errors recover at the next declaration");

  // Messages and shared state are relations: rid (and on a server conn) come first.
  const msrc = [
    "from client hello(name: str).",
    "to client you(me: int).",
    "state cell(x: int, kind: int)",
    "share cell.",
    "serve client \"c.ol\".",
    "you(rid, conn, len(n)) :- hello(rid, conn, n).",
    "",
  ].join("\n");
  const mdoc = TextDocument.create("file:///m.ol", "outcome-lang", 1, msrc);
  const ma = analyze(msrc);
  ok(ma.syntaxErrors.length === 0 && ma.check.errors.length === 0, `messages check: ${JSON.stringify([...ma.syntaxErrors, ...ma.check.errors])}`);
  const mh = (F.hover(mdoc, ma, at(msrc, "hello(rid", 0, 1))?.contents as { value: string }).value;
  ok(mh.includes("from client hello(name: str)") && mh.includes("hello(rid, conn, name)"), `message hover: ${mh}`);
  const ch = (F.hover(mdoc, ma, at(msrc, "cell.", 0, 1))?.contents as { value: string }).value;
  ok(ch.includes("share cell."), `share appears in the relation's hover: ${ch}`);
  const mrole = ma.occurrences.find((o) => o.name === "you" && !o.isDef);
  ok(mrole?.kind === "rel" && ma.check.rels.get("you")?.role === "output", "a message sent is an output relation");
  const msig = F.signatureHelp(ma, at(msrc, "hello(rid, conn, n)", 0, 12));
  ok(msig?.signatures[0].label === "message hello(rid: int, conn: int, name: str)" && msig.activeParameter === 1, "message signature help");
  ok(F.symbols(mdoc, ma).find((s) => s.name === "hello")?.children?.length === 1, "implicit columns are not symbols");
  const csig = analyze("to server m(x: int).\nshared c(a: int)\nalways c(a) => a > 0.\n");
  ok(csig.check.errors.length === 0, `client side: shared copies can have properties: ${JSON.stringify(csig.check.errors)}`);
  ok(firstError("assume x(a) => a > 0.\n")?.message.startsWith("there is no assume"), "assume is gone");

  // Unicode: columns count UTF-16 units, the compiler's count bytes.
  const u = 'view v(s: str)\nv("✓✓") :- v(x), x == 1.\n';
  const ue = firstError(u)!;
  ok(ue.col === 20 && offsetOf(u, 2, 24) === u.indexOf("=="), `utf-16 vs byte columns: ${JSON.stringify(ue)}`);
}

// ---------- the server over LSP ----------

async function lsp(withCompiler: boolean): Promise<void> {
  const server = spawn(process.execPath, [path.join(__dirname, "..", "server.js"), "--stdio"], { stdio: ["pipe", "pipe", "inherit"] });
  let buf = Buffer.alloc(0);
  const waiters: ((m: any) => boolean)[] = [];
  const seen: any[] = [];
  server.stdout.on("data", (d: Buffer) => {
    buf = Buffer.concat([buf, d]);
    for (;;) {
      const sep = buf.indexOf("\r\n\r\n");
      if (sep < 0) return;
      const len = Number(/Content-Length: (\d+)/.exec(buf.subarray(0, sep).toString())![1]);
      if (buf.length < sep + 4 + len) return;
      const msg = JSON.parse(buf.subarray(sep + 4, sep + 4 + len).toString());
      buf = buf.subarray(sep + 4 + len);
      seen.push(msg);
      for (let i = waiters.length - 1; i >= 0; i--) if (waiters[i](msg)) waiters.splice(i, 1);
    }
  });
  const send = (m: object) => {
    const s = JSON.stringify({ jsonrpc: "2.0", ...m });
    server.stdin.write(`Content-Length: ${Buffer.byteLength(s)}\r\n\r\n${s}`);
  };
  const waitFor = (pred: (m: any) => boolean, ms = 10000) =>
    new Promise<any>((resolve, reject) => {
      const hit = seen.find(pred);
      if (hit) return resolve(hit);
      const t = setTimeout(() => reject(new Error("timeout")), ms);
      waiters.push((m) => (pred(m) ? (clearTimeout(t), resolve(m), true) : false));
    });
  let id = 0;
  const request = async (method: string, params: object) => {
    const my = ++id;
    send({ id: my, method, params });
    return (await waitFor((m) => m.id === my)).result;
  };

  try {
    const init = await request("initialize", { processId: null, rootUri: null, capabilities: {} });
    ok(init.capabilities.hoverProvider && init.capabilities.semanticTokensProvider, "initialize");
    send({ method: "initialized", params: {} });
    const uri = "untitled:test.ol";
    const text = "state s(a: int)\nnext s(x) :- s(y).\n";
    send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "outcome-lang", version: 1, text } } });
    const diag = await waitFor((m) => m.method === "textDocument/publishDiagnostics" && m.params.uri === uri);
    const d = diag.params.diagnostics[0];
    ok(d && d.message === "unbound variable x" && d.range.start.line === 1 && d.range.start.character === 7, `diagnostics over LSP: ${JSON.stringify(diag.params.diagnostics)}`);
    const hov = await request("textDocument/hover", { textDocument: { uri }, position: { line: 1, character: 14 } });
    ok(hov && hov.contents.value.includes("state s(a: int)"), "hover over LSP");
    const comp = await request("textDocument/completion", { textDocument: { uri }, position: { line: 1, character: 13 } });
    ok(Array.isArray(comp) && comp.some((c: any) => c.label === "s"), "completion over LSP");

    if (withCompiler) {
      // A file inside the checkout: the server finds the compiler and reports what only it can.
      const puri = pathToFileURL(path.join(__dirname, "../../test/fixtures/unsaved-proof.ol")).toString();
      const ptext = "input request(rid: int, m: str, p: str)\nstate t(i: int)\nnext t(i) :- t(i).\nnext t(r) :- request(r, _, _).\nalways t(i) => i > 0.\n";
      send({ method: "textDocument/didOpen", params: { textDocument: { uri: puri, languageId: "outcome-lang", version: 1, text: ptext } } });
      const pd = await waitFor(
        (m) => m.method === "textDocument/publishDiagnostics" && m.params.uri === puri && m.params.diagnostics.some((x: any) => x.source === "ol check"),
        60000,
      );
      const x = pd.params.diagnostics.find((y: any) => y.source === "ol check");
      ok(x.message.startsWith("cannot prove this property") && x.range.start.line === 4 && x.relatedInformation?.[0].location.range.start.line === 3,
        `compiler diagnostics over LSP: ${JSON.stringify(x).slice(0, 200)}`);
      const status = await waitFor((m) => m.method === "outcomeLang/compilerStatus" && m.params.uri === puri && m.params.state === "error");
      ok(status, "compiler status notification");
    }
  } finally {
    server.kill();
  }
}

(async () => {
  for (const f of olFiles(repo)) {
    const e = firstError(readFileSync(f, "utf8"));
    ok(!e, `${path.relative(repo, f)} has no built-in errors: ${JSON.stringify(e)}`);
  }
  features();
  await lsp(process.argv.includes("--parity"));
  if (process.argv.includes("--parity")) await parity();
  console.log(`${passes} passed, ${failures} failed`);
  process.exit(failures ? 1 : 0);
})();
