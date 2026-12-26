// Tests: the built-in checker against the real compiler, the editor features,
// and the server over LSP.
//
//   npm test                 everything that needs no Docker
//   npm test -- --parity     also compare against `ol check` (needs Docker and a built runtime)

import { spawn } from "child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "fs";
import { tmpdir } from "os";
import * as path from "path";
import { pathToFileURL } from "url";
import { Hover } from "vscode-languageserver/node";
import { TextDocument } from "vscode-languageserver-textdocument";
import * as onig from "vscode-oniguruma";
import * as tm from "vscode-textmate";
import * as F from "../src/features";
import { Expr } from "../src/lang/ast";
import { analyze, elsewhere, showTyShort } from "../src/lang/analysis";
import { CompilerResult, defaultCommand, findNativeOl, imageOf, interpret, offsetOf, onPath, runCompiler } from "../src/olcheck";
import { runPlan } from "../src/run";

// OL_REPO: another checkout to compare with (its examples and compiler)
const repo = process.env.OL_REPO ? path.resolve(process.env.OL_REPO) : path.resolve(__dirname, "../../../..");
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
  if (!existsSync(dir)) return out;
  for (const f of readdirSync(dir)) {
    const p = path.join(dir, f);
    if (f === "node_modules" || f === "_build" || f === "scratch" || f === "blowups" || f.startsWith(".")) continue;
    if (statSync(p).isDirectory()) out.push(...olFiles(p));
    else if (f.endsWith(".ol")) out.push(p);
  }
  return out;
}

/** The programs that must check clean: the examples, the standard modules and the fixtures. */
const corpus = () => [...olFiles(path.join(repo, "examples")), ...olFiles(path.join(repo, "std")), ...olFiles(path.join(__dirname, "../../test/fixtures"))];

/** Also compared with the compiler: programs written by models (many with errors, which must be the same ones). */
const parityCorpus = () => [...corpus(), ...olFiles(path.join(repo, "bench", "llm", "tasks")), ...olFiles(path.join(repo, "bench", "llm", "runs"))];

/** The first error the built-in checker reports, as the compiler would show it. */
function firstError(src: string, file?: string): { line: number; col: number; message: string } | undefined {
  const a = analyze(src, file, repo);
  const e = a.syntaxErrors[0] ? { pos: a.syntaxErrors[0].start, message: a.syntaxErrors[0].message } : a.check.errors[0];
  if (!e) return undefined;
  const doc = TextDocument.create("file:///x.ol", "outcome-lang", 1, src);
  const p = doc.positionAt(e.pos);
  return { line: p.line + 1, col: p.character + 1, message: e.message };
}

for (const source of [
  'input num(rid: int, n: int)\nchecked num(n) => n > 0 && n < 100.',
  'input num(rid: int, n: int)\nchecked num(_, n) => n > 0 && n < 100.',
  'input num(rid: int, n: int) { checked n > 0. checked n < 100. checked key rid. }',
  'input num(rid: int, n: int) { checked always n > 0. }',
]) ok(!firstError(source), `checked input syntax: ${JSON.stringify(firstError(source))}`);
for (const source of [
  'input num(rid:int,n:int) { checked n + 1. }',
  'input num(rid:int,n:int)\nchecked num(missing) => missing > 0.',
  'input num(rid:int,n:int)\nchecked num(n,n) => n > 0.',
  'state num(n:int) { checked n > 0. }',
]) ok(!!firstError(source), `invalid checked input: ${source}`);

// ---------- the corpus ----------

const BASE = `input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
state  todo(id: int, title: str, done: bool)
view   item(id: int, html: str)
view   items(rid: int, rows: list<(int, str)>)
checked key todo(id).
checked key response(rid).
checked answers request(rid) by response(rid).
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
  // page templates
  "page {\n  <ul>\n    {for todo(i, t, d)}\n      <li #row[i] class={if d then \"done\" else \"open\"}>{t}</li>\n    {/for}\n  </ul>\n}",
  "page {\n  <ul>{for todo(i, t, d)}<li>{t}</li>{/for}</ul>\n}",
  "page {\n  <p>{zz}</p>\n}",
  "page {\n  <p>{1 + \"a\"}</p>\n}",
  "page {\n  <p>{show(1)} and {2}</p>\n}",
  "page {\n  <p>hi</div>\n}",
  "page {\n  <p>hi\n}",
  "page {\n  hello <p>x</p>\n}",
  "page {\n  <p>x</p> {show(1)}\n}",
  "page {\n  <p a=b>x</p>\n}",
  "page {\n  <p>{for todo(i, t, d)}x{/if}</p>\n}",
  "page {\n  <p>{/for}</p>\n}",
  "page {\n  <p>{1 +}</p>\n}",
  "page {\n  <p>{for todo(i, t, d) x}{/for}</p>\n}",
  "page {\n  <p>{if 1 2}x{/if}</p>\n}",
  "page {\n  <p",
  "page {\n  <p title=\"x>y</p>\n}",
  "page {\n  <p>{if d}a{/if}</p>\n}",
  "page {\n  <ul>{for todo(i, t, d)}<li #r[i]>{if d}done{/if}{t}</li>{/for}</ul>\n}",
  "page {\n  <p #a[\"x\"]>y</p>\n}",
  "page {\n  <p #a[1 +]>y</p>\n}",
  "page {\n  <input #new name=\"t\"> <p #out>{t}</p>\n}",
  "page {\n  <p title=\"{\">x</p>\n}",
  "page {\n  <p>&amp; {show(1)}</p>\n}",
  "page {\n  <p>{\"\\q\"}</p>\n}",
  "page {\n  <p>@</p>\n}",
  "page {\n  <p>{@}</p>\n}",
  "page {\n  <br/><hr><p>x</p>\n}",
  "page {\n  <p>x</p>\n}\nclick_ok(r) :- click(r, \"a\", 0).\nview click_ok(r: int)",
  "page {\n  <p>x</p>\n}\nnode(\"a\", 1, \"b\", 2, 3, \"c\") :- request(_, _, _).",
  "page {\n  <p>x</p>\n}\noutput node(kind: str)",
  "output node(kind: str)",
  "input click(rid: int, kind: str, key: int)",
  "input click(rid: int, kind: int, key: int)",
  "page {",
  "page",
  "page(1) :- request(_, _, _).\nview page(x: int)",
  // run-time checks
  "checked key todo(id).",
  "checked answers request(rid) by response(rid).",
  "checked key(x) :- todo(x, _, _).",
  "checked key nope(x).",
  // facts combined with &&, || and not
  "item(id, t) :- todo(id, t, _) || form(id, _, t).",
  "item(id, \"x\") :- todo(id, _, d) && d || form(id, \"t\", _).",
  "item(id, \"x\") :- todo(id, _, _), not (form(id, k, _), k == \"x\").",
  "item(id, \"x\") :- todo(id, _, _), not (form(id, _, _) || request(id, _, _)).",
  "items(1, collect((id, \"x\"))) :- todo(id, _, _) || form(id, _, _).",
  "item(id, t) :- todo(id, t, _) || form(id, _, _).",
  "item(id, \"x\") :- todo(id, _, _) || form(_, _, _), id > 1.",
  "item(1, \"x\") :- request(r, _, _), !todo(r, _, _).",
  "item(1, \"x\") :- request(r, _, _), not (r > 1).",
  "item(1, \"x\") :- request(r, _, _), (if r > 1 then todo(r, _, _) else true).",
  "item(id, \"x\") :- todo(id, _, _) || form(id, 1, _).",
  "fn f(x: int) = not (x > 1).",
  // blocks
  "on request(rid, \"GET\", p) {\n  item(rid, p).\n  item(rid, \"x\") :- p == \"/\".\n}",
  "on request(rid, _, _) {\n  view v(x: int)\n}",
  "on request(rid, _, _) {\n  on form(rid, _, _) { item(rid, \"x\"). }\n}",
  "on request(rid + 1, _, _) {\n  item(rid, \"x\").\n}",
  "on request(rid, _, _) {\n}",
  "on request(rid, _, _) {\n  item(rid, \"x\").",
  "view vv(x: int) {\n  key x.\n  always x > 0.\n}\nvv(1) :- request(_, _, _).",
  "view vv(x: int) {\n  vv(1) :- request(_, _, _).\n}",
  "view vv(x: int) {\n  key x\n}",
  // properties across ticks
  "always next todo(i, t, d) => todo(i, t, _) || form(i, \"title\", t).",
  "always next todo(i, t, d) => todo(i, _, _).",
  "always next item(i, h) => true.",
  "always next todo(i, t) => true.",
  "always next todo(i, t, d) => len(t).",
  "always next (i) => true.",
  // strings and numbers
  "item(1, 'x') :- request(_, _, _).",
  "item(1, 'a\\eb\\r') :- request(_, _, _).",
  "item(1, \"a\\'b\") :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), r == 4611686018427387904.",
  "item(1, \"x\") :- request(r, _, _), r == 4611686018427387903.",
  "item(1, \"x\" ++ \\ \"y\") :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = nil.",
  "item(1, \"a\" ++ if true then \"b\" else \"c\") :- request(_, _, _).",
  "item(1, \"x\") :- request(r, _, _), y = r + \"a\".",
  "item(1, \"x\") :- request(r, _, _), y = \"a\" + \"b\".",
  "item(1, \"x\") :- request(_, _, _). }",
  // newtypes and refinements
  "newtype Id = int.\nview v(x: Id)\nv(Id(r)) :- request(r, _, _).",
  "newtype Id = int.\nview v(x: Id)\nv(r) :- request(r, _, _).",
  "newtype Id = int.\nview v(x: int)\nv(Id(r).value) :- request(r, _, _).",
  "newtype Id = int.\nview v(x: int)\nv(Id(r) + 1) :- request(r, _, _).",
  "newtype id = int.",
  "newtype Id = Id.",
  "newtype Id = html.",
  "newtype Id = int.\nnewtype Id = str.",
  "newtype Id = int.\ninput q(rid: int, x: Id)",
  "refine T = str where len(value) > 0.\ninput q(rid: int, x: T)",
  "refine T = str where len(value) > 0.\nview v(x: list<T>)",
  "refine T = str where len(value).\nview v(x: T)\nv(T(\"a\")) :- request(_, _, _).",
  "refine T = str where len(value) > 0.\nview v(x: T)\nv(T(1)) :- request(_, _, _).",
  "refine T = str.",
  "view v(x: Nope)",
  // enums with values, matches by cases, results
  "enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r | Rect(w, h) => w * h | Empty => 0.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r | Empty => 0 | _ => 1.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r, q) => r | Empty => 0.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r | Circle(q) => q | Empty => 0.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r | Square => 0.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with _ => 1 | Empty => 0.",
  "enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => r | Empty => \"a\".",
  "enum shape = Circle(r: int) | Empty.\nfn mk() = Circle(1, 2).",
  "enum shape = Circle(r: int) | Empty.\nfn mk() = Circle(\"a\").",
  "enum shape = Circle(r: int) | Empty.\nfn mk() = Empty.",
  "enum shape = Circle() | Empty.",
  "enum shape = Circle(r: int, r: str) | Empty.",
  "enum shape = Circle(r: int) | Empty.\nenum other = Empty | Full.",
  "enum mode = A | B.\nfn f(m: mode) = match m with A => 1 | B => 2.",
  "enum mode = A | B.\nfn f(m: mode) = match m with A => 1.",
  "fn f(x: int) = match x with A => 1 | _ => 2.",
  "fn f(o: option<int>) = match o with none => 0 | some(x) => x | _ => 1.",
  "fn f(o: option<int>) = match o with some(x) => x | _ => 1.",
  "fn f(r: result<int, str>) = match r with ok(x) => x | err(e) => 0.",
  "fn f(r: result<int, str>) = match r with ok(x) => x.",
  "fn f() = ok<str>(1).",
  "fn f() = err<int>(\"x\").",
  "fn f() = ok<nope>(1).",
  "view v(x: result<int>)",
  "fn f(x: int) = match x with 1 => 2.",
  // records changed with `with`, names for types
  "type point = (x: int, y: int).\nfn f(p: point) = p.x.",
  "type point = (x: int, y: int).\nfn f(p: point) = p with (z: 1).",
  "type point = (x: int, y: int).\nfn f(p: point) = p with (x: \"a\").",
  "fn f(p: int) = p with (x: 1).",
  "type point = (x: int).\ntype point = (y: int).",
  "fn f(p: (x: int)) = p with (x: 1, x: 2).",
  // x in e
  "view w(x: str)\nw(c) :- request(_, _, p), c in chars(p).",
  "view w(x: int, y: str)\nw(k, c) :- request(_, _, p), (k, c) in enumerate(chars(p)).",
  "view w(x: int, y: str)\nw(k, c) :- request(_, _, p), (k, c) in chars(p).",
  "view w(x: str)\nw(c) :- request(_, _, p), c in p.",
  "view w(x: str)\nw(p) :- request(_, _, p), p in chars(p).",
  "view w(x: int)\nw(k) :- request(_, _, p), k in [1, 2], k > 1.",
  "view w(x: int)\nw(k) :- w(j), k in [j + 1].",
  "fn f(n: int) = u8_at([0, 128, 255], n).",
  "fn f(n: int) = u8_at([256], n).",
  "fn f(n: int) = bounded_iter(4, 0, i, i >= n, i + 1).",
  "fn f(n: int) = bounded_iter(2, n, x, false, true).",
  "fn f(l: list<int>) = enumerate(l).",
  "fn f(l: int) = enumerate(l).",
  "fn f(x: int) = safe_div(x, 0).",
  "fn f(x: int) = safe_div(x).",
  // update, upsert, delete, add, keep, rebuild, prefer
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.\nrebuild s.",
  "state s(k: int, v: str)\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.",
  "state s(k: int, v: str)\nkey s(k).\nupsert s(k, \"x\") :- request(k, _, _).\nrebuild s.",
  "state s(k: int, v: str)\nkey s(k).\nchange s(k, \"x\") :- request(k, _, _).\nkeep s.",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\ndelete s(k, _) :- request(k, \"DELETE\", _).\nkeep s.\nprefer delete s.",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.\nprefer delete s.",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nnext s(1, \"a\") :- request(_, _, _).\nkeep s.",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k) :- request(k, _, _).\nkeep s.",
  "view s(k: int, v: str)\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.",
  "state s(k: int, v: str)\nkey s(k).\nadd s(k, \"x\") :- request(k, _, _).\nkeep s.\nitem(k, \"y\") :- s#exists(k).",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.\nitem(k, \"y\") :- s#missing(k).",
  "state s(k: int, v: str)\nkey s(k).\nadd s(k, \"x\") :- request(k, _, _).\nkeep s.\nitem(k, \"y\") :- s#missing(k).",
  "state s(k: int, v: str)\nkey s(k).\nupdate s(k, \"x\") :- request(k, _, _).\nkeep s.\nitem(k, \"y\") :- s#updated(k).",
  "limit todo 10.",
  "limit item 10.",
  "limit nope 10.",
  "limit todo -1.",
  "limit todo x.",
  // own
  "state s(k: int, v: str)\nkey s(k).\nstate c(k: int, s: int, v: str)\nkey c(k).\nown c(s) by s(k).\nadd c(k, k, \"x\") :- request(k, _, _), s#next(k).\nkeep c.\nadd s(k, \"x\") :- request(k, _, _).\nkeep s.",
  "state c(k: int, s: int, v: str)\nkey c(k).\nown c(s) by todo(id).\nkeep c.",
  "own item(id) by todo(id).",
  "own todo(id) by item(id).",
  "own todo(id) by nope(id).",
  "own todo(id) by todo(id).",
  "state c(k: int, s: str)\nkey c(k).\nown c(s) by todo(id).\nkeep c.",
  "state c(k: int, s: int)\nkey c(k).\nown c(s, k) by todo(id).\nkeep c.",
  "state c(k: int, s: int)\nkey c(k).\nown c(s) by todo(title).\nkeep c.",
  "state c(k: int, s: int)\nkey c(k).\nown c(z) by todo(id).\nkeep c.",
  "state c(k: int, s: int)\nkey c(k).\nown c(s) by todo(id).",
  "state c(k: int, s: int)\nkey c(k).\nown c(s) by todo(id).\nkeep c.\ninit c(1, 9).",
  "state c(k: int, s: int)\nkey c(k).\nown c(s) by todo(id).\nkeep c.\ninit c(1, 1).",
  // answers ... else, promise, foreign
  "answers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"no\").",
  "answers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"no\").\nanswers request(rid) by response(rid) else response(rid, 405, \"text/plain\", \"no\").",
  "answers request(rid) by response(rid) else item(rid, \"no\").",
  "answers request(rid) by response(rid) else response(1, 404, \"text/plain\", \"no\").",
  "answers request(rid) by response(rid) else response(rid, \"x\", \"text/plain\", \"no\").",
  "answers request(rid) by response(rid) else response(rid, 404, collect(1)).",
  "view answer_response(rid: int)\nanswers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"no\").",
  "answers request(rid) by response(rid), item(id).",
  "promise request(rid) => next todo(id).",
  "promise request(rid) => next nope(id).",
  "foreign todo(id) references item(id).",
  "foreign todo(id) references todo(nope).",
  // routes
  "input segment(rid: int, pos: int, seg: str)\nroute GET \"/x\" as gx {\n  response(rid, 200, \"text/plain\", \"x\").\n}\notherwise {\n  response(rid, 404, \"text/plain\", \"no\").\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" {\n  item(id, \"x\").\n  bad: response(rid, 400, \"text/plain\", \"bad\").\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" {\n  item(id, \"x\").\n  bad: item(id, \"y\").\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: str}\" {\n  item(1, id).\n  bad: item(1, id).\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" {\n  item(1, \"x\").\n  bad: item(1, \"y\").\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" => tt.\nitem(id, \"x\") :- tt(_, id).",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" => tt.\nitem(id, \"x\") :- tt(id).",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: bool}\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: nope}\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id}\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"t\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST 5 => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}/{id: int}\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{rid: int}\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" => item.",
  "route POST \"/t\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" form(n: str) => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" form(n: int) => tt.\nitem(n, \"x\") :- tt(_, n).",
  "input segment(rid: int, pos: int, seg: str)\nview unrouted(rid: int)\nroute POST \"/t\" => tt.",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" {\n  route GET \"/u\" { item(1, \"x\"). }\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" {\n  item(1, \"x\").",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" {\n  view v(x: int)\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t\" {\n}\nroute POST \"/t\" {\n  item(1, \"x\").\n}",
  "otherwise {\n  item(1, \"x\").\n}",
  "input segment(rid: int, pos: int, seg: str)\nroute POST \"/t/{id: int}\" {\n  update todo(id, t, true) :- todo(id, t, _).\n  bad: response(rid, 400, \"text/plain\", \"bad\").\n}",
  // names and their types
  "view v(x int)",
  "view v(x)",
  "fn f(x) = 1.",
  "from client hi(x).",
  "view v(x: int).",
  "view v(x: int).\nv(1) :- request(_, _, _).",
  "fn show(x: int) = x.",
  "fn count(x: int) = x.",
  "item(1, \"x\") :- request(r, _, _), nope(r).",
  "item(1, \"x\") :- segment(r, _, _).",
  "item(1, \"x\") :- not nope(1).",
  "item(1, \"x\") :- not row(1, \"a\").",
  "item(1, \"x\") :- request(r, _, _), y = row.",
  // relation blocks
  "state s(k: int, v: str) {\n  key k.\n  limit 5.\n  keep.\n  rebuild.\n}",
  "state s(k: int, v: str) {\n  key k.\n  prefer delete.\n  keep.\n}",
  "state s(k: int, v: str) {\n  key k.\n  own by todo(id).\n  keep.\n}",
  "state s(k: int, v: str) {\n  key k.\n  own (k) by todo(id).\n  keep.\n}",
  "state s(k: int, v: str) {\n  key k.\n  promise k => next todo(id).\n}",
  "state s(k: int, v: str) {\n  key k.\n  foreign k references todo(id).\n}",
  "state s(k: int, v: str) {\n  key k.\n  answers k by todo(id).\n}",
  "state s(k: int, v: str) {\n  key k.\n  nope.\n}",
  "state s(k: int, v: str) {\n  .\n}",
];

/**
 * What the compiler refuses so that a program means what it says, and near it what it accepts:
 * each with a part of the error's message, or none. (In --parity, against the compiler too.)
 */
const HTTP = "input  request(rid: int, method: str, path: str)\ninput  segment(rid: int, pos: int, seg: str)\noutput response(rid: int, status: int, ctype: str, body: str)\n";
const ROLES = "enum role = Admin | User.\ninput  ev(rid: int, u: str)\nview   is(rid: int, r: role)\nis(rid, User) :- ev(rid, _).\nview   grant(rid: int)\n";
const NAMED = "input  ev(rid: int, u: str)\nview   is(rid: int, r: str)\nis(rid, u) :- ev(rid, u).\nview   grant(rid: int)\nfn admin() = \"admin\".\n";
const NET = "input  request(rid: int, method: str, path: str)\ninput  header(rid: int, name: str, value: str)\n";
const doubling = (n: number) =>
  "fn f0(x: int) = x + x.\n" + Array.from({ length: n }, (_, i) => `fn f${i + 1}(x: int) = f${i}(x) + f${i}(x + 1).\n`).join("");
/** 27 alternatives, each with n nots of groups and up to 3 more. */
const nots = (n: number) =>
  `input a(x: int)\ninput b(x: int)\nview v(x: int)\nv(x) :- a(x), ${[
    ...Array(3).fill("(b(x) || not (a(x), b(x)) || not (b(x), a(x)))"), ...Array(n).fill("not (a(x), b(x))")].join(", ")}.`;
const MEANING: [string, string?][] = [
  // the compiler's own views
  ["state todo(id: int, t: str)\nkey todo(id).\nkeep todo.\ninput ev(rid: int, id: int)\nupdate todo(id, \"x\") :- ev(_, id).\nview gone(id: int)\ngone(id) :- ev(_, id), todo#missing(id)."],
  ["input ev(rid: int, id: int)\nview todo#next(id: int)\ntodo#next(id) :- ev(_, id).", "todo#next is a view the compiler makes"],
  ["input ev(rid: int, id: int)\nstate todo(id: int)\ntodo#next(id) :- ev(_, id).", "todo#next is a view the compiler makes"],
  ["fn a#b(x: int) = x.", "a#b is a view the compiler makes"],
  [HTTP + "route GET \"/a\" => a.\nresponse(rid, 200, \"text/plain\", \"a\") :- a(rid).\nresponse(rid, 404, \"text/plain\", \"no\") :- unrouted(rid)."],
  [HTTP + "route GET \"/a\" => a.\nresponse(rid, 200, \"text/plain\", \"a\") :- a(rid).\nunrouted(rid) :- request(rid, \"GET\", \"/a\").", "unrouted is the routes'"],
  [HTTP + "answers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"no\").\nresponse(rid, 200, \"text/plain\", \"x\") :- request(rid, \"GET\", \"/\")."],
  [HTTP + "answers request(rid) by response(rid) else response(rid, 404, \"text/plain\", \"no\").\nanswer_response(rid, 200, \"text/plain\", \"x\") :- request(rid, \"GET\", \"/\").", "write a rule for its target instead"],
  // one name, one declaration
  ["input ev(rid: int, u: str)\nview v(u: str)\nview v(u: str)\nv(u) :- ev(_, u).\nfn f(x: int) = x + 1.\nfn f(x: int) = x  +  1."],
  ["fn ok2(u: str) = u == \"root\".\nfn ok2(u: str) = true.", "fn ok2 is declared twice, and the two differ (the other is at 1:1)"],
  ["view v(u: str)\nview v(u: int)", "v is declared twice, and the two differ (the other is at 1:1)"],
  ["state s(u: str)\nlimit s 5.\nlimit s 6.", "limit s is declared twice, and the two differ"],
  ["fn safe_div(a: int, b: int) = a.", "safe_div is a built-in function"],
  ["enum r = Admin(x: str) | User.\nfn Admin(x: str) = true.", "Admin is already a type or a case"],
  ["newtype Id = int.\nfn Id(x: int) = x.", "Id is already a type or a case"],
  // a case is a constant
  [ROLES + "grant(rid) :- is(rid, r), r == Admin."],
  [ROLES + "grant(rid) :- is(rid, Admin)."],
  [ROLES + "grant(rid) :- is(rid, r), Admin = r.", "Admin is a case of an enum, a constant, so it cannot name a value here"],
  [ROLES + "grant(rid) :- is(rid, r), some(Admin) = int(\"1\").", "Admin is a case of an enum"],
  [ROLES + "grant(rid) :- ev(rid, _), Admin in [1, 2].", "Admin is a case of an enum"],
  [ROLES + "grant(rid) :- ev(rid, _), (let Admin = 1 in Admin) == 1.", "Admin is a case of an enum"],
  [ROLES + "fn f(Admin: int) = 1.", "Admin is a case of an enum"],
  [ROLES + "grant(rid) :- ev(rid, _).\nview ok(rid: int, r: role)\nok(rid, r) :- is(rid, r).\nalways ok(rid, Admin) => rid == rid.", "Admin is a case of an enum"],
  ["enum who = Taken(r: role) | Free.\nenum role = Admin | User.\nstate seat(i: int, w: who)\nnext seat(i, w) :- seat(i, w).\nview a(i: int)\na(i) :- seat(i, Taken(Admin))."],
  // a constant's bare name
  [NAMED + "grant(rid) :- is(rid, admin())."],
  [NAMED + "grant(rid) :- admin = admin(), is(rid, admin)."],
  [NAMED + "grant(rid) :- ev(rid, _), (let admin = 1 in admin) == 1."],
  [NAMED + "grant(rid) :- is(rid, admin).", "admin is a constant here"],
  [NAMED + "grant(rid) :- is(rid, r), r == admin.", "admin is a constant here"],
  [NAMED + "grant(rid) :- is(rid, admin) || ev(rid, \"x\").", "admin is a constant here"],
  [NAMED + "grant(rid) :- ev(rid, _), not is(rid, admin).", "admin is a constant here"],
  [NAMED + "always is(rid, admin) => rid == rid.", "admin is a constant here"],
  // to net
  [NET + "to net a(q: str) post \"https://a.example/x\" header \"X-Note\" = \"hi\" q from header.value[name = \"x-user\"]."],
  [NET + "to net a(q: str) post \"https://a.example/x\" header \"Host\" = \"b.example\" q from header.value[name = \"x-user\"].", "a contract does not set the header Host"],
  [NET + "to net a(q: str) post \"https://a.example/x\" header \"x_forwarded_for\" = \"1\" q from header.value[name = \"x-user\"].", "a contract does not set the header x_forwarded_for"],
  [NET + "to net a(q: str) post \"https://a.example/x\" q from header.value.", "header holds many elements; say which"],
  [NET + "to net a(q: str) post \"http://localhost:9000/x\" header \"Authorization\" = secret K q from header.value[name = \"x-user\"]."],
  [NET + "to net a(q: str) post \"https://a.example/x\" header \"Authorization\" = secret K q from header.value[name = \"x-user\"]."],
  [NET + "to net a(q: str) post \"http://a.example/x\" header \"Authorization\" = secret K q from header.value[name = \"x-user\"].", "a request that carries a secret goes over https://"],
  [NET + "to net a(q: str) post \"http://localhost.a.example/x\" header \"Authorization\" = secret K q from header.value[name = \"x-user\"].", "If localhost.a.example is a private address"],
  [NET + "to net a(q: str) post \"https://a.example/x\" body \"{{q}} {{nope}}\" q from header.value[name = \"x-user\"].", "which is not one of its fields"],
  [NET + "to net a(q: str) post \"https://a.example/x\" body \"{{q {{nope}}\" q from header.value[name = \"x-user\"].", "which is not one of its fields"],
  // what is written out
  ["type p = (x: int, y: int).\nstate a(p: p)\nstate b(p: p, q: (p, p))\nnext a(p) :- a(p).\nnext b(p, q) :- b(p, q)."],
  ["type a = list<b>.\ntype b = (b, int).", "the type b contains itself (a -> b -> b)"],
  ["newtype A = B.\nnewtype B = A.", "the type A contains itself (A -> B -> A)"],
  ["enum tree = Leaf | Node(l: tree, r: tree).", "the type tree contains itself (tree -> tree)"],
  ["type t0 = (int, int).\n" + Array.from({ length: 14 }, (_, i) => `type t${i + 1} = (t${i}, t${i}).\n`).join(""), "has more than 10000 parts"],
  [Array.from({ length: 14 }, (_, i) => `newtype T${i + 1} = (T${i}, T${i}).\n`).join("") + "newtype T0 = int.", "has more than 10000 parts"],
  [doubling(8) + "input ev(rid: int)\nview v(x: int)\nv(f8(rid)) :- ev(rid)."],
  [doubling(24), "with every fn call written out, this comes to more than 1000000 expression nodes"],
  [doubling(16) + "input ev(rid: int)\nview v(x: int)\nv(rid) :- ev(rid).\nalways v(x) => f16(x) == f16(x).", "this property comes to more than 20000 expression nodes"],
  ["fn f(x: (int, int)) = x.99999999999999999999.", "there is no part .99999999999999999999: a tuple's parts are .1, .2 and so on"],
  ["fn f(x: (int, int)) = x.999999999999999999999999999.", "there is no part .99999999999999999999...:"],
  ["page {\n  <p0-x/>\n}\n" + Array.from({ length: 15 }, (_, i) => `part p${i}-x() {\n  <p${i + 1}-x/><p${i + 1}-x/>\n}\n`).join("") + "part p15-x() {\n  <b>x</b>\n}", "the page uses its parts more than 20000 times"],
  [nots(30)],
  [nots(40), "this rule needs more than 1000 views for its nots of groups"],
];

// Rooms, for the partition check (only when the checkout has theories/Partition.v).
const PBASE = `input  ws_msg(rid: int, conn: int, text: str)
input  tick(rid: int)
input  clock(rid: int)
from client say(r: str, text: str).
from client make(r: str).
to client heard(r: str, text: str).
state  room(r: str, owner: int)
state  line(r: str, n: int, text: str)
state  member(c: int, r: str)
state  other(r: int)
view   count(r: str, k: list<int>)
next room(r, o) :- room(r, o).
next room(r, c) :- make(rid, c, r), not room(r, _).
next line(r, n, t) :- line(r, n, t).
next line(r, rid, t) :- say(rid, c, r, t), room(r, _).
next member(c, r) :- member(c, r).
next other(r) :- other(r).
count(r, collect(n)) :- line(r, n, _).
heard(rid, c2, r, t) :- say(rid, c, r, t), member(c2, r).
`;

const PARTITIONS: string[] = [
  "",
  "partition room, line, member by r.",
  "partition room, line, member by r.\npartition other by r.",
  "partition room, room by r.",
  "partition nope by r.",
  "partition count by r.",
  "partition room, line by n.",
  "partition room, other by r.",
  "partition room line by r.",
  "partition room by .",
  "partition by r.",
  "partition room, line, member by r.\nnext line(r, n, t) :- line(r, n, t), room(_, _).",
  "partition room, line, member by r.\nnext line(\"lobby\", n, t) :- line(\"lobby\", n, t).",
  "partition room, line, member by r.\nnext line(\"a\\\"b\", n, t) :- line(\"a\\\"b\", n, t).",
  "partition room, line, member by r.\nview pair(a: str, b: str)\npair(a, b) :- room(a, _), room(b, _).",
  "partition room, line, member by r.\nview owners(o: int)\nowners(o) :- room(r, o).",
  "partition room, line, member by r.\nnext line(r, n, t) :- line(r2, n, t), r = r2.",
  "partition room, line, member by r.\nnext line(r ++ \"\", n, t) :- line(r, n, t).",
  "partition room, line, member by r.\nnext line(r, n, t) :- room(r, _), line(r ++ \"x\", n, t).",
  "partition room, line, member by r.\nnext line(r, rid, t) :- say(rid, c, r0, t), room(r, _).",
  "partition room, line, member by r.\nnext room(r, o) :- room(r, o), not member(o, _).",
  "partition room, line, member by r.\noutput stat(rid: int, t: str)\nstat(rid, t) :- tick(rid), line(r, _, t).",
  "partition room, line, member by r.\noutput stat(rid: int, t: str)\nstat(rid, t) :- tick(rid), line(r, _, t), room(r2, _).",
  "partition room, line, member by r.\nview hot(r: str)\nhot(r) :- clock(rid), line(r, _, _), room(q, _).",
  "partition room, line, member, other by r.",
  "partition room, line, member by r.\ninput time(rid: int, ms: int)\noutput stat(rid: int, t: str)\nstat(rid, t) :- time(rid, _), line(r, _, t), room(r2, _).",
  "partition room, line, member by r.\ninput header(rid: int, name: str, value: str)\noutput stat(rid: int, t: str)\nstat(rid, t) :- header(rid, \"x\", _), line(r, _, t), room(r2, _).",
];

async function parity(): Promise<void> {
  const settings = { command: [], root: repo, timeoutMs: 60000 };
  const corpusFiles = parityCorpus();
  // Companion modules included by a sibling program via `use "..."` (e.g. spotify/protocol.ol)
  // are checked inside their host program by the built-in LSP analyzer, whereas `ol check` checks
  // them standalone without the host's implicit relations (like `desktop`'s `tick`).
  const includedCompanions = new Set<string>();
  for (const f of corpusFiles) {
    const src = readFileSync(f, "utf8");
    for (const m of src.matchAll(/^\s*use\s+"([^"]+)"/gm)) {
      if (!m[1].startsWith("std/")) includedCompanions.add(path.resolve(path.dirname(f), m[1]));
    }
  }
  const progs = [
    // a module with parameters or a companion module is only compiled through its host/instance
    ...corpusFiles
      .filter((f) => !includedCompanions.has(path.resolve(f)))
      .map((f) => ({ name: path.relative(repo, f), src: readFileSync(f, "utf8"), file: f as string | undefined }))
      .filter((p) => !/^(param|export) /m.test(p.src)),
    ...MEANING.map(([src], i) => ({ name: `meaning ${i}: ${src.split("\n").join(" / ").slice(0, 400)}`, src: src + "\n", file: undefined })),
    ...MUTATIONS.map((m, i) => ({ name: `mutation ${i}: ${m.split("\n").join(" / ")}`, src: BASE + m + "\n", file: undefined })),
    ...(existsSync(path.join(repo, "theories", "Partition.v")) ? PARTITIONS : []).map((m, i) => ({
      name: `partition ${i}: ${m.split("\n").join(" / ")}`, src: PBASE + m + "\n", file: undefined,
    })),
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
    const mine = firstError(p.src, p.file);
    if (r.kind === "unavailable") return ok(false, `${p.name}: compiler unavailable: ${r.message}`);
    if (r.kind === "ok") return ok(!mine, `${p.name}: compiler accepts, built-in says ${JSON.stringify(mine)}`);
    // Columns: the compiler counts bytes.
    const col = offsetOf(p.src, r.line, r.col) - offsetOf(p.src, r.line, 1) + 1;
    // Only the compiler proves properties and reads the client program a server serves.
    const compilerOnly = ["cannot prove", "this initial fact breaks", "the initial facts break", "no client program", "the server and its client"];
    if (!mine && (r.other || compilerOnly.some((m) => r.message.startsWith(m)))) {
      proofOnly++;
      return ok(true, "");
    }
    // The compiler places a lexer error inside a template's {...} relative to the {...}
    // (line 1); the built-in checker places it in the file. Only the message must agree.
    const lexInTemplate = p.name.startsWith("mutation") && p.src.includes("page {") && r.line === 1 && !!mine;
    // a missing module: the compiler adds where it looked, a path inside its container
    const sameMessage = !!mine && (mine.message === r.message || (mine.message.startsWith("no module ") && r.message.startsWith(mine.message + " (looked for ")));
    ok(
      mine && (lexInTemplate || (mine.line === r.line && mine.col === col)) && sameMessage,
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

/** A hover's text, or "" when there is none. */
const hoverText = (h: Hover | null): string => (h?.contents as { value: string } | undefined)?.value ?? "";

function features(): void {
  const kernel = "input p(n:int)\noutput q(n:int)\nfn f(n:int) = stack a[4] { for i in 4 { a[i] = n + i. } if n < 0 return 0. return a[n]. }.\nq(f(n)) :- p(n).";
  const ka = analyze(kernel);
  ok(!firstError("input p(n:int)\noutput q(n:int) { always stack a[1] { a[0] = n. return a[0] == n. }. }\nq(n) :- p(n)."),
    "a relation property accepts a scratch block with statement terminators");
  ok(ka.check.errors.length === 0, "scratch functions type-check");
  const uses = ka.occurrences.filter((o) => o.name === "a" && o.kind === "var");
  ok(uses.length === 3 && uses.every((u) => u.target === uses[0].target), "scratch reads and writes resolve to their declaration");
  ok(!!firstError(kernel.replace("n + i", "true")), "scratch cells require integers");
  ok(!!firstError(kernel.replace("a[n].", "a[i].")), "the counter is scoped to the loop");
  ok(!!firstError(kernel.replace("in 4", "in n")), "the scratch loop needs a static bound");
  const lookup = "input p(n: int)\noutput q(n: int)\nq(bounded_iter(3, 0, i, u8_at([8, 128, 255], i) == n, i + 1)) :- p(n).";
  const search = analyze(lookup);
  ok(search.check.errors.length === 0, "bounded table search type-checks");
  const indices = search.occurrences.filter((o) => o.kind === "var" && o.name === "i");
  ok(indices.length === 3 && indices.filter((o) => o.isDef).length === 1, "the accumulator binds both the guard and the advance");
  ok(!!firstError(lookup.replace("128", "256")), "reject a table entry larger than one byte");
  ok(!!firstError(lookup.replace("i + 1", "true")), "reject an advance of the wrong type");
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
  ok(F.completion(tdoc, analyze(tsrc), tsrc.length).map((i) => i.label).join() === "int,str,bool,unit,list,option,result,html", "type completion");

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

  // share ... to viewer by column; eventually; ports, externs, widgets, to net
  const lsrc = [
    "input tick(rid: int)",
    "input time(rid: int, ms: int)",
    "input clock(rid: int)",
    "from client go(l: str).",
    "state player(l: str, p: int)",
    "state viewer(conn: int, l: str)",
    "state waiting(id: int, since: int)",
    "view done(id: int)",
    "share player to viewer by l.",
    "extern media = \"node media.js\".",
    "output ask(id: int) to media",
    "input counted(rid: int, id: int, n: int) from media",
    "always counted(r, id, n) => n >= 0.",
    "widget \"pad.js\".",
    "to net llm(prompt: str, model = \"m\") post \"https://x\" header \"A\" = \"B \" ++ secret KEY prompt from go.l when go.",
    "done(id) :- waiting(id, _), clock(_).",
    "next waiting(id, s) :- waiting(id, s), not done(id).",
    "eventually waiting(id, s), s >= 0 => done(id) || waiting(id, _) by s + 1000 on clock.",
    "",
  ].join("\n");
  const la = analyze(lsrc);
  ok(la.syntaxErrors.length === 0 && la.check.errors.length === 0, `new declarations check: ${JSON.stringify([...la.syntaxErrors, ...la.check.errors])}`);
  ok(la.check.rels.get("llm_reply")?.cols.map((c) => c.name.name).join() === "rid,prompt,status,body", "to net declares NAME_reply");
  ok(la.occurrences.some((o) => o.name === "viewer" && o.kind === "rel" && !o.isDef), "share's viewer resolves");
  ok(la.occurrences.some((o) => o.name === "s" && o.kind === "var" && !o.isDef), "eventually's variables resolve");
  ok(firstError(lsrc.replace("by l.", "by q."))?.message === "player has no column q", "share to: unknown column");
  ok(firstError(lsrc.replace("state viewer(conn: int, l: str)", "state viewer(conn: int, l: int)"))?.message.startsWith("the viewer viewer must have the columns (conn: int, l: str)"), "share to: viewer columns");
  ok(firstError(lsrc.replace("by s + 1000", "by \"soon\""))?.message === "the deadline is a time in ms (an int), not a str", "eventually: deadline type");
  ok(firstError(lsrc.replace("eventually waiting(id, s)", "eventually done(id)").replace(", s >= 0", "").replace("by s + 1000", "by 1000"))?.message === "eventually starts from a fact of the state; done is not state", "eventually: source is state");
  ok(firstError(lsrc.replace("input tick(rid: int)\n", ""))?.message === "eventually needs the platform's tick: declare input tick(rid: int)", "eventually: needs tick");
  // use: the modules' declarations are known
  const usrc = "use \"std/text.ol\".\nview v(s: str)\nv(plural(2, \"x\")) :- 1 == 1.\n";
  const ua = analyze(usrc, path.join(repo, "examples", "u.ol"));
  ok(ua.syntaxErrors.length === 0 && ua.check.errors.length === 0, `use std modules: ${JSON.stringify(ua.check.errors)}`);
  ok(analyze("use \"nope.ol\".\n", path.join(repo, "examples", "u.ol")).check.errors[0]?.message === "no module nope.ol", "a missing module");

  // Aggregates: count(), sum(e), min(e), max(e) as the last head argument give an int.
  const fix = (f: string) => path.join(__dirname, "../../test/fixtures", f);
  const asrc = readFileSync(fix("aggregates.ol"), "utf8");
  const aa = analyze(asrc, fix("aggregates.ol"));
  ok(aa.syntaxErrors.length === 0 && aa.check.errors.length === 0, `aggregates check: ${JSON.stringify([...aa.syntaxErrors, ...aa.check.errors])}`);
  ok(aa.occurrences.some((o) => o.name === "count" && o.kind === "builtin"), "count() is the builtin aggregate");
  const adoc = TextDocument.create("file:///a.ol", "outcome-lang", 1, asrc);
  const sumHover = (F.hover(adoc, aa, at(asrc, "sum(p)", 0, 1))?.contents as { value: string }).value;
  ok(sumHover.includes("sum(e)"), `hover on sum: ${sumHover}`);
  ok(firstError(asrc.replace("view open(n: int)", "view open(n: str)"))?.message === "count(...) gives an int, but column n of open is a str", "count gives an int");
  ok(firstError(asrc.replace("spent(i, sum(p))", "spent(i, sum(i))"))?.message === "sum(...) adds up or compares ints, but this is a str", "sum adds up ints");
  ok(firstError(asrc.replace("open(count())", "open(1, count())"))?.message === "open has 1 columns but the head gives 2", "an aggregate's head arity");
  ok(firstError("view v(n: int)\nview w(n: int)\nv(count()) :- w(_).\nw(n) :- v(n).\n")?.message.includes("depends on itself through aggregation"), "aggregates stratify");
  ok(!firstError("fn max(a: int, b: int) = if a > b then a else b.\nview v(n: int)\nv(max(1, 2)) :- 1 == 1.\n"), "a function called max is not the aggregate");

  // to net ... reply json(...): the reply's fields come in as NAME_data
  ok(aa.check.rels.get("answer_data")?.cols.map((c) => `${c.name.name}: ${c.ty.t}`).join(", ") === "rid: int, id: int, question: str, answer: str, tokens: int",
    `NAME_data: ${aa.check.rels.get("answer_data")?.cols.map((c) => c.name.name)}`);
  ok(aa.occurrences.some((o) => o.name === "answer_data" && o.kind === "rel" && o.target === "rel:answer_data"), "NAME_data resolves");
  ok(firstError(asrc.replace("reply json(answer: str, tokens: int)", "reply json(answer: str, id: int)"))?.message === "the reply's field id has the name of a column of answer_data (rid, or a request field)", "reply fields: names");
  ok(firstError(asrc.replace("reply json(answer: str, tokens: int)", "reply json(answer: list<str>)"))?.message.startsWith("answer is a list: say which array"), "reply lists require an array path");
  ok(firstError(asrc.replace("reply json(answer: str, tokens: int).", "reply json(answer: str) reply json(x: int)."))?.message === "answer has one reply clause", "one reply clause");
  ok(firstError(asrc.replace("answer_data(_, id, _, a, n)", "answer_data(_, id, _, a)"))?.message.startsWith("answer_data has 5 columns"), "NAME_data's columns");

  // to net ... reply stream sse|lines [json(...)]: the reply comes in piece by piece, as
  // NAME_chunk and NAME_event (no NAME_data), and the output NAME_stop closes it
  const ssrc = [
    "input go(rid: int, q: str)",
    "to net tell(id: int, q: str) post \"https://x\" q from go.q when go",
    "  reply stream sse json(delta: str from choices[0].delta.content)",
    "  stop when tell_event, tell_event.delta.",
    "state kept(id: int, t: str)",
    "tell(rid, rid, q) :- go(rid, q).",
    "next kept(id, d) :- tell_event(_, id, _, _, d).",
    "tell_stop(rid, id, q) :- tell_event(rid, id, q, seq, _), seq > 10.",
    "next kept(id, b) :- tell_chunk(_, id, _, _, _, b), tell_reply(_, id, _, _, _).",
    "",
  ].join("\n");
  const sa = analyze(ssrc);
  ok(!firstError(ssrc), `a streamed reply checks: ${firstError(ssrc)?.message}`);
  const scols = (r: string) => sa.check.rels.get(r)?.cols.map((c) => c.name.name).join();
  ok(scols("tell_chunk") === "rid,id,q,seq,status,body", `NAME_chunk: ${scols("tell_chunk")}`);
  ok(scols("tell_event") === "rid,id,q,seq,delta", `NAME_event: ${scols("tell_event")}`);
  ok(scols("tell_stop") === "rid,id,q" && sa.check.rels.get("tell_stop")?.role === "output", `NAME_stop: ${scols("tell_stop")}`);
  ok(scols("tell_reply") === "rid,id,q,status,body" && !sa.check.rels.has("tell_data"), "a streamed reply has NAME_reply and no NAME_data");
  ok(!firstError(ssrc.replace("reply stream sse json(delta: str from choices[0].delta.content)", "reply stream lines").replace("next kept(id, d) :- tell_event(_, id, _, _, d).\n", "").replace("tell_event(rid, id, q, seq, _)", "tell_chunk(rid, id, q, seq, _, _)").replace("tell_event, tell_event.delta", "tell_chunk")),
    "a stream of lines, without JSON");
  ok(firstError(ssrc.replace("reply stream sse", "reply stream bytes"))?.message.startsWith("expected how the stream is cut into pieces, sse (server-sent events) or lines"), "a stream's pieces: sse or lines");
  ok(firstError(ssrc.replace("  reply stream sse json(delta: str from choices[0].delta.content)\n", ""))?.message === "tell has a stop when clause, but its reply is not a stream (reply stream sse, or reply stream lines)", "stop when needs a stream");
  ok(firstError(ssrc.replace("tell(id: int, q: str)", "tell(seq: int, q: str)"))?.message === "a streamed request's fields cannot be called seq (each piece of its reply has that)", "a streamed request has no field seq");
  ok(firstError(ssrc.replace("json(delta: str from choices[0].delta.content)", "json(seq: str)"))?.message === "the reply's field seq has the name of a column of tell_event (rid, seq, or a request field)", "a stream's reply fields: names");
  ok(firstError(ssrc.replace("stop when tell_event, tell_event.delta.", "stop when tell_event stop when tell_event."))?.message === "tell has one stop when clause", "one stop when clause");

  // Module instances: use FILE as NAME with ..., qualified names, param, export
  const isrc = readFileSync(fix("instances.ol"), "utf8");
  const ia = analyze(isrc, fix("instances.ol"));
  ok(ia.syntaxErrors.length === 0 && ia.check.errors.length === 0, `instances check: ${JSON.stringify([...ia.syntaxErrors, ...ia.check.errors])}`);
  ok(ia.check.rels.get("per_name.allowed")?.cols.length === 2 && ia.check.rels.has("overall.refused"), "an instance's exports are relations of the program");
  ok(ia.occurrences.some((o) => o.name === "per_name.allowed" && o.kind === "rel" && o.target === "rel:per_name.allowed"), "a qualified name resolves");
  const ierr = (from: string, to: string) => firstError(isrc.replace(from, to), fix("instances.ol"))?.message;
  ok(ierr("per_name.used(k, n)", "per_name.hit(_, k, n)") === "per_name.hit is private to its module (it exports only what it lists in export ...)", "private names of an instance");
  ok(ierr("per_name.allowed(rid, n)", "per_name.allowed(rid)") === "per_name.allowed has 2 columns but 1 argument was given", "an instance's relation has its columns");
  ok(ierr("limit = 3,", "limit = 3, lmit = 4,") === "module per_name has no parameter lmit (its parameters: attempt, limit, window)", "unknown parameter");
  ok(ierr(" with attempt = by_all", "") === "overall needs attempt = RELATION (a relation of the program with the columns of param attempt)", "missing relation parameter");
  ok(ierr("view by_all(rid: int, key: str)", "view by_all(rid: int, key: int)")?.startsWith("the module's parameter by_all must have the columns (rid: int, key: str)"), "a parameter's columns");
  ok(ierr("as overall", "as per_name") === "there is already an instance called per_name", "instances have one name each");
  ok(firstError("use \"std/ratelimit.ol\".\n", fix("instances.ol"))?.message.startsWith("std/ratelimit.ol has parameters: use it as an instance"), "a module with parameters is used as an instance");
  // without the module (an unsaved file): qualified names are not reported
  ok(!firstError(isrc), "instances whose module cannot be read are not checked");
  // the module itself, on its own: its parameters are what it reads
  const rl = analyze(readFileSync(path.join(repo, "std", "ratelimit.ol"), "utf8"), path.join(repo, "std", "ratelimit.ol"));
  ok(rl.check.errors.length === 0 && rl.occurrences.some((o) => o.name === "limit" && o.kind === "fn" && o.target === "fn:limit" && !o.isDef), `a module on its own: ${JSON.stringify(rl.check.errors)}`);
  ok(firstError("param n: int = \"x\".\n")?.message === "expected int here but this has type str", "a parameter's default has its type");
  ok(firstError("export nope.\n")?.message === "this module exports nope, which it does not declare (a state, a view or a function)", "exports are declared");

  // Records, enums, options, html, and change / delete / add / keep
  const rsrc = [
    "input request(rid: int, method: str, path: str)",
    "input form(rid: int, key: str, value: str)",
    "output response(rid: int, status: int, ctype: str, body: html)",
    "enum mode = Open | Closed.",
    "state item(id: int, m: mode, p: (n: int, label: str))",
    "key item(id).",
    "view parsed(rid: int, n: int)",
    "parsed(rid, n) :- form(rid, \"n\", s), some(n) = int(s).",
    "fn label(o: option<int>) = match o with none => \"none\" | some(x) => show(x).",
    "fn rec(n: int) = (n: n, label: label(some(n))).",
    "add item(rid, Open, rec(n)) :- parsed(rid, n).",
    "update item(id, Closed, p) :- request(rid, \"POST\", \"/close\"), item(id, Open, p), parsed(rid, id).",
    "delete item(id, _, _) :- request(rid, \"POST\", \"/delete\"), parsed(rid, id).",
    "keep item.",
    "response(rid, 200, \"text/html\", \"<p>\" ++ text(p.label) ++ \"</p>\") :- request(rid, \"GET\", \"/\"), item(_, _, p), p.n > -1.",
    "response(rid, 404, \"text/html\", if true then \"<p>no</p>\" else raw(\"<b>\")) :- request(rid, \"GET\", \"/x\").",
    "",
  ].join("\n");
  const ra = analyze(rsrc);
  ok(ra.syntaxErrors.length === 0 && ra.check.errors.length === 0, `records, enums, options, html, updates: ${JSON.stringify([...ra.syntaxErrors, ...ra.check.errors])}`);
  ok(firstError(rsrc.replace("item(id, Open, p)", "item(id, Opn, p)"))?.message.startsWith("Opn is not a case of any enum"), "a mistyped enum case");
  ok(firstError(rsrc.replace("text(p.label)", "p.label"))?.message === "column body of response is a html, but this is a str: write text(...) to put it in as text (escaped), or raw(...) to say it is HTML you trust", "html: text from elsewhere is escaped");
  ok(firstError(rsrc.replace("text(p.label)", "text(p.label) ++ p.label"))?.message.startsWith("this is a str, joined to html"), "html: text joined to html is escaped");
  ok(firstError(rsrc.replace("p.n > -1", "p.m > -1"))?.message === "(n: int, label: str) has no field m (its fields: n, label)", "records: fields");
  ok(firstError(rsrc.replace("key item(id).\n", ""))?.message === "update, upsert, delete, add and keep need a key of item: declare one (key item(...).)", "updates need a key");
  ok(firstError(rsrc.replace("some(n) = int(s)", "some(n) = s"))?.message === "some(x) = e needs an option, but this is a str", "some(x) = e needs an option");
  ok(firstError(rsrc.replace("enum mode = Open | Closed.", "enum mode = Open | closed."))?.message.startsWith("the cases of an enum start with a capital letter"), "enum cases are capitalized");

  // Page templates: their names resolve, and the page's relations are declared.
  const psrc = [
    "state todo(id: int, title: str, done: bool)",
    "checked key todo(id).",
    "page {",
    "  <ul>",
    "    {for todo(i, t, d)}",
    "      <li #row[i] class={if d then \"done\" else \"open\"}>{t}</li>",
    "    {/for}",
    "  </ul>",
    "}",
    "next todo(i, t, true) :- click(_, \"row\", i), todo(i, t, _).",
    "",
  ].join("\n");
  const pdoc = TextDocument.create("file:///p.ol", "outcome-lang", 1, psrc);
  const pa = analyze(psrc);
  ok(pa.syntaxErrors.length === 0 && pa.check.errors.length === 0, `page checks: ${JSON.stringify([...pa.syntaxErrors, ...pa.check.errors])}`);
  const tUse = at(psrc, "{t}", 0, 1);
  const tDef = F.definition(pdoc, pa, tUse);
  ok(tDef?.range.start.line === 4 && tDef.range.start.character === psrc.split("\n")[4].indexOf("t,"), "a template's {t} goes to the {for ...} that binds it");
  const th = (F.hover(pdoc, pa, tUse)?.contents as { value: string }).value;
  ok(th.includes("t: str"), `hover on a template variable: ${th}`);
  ok(F.references(pdoc, pa, at(psrc, "state todo", 0, 7), true).length === 5, "references reach into the template");
  ok(pa.occurrences.filter((o) => o.start === at(psrc, "todo(i, t, d)")).length === 1, "a template's {for} is one occurrence");
  const clickHover = (F.hover(pdoc, pa, at(psrc, "click(", 0, 1))?.contents as { value: string }).value;
  ok(clickHover.includes("input click(rid: int, kind: str, key: int)") && clickHover.includes("page block"), `page relation hover: ${clickHover}`);
  ok(F.definition(pdoc, pa, at(psrc, "click(", 0, 1))?.range.start.line === 2, "a page relation's definition is the page keyword");
  const psym = F.symbols(pdoc, pa).find((x) => x.name === "page");
  ok(psym?.children?.map((c) => c.name).join() === "#row", `page symbol lists its named elements: ${JSON.stringify(psym?.children)}`);
  const perr = analyze(psrc.replace("{t}", "{tt}"));
  ok(perr.check.errors[0]?.message.includes("tt") && perr.check.errors.length === 1, `an error in a template is reported once: ${JSON.stringify(perr.check.errors)}`);
  const pbad = analyze(psrc.replace("</ul>", "</ol>") + "view later(x: int)\n");
  ok(pbad.syntaxErrors.length === 1 && pbad.decls.some((d) => d.d === "rel" && d.name.name === "later"), "a template error does not hide what follows the page");

  // Routes, newtypes, refinements, enums with values, results, with, x in e, limit, own
  const rtsrc = readFileSync(fix("routes.ol"), "utf8");
  const rta = analyze(rtsrc, fix("routes.ol"));
  const rtdoc = TextDocument.create("file:///routes.ol", "outcome-lang", 1, rtsrc);
  ok(rta.syntaxErrors.length === 0 && rta.check.errors.length === 0, `routes fixture checks: ${JSON.stringify([...rta.syntaxErrors, ...rta.check.errors])}`);
  ok(rta.check.rels.get("home")?.cols.map((c) => c.name.name).join() === "rid", "a named route's view");
  ok(rta.check.rels.get("route_post_notes_id_pin")?.cols.map((c) => `${c.name.name}: ${showTyShort(c.ty)}`).join(", ") === "rid: int, id: NoteId", `a route block's view is named after its route: ${[...rta.check.rels.keys()].filter((k) => k.startsWith("route")).join(" ")}`);
  ok(rta.check.rels.has("route_post_notes_id_tag_t#bad") && rta.check.rels.has("unrouted") && rta.check.rels.has("note#next") && rta.check.rels.has("note#updated"), "the views the compiler makes are known");
  const idUse = at(rtsrc, "update note(id, t, !p)", 0, 12);
  const idDef = F.definition(rtdoc, rta, idUse);
  ok(!!idDef && rtdoc.offsetAt(idDef.range.start) === at(rtsrc, "{id: NoteId}/pin", 0, 1), `a route's value resolves to its path: ${JSON.stringify(idDef)}`);
  const titleHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "add note(NoteId(rid), title", 0, 22)));
  ok(titleHover.includes("title: Title"), `a form field's type in a route's rule: ${titleHover}`);
  const nomHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "NoteId(rid)", 0, 1)));
  ok(nomHover.includes("newtype NoteId = int"), `hover on a newtype: ${nomHover}`);
  const refHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "form(title: Title)", 0, 13)));
  ok(refHover.includes("refine Title = str where"), `hover on a refinement: ${refHover}`);
  const homeHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "home(rid), (k, s)", 0, 1)));
  ok(homeHover.includes("view home(rid: int)") && homeHover.includes("GET / requests"), `hover on a route's view: ${homeHover}`);
  const noteHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "state note(", 0, 7)));
  ok(noteHover.includes("limit note 1000.") && noteHover.includes("prefer delete note.") && noteHover.includes("own tag(note) by note(id)."), `a relation's hover lists limit, prefer and own: ${noteHover}`);
  const kHover = hoverText(F.hover(rtdoc, rta, at(rtsrc, "piece(rid, k, s)", 0, 11)));
  ok(kHover.includes("k: int"), `(k, s) in enumerate(...) binds k as an int: ${kHover}`);
  ok(F.references(rtdoc, rta, at(rtsrc, "newtype NoteId", 0, 8), true).length === 5, `references of a newtype: ${F.references(rtdoc, rta, at(rtsrc, "newtype NoteId", 0, 8), true).length}`);
  const rsyms = F.symbols(rtdoc, rta);
  ok(rsyms.some((x) => x.name === "POST /notes/{id: NoteId}/pin" && x.children?.some((c) => c.name === "id")), `routes in the outline: ${rsyms.map((x) => x.name).join(" | ")}`);
  ok(rsyms.some((x) => x.name === "shape" && x.children?.some((c) => c.name === "Rect" && c.detail === "(w: int, h: int)")), "an enum's cases with their values in the outline");
  const rterr = (from: string, to: string) => firstError(rtsrc.replace(from, to), fix("routes.ol"))?.message;
  ok(rterr("bad: response(rid, 400, \"text/plain\", \"bad id\").\n}\n\nroute POST \"/notes/{id: NoteId}/delete\"", "bad: response(rid, 400, \"text/plain\", show(id)).\n}\n\nroute POST \"/notes/{id: NoteId}/delete\"") === "id did not decode in a bad request: only rid is known here (use raw_id for its raw text, or name another value differently)", "a bad request's rule cannot name a value that did not decode");
  ok(!rterr("bad: response(rid, 400, \"text/plain\", \"bad id\").\n}\n\nroute POST \"/notes/{id: NoteId}/delete\"", "bad: response(rid, 400, \"text/plain\", \"bad: \" ++ raw_id).\n}\n\nroute POST \"/notes/{id: NoteId}/delete\""), "a bad request's rule can read raw_<param>");
  ok(!firstError('fn count_len<T>(xs: list<T>) = foldl xs from 0 with (x, n) => n + 1.\ninput ev(rid: int, s: str)\noutput out(rid: int, n: int)\nout(rid, count_len([s]) + count_len([1, 2])) :- ev(rid, s).\n'), "generic fn<T> and foldl check cleanly");
  ok(!firstError('refine NonEmpty = str where len(value) > 0.\nstate s(x: option<NonEmpty>, ys: list<NonEmpty>)\n'), "refinements inside option<T> and list<T> check cleanly");
  ok(!firstError('input ev(rid: int, a: int, b: int)\noutput out(rid: int, n: int)\nout(rid, match checked_add(a, b) with none => 0 | some(v) => v) :- ev(rid, a, b).\n'), "checked_add checks cleanly");
  ok(!firstError('input ev(rid: int)\noutput out(rid: int)\nout(rid) :- ev(rid).\ntest "basic" { tick ev(1) => output out(1). }\n'), "test block parses and checks cleanly");
  ok(rterr("Circle(r) => 3 * r * r | ", "") === "this match on enum shape misses Circle: match every case (or say what the rest do with _ => ...)", "matches are exhaustive");
  ok(rterr("p with (x: p.x + 1)", "p with (z: 1)") === "(x: int, y: int) has no field z (its fields: x, y)", "with names the record's fields");
  ok(rterr("limit 1000.", "limit \"many\".") === 'a limit is a nonnegative machine-sized number of facts, not "many"', "a limit is a number");
  ok(rterr("own (note) by note(id).", "own (tag) by note(id).") === "own tag(tag) by note(id): tag is a str but note.id is a NoteId", "own matches the columns' types");
  ok(rterr("add note(NoteId(rid), title, false).", "add note(rid, title, false).") === "column id of note is a NoteId, but this is a int: write NoteId(x) to make a NoteId from a int", "a newtype is not its base type");
  ok(rterr("(k, s) in enumerate(split(\"a,b,c\", \",\"))", "(k, s) in split(\"a,b,c\", \",\")") === "k, s has 2 parts, but the elements are str", "(k, x) in e takes the parts of each element");
  const rtcomp = F.completion(rtdoc, rta, at(rtsrc, "\n// One fact per piece", 0, 1)).map((i) => i.label);
  ok(rtcomp.includes("route") && rtcomp.includes("newtype") && rtcomp.includes("update") && rtcomp.includes("own"), `declaration snippets: ${rtcomp.slice(0, 20).join(" ")}`);
  // a comma between the targets of answers still works, with a warning
  const wa = analyze(BASE + "answers request(rid) by response(rid), item(id).\n");
  ok(wa.check.errors.length === 0 && wa.warnings.length === 1 && wa.warnings[0].message.startsWith("write the targets of answers with ||"), `the comma form of answers warns: ${JSON.stringify(wa.warnings)}`);

  // Unicode: columns count UTF-16 units, the compiler's count bytes.
  const u = 'view v(s: str)\nv("✓✓") :- v(x), x == 1.\n';
  const ue = firstError(u)!;
  ok(ue.col === 20 && offsetOf(u, 2, 24) === u.indexOf("=="), `utf-16 vs byte columns: ${JSON.stringify(ue)}`);
}

// ---------- columns by name, {with}, parts (runtime/test/named_checks.ml, part_checks.ml) ----------

/** The errors of [src] (as a file at [file]): syntax first, as firstError has them. */
const errorsOf = (src: string, file?: string): string[] => {
  const a = analyze(src, file);
  return [...a.syntaxErrors, ...a.check.errors].map((e) => e.message);
};

function namedColumns(): void {
  const decls = [
    "input ev(rid: int, k: int, t: str)",
    "input clock(ms: int)",
    "input request(rid: int, method: str, path: str)",
    "input segment(rid: int, pos: int, seg: str)",
    "output response(rid: int, status: int, ctype: str, body: str)",
    "key response(rid).",
    "state automation(id: int, name: str, trigger: str, prio: str, on: bool)",
    "key automation(id).",
    "keep automation.",
    "view new_tab(i: int, title: str, url: str, pinned: bool)",
    "view auto_go(a: int)",
    "state pending(i: int, prio: str, ms: int)",
    "key pending(i, prio).",
    "keep pending.",
    "output o(rid: int, n: int)",
    "route GET \"/a/{id: int}\" => show_a.",
    "response(rid, 404, \"text/plain\", \"\") :- unrouted(rid).",
    "response(rid, 400, \"text/plain\", \"\") :- show_a#bad(rid).",
    "response(rid, 404, \"text/plain\", \"\") :- show_a(rid, id), not automation(id, _, _, _, _).",
    "",
  ].join("\n");
  const positional = decls + [
    "init automation(1, \"a\", \"t\", \"hi\", true).",
    "new_tab(k, \"x\", \"u\", false) :- ev(_, k, _).",
    "auto_go(a) :- automation(a, _, _, _, _), ev(_, _, \"go\").",
    "add pending(i, pr, ms) :- new_tab(i, _, _, _), auto_go(a), automation(a, _, _, pr, _), clock(ms), pr != \"\".",
    "o(rid, count()) :- ev(rid, _, _), not automation(_, _, _, _, false).",
    "response(rid, 200, \"text/plain\", n) :- show_a(rid, id), automation(id, n, _, _, _).",
    "always automation(_, _, _, p, _) => p != \"x\".",
    "",
  ].join("\n");
  const named = decls + [
    "init automation(id: 1, name: \"a\", trigger: \"t\", prio: \"hi\", on: true).",
    "new_tab(i: k, url: \"u\", title: \"x\", pinned: false) :- ev(_, k, _).",
    "auto_go(a) :- automation(a, ..), ev(t: \"go\", ..).",
    "add pending(i, pr, ms) :- new_tab(i, ..), auto_go(a), automation(id: a, prio: pr, ..), clock(ms), pr != \"\".",
    "o(rid, n: count()) :- ev(rid, ..), not automation(on: false, ..).",
    "response(rid, status: 200, ctype: \"text/plain\", body: n) :- show_a(id: id, rid: rid), automation(id, name: n, ..).",
    "always automation(prio: p, ..) => p != \"x\".",
    "",
  ].join("\n");
  ok(errorsOf(positional).length === 0, `named columns: the positional program checks: ${errorsOf(positional)}`);
  ok(errorsOf(named).length === 0, `named columns: the named program checks: ${errorsOf(named)}`);
  // each argument goes to its column: a value of the wrong type is reported as the column's
  ok(errorsOf(named.replace("prio: pr, ..)", "prio: 3, ..)"))[0]?.startsWith("expected str here but this has type int"),
    `named columns: a named argument is checked against its column: ${errorsOf(named.replace("prio: pr, ..)", "prio: 3, ..)"))[0]}`);
  ok(errorsOf(named.replace("pr != \"\"", "pr > 1"))[0]?.includes("str"), "named columns: a variable bound by name has its column's type");
  // a delete names only the key, and an on block's fact may name its columns; upsert in an on block
  const base = "input ev(rid: int, k: int, t: str)\nstate s(k: int, t: str, n: int)\nchecked key s(k).\nkeep s.\nprefer delete s.\noutput o(rid: int, k: int)\n";
  const nd = base + "upsert s(n: 0, k: k, t: t) :- ev(_, k, t).\ndelete s(k: k, ..) :- ev(k: k, t: \"x\", ..).\non ev(rid, k: k, ..) {\n  o(rid, k).\n  upsert s(k, \"on\", 1).\n}\n";
  ok(errorsOf(nd).length === 0, `named columns: delete with .., on blocks: ${errorsOf(nd)}`);
  const rejects = (what: string, extra: string, needle: string) => {
    const e = errorsOf(decls + extra)[0] ?? "";
    ok(e.includes(needle), `named columns: ${what}: ${e}`);
  };
  rejects("an unknown column", "auto_go(a) :- automation(id: a, prioo: \"x\", ..).\n", "did you mean prio?");
  rejects("a column given twice", "auto_go(a) :- automation(a, id: a, ..).\n", "given twice (it is column 1");
  rejects("a missing column", "auto_go(a) :- automation(id: a, prio: \"x\").\n", "missing the columns name, trigger, on (end with ..");
  rejects(".. in a head", "new_tab(i: k, ..) :- ev(_, k, _).\n", "needs every column");
  rejects("a missing column in a head", "new_tab(i: k, title: \"\") :- ev(_, k, _).\n", "missing the columns url, pinned");
  rejects("a positional argument after a named one", "auto_go(a) :- automation(id: a, _, ..).\n", "comes after a named one");
  rejects(".. before a named column", "auto_go(a) :- automation(.., id: a).\n", ".. comes last");
  rejects("a name for a function's argument", "fn f(x: int) = x + 1.\nauto_go(a) :- ev(_, k, _), a = f(x: k).\n", "f has no declared columns");
  rejects(".. in an expression", "auto_go(a) :- ev(_, a, _), a == (..).\n", "unexpected");
  rejects("a named aggregate in the wrong column", "o(n: rid, rid: count()) :- ev(rid, ..).\n", "aggregate of o makes its last column, n:");
  rejects("too many positional arguments", "auto_go(a) :- automation(a, \"\", \"\", \"\", true, false, ..).\n", "has 5 columns but is given 6");
  rejects("a named column in init", "init automation(id: 2, name: \"b\", ..).\n", "needs every column");
  // the editor: a named column is the column (hover, definition, references), and completion offers them
  const doc = TextDocument.create("file:///n.ol", "outcome-lang", 1, named);
  const a = analyze(named);
  const at0 = at(named, "prio: pr", 0, 1);
  ok(hoverText(F.hover(doc, a, at0)).includes("prio: str"), `hover on a named column: ${hoverText(F.hover(doc, a, at0))}`);
  const def = F.definition(doc, a, at0);
  ok(!!def && doc.offsetAt(def.range.start) === at(named, "prio: str"), "definition of a named column: its declaration");
  ok(F.references(doc, a, at(named, "prio: str"), true).length === 4, `references of a column reach its names: ${F.references(doc, a, at(named, "prio: str"), true).length}`);
  const sig = F.signatureHelp(a, at(named, "prio: pr", 0, 6));
  ok(sig?.activeParameter === 3, `signature help: a named argument is its column's: ${sig?.activeParameter}`);
  const csrc = named + "auto_go(a) :- automation(a, ";
  const cdoc = TextDocument.create("file:///c.ol", "outcome-lang", 1, csrc);
  const cl = F.completion(cdoc, analyze(csrc), csrc.length).map((i) => i.label);
  ok(cl.includes("name:") && cl.includes("..") && cl.includes("automation"), `completion offers the atom's columns by name: ${cl.slice(0, 8).join(" ")}`);
  ok(!F.inlayHints(doc, a, { start: { line: 0, character: 0 }, end: doc.positionAt(named.length) }, "all").some((h) => doc.offsetAt(h.position) === at(named, "prio: pr")),
    "no inlay hints in an atom with named columns");
}

/** Blocks and write statements as terminol writes them. */
function blocks(): void {
  const src = [
    "input request(rid: int, method: str, path: str)",
    "input segment(rid: int, pos: int, seg: str)",
    "input ev(rid: int, k: int, t: str)",
    "output response(rid: int, status: int, ctype: str, body: str) { key rid. }",
    "state win(id: int) {",
    "  key id.",
    "  keep.",
    "  init (1). init (2).",
    "}",
    "state todo(id: int, w: int, title: str, done: bool) {",
    "  key id.",
    "  keep.",
    "  prefer delete.",
    "  own (w) by win(id).",
    "  always len(title) >= 0.",
    "  init (1, 1, \"a\", false).",
    "}",
    "state note(id: int, text: str) {",
    "  key id.",
    "  keep.",
    "  own by todo(id).",
    "}",
    "view one(n: int) { key (). }",
    "one(1) :- ev(_, _, _).",
    "on ev(rid, k, t) {",
    "  add todo(k, 1, t, false).",
    "  upsert note(k, t).",
    "  update todo(id, w, t2, !d) :- todo(id: id, w: w, title: t2, done: d), id == k.",
    "}",
    "delete todo(id: k, ..) :- ev(k: k, t: \"x\", ..).",
    "delete note(k, _) :- ev(_, k, \"x\").",
    "route GET \"/todo/{id: int}\" {",
    "  response(rid, 200, \"text/plain\", t) :- todo(id, title: t, ..).",
    "  response(rid, 404, \"text/plain\", \"no\") :- not todo(id, ..).",
    "  bad: response(rid, 400, \"text/plain\", \"bad id\").",
    "}",
    "otherwise {",
    "  response(rid, 404, \"text/plain\", \"nothing here\").",
    "}",
    "",
  ].join("\n");
  ok(errorsOf(src).length === 0, `blocks, on, route, otherwise, add/update/upsert/delete: ${errorsOf(src)}`);
  const ks = analyze(src).check.rels;
  ok(ks.has("todo#updated") && ks.has("todo#deleted") && ks.has("win#next"), "the views update, delete and own make");
}

function pageWith(): void {
  const base = [
    "input ev(rid: int)",
    "state lst(id: int, name: str) { key id. }",
    "state current(id: int) { key (). }",
    "",
  ].join("\n");
  const w = base + "page {\n  <main #main>\n    {with current(c), lst(c, t)}<p #current class=\"cur\">{t}</p>{/with}\n  </main>\n}\n";
  ok(errorsOf(w).length === 0, `{with} keeps the key from above: ${errorsOf(w)}`);
  ok(errorsOf(w.replace("{with", "{for").replace("{/with}", "{/for}"))[0]?.startsWith("<p> is repeated by {for ...}: give it a key"), "{for} under the same element needs a key");
  ok(errorsOf(w.replace("{/with}", "{/for}"))[0] === "{/for} does not close anything here", `{with} is closed by {/with}: ${errorsOf(w.replace("{/with}", "{/for}"))[0]}`);
  const wa = analyze(w);
  ok(wa.occurrences.some((o) => o.name === "t" && o.kind === "var" && !o.isDef && o.target), "a {with}'s names are known inside it");
}

const PARTS_BASE = [
  "input ev(rid: int)",
  "state lst(id: int, name: str) { key id. }",
  "state item(id: int, list: int, t: str, k: int) { key id. }",
  "init lst(1, \"home\"). init lst(2, \"work\").",
  "init item(1, 1, \"milk\", 2). init item(2, 1, \"eggs\", 1). init item(3, 2, \"mail\", 3).",
  "state current(id: int) { key (). }",
  "init current(2).",
  "",
].join("\n");

function parts(): void {
  const withParts = PARTS_BASE + [
    "part item-row(i: int) {",
    "  {for item(i, _, t, k)}",
    "    <li #row[i] class={if k > 1 then \"many\" else \"one\"}>{t} ({show(k)})</li>",
    "  {/for}",
    "}",
    "part list-box(l: int) {",
    "  <section #box[l]>",
    "    {for lst(l, k)}<h2 #title[l]>{k}</h2>{/for}",
    "    <ul #rows[l]>",
    "      {for item(i, l, _, _)}<item-row i={i}/>{/for}",
    "    </ul>",
    "  </section>",
    "}",
    "page {",
    "  <main #main>",
    "    {for lst(k, t)}<list-box l={k}/>{/for}",
    "    {with current(c), lst(c, t)}<p #current class=\"cur\">{t}</p>{/with}",
    "  </main>",
    "}",
    "",
  ].join("\n");
  const byHand = PARTS_BASE + [
    "page {",
    "  <main #main>",
    "    {for lst(l, _)}",
    "      <section #box[l]>",
    "        {for lst(l, k)}<h2 #title[l]>{k}</h2>{/for}",
    "        <ul #rows[l]>",
    "          {for item(i, l, _, _)}",
    "            {for item(i, _, t, k)}",
    "              <li #row[i] class={if k > 1 then \"many\" else \"one\"}>{t} ({show(k)})</li>",
    "            {/for}",
    "          {/for}",
    "        </ul>",
    "      </section>",
    "    {/for}",
    "    {for current(c), lst(c, t)}<p #current[0] class=\"cur\">{t}</p>{/for}",
    "  </main>",
    "}",
    "",
  ].join("\n");
  const pa = analyze(withParts);
  const ha = analyze(byHand);
  ok(errorsOf(withParts).length === 0 && errorsOf(byHand).length === 0, `parts: the page with parts checks, as written out: ${errorsOf(withParts)} ${errorsOf(byHand)}`);
  // the same rules: each element, attribute and text, under the same parents
  const shape = (a: ReturnType<typeof analyze>) =>
    a.decls.flatMap((d) => (d.d === "page" ? d.rules : [])).map((r) => {
      const h = r.head;
      const s = (e: Expr) => (e.k === "str" ? e.s : e.k === "var" ? "x" : e.k);
      return `${h.name.name}(${h.args.map(s).join(",")})/${r.body.length}`;
    }).join(" ");
  ok(shape(pa).replace(/\/\d+/g, "") === shape(ha).replace(/\/\d+/g, ""),
    `parts: the rules of the page with parts are the page's written out:\n${shape(pa)}\n${shape(ha)}`);
  // a part's variables are its own: renamed apart for each use
  const kVars = pa.decls.flatMap((d) => (d.d === "page" ? d.rules : [])).flatMap((r) => r.body.flatMap((l) => (l.l === "bind" ? [l.x.name] : [])));
  ok(kVars.includes("l'1") && kVars.includes("i'2"), `parts: each use's names are its own: ${kVars.join(" ")}`);
  const rejected = (what: string, src: string, needle: string) => {
    const e = errorsOf(src)[0] ?? "";
    ok(e.includes(needle), `parts: ${what}: ${e}`);
  };
  rejected("an unknown part", PARTS_BASE + "page { <main #main><no-such/></main> }\n", "no part <no-such>: declare it with part no-such(...) { ... }");
  rejected("an unknown part among others", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><no-such/></main> }\n", "no part <no-such> (the parts: a-b)");
  rejected("a part that uses itself", PARTS_BASE + "part a-b(i: int) { <b-a i={i}/> }\npart b-a(i: int) { <a-b i={i}/> }\npage { <main #main><a-b i={1}/></main> }\n",
    "the part <a-b> uses itself (a-b -> b-a -> a-b): parts cannot recurse");
  rejected("a missing parameter", PARTS_BASE + "part a-b(i: int, j: int) { <p #x[i]>{show(j)}</p> }\npage { <main #main><a-b i={1}/></main> }\n", "<a-b> needs its parameter j");
  rejected("an unknown parameter", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i={1} z={2}/></main> }\n", "the part <a-b> has no parameter z (its parameters: i)");
  rejected("contents in a part's tag", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i={1}>text</a-b></main> }\n", "takes its parameters, not contents");
  rejected("a name on a part's tag", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b #y i={1}/></main> }\n", "<a-b> is a part: its elements have names (#...), the tag has none");
  rejected("a part named like an HTML tag", PARTS_BASE + "part box(i: int) { <p #x[i]>x</p> }\npage { <main #main></main> }\n", "a part's name has a - in it (like changes-tab), so it is never taken for an HTML tag: box");
  rejected("two parts with one name", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npart a-b(i: int) { <p #y[i]>y</p> }\npage { <main #main><a-b i={1}/></main> }\n", "there is already a part called a-b");
  rejected("a flag for a parameter", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i/></main> }\n", "the parameter i of <a-b> needs a value: i={...}");
  rejected("a parameter's type", PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i=\"one\"/></main> }\n", "");
  ok((errorsOf(PARTS_BASE + "part a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i=\"one\"/></main> }\n")[0] ?? "").includes("str"), "parts: a parameter has its type");
  rejected("an error inside a part", PARTS_BASE + "part a-b(i: int) { {for nope(i)}<p #x[i]>x</p>{/for} }\npage { <main #main><a-b i={1}/></main> }\n", "nope");
  // with a widget, a tag with a - that names no part is one of its custom elements
  ok(errorsOf(PARTS_BASE + "widget \"w.js\".\npart a-b(i: int) { <p #x[i]>x</p> }\npage { <main #main><a-b i={1}/><w-canvas #c data-n=\"1\"></w-canvas></main> }\n").length === 0,
    "parts: a widget's element beside a part");
  // an unused part is not checked (as in the compiler)
  ok(errorsOf(PARTS_BASE + "part a-b(i: int) { {for nope(i)}<p #x[i]>x</p>{/for} }\n").length === 0, "parts: a part no page uses is not written out");

  // the editor, in one file
  const doc = TextDocument.create("file:///p.ol", "outcome-lang", 1, withParts);
  const tagAt = at(withParts, "<item-row i", 0, 3);
  const def = F.definition(doc, pa, tagAt);
  ok(!!def && doc.offsetAt(def.range.start) === at(withParts, "item-row(i: int)"), "definition of a part's tag: its declaration");
  ok(hoverText(F.hover(doc, pa, tagAt)).includes("part item-row(i: int)"), `hover on a part's tag: ${hoverText(F.hover(doc, pa, tagAt))}`);
  const pdef = F.definition(doc, pa, at(withParts, "i={i}/>", 0, 0));
  ok(!!pdef && doc.offsetAt(pdef.range.start) === at(withParts, "item-row(i: int)", 0, 9), "definition of a part's parameter on its tag");
  ok(hoverText(F.hover(doc, pa, at(withParts, "i={i}/>"))).includes("i: int"), "hover on a part's parameter");
  const ldef = F.definition(doc, pa, at(withParts, "lst(l, k)", 0, 4));
  ok(!!ldef && doc.offsetAt(ldef.range.start) === at(withParts, "list-box(l: int)", 0, 9), "a parameter used in its part goes to the part's parameter");
  ok(F.references(doc, pa, at(withParts, "part list-box", 0, 6), true).length === 2, "references of a part: its declaration and its tags");
  ok(F.highlights(doc, pa, tagAt).length === 2, "highlights of a part");
  const syms = F.symbols(doc, pa);
  ok(syms.some((s) => s.name === "list-box" && s.detail === "part(l: int)" && s.children?.some((c) => c.name === "#box")), `parts in the outline: ${syms.map((s) => s.name).join(" ")}`);
  const toks = F.semanticTokens(doc, pa);
  ok(toks.length === pa.occurrences.length * 5 && pa.occurrences.some((o) => o.kind === "part" && !o.isDef), "a part's tag is a semantic token");
  ok(pa.occurrences.filter((o) => o.name === "t" && o.kind === "var").every((o) => !!o.target), "a part's names resolve inside it");
  // completion: after <, the parts; in a part's tag, its parameters
  const c1 = withParts.replace("<list-box l={k}/>", "<li");
  const c1a = analyze(c1);
  const c1d = TextDocument.create("file:///c1.ol", "outcome-lang", 1, c1);
  const items = F.completion(c1d, c1a, at(c1, "<li", 1, 3));
  ok(items.some((i) => i.label === "list-box") && items.some((i) => i.label === "item-row"), `completion after <: the parts: ${items.map((i) => i.label).join(" ")}`);
  const c2 = PARTS_BASE + "part a-b(i: int, j: int) { <p #x[i]>{show(j)}</p> }\npage { <main #main><a-b i={1} /></main> }\n";
  const c2d = TextDocument.create("file:///c2.ol", "outcome-lang", 1, c2);
  const c2i = F.completion(c2d, analyze(c2), at(c2, "i={1} ", 0, 6)).map((i) => i.label);
  ok(c2i.join() === "j", `completion in a part's tag: the parameters not given: ${c2i.join()}`);
  const ps = F.signatureHelp(analyze(c2), at(c2, "i={1} ", 0, 6));
  ok(ps?.signatures[0].label === "part a-b(i: int, j: int)", `signature help in a part's tag: ${ps?.signatures[0].label}`);
}

/** A part declared in a file the program uses, and a module opened on its own. */
function partsAcrossFiles(): void {
  const dir = mkdtempSync(path.join(tmpdir(), "ol-parts-"));
  try {
    const lib = [
      "// one row of the list",
      "part item-row(i: int) {",
      "  {for item(id: i, t: t, ..)}<li #row[i]>{t}</li>{/for}",
      "}",
      "view shown(i: int)",
      "shown(i) :- item(i, ..), lst(i, _).",
      "",
    ].join("\n");
    const main = PARTS_BASE + [
      "use \"lib.ol\".",
      "page {",
      "  <ul #main>",
      "    {for item(i, ..)}<item-row i={i}/>{/for}",
      "  </ul>",
      "}",
      "",
    ].join("\n");
    writeFileSync(path.join(dir, "lib.ol"), lib);
    writeFileSync(path.join(dir, "main.ol"), main);
    const mf = path.join(dir, "main.ol");
    const lf = path.join(dir, "lib.ol");
    const ma = analyze(main, mf);
    ok(errorsOf(main, mf).length === 0, `a part from a used module: ${errorsOf(main, mf)}`);
    const doc = TextDocument.create(pathToFileURL(mf).toString(), "outcome-lang", 1, main);
    const tagAt = at(main, "<item-row", 0, 2);
    const def = F.definition(doc, ma, tagAt);
    ok(def?.uri === pathToFileURL(lf).toString() && def.range.start.line === 1 && def.range.start.character === 5,
      `definition of a part in another file: ${JSON.stringify(def)}`);
    const h = hoverText(F.hover(doc, ma, tagAt));
    ok(h.includes("part item-row(i: int)") && h.includes("lib.ol"), `hover on a part from another file: ${h}`);
    const pdef = F.definition(doc, ma, at(main, "i={i}"));
    ok(pdef?.uri === pathToFileURL(lf).toString() && pdef.range.start.character === 14, `definition of a parameter in another file: ${JSON.stringify(pdef)}`);
    const refs = F.references(doc, ma, tagAt, true);
    ok(refs.length === 2 && refs.some((r) => r.uri === pathToFileURL(lf).toString()), `references of a part reach its declaration in another file: ${JSON.stringify(refs)}`);
    // a relation and its column declared in a used module
    const m2 = main + "view seen(i: int)\nseen(i) :- shown(i: i).\n";
    const m2a = analyze(m2, mf);
    const m2d = TextDocument.create(pathToFileURL(mf).toString(), "outcome-lang", 1, m2);
    const cdef = F.definition(m2d, m2a, at(m2, "shown(i: i)", 0, 7));
    ok(cdef?.uri === pathToFileURL(lf).toString() && cdef.range.start.line === 4, `definition of a named column of another file's relation: ${JSON.stringify(cdef)}`);
    const rdef = F.definition(m2d, m2a, at(m2, "shown(i: i)", 0, 1));
    ok(rdef?.uri === pathToFileURL(lf).toString(), "definition of another file's relation");
    // completion after < lists the parts of every file of the program
    const m3 = main.replace("<item-row i={i}/>", "<it");
    const m3d = TextDocument.create(pathToFileURL(mf).toString(), "outcome-lang", 1, m3);
    ok(F.completion(m3d, analyze(m3, mf), at(m3, "<it", 0, 3)).some((i) => i.label === "item-row"), "completion lists a part from another file");
    // an error inside the part is shown at the tag that uses it
    const bad = lib.replace("t: t, ..", "t: t, nope: 1, ..");
    writeFileSync(lf, bad);
    const be = analyze(main, mf).check.errors[0];
    ok(be?.message.startsWith("item has no column nope") && be.start === at(main, "item-row"), `an error in a part from another file is shown at its tag: ${JSON.stringify(be)}`);
    writeFileSync(lf, lib);
    // the module on its own: checked as part of the program that uses it
    const la = analyze(lib, lf);
    ok(la.syntaxErrors.length === 0 && la.check.errors.length === 0, `a module opened on its own knows its program's names: ${JSON.stringify(la.check.errors)}`);
    const ld = TextDocument.create(pathToFileURL(lf).toString(), "outcome-lang", 1, lib);
    ok(F.symbols(ld, la).some((s) => s.name === "item-row"), "a module's parts are in its outline");
    const lrefs = F.references(ld, la, at(lib, "item-row"), false);
    ok(lrefs.length === 1 && lrefs[0].uri === pathToFileURL(mf).toString(), `references of a part reach the program's tags: ${JSON.stringify(lrefs)}`);
    const lh = hoverText(F.hover(ld, la, at(lib, "item(id", 0, 1)));
    ok(lh.includes("state item("), `a module's hover on its program's relation: ${lh}`);
    ok(analyze(lib.replace("lst(i, _)", "lst(i)"), lf).check.errors[0]?.message === "lst has 2 columns but 1 argument was given", "a module's own errors are still reported");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

// ---------- a case with values as a pattern (runtime/test/case_checks.ml) ----------

function casePatterns(): void {
  const base = [
    "enum screen = Home | Project(id: int) | Pair(a: int, b: str).",
    "input ev(rid: int)",
    "state win(id: int, shows: screen)",
    "key win(id).",
    "output home(rid: int, w: int)",
    "output proj(rid: int, w: int, p: int)",
    "output pair(rid: int, w: int, b: str)",
    "",
  ].join("\n");
  const good = base + [
    "home(rid, w) :- ev(rid), win(w, Home).",
    "proj(rid, w, p) :- ev(rid), win(w, Project(p)).",
    "proj(rid, w, 0) :- ev(rid), win(w, Project(_)).",
    "pair(rid, w, b) :- ev(rid), win(w, Pair(4, b)).",
    "proj(rid, w, p) :- ev(rid), p = 7, win(w, Project(p)).",
    "",
  ].join("\n");
  ok(errorsOf(good).length === 0, `case patterns: the program checks: ${errorsOf(good)}`);
  // a valueless case is a constant, not a new name: its type must fit the column
  ok(errorsOf(base + "output n(rid: int, w: int)\nn(rid, w) :- ev(rid), win(w, Home), w > 0.\n").length === 0, "a valueless case in an atom is a constant");
  ok(errorsOf(base + "pair(rid, w, b) :- ev(rid), win(w, Pair(b)).\n")[0]?.startsWith("Pair has 2 values but 1 is given"),
    `a case with too few values: ${errorsOf(base + "pair(rid, w, b) :- ev(rid), win(w, Pair(b)).\n")}`);
  ok(errorsOf(base + "home(rid, w) :- ev(rid), win(w, _), not win(w, Project(_)).\n")[0]?.startsWith("under 'not', a case gives every value"),
    "a pattern under not");
  ok(errorsOf(base + "pair(rid, w, b) :- ev(rid), win(w, Pair(\"x\", b)).\n")[0]?.startsWith("expected int here but this has type str"),
    "a pattern's constant has its field's type");
}

// ---------- the server over LSP ----------

/** A language server, and what to talk to it with. */
function startServer() {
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
  return { server, send, waitFor, request };
}

async function lsp(withCompiler: boolean): Promise<void> {
  const { server, send, waitFor, request } = startServer();
  try {
    const init = await request("initialize", { processId: null, rootUri: null, capabilities: {} });
    ok(init.capabilities.hoverProvider && init.capabilities.semanticTokensProvider, "initialize");
    send({ method: "initialized", params: {} });
    const uri = "untitled:test.ol";
    const text = "state s(a: int)\nnext s(x) :- s(y).\n";
    send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "outcome-lang", version: 1, text } } });
    const diag = await waitFor((m) => m.method === "textDocument/publishDiagnostics" && m.params.uri === uri);
    const d = diag.params.diagnostics[0];
    ok(d && d.message.startsWith("unbound variable x") && d.range.start.line === 1 && d.range.start.character === 7, `diagnostics over LSP: ${JSON.stringify(diag.params.diagnostics)}`);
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

/** Declarations of one name in two files, and the files a module's instance uses. */
function acrossFiles(): void {
  const dir = mkdtempSync(path.join(tmpdir(), "ol-files-"));
  try {
    const put = (f: string, src: string) => { writeFileSync(path.join(dir, f), src); return path.join(dir, f); };
    const err = (main: string) => { const f = put("main.ol", main); return firstError(main, f)?.message; };
    put("lib.ol", 'fn ok2(u: str) = true.\nfn same(x: int) = x.\n');
    ok(err('use "lib.ol".\nfn same(x: int) =\n  x.\n') === undefined, "the same declaration in two files is one");
    const e = err('use "lib.ol".\nfn ok2(u: str) = u == "root".\n');
    ok(e?.startsWith("fn ok2 is declared twice, and the two differ (the other is at ") && e.includes("lib.ol:1:1)"), `two that differ: ${e}`);
    ok(err('fn ok2(u: str) = u == "root".\nuse "lib.ol".\n')?.includes("fn ok2 is declared twice"), "in either order");
    put("cycle.ol", "newtype B = A.\n");
    ok(err('use "cycle.ol".\nnewtype A = B.\n')?.includes("contains itself"), "a type that contains itself through another file");
    put("util.ol", "fn next_of(x: int) = x + 1.\n");
    put("steps.ol", 'use "util.ol".\nparam ev(rid: int).\nexport out.\nview out(x: int)\nout(next_of(rid)) :- ev(rid).\n');
    const two = 'input tick2(rid: int)\nuse "steps.ol" as a with ev = tick2.\nuse "steps.ol" as b with ev = tick2.\nfn next_of(x: int) = x - 1.\nview v(x: int)\nv(x) :- a.out(x), b.out(x).\n';
    ok(err(two) === undefined, `each instance has its own copy of the files it uses: ${err(two)}`);
    put("role.ol", 'param admin: str = "admin".\nparam ev(rid: int, u: str).\nexport grant.\nview grant(rid: int)\ngrant(rid) :- ev(rid, admin).\n');
    ok(err('input tick2(rid: int, u: str)\nuse "role.ol" as r with ev = tick2.\n')?.includes("admin is a constant here"), "a module's value parameter is a constant");
    // instances of modules that use instances
    for (let i = 0; i < 24; i++) put(`m${i}.ol`, `use "m${i + 1}.ol" as a.\nuse "m${i + 1}.ol" as b.\nexport f.\nfn f() = 1.\n`);
    put("m24.ol", "export f.\nfn f() = 1.\n");
    const t0 = Date.now();
    err('use "m0.ol" as a.\n');
    ok(Date.now() - t0 < 20000, "files read for instances have a limit");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

// ---------- what a folder may make the extension do ----------

/** A folder someone else wrote is opened: which processes start, with what, and what is read. */
async function hardening(): Promise<void> {
  const manifest = JSON.parse(readFileSync(path.join(__dirname, "../../package.json"), "utf8"));
  const untrusted = manifest.capabilities?.untrustedWorkspaces;
  ok(untrusted?.supported === "limited", "an untrusted folder is declared as limited");
  for (const k of ["outcomeLang.compiler.command", "outcomeLang.compiler.root"]) {
    ok(manifest.contributes.configuration.properties[k].scope === "machine", `${k} is not a workspace's to set`);
    ok(untrusted?.restrictedConfigurations?.includes(k), `${k} is restricted`);
  }
  ok(manifest.contributes.commands.find((c: any) => c.command === "outcomeLang.runFile").enablement === "isWorkspaceTrusted", "Run needs a trusted folder");

  // Run: a process and its arguments, whatever the file is called
  const odd = 'a"; echo $(x) `y` & z.ol';
  const dir = mkdtempSync(path.join(tmpdir(), "ol-hardening-"));
  const env = { ...process.env };
  try {
    delete process.env.OL_BIN;
    process.env.PATH = "";
    const native = runPlan(path.join(dir, odd), "8080", "", "/bin/ol", undefined);
    ok("args" in native && native.command === "/bin/ol" && native.args[1] === path.join(dir, odd) && native.args.includes("127.0.0.1"), `run natively: ${JSON.stringify(native)}`);
    mkdirSync(path.join(dir, "runtime"));
    writeFileSync(path.join(dir, "runtime", "dune-project"), "");
    writeFileSync(path.join(dir, "ol.sh"), 'image="${OL_IMAGE:---privileged}"\n');
    const docker = runPlan(path.join(dir, "-v.ol"), "8080", "", undefined, "/bin/bash");
    ok("args" in docker && docker.args[0] === "ol.sh" && docker.args[2] === "./-v.ol" && docker.env?.OL_DOCKER_FLAGS === "-p 127.0.0.1:8080:8080", `run in Docker: ${JSON.stringify(docker)}`);
    ok("error" in runPlan(path.join(tmpdir(), "x.ol"), "8080", dir, undefined, "/bin/bash"), "a file outside the checkout is not run in it");

    // Docker's options are the extension's
    ok(imageOf(dir) === "ol-dev:par", `an image's name is no option: ${imageOf(dir)}`);
    writeFileSync(path.join(dir, "ol.sh"), 'image="${OL_IMAGE:-registry.example/ol-dev:2}"\n');
    ok(imageOf(dir) === "registry.example/ol-dev:2", "another image is still found");
    const mount = defaultCommand("/a,readonly=false,b").cmd;
    ok(mount[mount.indexOf("--mount") + 1] === 'type=bind,"source=/a,readonly=false,b",target=/work,readonly', "a folder's name is no mount option");

    const said = interpret(1, "", "/t/.copy.ol:2:1: f is declared twice (the other is at /t/.copy.ol:1:1)\n", "/t/.copy.ol");
    ok(said.kind === "error" && said.message === "f is declared twice (the other is at 1:1)", `the checked copy is not named: ${JSON.stringify(said)}`);

    // a program is looked for on PATH, not in the folder
    const exe = process.platform === "win32" ? ".exe" : "";
    for (const n of ["ol", "planted"]) writeFileSync(path.join(dir, n + exe), "");
    const cwd = process.cwd();
    process.chdir(dir);
    process.env.PATH = [".", "", "runtime/.."].join(path.delimiter);
    ok(onPath("planted") === undefined && findNativeOl() === undefined, "relative places on PATH are not looked in");
    const r = await runCompiler("", path.join(dir, "x.ol"), { command: ["planted"], root: "", timeoutMs: 5000 });
    ok(r.kind === "unavailable" && r.message.includes("not on PATH"), `the folder's program is not started: ${JSON.stringify(r)}`);
    process.env.PATH = dir;
    ok(onPath("planted") === path.join(dir, "planted" + exe), "an absolute one is");
    process.chdir(cwd);
  } finally {
    process.env = env;
    rmSync(dir, { recursive: true, force: true });
  }

  // a file on another machine is not looked for
  const w = (file: string, from: string) => elsewhere(path.win32.resolve(from, file), from, path.win32);
  for (const f of ["//evil.example/s/x.ol", "\\\\evil.example\\s\\x.ol", "/\\evil.example/s/x.ol", "\\\\?\\UNC\\evil.example\\s\\x.ol"])
    ok(w(f, "C:\\code"), `${f} is elsewhere`);
  for (const [f, from] of [["x.ol", "C:\\code"], ["../x.ol", "C:\\code"], ["D:\\x.ol", "C:\\code"], ["../x.ol", "\\\\home\\share\\code"]])
    ok(!w(f, from), `${f} from ${from} is not`);
  ok(!elsewhere("/a/x.ol", "/b", path.posix), "nor is any path elsewhere than on Windows");

  // until the folder is trusted, no compiler runs
  const { server, send, waitFor, request } = startServer();
  try {
    await request("initialize", { processId: null, rootUri: null, capabilities: {}, initializationOptions: { trusted: false } });
    send({ method: "initialized", params: {} });
    const uri = "untitled:untrusted.ol";
    send({ method: "textDocument/didOpen", params: { textDocument: { uri, languageId: "outcome-lang", version: 1, text: "state s(a: int)\nnext s(x) :- s(y).\n" } } });
    const status = await waitFor((m) => m.method === "outcomeLang/compilerStatus" && m.params.state !== "running");
    ok(status.params.state === "unavailable" && status.params.message.includes("trust this folder"), `untrusted: ${JSON.stringify(status.params)}`);
    const diag = await waitFor((m) => m.method === "textDocument/publishDiagnostics" && m.params.diagnostics.length > 0);
    ok(diag.params.diagnostics[0].message.startsWith("unbound variable x"), "the built-in checks still run");
    const n = { method: "outcomeLang/trusted", params: {} };
    send(n);
    const later = await waitFor((m) => m.method === "outcomeLang/compilerStatus" && m.params.state !== "running" && !m.params.message?.includes("trust this folder"), 40000);
    ok(later, "and the compiler once it is trusted");
  } finally {
    server.kill();
  }
}

// ---------- the TextMate grammar (with VS Code's own engine) ----------

async function grammar(): Promise<void> {
  const ext = path.resolve(__dirname, "../..");
  const wasm = readFileSync(path.join(ext, "node_modules/vscode-oniguruma/release/onig.wasm"));
  await onig.loadWASM(wasm.buffer.slice(wasm.byteOffset, wasm.byteOffset + wasm.byteLength));
  const registry = new tm.Registry({
    onigLib: Promise.resolve({ createOnigScanner: (p) => new onig.OnigScanner(p), createOnigString: (s) => new onig.OnigString(s) }),
    loadGrammar: async () =>
      tm.parseRawGrammar(readFileSync(path.join(ext, "syntaxes/outcome-lang.tmLanguage.json"), "utf8"), "outcome-lang.tmLanguage.json"),
  });
  const g = (await registry.loadGrammar("source.ol"))!;
  /** The innermost scope of each named piece of text, line by line. */
  const scopes = (src: string): Map<string, string[]> => {
    const out = new Map<string, string[]>();
    let state = tm.INITIAL;
    for (const line of src.split("\n")) {
      const r = g.tokenizeLine(line, state);
      for (const t of r.tokens) {
        const text = line.slice(t.startIndex, t.endIndex).trim();
        if (text && !out.has(text)) out.set(text, t.scopes);
      }
      state = r.ruleStack;
    }
    return out;
  };
  const has = (m: Map<string, string[]>, text: string, scope: string) => {
    const s = m.get(text) ?? [];
    ok(s.some((x) => x.startsWith(scope)), `grammar: ${text} is ${scope}: ${s.join(" ")}`);
  };
  const s = scopes([
    "checked key todo(id).",
    "page {",
    "  <ul class=\"list\">",
    "    {for todo(i, t, d)}",
    "      <li #row[i + 1] title={show(i)} hidden>{t} &amp; more</li>",
    "    {/for}",
    "  </ul>",
    "}",
    "after(x) :- before(x).",
  ].join("\n"));
  has(s, "checked", "storage.modifier.checked");
  has(s, "page", "keyword.other.page");
  has(s, "ul", "entity.name.tag");
  has(s, "class", "entity.other.attribute-name");
  has(s, "list", "string.quoted.double.html");
  has(s, "for", "keyword.control");
  has(s, "todo", "entity.name.function.call");
  has(s, "row", "entity.other.attribute-name.id.kind");
  has(s, "+", "keyword.operator.arithmetic");
  has(s, "show", "support.function.builtin");
  has(s, "hidden", "entity.other.attribute-name");
  has(s, "&amp;", "constant.character.entity");
  has(s, "more</li>".slice(0, 4), "text.html");
  const s2 = scopes([
    "share player to viewer by lobby.",
    "eventually waiting(id, s) => words(id, _) || uncounted(id) by s + 10000 on clock.",
    "use \"std/ws.ol\".",
    "extern media = \"node media.js\".",
    "output ask(id: int) to media",
    "input counted(rid: int, id: int) from media",
    "widget \"pad.js\".",
    "to net llm(prompt: str) post \"https://x\" prompt from chat.text.",
  ].join("\n"));
  has(s2, "share", "keyword.other.share");
  has(s2, "player", "entity.name.type.relation");
  has(s2, "to", "keyword.other.share");
  has(s2, "viewer", "entity.name.type.relation");
  has(s2, "by", "keyword.other");
  has(s2, "eventually", "keyword.other.outcome");
  has(s2, "on", "keyword.other.outcome");
  has(s2, "clock", "entity.name.type.relation");
  has(s2, "use", "keyword.other.use");
  has(s2, "extern", "keyword.other.extern");
  has(s2, "media", "entity.name.type.port");
  has(s2, "from", "keyword.other.port");
  has(s2, "widget", "keyword.other.widget");
  has(s2, "net", "storage.modifier.peer");
  has(s2, "llm", "entity.name.type.relation");
  const s3 = scopes([
    "use \"std/ratelimit.ol\" as per_name with attempt = tries.",
    "param limit: int = 5.",
    "enum mode = Open | Closed.",
    "keep item.",
    "to net ask(q: str) post \"https://x\" reply json(answer: str).",
    "v(count()) :- w(_).",
  ].join("\n"));
  has(s3, "as", "keyword.other.use");
  has(s3, "per_name", "entity.name.namespace");
  has(s3, "param", "keyword.other.module");
  has(s3, "enum", "keyword.other.enum");
  has(s3, "keep", "storage.modifier.next");
  has(s3, "reply", "keyword.other.reply");
  has(s3, "count", "support.function.builtin");
  has(s, "/", "keyword.control");
  const s4 = scopes([
    "part changes-tab(p: int) {",
    "  {with group(p, label: l, ..)}<p #x[p]>{l}</p>{/with}",
    "}",
    "later(x) :- r(x, ..).",
  ].join("\n"));
  has(s4, "part", "keyword.other.part");
  has(s4, "changes-tab", "entity.name.tag.part");
  has(s4, "int", "support.type");
  has(s4, "with", "keyword.control");
  has(s4, "label", "variable.other.property.column");
  has(s4, "x", "entity.other.attribute-name.id.kind");
  has(s4, "..", "keyword.operator.rest");
  has(s4, "later", "entity.name.function.call");
  ok(!(s4.get("later") ?? []).some((x) => x.startsWith("meta.page")), "grammar: a part ends at its closing brace");
  has(s, "after", "entity.name.function.call"); // the page ended at its brace
  ok(!(s.get("after") ?? []).some((x) => x.startsWith("meta.page")), "grammar: the page ends at its closing brace");
  // Every example file: nothing is left inside a page or a string at the end.
  for (const f of corpus()) {
    let state = tm.INITIAL;
    for (const line of readFileSync(f, "utf8").split(/\r?\n/)) state = g.tokenizeLine(line, state).ruleStack;
    // a rule after the file is coloured as a rule
    const after = g.tokenizeLine("zzz(x) :- yyy(x).", state).tokens[0].scopes;
    ok(after.join(" ") === "source.ol entity.name.function.call.ol", `grammar: ${path.relative(repo, f)} ends outside any block: ${after.join(" ")}`);
  }
}

(async () => {
  for (const f of corpus()) {
    // Match examples/check.py: a generated adapter config is never a prerequisite
    // and a developer's local command is never read or overwritten by this test.
    const temporary = path.basename(f) === "spoltify.ol" ? mkdtempSync(path.join(tmpdir(), "ol-editor-example-")) : undefined;
    let e;
    try {
      const checked = temporary ? path.join(temporary, "spoltify.ol") : f;
      if (temporary) {
        copyFileSync(f, checked);
        copyFileSync(path.join(path.dirname(f), "protocol.ol"), path.join(temporary, "protocol.ol"));
        writeFileSync(path.join(temporary, "runtime_config.ol"), 'fn adapter_command() = "python3 bridge.py".\n');
      }
      e = firstError(readFileSync(checked, "utf8"), checked);
    } finally {
      if (temporary) rmSync(temporary, { recursive: true, force: true });
    }
    ok(!e, `${path.relative(repo, f)} has no built-in errors: ${JSON.stringify(e)}`);
  }
  for (const call of ['sha256("abc")', 'hmac_sha256("key", "message")', 'password_hash("password", "salt")'])
    ok(!firstError(`fn digest() = ${call}.`), `crypto builtin: ${call}`);
  ok(!!firstError('fn digest() = sha256(1).'), "SHA-256 rejects a non-string");
  for (const fields of [
    'name: str from response[0]["name"]',
    'items: list<(str, int)> from body(json).items[] (name, count)',
    'values: list<int> from values[]',
  ]) ok(!firstError(`to net fetch() get "https://example.test" reply json(${fields}).`), `JSON path: ${fields}`);
  for (const fields of [
    'item: str from items[]', 'items: list<int>',
    'items: list<(str, int)> from items[] (name)',
    'items: list<list<int>> from items[]',
  ]) ok(!!firstError(`to net fetch() get "https://example.test" reply json(${fields}).`), `invalid JSON path/type: ${fields}`);
  for (const body of ['body "{{file}}"', 'body blob file'])
    ok(!firstError(`to net upload(file: str) post "https://example.test" ${body}.`), `request body: ${body}`);
  for (const declaration of [
    'to net upload(file: str) post "https://example.test" body "{{missing}}".',
    'to net upload(file: str) get "https://example.test" body "{{file}}".',
    'to net upload(file: int) post "https://example.test" body blob file.',
    'to net upload(file: str) post "https://example.test" body blob missing.',
    'to net upload(file: str) post "https://example.test" body "" body blob file.',
  ]) ok(!!firstError(declaration), `invalid request body: ${declaration}`);
  for (const [src, expected] of MEANING) {
    const e = firstError(src + "\n");
    ok(expected ? e?.message.includes(expected) : !e, `${src.slice(0, 600)}\n    expected ${expected ?? "no error"}, got ${JSON.stringify(e)?.slice(0, 500)}`);
  }
  const time = PARTITIONS.map((m) => ({ m, e: firstError(PBASE + m + "\n") }));
  ok(time.find(({ m }) => m.includes("time(rid, _)"))?.e?.message.includes("it can fire in every tick"), "a rule on time alone is one of every tick");
  ok(!time.find(({ m }) => m.includes("header(rid"))?.e, "one on a request's header is not");
  acrossFiles();
  features();
  namedColumns();
  blocks();
  pageWith();
  parts();
  partsAcrossFiles();
  casePatterns();
  await grammar();
  await hardening();
  await lsp(process.argv.includes("--parity"));
  if (process.argv.includes("--parity")) await parity();
  console.log(`${passes} passed, ${failures} failed`);
  process.exit(failures ? 1 : 0);
})();
