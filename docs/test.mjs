// Checks every example in docs/index.html against the compiler the page runs
// (docs/play/olplay.bc.js, built by docs/build.sh): a figure compiles, or
// with data-expect="error" does not; its tick lines parse and run, and the
// ticks a figure lists in data-refused (1-based) are the only ones refused.
// First, that ol-dom.js has the same rules here as in outcome-lang-web.
//
//   node docs/test.mjs [-v]
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const verbose = process.argv.includes("-v");

// The rules of what a page may hold are the same in every copy of ol-dom.js:
// here, and web/ol-dom.js in outcome-lang-web, whose tests/renderer.test.cjs
// has the same number. To change them, change both files, then both numbers.
const RULES = "388bd19cacc6cdf0b25ca4fe2e49bee2145bc7c6202f9031f3f519206375abf1";
const dom = readFileSync(join(here, "assets", "ol-dom.js"), "utf8").replace(/\r\n/g, "\n");
const rules = dom.slice(dom.indexOf("  // ---- what a page may hold, and where it may go ----\n"), dom.indexOf("  // ---- the end of what every copy has ----\n"));
if (createHash("sha256").update(rules).digest("hex") !== RULES) {
  console.log("FAIL the shared rules of docs/assets/ol-dom.js changed: change web/ol-dom.js in outcome-lang-web too, then RULES in both tests");
  process.exit(1);
}
console.log("ok   ol-dom.js has the rules every copy has");

const P = require(process.env.OL_PLAY_JS || join(here, "play", "olplay.bc.js")).OLPlay;
globalThis.self = globalThis;
require(join(here, "play", "std.js"));
for (const [f, text] of Object.entries(globalThis.OL_STD)) P.addFile("std/" + f, text);
const { parse } = require(join(here, "assets", "ticks.js"));

const html = readFileSync(join(here, "index.html"), "utf8");
const figures = [...html.matchAll(/<figure class="ol"([^>]*)>([\s\S]*?)<\/figure>/g)];
const attr = (attrs, name) => (new RegExp(name + '(?:="([^"]*)")?(?=[\\s>]|$)').exec(attrs) || [])[1];
const script = (body, type) => (new RegExp('<script type="' + type + '">([\\s\\S]*?)</script>').exec(body) || [])[1];

let failed = 0;
for (const [, attrs, body] of figures) {
  const name = attr(attrs, "data-name") || "(unnamed)";
  const expectError = attr(attrs, "data-expect") === "error";
  const refused = (attr(attrs, "data-refused") || "").split(",").filter(Boolean).map(Number);
  const src = script(body, "text/x-ol");
  const ticks = script(body, "text/x-ticks");
  const problems = [];
  const t0 = performance.now();
  const r = P.load(src);
  const ms = performance.now() - t0;
  if (r.ok === expectError)
    problems.push(expectError ? "compiled, but the page says it does not" : "does not compile:\n" + r.errors.map(e => "      " + e.line + ":" + e.col + " " + e.msg.split("\n")[0]).join("\n"));
  if (r.ok && ticks) {
    parse(ticks, r.rels).forEach((t, i) => {
      if (t.error) { problems.push("tick " + (i + 1) + " (" + t.text + ") does not parse: " + t.error); return; }
      try {
        r.prog.tick(t.inputs);
        if (refused.includes(i + 1)) problems.push("tick " + (i + 1) + " (" + t.text + ") ran, but the page says it is refused");
      } catch (e) {
        if (!refused.includes(i + 1)) problems.push("tick " + (i + 1) + " (" + t.text + ") was refused: " + e.message);
      }
    });
  }
  if (problems.length) {
    failed++;
    console.log("FAIL " + name);
    for (const p of problems) console.log("   " + p);
  } else console.log("ok   " + name + (verbose ? "  (" + ms.toFixed(0) + " ms" + (r.ok ? "" : ", fails as expected: " + r.errors[0].msg.split("\n")[0]) + ")" : ""));
}
// What the captions say an edit does: each of these edits must make the
// compiler refuse the program, with a message that contains `says`.
const edits = [
  ["a todo list", "len(t) > 0, len(t) <= 60", "len(t) <= 60", "cannot prove"],
  ["types", 'Name("ada")', 'Name("")', "Name"],
  ["types", "UserId(x)", "x", "UserId"],
  ["todos", "  keep.\n", "", "keep todo"],
  ["ownership", "type_in(_, _, i, t), tab#next(i).", "type_in(_, _, i, t), tab(i, _).", "cannot prove"],
  ["properties", "say(rid, c, t), member(c, n), len(t) <= 300", 'say(rid, c, t), n = "anyone", len(t) <= 300', "cannot prove"],
  ["a timeout", "waiting(id, s), t >= s + 5000.", "waiting(id, s).", null],
  ["a timeout", "next outcome(id, false) :- late(id), not finished(id), not outcome(id, _).\n", "", "cannot prove"],
  ["a notes server", '  bad: response(rid, 400, "text/plain", "a note is 1 to 280 characters").\n', "", "answers route_post_notes#bad"],
  ["a notes server", "text(t.value)", "t.value", "html"],
  ["orders, missing a bound", "qty <= 10.\n", "qty >= 1, qty <= 10.\n", null],
];
const byName = new Map(figures.map(([, attrs, body]) => [attr(attrs, "data-name"), script(body, "text/x-ol")]));
for (const [name, from, to, says] of edits) {
  const src = byName.get(name);
  const label = "edit in " + name + ": " + JSON.stringify(from.trim()) + " -> " + JSON.stringify(to.trim());
  if (!src || !src.includes(from)) { failed++; console.log("FAIL " + label + ": the text is not in the example"); continue; }
  const r = P.check(src.replace(from, to));
  const msg = r.ok ? "" : r.errors[0].msg;
  const good = says === null ? r.ok : !r.ok && msg.includes(says);
  if (good) console.log("ok   " + label + (verbose && msg ? "  (" + msg.split("\n")[0] + ")" : ""));
  else { failed++; console.log("FAIL " + label + (r.ok ? ": it still compiles" : ": " + msg.split("\n")[0])); }
}

console.log(figures.length + " examples and " + edits.length + " edits, " + failed + " failed");
process.exit(failed ? 1 : 0);
