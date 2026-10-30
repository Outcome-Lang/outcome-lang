// Tick lines, as the docs' examples write them: one tick per line, its input
// facts separated by `;`, without the tick id (the runner gives each tick
// its id, as the platform does):
//
//   order("tea", 2)
//   time(2000); clock()
//   -                          a tick with no input facts
//   POST /notes text=hello     an HTTP request, as the platform turns it
//                              into request, segment and form facts
//
// Values are integers, "strings" (JSON escapes) and true / false.
// Used by the page (docs/assets/playground.js) and by docs/test.mjs.
(function (root) {
  "use strict";

  // inputs the platform gives at most once a tick (proved keys of the
  // platform, which the checker relies on), besides typed messages
  const ONCE = new Set(["tick", "time", "clock", "now", "click", "submitted", "connected", "random", "boot"]);

  function splitTop(s, sep) {
    const out = [];
    let cur = "", quoted = false;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (quoted) {
        cur += c;
        if (c === "\\" && i + 1 < s.length) cur += s[++i];
        else if (c === '"') quoted = false;
      } else if (c === '"') { quoted = true; cur += c; }
      else if (c === sep) { out.push(cur); cur = ""; }
      else cur += c;
    }
    if (quoted) throw new Error("a string is not closed");
    if (cur.trim() !== "" || out.length) out.push(cur);
    return out;
  }

  function value(t) {
    t = t.trim();
    if (t === "true") return true;
    if (t === "false") return false;
    if (/^-?\d+$/.test(t)) {
      const b = BigInt(t);
      return b <= 9007199254740991n && b >= -9007199254740991n ? Number(b) : b;
    }
    if (t[0] === '"') {
      try { return JSON.parse(t); } catch (_) { throw new Error("not a string: " + t); }
    }
    throw new Error("not a value: " + (t || "(nothing)") + ' (write numbers, "strings", true or false)');
  }

  const decode = s => { try { return decodeURIComponent(s.replace(/\+/g, " ")); } catch (_) { return s; } };

  // what the platform makes of a request (Platform.inputs_of): the path's
  // non-empty segments, percent-decoded, and the query's and the body's
  // fields, the first value of each name counting
  function http(method, target, body) {
    const q = target.indexOf("?");
    const path = q < 0 ? target : target.slice(0, q);
    const facts = { request: [[method, decode(path)]] };
    const segs = path.split("/").filter(s => s !== "").map(decode);
    if (segs.length) facts.segment = segs.map((s, i) => [i, s]);
    const seen = new Set(), form = [];
    for (const part of [q < 0 ? "" : target.slice(q + 1), body || ""])
      for (const kv of part.split("&").filter(Boolean)) {
        const eq = kv.indexOf("=");
        const k = decode(eq < 0 ? kv : kv.slice(0, eq)), v = eq < 0 ? "" : decode(kv.slice(eq + 1));
        if (!seen.has(k)) { seen.add(k); form.push([k, v]); }
      }
    if (form.length) facts.form = form;
    return facts;
  }

  // parse(text, rels) => [{ line, text, inputs } | { line, text, error }]
  // rels: the program's relations ({ name, role, cols, message }), to check
  // names and arities against; without them, anything goes
  function parse(text, rels) {
    const byName = new Map((rels || []).map(r => [r.name, r]));
    const out = [];
    text.split("\n").forEach((raw, i) => {
      const line = raw.trim();
      if (line === "" || line.startsWith("//")) return;
      const entry = { line: i + 1, text: line };
      try {
        const m = /^(GET|POST|PUT|PATCH|DELETE|HEAD|OPTIONS)\s+(\S+)(?:\s+(\S.*))?$/.exec(line);
        if (m) entry.inputs = http(m[1], m[2], m[3]);
        else if (line === "-") entry.inputs = {};
        else {
          const inputs = {};
          for (const f of splitTop(line, ";")) {
            const fm = /^\s*([a-z_][A-Za-z0-9_]*)\s*\(([\s\S]*)\)\s*$/.exec(f);
            if (!fm) throw new Error("not a fact: " + f.trim() + " (write name(value, ...))");
            const args = fm[2].trim() === "" ? [] : splitTop(fm[2], ",").map(value);
            (inputs[fm[1]] = inputs[fm[1]] || []).push(args);
          }
          entry.inputs = inputs;
        }
        if (rels) check(entry.inputs, byName);
      } catch (e) {
        entry.error = e.message;
        delete entry.inputs;
      }
      out.push(entry);
    });
    return out;
  }

  function check(inputs, byName) {
    let messages = 0;
    for (const [name, rows] of Object.entries(inputs)) {
      const r = byName.get(name);
      if (!r) {
        if (name === "request" || name === "segment" || name === "form") continue; // a request's facts: the program reads those it declares
        throw new Error("the program has no input " + name);
      }
      if (r.role !== "input") throw new Error(name + " is a " + r.role + ", not an input: a tick can only bring inputs");
      const n = r.cols.length - 1;
      for (const row of rows)
        if (row.length !== n)
          throw new Error(name + " takes " + n + " value" + (n === 1 ? "" : "s") + " (" + r.cols.slice(1).join(", ") + "): the tick id is given for you");
      if (r.message) messages += rows.length;
      else if (ONCE.has(name) && rows.length > 1) throw new Error("the platform gives one " + name + " a tick");
    }
    if (messages > 1) throw new Error("one message a tick: each message the platform delivers is a tick of its own");
  }

  const api = { parse, http };
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.OLTicks = api;
})(typeof self !== "undefined" ? self : this);
