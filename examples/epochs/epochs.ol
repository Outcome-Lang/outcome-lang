// Epoch tracker: how fast the verified ol core gets, one optimization epoch at a time.
//
// POST /epoch records a benchmark result (times in nanoseconds per request).
// GET / shows the history; GET /status is a one-line summary for scripts.

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).
}
input  form(rid: int, key: str, value: str)
input  segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str)

state  epoch(n: int, label: str, get10: int, get100: int, get1000: int, post1000: int) {
  key n.
  keep.
}

// The suite (several apps, each against hand-written Rust): the geometric mean
// of the ol/Rust slowdowns in hundredths, and each benchmark's times in ns.
state  score(n: int, geo: int) {
  key n.
  keep.
}
state  result(n: int, bench: str, ol: int, rust: int) {
  key n, bench.
  keep.
}

// Hand-written Rust on the same benchmark (ns per request), for the gap column.
fn rust10() = 270.
fn rust1000() = 30200.

// An epoch stalls when GET at 1000 todos improves by less than this many percent
// over the best so far; after stall_limit() stalls in a row, the work pauses.
fn stall_pct() = 5.
fn stall_limit() = 3.

// ---------- recording ----------

// A posted epoch replaces the one with its number; the others carry over.
// int(s) is some(n) only when s is n written out, so a field that is not a
// number posts nothing.
view new_epoch(n: int, label: str, get10: int, get100: int, get1000: int, post1000: int)
new_epoch(n, l, a, b, c, d) :-
  request(rid, "POST", "/epoch"),
  form(rid, "n", sn), form(rid, "label", l),
  form(rid, "get10", sa), form(rid, "get100", sb), form(rid, "get1000", sc), form(rid, "post1000", sd),
  some(n) = int(sn), some(a) = int(sa), some(b) = int(sb), some(c) = int(sc), some(d) = int(sd).

upsert epoch(n, l, a, b, c, d) :- new_epoch(n, l, a, b, c, d).

// POST /score/<n>/<geo> and POST /result/<n>/<bench>/<ol>/<rust>
view new_score(n: int, geo: int)
new_score(n, g) :-
  request(rid, "POST", _), segment(rid, 0, "score"), segment(rid, 1, sn), segment(rid, 2, sg),
  some(n) = int(sn), some(g) = int(sg).
upsert score(n, g) :- new_score(n, g).

view new_result(n: int, bench: str, ol: int, rust: int)
new_result(n, b, o, r) :-
  request(rid, "POST", _), segment(rid, 0, "result"), segment(rid, 1, sn), segment(rid, 2, b),
  segment(rid, 3, so), segment(rid, 4, sr),
  some(n) = int(sn), some(o) = int(so), some(r) = int(sr).
upsert result(n, b, o, r) :- new_result(n, b, o, r).

redirect(rid, "/") :- request(rid, "POST", _).

// ---------- formatting ----------

fn two(x: int) = if x < 10 then "0" ++ show(x) else show(x).

fn dur(ns: int) =
  if ns >= 1000000 then show(ns / 1000000) ++ "." ++ show((ns % 1000000) / 100000) ++ " ms"
  else show(ns / 1000) ++ "." ++ show((ns % 1000) / 100) ++ " µs".

// Speedups are kept in hundredths.
fn speedup(base: int, cur: int) = if cur == 0 then 0 else base * 100 / cur.
// a / b, or 0 before there is anything to divide by
fn over(a: int, b: int) = if b == 0 then 0 else a / b.
fn times(x: int) = show(x / 100) ++ "." ++ two(x % 100) ++ "×".

// ---------- the history ----------

// collect sorts records lexicographically. Put the ordering field first;
// the rest of the program reads named fields rather than tuple offsets.
type EpochRow = (order: int, n: int, label: str, get10: int, get100: int, get1000: int, post1000: int).
// Epochs newest first (order = -n).
// A right fold over this list visits the oldest epoch first.
view history(rid: int, es: list<EpochRow>)
history(rid, collect((order: 0 - n, n: n, label: l, get10: a, get100: b, get1000: c, post1000: d))) :-
  request(rid, "GET", _), epoch(n, l, a, b, c, d).

fn base10(es: list<EpochRow>) =
  fold es from 0 with (e, b) => if b == 0 then e.get10 else b.

fn base1000(es: list<EpochRow>) =
  fold es from 0 with (e, b) => if b == 0 then e.get1000 else b.

// The fold accumulator names what survives from one epoch to the next.
fn walk(es: list<EpochRow>) =
  let b10 = base10(es) in
  let b1000 = base1000(es) in
  fold es from (best: 0, streak: 0, rows: "") with (e, acc) =>
    let n = e.n in
    let g10 = e.get10 in
    let g100 = e.get100 in
    let g1000 = e.get1000 in
    let p1000 = e.post1000 in
    let best = acc.best in
    let first = best == 0 in
    let improved = first || g1000 * 100 < best * (100 - stall_pct()) in
    let streak = if improved then 0 else acc.streak + 1 in
    let status =
      if first then "<span class=\"pill base\">baseline</span>"
      else if improved then "<span class=\"pill up\">−" ++ show((best - g1000) * 100 / best) ++ "%</span>"
      else "<span class=\"pill stall\">stall " ++ show(streak) ++ "</span>" in
    let row =
      "<tr><td class=\"num\">" ++ show(n) ++ "</td><td>" ++ escape(e.label) ++ "</td>"
      ++ "<td class=\"num\">" ++ dur(g10) ++ "</td><td class=\"num\">" ++ dur(g100) ++ "</td>"
      ++ "<td class=\"num strong\">" ++ dur(g1000) ++ "</td><td class=\"num\">" ++ dur(p1000) ++ "</td>"
      ++ "<td class=\"num\">" ++ times(speedup(b1000, g1000)) ++ "</td>"
      ++ "<td class=\"num\">" ++ show(g10 / rust10()) ++ "× / " ++ show(g1000 / rust1000()) ++ "×</td>"
      ++ "<td>" ++ status ++ "</td></tr>" in
    (best: if first || g1000 < best then g1000 else best,
     streak: streak, rows: row ++ acc.rows).

// The largest speedup at either size, to scale the chart.
fn max_speedup(es: list<EpochRow>) =
  let b10 = base10(es) in
  let b1000 = base1000(es) in
  fold es from 100 with (e, m) =>
    let s10 = speedup(b10, e.get10) in
    let s1000 = speedup(b1000, e.get1000) in
    if s10 > m && s10 >= s1000 then s10 else if s1000 > m then s1000 else m.

// Two bars per epoch: speedup over epoch 0 with 10 and with 1000 todos.
fn chart(es: list<EpochRow>) =
  let b10 = base10(es) in
  let b1000 = base1000(es) in
  let top = max_speedup(es) in
  let bars =
    fold es from (index: 0, svg: "") with (e, acc) =>
      let i = acc.index in
      let x = 40 + i * 56 in
      let h10 = over(speedup(b10, e.get10) * 200, top) in
      let h1000 = over(speedup(b1000, e.get1000) * 200, top) in
      (index: i + 1, svg: acc.svg
        ++ "<rect class=\"b10\" x=\"" ++ show(x) ++ "\" y=\"" ++ show(220 - h10) ++ "\" width=\"20\" height=\"" ++ show(h10) ++ "\"/>"
        ++ "<rect class=\"b1000\" x=\"" ++ show(x + 22) ++ "\" y=\"" ++ show(220 - h1000) ++ "\" width=\"20\" height=\"" ++ show(h1000) ++ "\"/>"
        ++ "<text class=\"tick\" x=\"" ++ show(x + 21) ++ "\" y=\"238\">" ++ show(e.n) ++ "</text>") in
  let width = 60 + bars.index * 56 in
  "<svg viewBox=\"0 0 " ++ show(width) ++ " 250\" width=\"" ++ show(width) ++ "\" height=\"250\" role=\"img\" aria-label=\"Speedup per epoch\">"
  ++ "<line class=\"axis\" x1=\"30\" y1=\"220\" x2=\"" ++ show(width - 10) ++ "\" y2=\"220\"/>"
  ++ "<text class=\"tick\" x=\"26\" y=\"24\" text-anchor=\"end\">" ++ times(top) ++ "</text>"
  ++ "<text class=\"tick\" x=\"26\" y=\"222\" text-anchor=\"end\">0×</text>"
  ++ bars.svg ++ "</svg>".

// ---------- the suite ----------

type ScoreRow = (order: int, n: int, geo: int).
// Scores newest first; a right fold visits the oldest first.
view scores(rid: int, ss: list<ScoreRow>)
scores(rid, collect((order: 0 - n, n: n, geo: g))) :- request(rid, "GET", _), score(n, g).

fn ratio(x: int) = show(x / 100) ++ "." ++ two(x % 100) ++ "×".

// Track the best score, consecutive stalls, and rendered rows/bars together.
fn walk_scores(ss: list<ScoreRow>) =
  fold ss from (best: 0, streak: 0, rows: "", bars: "", index: 0, baseline: 0) with (e, acc) =>
    let n = e.n in
    let g = e.geo in
    let best = acc.best in
    let first = best == 0 in
    let base = if first then g else acc.baseline in
    let improved = first || g * 100 < best * (100 - stall_pct()) in
    let streak = if improved then 0 else acc.streak + 1 in
    let status =
      if first then "<span class=\"pill base\">suite baseline</span>"
      else if improved then "<span class=\"pill up\">−" ++ show((best - g) * 100 / best) ++ "%</span>"
      else "<span class=\"pill stall\">stall " ++ show(streak) ++ "</span>" in
    let row = "<tr><td class=\"num\">" ++ show(n) ++ "</td><td class=\"num strong\">" ++ ratio(g)
      ++ "</td><td class=\"num\">" ++ ratio(over(base * 100, g)) ++ "</td><td>" ++ status ++ "</td></tr>" in
    let i = acc.index in
    let x = 40 + i * 44 in
    let h = over(100 * base, g) in
    let bar = "<rect class=\"b1000\" x=\"" ++ show(x) ++ "\" y=\"" ++ show(220 - h / 2) ++ "\" width=\"30\" height=\"" ++ show(h / 2) ++ "\"/>"
      ++ "<text class=\"tick\" x=\"" ++ show(x + 15) ++ "\" y=\"238\">" ++ show(n) ++ "</text>" in
    (best: if first || g < best then g else best, streak: streak,
     rows: row ++ acc.rows, bars: acc.bars ++ bar, index: i + 1, baseline: base).

view latest(rid: int, n: int)
latest(rid, max(n)) :- request(rid, "GET", _), score(n, _).

view bench_rows(rid: int, rows: list<(str, str)>)
bench_rows(rid, collect((b, html))) :-
  latest(rid, n), result(n, b, o, r),
  html = "<tr><td>" ++ escape(b) ++ "</td><td class=\"num\">" ++ dur(o) ++ "</td><td class=\"num\">"
    ++ dur(r) ++ "</td><td class=\"num strong\">" ++ show(o / (if r == 0 then 1 else r)) ++ "×</td></tr>".

fn suite_section(ss: list<ScoreRow>, rows: list<(str, str)>) =
  let w = walk_scores(ss) in
  let streak = w.streak in
  let paused = streak >= stall_limit() in
  let width = 60 + w.index * 44 in
  "<section class=\"cards\">"
  ++ "<div class=\"card\"><div class=\"k\">suite: ol / Rust (geometric mean)</div><div class=\"v\">" ++ ratio(w.best) ++ "</div></div>"
  ++ "<div class=\"card\"><div class=\"k\">suite speedup since its baseline</div><div class=\"v\">" ++ ratio(over(w.baseline * 100, w.best)) ++ "</div></div>"
  ++ "<div class=\"card " ++ (if paused then "warn" else "ok") ++ "\"><div class=\"k\">suite stalls in a row</div><div class=\"v\">"
  ++ show(streak) ++ " / " ++ show(stall_limit()) ++ "</div><div class=\"note\">"
  ++ (if paused then "paused: no gain of " ++ show(stall_pct()) ++ "% or more" else "running") ++ "</div></div>"
  ++ "</section>"
  ++ "<h2>Suite speedup per epoch</h2><div class=\"chart\"><svg viewBox=\"0 0 " ++ show(width) ++ " 250\" width=\"" ++ show(width)
  ++ "\" height=\"250\" role=\"img\" aria-label=\"Suite speedup per epoch\"><line class=\"axis\" x1=\"30\" y1=\"220\" x2=\"" ++ show(width - 10)
  ++ "\" y2=\"220\"/>" ++ w.bars ++ "</svg></div>"
  ++ "<div class=\"two\"><div><h2>Suite epochs</h2><div class=\"scroll\"><table><thead><tr><th>#</th><th>ol / Rust</th><th>speedup</th><th></th></tr></thead><tbody>"
  ++ w.rows ++ "</tbody></table></div></div>"
  ++ "<div><h2>Latest epoch, per benchmark</h2><div class=\"scroll\"><table><thead><tr><th>benchmark</th><th>ol</th><th>Rust</th><th>ol / Rust</th></tr></thead><tbody>"
  ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</tbody></table></div></div></div>".

fn page(es: list<EpochRow>, suite: str) =
  let w = walk(es) in
  let streak = w.streak in
  let paused = streak >= stall_limit() in
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
  ++ "<title>epochs · outcome-lang</title><style>" ++ css() ++ "</style></head><body><main>"
  ++ "<header><p class=\"sub\"><a href=\"/llm\">small models writing ol →</a></p><h1>Optimization epochs</h1>"
  ++ "<p class=\"sub\">How fast the verified ol core runs a suite of apps, against the same apps written by hand in Rust. Written in ol, served by the core it measures.</p></header>"
  ++ suite
  ++ "<h2 class=\"section\">Todo app history</h2>"
  ++ "<section class=\"cards\">"
  ++ "<div class=\"card\"><div class=\"k\">best GET, 1000 todos</div><div class=\"v\">" ++ dur(w.best) ++ "</div></div>"
  ++ "<div class=\"card\"><div class=\"k\">speedup since epoch 0</div><div class=\"v\">" ++ times(speedup(base1000(es), w.best)) ++ "</div></div>"
  ++ "<div class=\"card\"><div class=\"k\">gap to hand-written Rust</div><div class=\"v\">" ++ show(w.best / rust1000()) ++ "×</div></div>"
  ++ "</section>"
  ++ "<h2>Speedup over epoch 0</h2><div class=\"legend\"><span class=\"sw b10\"></span>10 todos <span class=\"sw b1000\"></span>1000 todos</div>"
  ++ "<div class=\"chart\">" ++ chart(es) ++ "</div>"
  ++ "<h2>Epochs</h2><div class=\"scroll\"><table><thead><tr><th>#</th><th>change</th><th>GET 10</th><th>GET 100</th><th>GET 1000</th><th>POST 1000</th><th>speedup</th><th>vs Rust (10 / 1000)</th><th></th></tr></thead><tbody>"
  ++ w.rows ++ "</tbody></table></div>"
  ++ "<p class=\"foot\">Median time per request, handler only, one pinned core. Same HTML from ol, C, Rust and OCaml.</p>"
  ++ "</main></body></html>".

response(rid, 200, "text/html; charset=utf-8", page(es, suite_section(ss, rows))) :-
  history(rid, es), request(rid, "GET", "/"), scores(rid, ss), bench_rows(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page(es, suite_section(ss, nil<(str, str)>))) :-
  history(rid, es), request(rid, "GET", "/"), scores(rid, ss), not bench_rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", page(es, "")) :-
  history(rid, es), request(rid, "GET", "/"), not scores(rid, _).

response(rid, 200, "text/plain; charset=utf-8",
         "epochs=" ++ show(len_es(es)) ++ " todo_stalls=" ++ show(walk(es).streak)
         ++ " best_get1000_ns=" ++ show(walk(es).best)
         ++ " suite_stalls=" ++ show(walk_scores(ss).streak) ++ " best_suite_geo=" ++ ratio(walk_scores(ss).best) ++ "\n") :-
  history(rid, es), request(rid, "GET", "/status"), scores(rid, ss).
response(rid, 200, "text/plain; charset=utf-8",
         "epochs=" ++ show(len_es(es)) ++ " todo_stalls=" ++ show(walk(es).streak)
         ++ " best_get1000_ns=" ++ show(walk(es).best) ++ " suite_stalls=0 best_suite_geo=none\n") :-
  history(rid, es), request(rid, "GET", "/status"), not scores(rid, _).

fn len_es(es: list<EpochRow>) = fold es from 0 with (e, k) => k + 1.

response(rid, 200, "text/plain; charset=utf-8", "epochs=0 stalls_in_a_row=0 best_get1000_ns=0\n") :-
  request(rid, "GET", "/status"), not history(rid, _).
response(rid, 200, "text/html; charset=utf-8", "<!doctype html><title>epochs</title><p>No epochs recorded yet.</p>") :-
  request(rid, "GET", "/"), not history(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p), p != "/", p != "/status", p != "/llm".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

// ---------- small models writing ol ----------

// One epoch of bench/llm/: a change to the language or its docs, then small models given
// docs/language.md and three tasks, scored by hidden tests (bench/llm/post_tracker.py posts it).
// POST /llm-epoch (n, label) and POST /llm-result (n, model, solve, score, proved, turns,
// cost, secs): rates in permille, median turns to a proved program in tenths, mean cost
// per run in thousandths of a dollar, median seconds per run.
state llm_epoch(n: int, label: str) {
  key n.
  keep.
}
state llm_result(n: int, model: str, solve: int, score: int, proved: int, turns: int, cost: int, secs: int) {
  key n, model.
  keep.
}

view new_llm_epoch(n: int, label: str)
new_llm_epoch(n, l) :-
  request(rid, "POST", "/llm-epoch"), form(rid, "n", sn), form(rid, "label", l), some(n) = int(sn).
upsert llm_epoch(n, l) :- new_llm_epoch(n, l).

view new_llm_result(n: int, model: str, solve: int, score: int, proved: int, turns: int, cost: int, secs: int)
new_llm_result(n, m, a, b, c, d, e, f) :-
  request(rid, "POST", "/llm-result"), form(rid, "n", sn), form(rid, "model", m),
  form(rid, "solve", sa), form(rid, "score", sb), form(rid, "proved", sc), form(rid, "turns", sd),
  form(rid, "cost", se), form(rid, "secs", sf),
  some(n) = int(sn), some(a) = int(sa), some(b) = int(sb), some(c) = int(sc), some(d) = int(sd),
  some(e) = int(se), some(f) = int(sf).
upsert llm_result(n, m, a, b, c, d, e, f) :- new_llm_result(n, m, a, b, c, d, e, f).

// Results sort by model, then epoch, because those record fields come first.
type ModelRow = (model: str, epoch: int, label: str, solve: int, score: int, proved: int, turns: int, cost: int, secs: int).
view llm_rows(rid: int, rs: list<ModelRow>)
llm_rows(rid, collect((model: m, epoch: n, label: l, solve: a, score: b, proved: c, turns: d, cost: e, secs: f))) :-
  request(rid, "GET", "/llm"), llm_result(n, m, a, b, c, d, e, f), llm_epoch(n, l).

fn pct(permille: int) = show(permille / 10) ++ "%".
fn tenths(x: int) = show(x / 10) ++ "." ++ show(x % 10).
fn dollars(milli: int) = "$" ++ show(milli / 1000) ++ "." ++ (if milli % 1000 < 10 then "00" else if milli % 1000 < 100 then "0" else "") ++ show(milli % 1000).
fn minutes(s: int) = if s < 60 then show(s) ++ " s" else show(s / 60) ++ " min".

// The model's name without its vendor: what follows the last "/".
fn short(model: str) =
  (fold chars(model) from (found: false, name: "") with (char, acc) =>
    if acc.found then acc
    else if char == "/" then acc with (found: true)
    else acc with (name: char ++ acc.name)).name.

// One bar chart over every result, grouped by model with a gap between groups. The fold
// visits the rows last first, so bars are placed from the right: slot k counts from the end.
// metric 0 is the mean hidden-test score (permille), 1 the median turns to a proved
// program (tenths, out of 40 turns).
fn llm_chart(rs: list<ModelRow>, metric: int) =
  let size = fold rs from (slots: 0, groups: 0, previous: "") with (row, acc) =>
    let fresh = row.model != acc.previous in
    (slots: acc.slots + (if fresh && acc.slots > 0 then 2 else 1),
     groups: acc.groups + (if fresh then 1 else 0), previous: row.model) in
  let slots = size.slots in
  let groups = size.groups in
  // Lay out from the right because fold visits the last sorted row first.
  let drawn = fold rs from (slot: 0, group: 0, previous: "", svg: "") with (r, acc) =>
    let fresh = r.model != acc.previous in
    let k = acc.slot + (if fresh && acc.slot > 0 then 1 else 0) in
    let g = acc.group + (if fresh && acc.slot > 0 then 1 else 0) in
    let x = 40 + (slots - 1 - k) * 26 in
    let v = if metric == 0 then r.score else r.turns in
    let h = if metric == 0 then v * 180 / 1000 else v * 180 / 400 in
    (slot: k + 1, group: g, previous: r.model, svg: acc.svg
      ++ "<rect class=\"m" ++ show((groups - 1 - g) % 3) ++ "\" x=\"" ++ show(x) ++ "\" y=\"" ++ show(210 - h)
      ++ "\" width=\"20\" height=\"" ++ show(h) ++ "\"><title>" ++ escape(short(r.model)) ++ ", epoch " ++ show(r.epoch) ++ ": "
      ++ (if metric == 0 then pct(v) else tenths(v) ++ " turns") ++ "</title></rect>"
      ++ "<text class=\"tick\" x=\"" ++ show(x + 10) ++ "\" y=\"226\">" ++ show(r.epoch) ++ "</text>") in
  let width = 60 + slots * 26 in
  "<svg viewBox=\"0 0 " ++ show(width) ++ " 236\" width=\"" ++ show(width) ++ "\" height=\"236\" role=\"img\">"
  ++ "<line class=\"axis\" x1=\"30\" y1=\"210\" x2=\"" ++ show(width - 10) ++ "\" y2=\"210\"/>"
  ++ "<text class=\"tick\" x=\"26\" y=\"34\" text-anchor=\"end\">" ++ (if metric == 0 then "100%" else "40") ++ "</text>"
  ++ "<text class=\"tick\" x=\"26\" y=\"212\" text-anchor=\"end\">0</text>"
  ++ drawn.svg ++ "</svg>".

// Each model's colour, as llm_chart picks it: groups numbered from the first model.
fn llm_legend(rs: list<ModelRow>) =
  let groups = (fold rs from (count: 0, previous: "") with (row, acc) =>
    (count: acc.count + (if row.model != acc.previous then 1 else 0), previous: row.model)).count in
  (fold rs from (index: 0, previous: "", html: "") with (row, acc) =>
    if row.model == acc.previous then acc
    else (index: acc.index + 1, previous: row.model,
          html: "<span class=\"sw m" ++ show((groups - 1 - acc.index) % 3) ++ "\"></span>"
            ++ escape(short(row.model)) ++ acc.html)).html.

fn llm_table(rs: list<ModelRow>) =
  join(fold rs from nil<str> with (r, acc) =>
    ("<tr><td>" ++ escape(short(r.model)) ++ "</td><td class=\"num\">" ++ show(r.epoch) ++ "</td><td>" ++ escape(r.label)
     ++ "</td><td class=\"num strong\">" ++ pct(r.solve) ++ "</td><td class=\"num\">" ++ pct(r.score)
     ++ "</td><td class=\"num\">" ++ pct(r.proved) ++ "</td><td class=\"num\">" ++ tenths(r.turns)
     ++ "</td><td class=\"num\">" ++ dollars(r.cost) ++ "</td><td class=\"num\">" ++ minutes(r.secs)
     ++ "</td></tr>") :: acc).

fn llm_page(rs: list<ModelRow>) =
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
  ++ "<title>small models · outcome-lang</title><style>" ++ css() ++ "</style></head><body><main>"
  ++ "<header><p class=\"sub\"><a href=\"/\">← optimization epochs</a></p><h1>Small models writing ol</h1>"
  ++ "<p class=\"sub\">Each epoch changes the language or its docs, then gives small models docs/language.md and three tasks "
  ++ "(bookmarks, polls, and a held-out inventory API), three tries each, scored by hidden tests. "
  ++ "A task is solved when the program proves under <code>ol check --strict</code> and passes every test.</p></header>"
  ++ (if (fold rs from 0 with (r, k) => k + 1) == 0
      then "<div class=\"card\"><div class=\"k\">No results yet</div><div class=\"note\">The first epoch is still running; "
        ++ "results appear here as each run finishes (bench/llm/post_tracker.py).</div></div>"
      else "<h2>Mean hidden-test score</h2><div class=\"legend\">" ++ llm_legend(rs) ++ " · bars numbered by epoch</div>"
        ++ "<div class=\"chart\">" ++ llm_chart(rs, 0) ++ "</div>"
        ++ "<h2>Median turns to a proved program (lower is better; 40 means never)</h2><div class=\"legend\">" ++ llm_legend(rs) ++ "</div>"
        ++ "<div class=\"chart\">" ++ llm_chart(rs, 1) ++ "</div>")
  ++ "<h2>Results</h2><div class=\"scroll\"><table><thead><tr><th>model</th><th>#</th><th>change</th><th>solved</th>"
  ++ "<th>score</th><th>proved</th><th>turns to proved</th><th>cost / run</th><th>time / run</th></tr></thead><tbody>"
  ++ llm_table(rs) ++ "</tbody></table></div>"
  ++ "<p class=\"foot\">Runs, transcripts and the programs the models wrote are in bench/llm/runs/.</p>"
  ++ "</main></body></html>".

response(rid, 200, "text/html; charset=utf-8", llm_page(rs)) :- request(rid, "GET", "/llm"), llm_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", llm_page(nil<ModelRow>)) :-
  request(rid, "GET", "/llm"), not llm_rows(rid, _).

// ---------- style ----------

fn css() = "
:root{--bg:#f6f5f1;--card:#fff;--ink:#1d1d1b;--muted:#7d7a72;--line:#e7e4dc;--a:#2f6f4f;--b:#c9852b;--warn:#b4452f}
@media (prefers-color-scheme:dark){:root{--bg:#141413;--card:#1e1e1c;--ink:#ecebe6;--muted:#8d8a82;--line:#2c2b28;--a:#7cc39b;--b:#e3a55a;--warn:#e07a62}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 ui-sans-serif,system-ui,-apple-system,sans-serif}
main{max-width:980px;margin:6vh auto;padding:0 16px}
h1{font:600 36px/1.1 ui-serif,Georgia,serif;letter-spacing:-.02em;margin:0}
h2{font-size:15px;margin:32px 0 10px}
.sub{color:var(--muted);margin:.5em 0 1.4em}
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:12px}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.card .k{color:var(--muted);font-size:13px}
.card .v{font:600 26px/1.3 ui-sans-serif,system-ui,sans-serif;font-variant-numeric:tabular-nums}
.card .note{font-size:13px;color:var(--muted)}
.card.warn{border-color:var(--warn)}.card.warn .v,.card.warn .note{color:var(--warn)}
.chart{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:12px;overflow-x:auto}
.chart svg{display:block}
.b10{fill:var(--a)}.b1000{fill:var(--b)}
.axis{stroke:var(--line)}
.tick{fill:var(--muted);font-size:11px;text-anchor:middle}
.legend{color:var(--muted);font-size:13px;margin-bottom:8px}
.sw{display:inline-block;width:10px;height:10px;border-radius:2px;margin:0 4px 0 10px;vertical-align:-1px}
.sw.b10{background:var(--a)}.sw.b1000{background:var(--b)}
.scroll{overflow-x:auto;background:var(--card);border:1px solid var(--line);border-radius:12px}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{padding:8px 12px;border-top:1px solid var(--line);text-align:left;white-space:nowrap}
thead th{border-top:0;color:var(--muted);font-weight:500;font-size:13px}
.num{text-align:right;font-variant-numeric:tabular-nums}
.strong{font-weight:600}
.pill{font-size:12px;padding:2px 8px;border-radius:999px;border:1px solid var(--line)}
.pill.up{color:var(--a);border-color:var(--a)}
.pill.stall{color:var(--warn);border-color:var(--warn)}
.pill.base{color:var(--muted)}
.foot{color:var(--muted);font-size:13px;margin-top:12px}
.two{display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:16px}
h2.section{font:600 22px/1.2 ui-serif,Georgia,serif;margin-top:44px}
.m0{fill:var(--a)}.m1{fill:var(--b)}.m2{fill:var(--c)}
.sw.m0{background:var(--a)}.sw.m1{background:var(--b)}.sw.m2{background:var(--c)}
a{color:var(--a)}
:root{--c:#5b6fc7}
@media (prefers-color-scheme:dark){:root{--c:#93a3ea}}
".
