// Epoch tracker: sorted records, chronological right folds, and record updates.
//
// POST /epoch                           records a run (times in ns)
// POST /score/N/GEO                     records a suite score (hundredths)
// POST /result/N/BENCH/OL/RUST          records one benchmark row
// POST /llm-epoch & POST /llm-result    records model evaluation rows
// GET  /, GET /status, GET /llm         renders history, one-line status, and model scores

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).
}
input  form(rid: int, key: str, value: str)
input  segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

state epoch(n: int, label: str, get10: int, get100: int, get1000: int, post1000: int) {
  key n.
  keep.
}
state score(n: int, geo: int) {
  key n.
  keep.
}
state result(n: int, bench: str, ol: int, rust: int) {
  key n, bench.
  keep.
}
state llm_epoch(n: int, label: str) {
  key n.
  keep.
}
state llm_result(n: int, model: str, solve: int, score: int, proved: int, turns: int, cost: int, secs: int) {
  key n, model.
  keep.
}

fn rust10()      = 270.
fn rust1000()    = 30200.
fn stall_pct()   = 5.
fn stall_limit() = 3.

// ---------- recording ----------

upsert epoch(n, l, a, b, c, d) :-
  request(rid, "POST", "/epoch"),
  form(rid, "n", sn), form(rid, "label", l),
  form(rid, "get10", sa), form(rid, "get100", sb), form(rid, "get1000", sc), form(rid, "post1000", sd),
  some(n) = int(sn), some(a) = int(sa), some(b) = int(sb), some(c) = int(sc), some(d) = int(sd).

upsert score(n, g) :-
  request(rid, "POST", _), segment(rid, 0, "score"), segment(rid, 1, sn), segment(rid, 2, sg),
  some(n) = int(sn), some(g) = int(sg).

upsert result(n, b, o, r) :-
  request(rid, "POST", _), segment(rid, 0, "result"), segment(rid, 1, sn), segment(rid, 2, b),
  segment(rid, 3, so), segment(rid, 4, sr),
  some(n) = int(sn), some(o) = int(so), some(r) = int(sr).

upsert llm_epoch(n, l) :-
  request(rid, "POST", "/llm-epoch"), form(rid, "n", sn), form(rid, "label", l), some(n) = int(sn).

upsert llm_result(n, m, a, b, c, d, e, f) :-
  request(rid, "POST", "/llm-result"), form(rid, "n", sn), form(rid, "model", m),
  form(rid, "solve", sa), form(rid, "score", sb), form(rid, "proved", sc), form(rid, "turns", sd),
  form(rid, "cost", se), form(rid, "secs", sf),
  some(n) = int(sn), some(a) = int(sa), some(b) = int(sb), some(c) = int(sc), some(d) = int(sd),
  some(e) = int(se), some(f) = int(sf).

redirect(rid, "/") :- request(rid, "POST", _).

// ---------- formatting ----------

fn two(x: int) = if x < 10 then "0" ++ show(x) else show(x).
fn over(a: int, b: int) = if b == 0 then 0 else a / b.
fn speedup(base: int, cur: int) = over(base * 100, cur).
fn ratio(x: int) = show(x / 100) ++ "." ++ two(x % 100) ++ "×".
fn dur(ns: int) =
  if ns >= 1000000 then show(ns / 1000000) ++ "." ++ show((ns % 1000000) / 100000) ++ " ms"
  else show(ns / 1000) ++ "." ++ show((ns % 1000) / 100) ++ " µs".
fn pct(permille: int) = show(permille / 10) ++ "%".
fn tenths(x: int) = show(x / 10) ++ "." ++ show(x % 10).
fn dollars(milli: int) =
  "$" ++ show(milli / 1000) ++ "."
  ++ (if milli % 1000 < 10 then "00" else if milli % 1000 < 100 then "0" else "")
  ++ show(milli % 1000).
fn minutes(s: int) = if s < 60 then show(s) ++ " s" else show(s / 60) ++ " min".

// Strip vendor prefix: everything after the last "/".
fn short(model: str) =
  (fold chars(model) from (found: false, name: "") with (ch, acc) =>
    if acc.found then acc
    else if ch == "/" then acc with (found: true)
    else acc with (name: ch ++ acc.name)).name.

// ---------- chronological epoch folds ----------

// collect sorts records lexicographically; putting order = -n first makes
// right-folds visit the oldest epoch first while building newest-first tables.
type EpochRow = (order: int, n: int, label: str, get10: int, get100: int, get1000: int, post1000: int).
type ScoreRow = (order: int, n: int, geo: int).
type BenchRow = (bench: str, body: html).

view history(rid: int, es: list<EpochRow>)
history(rid, collect((order: 0 - n, n: n, label: l, get10: a, get100: b, get1000: c, post1000: d))) :-
  request(rid, "GET", _), epoch(n, l, a, b, c, d).

view scores(rid: int, ss: list<ScoreRow>)
scores(rid, collect((order: 0 - n, n: n, geo: g))) :- request(rid, "GET", _), score(n, g).

view latest(rid: int, n: int)
latest(rid, max(n)) :- request(rid, "GET", _), score(n, _).

view bench_rows(rid: int, rows: list<BenchRow>)
bench_rows(rid, collect((bench: b, body:
  "<tr><td>" ++ text(b) ++ "</td><td class=\"num\">" ++ text(dur(o)) ++ "</td><td class=\"num\">"
  ++ text(dur(r)) ++ "</td><td class=\"num strong\">" ++ text(show(over(o, if r == 0 then 1 else r))) ++ "×</td></tr>"))) :-
  latest(rid, n), result(n, b, o, r).

fn base1000(es: list<EpochRow>) = fold es from 0 with (e, b) => if b == 0 then e.get1000 else b.
fn len_es(es: list<EpochRow>) = fold es from 0 with (_, k) => k + 1.

fn walk(es: list<EpochRow>) =
  let b1000 = base1000(es) in
  fold es from (best: 0, streak: 0, rows: raw("")) with (e, acc) =>
    let first = acc.best == 0 in
    let improved = first || e.get1000 * 100 < acc.best * (100 - stall_pct()) in
    let streak = if improved then 0 else acc.streak + 1 in
    let status =
      if first then raw("<span class=\"pill base\">baseline</span>")
      else if improved then "<span class=\"pill up\">−" ++ text(show((acc.best - e.get1000) * 100 / acc.best)) ++ "%</span>"
      else "<span class=\"pill stall\">stall " ++ text(show(streak)) ++ "</span>" in
    let row =
      "<tr><td class=\"num\">" ++ text(show(e.n)) ++ "</td><td>" ++ text(e.label) ++ "</td>"
      ++ "<td class=\"num\">" ++ text(dur(e.get10)) ++ "</td><td class=\"num\">" ++ text(dur(e.get100)) ++ "</td>"
      ++ "<td class=\"num strong\">" ++ text(dur(e.get1000)) ++ "</td><td class=\"num\">" ++ text(dur(e.post1000)) ++ "</td>"
      ++ "<td class=\"num\">" ++ text(ratio(speedup(b1000, e.get1000))) ++ "</td>"
      ++ "<td class=\"num\">" ++ text(show(e.get10 / rust10())) ++ "× / " ++ text(show(e.get1000 / rust1000())) ++ "×</td>"
      ++ "<td>" ++ status ++ "</td></tr>" in
    (best: if first || e.get1000 < acc.best then e.get1000 else acc.best,
     streak: streak, rows: row ++ acc.rows).

fn walk_scores(ss: list<ScoreRow>) =
  fold ss from (best: 0, streak: 0, rows: raw(""), baseline: 0) with (e, acc) =>
    let first = acc.best == 0 in
    let base = if first then e.geo else acc.baseline in
    let improved = first || e.geo * 100 < acc.best * (100 - stall_pct()) in
    let streak = if improved then 0 else acc.streak + 1 in
    let status =
      if first then raw("<span class=\"pill base\">baseline</span>")
      else if improved then "<span class=\"pill up\">−" ++ text(show((acc.best - e.geo) * 100 / acc.best)) ++ "%</span>"
      else "<span class=\"pill stall\">stall " ++ text(show(streak)) ++ "</span>" in
    let row = "<tr><td class=\"num\">" ++ text(show(e.n)) ++ "</td><td class=\"num strong\">" ++ text(ratio(e.geo))
      ++ "</td><td class=\"num\">" ++ text(ratio(over(base * 100, e.geo))) ++ "</td><td>" ++ status ++ "</td></tr>" in
    (best: if first || e.geo < acc.best then e.geo else acc.best,
     streak: streak, rows: row ++ acc.rows, baseline: base).

fn suite_section(ss: list<ScoreRow>, rows: list<BenchRow>) =
  let w = walk_scores(ss) in
  let paused = w.streak >= stall_limit() in
  "<section class=\"cards\">"
  ++ "<div class=\"card\"><div class=\"k\">suite: ol / Rust</div><div class=\"v\">" ++ text(ratio(w.best)) ++ "</div></div>"
  ++ "<div class=\"card\"><div class=\"k\">suite speedup</div><div class=\"v\">" ++ text(ratio(over(w.baseline * 100, w.best))) ++ "</div></div>"
  ++ "<div class=\"card " ++ (if paused then "warn" else "ok") ++ "\"><div class=\"k\">suite stalls</div><div class=\"v\">"
  ++ text(show(w.streak)) ++ " / " ++ text(show(stall_limit())) ++ "</div></div></section>"
  ++ "<div class=\"two\"><div><h2>Suite epochs</h2><div class=\"scroll\"><table><thead><tr><th>#</th><th>ol / Rust</th><th>speedup</th><th></th></tr></thead><tbody>"
  ++ w.rows ++ "</tbody></table></div></div>"
  ++ "<div><h2>Latest epoch</h2><div class=\"scroll\"><table><thead><tr><th>benchmark</th><th>ol</th><th>Rust</th><th>ol / Rust</th></tr></thead><tbody>"
  ++ join(fold rows from nil<html> with (r, acc) => r.body :: acc) ++ "</tbody></table></div></div></div>".

fn shell(title: str, body: html) =
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"><title>"
  ++ text(title) ++ "</title><style>" ++ raw(css()) ++ "</style></head><body><main>"
  ++ body ++ "</main></body></html>".

fn page(es: list<EpochRow>, suite: html) =
  let w = walk(es) in
  shell("epochs · outcome-lang",
    "<header><p class=\"sub\"><a href=\"/llm\">model scores →</a></p><h1>Optimization epochs</h1></header>"
    ++ suite
    ++ "<section class=\"cards\">"
    ++ "<div class=\"card\"><div class=\"k\">best GET (1000)</div><div class=\"v\">" ++ text(dur(w.best)) ++ "</div></div>"
    ++ "<div class=\"card\"><div class=\"k\">speedup</div><div class=\"v\">" ++ text(ratio(speedup(base1000(es), w.best))) ++ "</div></div>"
    ++ "<div class=\"card\"><div class=\"k\">vs Rust</div><div class=\"v\">" ++ text(show(w.best / rust1000())) ++ "×</div></div>"
    ++ "</section><h2>Epochs</h2><div class=\"scroll\"><table><thead><tr>"
    ++ "<th>#</th><th>change</th><th>GET 10</th><th>GET 100</th><th>GET 1000</th><th>POST 1000</th><th>speedup</th><th>vs Rust</th><th></th>"
    ++ "</tr></thead><tbody>" ++ w.rows ++ "</tbody></table></div>").

// ---------- model results (/llm) ----------

type ModelRow = (model: str, epoch: int, label: str, solve: int, score: int, proved: int, turns: int, cost: int, secs: int).
view llm_rows(rid: int, rs: list<ModelRow>)
llm_rows(rid, collect((model: m, epoch: n, label: l, solve: a, score: b, proved: c, turns: d, cost: e, secs: f))) :-
  request(rid, "GET", "/llm"), llm_result(n, m, a, b, c, d, e, f), llm_epoch(n, l).

fn llm_table(rs: list<ModelRow>) =
  join(fold rs from nil<html> with (r, acc) =>
    ("<tr><td>" ++ text(short(r.model)) ++ "</td><td class=\"num\">" ++ text(show(r.epoch))
     ++ "</td><td>" ++ text(r.label) ++ "</td><td class=\"num strong\">" ++ text(pct(r.solve))
     ++ "</td><td class=\"num\">" ++ text(pct(r.score)) ++ "</td><td class=\"num\">" ++ text(pct(r.proved))
     ++ "</td><td class=\"num\">" ++ text(tenths(r.turns)) ++ "</td><td class=\"num\">" ++ text(dollars(r.cost))
     ++ "</td><td class=\"num\">" ++ text(minutes(r.secs)) ++ "</td></tr>") :: acc).

fn llm_page(rs: list<ModelRow>) =
  shell("models · outcome-lang",
    "<header><p class=\"sub\"><a href=\"/\">← optimization epochs</a></p><h1>Model evaluation</h1></header>"
    ++ (if (fold rs from 0 with (_, k) => k + 1) == 0
        then raw("<div class=\"card\"><div class=\"k\">No results yet</div></div>")
        else "<div class=\"scroll\"><table><thead><tr><th>model</th><th>#</th><th>change</th><th>solved</th>"
          ++ "<th>score</th><th>proved</th><th>turns</th><th>cost</th><th>time</th></tr></thead><tbody>"
          ++ llm_table(rs) ++ "</tbody></table></div>")).

// ---------- responses ----------

response(rid, 200, "text/html; charset=utf-8", page(es, suite_section(ss, rows))) :-
  history(rid, es), request(rid, "GET", "/"), scores(rid, ss), bench_rows(rid, rows).
response(rid, 200, "text/html; charset=utf-8", page(es, suite_section(ss, nil<BenchRow>))) :-
  history(rid, es), request(rid, "GET", "/"), scores(rid, ss), not bench_rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", page(es, raw(""))) :-
  history(rid, es), request(rid, "GET", "/"), not scores(rid, _).
response(rid, 200, "text/html; charset=utf-8", shell("epochs", raw("<p>No epochs recorded yet.</p>"))) :-
  request(rid, "GET", "/"), not history(rid, _).

response(rid, 200, "text/plain; charset=utf-8",
  text("epochs=" ++ show(len_es(es)) ++ " todo_stalls=" ++ show(walk(es).streak)
       ++ " best_get1000_ns=" ++ show(walk(es).best)
       ++ " suite_stalls=" ++ show(walk_scores(ss).streak) ++ " best_suite_geo=" ++ ratio(walk_scores(ss).best) ++ "\n")) :-
  history(rid, es), request(rid, "GET", "/status"), scores(rid, ss).
response(rid, 200, "text/plain; charset=utf-8",
  text("epochs=" ++ show(len_es(es)) ++ " todo_stalls=" ++ show(walk(es).streak)
       ++ " best_get1000_ns=" ++ show(walk(es).best) ++ " suite_stalls=0 best_suite_geo=none\n")) :-
  history(rid, es), request(rid, "GET", "/status"), not scores(rid, _).
response(rid, 200, "text/plain; charset=utf-8", "epochs=0 stalls_in_a_row=0 best_get1000_ns=0\n") :-
  request(rid, "GET", "/status"), not history(rid, _).

response(rid, 200, "text/html; charset=utf-8", llm_page(rs))             :- request(rid, "GET", "/llm"), llm_rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", llm_page(nil<ModelRow>))  :- request(rid, "GET", "/llm"), not llm_rows(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found")             :- request(rid, "GET", p), p != "/", p != "/status", p != "/llm".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed")    :- request(rid, m, _), m != "GET", m != "POST".

fn css() = "
:root{--bg:#f6f5f1;--card:#fff;--ink:#1d1d1b;--muted:#7d7a72;--line:#e7e4dc;--a:#2f6f4f;--warn:#b4452f}
@media (prefers-color-scheme:dark){:root{--bg:#141413;--card:#1e1e1c;--ink:#ecebe6;--muted:#8d8a82;--line:#2c2b28;--a:#7cc39b;--warn:#e07a62}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 ui-sans-serif,system-ui,-apple-system,sans-serif}
main{max-width:960px;margin:6vh auto;padding:0 16px}
h1{font:600 34px/1.1 ui-serif,Georgia,serif;margin:0}h2{font-size:15px;margin:28px 0 10px}
.sub{color:var(--muted);margin:.4em 0 1.2em}a{color:var(--a)}
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:12px;margin:16px 0}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.card .k{color:var(--muted);font-size:13px}.card .v{font:600 24px/1.3 ui-sans-serif,sans-serif;font-variant-numeric:tabular-nums}
.card.warn{border-color:var(--warn)}.card.warn .v{color:var(--warn)}
.scroll{overflow-x:auto;background:var(--card);border:1px solid var(--line);border-radius:12px}
table{border-collapse:collapse;width:100%;font-size:14px}
th,td{padding:8px 12px;border-top:1px solid var(--line);text-align:left;white-space:nowrap}
thead th{border-top:0;color:var(--muted);font-weight:500;font-size:13px}
.num{text-align:right;font-variant-numeric:tabular-nums}.strong{font-weight:600}
.pill{font-size:12px;padding:2px 8px;border-radius:999px;border:1px solid var(--line)}
.pill.up{color:var(--a);border-color:var(--a)}.pill.stall{color:var(--warn);border-color:var(--warn)}.pill.base{color:var(--muted)}
.two{display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:16px}
".
