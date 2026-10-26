// A todo list, written as outcomes.
//
// Every HTTP request is one tick. The rules below say what must be true of the
// response and of the next state; the verified core works out how.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
// The page is html: built from the program's own text, text(s) (escaped) and
// raw(s) (trusted), so a title can only reach it escaped. Forgetting text(...)
// around one is a type error.
output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)

state  todo(id: int, title: str, done: bool)

// Outcomes, proved by the compiler like the properties below.
key todo(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

// Properties, proved by the compiler for every run.
always todo(id, title, done) => title != "" && len(title) <= 200.
always response(rid, status, ctype, body) => status == 200 || status == 404 || status == 405.
always redirect(rid, location) => location == "/".

// Across ticks: a todo's title never changes, and a new todo's title is
// exactly what was submitted, by the request that names it.
always next todo(id, title, done) => todo(id, title, _) || form(id, "title", title).

init todo(1, "Formalize the core calculus in Rocq", true).
init todo(2, "Prove that every tick terminates", true).
init todo(3, "Prove the server answers every request exactly once", true).
init todo(4, "Spin up a web app", false).

// ---------- reading ----------

fn row(id: int, title: str, done: bool) =
  "<li class=\"" ++ (if done then "done" else "open") ++ "\">"
  ++ "<form method=\"post\" action=\"/toggle/" ++ text(show(id)) ++ "\">"
  ++ "<button class=\"check\" aria-label=\"Toggle\">" ++ (if done then "✓" else "") ++ "</button></form>"
  ++ "<span class=\"title\">" ++ text(title) ++ "</span>"
  ++ "<form method=\"post\" action=\"/delete/" ++ text(show(id)) ++ "\">"
  ++ "<button class=\"del\" aria-label=\"Delete\">×</button></form></li>".

// Each row carries (id, (done, html)); collect sorts rows by id.
view items(rid: int, rows: list<(int, (bool, html))>)
items(rid, collect((id, (done, row(id, title, done))))) :-
  request(rid, "GET", "/"), todo(id, title, done).

fn count_open(rows: list<(int, (bool, html))>) =
  fold rows from 0 with (r, n) => if r.1.0 then n else n + 1.

fn render(rows: list<(int, (bool, html))>) =
  join(fold rows from nil<html> with (r, acc) => r.1.1 :: acc).

fn page(rows: list<(int, (bool, html))>) =
  let open_n = count_open(rows) in
  let total = fold rows from 0 with (r, n) => n + 1 in
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
  ++ "<title>todo · outcome-lang</title><style>" ++ raw(css()) ++ "</style></head><body><main>"
  ++ "<header><h1>todo</h1><p class=\"sub\">written as outcomes, running on a verified core</p></header>"
  ++ "<form class=\"add\" method=\"post\" action=\"/add\">"
  ++ "<input name=\"title\" placeholder=\"What needs doing?\" autofocus autocomplete=\"off\" maxlength=\"200\">"
  ++ "<button>Add</button></form>"
  ++ "<ul>" ++ render(rows) ++ "</ul>"
  ++ "<footer><span>" ++ text(show(open_n)) ++ " open · " ++ text(show(total - open_n)) ++ " done</span>"
  ++ "<form method=\"post\" action=\"/clear\"><button class=\"link\">Clear done</button></form></footer>"
  ++ "</main></body></html>".

response(rid, 200, "text/html; charset=utf-8", page(rows)) :- request(rid, "GET", "/"), items(rid, rows).

// No todos at all: there is no group to collect, so render the empty page.
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, (bool, html))>)) :-
  request(rid, "GET", "/"), not items(rid, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p), p != "/".

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

// ---------- writing ----------

// A new todo is named by the id of the request that created it (add: only
// if no todo has that id).
add todo(rid, t, false) :-
  request(rid, "POST", "/add"), form(rid, "title", t), t != "", len(t) <= 200.

// POST /toggle/<id> and POST /delete/<id>
view target(action: str, id: int)
target(a, id) :-
  request(rid, "POST", _), segment(rid, 0, a), segment(rid, 1, s),
  todo(id, _, _), s == show(id).

view cleared(id: int)
cleared(id) :- request(_, "POST", "/clear"), todo(id, _, true).

// Toggled todos flip, deleted and cleared ones go, and the rest are kept.
// (The checker cannot see that a toggle and a clear never come in one tick,
// so the program says which wins: a deleted todo is not also toggled.)
update todo(id, t, !d) :- todo(id, t, d), target("toggle", id).
delete todo(id, _, _) :- target("delete", id).
delete todo(id, _, _) :- cleared(id).
prefer delete todo.
keep todo.

redirect(rid, "/") :- request(rid, "POST", _).

// ---------- style ----------

fn css() = "
:root{--bg:#f6f5f1;--card:#fff;--ink:#1d1d1b;--muted:#8a877f;--line:#e7e4dc;--accent:#2f6f4f}
@media (prefers-color-scheme:dark){:root{--bg:#141413;--card:#1e1e1c;--ink:#ecebe6;--muted:#8d8a82;--line:#2c2b28;--accent:#7cc39b}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.5 ui-sans-serif,system-ui,-apple-system,sans-serif}
main{max-width:560px;margin:8vh auto;padding:0 16px}
h1{font:600 44px/1 ui-serif,Georgia,serif;letter-spacing:-.02em;margin:0}
.sub{color:var(--muted);margin:.5em 0 1.6em;font-size:14px}
.add{display:flex;gap:8px;margin-bottom:16px}
.add input{flex:1;min-width:0;font:inherit;padding:12px 14px;border:1px solid var(--line);border-radius:10px;background:var(--card);color:var(--ink)}
.add input:focus{outline:2px solid var(--accent);outline-offset:-1px}
.add button{font:inherit;font-weight:600;padding:0 18px;border:0;border-radius:10px;background:var(--ink);color:var(--bg);cursor:pointer}
ul{list-style:none;margin:0;padding:0;background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:hidden}
ul:empty{display:none}
li{display:flex;align-items:center;gap:12px;padding:10px 14px;border-top:1px solid var(--line)}
li:first-child{border-top:0}
li form{margin:0;display:flex}
.title{flex:1;overflow-wrap:anywhere}
.done .title{color:var(--muted);text-decoration:line-through}
.check{width:22px;height:22px;border-radius:50%;border:1.5px solid var(--muted);background:none;color:var(--accent);font-size:13px;cursor:pointer;padding:0;line-height:1}
.done .check{border-color:var(--accent)}
.del{border:0;background:none;color:var(--muted);font-size:20px;line-height:1;cursor:pointer;padding:0 2px}
@media (hover:hover){.del{opacity:0;transition:opacity .15s}li:hover .del,.del:focus{opacity:1}}
footer{display:flex;justify-content:space-between;align-items:center;color:var(--muted);font-size:14px;margin-top:12px;padding:0 4px}
footer form{margin:0}
.link{border:0;background:none;color:var(--muted);font:inherit;cursor:pointer;text-decoration:underline;padding:0}
".
