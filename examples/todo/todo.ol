// A todo list, written as outcomes.
//
// Every HTTP request is one tick. The rules below say what must be true of the
// response and of the next state; the verified core works out how. What is true
// of a relation (its key, its properties, how long its facts last) is written in
// a block after it.

use "std/text.ol".

// Routes below prove that every request gets exactly one reply.
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
// The page is html: built from the program's own text, text(s) (escaped) and
// raw(s) (trusted), so a title can only reach it escaped. Forgetting text(...)
// around one is a type error.
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
  always status == 200 || status == 400 || status == 404 || status == 405.
}
output redirect(rid: int, location: str) {
  always location == "/".
}

// Decode a submitted title once, at the route boundary. State stores its string.
refine Title = str where visible(value) > 0 && len(value) <= 200.

state  todo(id: int, title: str, done: bool) {
  key id.
  always title != "" && len(title) <= 200.
  // Across ticks: a todo's title never changes, and a new todo's title is
  // exactly what was submitted, by the request that names it.
  always next todo(id, title, _) || form(id, "title", title).
  // A todo stays until a rule deletes it. When one tick both updates and
  // deletes a todo, deletion wins. This is an explicit conflict policy,
  // not an ordering of the rules.
  keep.
  prefer delete.
  init (1, "Formalize the core calculus in Rocq", true).
  init (2, "Prove that every tick terminates", true).
  init (3, "Prove the server answers every request exactly once", true).
  init (4, "Spin up a web app", false).
}

// ---------- reading ----------

fn row(id: int, title: str, done: bool) =
  "<li class=\"" ++ (if done then "done" else "open") ++ "\">"
  ++ "<form method=\"post\" action=\"/toggle/" ++ text(show(id)) ++ "\">"
  ++ "<button class=\"check\" aria-label=\"Toggle\">" ++ (if done then "✓" else "") ++ "</button></form>"
  ++ "<span class=\"title\">" ++ text(title) ++ "</span>"
  ++ "<form method=\"post\" action=\"/delete/" ++ text(show(id)) ++ "\">"
  ++ "<button class=\"del\" aria-label=\"Delete\">×</button></form></li>".

// Records keep the sort key first and give each remaining field a name.
// collect sorts by the record's fields, so rows appear in id order.
type TodoRow = (id: int, done: bool, body: html).
view items(rid: int, rows: list<TodoRow>)
items(rid, collect((id: id, done: done, body: row(id, title, done)))) :-
  home(rid), todo(id, title, done).

fn count_open(rows: list<TodoRow>) =
  fold rows from 0 with (row, count) => if row.done then count else count + 1.

fn render(rows: list<TodoRow>) =
  join(fold rows from nil<html> with (row, rendered) => row.body :: rendered).

fn page(rows: list<TodoRow>) =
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

// ---------- routes: decoded inputs, changes, and replies together ----------

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", page(rows)) :- items(rid, rows).
  // An aggregate over no rows produces no fact, not an empty list.
  response(rid, 200, "text/html; charset=utf-8", page(nil<TodoRow>)) :- not items(rid, _).
}

// rid is the unique id of the request that creates the todo.
route POST "/add" form(title: Title) {
  // Retain the raw form witness for the across-tick provenance property.
  add todo(rid, title.value, false) :- form(rid, "title", title.value).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "a title is 1 to 200 bytes").
}

route POST "/toggle/{id: int}" as toggling {
  update todo(id, title, !done) :- todo(id, title, done).
  redirect(rid, "/").
  bad: response(rid, 404, "text/plain; charset=utf-8", "invalid todo id").
}

route POST "/delete/{id: int}" {
  delete todo(id: id, ..).
  redirect(rid, "/").
  bad: response(rid, 404, "text/plain; charset=utf-8", "invalid todo id").
}

route POST "/clear" {
  delete todo(id: id, ..) :- todo(id: id, done: true, ..).
  redirect(rid, "/").
}

view unsupported_method(rid: int)
unsupported_method(rid) :- request(rid, method, _), method != "GET", method != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found") :- not unsupported_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unsupported_method(rid).
}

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
