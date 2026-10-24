// The todo list's page, drawn as facts.
//
// Everything on the page is a node, text or attr fact derived from this
// client's copy of the server's todos, every tick. ol-dom.js makes the DOM
// match them and reports what the user clicks and submits; this program
// decides what that means. The properties below are about what the page lets
// a user do, and are proved for every run, like the server's.

// ---------- the protocol (checked against the server's at compile time) ----------

to server add(title: str).
to server toggle(id: int).
to server remove(id: int).
to server clear_done().

// The server's todos, kept exactly in sync (theories/Replica.v), and their
// key, which `ol check` makes sure the server proves.
shared todo(id: int, title: str, done: bool)
key todo(id).

// ---------- the page ----------

input  click(rid: int, kind: str, key: int)
input  submitted(rid: int, kind: str, key: int)
input  field(rid: int, name: str, value: str)
output node(kind: str, key: int, parent: str, pkey: int, pos: int, tag: str)
output text(kind: str, key: int, value: str)
output attr(kind: str, key: int, name: str, value: str)

// ---------- what the page lets a user do: proved for every run ----------

// Only a real title is ever sent, and only todos that exist are toggled or
// removed (whatever the page reports clicking).
always add(rid, t) => t != "" && len(t) <= 200.
always toggle(rid, id) => todo(id, _, _).
always remove(rid, id) => todo(id, _, _).

// Every todo is on the page.
answers todo(id) by node(key).

// (The page's own keys are proved too: one element per (kind, key), one
// text per element, one value per attribute.)

// ---------- the page, from the copy ----------

node("main", 0, "root", 0, 0, "main").
node("heading", 0, "main", 0, 0, "h1").
text("heading", 0, "todo").
node("sub", 0, "main", 0, 1, "p").
attr("sub", 0, "class", "sub").
text("sub", 0, "drawn from facts, by a program whose properties are proved").

node("new", 0, "main", 0, 2, "form").
attr("new", 0, "class", "add").
node("title", 0, "new", 0, 0, "input").
attr("title", 0, "name", "title").
attr("title", 0, "placeholder", "What needs doing?").
attr("title", 0, "maxlength", "200").
attr("title", 0, "autocomplete", "off").
node("add", 0, "new", 0, 1, "button").
text("add", 0, "Add").

node("list", 0, "main", 0, 3, "ul").
node("row", i, "list", 0, i, "li") :- todo(i, _, _).
attr("row", i, "class", if d then "done" else "open") :- todo(i, _, d).
node("check", i, "row", i, 0, "button") :- todo(i, _, _).
attr("check", i, "class", "check") :- todo(i, _, _).
attr("check", i, "aria-label", if d then "Mark as open" else "Mark as done") :- todo(i, _, d).
text("check", i, if d then "✓" else "") :- todo(i, _, d).
node("label", i, "row", i, 1, "span") :- todo(i, _, _).
attr("label", i, "class", "title") :- todo(i, _, _).
text("label", i, t) :- todo(i, t, _).
node("del", i, "row", i, 2, "button") :- todo(i, _, _).
attr("del", i, "class", "del") :- todo(i, _, _).
attr("del", i, "aria-label", "Delete") :- todo(i, _, _).
text("del", i, "×") :- todo(i, _, _).

view open_ids(ids: list<int>)
open_ids(collect(i)) :- todo(i, _, false).
fn count(l: list<int>) = fold l from 0 with (x, n) => n + 1.

node("foot", 0, "main", 0, 4, "footer").
node("count", 0, "foot", 0, 0, "span").
text("count", 0, show(count(ids)) ++ " open") :- open_ids(ids).
text("count", 0, "nothing open") :- not open_ids(_).
node("clear", 0, "foot", 0, 1, "button").
attr("clear", 0, "class", "link").
text("clear", 0, "Clear done").

// ---------- what the user does ----------

add(rid, t) :- submitted(rid, "new", 0), field(rid, "title", t), t != "", len(t) <= 200.
toggle(rid, i) :- click(rid, "check", i), todo(i, _, _).
remove(rid, i) :- click(rid, "del", i), todo(i, _, _).
clear_done(rid) :- click(rid, "clear", 0).
