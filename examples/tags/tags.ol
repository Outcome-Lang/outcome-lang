// The live todo list (examples/todo_live) with its page written in typed tags.
//
// The server is the same. The shell below has no stylesheet for the page's
// elements: it only names the colours (--ol-...) the typed tags draw with.
// tags_client.ol draws the page.

serve client "tags_client.ol".

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid).
}
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

// ---------- the protocol ----------

from client add(title: str).
from client toggle(id: int).
from client remove(id: int).
from client clear_done().

// ---------- state ----------

state todo(id: int, title: str, done: bool) {
  share.
  key id.
  keep.
  prefer delete.
  always title != "" && len(title) <= 200.
  init (1, "Draw the page from node facts", true).
  init (2, "Prove what the page lets a user do", false).
}

// ---------- changes ----------

// All rules read the old state. keep carries untouched ids; deletion wins
// if a synthetic tick contains both a toggle and a removal of the same id.
on add(rid, _, title) {
  add todo(rid, title, false) :- title != "", len(title) <= 200.
}
on toggle(_, _, id) {
  update todo(id, title, !done) :- todo(id, title, done).
}
on remove(_, _, id) {
  delete todo(id: id, ..).
}
on clear_done(_, _) {
  delete todo(id: id, ..) :- todo(id: id, done: true, ..).
}

// ---------- the page's shell: the client program draws the rest ----------

response(rid, 200, "text/html; charset=utf-8", shell()) :- request(rid, "GET", "/").
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET".

fn shell() =
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
  ++ "<title>todo · typed tags</title><style>" ++ css() ++ "</style></head>"
  ++ "<body><div id=\"app\"></div><script src=\"/ol.js\"></script><script src=\"/ol-dom.js\"></script></body></html>".

fn css() = "
:root{--ol-text:#1d1d1b;--ol-muted:#8a877f;--ol-line:#e7e4dc;--ol-accent:#2f6f4f;--ol-surface:#fff;--bg:#f6f5f1}
@media (prefers-color-scheme:dark){:root{--ol-text:#ecebe6;--ol-muted:#8d8a82;--ol-line:#2c2b28;--ol-accent:#7cc39b;--ol-surface:#1e1e1c;--ol-on-accent:#141413;--bg:#141413}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ol-text);font:16px/1.5 ui-sans-serif,system-ui,-apple-system,sans-serif}
#app{max-width:560px;height:80vh;margin:8vh auto 0}
".
