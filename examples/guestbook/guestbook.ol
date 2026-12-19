// A guestbook with two rate limits, both instances of one module
// (std/ratelimit.ol) rather than copies of its rules:
//
//   per_name: each name signs at most 3 times a minute;
//   overall:  the guestbook takes at most 20 entries every 10 seconds.
//
// POST /sign with name=...&text=... signs; GET / shows the entries. A
// signature over either limit gets a 429 and is not kept.

use "std/ratelimit.ol" as per_name with attempt = by_name, limit = 3, window = 60000.
use "std/ratelimit.ol" as overall  with attempt = by_all,  limit = 20, window = 10000.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

refine Name    = str where len(value) > 0 && len(value) <= 40.
refine Message = str where len(value) > 0 && len(value) <= 500.

state entry(id: int, name: str, text: str) {
  key id.
  always name != "" && len(name) <= 40 && text != "" && len(text) <= 500.
  keep.
}

// Both instances see every validated attempt; each owns its own window state.
view by_name(rid: int, key: str)
by_name(rid, name.value) :- signing(rid, name, _).
view by_all(rid: int, key: str)
by_all(rid, "all") :- signing(rid, _, _).

view accepted(rid: int, name: str, text: str)
accepted(rid, name.value, body.value) :-
  signing(rid, name, body), per_name.allowed(rid, name.value), overall.allowed(rid, "all").

add entry(rid, name, body) :- accepted(rid, name, body).

route POST "/sign" form(name: Name, text: Message) as signing {
  redirect(rid, "/") :- accepted(rid, _, _).
  response(rid, 429, "text/plain; charset=utf-8", "too many signatures; try again in a minute\n") :-
    not accepted(rid, _, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "give a name (up to 40 bytes) and a text (up to 500)\n").
}

// ---------- page ----------

type EntryRow = (id: int, body: html).
view rows(rid: int, items: list<EntryRow>)
rows(rid, collect((id: id, body: "<li><b>" ++ text(name) ++ "</b>: " ++ text(body) ++ "</li>"))) :-
  home(rid), entry(id, name, body).

fn page(items: list<EntryRow>) =
  "<!doctype html><title>guestbook</title><h1>guestbook</h1>"
  ++ "<form method=post action=/sign><input name=name placeholder=name> "
  ++ "<input name=text placeholder=message> <button>sign</button></form><ul>"
  ++ join(fold items from nil<html> with (x, acc) => x.body :: acc) ++ "</ul>".

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", page(items))           :- rows(rid, items).
  response(rid, 200, "text/html; charset=utf-8", page(nil<EntryRow>))   :- not rows(rid, _).
}

view wrong_method(rid: int)
wrong_method(rid) :- request(rid, m, p), (p == "/" && m != "GET") || (p == "/sign" && m != "POST").
otherwise {
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed\n") :- wrong_method(rid).
  response(rid, 404, "text/plain; charset=utf-8", "not found\n")          :- not wrong_method(rid).
}
