// A guestbook with two rate limits, both instances of one module
// (std/ratelimit.ol) rather than copies of its rules:
//
//   per_name: each name signs at most 3 times a minute;
//   overall:  the guestbook takes at most 20 entries every 10 seconds.
//
// POST /sign with name=...&text=... signs; GET / shows the entries. A
// signature over either limit gets a 429 and is not kept.

use "std/ratelimit.ol" as per_name with attempt = by_name, limit = 3, window = 60000.
use "std/ratelimit.ol" as overall with attempt = by_all, limit = 20, window = 10000.

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)

state entry(id: int, name: str, text: str)
key entry(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

always entry(id, name, text) => name != "" && len(name) <= 40 && text != "" && len(text) <= 500.

view signing(rid: int, name: str, text: str)
signing(rid, n, t) :-
  request(rid, "POST", "/sign"), form(rid, "name", n), form(rid, "text", t),
  n != "", len(n) <= 40, t != "", len(t) <= 500.

// what each limit counts: signatures by name, and all of them
view by_name(rid: int, key: str)
by_name(rid, n) :- signing(rid, n, _).
view by_all(rid: int, key: str)
by_all(rid, "all") :- signing(rid, _, _).

view accepted(rid: int, name: str, text: str)
accepted(rid, n, t) :- signing(rid, n, t), per_name.allowed(rid, n), overall.allowed(rid, "all").

add entry(rid, n, t) :- accepted(rid, n, t).
keep entry.

redirect(rid, "/") :- request(rid, "POST", "/sign"), accepted(rid, _, _).
response(rid, 429, "text/plain; charset=utf-8", "too many signatures; try again in a minute\n") :-
  request(rid, "POST", "/sign"), signing(rid, _, _), not accepted(rid, _, _).
response(rid, 400, "text/plain; charset=utf-8", "give a name (up to 40 bytes) and a text (up to 500)\n") :-
  request(rid, "POST", "/sign"), not signing(rid, _, _).

// the page
view row(rid: int, id: int, h: html)
row(rid, id, "<li><b>" ++ text(n) ++ "</b>: " ++ text(t) ++ "</li>") :- request(rid, "GET", "/"), entry(id, n, t).
view rows(rid: int, items: list<(int, html)>)
rows(rid, collect((id, h))) :- row(rid, id, h).

fn page(items: list<(int, html)>) =
  "<!doctype html><title>guestbook</title><h1>guestbook</h1><form method=post action=/sign><input name=name placeholder=name> <input name=text placeholder=message> <button>sign</button></form><ul>"
  ++ join(fold items from nil<html> with (x, acc) => x.1 :: acc) ++ "</ul>".

response(rid, 200, "text/html; charset=utf-8", page(items)) :- request(rid, "GET", "/"), rows(rid, items).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, html)>)) :- request(rid, "GET", "/"), not rows(rid, _).
response(rid, 404, "text/plain", "not found\n") :- request(rid, m, p), p != "/", p != "/sign".
response(rid, 405, "text/plain", "method not allowed\n") :- request(rid, m, "/"), m != "GET".
response(rid, 405, "text/plain", "method not allowed\n") :- request(rid, m, "/sign"), m != "POST".
