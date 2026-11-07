// Notes: the server LANGUAGE.md's "Writing a server" section walks through.
//
//   GET  /                    every note, newest last, and a form to add one
//   GET  /notes/ID            one note, 404 if there is none
//   POST /notes               text=...: 1 to 280 characters, else 400
//   POST /notes/ID/pin        pin or unpin a note, 404 if there is none
//   POST /notes/ID/delete     delete a note, 404 if there is none
//   anything else             404 (other methods 405)

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

state note(id: int, text: str, pinned: bool)

key note(id).
always note(id, text, pinned) => text != "" && len(text) <= 280.

// ---------- replies ----------

// Every reply is a fact of one of two views, keyed by the request: a page or an error
// (reply), or a redirect (go). A request neither covers gets a 404. With this shape,
// `answers` is proved at once, and `key response(rid)` comes down to `key reply(rid)`.
view reply(rid: int, status: int, body: str)
view go(rid: int, location: str)
key reply(rid).
key go(rid).
key response(rid).
answers request(rid) by response(rid) || redirect(rid).

fn ctype(status: int) = if status == 200 then "text/html; charset=utf-8" else "text/plain; charset=utf-8".
response(rid, s, ctype(s), b) :- reply(rid, s, b), not go(rid, _).
redirect(rid, l) :- go(rid, l).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, _, _), not reply(rid, _, _), not go(rid, _).

reply(rid, 405, "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".

// ---------- pages ----------

fn html(body: str) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>notes</title></head><body>" ++ body ++ "</body></html>".

fn item(id: int, text: str, pinned: bool) =
  "<li>" ++ (if pinned then "📌 " else "") ++ "<a href=\"/notes/" ++ show(id) ++ "\">" ++ escape(text) ++ "</a>"
  ++ "<form method=\"post\" action=\"/notes/" ++ show(id) ++ "/pin\"><button>" ++ (if pinned then "unpin" else "pin") ++ "</button></form>"
  ++ "<form method=\"post\" action=\"/notes/" ++ show(id) ++ "/delete\"><button>delete</button></form></li>".

// GET /: no segments. collect gives each request one list, sorted by id.
view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, item(id, t, p)))) :-
  request(rid, "GET", _), not segment(rid, 0, _), note(id, t, p).

fn home(rows: list<(int, str)>) =
  let n = fold rows from 0 with (r, k) => k + 1 in
  html("<h1>" ++ show(n) ++ " notes</h1><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
    ++ "<form method=\"post\" action=\"/notes\"><input name=\"text\"><button>add</button></form>").

reply(rid, 200, home(rows)) :- request(rid, "GET", _), not segment(rid, 0, _), items(rid, rows).
reply(rid, 200, home(nil<(int, str)>)) :- request(rid, "GET", _), not segment(rid, 0, _), not items(rid, _).

// GET /notes/ID: the note whose id the path names. A missing note has no reply: 404.
reply(rid, 200, html("<h1>" ++ escape(t) ++ "</h1>")) :-
  request(rid, "GET", _), segment(rid, 0, "notes"), segment(rid, 1, s), not segment(rid, 2, _),
  id = int(s), note(id, t, _).

// ---------- adding ----------

// A new note is named by the id of the request that adds it.
view added(rid: int, text: str)
added(rid, t) :-
  request(rid, "POST", _), segment(rid, 0, "notes"), not segment(rid, 1, _),
  form(rid, "text", t), t != "", len(t) <= 280.

go(rid, "/") :- request(rid, "POST", _), segment(rid, 0, "notes"), not segment(rid, 1, _), added(rid, _).
reply(rid, 400, "invalid note") :-
  request(rid, "POST", _), segment(rid, 0, "notes"), not segment(rid, 1, _), not added(rid, _).

// ---------- pinning and deleting ----------

view pinned(id: int)
pinned(id) :-
  request(rid, "POST", _), segment(rid, 0, "notes"), segment(rid, 1, s), segment(rid, 2, "pin"),
  not segment(rid, 3, _), id = int(s), note(id, _, _).

view deleted(id: int)
deleted(id) :-
  request(rid, "POST", _), segment(rid, 0, "notes"), segment(rid, 1, s), segment(rid, 2, "delete"),
  not segment(rid, 3, _), id = int(s), note(id, _, _).

// Each rule names its route again: a rule that reads a view sees only its columns.
go(rid, "/") :-
  request(rid, "POST", _), segment(rid, 0, "notes"), segment(rid, 1, s), segment(rid, 2, a),
  not segment(rid, 3, _), a == "pin" || a == "delete", id = int(s), note(id, _, _).

// ---------- the next state ----------

next note(rid, t, false) :- added(rid, t), not note(rid, _, _).
next note(id, t, !p) :- note(id, t, p), pinned(id).
next note(id, t, p) :- note(id, t, p), not pinned(id), not deleted(id).
