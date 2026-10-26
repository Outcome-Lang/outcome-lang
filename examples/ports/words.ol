// Ports: work the program hands to code outside it, and gets back as events.
//
// POST /notes with text=...: the note is kept, and handed to the counter
// port (a Python process, wordcount.py) to count its words. The count comes
// back as an event of its own, a tick later, and is kept with the note.
// GET / lists the notes.

input  request(rid: int, method: str, path: str)
input  tick(rid: int)
input  time(rid: int, ms: int)
input  clock(rid: int)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

extern counter = "python3 wordcount.py".
output count(rid: int, id: int, text: str) to counter
input  counted(rid: int, id: int, words: int) from counter

// The counter's answer is let in only if it meets this (checked on entry by
// the verified Platform.inputs_of), so the rules below can rely on it.
always counted(rid, id, words) => words >= 0 && words <= 100000.

state note(id: int, text: str)
state words(id: int, n: int)
key note(id).
key words(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).
always words(id, n) => n >= 0 && n <= 100000.

// a new note, named by the tick that made it, goes to the counter too
view posted(rid: int, text: str)
posted(rid, t) :- request(rid, "POST", "/notes"), form(rid, "text", t), t != "".
next note(rid, t) :- posted(rid, t).
next note(id, t) :- note(id, t), not posted(id, _).
count(rid, rid, t) :- posted(rid, t).
redirect(rid, "/") :- request(rid, "POST", "/notes").

// the count, when it comes back, for a note that exists
next words(id, n) :- counted(_, id, n), waiting(id, _), not words(id, _).
next words(id, n) :- words(id, n).

// A note waits for its count at most 10 seconds; after that it is marked
// uncounted (the counter may be slow, or gone). Proved below: every note
// waiting for a count gets one, or is marked, by 10 s after it was posted.
state waiting(id: int, since: int)
state uncounted(id: int)
key waiting(id).
key uncounted(id).
always waiting(id, since) => since >= 0.

// the time, in milliseconds (a tick's id only names it)
view now(t: int)
now(t) :- time(_, t), t >= 0.
view late(id: int)
late(id) :- clock(r), time(r, t), waiting(id, s), t >= s + 10000.
view answered(id: int)
answered(id) :- counted(_, id, _), waiting(id, _).

next waiting(rid, t) :- posted(rid, _), now(t), not waiting(rid, _).
next waiting(id, s) :- waiting(id, s), not late(id), not answered(id).
next uncounted(id) :- late(id), not answered(id).
next uncounted(id) :- uncounted(id).

eventually waiting(id, s) => words(id, _) || uncounted(id) by s + 10000 on clock.

fn row(id: int, text: str) = "<li>" ++ escape(text) ++ "</li>".
fn counted_row(id: int, text: str, n: int) =
  "<li>" ++ escape(text) ++ " <small>(" ++ show(n) ++ " words)</small></li>".
view line(rid: int, id: int, html: str)
line(rid, id, counted_row(id, t, n)) :- request(rid, "GET", "/"), note(id, t), words(id, n).
line(rid, id, row(id, t)) :- request(rid, "GET", "/"), note(id, t), not words(id, _), not uncounted(id).
line(rid, id, "<li>" ++ escape(t) ++ " <small>(not counted)</small></li>") :-
  request(rid, "GET", "/"), note(id, t), not words(id, _), uncounted(id).
view page(rid: int, items: list<(int, str)>)
page(rid, collect((id, h))) :- line(rid, id, h).

fn render(items: list<(int, str)>) = join(fold items from nil<str> with (x, acc) => x.1 :: acc).
fn head() = "<!doctype html><title>notes</title><h1>notes</h1><form method=post action=/notes><input name=text><button>add</button></form><ul>".

response(rid, 200, "text/html; charset=utf-8", head() ++ render(items) ++ "</ul>") :- request(rid, "GET", "/"), page(rid, items).
response(rid, 200, "text/html; charset=utf-8", head() ++ "</ul>") :- request(rid, "GET", "/"), not page(rid, _).
response(rid, 404, "text/plain", "not found") :- request(rid, "GET", p), p != "/".
response(rid, 404, "text/plain", "not found") :- request(rid, "POST", p), p != "/notes".
response(rid, 405, "text/plain", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
