// Process ports: hand work to an external process and validate its replies.
//
// POST /notes with text=... stores the note and sends it to wordcount.py.
// The count returns on a later tick as counted(rid, id, words), checked
// against the input contract below; if the process stalls or breaks its
// contract, the note is marked uncounted within 10 seconds on the clock.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
input  clock(rid: int)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

extern counter = "python3 wordcount.py".
output count(rid: int, id: int, text: str) to counter
input  counted(rid: int, id: int, words: int) from counter

// Checked on entry by Platform.inputs_of; downstream rules may rely on it.
always counted(rid, id, words) => words >= 0 && words <= 100000.

refine NoteText = str where len(value) > 0 && len(value) <= 2000.

state note(id: int, text: str) {
  key id.
  keep.
}
state words(id: int, n: int) {
  key id.
  keep.
  always n >= 0 && n <= 100000.
}
state waiting(id: int, since: int) {
  key id.
  always since >= 0.
}
state uncounted(id: int) {
  key id.
  keep.
}

view now(t: int)
now(t) :- time(_, t), t >= 0.
view late(id: int)
late(id) :- clock(r), time(r, t), waiting(id, s), t >= s + 10000.
view answered(id: int)
answered(id) :- counted(_, id, _), waiting(id, _).

// Explicit next rules keep the original since timestamp visible to the prover.
next waiting(rid, t) :- posted(rid, _), now(t), not waiting(rid, _).
next waiting(id, since) :- waiting(id, since), not late(id), not answered(id).
add words(id, n) :- counted(_, id, n), waiting(id, _).
add uncounted(id) :- late(id), not answered(id).

eventually waiting(id, s) => words(id, _) || uncounted(id) by s + 10000 on clock.

// ---------- routes ----------

route POST "/notes" form(text: NoteText) as posted {
  upsert note(rid, text.value).
  count(rid, rid, text.value).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "text is required (up to 2000 bytes)\n").
}

type NoteRow = (id: int, body: html).
view line(rid: int, id: int, body: html)
line(rid, id, "<li>" ++ text(t) ++ " <small>(" ++ text(show(n)) ++ " words)</small></li>") :-
  home(rid), note(id, t), words(id, n).
line(rid, id, "<li>" ++ text(t) ++ "</li>") :-
  home(rid), note(id, t), not words(id, _), not uncounted(id).
line(rid, id, "<li>" ++ text(t) ++ " <small>(not counted)</small></li>") :-
  home(rid), note(id, t), not words(id, _), uncounted(id).

view page_rows(rid: int, items: list<NoteRow>)
page_rows(rid, collect((id: id, body: body))) :- line(rid, id, body).

fn render(items: list<NoteRow>) =
  "<!doctype html><title>notes</title><h1>notes</h1>"
  ++ "<form method=post action=/notes><input name=text><button>add</button></form><ul>"
  ++ join(fold items from nil<html> with (x, acc) => x.body :: acc) ++ "</ul>".

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", render(items))         :- page_rows(rid, items).
  response(rid, 200, "text/html; charset=utf-8", render(nil<NoteRow>)) :- not page_rows(rid, _).
}

view bad_method(rid: int)
bad_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found\n")          :- not bad_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed\n") :- bad_method(rid).
}
