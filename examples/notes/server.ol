// Typed routes and refinements: the smallest complete HTTP example.
// Read the state contract, then the GET and POST blocks below.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

// A note's text: checked where a note is made, and then proved of every note.
refine Text = str where length(value) > 0 && length(value) <= 280.
state note(id: int, text: Text, pinned: bool) {
  key id.
  keep.
}

// Each route block holds the rules for the requests it decodes: rid and the
// path's and form's values are known in every rule inside it. A bad: rule is for
// a request of the route's shape whose values do not decode, and otherwise for a
// request of no route's shape. The compiler proves each request gets one reply.

type NoteRow = (id: int, body: html).

fn page(rows: list<NoteRow>) =
  "<!doctype html><title>notes</title><ul>" ++ join(fold rows from nil<html> with (r, acc) => r.body :: acc) ++ "</ul>"
  ++ '<form method="post" action="/notes"><input name="text"><button>add</button></form>'.

// The rows of the home page, one per note. home(rid) is the view of GET / requests,
// named by `as home` on the route below.
view rows(rid: int, rows: list<NoteRow>)
rows(rid, collect((id: id, body: "<li>" ++ text(t.value) ++ (if p then " (pinned)" else "") ++ "</li>"))) :-
  home(rid), note(id, t, p).

// GET /: a collect has no fact when there is nothing to collect, so the empty page
// is its own rule.
route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", page(rs))                :- rows(rid, rs).
  response(rid, 200, "text/html; charset=utf-8", page(nil<NoteRow>)) :- not rows(rid, _).
}

// The new note's id is the request's id, which no note has yet.
route POST "/notes" form(text: Text) {
  add note(rid, text, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid note").
}

route POST "/notes/{id: int}/pin" {
  update note(id, t, !p) :- note(id, t, p).
  redirect(rid, "/")                                              :- note(id, _, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such note").
}

route POST "/notes/{id: int}/delete" {
  delete note(id: id, ..).
  redirect(rid, "/")                                              :- note(id, _, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such note").
}

// Anything else: 404, or 405 for a method no route uses. The method test is a view, read
// once with not and once without, so the checker sees the two rules never meet.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found")          :- not odd_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).
}
