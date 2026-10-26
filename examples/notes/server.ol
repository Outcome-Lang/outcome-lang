input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

// A note's text: checked where a note is made, and then proved of every note.
refine Text = str where length(value) > 0 && length(value) <= 280.
state note(id: int, text: Text, pinned: bool)
key note(id).
keep note.

// Each route is a view of the requests it decodes: home(rid), create(rid, text),
// pin(rid, id), remove(rid, id). A request of a route's shape whose values do not
// decode is create#bad(rid) (and so on); a request of no route's shape is unrouted(rid).
// The compiler proves each of them gets a reply.
route GET "/" => home.
route POST "/notes" form(text: Text) => create.
route POST "/notes/{id: int}/pin" => pin.
route POST "/notes/{id: int}/delete" => remove.

fn page(rows: list<(int, str)>) =
  "<!doctype html><title>notes</title><ul>" ++ join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++ "</ul>"
  ++ '<form method="post" action="/notes"><input name="text"><button>add</button></form>'.

// GET /: a collect has no fact when there is nothing to collect, so the empty page is
// its own rule.
view rows(rid: int, rows: list<(int, str)>)
rows(rid, collect((id, "<li>" ++ escape(t.value) ++ (if p then " (pinned)" else "") ++ "</li>"))) :-
  home(rid), note(id, t, p).
response(rid, 200, "text/html; charset=utf-8", page(rs)) :- home(rid), rows(rid, rs).
response(rid, 200, "text/html; charset=utf-8", page(nil<(int, str)>)) :- home(rid), not rows(rid, _).

// POST /notes: the new note's id is the request's id, which no note has yet.
add note(rid, t, false) :- create(rid, t).
redirect(rid, "/") :- create(rid, _).
response(rid, 400, "text/plain; charset=utf-8", "invalid note") :- create#bad(rid).

// POST /notes/ID/pin and /notes/ID/delete
update note(id, t, !p) :- pin(_, id), note(id, t, p).
redirect(rid, "/") :- pin(rid, id), note(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such note") :- pin(rid, id), not note(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such note") :- pin#bad(rid).

delete note(id, _, _) :- remove(_, id).
redirect(rid, "/") :- remove(rid, id), note(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such note") :- remove(rid, id), not note(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such note") :- remove#bad(rid).

// Anything else: 404, or 405 for a method no route uses. The method test is a view, read
// once with not and once without, so the checker sees the two rules never meet.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
