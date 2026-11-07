// A fixture for the editor's tests: routes and their blocks, newtypes,
// refinements, enums with values, results, matches by cases, records changed
// with `with`, `x in e`, limits and ownership. It compiles with `ol check`.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str)

newtype NoteId = int.
refine Title = str where len(value) > 0 && len(value) <= 80.
enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.
type point = (x: int, y: int).

fn area(s: shape) = match s with Circle(r) => 3 * r * r | Rect(w, h) => w * h | Empty => 0.
fn right(p: point) = p with (x: p.x + 1).
fn parsed(s: str) = match int(s) with none => err<int>("not a number") | some(n) => ok<str>(n).
fn describe(r: result<int, str>) = match r with ok(n) => show(n) | err(e) => e.
fn half(n: int) = match safe_div(n, 2) with none => 0 | some(h) => h.

// A note belongs to the request that made it; its tags go when it goes.
state note(id: NoteId, title: Title, pinned: bool) {
  key id.
  keep.
  limit 1000.
  prefer delete.
}
state tag(note: NoteId, tag: str) {
  key note, tag.
  keep.
  own (note) by note(id).
}

route GET "/" as home {
  response(rid, 200, 'text/plain; charset=utf-8', "notes\e[0m").
}

route POST "/notes" form(title: Title) {
  add note(NoteId(rid), title, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "a title is 1 to 80 characters").
}

route POST "/notes/{id: NoteId}/pin" {
  update note(id, t, !p) :- note(id, t, p).
  redirect(rid, "/")                                  :- note(id, _, _).
  response(rid, 404, "text/plain", "no such note")    :- not note(id, _, _).
  bad: response(rid, 400, "text/plain", "bad id").
}

route POST "/notes/{id: NoteId}/delete" {
  delete note(id, _, _).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "bad id").
}

route POST "/notes/{id: NoteId}/tag/{t: str}" {
  add tag(id, t) :- note(id, _, _), note#next(id).
  redirect(rid, "/")                                  :- note(id, _, _).
  response(rid, 404, "text/plain", "no such note")    :- not note(id, _, _).
  bad {
    response(rid, 400, "text/plain", "bad id: " ++ t) :- t != "".
    response(rid, 400, "text/plain", "bad id")        :- t == "".
  }
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}

// One fact per piece of a split, with its position.
view piece(rid: int, k: int, text: str)
piece(rid, k, s) :- home(rid), (k, s) in enumerate(split("a,b,c", ",")).
