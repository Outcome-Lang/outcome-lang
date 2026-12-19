// Notes for several users, with sessions: each user sees only their own
// notes, and nothing changes anyone else's. Both are proved below.
//
// Signing in is by name only (there is no password, so anyone can sign in as
// anyone): the example is about sessions and what a session may see, not
// about checking who someone is. A session is a random token (random(rid,
// hex): 128 bits the platform draws for each request) kept in a cookie.

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).
}
input  form(rid: int, key: str, value: str)
input  cookie(rid: int, name: str, value: str)
input  random(rid: int, hex: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)
output response_header(rid: int, name: str, value: str)

state session(token: str, user: str) {
  key token.
  keep.
  always len(token) == 32 && user != "" && len(user) <= 32.
}
state note(id: int, owner: str, text: str) {
  key id.
  keep.
  always owner != "" && text != "" && len(text) <= 500.
  // A note never changes owner or text, and a new one is its writer's.
  always next note(id, owner, text) || written(id, owner, text).
}

// ---------- who is asking ----------

// The user of a request: the session its cookie names, if any.
view viewer(rid: int, user: str) {
  key rid.
}
viewer(rid, u) :- request(rid, _, _), cookie(rid, "sid", t), session(t, u).

// ---------- what each user may see and change ----------

// The notes a page shows: only its viewer's.
view shown(rid: int, id: int, owner: str, text: str) {
  always viewer(rid, owner) && note(id, owner, text).
}
shown(rid, id, u, t) :- request(rid, "GET", "/"), viewer(rid, u), note(id, u, t).

// A new note: its writer is the request's viewer.
view written(id: int, owner: str, text: str) {
  key id.
}
written(rid, u, t) :-
  request(rid, "POST", "/add"), viewer(rid, u), form(rid, "text", t), t != "", len(t) <= 500.

add note(id, u, t) :- written(id, u, t).
delete note(id: id, ..) :- removed(_, id, _).

// A user may delete their own notes, and only those: what removes a note is
// a request whose viewer owns it.
view removed(rid: int, id: int, owner: str) {
  always viewer(rid, owner) && note(id, owner, _).
}
removed(rid, id, u) :- request(rid, "POST", "/delete"), viewer(rid, u), form(rid, "id", s), note(id, u, _), s == show(id).

// ---------- signing in and out ----------

view signin(rid: int, token: str, user: str)
signin(rid, t, u) :-
  request(rid, "POST", "/login"), form(rid, "name", u), u != "", len(u) <= 32,
  random(rid, t), len(t) == 32, not session(t, _).

add session(t, u) :- signin(_, t, u).
delete session(token: t, ..) :- ended(t).

view ended(token: str)
ended(t) :- request(rid, "POST", "/logout"), cookie(rid, "sid", t), session(t, _).

response_header(rid, "Set-Cookie", "sid=" ++ t ++ "; HttpOnly; SameSite=Lax; Path=/") :- signin(rid, t, _).
response_header(rid, "Set-Cookie", "sid=; Max-Age=0; Path=/") :- request(rid, "POST", "/logout").

// ---------- pages ----------

type NoteRow = (id: int, body: str).
view rows(rid: int, items: list<NoteRow>)
rows(rid, collect((id: id, body: t))) :- shown(rid, id, _, t).

fn item(id: int, t: str) =
  "<li>" ++ text(t) ++ " <form method=\"post\" action=\"/delete\"><input type=\"hidden\" name=\"id\" value=\""
  ++ text(show(id)) ++ "\"><button>delete</button></form></li>".

fn render_items(items: list<NoteRow>) =
  join(fold items from nil<html> with (r, acc) => item(r.id, r.body) :: acc).

fn page(user: str, body: html) =
  "<!doctype html><meta charset=\"utf-8\"><title>notes</title><h1>notes</h1><p>signed in as "
  ++ text(user) ++ " <form method=\"post\" action=\"/logout\"><button>sign out</button></form></p>"
  ++ "<form method=\"post\" action=\"/add\"><input name=\"text\" maxlength=\"500\"><button>add</button></form>"
  ++ "<ul>" ++ body ++ "</ul>".

fn signin_page() =
  raw("<!doctype html><meta charset=\"utf-8\"><title>notes</title><h1>notes</h1>")
  ++ "<form method=\"post\" action=\"/login\"><input name=\"name\" maxlength=\"32\" placeholder=\"your name\"><button>sign in</button></form>".

response(rid, 200, "text/html; charset=utf-8", page(u, render_items(items))) :-
  request(rid, "GET", "/"), viewer(rid, u), rows(rid, items).
response(rid, 200, "text/html; charset=utf-8", page(u, "")) :-
  request(rid, "GET", "/"), viewer(rid, u), not rows(rid, _).
response(rid, 200, "text/html; charset=utf-8", signin_page()) :-
  request(rid, "GET", "/"), not viewer(rid, _).
response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p), p != "/".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _), m != "GET", m != "POST".

redirect(rid, "/") :- request(rid, "POST", _).
