// Outbound requests under a contract.
//
// POST /ask with q=...: the question is kept and sent to an answering
// service. The reply comes back on a later tick, as the event answer_reply;
// its body is JSON, and the field the contract declares (reply json(...))
// comes with it as answer_data, decoded by the verified decoder
// (theories/Json.v). The answer is kept with the question. GET / lists both.
//
// The contract of `answer` says exactly what may leave: the question's text
// and the instruction in front of it, and only when a question is posted.
// Nothing else the program knows can reach a request: not the staff note it
// shows on its page (a string constant the contract does not list counts as
// a secret), and nothing that does not come from a posted question. The API
// key is not in the program at all: the platform's net port adds it to the
// request. `ol check` proves all of this (theories/Flow.v, flow_check_sound).
//
// Run it with the mock service in this directory (in one container, so the
// net port can reach the mock on localhost):
//   python3 mock.py &
//   ANSWER_KEY=sk-test-123 ol run ask.ol --port 8798 --sandbox --secret ANSWER_KEY=localhost:8799

input  request(rid: int, method: str, path: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)

to net answer(id: int, question: str, model = "small")
  post "http://localhost:8799/v1/answer"
  header "Authorization" = "Bearer " ++ secret ANSWER_KEY
  id from request.rid
  question from form.value[key = "q"], "Answer briefly: "
  when request[path = "/ask"], request.method[path = "/ask"], form[key = "q"], form.value[key = "q"], "POST"
  reply json(answer: str).

state asked(id: int, q: str)
state answered(id: int, text: str)

fn staff_note() = "the staff room code is 4417".
key asked(id).
key answered(id).
key response(rid).
answers request(rid) by response(rid), redirect(rid).

view posted(rid: int, q: str)
posted(rid, q) :- request(rid, "POST", "/ask"), form(rid, "q", q), q != "".

next asked(rid, q) :- posted(rid, q).
next asked(id, q) :- asked(id, q), not posted(id, _).
answer(rid, rid, "Answer briefly: " ++ q) :- posted(rid, q).
redirect(rid, "/") :- request(rid, "POST", "/ask").

// the reply, when it comes, for a question that was asked: its answer field,
// or, for a failed request or a body without one, a note that it failed
next answered(id, a) :- answer_data(_, id, _, a), asked(id, _), not answered(id, _).
next answered(id, "(the service failed)") :-
  answer_reply(_, id, _, _, _), not answer_data(_, id, _, _), asked(id, _), not answered(id, _).
next answered(id, t) :- answered(id, t).

fn row(q: str, a: str) = "<li><b>" ++ escape(q) ++ "</b> " ++ escape(a) ++ "</li>".
view line(rid: int, id: int, html: str)
line(rid, id, row(q, a)) :- request(rid, "GET", "/"), asked(id, q), answered(id, a).
line(rid, id, row(q, "(waiting)")) :- request(rid, "GET", "/"), asked(id, q), not answered(id, _).
view page(rid: int, items: list<(int, str)>)
page(rid, collect((id, h))) :- line(rid, id, h).

fn render(items: list<(int, str)>) = join(fold items from nil<str> with (x, acc) => x.1 :: acc).
fn head(n: str) =
  "<!doctype html><title>ask</title><h1>ask</h1><p><small>" ++ escape(n) ++ "</small></p>"
  ++ "<form method=post action=/ask><input name=q><button>ask</button></form><ul>".

response(rid, 200, "text/html; charset=utf-8", head(staff_note()) ++ render(items) ++ "</ul>") :-
  request(rid, "GET", "/"), page(rid, items).
response(rid, 200, "text/html; charset=utf-8", head(staff_note()) ++ "</ul>") :-
  request(rid, "GET", "/"), not page(rid, _).
response(rid, 404, "text/plain", "not found") :- request(rid, "GET", p), p != "/".
response(rid, 404, "text/plain", "not found") :- request(rid, "POST", p), p != "/ask".
response(rid, 405, "text/plain", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
