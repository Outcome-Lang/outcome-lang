// Outbound requests under a contract.
//
// POST /ask with q=...: the question is kept and sent to an answering
// service. The reply comes back on a later tick, as the event answer_reply;
// its body is JSON, and the field the contract declares (reply json(...))
// comes with it as answer_data, decoded by the verified decoder
// (theories/Json.v). The answer is kept with the question. GET / lists both.
//
// The sending rule uses a submitted question and a fixed instruction. Its
// sandbox contract also names the public transcript and page: a browser may
// echo anything it has seen into its next form. A private staff note therefore
// stays in state and never appears in a response or outbound request.
// The API key is not an OL value: the host's net port adds it to the header.
// `ol check --sandbox` proves this policy (theories/Flow.v).
//
// Run locally with the mock service in this directory:
//   python3 examples/egress/mock.py &
//   ANSWER_KEY=sk-test-123 OL_NET_ALLOW_PRIVATE=1 OL_NET_ALLOW_HTTP_SECRETS=1 \
//     ol run examples/egress/ask.ol --port 8798 --sandbox \
//     --secret ANSWER_KEY=localhost:8799 --state-facts 100 --input-facts 32 --value-size 2048
// These small demo quotas keep its proved worst-case tick cost within the
// sandbox budget; the defaults are too large for this rendered history.

input  request(rid: int, method: str, path: str)
// Every host event has a tick fact, including every HTTP request. Proving
// one reply per tick also covers callbacks; the host delivers only HTTP replies.
input tick(rid: int) {
  answers rid by response(rid) || redirect(rid).
}
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

to net answer(id: int, question: str, model = "small")
  post "http://localhost:8799/v1/answer"
  header "Authorization" = "Bearer " ++ secret ANSWER_KEY
  id from request.rid
  question from form.value[key = "q"], "Answer briefly: "
  when tick, request[path = "/ask"], request.method[path = "/ask"],
       request[path = "/"], request.method[path = "/"],
       form[key = "q"], form.value[key = "q"],
       answer_data, answer_data.id, answer_data.answer, answer_reply, answer_reply.id,
       "GET", "POST", "text/plain", "text/html; charset=utf-8", "not found",
       "(waiting)", "(the service failed)", "<li><b>", "</b> ", "</li>", "</ul>",
       "<!doctype html><title>ask</title><h1>ask</h1>",
       "<form method=post action=/ask><input name=q><button>ask</button></form><ul>"
  reply json(answer: str).

state asked(id: int, q: str) {
  key id.
  keep.
}
state answered(id: int, text: str) {
  key id.
  keep.
}

// A private value to try to leak when experimenting with the checker.
// Even rendering this on the page would violate the sandbox feedback policy.
state staff_note(text: str) {
  key ().
  keep.
  init ("the staff room code is 4417").
}

view posted(rid: int, q: str)
posted(rid, q) :- request(rid, "POST", "/ask"), form(rid, "q", q), q != "".

upsert asked(rid, q) :- posted(rid, q).
answer(rid, rid, "Answer briefly: " ++ q) :- posted(rid, q).
view home(rid: int)
home(rid) :- request(rid, "GET", "/").
view asking(rid: int)
asking(rid) :- request(rid, "POST", "/ask").
redirect(rid, "/") :- asking(rid).

// the reply, when it comes, for a question that was asked: its answer field,
// or, for a failed request or a body without one, a note that it failed
add answered(id, a) :- answer_data(_, id, _, a), asked(id, _).
add answered(id, "(the service failed)") :-
  answer_reply(_, id, _, _, _), not answer_data(_, id, _, _), asked(id, _).

fn row(q: str, a: str) = "<li><b>" ++ text(q) ++ "</b> " ++ text(a) ++ "</li>".
view line(rid: int, id: int, html: html)
line(rid, id, row(q, a)) :- home(rid), asked(id, q), answered(id, a).
line(rid, id, row(q, "(waiting)")) :- home(rid), asked(id, q), not answered(id, _).
type RenderedRow = (id: int, body: html).
view page(rid: int, items: list<RenderedRow>)
page(rid, collect((id: id, body: h))) :- line(rid, id, h).

fn render(items: list<RenderedRow>) = join(fold items from nil<html> with (x, acc) => x.body :: acc).
fn head() = raw("<!doctype html><title>ask</title><h1>ask</h1>")
  ++ "<form method=post action=/ask><input name=q><button>ask</button></form><ul>".

response(rid, 200, "text/html; charset=utf-8", head() ++ render(items) ++ "</ul>") :-
  home(rid), page(rid, items).
response(rid, 200, "text/html; charset=utf-8", head() ++ "</ul>") :-
  home(rid), not page(rid, _).
// The fallback depends on the tick and the two named endpoints, not on the
// value of an arbitrary path. Non-HTTP ticks' response facts are not delivered.
response(rid, 404, "text/plain", "not found") :- tick(rid), not home(rid), not asking(rid).
