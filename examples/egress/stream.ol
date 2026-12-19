// A streamed reply, under a contract.
//
// POST /tell with topic=...: the topic is sent to a service that answers a
// little at a time (server-sent events, as a chat completion with
// "stream": true does). Each event comes in on a tick of its own, as
// tell_chunk (the event as it was sent) and, when it is JSON with the field
// the contract declares, as tell_event. The words are kept as they come, so
// GET / shows a story while it is still being told.
//
// Nothing bounds how long a service may go on, so the program does: a story
// holds at most 200 bytes. The event that would pass that closes the stream
// (tell_stop), and tell_reply comes when a stream has ended, closed or not.
// The platform's net port holds one event of a stream at a time, and reads
// no further until the program has run that event's tick: an endless stream
// is an endless number of small ticks, never a large one.
//
// Closing a stream is something the service sees, so the contract says what
// it may depend on (stop when ...): here the stream's own events. A stop
// that depended on anything else would not compile (theories/Flow.v).
//
// Run locally with the mock service in this directory:
//   python3 examples/egress/mock.py &
//   ANSWER_KEY=sk-test-123 ol run examples/egress/stream.ol --port 8797
// Then: curl -d topic=rain http://127.0.0.1:8797/tell && curl http://127.0.0.1:8797/
// The topic "forever" never ends by itself: the program closes it.

input  request(rid: int, method: str, path: str)
// Every host event has a tick fact, an event of a stream as much as an HTTP
// request; the host delivers only the replies of HTTP requests.
input tick(rid: int) {
  answers rid by response(rid) || redirect(rid).
}
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str)

to net tell(id: int, topic: str)
  post "http://localhost:8799/v1/stream"
  header "Authorization" = "Bearer " ++ secret ANSWER_KEY
  id from request.rid
  topic from form.value[key = "topic"]
  when request[path = "/tell"], request.method[path = "/tell"], form[key = "topic"], form.value[key = "topic"], "POST"
  reply stream sse json(delta: str)
  stop when tell_event, tell_event.id, tell_event.topic, tell_event.delta.

state asked(id: int, topic: str) {
  key id.
  keep.
}
state story(id: int, words: str) {
  key id.
  keep.
}
state closed(id: int) {
  key id.
  keep.
}
state ended(id: int, status: int) {
  key id.
  keep.
}

// a story is never longer than this, however long its stream goes on
always story(id, words) => len(words) <= 200.

view told(rid: int, topic: str)
told(rid, topic) :- request(rid, "POST", "/tell"), form(rid, "topic", topic), topic != "".

tell(rid, rid, topic) :- told(rid, topic).
add asked(rid, topic) :- told(rid, topic).
redirect(rid, "/") :- request(rid, "POST", "/tell").

// each event's words, while there is room for them
add story(id, d) :- tell_event(_, id, _, _, d), not story(id, _), len(d) <= 200.
upsert story(id, w ++ d) :- tell_event(_, id, _, _, d), story(id, w), len(w ++ d) <= 200.

// the event there is no room for closes its stream
tell_stop(rid, id, topic) :- tell_event(rid, id, topic, _, d), story(id, w), len(w ++ d) > 200.
add closed(id) :- tell_stop(_, id, _).

// the end of a stream, closed or not: its status (0: it failed)
add ended(id, status) :- tell_reply(_, id, _, status, _), not ended(id, _).

fn how(status: int) = if status >= 200 && status < 300 then "finished" else "failed".

view state_of(id: int, text: str)
state_of(id, "closed: long enough") :- asked(id, _), closed(id).
state_of(id, how(status)) :- asked(id, _), ended(id, status), not closed(id).
state_of(id, "telling") :- asked(id, _), not ended(id, _), not closed(id).

view line(rid: int, id: int, text: str)
line(rid, id, topic ++ " [" ++ st ++ "]: " ++ words) :- request(rid, "GET", "/"), asked(id, topic), state_of(id, st), story(id, words).
line(rid, id, topic ++ " [" ++ st ++ "]: ") :- request(rid, "GET", "/"), asked(id, topic), state_of(id, st), not story(id, _).
type StoryLine = (id: int, text: str).
view page(rid: int, lines: list<StoryLine>)
page(rid, collect((id: id, text: text))) :- line(rid, id, text).

fn render(lines: list<StoryLine>) = fold lines from "" with (x, acc) => acc ++ x.text ++ "\n".

response(rid, 200, "text/plain", render(lines)) :- request(rid, "GET", "/"), page(rid, lines).
response(rid, 200, "text/plain", "no stories yet\n") :- request(rid, "GET", "/"), not page(rid, _).
response(rid, 404, "text/plain", "not found\n") :- tick(rid), not request(rid, "GET", "/"), not request(rid, "POST", "/tell").
