// Client B reserves one unit, then waits for a separate /commit form.
// Reservation references are ordinary strings; the coordinator checks owner
// and current grant ancestry again before committing the protected effect.
input request(rid: int, method: str, path: str)
// Every host event has a tick fact, including every HTTP request. Proving
// one reply per tick also covers callbacks; the host delivers only HTTP replies.
input tick(rid: int) {
  answers rid by response(rid).
}
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

// Public receipts and response text may return through a browser form.
// Both contracts name that feedback explicitly; secrets are still host-owned.
to net reserve(request_id: str, audience = "coordinator", scope = "append",
               resource = "urn:outcome:resource:ledger", amount = 1)
  post "http://127.0.0.1:8799/v1/reserve"
  header "Authorization" = secret COORDINATOR_AUTH
  header "X-Outcome-Grant" = secret COORDINATOR_GRANT
  request_id from form.value[key = "request_id"]
  when tick, request[path = "/"], request.method[path = "/"],
       request[path = "/reserve"], request.method[path = "/reserve"],
       form[key = "request_id"], form.value[key = "request_id"],
       reserve_data, reserve_reply, commit_data, commit_reply,
       reserve_data.request_id, reserve_data.status, reserve_data.reservation, reserve_data.receipt,
       reserve_reply.request_id, reserve_reply.status,
       commit_data.request_id, commit_data.reservation, commit_data.status, commit_data.receipt,
       commit_reply.request_id, commit_reply.reservation, commit_reply.status,
       "GET", "POST", "reserve", "commit", "http:", "|", "\n", "text/plain", "queued", "not found",
       request[path = "/commit"], request.method[path = "/commit"],
       form[key = "reservation"], form.value[key = "reservation"]
  reply json(ok: bool, status: str, reservation: str, receipt: str).

to net commit(request_id: str, reservation: str)
  post "http://127.0.0.1:8799/v1/commit"
  header "Authorization" = secret COORDINATOR_AUTH
  request_id from form.value[key = "request_id"]
  reservation from form.value[key = "reservation"]
  when tick, request[path = "/"], request.method[path = "/"],
       request[path = "/reserve"], request.method[path = "/reserve"],
       form[key = "request_id"], form.value[key = "request_id"],
       reserve_data, reserve_reply, commit_data, commit_reply,
       reserve_data.request_id, reserve_data.status, reserve_data.reservation, reserve_data.receipt,
       reserve_reply.request_id, reserve_reply.status,
       commit_data.request_id, commit_data.reservation, commit_data.status, commit_data.receipt,
       commit_reply.request_id, commit_reply.reservation, commit_reply.status,
       "GET", "POST", "reserve", "commit", "http:", "|", "\n", "text/plain", "queued", "not found",
       request[path = "/commit"], request.method[path = "/commit"],
       form[key = "reservation"], form.value[key = "reservation"]
  reply json(ok: bool, status: str, receipt: str).

reserve(rid, id) :- request(rid, "POST", "/reserve"), form(rid, "request_id", id).
commit(rid, id, ref) :- request(rid, "POST", "/commit"), form(rid, "request_id", id), form(rid, "reservation", ref).

// This is an append-only history, not the current status keyed by request.
// Keep explicit next rules: repeated replies with different receipts remain
// distinct facts, while identical facts coalesce under set semantics.
state observed(kind: str, id: str, status: str, ref: str, receipt: str)
on reserve_data(_, id, _, status, ref, receipt) {
  next observed("reserve", id, status, ref, receipt).
}
on commit_data(_, id, ref, _, status, receipt) {
  next observed("commit", id, status, ref, receipt).
}
next observed("reserve", id, "http:" ++ show(status), "", "") :-
  reserve_reply(tick, id, status, _), not reserve_data(tick, id, _, _, _, _).
next observed("commit", id, "http:" ++ show(status), ref, "") :-
  commit_reply(tick, id, ref, status, _), not commit_data(tick, id, ref, _, _, _).
next observed(k, id, s, ref, receipt) :- observed(k, id, s, ref, receipt).

// Name the finite public endpoints. A tick-based fallback avoids reading an
// arbitrary path/method into browser-visible output (and back into a form).
view home(rid: int)
home(rid) :- request(rid, "GET", "/").
view queued_request(rid: int)
queued_request(rid) :- request(rid, "POST", "/reserve").
queued_request(rid) :- request(rid, "POST", "/commit").

view line(rid: int, text: str)
line(rid, kind ++ "|" ++ id ++ "|" ++ status ++ "|" ++ ref ++ "|" ++ receipt ++ "\n") :-
  home(rid), observed(kind, id, status, ref, receipt).
view page(rid: int, lines: list<str>)
page(rid, collect(text)) :- line(rid, text).
response(rid, 200, "text/plain", join(lines)) :- home(rid), page(rid, lines).
response(rid, 200, "text/plain", "") :- home(rid), not page(rid, _).
response(rid, 202, "text/plain", "queued") :- queued_request(rid).
response(rid, 404, "text/plain", "not found") :- tick(rid), not home(rid), not queued_request(rid).
