// Client B reserves one unit, then waits for a separate /commit form.
// Reservation references are ordinary strings; the coordinator checks owner
// and current grant ancestry again before committing the protected effect.
input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)

to net reserve(request_id: str, audience = "coordinator", scope = "append",
               resource = "urn:outcome:resource:ledger", amount = 1)
  post "http://127.0.0.1:8799/v1/reserve"
  header "Authorization" = secret COORDINATOR_AUTH
  header "X-Outcome-Grant" = secret COORDINATOR_GRANT
  request_id from form.value[key = "request_id"]
  when request[path = "/reserve"], request.method[path = "/reserve"],
       form[key = "request_id"], form.value[key = "request_id"], "POST"
  reply json(ok: bool, status: str, reservation: str, receipt: str).

to net commit(request_id: str, reservation: str)
  post "http://127.0.0.1:8799/v1/commit"
  header "Authorization" = secret COORDINATOR_AUTH
  request_id from form.value[key = "request_id"]
  reservation from form.value[key = "reservation"]
  when request[path = "/commit"], request.method[path = "/commit"],
       form[key = "request_id"], form.value[key = "request_id"],
       form[key = "reservation"], form.value[key = "reservation"], "POST"
  reply json(ok: bool, status: str, receipt: str).

reserve(rid, id) :- request(rid, "POST", "/reserve"), form(rid, "request_id", id).
commit(rid, id, ref) :- request(rid, "POST", "/commit"), form(rid, "request_id", id), form(rid, "reservation", ref).

state observed(kind: str, id: str, status: str, ref: str, receipt: str)
next observed("reserve", id, status, ref, receipt) :- reserve_data(_, id, _, status, ref, receipt).
next observed("commit", id, status, ref, receipt) :- commit_data(_, id, ref, _, status, receipt).
next observed("reserve", id, "http:" ++ show(status), "", "") :-
  reserve_reply(tick, id, status, _), not reserve_data(tick, id, _, _, _, _).
next observed("commit", id, "http:" ++ show(status), ref, "") :-
  commit_reply(tick, id, ref, status, _), not commit_data(tick, id, ref, _, _, _).
next observed(k, id, s, ref, receipt) :- observed(k, id, s, ref, receipt).

view line(rid: int, text: str)
line(rid, k ++ "|" ++ id ++ "|" ++ s ++ "|" ++ ref ++ "|" ++ receipt ++ "\n") :-
  request(rid, "GET", "/"), observed(k, id, s, ref, receipt).
view page(rid: int, lines: list<str>)
page(rid, collect(text)) :- line(rid, text).
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", join(lines)) :- request(rid, "GET", "/"), page(rid, lines).
response(rid, 200, "text/plain", "") :- request(rid, "GET", "/"), not page(rid, _).
response(rid, 202, "text/plain", "queued") :- request(rid, "POST", "/reserve").
response(rid, 202, "text/plain", "queued") :- request(rid, "POST", "/commit").
response(rid, 404, "text/plain", "not found") :- request(rid, "GET", p), p != "/".
response(rid, 404, "text/plain", "not found") :- request(rid, "POST", p), p != "/reserve", p != "/commit".
response(rid, 405, "text/plain", "method not allowed") :- request(rid, m, _), m != "GET", m != "POST".
