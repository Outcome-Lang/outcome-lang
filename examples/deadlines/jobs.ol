// Deadlines and liveness (eventually): every queued job either completes
// or times out within 10 seconds on the host clock.
//
// POST /jobs          with title=... queues a job with a 10 s deadline.
// POST /jobs/ID/done  marks a waiting job completed.
// GET  /              lists every job and its status.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  time(rid: int, ms: int)
input  clock(rid: int)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

refine Title = str where len(value) > 0 && len(value) <= 200.

state job(id: int, title: str) {
  key id.
  keep.
}
state waiting(id: int, since: int) {
  key id.
  always since >= 0.
}
state completed(id: int) {
  key id.
  keep.
}
state timed_out(id: int) {
  key id.
  keep.
}

// Clock and deadline views.
view now(t: int)
now(t) :- time(_, t), t >= 0.
view late(id: int)
late(id) :- clock(r), time(r, t), waiting(id, s), t >= s + 10000.
view finish(id: int)
finish(id) :- finishing(_, id), waiting(id, _).

// Keep these two next rules explicit: the deadline prover follows the
// waiting fact and its original timestamp through this retention rule.
next waiting(rid, t) :- queued(rid, _), now(t), not waiting(rid, _).
next waiting(id, since) :- waiting(id, since), not late(id), not finish(id).
add completed(id) :- finish(id).
add timed_out(id) :- late(id), not finish(id).

// Proved at compile time: no waiting job can hang past its 10 s deadline.
eventually waiting(id, s) => completed(id) || timed_out(id) by s + 10000 on clock.

// ---------- routes ----------

route POST "/jobs" form(title: Title) as queued {
  add job(rid, title.value).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "title must be 1 to 200 bytes\n").
}

route POST "/jobs/{id: int}/done" as finishing {
  redirect(rid, "/") :- waiting(id, _).
  response(rid, 409, "text/plain; charset=utf-8", "job is not waiting\n") :- not waiting(id, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "invalid job id\n").
}

type JobRow = (id: int, body: html).
fn item(id: int, title: str, tag: str) =
  "<li>#" ++ text(show(id)) ++ " " ++ text(title) ++ " <small>(" ++ text(tag) ++ ")</small></li>".

view line(rid: int, id: int, body: html)
line(rid, id, item(id, title, "completed")) :- home(rid), job(id, title), completed(id).
line(rid, id, item(id, title, "timed out")) :- home(rid), job(id, title), not completed(id), timed_out(id).
line(rid, id, item(id, title, "waiting"))   :- home(rid), job(id, title), not completed(id), not timed_out(id).

view page_rows(rid: int, items: list<JobRow>)
page_rows(rid, collect((id: id, body: body))) :- line(rid, id, body).

fn render(items: list<JobRow>) =
  "<!doctype html><title>jobs</title><h1>jobs</h1>"
  ++ "<form method=post action=/jobs><input name=title><button>queue</button></form><ul>"
  ++ join(fold items from nil<html> with (x, acc) => x.body :: acc) ++ "</ul>".

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", render(items)) :- page_rows(rid, items).
  response(rid, 200, "text/html; charset=utf-8", render(nil<JobRow>)) :- not page_rows(rid, _).
}

view bad_method(rid: int)
bad_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found\n") :- not bad_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed\n") :- bad_method(rid).
}
