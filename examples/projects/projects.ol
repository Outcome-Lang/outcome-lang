// Closing a project removes its owned draft in the same tick.
// POST /projects name=...; POST /projects/ID/draft text=...; POST /projects/ID/close.
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }

refine Name = str where len(value) > 0 && len(value) <= 80.
state project(id: int, name: Name) { key id. keep. }
state draft(project_id: int, text: str) { key project_id. keep. }
own draft(project_id) by project(id).

route POST "/projects" form(name: Name) {
  add project(rid, name).
  response(rid, 201, "text/plain; charset=utf-8", text(show(rid))).
  bad: response(rid, 400, "text/plain; charset=utf-8", "name must be 1 to 80 bytes").
}
route POST "/projects/{id: int}/draft" form(text: str) {
  // The next-state witness is necessary even when the project exists now.
  upsert draft(id, text) :- project#next(id).
  response(rid, 200, "text/plain; charset=utf-8", "saved") :- project(id, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such project") :- not project(id, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id or missing text").
}
route GET "/projects/{id: int}/draft" {
  response(rid, 200, "text/plain; charset=utf-8", text(t)) :- draft(id, t).
  response(rid, 404, "text/plain; charset=utf-8", "no draft") :- not draft(id, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id").
}
route POST "/projects/{id: int}/close" {
  delete project(id: id, ..).
  response(rid, 200, "text/plain; charset=utf-8", "closed").
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id").
}
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found").
}
