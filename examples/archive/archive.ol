// A document archive whose documents stay in the database. `cold` says a
// host need not hold all of doc in memory: `ol run --db archive.sqlite
// --cache 64M` keeps the documents requests ask for, up to 64 MB of them,
// and reads the others from the database when a request names them.
//
// The compiler checks that this is possible: every rule that reads doc gives
// its id (its key) or its shelf (its index), so no request ever needs all of
// doc.
//
// POST /docs shelf=...&title=...&body=...; GET /docs/ID; POST /docs/ID/delete;
// GET /shelves/SHELF counts a shelf's documents.
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }

refine Shelf = str where len(value) > 0 && len(value) <= 40.
refine Title = str where len(value) > 0 && len(value) <= 200.

state doc(id: int, shelf: Shelf, title: Title, body: str) {
  key id.
  index shelf.  // a second way to find documents, besides the key
  cold.         // may be left out of memory
}

route POST "/docs" form(shelf: Shelf, title: Title, body: str) {
  add doc(rid, shelf, title, body).
  response(rid, 201, "text/plain; charset=utf-8", text(show(rid))).
  bad: response(rid, 400, "text/plain; charset=utf-8", "give a shelf (up to 40 bytes), a title (up to 200) and a body").
}
route GET "/docs/{id: int}" {
  response(rid, 200, "text/plain; charset=utf-8", text(t.value ++ "\n" ++ b)) :- doc(id, _, t, b).
  response(rid, 404, "text/plain; charset=utf-8", "no such document") :- not doc(id, _, _, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id").
}
route POST "/docs/{id: int}/delete" {
  delete doc(id: id, ..).
  response(rid, 200, "text/plain; charset=utf-8", "deleted").
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id").
}

view shelf_size(rid: int, n: int)
shelf_size(rid, n: count()) :- doc(_, shelf, _, _), shelving(rid, shelf).
route GET "/shelves/{shelf: Shelf}" as shelving {
  response(rid, 200, "text/plain; charset=utf-8", text(show(n))) :- shelf_size(rid, n).
  response(rid, 200, "text/plain; charset=utf-8", "0") :- not shelf_size(rid, _).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid shelf").
}
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found").
}
