// First version: run once with --db migration.sqlite, then stop the server.
input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }
answers request(rid) by response(rid).
state preference(name: str, value: str) {
  key name.
  keep.
  init ("theme", "dark").
}
response(rid, 200, "text/plain; charset=utf-8", "schema version 1\n") :- request(rid, _, _).
