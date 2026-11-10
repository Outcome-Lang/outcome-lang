// Second version: open the SAME database with this program.
// The old name/value rows acquire a revision, in one checked migration tick.
input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }
answers request(rid) by response(rid).

input old_preference(name: str, value: str) from stored preference
key old_preference(name).
state preference(name: str, value: str, revision: int) {
  key name.
  always revision >= 1.
}
next preference(n, v, 1) :- old_preference(n, v).
// The old-input exclusion makes the two sources disjoint for the key proof.
next preference(n, v, r) :- preference(n, v, r), not old_preference(n, _).
response(rid, 200, "text/plain; charset=utf-8", "schema version 2\n") :- request(rid, _, _).
