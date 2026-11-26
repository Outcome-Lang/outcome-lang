// Four votes follow the slash in the request path. GET /ABBC returns 2.
fn choice_at(s: str, i: int) = byte(s, i) - 65.
fn count_votes(s: str, start: int, choice: int) = stack bins[4] {
  for i in 4 {
    let option = choice_at(s, start + i).
    bins[option] = bins[option] + 1.
  }
  return bins[choice].
}.

input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
answers request(rid) by response(rid).
response(rid, 200, "text/plain", show(count_votes(path, 1, 1))) :- request(rid, _, path).
