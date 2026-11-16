// Pages of 20 posts, newest first, from a large feed; posts come and go one at a time.
// There is no limit or top-k: a page sorts every post (collect) and keeps 20 positions.
input page(rid: int, number: int)
input publish(rid: int, pid: int, at: int, title: str) { checked key pid. }
input retract(rid: int, pid: int) { checked key pid. }
output entry(rid: int, rank: int, pid: int, title: str)
output acknowledged(rid: int, ok: bool)
state post(pid: int, at: int, title: str) { key pid. }

view newest(rid: int, rows: list<(int, int, str)>)
newest(r, collect((0 - t, p, s))) :- page(r, _), post(p, t, s).
entry(r, k, p, s) :- page(r, g), newest(r, xs), (k, o, p, s) in enumerate(xs),
  k >= 20 * g, k < 20 * g + 20.
add post(p, t, s) :- publish(_, p, t, s).
delete post(p, _, _) :- retract(_, p).
keep post.
acknowledged(r, true) :- publish(r, p, _, _), not post(p, _, _).
acknowledged(r, false) :- publish(r, p, _, _), post(p, _, _).
acknowledged(r, true) :- retract(r, p), post(p, _, _).
acknowledged(r, false) :- retract(r, p), not post(p, _, _).
