// A newest-20 page of a large feed beside each author's post count and latest post;
// posts come and go one at a time. A page sorts every post (collect) and keeps 20
// positions; the counts are count() and max() per author over every post.
input page(rid: int, number: int)
input author(rid: int, uid: int)
input publish(rid: int, pid: int, uid: int, at: int, title: str) { checked key pid. }
input retract(rid: int, pid: int) { checked key pid. }
output entry(rid: int, rank: int, pid: int, uid: int, title: str)
output posted(rid: int, n: int, last: int)
output acknowledged(rid: int, ok: bool)
state post(pid: int, uid: int, at: int, title: str) { key pid. }

view newest(rid: int, rows: list<(int, int, int, str)>)
newest(r, collect((0 - t, p, u, s))) :- page(r, _), post(p, u, t, s).
entry(r, k, p, u, s) :- page(r, g), newest(r, xs), (k, o, p, u, s) in enumerate(xs),
  k >= 20 * g, k < 20 * g + 20.
view posts_by(uid: int, n: int)
posts_by(u, count()) :- post(_, u, _, _).
view latest(uid: int, at: int)
latest(u, max(t)) :- post(_, u, t, _).
posted(r, n, t) :- author(r, u), posts_by(u, n), latest(u, t).
add post(p, u, t, s) :- publish(_, p, u, t, s).
delete post(p, _, _, _) :- retract(_, p).
keep post.
acknowledged(r, true) :- publish(r, p, _, _, _), not post(p, _, _, _).
acknowledged(r, false) :- publish(r, p, _, _, _), post(p, _, _, _).
acknowledged(r, true) :- retract(r, p), post(p, _, _, _).
acknowledged(r, false) :- retract(r, p), not post(p, _, _, _).
