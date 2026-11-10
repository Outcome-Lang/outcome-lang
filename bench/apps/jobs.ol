// Poll a queue by deadline, excluding leased work. Most jobs are in the future.
input poll(rid: int, queue: int, now: int)
input set_lease(rid: int, jid: int, held: bool)
output ready(rid: int, jid: int)
output acknowledged(rid: int, ok: bool)
state job(jid: int, queue: int, due: int) { key jid. keep. }
state lease(jid: int) { key jid. }

ready(r, j) :- poll(r, q, now), job(j, q, due), due <= now, not lease(j).
view changed(jid: int)
changed(j) :- set_lease(_, j, _), job(j, _, _).
next lease(j) :- lease(j), not changed(j).
next lease(j) :- set_lease(_, j, true), job(j, _, _).
acknowledged(r, true) :- set_lease(r, j, _), changed(j).
acknowledged(r, false) :- set_lease(r, j, _), not changed(j).
