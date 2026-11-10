// A small user's inbox in a large multi-user store. Read receipts are sparse.
input inbox(rid: int, user: int)
input mark_read(rid: int, mid: int, seen: bool)
output item(rid: int, mid: int, body: str)
output acknowledged(rid: int, ok: bool)
state notification(mid: int, user: int, body: str) { key mid. keep. }
state receipt(mid: int) { key mid. }

item(r, m, b) :- inbox(r, u), notification(m, u, b), not receipt(m).
view changed(mid: int)
changed(m) :- mark_read(_, m, _), notification(m, _, _).
next receipt(m) :- receipt(m), not changed(m).
next receipt(m) :- mark_read(_, m, true), notification(m, _, _).
acknowledged(r, true) :- mark_read(r, m, _), changed(m).
acknowledged(r, false) :- mark_read(r, m, _), not changed(m).
