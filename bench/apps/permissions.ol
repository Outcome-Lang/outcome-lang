// Request-scoped inheritance with string IDs, cycles, and explicit denies.
input access(rid: int, user: str, document: str)
input set_grant(rid: int, group: str, document: str, enabled: bool)
output decision(rid: int, allowed: bool)
output acknowledged(rid: int, ok: bool)
state member(user: str, group: str) { key user, group. keep. }
state parent(child: str, group: str) { key child, group. keep. }
state grant(group: str, document: str) { key group, document. }
state deny(user: str, document: str) { key user, document. keep. }

view belongs(rid: int, group: str)
belongs(r, g) :- access(r, u, _), member(u, g).
belongs(r, g) :- belongs(r, c), parent(c, g).
view permitted(rid: int)
permitted(r) :- access(r, u, d), belongs(r, g), grant(g, d), not deny(u, d).
decision(r, true) :- access(r, _, _), permitted(r).
decision(r, false) :- access(r, _, _), not permitted(r).
view edited(group: str, document: str)
edited(g, d) :- set_grant(_, g, d, _).
next grant(g, d) :- grant(g, d), not edited(g, d).
next grant(g, d) :- set_grant(_, g, d, true).
acknowledged(r, true) :- set_grant(r, _, _, _).
