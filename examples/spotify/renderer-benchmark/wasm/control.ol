input add(rid: int, id: int, title: str)
input del(rid: int, id: int)
state t(id: int, title: str)
output out(id: int, title: str)
next t(i, s) :- t(i, s), not del(_, i).
next t(i, s ++ "!") :- add(_, i, s).
out(i, s) :- t(i, s).
