state room(name: str, cap: int)
view v(rid) :- request(rid, "POST", "/rooms"), form(rid, "name", n).
next room(n, 10) :- v(rid), form(rid, "capacity", c), n != "".