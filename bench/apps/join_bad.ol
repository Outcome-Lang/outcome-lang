// One customer's purchases with product names: a three-way join written
// big relation first, selective literal last (join_good.ol: the good order).
input lookup(rid: int, cid: int)
output bought(rid: int, oid: int, name: str)
state customer(cid: int, region: int) { key cid. keep. }
state purchase(oid: int, cid: int, pid: int) { key oid. keep. }
state product(pid: int, name: str) { key pid. keep. }

bought(r, o, n) :- purchase(o, c, p), product(p, n), customer(c, _), lookup(r, c).
