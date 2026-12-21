// Suite benchmark: graph reachability (recursive rules), e.g. role inheritance.
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: str)
state  edge(src: int, dst: int)
// measured with no next rules, as before state was kept by default
rebuild edge.

view reach(rid: int, n: int)
reach(rid, y) :-
  request(rid, "GET", _), segment(rid, 0, "reach"), segment(rid, 1, s),
  edge(x, y), s == show(x).
reach(rid, z) :- reach(rid, y), edge(y, z).

view found(rid: int, ns: list<int>)
found(rid, collect(n)) :- reach(rid, n).

response(rid, 200, "text/plain",
         "reachable=" ++ show(fold ns from 0 with (n, k) => k + 1)
         ++ " sum=" ++ show(fold ns from 0 with (n, s) => s + n)) :-
  found(rid, ns).
