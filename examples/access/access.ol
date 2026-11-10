// Group-based access: inheritance is a recursive relation, denial is stratified.
// GET /access/ada/handbook -> allowed; /access/ada/payroll -> denied.
// Identity is a path parameter here, not authenticated identity.
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }

state member(user: str, group: str) {
  key user, group.
  keep.
  init ("ada", "engineering").
  init ("grace", "finance").
}
state parent(child: str, group: str) {
  key child, group.
  keep.
  init ("engineering", "staff").
  init ("finance", "staff").
}
state grant(group: str, document: str) {
  key group, document.
  keep.
  init ("staff", "handbook").
  init ("finance", "payroll").
}

view belongs(user: str, group: str)
belongs(u, g) :- member(u, g).
belongs(u, g) :- belongs(u, child), parent(child, g).

view allowed(user: str, document: str)
allowed(u, d) :- belongs(u, g), grant(g, d).

route GET "/access/{user: str}/{document: str}" {
  response(rid, 200, "text/plain; charset=utf-8", "allowed\n") :- allowed(user, document).
  response(rid, 403, "text/plain; charset=utf-8", "denied\n") :- not allowed(user, document).
}
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found\n").
}
