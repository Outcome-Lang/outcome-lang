input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
key response(rid).
route GET "/" => home.
state game(id: int, mode: str, turn: int, st: str)
key game(id).
keep game.
state piece(g: int, color: int, kind: int, f: int, r: int)
key piece(g, f, r).
keep piece.
add game(rid,"human",0,"playing") :- home(rid).
add piece(rid,0,2,1,1) :- home(rid).
add piece(rid,0,4,2,1) :- home(rid).
add piece(rid,0,3,3,1) :- home(rid).
add piece(rid,0,1,4,1) :- home(rid).
add piece(rid,0,0,5,1) :- home(rid).
add piece(rid,0,3,6,1) :- home(rid).
add piece(rid,0,4,7,1) :- home(rid).
add piece(rid,0,2,8,1) :- home(rid).
add piece(rid,0,5,1,2) :- home(rid).
add piece(rid,0,5,2,2) :- home(rid).
add piece(rid,0,5,3,2) :- home(rid).
add piece(rid,0,5,4,2) :- home(rid).
add piece(rid,0,5,5,2) :- home(rid).
add piece(rid,0,5,6,2) :- home(rid).
add piece(rid,0,5,7,2) :- home(rid).
add piece(rid,0,5,8,2) :- home(rid).
add piece(rid,1,2,1,8) :- home(rid).
add piece(rid,1,4,2,8) :- home(rid).
add piece(rid,1,3,3,8) :- home(rid).
add piece(rid,1,1,4,8) :- home(rid).
add piece(rid,1,0,5,8) :- home(rid).
add piece(rid,1,3,6,8) :- home(rid).
add piece(rid,1,4,7,8) :- home(rid).
add piece(rid,1,2,8,8) :- home(rid).
add piece(rid,1,5,1,7) :- home(rid).
add piece(rid,1,5,2,7) :- home(rid).
add piece(rid,1,5,3,7) :- home(rid).
add piece(rid,1,5,4,7) :- home(rid).
add piece(rid,1,5,5,7) :- home(rid).
add piece(rid,1,5,6,7) :- home(rid).
add piece(rid,1,5,7,7) :- home(rid).
add piece(rid,1,5,8,7) :- home(rid).
response(rid,200,"text/plain","ok") :- home(rid).
