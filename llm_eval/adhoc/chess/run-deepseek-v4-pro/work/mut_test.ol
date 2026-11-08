input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).
route POST "/new" form(mode: str) => create.
state game(id: int, mode: str, turn: int)
key game(id).
keep game.
state piece(g: int, color: int, kind: int, f: int, r: int)
key piece(g, f, r).
keep piece.
prefer update piece.
view white_move(g:int,ff:int,fr:int,tf:int,tr:int)
white_move(g,ff,fr,tf,tr) :- create(g, _), piece(g,0,5,ff,fr), tf=ff, tr=fr+1.
add game(rid,mode,0) :- create(rid,mode).
add piece(rid,0,2,1,1) :- create(rid,_).
add piece(rid,0,5,1,2) :- create(rid,_).
delete piece(g,_,_,ff,fr) :- white_move(g,ff,fr,_,_).
delete piece(g,_,_,tf,tr) :- white_move(g,_,_,tf,tr).
upsert piece(g,c,1,tf,tr) :- white_move(g,ff,fr,tf,tr), piece(g,c,_,ff,fr).
response(rid,200,"text/plain","ok") :- create(rid,_).
