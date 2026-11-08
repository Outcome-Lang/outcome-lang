input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).
route GET "/" => home.
route POST "/new" form(mode: str) => create.
route GET "/game/{id: int}/white" => view_white.
route POST "/game/{id: int}/move/white" => move_white.
state game(id: int, mode: str, turn: int, st: str)
key game(id).
keep game.
state piece(g: int, color: int, kind: int, f: int, r: int)
key piece(g, f, r).
keep piece.
view square(f: int, r: int)
square(f, r) :- f in [1,2,3,4,5,6,7,8], r in [1,2,3,4,5,6,7,8], f>=1, f<=8, r>=1, r<=8.
always square(f,r) => f>=1 && f<=8 && r>=1 && r<=8.
view occupied(g:int,f:int,r:int)
occupied(g,f,r) :- piece(g,_,_,f,r).
view cell_sym(g:int,f:int,r:int,s:str)
cell_sym(g,f,r,"") :- game(g,_,_,_), square(f,r), not occupied(g,f,r).
cell_sym(g,f,r,"X") :- piece(g,_,_,f,r).
view cells(g:int, cells:list<(int,int,str)>)
cells(g, collect((f,r,s))) :- cell_sym(g,f,r,s).
key cells(g).
add game(rid, mode, 0, "playing") :- create(rid, mode), (mode=="human"||mode=="bot").
add piece(rid,0,0,5,1) :- create(rid,_).
response(rid,200,"text/plain","ok") :- home(rid).
redirect(rid,"/game/1/white") :- create(rid,_).
response(rid,200,"text/plain","page") :- view_white(rid,id), game(id,_,_,_), cells(id,_).
response(rid,404,"text/plain","none") :- view_white(rid,id), not game(id,_,_,_).
response(rid,400,"text/plain","bad") :- move_white(rid,_).
view odd_method(rid:int)
odd_method(rid) :- request(rid,m,_), m!="GET", m!="POST".
response(rid,404,"text/plain","nf") :- unrouted(rid), not odd_method(rid).
response(rid,405,"text/plain","method") :- unrouted(rid), odd_method(rid).
