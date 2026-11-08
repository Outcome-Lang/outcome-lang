input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str)
output redirect(rid: int, location: str)
key response(rid).

// ---------- routes ----------
route GET "/" => home.
route POST "/new" form(mode: str) => create.
route GET "/game/{id: int}/white" => view_white.
route GET "/game/{id: int}/black" => view_black.
route POST "/game/{id: int}/move/white" => move_white.
route POST "/game/{id: int}/move/black" => move_black.

// ---------- game state ----------
// color: 0 = white, 1 = black
// kind: 0 = king, 1 = queen, 2 = rook, 3 = bishop, 4 = knight, 5 = pawn
state game(id: int, mode: str, turn: int, st: str)
key game(id).
keep game.

state piece(g: int, color: int, kind: int, f: int, r: int)
key piece(g, f, r).
keep piece.
prefer update piece.

// ---------- basic helpers ----------
fn files() = [1, 2, 3, 4, 5, 6, 7, 8].
fn ranks() = [1, 2, 3, 4, 5, 6, 7, 8].
fn other(c: int) = 1 - c.
fn abs(x: int) = if x < 0 then -x else x.
fn in_board(f: int, r: int) = f >= 1 && f <= 8 && r >= 1 && r <= 8.

type row = (c: int, k: int, f: int, r: int).
type sq = (f: int, r: int).

fn file_of(s: str) =
  let c = slice(s, 0, 1) in
  if c == "a" then 1 else if c == "b" then 2 else if c == "c" then 3 else if c == "d" then 4
  else if c == "e" then 5 else if c == "f" then 6 else if c == "g" then 7 else if c == "h" then 8 else 0.

fn rank_of(s: str) =
  match int(slice(s, 1, 1)) with some(n) => n | none => 0.

fn valid_square(s: str) = len(s) == 2 && file_of(s) >= 1 && file_of(s) <= 8 && rank_of(s) >= 1 && rank_of(s) <= 8.

fn file_name(f: int) =
  if f == 1 then "a" else if f == 2 then "b" else if f == 3 then "c" else if f == 4 then "d"
  else if f == 5 then "e" else if f == 6 then "f" else if f == 7 then "g" else "h".

fn square_name(f: int, r: int) = file_name(f) ++ show(r).

fn piece_symbol(c: int, k: int) =
  if c == 0 then
    (if k == 0 then "♔" else if k == 1 then "♕" else if k == 2 then "♖"
     else if k == 3 then "♗" else if k == 4 then "♘" else "♙")
  else
    (if k == 0 then "♚" else if k == 1 then "♛" else if k == 2 then "♜"
     else if k == 3 then "♝" else if k == 4 then "♞" else "♟").

fn color_name(c: int) = if c == 0 then "white" else "black".
fn mode_text(m: str) = if m == "bot" then "bot" else "human".

fn no_piece() = (c: -1, k: -1, f: -1, r: -1).
fn no_sq() = (f: 0, r: 0).

fn promo_kind(c: int, k: int, r: int) =
  if k == 5 && ((c == 0 && r == 8) || (c == 1 && r == 1)) then 1 else k.

// ---------- chess rules as pure functions over list<row> ----------
fn piece_at(ps: list<row>, f: int, r: int) =
  (fold ps from no_piece() with (p, acc) => if p.f == f && p.r == r then p else acc).

fn own_piece_at(ps: list<row>, c: int, f: int, r: int) = piece_at(ps, f, r).c == c.
fn empty_sq(ps: list<row>, f: int, r: int) = piece_at(ps, f, r).c == -1.

fn remove_square(ps: list<row>, f: int, r: int) =
  (fold ps from nil<row> with (p, acc) => if p.f == f && p.r == r then acc else p :: acc).

fn board_after(ps: list<row>, side: int, ff: int, fr: int, tf: int, tr: int) =
  let p = piece_at(ps, ff, fr) in
  (c: side, k: promo_kind(side, p.k, tr), f: tf, r: tr) ::
  remove_square(remove_square(ps, ff, fr), tf, tr).

fn blocked_between(ps: list<row>, ff: int, fr: int, tf: int, tr: int) =
  if ff == tf && fr != tr then
    (fold ps from false with (p, acc) =>
      acc || (p.f == ff && ((tr > fr && p.r > fr && p.r < tr) || (tr < fr && p.r < fr && p.r > tr))))
  else if fr == tr && ff != tf then
    (fold ps from false with (p, acc) =>
      acc || (p.r == fr && ((tf > ff && p.f > ff && p.f < tf) || (tf < ff && p.f < ff && p.f > tf))))
  else if abs(tf - ff) == abs(tr - fr) && tf != ff then
    (fold ps from false with (p, acc) =>
      acc || (abs(p.f - ff) == abs(p.r - fr) &&
              (tf - ff) * (p.r - fr) == (tr - fr) * (p.f - ff) &&
              ((tf > ff && p.f > ff && p.f < tf) || (tf < ff && p.f < ff && p.f > tf))))
  else false.

fn line_move(ff: int, fr: int, tf: int, tr: int) =
  (tf == ff || tr == fr || abs(tf - ff) == abs(tr - fr)) && (tf != ff || tr != fr).

fn piece_attacks(ps: list<row>, p: row, x: int, y: int) =
  if p.k == 0 then
    abs(x - p.f) <= 1 && abs(y - p.r) <= 1 && (x != p.f || y != p.r)
  else if p.k == 1 then
    line_move(p.f, p.r, x, y) && !blocked_between(ps, p.f, p.r, x, y)
  else if p.k == 2 then
    (x == p.f || y == p.r) && (x != p.f || y != p.r) && !blocked_between(ps, p.f, p.r, x, y)
  else if p.k == 3 then
    abs(x - p.f) == abs(y - p.r) && (x != p.f || y != p.r) && !blocked_between(ps, p.f, p.r, x, y)
  else if p.k == 4 then
    (abs(x - p.f) == 1 && abs(y - p.r) == 2) || (abs(x - p.f) == 2 && abs(y - p.r) == 1)
  else
    (p.c == 0 && y == p.r + 1 && abs(x - p.f) == 1) ||
    (p.c == 1 && y == p.r - 1 && abs(x - p.f) == 1).

fn attacks_square(ps: list<row>, a: int, x: int, y: int) =
  (fold ps from false with (p, acc) => acc || (p.c == a && piece_attacks(ps, p, x, y))).

fn king_sq(ps: list<row>, side: int) =
  (fold ps from no_sq() with (p, acc) => if p.c == side && p.k == 0 then (f: p.f, r: p.r) else acc).

fn king_in_check(ps: list<row>, side: int) =
  let k = king_sq(ps, side) in attacks_square(ps, other(side), k.f, k.r).

fn pawn_move_ok(ps: list<row>, p: row, tf: int, tr: int) =
  if p.c == 0 then
    (tf == p.f && tr == p.r + 1 && empty_sq(ps, tf, tr)) ||
    (tf == p.f && p.r == 2 && tr == 4 && empty_sq(ps, tf, 3) && empty_sq(ps, tf, 4)) ||
    (abs(tf - p.f) == 1 && tr == p.r + 1 && !own_piece_at(ps, 0, tf, tr) && !empty_sq(ps, tf, tr))
  else
    (tf == p.f && tr == p.r - 1 && empty_sq(ps, tf, tr)) ||
    (tf == p.f && p.r == 7 && tr == 5 && empty_sq(ps, tf, 6) && empty_sq(ps, tf, 5)) ||
    (abs(tf - p.f) == 1 && tr == p.r - 1 && !own_piece_at(ps, 1, tf, tr) && !empty_sq(ps, tf, tr)).

fn shape_ok(ps: list<row>, p: row, tf: int, tr: int) =
  if p.k == 5 then pawn_move_ok(ps, p, tf, tr)
  else if p.k == 0 then
    abs(tf - p.f) <= 1 && abs(tr - p.r) <= 1 && (tf != p.f || tr != p.r)
  else if p.k == 1 then
    line_move(p.f, p.r, tf, tr) && !blocked_between(ps, p.f, p.r, tf, tr)
  else if p.k == 2 then
    (tf == p.f || tr == p.r) && (tf != p.f || tr != p.r) && !blocked_between(ps, p.f, p.r, tf, tr)
  else if p.k == 3 then
    abs(tf - p.f) == abs(tr - p.r) && (tf != p.f || tr != p.r) && !blocked_between(ps, p.f, p.r, tf, tr)
  else
    (abs(tf - p.f) == 1 && abs(tr - p.r) == 2) || (abs(tf - p.f) == 2 && abs(tr - p.r) == 1).

fn legal(ps: list<row>, side: int, ff: int, fr: int, tf: int, tr: int) =
  in_board(ff, fr) && in_board(tf, tr) &&
  (let p = piece_at(ps, ff, fr) in
   p.c == side && !own_piece_at(ps, side, tf, tr) &&
   shape_ok(ps, p, tf, tr) &&
   !king_in_check(board_after(ps, side, ff, fr, tf, tr), side)).

fn has_legal(ps: list<row>, side: int) =
  (fold ps from false with (p, acc) =>
    acc || (p.c == side &&
      (fold files() from false with (f, accf) =>
        accf || (fold ranks() from false with (r, accr) =>
          accr || legal(ps, side, p.f, p.r, f, r))))).

fn outcome(ps: list<row>, side: int) =
  if has_legal(ps, side) then "playing"
  else if king_in_check(ps, side) then (if side == 0 then "black wins" else "white wins")
  else "draw".

// ---------- the board as page facts ----------
view square(f: int, r: int)
square(f, r) :- f in [1, 2, 3, 4, 5, 6, 7, 8], r in [1, 2, 3, 4, 5, 6, 7, 8],
  f >= 1, f <= 8, r >= 1, r <= 8.

always square(f, r) => f >= 1 && f <= 8 && r >= 1 && r <= 8.

view occupied(g: int, f: int, r: int)
occupied(g, f, r) :- piece(g, _, _, f, r).

view cell_sym(g: int, f: int, r: int, s: str)
cell_sym(g, f, r, piece_symbol(c, k)) :- piece(g, c, k, f, r).
cell_sym(g, f, r, "") :- game(g, _, _, _), square(f, r), not occupied(g, f, r).

view cells(g: int, cells: list<(int, int, str)>)
cells(g, collect((f, r, s))) :- cell_sym(g, f, r, s).
key cells(g).

view pieces(g: int, rows: list<row>)
pieces(g, collect((c: c, k: k, f: f, r: r))) :- piece(g, c, k, f, r).
key pieces(g).

// ---------- move forms and selected moves ----------
view move_white_form(rid: int, id: int, from_sq: str, to_sq: str)
move_white_form(rid, id, from_sq, to_sq) :- move_white(rid, id), form(rid, "from", from_sq), form(rid, "to", to_sq).

view move_white_missing(rid: int, id: int)
move_white_missing(rid, id) :- move_white(rid, id), not move_white_form(rid, id, _, _).

view move_black_form(rid: int, id: int, from_sq: str, to_sq: str)
move_black_form(rid, id, from_sq, to_sq) :- move_black(rid, id), form(rid, "from", from_sq), form(rid, "to", to_sq).

view move_black_missing(rid: int, id: int)
move_black_missing(rid, id) :- move_black(rid, id), not move_black_form(rid, id, _, _).

view white_move(g: int, ff: int, fr: int, tf: int, tr: int)
white_move(g, ff, fr, tf, tr) :-
  move_white(rid, g), form(rid, "from", from_sq), form(rid, "to", to_sq),
  game(g, _, 0, _), pieces(g, ps),
  valid_square(from_sq), valid_square(to_sq),
  ff = file_of(from_sq), fr = rank_of(from_sq),
  tf = file_of(to_sq), tr = rank_of(to_sq),
  ff >= 1, ff <= 8, fr >= 1, fr <= 8, tf >= 1, tf <= 8, tr >= 1, tr <= 8,
  legal(ps, 0, ff, fr, tf, tr).

view black_move(g: int, ff: int, fr: int, tf: int, tr: int)
black_move(g, ff, fr, tf, tr) :-
  move_black(rid, g), form(rid, "from", from_sq), form(rid, "to", to_sq),
  game(g, _, 1, _), pieces(g, ps),
  valid_square(from_sq), valid_square(to_sq),
  ff = file_of(from_sq), fr = rank_of(from_sq),
  tf = file_of(to_sq), tr = rank_of(to_sq),
  ff >= 1, ff <= 8, fr >= 1, fr <= 8, tf >= 1, tf <= 8, tr >= 1, tr <= 8,
  legal(ps, 1, ff, fr, tf, tr).

always white_move(g, ff, fr, tf, tr) =>
  ff >= 1 && ff <= 8 && fr >= 1 && fr <= 8 && tf >= 1 && tf <= 8 && tr >= 1 && tr <= 8.
always black_move(g, ff, fr, tf, tr) =>
  ff >= 1 && ff <= 8 && fr >= 1 && fr <= 8 && tf >= 1 && tf <= 8 && tr >= 1 && tr <= 8.

// ---------- state updates ----------
add game(rid, mode, 0, "playing") :- create(rid, mode), (mode == "human" || mode == "bot").

// Initial position, written out so the key proof is simple.
add piece(rid, 0, 2, 1, 1) :- create(rid, _).
add piece(rid, 0, 4, 2, 1) :- create(rid, _).
add piece(rid, 0, 3, 3, 1) :- create(rid, _).
add piece(rid, 0, 1, 4, 1) :- create(rid, _).
add piece(rid, 0, 0, 5, 1) :- create(rid, _).
add piece(rid, 0, 3, 6, 1) :- create(rid, _).
add piece(rid, 0, 4, 7, 1) :- create(rid, _).
add piece(rid, 0, 2, 8, 1) :- create(rid, _).
add piece(rid, 0, 5, 1, 2) :- create(rid, _).
add piece(rid, 0, 5, 2, 2) :- create(rid, _).
add piece(rid, 0, 5, 3, 2) :- create(rid, _).
add piece(rid, 0, 5, 4, 2) :- create(rid, _).
add piece(rid, 0, 5, 5, 2) :- create(rid, _).
add piece(rid, 0, 5, 6, 2) :- create(rid, _).
add piece(rid, 0, 5, 7, 2) :- create(rid, _).
add piece(rid, 0, 5, 8, 2) :- create(rid, _).
add piece(rid, 1, 2, 1, 8) :- create(rid, _).
add piece(rid, 1, 4, 2, 8) :- create(rid, _).
add piece(rid, 1, 3, 3, 8) :- create(rid, _).
add piece(rid, 1, 1, 4, 8) :- create(rid, _).
add piece(rid, 1, 0, 5, 8) :- create(rid, _).
add piece(rid, 1, 3, 6, 8) :- create(rid, _).
add piece(rid, 1, 4, 7, 8) :- create(rid, _).
add piece(rid, 1, 2, 8, 8) :- create(rid, _).
add piece(rid, 1, 5, 1, 7) :- create(rid, _).
add piece(rid, 1, 5, 2, 7) :- create(rid, _).
add piece(rid, 1, 5, 3, 7) :- create(rid, _).
add piece(rid, 1, 5, 4, 7) :- create(rid, _).
add piece(rid, 1, 5, 5, 7) :- create(rid, _).
add piece(rid, 1, 5, 6, 7) :- create(rid, _).
add piece(rid, 1, 5, 7, 7) :- create(rid, _).
add piece(rid, 1, 5, 8, 7) :- create(rid, _).

delete piece(g, _, _, ff, fr) :- white_move(g, ff, fr, _, _).
delete piece(g, _, _, tf, tr) :- white_move(g, _, _, tf, tr).
upsert piece(g, c, promo_kind(c, k, tr), tf, tr) :-
  white_move(g, ff, fr, tf, tr), piece(g, c, k, ff, fr), not black_move(g, _, _, tf, tr).

delete piece(g, _, _, ff, fr) :- black_move(g, ff, fr, _, _).
delete piece(g, _, _, tf, tr) :- black_move(g, _, _, tf, tr).
upsert piece(g, c, promo_kind(c, k, tr), tf, tr) :-
  black_move(g, ff, fr, tf, tr), piece(g, c, k, ff, fr), not white_move(g, _, _, tf, tr).

update game(id, mode, 1, outcome(board_after(ps, 0, ff, fr, tf, tr), 1)) :-
  white_move(id, ff, fr, tf, tr), game(id, mode, 0, _), pieces(id, ps).

update game(id, mode, 0, outcome(board_after(ps, 1, ff, fr, tf, tr), 0)) :-
  black_move(id, ff, fr, tf, tr), game(id, mode, 1, _), pieces(id, ps).

// ---------- properties ----------
always piece(g, c, k, f, r) => f >= 1 && f <= 8 && r >= 1 && r <= 8.
always game(id, mode, turn, st) => (turn == 0 || turn == 1) && (mode == "human" || mode == "bot").

// ---------- HTML pages ----------
fn cell_lookup(cells: list<(int, int, str)>, f: int, r: int) =
  (fold cells from "" with (c, acc) => if c.0 == f && c.1.0 == r then c.1.1 else acc).

fn board_html(cells: list<(int, int, str)>) =
  (fold [8, 7, 6, 5, 4, 3, 2, 1] from "" with (r, acc) =>
    acc ++ "<tr><th>" ++ show(r) ++ "</th>" ++
    (fold [1, 2, 3, 4, 5, 6, 7, 8] from "" with (f, row) =>
      row ++ "<td>" ++ cell_lookup(cells, f, r) ++ "</td>" ++
      (if f == 8 then "</tr>" else ""))).

fn page(g: int, mode: str, side: str, turn: int, st: str, cells: list<(int, int, str)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>Chess game " ++ show(g) ++ "</title>" ++
  "<meta http-equiv=\"refresh\" content=\"2\"></head><body>" ++
  "<h1>Game " ++ show(g) ++ " — " ++ mode_text(mode) ++ "</h1>" ++
  "<p>You are <b>" ++ side ++ "</b>. Turn: <b>" ++ color_name(turn) ++ "</b>. Status: <b>" ++ st ++ "</b>.</p>" ++
  "<p><a href=\"/\">All games</a> · <a href=\"/game/" ++ show(g) ++ "/white\">White view</a> · <a href=\"/game/" ++ show(g) ++ "/black\">Black view</a></p>" ++
  "<table border=\"1\" cellspacing=\"0\" cellpadding=\"6\">" ++
  "<tr><th></th><th>a</th><th>b</th><th>c</th><th>d</th><th>e</th><th>f</th><th>g</th><th>h</th></tr>" ++
  board_html(cells) ++
  "</table>" ++
  "<form method=\"post\" action=\"/game/" ++ show(g) ++ "/move/" ++ side ++ "\">" ++
  "<input name=\"from\" placeholder=\"e2\" maxlength=\"2\">" ++
  "<input name=\"to\" placeholder=\"e4\" maxlength=\"2\">" ++
  "<button>Move</button></form>" ++
  "</body></html>".

view game_list(rid: int, rows: list<(int, str, str)>)
game_list(rid, collect((g, mode, st))) :- home(rid), game(g, mode, _, st).

fn home_page(rows: list<(int, str, str)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>Chess</title></head><body>" ++
  "<h1>Chess</h1>" ++
  (fold rows from "" with (r, acc) =>
    acc ++ "<p>Game " ++ show(r.0) ++ " (" ++ mode_text(r.1.0) ++ ") — " ++ r.1.1 ++
    " <a href=\"/game/" ++ show(r.0) ++ "/white\">play white</a>" ++
    " <a href=\"/game/" ++ show(r.0) ++ "/black\">play black</a></p>") ++
  "<form method=\"post\" action=\"/new\"><select name=\"mode\"><option value=\"human\">human</option><option value=\"bot\">bot</option></select><button>New game</button></form>" ++
  "</body></html>".

// ---------- replies ----------
response(rid, 200, "text/html; charset=utf-8", home_page(rows)) :- home(rid), game_list(rid, rows).
response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str, str)>)) :- home(rid), not game_list(rid, _).

redirect(rid, "/game/" ++ show(rid) ++ "/white") :- create(rid, mode), (mode == "human" || mode == "bot").
response(rid, 400, "text/plain; charset=utf-8", "bad mode") :- create(rid, mode), mode != "human", mode != "bot".
response(rid, 400, "text/plain; charset=utf-8", "bad mode") :- create#bad(rid).

response(rid, 200, "text/html; charset=utf-8", page(id, mode, "white", turn, st, cs)) :-
  view_white(rid, id), game(id, mode, turn, st), cells(id, cs).
response(rid, 500, "text/plain; charset=utf-8", "no board") :-
  view_white(rid, id), game(id, _, _, _), not cells(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_white(rid, id), not game(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_white#bad(rid).

response(rid, 200, "text/html; charset=utf-8", page(id, mode, "black", turn, st, cs)) :-
  view_black(rid, id), game(id, mode, turn, st), cells(id, cs).
response(rid, 500, "text/plain; charset=utf-8", "no board") :-
  view_black(rid, id), game(id, _, _, _), not cells(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_black(rid, id), not game(id, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_black#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_white(rid, id), not game(id, _, _, _).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_white(rid, id), game(id, _, _, _), move_white_missing(rid, id).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_white(rid, id), game(id, _, _, _), not move_white_missing(rid, id), not white_move(id, _, _, _, _).
redirect(rid, "/game/" ++ show(id) ++ "/white") :- move_white(rid, id), white_move(id, _, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_white#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_black(rid, id), not game(id, _, _, _).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_black(rid, id), game(id, _, _, _), move_black_missing(rid, id).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_black(rid, id), game(id, _, _, _), not move_black_missing(rid, id), not black_move(id, _, _, _, _).
redirect(rid, "/game/" ++ show(id) ++ "/black") :- move_black(rid, id), black_move(id, _, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_black#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
