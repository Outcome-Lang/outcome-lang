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
state game(id: int, mode: str, turn: int)
key game(id).
keep game.

state piece(g: int, color: int, kind: int, f: int, r: int)
key piece(g, f, r).
keep piece.
prefer update piece.

// ---------- basic board helpers ----------
fn files() = [1, 2, 3, 4, 5, 6, 7, 8].
fn ranks_top() = [8, 7, 6, 5, 4, 3, 2, 1].
fn in_board(f: int, r: int) = f >= 1 && f <= 8 && r >= 1 && r <= 8.
fn other(c: int) = 1 - c.
fn abs(x: int) = if x < 0 then -x else x.
fn sign(x: int) = if x > 0 then 1 else if x < 0 then -1 else 0.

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

fn piece_symbol(color: int, kind: int) =
  if color == 0 then
    (if kind == 0 then "♔" else if kind == 1 then "♕" else if kind == 2 then "♖"
     else if kind == 3 then "♗" else if kind == 4 then "♘" else "♙")
  else
    (if kind == 0 then "♚" else if kind == 1 then "♛" else if kind == 2 then "♜"
     else if kind == 3 then "♝" else if kind == 4 then "♞" else "♟").

fn color_name(c: int) = if c == 0 then "white" else "black".
fn status_text(s: str) = s.
fn mode_text(m: str) = if m == "bot" then "bot" else "human".

// ---------- the board as facts ----------
view color(c: int)
color(0).
color(1).

view square(f: int, r: int)
square(f, r) :- f in [1, 2, 3, 4, 5, 6, 7, 8], r in [1, 2, 3, 4, 5, 6, 7, 8],
  f >= 1, f <= 8, r >= 1, r <= 8.

always square(f, r) => f >= 1 && f <= 8 && r >= 1 && r <= 8.

view occupied(g: int, f: int, r: int)
occupied(g, f, r) :- piece(g, _, _, f, r).

view empty(g: int, f: int, r: int)
empty(g, f, r) :- game(g, _, _), square(f, r), not occupied(g, f, r).

view cell_sym(g: int, f: int, r: int, s: str)
cell_sym(g, f, r, piece_symbol(c, k)) :- piece(g, c, k, f, r).
cell_sym(g, f, r, "") :- game(g, _, _), square(f, r), not occupied(g, f, r).

view cells(g: int, cells: list<(int, int, str)>)
cells(g, collect((f, r, s))) :- cell_sym(g, f, r, s).
key cells(g).

// ---------- chess attack and check views (current board) ----------
view blocked(g: int, ff: int, fr: int, tf: int, tr: int)
blocked(g, ff, fr, tf, tr) :- square(ff, fr), square(tf, tr), piece(g, _, _, f, r),
  ff == tf, fr != tr, f == ff,
  ((tr > fr && r > fr && r < tr) || (tr < fr && r < fr && r > tr)).
blocked(g, ff, fr, tf, tr) :- square(ff, fr), square(tf, tr), piece(g, _, _, f, r),
  fr == tr, ff != tf, r == fr,
  ((tf > ff && f > ff && f < tf) || (tf < ff && f < ff && f > tf)).
blocked(g, ff, fr, tf, tr) :- square(ff, fr), square(tf, tr), piece(g, _, _, f, r),
  abs(tf - ff) == abs(tr - fr), tf != ff, tr != fr,
  abs(f - ff) == abs(r - fr),
  (tf - ff) * (r - fr) == (tr - fr) * (f - ff),
  ((tf > ff && f > ff && f < tf) || (tf < ff && f < ff && f > tf)).

view attacks(g: int, a: int, k: int, ff: int, fr: int, x: int, y: int)
attacks(g, a, 0, ff, fr, x, y) :- piece(g, a, 0, ff, fr), square(x, y), abs(x - ff) <= 1, abs(y - fr) <= 1, (x != ff || y != fr).
attacks(g, a, 1, ff, fr, x, y) :- piece(g, a, 1, ff, fr), square(x, y), (x == ff || y == fr || abs(x - ff) == abs(y - fr)), (x != ff || y != fr), not blocked(g, ff, fr, x, y).
attacks(g, a, 2, ff, fr, x, y) :- piece(g, a, 2, ff, fr), square(x, y), (x == ff || y == fr), (x != ff || y != fr), not blocked(g, ff, fr, x, y).
attacks(g, a, 3, ff, fr, x, y) :- piece(g, a, 3, ff, fr), square(x, y), abs(x - ff) == abs(y - fr), (x != ff || y != fr), not blocked(g, ff, fr, x, y).
attacks(g, a, 4, ff, fr, x, y) :- piece(g, a, 4, ff, fr), square(x, y),
  ((abs(x - ff) == 1 && abs(y - fr) == 2) || (abs(x - ff) == 2 && abs(y - fr) == 1)).
attacks(g, a, 5, ff, fr, x, y) :- piece(g, a, 5, ff, fr), square(x, y),
  ((a == 0 && y == fr + 1 && abs(x - ff) == 1) || (a == 1 && y == fr - 1 && abs(x - ff) == 1)).

view attacks_square(g: int, a: int, x: int, y: int)
attacks_square(g, a, x, y) :- attacks(g, a, k, ff, fr, x, y).

view in_check(g: int, side: int)
in_check(g, side) :- piece(g, side, 0, kf, kr), attacks_square(g, a, kf, kr), a != side.

// ---------- legal moves on the current board ----------
fn promo_kind(c: int, k: int, r: int) =
  if k == 5 && ((c == 0 && r == 8) || (c == 1 && r == 1)) then 1 else k.

view own_piece_at(g: int, c: int, f: int, r: int)
own_piece_at(g, c, f, r) :- piece(g, c, _, f, r).

view enemy_piece_at(g: int, c: int, f: int, r: int)
enemy_piece_at(g, c, f, r) :- color(c), piece(g, a, _, f, r), a != c.

view path_blocked(g: int, ff: int, fr: int, tf: int, tr: int)
path_blocked(g, ff, fr, tf, tr) :- blocked(g, ff, fr, tf, tr).

view basic_move(g: int, c: int, k: int, ff: int, fr: int, tf: int, tr: int)
basic_move(g, c, 0, ff, fr, tf, tr) :- piece(g, c, 0, ff, fr), square(tf, tr), not own_piece_at(g, c, tf, tr),
  abs(tf - ff) <= 1, abs(tr - fr) <= 1, (tf != ff || tr != fr).
basic_move(g, c, 1, ff, fr, tf, tr) :- piece(g, c, 1, ff, fr), square(tf, tr), not own_piece_at(g, c, tf, tr),
  (tf == ff || tr == fr || abs(tf - ff) == abs(tr - fr)), (tf != ff || tr != fr),
  not path_blocked(g, ff, fr, tf, tr).
basic_move(g, c, 2, ff, fr, tf, tr) :- piece(g, c, 2, ff, fr), square(tf, tr), not own_piece_at(g, c, tf, tr),
  (tf == ff || tr == fr), (tf != ff || tr != fr),
  not path_blocked(g, ff, fr, tf, tr).
basic_move(g, c, 3, ff, fr, tf, tr) :- piece(g, c, 3, ff, fr), square(tf, tr), not own_piece_at(g, c, tf, tr),
  abs(tf - ff) == abs(tr - fr), (tf != ff || tr != fr),
  not path_blocked(g, ff, fr, tf, tr).
basic_move(g, c, 4, ff, fr, tf, tr) :- piece(g, c, 4, ff, fr), square(tf, tr), not own_piece_at(g, c, tf, tr),
  ((abs(tf - ff) == 1 && abs(tr - fr) == 2) || (abs(tf - ff) == 2 && abs(tr - fr) == 1)).

view pawn_move(g: int, c: int, ff: int, fr: int, tf: int, tr: int)
pawn_move(g, 0, ff, fr, tf, tr) :- piece(g, 0, 5, ff, fr), square(tf, tr), tf == ff, tr == fr + 1, empty(g, tf, tr).
pawn_move(g, 0, ff, fr, tf, tr) :- piece(g, 0, 5, ff, fr), square(tf, tr), tf == ff, fr == 2, tr == 4, empty(g, tf, 3), empty(g, tf, 4).
pawn_move(g, 0, ff, fr, tf, tr) :- piece(g, 0, 5, ff, fr), square(tf, tr), abs(tf - ff) == 1, tr == fr + 1, enemy_piece_at(g, 0, tf, tr).
pawn_move(g, 1, ff, fr, tf, tr) :- piece(g, 1, 5, ff, fr), square(tf, tr), tf == ff, tr == fr - 1, empty(g, tf, tr).
pawn_move(g, 1, ff, fr, tf, tr) :- piece(g, 1, 5, ff, fr), square(tf, tr), tf == ff, fr == 7, tr == 5, empty(g, tf, 6), empty(g, tf, 5).
pawn_move(g, 1, ff, fr, tf, tr) :- piece(g, 1, 5, ff, fr), square(tf, tr), abs(tf - ff) == 1, tr == fr - 1, enemy_piece_at(g, 1, tf, tr).

// The hypothetical board after a candidate move, used to test whether the mover's own
// king is left in check.
view post_piece(g: int, ms: int, mf: int, mr: int, mtf: int, mtr: int, c: int, k: int, f: int, r: int)
post_piece(g, ms, mf, mr, mtf, mtr, ms, promo_kind(ms, k, mtr), mtf, mtr) :-
  game(g, _, _), piece(g, ms, k, mf, mr), square(mtf, mtr).
post_piece(g, ms, mf, mr, mtf, mtr, c, k, f, r) :-
  game(g, _, _), piece(g, ms, _, mf, mr), square(mtf, mtr), piece(g, c, k, f, r),
  (f != mf || r != mr), (f != mtf || r != mtr).

view post_blocked(g: int, ms: int, mf: int, mr: int, mtf: int, mtr: int, ff: int, fr: int, tf: int, tr: int)
post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, tf, tr) :-
  square(ff, fr), square(tf, tr), post_piece(g, ms, mf, mr, mtf, mtr, _, _, f, r),
  ff == tf, fr != tr, f == ff,
  ((tr > fr && r > fr && r < tr) || (tr < fr && r < fr && r > tr)).
post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, tf, tr) :-
  square(ff, fr), square(tf, tr), post_piece(g, ms, mf, mr, mtf, mtr, _, _, f, r),
  fr == tr, ff != tf, r == fr,
  ((tf > ff && f > ff && f < tf) || (tf < ff && f < ff && f > tf)).
post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, tf, tr) :-
  square(ff, fr), square(tf, tr), post_piece(g, ms, mf, mr, mtf, mtr, _, _, f, r),
  abs(tf - ff) == abs(tr - fr), tf != ff, tr != fr,
  abs(f - ff) == abs(r - fr),
  (tf - ff) * (r - fr) == (tr - fr) * (f - ff),
  ((tf > ff && f > ff && f < tf) || (tf < ff && f < ff && f > tf)).

view post_attacks(g: int, ms: int, mf: int, mr: int, mtf: int, mtr: int, a: int, x: int, y: int)
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 0, ff, fr), square(x, y),
  abs(x - ff) <= 1, abs(y - fr) <= 1, (x != ff || y != fr).
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 1, ff, fr), square(x, y),
  (x == ff || y == fr || abs(x - ff) == abs(y - fr)), (x != ff || y != fr),
  not post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, x, y).
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 2, ff, fr), square(x, y),
  (x == ff || y == fr), (x != ff || y != fr),
  not post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, x, y).
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 3, ff, fr), square(x, y),
  abs(x - ff) == abs(y - fr), (x != ff || y != fr),
  not post_blocked(g, ms, mf, mr, mtf, mtr, ff, fr, x, y).
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 4, ff, fr), square(x, y),
  ((abs(x - ff) == 1 && abs(y - fr) == 2) || (abs(x - ff) == 2 && abs(y - fr) == 1)).
post_attacks(g, ms, mf, mr, mtf, mtr, a, x, y) :-
  post_piece(g, ms, mf, mr, mtf, mtr, a, 5, ff, fr), square(x, y),
  ((a == 0 && y == fr + 1 && abs(x - ff) == 1) || (a == 1 && y == fr - 1 && abs(x - ff) == 1)).

view king_after(g: int, side: int, mf: int, mr: int, mtf: int, mtr: int, kf: int, kr: int)
king_after(g, side, mf, mr, mtf, mtr, mtf, mtr) :- piece(g, side, 0, mf, mr), square(mtf, mtr).
king_after(g, side, mf, mr, mtf, mtr, kf, kr) :-
  piece(g, side, _, mf, mr), piece(g, side, 0, kf, kr), square(mtf, mtr), (kf != mf || kr != mr).

view in_check_after(g: int, side: int, mf: int, mr: int, mtf: int, mtr: int)
in_check_after(g, side, mf, mr, mtf, mtr) :-
  king_after(g, side, mf, mr, mtf, mtr, kf, kr),
  post_attacks(g, side, mf, mr, mtf, mtr, a, kf, kr),
  a != side.

view legal_move(g: int, side: int, ff: int, fr: int, tf: int, tr: int)
legal_move(g, side, ff, fr, tf, tr) :-
  piece(g, side, k, ff, fr), square(tf, tr), k != 5,
  basic_move(g, side, k, ff, fr, tf, tr),
  not in_check_after(g, side, ff, fr, tf, tr).
legal_move(g, side, ff, fr, tf, tr) :-
  piece(g, side, 5, ff, fr), square(tf, tr),
  pawn_move(g, side, ff, fr, tf, tr),
  not in_check_after(g, side, ff, fr, tf, tr).

always legal_move(g, side, ff, fr, tf, tr) =>
  ff >= 1 && ff <= 8 && fr >= 1 && fr <= 8 && tf >= 1 && tf <= 8 && tr >= 1 && tr <= 8.

view has_legal_move(g: int, side: int)
has_legal_move(g, side) :- legal_move(g, side, _, _, _, _).

view status(g: int, s: str)
status(g, "playing") :- game(g, _, turn), has_legal_move(g, turn).
status(g, "white wins") :- game(g, _, turn), turn == 1, not has_legal_move(g, turn), in_check(g, turn).
status(g, "black wins") :- game(g, _, turn), turn == 0, not has_legal_move(g, turn), in_check(g, turn).
status(g, "draw") :- game(g, _, turn), not has_legal_move(g, turn), not in_check(g, turn).
key status(g).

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
  game(g, _, 0),
  valid_square(from_sq), valid_square(to_sq),
  ff = file_of(from_sq), fr = rank_of(from_sq),
  tf = file_of(to_sq), tr = rank_of(to_sq),
  legal_move(g, 0, ff, fr, tf, tr).

view black_move(g: int, ff: int, fr: int, tf: int, tr: int)
black_move(g, ff, fr, tf, tr) :-
  move_black(rid, g), form(rid, "from", from_sq), form(rid, "to", to_sq),
  game(g, _, 1),
  valid_square(from_sq), valid_square(to_sq),
  ff = file_of(from_sq), fr = rank_of(from_sq),
  tf = file_of(to_sq), tr = rank_of(to_sq),
  legal_move(g, 1, ff, fr, tf, tr).

// ---------- state updates ----------
add game(rid, mode, 0) :- create(rid, mode), (mode == "human" || mode == "bot").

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

update game(id, mode, 1) :- white_move(id, _, _, _, _), game(id, mode, 0).
update game(id, mode, 0) :- black_move(id, _, _, _, _), game(id, mode, 1).

// ---------- properties ----------
always piece(g, c, k, f, r) => f >= 1 && f <= 8 && r >= 1 && r <= 8.
always game(id, mode, turn) => (turn == 0 || turn == 1) && (mode == "human" || mode == "bot").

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
  "<p>You are <b>" ++ side ++ "</b>. Turn: <b>" ++ color_name(turn) ++ "</b>. Status: <b>" ++ status_text(st) ++ "</b>.</p>" ++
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
game_list(rid, collect((g, mode, st))) :- home(rid), game(g, mode, _), status(g, st).

fn home_page(rows: list<(int, str, str)>) =
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>Chess</title></head><body>" ++
  "<h1>Chess</h1>" ++
  (fold rows from "" with (r, acc) =>
    acc ++ "<p>Game " ++ show(r.0) ++ " (" ++ mode_text(r.1.0) ++ ") — " ++ status_text(r.1.1) ++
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
  view_white(rid, id), game(id, mode, turn), status(id, st), cells(id, cs).
response(rid, 500, "text/plain; charset=utf-8", "no status") :-
  view_white(rid, id), game(id, _, _), not status(id, _).
response(rid, 500, "text/plain; charset=utf-8", "no board") :-
  view_white(rid, id), game(id, _, _), status(id, _), not cells(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_white(rid, id), not game(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_white#bad(rid).

response(rid, 200, "text/html; charset=utf-8", page(id, mode, "black", turn, st, cs)) :-
  view_black(rid, id), game(id, mode, turn), status(id, st), cells(id, cs).
response(rid, 500, "text/plain; charset=utf-8", "no status") :-
  view_black(rid, id), game(id, _, _), not status(id, _).
response(rid, 500, "text/plain; charset=utf-8", "no board") :-
  view_black(rid, id), game(id, _, _), status(id, _), not cells(id, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_black(rid, id), not game(id, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- view_black#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_white(rid, id), not game(id, _, _).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_white(rid, id), game(id, _, _), move_white_missing(rid, id).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_white(rid, id), game(id, _, _), not move_white_missing(rid, id), not white_move(id, _, _, _, _).
redirect(rid, "/game/" ++ show(id) ++ "/white") :- move_white(rid, id), white_move(id, _, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_white#bad(rid).

response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_black(rid, id), not game(id, _, _).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_black(rid, id), game(id, _, _), move_black_missing(rid, id).
response(rid, 400, "text/plain; charset=utf-8", "illegal move") :- move_black(rid, id), game(id, _, _), not move_black_missing(rid, id), not black_move(id, _, _, _, _).
redirect(rid, "/game/" ++ show(id) ++ "/black") :- move_black(rid, id), black_move(id, _, _, _, _).
response(rid, 404, "text/plain; charset=utf-8", "no such game") :- move_black#bad(rid).

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
response(rid, 404, "text/plain; charset=utf-8", "not found") :- unrouted(rid), not odd_method(rid).
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- unrouted(rid), odd_method(rid).
