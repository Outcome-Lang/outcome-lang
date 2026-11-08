input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str) {
  key rid.
}

state game(id: int, mode: str, turn: str) {
  key id.
}

state piece(gid: int, file: int, rank: int, color: str, kind: str) {
  key gid, file, rank.
}

always piece(gid, file, rank, color, kind) =>
  file >= 1 && file <= 8 && rank >= 1 && rank <= 8.

view square(file: int, rank: int)
square(f, r) :- f in [1, 2, 3, 4, 5, 6, 7, 8], r in [1, 2, 3, 4, 5, 6, 7, 8].

fn opp(c: str) = if c == "white" then "black" else "white".

fn sym(c: str, k: str) =
  if c == "white" then
    (if k == "king" then "♔" else
     if k == "queen" then "♕" else
     if k == "rook" then "♖" else
     if k == "bishop" then "♗" else
     if k == "knight" then "♘" else "♙")
  else
    (if k == "king" then "♚" else
     if k == "queen" then "♛" else
     if k == "rook" then "♜" else
     if k == "bishop" then "♝" else
     if k == "knight" then "♞" else "♟").

fn game_line(id: int, mode: str, status: str) =
  "<li>Game " ++ show(id) ++ " (" ++ mode ++ ", " ++ status ++ ") " ++
  "<a href=\"/game/" ++ show(id) ++ "/white\">white</a> " ++
  "<a href=\"/game/" ++ show(id) ++ "/black\">black</a></li>".

fn home_page(rows: list<(int, str)>) =
  "<!doctype html><title>chess</title><h1>chess</h1><ul>" ++
  join(fold rows from nil<str> with (r, acc) => r.1 :: acc) ++
  "</ul><form method=\"post\" action=\"/new\"><input name=\"mode\" placeholder=\"human or bot\"><button>new game</button></form>".

fn cell_sym(rows: list<(int, int, str)>, f: int, r: int) =
  fold rows from "." with (c, acc) => if c.0 == f && c.1.0 == r then c.1.1 else acc.

fn rank_row(rows: list<(int, int, str)>, r: int) =
  "<tr><th>" ++ show(r) ++ "</th>" ++
  join(fold [1, 2, 3, 4, 5, 6, 7, 8] from nil<str> with (f, acc) =>
    ("<td>" ++ cell_sym(rows, f, r) ++ "</td>") :: acc) ++
  "</tr>".

fn board_table(rows: list<(int, int, str)>) =
  "<table>" ++
  join(fold [8, 7, 6, 5, 4, 3, 2, 1] from nil<str> with (r, acc) =>
    rank_row(rows, r) :: acc) ++
  "<tr><th></th><th>a</th><th>b</th><th>c</th><th>d</th><th>e</th><th>f</th><th>g</th><th>h</th></tr></table>".

fn board_page(id: int, side: str, mode: str, turn: str, status: str, rows: list<(int, int, str)>) =
  "<!doctype html><meta http-equiv=\"refresh\" content=\"2\"><title>game " ++ show(id) ++ "</title>" ++
  "<h1>game " ++ show(id) ++ " (" ++ mode ++ ")</h1><p>you are " ++ side ++ "; turn: " ++ turn ++ "; status: " ++ status ++ "</p>" ++
  board_table(rows) ++
  "<form method=\"post\" action=\"/game/" ++ show(id) ++ "/move/" ++ side ++ "\">" ++
  "<input name=\"from\" placeholder=\"e2\"><input name=\"to\" placeholder=\"e4\"><button>move</button></form>".

// ---- starting position ------------------------------------------------------

view start_square(f: int, r: int, color: str, kind: str)
start_square(f, 1, "white", "rook") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 1 || f == 8).
start_square(f, 1, "white", "knight") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 2 || f == 7).
start_square(f, 1, "white", "bishop") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 3 || f == 6).
start_square(f, 1, "white", "queen") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], f == 4.
start_square(f, 1, "white", "king") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], f == 5.
start_square(f, 2, "white", "pawn") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8].
start_square(f, 8, "black", "rook") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 1 || f == 8).
start_square(f, 8, "black", "knight") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 2 || f == 7).
start_square(f, 8, "black", "bishop") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], (f == 3 || f == 6).
start_square(f, 8, "black", "queen") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], f == 4.
start_square(f, 8, "black", "king") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8], f == 5.
start_square(f, 7, "black", "pawn") :-
  f in [1, 2, 3, 4, 5, 6, 7, 8].

// ---- directions -------------------------------------------------------------

view slide_dir(kind: str, dx: int, dy: int)
slide_dir("rook", dx, dy) :-
  dx in [-1, 0, 1], dy in [-1, 0, 1], (dx == 0 || dy == 0), (dx != 0 || dy != 0).
slide_dir("bishop", dx, dy) :-
  dx in [-1, 0, 1], dy in [-1, 0, 1], dx != 0, dy != 0.
slide_dir("queen", dx, dy) :-
  slide_dir("rook", dx, dy) || slide_dir("bishop", dx, dy).

view knight_delta(dx: int, dy: int)
knight_delta(dx, dy) :-
  dx in [-2, -1, 1, 2], dy in [-2, -1, 1, 2], dx * dx + dy * dy == 5.

view king_delta(dx: int, dy: int)
king_delta(dx, dy) :-
  dx in [-1, 0, 1], dy in [-1, 0, 1], (dx != 0 || dy != 0).

view steps(n: int)
steps(n) :- n in [1, 2, 3, 4, 5, 6, 7].

// A piece is between the start square and the square n steps away.
view blocked(gid: int, f: int, r: int, dx: int, dy: int, n: int)
blocked(gid, f, r, dx, dy, n) :-
  slide_dir(_, dx, dy), square(f, r), n in [1, 2, 3, 4, 5, 6, 7],
  m in [1, 2, 3, 4, 5, 6, 7], m < n,
  piece(gid, f + dx * m, r + dy * m, _, _).

// ---- pseudo-legal moves on the current board ---------------------------------

view pawn_move(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
pawn_move(gid, f, r, f, r + 1, "white") :-
  piece(gid, f, r, "white", "pawn"), r + 1 <= 8, not piece(gid, f, r + 1, _, _).
pawn_move(gid, f, 2, f, 4, "white") :-
  piece(gid, f, 2, "white", "pawn"),
  not piece(gid, f, 3, _, _), not piece(gid, f, 4, _, _).
pawn_move(gid, f, r, f - 1, r + 1, "white") :-
  piece(gid, f, r, "white", "pawn"), f - 1 >= 1, r + 1 <= 8,
  piece(gid, f - 1, r + 1, "black", _).
pawn_move(gid, f, r, f + 1, r + 1, "white") :-
  piece(gid, f, r, "white", "pawn"), f + 1 <= 8, r + 1 <= 8,
  piece(gid, f + 1, r + 1, "black", _).

pawn_move(gid, f, r, f, r - 1, "black") :-
  piece(gid, f, r, "black", "pawn"), r - 1 >= 1, not piece(gid, f, r - 1, _, _).
pawn_move(gid, f, 7, f, 5, "black") :-
  piece(gid, f, 7, "black", "pawn"),
  not piece(gid, f, 6, _, _), not piece(gid, f, 5, _, _).
pawn_move(gid, f, r, f - 1, r - 1, "black") :-
  piece(gid, f, r, "black", "pawn"), f - 1 >= 1, r - 1 >= 1,
  piece(gid, f - 1, r - 1, "white", _).
pawn_move(gid, f, r, f + 1, r - 1, "black") :-
  piece(gid, f, r, "black", "pawn"), f + 1 <= 8, r - 1 >= 1,
  piece(gid, f + 1, r - 1, "white", _).

view knight_move(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
knight_move(gid, f, r, f + dx, r + dy, color) :-
  piece(gid, f, r, color, "knight"), knight_delta(dx, dy),
  square(f + dx, r + dy), not piece(gid, f + dx, r + dy, color, _).

view king_move(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
king_move(gid, f, r, f + dx, r + dy, color) :-
  piece(gid, f, r, color, "king"), king_delta(dx, dy),
  square(f + dx, r + dy), not piece(gid, f + dx, r + dy, color, _).

view slide_move(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
slide_move(gid, f, r, f + dx * n, r + dy * n, color) :-
  piece(gid, f, r, color, kind), slide_dir(kind, dx, dy), steps(n),
  square(f + dx * n, r + dy * n),
  not piece(gid, f + dx * n, r + dy * n, color, _),
  not blocked(gid, f, r, dx, dy, n).

view pseudo(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
pseudo(gid, ff, fr, tf, tr, color) :- pawn_move(gid, ff, fr, tf, tr, color).
pseudo(gid, ff, fr, tf, tr, color) :- knight_move(gid, ff, fr, tf, tr, color).
pseudo(gid, ff, fr, tf, tr, color) :- king_move(gid, ff, fr, tf, tr, color).
pseudo(gid, ff, fr, tf, tr, color) :- slide_move(gid, ff, fr, tf, tr, color).

// ---- board after a candidate move -------------------------------------------

view after_piece(gid: int, ff: int, fr: int, tf: int, tr: int,
                 pf: int, pr: int, color: str, kind: str)
after_piece(gid, ff, fr, tf, tr, tf, tr, color, kind) :-
  square(ff, fr), square(tf, tr), piece(gid, ff, fr, color, kind).
after_piece(gid, ff, fr, tf, tr, pf, pr, color, kind) :-
  square(ff, fr), square(tf, tr), piece(gid, pf, pr, color, kind),
  (pf != ff || pr != fr), (pf != tf || pr != tr).

key after_piece(gid, ff, fr, tf, tr, pf, pr).

// ---- attack on the current board ---------------------------------------------

view pawn_attack(gid: int, color: str, af: int, ar: int)
pawn_attack(gid, "white", pf - 1, pr + 1) :-
  piece(gid, pf, pr, "white", "pawn"), pf - 1 >= 1, pr + 1 <= 8.
pawn_attack(gid, "white", pf + 1, pr + 1) :-
  piece(gid, pf, pr, "white", "pawn"), pf + 1 <= 8, pr + 1 <= 8.
pawn_attack(gid, "black", pf - 1, pr - 1) :-
  piece(gid, pf, pr, "black", "pawn"), pf - 1 >= 1, pr - 1 >= 1.
pawn_attack(gid, "black", pf + 1, pr - 1) :-
  piece(gid, pf, pr, "black", "pawn"), pf + 1 <= 8, pr - 1 >= 1.

view knight_attack(gid: int, color: str, af: int, ar: int)
knight_attack(gid, color, pf + dx, pr + dy) :-
  piece(gid, pf, pr, color, "knight"), knight_delta(dx, dy),
  square(pf + dx, pr + dy).

view king_attack(gid: int, color: str, af: int, ar: int)
king_attack(gid, color, pf + dx, pr + dy) :-
  piece(gid, pf, pr, color, "king"), king_delta(dx, dy),
  square(pf + dx, pr + dy).

view slide_attack(gid: int, color: str, af: int, ar: int)
slide_attack(gid, color, f + dx * n, r + dy * n) :-
  piece(gid, f, r, color, kind), slide_dir(kind, dx, dy), steps(n),
  square(f + dx * n, r + dy * n),
  not piece(gid, f + dx * n, r + dy * n, color, _),
  not blocked(gid, f, r, dx, dy, n).

view attack(gid: int, color: str, file: int, rank: int)
attack(gid, color, file, rank) :- pawn_attack(gid, color, file, rank).
attack(gid, color, file, rank) :- knight_attack(gid, color, file, rank).
attack(gid, color, file, rank) :- king_attack(gid, color, file, rank).
attack(gid, color, file, rank) :- slide_attack(gid, color, file, rank).

view check(gid: int, color: str)
check(gid, color) :-
  piece(gid, kf, kr, color, "king"), attack(gid, opp(color), kf, kr).

// ---- attack on the board after a candidate move -------------------------------

view after_blocked(gid: int, ff: int, fr: int, tf: int, tr: int,
                   f: int, r: int, dx: int, dy: int, n: int)
after_blocked(gid, ff, fr, tf, tr, f, r, dx, dy, n) :-
  after_piece(gid, ff, fr, tf, tr, _, _, _, _),
  slide_dir(_, dx, dy), square(f, r), n in [1, 2, 3, 4, 5, 6, 7],
  m in [1, 2, 3, 4, 5, 6, 7], m < n,
  after_piece(gid, ff, fr, tf, tr, f + dx * m, r + dy * m, _, _).

view after_pawn_attack(gid: int, ff: int, fr: int, tf: int, tr: int,
                       color: str, af: int, ar: int)
after_pawn_attack(gid, ff, fr, tf, tr, "white", pf - 1, pr + 1) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, "white", "pawn"), pf - 1 >= 1, pr + 1 <= 8.
after_pawn_attack(gid, ff, fr, tf, tr, "white", pf + 1, pr + 1) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, "white", "pawn"), pf + 1 <= 8, pr + 1 <= 8.
after_pawn_attack(gid, ff, fr, tf, tr, "black", pf - 1, pr - 1) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, "black", "pawn"), pf - 1 >= 1, pr - 1 >= 1.
after_pawn_attack(gid, ff, fr, tf, tr, "black", pf + 1, pr - 1) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, "black", "pawn"), pf + 1 <= 8, pr - 1 >= 1.

view after_knight_attack(gid: int, ff: int, fr: int, tf: int, tr: int,
                         color: str, af: int, ar: int)
after_knight_attack(gid, ff, fr, tf, tr, color, pf + dx, pr + dy) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, color, "knight"), knight_delta(dx, dy),
  square(pf + dx, pr + dy).

view after_king_attack(gid: int, ff: int, fr: int, tf: int, tr: int,
                       color: str, af: int, ar: int)
after_king_attack(gid, ff, fr, tf, tr, color, pf + dx, pr + dy) :-
  after_piece(gid, ff, fr, tf, tr, pf, pr, color, "king"), king_delta(dx, dy),
  square(pf + dx, pr + dy).

view after_slide_attack(gid: int, ff: int, fr: int, tf: int, tr: int,
                        color: str, af: int, ar: int)
after_slide_attack(gid, ff, fr, tf, tr, color, f + dx * n, r + dy * n) :-
  after_piece(gid, ff, fr, tf, tr, f, r, color, kind), slide_dir(kind, dx, dy), steps(n),
  square(f + dx * n, r + dy * n),
  not after_piece(gid, ff, fr, tf, tr, f + dx * n, r + dy * n, color, _),
  not after_blocked(gid, ff, fr, tf, tr, f, r, dx, dy, n).

view after_attack(gid: int, ff: int, fr: int, tf: int, tr: int,
                  color: str, file: int, rank: int)
after_attack(gid, ff, fr, tf, tr, color, file, rank) :-
  after_pawn_attack(gid, ff, fr, tf, tr, color, file, rank).
after_attack(gid, ff, fr, tf, tr, color, file, rank) :-
  after_knight_attack(gid, ff, fr, tf, tr, color, file, rank).
after_attack(gid, ff, fr, tf, tr, color, file, rank) :-
  after_king_attack(gid, ff, fr, tf, tr, color, file, rank).
after_attack(gid, ff, fr, tf, tr, color, file, rank) :-
  after_slide_attack(gid, ff, fr, tf, tr, color, file, rank).

view after_king_square(gid: int, moving_color: str, ff: int, fr: int, tf: int, tr: int,
                       kf: int, kr: int)
after_king_square(gid, moving_color, ff, fr, tf, tr, kf, kr) :-
  after_piece(gid, ff, fr, tf, tr, kf, kr, moving_color, "king").

view after_check(gid: int, moving_color: str, ff: int, fr: int, tf: int, tr: int)
after_check(gid, moving_color, ff, fr, tf, tr) :-
  after_king_square(gid, moving_color, ff, fr, tf, tr, kf, kr),
  after_attack(gid, ff, fr, tf, tr, opp(moving_color), kf, kr).

view legal_move(gid: int, ff: int, fr: int, tf: int, tr: int, color: str)
legal_move(gid, ff, fr, tf, tr, color) :-
  pseudo(gid, ff, fr, tf, tr, color),
  not after_check(gid, color, ff, fr, tf, tr).

view has_legal(gid: int, color: str)
has_legal(gid, color) :- legal_move(gid, _, _, _, _, color).

view status_of(id: int, status: str)
status_of(id, "playing") :- game(id, _, turn), has_legal(id, turn).
status_of(id, "white wins") :- game(id, _, "black"), not has_legal(id, "black"), check(id, "black").
status_of(id, "black wins") :- game(id, _, "white"), not has_legal(id, "white"), check(id, "white").
status_of(id, "draw") :- game(id, _, turn), not has_legal(id, turn), not check(id, turn).

key status_of(id).

// ---- routes -----------------------------------------------------------------

view valid_mode(mode: str)
valid_mode(mode) :- mode in ["human", "bot"].

route POST "/new" form(mode: str) {
  next game(rid, "human", "white") :- mode == "human".
  next game(rid, "bot", "white") :- mode == "bot".
  next piece(rid, f, r, color, kind) :- valid_mode(mode),
    start_square(f, r, color, kind), f >= 1, f <= 8, r >= 1, r <= 8.
  redirect(rid, "/game/" ++ show(rid) ++ "/white") :- mode == "human".
  redirect(rid, "/game/" ++ show(rid) ++ "/white") :- mode == "bot".
  response(rid, 400, "text/plain; charset=utf-8", "bad mode") :-
    mode != "human", mode != "bot".
  bad: response(rid, 400, "text/plain; charset=utf-8", "bad mode").
}

view home_rows(rid: int, rows: list<(int, str)>)
home_rows(rid, collect((id, game_line(id, mode, status)))) :-
  home(rid), game(id, mode, _), status_of(id, status).

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :- home_rows(rid, rs).
  response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str)>)) :- not home_rows(rid, _).
}

view white_game(rid: int, id: str, gid: int)
white_game(rid, id, gid) :- white_page(rid, id), some(gid) = int(id), game(gid, _, _).

view white_rows(rid: int, gid: int, rows: list<(int, int, str)>)
white_rows(rid, gid, collect((file, rank, sym(color, kind)))) :-
  white_page(rid, id), some(gid) = int(id), piece(gid, file, rank, color, kind).

view white_view(rid: int, id: str, gid: int, mode: str, turn: str, status: str, rows: list<(int, int, str)>)
white_view(rid, id, gid, mode, turn, status, rows) :-
  white_game(rid, id, gid), game(gid, mode, turn), status_of(gid, status),
  white_rows(rid, gid, rows).
white_view(rid, id, gid, mode, turn, status, nil<(int, int, str)>) :-
  white_game(rid, id, gid), game(gid, mode, turn), status_of(gid, status),
  not white_rows(rid, gid, _).

key white_view(rid).

route GET "/game/{id: str}/white" as white_page {
  response(rid, 200, "text/html; charset=utf-8",
    board_page(gid, "white", mode, turn, status, rows)) :-
    white_view(rid, id, gid, mode, turn, status, rows).
  response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    not white_view(rid, id, _, _, _, _, _).
}

view black_game(rid: int, id: str, gid: int)
black_game(rid, id, gid) :- black_page(rid, id), some(gid) = int(id), game(gid, _, _).

view black_rows(rid: int, gid: int, rows: list<(int, int, str)>)
black_rows(rid, gid, collect((file, rank, sym(color, kind)))) :-
  black_page(rid, id), some(gid) = int(id), piece(gid, file, rank, color, kind).

view black_view(rid: int, id: str, gid: int, mode: str, turn: str, status: str, rows: list<(int, int, str)>)
black_view(rid, id, gid, mode, turn, status, rows) :-
  black_game(rid, id, gid), game(gid, mode, turn), status_of(gid, status),
  black_rows(rid, gid, rows).
black_view(rid, id, gid, mode, turn, status, nil<(int, int, str)>) :-
  black_game(rid, id, gid), game(gid, mode, turn), status_of(gid, status),
  not black_rows(rid, gid, _).

key black_view(rid).

route GET "/game/{id: str}/black" as black_page {
  response(rid, 200, "text/html; charset=utf-8",
    board_page(gid, "black", mode, turn, status, rows)) :-
    black_view(rid, id, gid, mode, turn, status, rows).
  response(rid, 404, "text/plain; charset=utf-8", "not found") :-
    not black_view(rid, id, _, _, _, _, _).
}

// ---- move decoding and effects -----------------------------------------------

view white_move_action(rid: int, id: str, gid: int, ff: int, fr: int, tf: int, tr: int)
white_move_action(rid, id, gid, ff, fr, tf, tr) :-
  white_move(rid, id), some(gid) = int(id),
  game(gid, _, "white"), status_of(gid, "playing"),
  form(rid, "from", from_s), form(rid, "to", to_s),
  len(from_s) == 2, byte(from_s, 0) >= 97, byte(from_s, 0) <= 104,
  byte(from_s, 1) >= 49, byte(from_s, 1) <= 56,
  len(to_s) == 2, byte(to_s, 0) >= 97, byte(to_s, 0) <= 104,
  byte(to_s, 1) >= 49, byte(to_s, 1) <= 56,
  ff = byte(from_s, 0) - 96, fr = byte(from_s, 1) - 48,
  tf = byte(to_s, 0) - 96, tr = byte(to_s, 1) - 48,
  legal_move(gid, ff, fr, tf, tr, "white").

view black_move_action(rid: int, id: str, gid: int, ff: int, fr: int, tf: int, tr: int)
black_move_action(rid, id, gid, ff, fr, tf, tr) :-
  black_move(rid, id), some(gid) = int(id),
  game(gid, "human", "black"), status_of(gid, "playing"),
  form(rid, "from", from_s), form(rid, "to", to_s),
  len(from_s) == 2, byte(from_s, 0) >= 97, byte(from_s, 0) <= 104,
  byte(from_s, 1) >= 49, byte(from_s, 1) <= 56,
  len(to_s) == 2, byte(to_s, 0) >= 97, byte(to_s, 0) <= 104,
  byte(to_s, 1) >= 49, byte(to_s, 1) <= 56,
  ff = byte(from_s, 0) - 96, fr = byte(from_s, 1) - 48,
  tf = byte(to_s, 0) - 96, tr = byte(to_s, 1) - 48,
  legal_move(gid, ff, fr, tf, tr, "black").

view moved(gid: int)
moved(gid) :- white_move_action(_, _, gid, _, _, _, _).
moved(gid) :- black_move_action(_, _, gid, _, _, _, _).

fn promoted(kind: str, rank: int, color: str) =
  if kind == "pawn" && ((color == "white" && rank == 8) || (color == "black" && rank == 1)) then "queen" else kind.

next game(gid, mode, "black") :-
  white_move_action(_, _, gid, _, _, _, _), game(gid, mode, "white"),
  not route_post_new(gid, _).
next game(gid, mode, "white") :-
  black_move_action(_, _, gid, _, _, _, _), game(gid, mode, "black"),
  not route_post_new(gid, _).
next game(gid, mode, turn) :-
  game(gid, mode, turn), not moved(gid), not route_post_new(gid, _).

next piece(gid, f, r, color, kind) :-
  white_move_action(_, _, gid, ff, fr, tf, tr),
  after_piece(gid, ff, fr, tf, tr, f, r, color, kind0),
  kind = promoted(kind0, r, color),
  f >= 1, f <= 8, r >= 1, r <= 8, not route_post_new(gid, _).
next piece(gid, f, r, color, kind) :-
  black_move_action(_, _, gid, ff, fr, tf, tr),
  after_piece(gid, ff, fr, tf, tr, f, r, color, kind0),
  kind = promoted(kind0, r, color),
  f >= 1, f <= 8, r >= 1, r <= 8, not route_post_new(gid, _).
next piece(gid, f, r, color, kind) :-
  piece(gid, f, r, color, kind), not moved(gid), not route_post_new(gid, _).

route POST "/game/{id: str}/move/white" as white_move {
  response(rid, 400, "text/plain; charset=utf-8", "illegal move") :-
    not white_move_action(rid, id, _, _, _, _, _).
  redirect(rid, "/game/" ++ show(gid) ++ "/white") :-
    white_move_action(rid, id, gid, _, _, _, _).
}

route POST "/game/{id: str}/move/black" as black_move {
  response(rid, 400, "text/plain; charset=utf-8", "illegal move") :-
    not black_move_action(rid, id, _, _, _, _, _).
  redirect(rid, "/game/" ++ show(gid) ++ "/black") :-
    black_move_action(rid, id, gid, _, _, _, _).
}

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".

otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found") :- not odd_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).
}
