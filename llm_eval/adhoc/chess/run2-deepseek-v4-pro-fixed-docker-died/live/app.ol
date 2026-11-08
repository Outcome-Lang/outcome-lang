input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str)

// ---------------------------------------------------------------------------
// The game state.

state game(id: int, mode: str, turn: str, status: str) {
  key id.
  keep.
}

state piece(id: int, f: int, r: int, color: str, kind: str) {
  key id, f, r.
  keep.
  always f >= 1 && f <= 8 && r >= 1 && r <= 8.
}

// ---------------------------------------------------------------------------
// Squares and the starting position.

view square(s: str, f: int, r: int)
square("a1", 1, 1). square("b1", 2, 1). square("c1", 3, 1). square("d1", 4, 1).
square("e1", 5, 1). square("f1", 6, 1). square("g1", 7, 1). square("h1", 8, 1).
square("a2", 1, 2). square("b2", 2, 2). square("c2", 3, 2). square("d2", 4, 2).
square("e2", 5, 2). square("f2", 6, 2). square("g2", 7, 2). square("h2", 8, 2).
square("a3", 1, 3). square("b3", 2, 3). square("c3", 3, 3). square("d3", 4, 3).
square("e3", 5, 3). square("f3", 6, 3). square("g3", 7, 3). square("h3", 8, 3).
square("a4", 1, 4). square("b4", 2, 4). square("c4", 3, 4). square("d4", 4, 4).
square("e4", 5, 4). square("f4", 6, 4). square("g4", 7, 4). square("h4", 8, 4).
square("a5", 1, 5). square("b5", 2, 5). square("c5", 3, 5). square("d5", 4, 5).
square("e5", 5, 5). square("f5", 6, 5). square("g5", 7, 5). square("h5", 8, 5).
square("a6", 1, 6). square("b6", 2, 6). square("c6", 3, 6). square("d6", 4, 6).
square("e6", 5, 6). square("f6", 6, 6). square("g6", 7, 6). square("h6", 8, 6).
square("a7", 1, 7). square("b7", 2, 7). square("c7", 3, 7). square("d7", 4, 7).
square("e7", 5, 7). square("f7", 6, 7). square("g7", 7, 7). square("h7", 8, 7).
square("a8", 1, 8). square("b8", 2, 8). square("c8", 3, 8). square("d8", 4, 8).
square("e8", 5, 8). square("f8", 6, 8). square("g8", 7, 8). square("h8", 8, 8).
key square(s).
always square(s, f, r) => f >= 1 && f <= 8 && r >= 1 && r <= 8.

view start_piece(f: int, r: int, color: str, kind: str)
start_piece(1, 1, "white", "rook"). start_piece(8, 1, "white", "rook").
start_piece(2, 1, "white", "knight"). start_piece(7, 1, "white", "knight").
start_piece(3, 1, "white", "bishop"). start_piece(6, 1, "white", "bishop").
start_piece(4, 1, "white", "queen"). start_piece(5, 1, "white", "king").
start_piece(1, 2, "white", "pawn"). start_piece(2, 2, "white", "pawn").
start_piece(3, 2, "white", "pawn"). start_piece(4, 2, "white", "pawn").
start_piece(5, 2, "white", "pawn"). start_piece(6, 2, "white", "pawn").
start_piece(7, 2, "white", "pawn"). start_piece(8, 2, "white", "pawn").
start_piece(1, 8, "black", "rook"). start_piece(8, 8, "black", "rook").
start_piece(2, 8, "black", "knight"). start_piece(7, 8, "black", "knight").
start_piece(3, 8, "black", "bishop"). start_piece(6, 8, "black", "bishop").
start_piece(4, 8, "black", "queen"). start_piece(5, 8, "black", "king").
start_piece(1, 7, "black", "pawn"). start_piece(2, 7, "black", "pawn").
start_piece(3, 7, "black", "pawn"). start_piece(4, 7, "black", "pawn").
start_piece(5, 7, "black", "pawn"). start_piece(6, 7, "black", "pawn").
start_piece(7, 7, "black", "pawn"). start_piece(8, 7, "black", "pawn").
key start_piece(f, r).
always start_piece(f, r, c, k) => f >= 1 && f <= 8 && r >= 1 && r <= 8.

// ---------------------------------------------------------------------------
// Small helpers.

fn other(c: str) = if c == "white" then "black" else "white".

fn piece_symbol(c: str, k: str) =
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

view pieces_list(id: int, all: list<(int, int, str)>)
pieces_list(id, collect((f, r, piece_symbol(c, k)))) :- piece(id, f, r, c, k).

fn cell_html(all: list<(int, int, str)>, f: int, r: int) =
  "<td>" ++ (fold all from "" with (p, acc) =>
    if p.0 == f && p.1.0 == r then p.1.1 else acc) ++ "</td>".

fn row_html(all: list<(int, int, str)>, r: int) =
  "<tr><th>" ++ show(r) ++ "</th>" ++
  join(fold [1, 2, 3, 4, 5, 6, 7, 8] from nil<str> with (f, acc) =>
    cell_html(all, f, r) :: acc) ++ "</tr>".

fn board_html(all: list<(int, int, str)>) =
  "<table>" ++
  join(fold [8, 7, 6, 5, 4, 3, 2, 1] from nil<str> with (r, acc) =>
    row_html(all, r) :: acc) ++
  "</table>".

fn home_page(rows: list<(int, str, str)>) =
  "<!doctype html><title>Chess</title><h1>Chess</h1><ul>" ++
  join(fold rows from nil<str> with (g, acc) =>
    ("<li>game " ++ show(g.0) ++ " " ++ g.1.0 ++ " " ++ g.1.1 ++
     " <a href=\"/game/" ++ show(g.0) ++ "/white\">white</a>" ++
     " <a href=\"/game/" ++ show(g.0) ++ "/black\">black</a></li>") :: acc) ++
  "</ul>" ++
  "<form method=\"post\" action=\"/new\"><select name=\"mode\">" ++
  "<option value=\"human\">human</option>" ++
  "<option value=\"bot\">bot</option>" ++
  "</select><button>new game</button></form>".

fn game_page(gid: int, color: str, mode: str, turn: str, status: str,
             all: list<(int, int, str)>) =
  "<!doctype html><meta http-equiv=\"refresh\" content=\"2\">" ++
  "<title>game " ++ show(gid) ++ " " ++ color ++ "</title>" ++
  "<h1>game " ++ show(gid) ++ "</h1>" ++
  "<p>mode " ++ mode ++ " · turn " ++ turn ++ " · status " ++ status ++ "</p>" ++
  board_html(all) ++
  "<p><a href=\"/\">all games</a></p>".

// ---------------------------------------------------------------------------
// Home page.

view games_list(rid: int, rows: list<(int, str, str)>)
games_list(rid, collect((id, mode, status))) :- home(rid), game(id, mode, _, status).

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", home_page(rs)) :-
    games_list(rid, rs).
  response(rid, 200, "text/html; charset=utf-8", home_page(nil<(int, str, str)>)) :-
    not games_list(rid, _).
}

// ---------------------------------------------------------------------------
// Create a game.

route POST "/new" form(mode: str) {
  add game(rid, mode, "white", "playing") :- mode == "human" || mode == "bot".
  add piece(rid, f, r, c, k) :- start_piece(f, r, c, k), (mode == "human" || mode == "bot").
  redirect(rid, "/game/" ++ show(rid) ++ "/white") :- mode == "human" || mode == "bot".
  response(rid, 400, "text/plain; charset=utf-8", "invalid mode") :-
    mode != "human" && mode != "bot".
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid mode").
}

// ---------------------------------------------------------------------------
// Game pages.

route GET "/game/{id: int}/white" as white_page {
  response(rid, 200, "text/html; charset=utf-8", game_page(id, "white", mode, turn, status, all)) :-
    game(id, mode, turn, status), pieces_list(id, all).
  response(rid, 200, "text/html; charset=utf-8",
           game_page(id, "white", mode, turn, status, nil<(int, int, str)>)) :-
    game(id, mode, turn, status), not pieces_list(id, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such game") :-
    not game(id, _, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such game").
}

route GET "/game/{id: int}/black" as black_page {
  response(rid, 200, "text/html; charset=utf-8", game_page(id, "black", mode, turn, status, all)) :-
    game(id, mode, turn, status), pieces_list(id, all).
  response(rid, 200, "text/html; charset=utf-8",
           game_page(id, "black", mode, turn, status, nil<(int, int, str)>)) :-
    game(id, mode, turn, status), not pieces_list(id, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such game") :-
    not game(id, _, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such game").
}

// ---------------------------------------------------------------------------
// Move legality: currently only "own piece not blocked" is checked.
// The real chess rules are added later on top of these views.

view own_piece_block(gid: int, tf: int, tr: int, color: str)
own_piece_block(gid, tf, tr, color) :- piece(gid, tf, tr, color, _).

view white_move_data(rid: int, gid: int, from_s: str, to_s: str,
                     ff: int, fr: int, tf: int, tr: int, kind: str, mode: str)
white_move_data(rid, gid, from_s, to_s, ff, fr, tf, tr, kind, mode) :-
  form(rid, "from", from_s), form(rid, "to", to_s),
  square(from_s, ff, fr), square(to_s, tf, tr),
  game(gid, mode, "white", "playing"),
  piece(gid, ff, fr, "white", kind),
  not own_piece_block(gid, tf, tr, "white"),
  ff != tf || fr != tr.
key white_move_data(rid, gid).
always white_move_data(rid, gid, from_s, to_s, ff, fr, tf, tr, kind, mode) =>
  ff >= 1 && ff <= 8 && fr >= 1 && fr <= 8 &&
  tf >= 1 && tf <= 8 && tr >= 1 && tr <= 8.

view black_move_data(rid: int, gid: int, from_s: str, to_s: str,
                     ff: int, fr: int, tf: int, tr: int, kind: str, mode: str)
black_move_data(rid, gid, from_s, to_s, ff, fr, tf, tr, kind, mode) :-
  form(rid, "from", from_s), form(rid, "to", to_s),
  square(from_s, ff, fr), square(to_s, tf, tr),
  game(gid, mode, "black", "playing"),
  piece(gid, ff, fr, "black", kind),
  not own_piece_block(gid, tf, tr, "black"),
  ff != tf || fr != tr.
key black_move_data(rid, gid).
always black_move_data(rid, gid, from_s, to_s, ff, fr, tf, tr, kind, mode) =>
  ff >= 1 && ff <= 8 && fr >= 1 && fr <= 8 &&
  tf >= 1 && tf <= 8 && tr >= 1 && tr <= 8.

view white_legal(rid: int, gid: int)
white_legal(rid, gid) :- white_move_data(rid, gid, _, _, _, _, _, _, _, _).

view black_legal(rid: int, gid: int)
black_legal(rid, gid) :- black_move_data(rid, gid, _, _, _, _, _, _, _, _).

route POST "/game/{id: int}/move/white" as white_move {
  redirect(rid, "/game/" ++ show(id) ++ "/white") :-
    white_legal(rid, id).

  delete piece(id, ff, fr, "white", kind) :-
    white_move_data(rid, id, _, _, ff, fr, _, _, kind, _).
  upsert piece(id, tf, tr, "white", kind) :-
    white_move_data(rid, id, _, _, _, _, tf, tr, kind, _).
  update game(id, mode, "black", "playing") :-
    white_move_data(rid, id, _, _, _, _, _, _, _, mode).

  response(rid, 404, "text/plain; charset=utf-8", "no such game") :-
    not game(id, _, _, _).
  response(rid, 400, "text/plain; charset=utf-8", "illegal move") :-
    game(id, _, _, _), not white_legal(rid, id).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such game").
}

route POST "/game/{id: int}/move/black" as black_move {
  redirect(rid, "/game/" ++ show(id) ++ "/black") :-
    black_legal(rid, id).

  delete piece(id, ff, fr, "black", kind) :-
    black_move_data(rid, id, _, _, ff, fr, _, _, kind, _).
  upsert piece(id, tf, tr, "black", kind) :-
    black_move_data(rid, id, _, _, _, _, tf, tr, kind, _).
  update game(id, mode, "white", "playing") :-
    black_move_data(rid, id, _, _, _, _, _, _, _, mode).

  response(rid, 404, "text/plain; charset=utf-8", "no such game") :-
    not game(id, _, _, _).
  response(rid, 400, "text/plain; charset=utf-8", "illegal move") :-
    game(id, _, _, _), not black_legal(rid, id).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such game").
}

// ---------------------------------------------------------------------------
// Anything else.

view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found") :- not odd_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).
}
