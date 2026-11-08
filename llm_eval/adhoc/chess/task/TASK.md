# Task: a multiplayer chess server with a bot

Write `app.ol`, an outcome-lang program that serves a chess web app over HTTP. Two
people in two browsers can play each other, or one person can play against a bot.

## Games

Each game has an integer id, a mode (`human` or `bot`), the position of every piece,
whose turn it is, and a status: `playing`, `white wins`, `black wins` or `draw`.
A new game starts from the standard chess starting position, white to move.

Squares are written in algebraic notation: files `a`-`h`, ranks `1`-`8` (`e2`, `e4`).

## Rules

A move is legal when the piece belongs to the side to move, moves the way its kind
moves (king, queen, rook, bishop, knight, pawn, including the pawn's two-square first
move and diagonal captures), is not blocked by another piece (except a knight), does not
land on a piece of its own side, and does not leave its own king in check. A move onto
an opponent's piece captures it. A pawn reaching the last rank becomes a queen.
Castling and en passant may be left out.

After a move, if the side to move has no legal move, the game ends: checkmate if its
king is in check (the other side wins), stalemate (`draw`) otherwise.

## Endpoints

- `GET /` returns 200, content type `text/html; charset=utf-8`: a page that lists every
  game (id, mode, status, links to `/game/ID/white` and `/game/ID/black`), and has a form
  posting a field `mode` (`human` or `bot`) to `/new`.
- `POST /new` with `mode`: creates a game and redirects (303) to `/game/ID/white`.
  A missing or other mode: 400.
- `GET /game/ID/white` and `GET /game/ID/black`: 200, an HTML page for that player
  showing an 8x8 board (each square shows its piece, e.g. with the Unicode chess
  symbols ♔♕♖♗♘♙ ♚♛♜♝♞♟, ranks 8 to 1 from top to bottom), whose turn it is and the
  status, and a form posting fields `from` and `to` to `/game/ID/move/white` (or
  `/black`). The page should reload itself every 2 seconds
  (`<meta http-equiv="refresh" content="2">`) so a player sees the opponent's move. In a
  bot game, the black page may just show the board.
- `POST /game/ID/move/white` or `/black` with `from` and `to`:
  - a legal move by the side to move, while the game is `playing`: makes the move,
    updates the status, and redirects (303) to that player's page;
  - in a `bot` game, after white's move (if the game is still playing) the bot plays a
    legal move for black at once, in the same request. Any legal move is allowed; a bot
    that prefers capturing the most valuable piece it can is better;
  - not that side's turn, an illegal move, a bad square, or a game that is over: 400,
    content type `text/plain; charset=utf-8`, body `illegal move`, nothing changes;
  - in a `bot` game, a move posted for black: 400 as above.
- Any path with an ID that is not a game: 404. Any other GET or POST path: 404. Any
  other method: 405.

## Proved properties

The program must pass `ol check --strict` (every key, property and `answers` proved),
and must state and prove at least:

- at most one piece on each square of each game;
- every piece is on a square of the board (file and rank each between 1 and 8);
- at most one game per id;
- every request is answered.

## How you work

This is a large program: build it up in steps. Get a board showing and pieces moving
first, then the move rules, then check, checkmate and the bot. Run `ol check` often,
start the server and play moves through `http` to test it. Call `done` when it meets the
task, or when you cannot make further progress.
