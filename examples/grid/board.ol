// A board with refined coordinates, a composite key, and typed HTML.
// Try POST /place/1/8, repeat it for 409, and /place/9/8 for 404.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

// A square's file or rank: proved of every stone, with no property to write.
refine Coord = int where value >= 1 && value <= 8.

state stone(x: Coord, y: Coord, color: str) {
  key x, y.
  keep.
}

type Stone = (x: int, y: int, color: str).

view stones(rid: int, all: list<Stone>)
stones(rid, collect((x: x.value, y: y.value, color: c))) :- home(rid), stone(x, y, c).

fn cell(all: list<Stone>, x: int, y: int) =
  (fold all from "." with (s, acc) => if s.x == x && s.y == y then s.color else acc).

// Rank 8 at the top, file 1 at the left: fold takes a list from its last element,
// so each cell goes in front of what comes after it, and join puts them together.
fn row(all: list<Stone>, y: int) =
  join(fold [1, 2, 3, 4, 5, 6, 7, 8] from nil<html> with (x, acc) => ("<td>" ++ text(cell(all, x, y)) ++ "</td>") :: acc).

fn board(all: list<Stone>) =
  "<table>" ++ join(fold [8, 7, 6, 5, 4, 3, 2, 1] from nil<html> with (y, acc) => ("<tr>" ++ row(all, y) ++ "</tr>") :: acc)
  ++ "</table>".

route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", board(all))                   :- stones(rid, all).
  response(rid, 200, "text/html; charset=utf-8", board(nil<Stone>)) :- not stones(rid, _).
}

route POST "/place/{x: Coord}/{y: Coord}" {
  add stone(x, y, "o")                                             :- not stone(x, y, _).
  redirect(rid, "/")                                                :- not stone(x, y, _).
  response(rid, 409, "text/plain; charset=utf-8", "taken")         :- stone(x, y, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such square").
}

otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found").
}
