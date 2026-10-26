input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn page(rows: list<int>, h: str) = "x".

response(rid, 200, "text/html; charset=utf-8", page(rows, "bookmarks")) :-
  request(rid, "GET", "/"), rows = [1, 2].
