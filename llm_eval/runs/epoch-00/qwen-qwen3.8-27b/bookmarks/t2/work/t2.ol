use "../work/std/lists.ol".

input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

fn row_html(b: (int, str, str, bool)) =
  let id = b.0 in
  let t = b.1.0 in
  let u = b.1.1.0 in
  let d = b.1.1.1 in
  "<li><a href=\"" ++ escape(u) ++ "\">" ++ escape(t) ++ "</a> " ++
  "<form method=\"post\" action=\"/star/" ++ show(id) ++ "\">" ++
  "<button>" ++ (if d then "unstar" else "star") ++ "</button></form> " ++
  "<form method=\"post\" action=\"/delete/" ++ show(id) ++ "\">" ++
  "<button>delete</button></form></li>".

fn bsize(bs: list<(int, str, str, bool)>) = fold bs from 0 with (b, n) => n + 1.

fn page(bs: list<(int, str, str, bool)>, h: str) =
  let rows = join(fold bs from nil<str> with (b, acc) => row_html(b) :: acc) in
  "<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>bookmarks</title></head><body>" ++
  "<h1>" ++ h ++ "</h1>" ++
  "<p>" ++ show(bsize(bs)) ++ " bookmarks</p>" ++
  "<form method=\"post\" action=\"/add\">" ++
  "<input name=\"title\" maxlength=\"100\"> " ++
  "<input name=\"url\" maxlength=\"500\"> " ++
  "<button>add</button></form>" ++
  "<ul>" ++ rows ++ "</ul>" ++
  "</body></html>".

response(rid, 200, "text/html; charset=utf-8", page(rows, "bookmarks")) :-
  request(rid, "GET", "/"), rows = [(1, ("a", ("http://a", false))), (2, ("b", ("http://b", true)))].
