state bookmark(id: int, title: str, url: str, starred: bool)
output response(rid: int, status: int, ctype: str, body: str)
always bookmark(id, title, url, starred) => title != "" && len(title) <= 100.
always bookmark(id, title, url, starred) => starts_with(url, "http://") || starts_with(url, "https://").
key bookmark(id).
key response(rid).
next bookmark(id, title, url, starred) :- bookmark(id, title, url, starred).
response(rid, 200, "text/html; charset=utf-8", "ok") :- request(rid, "GET", "/").