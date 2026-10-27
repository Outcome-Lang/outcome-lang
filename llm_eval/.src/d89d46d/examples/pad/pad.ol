// A shared drawing pad: everyone connected draws on the same page.
//
// The drawing itself is a widget (pad.js, a canvas): ol cannot draw pixels,
// so the client program hands the strokes to it and gets new ones back as
// widget events. The server keeps the strokes and shares them with every
// connection; what it keeps is proved below.

input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)

serve client "pad_client.ol".
use "std/ws.ol".

from client stroke(points: str).
from client wipe().

state line(id: int, points: str)
share line.
key line(id).
key response(rid).
answers request(rid) by response(rid).

// what is kept: never empty, never huge, at most 500 strokes
always line(id, points) => points != "" && len(points) <= 4000.

view count(n: int)
count(n) :- lines(ls), n = size(ls).
view lines(ls: list<int>)
lines(collect(id)) :- line(id, _).
key lines().
fn size(xs: list<int>) = fold xs from 0 with (x, n) => n + 1.

view full()
full() :- count(n), n >= 500.

next line(rid, p) :- stroke(rid, _, p), p != "", len(p) <= 4000, not full(), not line(rid, _).
next line(id, p) :- line(id, p), not wiped().
view wiped()
wiped() :- wipe(_, _).

response(rid, 200, "text/html; charset=utf-8", page()) :- request(rid, "GET", "/").
response(rid, 404, "text/plain", "not found") :- request(rid, _, p), p != "/".
response(rid, 405, "text/plain", "method not allowed") :- request(rid, m, "/"), m != "GET".

fn page() =
  "<!doctype html><html><head><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'>"
  ++ "<title>pad</title><style>body{margin:0;font:15px system-ui;background:#f4f1ea;color:#222}"
  ++ "main{max-width:900px;margin:0 auto;padding:16px}h1{font-size:20px;margin:0 0 8px}"
  ++ "button{font:inherit;padding:6px 12px;margin-top:8px}ol-pad{display:block;border:1px solid #ccc;background:#fff}</style>"
  ++ "</head><body><div id=app></div><script src=/ol.js></script><script src=/ol-dom.js></script></body></html>".
