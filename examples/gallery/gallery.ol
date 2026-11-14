// A gallery of typed tags: a board, a list of hosts and a few controls.
//
// The server only hands out the page's shell and the client program
// (gallery_client.ol), which keeps the page's state and draws it. The shell
// names the colours the typed tags draw with (--ol-...), and has three rules
// of CSS for what the tags leave to it: what a card and a row do under the
// pointer.

serve client "gallery_client.ol".

// the one message: which tab a visitor opened (the server does nothing with it)
from client opened(tab: int).

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid).
}
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}

response(rid, 200, "text/html; charset=utf-8", shell()) :- request(rid, "GET", "/").
response(rid, 404, "text/plain; charset=utf-8", "not found") :- request(rid, "GET", p), p != "/".
response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- request(rid, m, _), m != "GET".

fn shell() =
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
  ++ "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
  ++ "<title>typed tags · gallery</title><style>" ++ css() ++ "</style></head>"
  ++ "<body><div id=\"app\"></div><script src=\"/ol.js\"></script><script src=\"/ol-dom.js\"></script></body></html>".

fn css() = "
:root{--ol-text:#e8e6e1;--ol-muted:#8f8c84;--ol-line:#2e2d2a;--ol-accent:#7cc39b;--ol-on-accent:#10130f;--ol-surface:#1c1c1a;--ol-raised:#262624;--ol-ok:#6fcf97;--ol-warn:#f2c14e;--ol-danger:#ef6b6b;--bg:#131312}
*{box-sizing:border-box}
html,body{height:100%}
body{margin:0;background:var(--bg);color:var(--ol-text);font:15px/1.45 ui-sans-serif,system-ui,-apple-system,Segoe UI,sans-serif}
#app{height:100vh;max-width:1080px;margin:0 auto}
.card{transition:transform .12s,border-color .12s}
.card:hover{transform:translateY(-2px);border-color:var(--ol-accent)!important}
.hostrow:hover{background:var(--ol-raised)!important}
".
