// A case file: the core of an evidence-review tool, hosted on Cloudflare.
//
// The files themselves (screenshots, exports, recordings) are kept outside
// the state, by the platform's blobs port (R2 on Cloudflare): a browser PUTs
// one to /__blob?name=..., and the program learns of it as blob_stored. The
// program declares no blob_delete, so nothing it does can remove a file. A
// file is served back only through blob_send, which the program emits only
// for a signed-in viewer (proved below). Who is signed in comes from
// Cloudflare Access, checked by the Worker: the header x-ol-user.
//
// Lines of text extracted from a file (by a processor outside the program,
// which posts them) can be sent to a model, whose reply is a list of
// findings (read from an array in its JSON body), each for a human to
// accept or reject. The contract of the request says what may leave (the
// posted text and nothing else), and a property says when: never a line of
// a file marked sensitive.
//
//   ol build cloudflare examples/casefile/casefile.ol deploy/ --instances
//
// Each case is an instance: /i/CASE/... lives in a Durable Object of its own.

input  request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).
}
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
input  header(rid: int, name: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) {
  key rid.
}
output redirect(rid: int, location: str)

// the evidence files, outside the state
extern blobs = "%blobs".
input  blob_stored(rid: int, id: str, user: str, name: str, ctype: str, bytes: int, sha256: str) from blobs
output blob_send(rid: int, id: str) to blobs

// a classification of one line, by a model outside
to net classify(id: int, file: str, text: str)
  post "https://api.example.com/v1/classify"
  header "Authorization" = "Bearer " ++ secret MODEL_KEY
  id from request.rid
  file from form.value[key = "file"]
  text from form.value[key = "text"]
  when blob_stored, form[key = "file"], form[key = "id"], form[key = "n"], form[key = "text"], header,
    request[path = "/classify"], request[path = "/mark"], request[path = "/ocr"], blob_stored.id,
    form.value[key = "file"], form.value[key = "id"], form.value[key = "n"], form.value[key = "text"],
    header.name, header.value, request.method[path = "/classify"], request.method[path = "/mark"],
    request.method[path = "/ocr"], "POST", "x-ol-user"
  reply json(findings: list<(str, int)> from result.findings[] (category, line)).

// who is asking: the signed-in account, verified by the Worker
view viewer(rid: int, user: str) {
  key rid.
}
viewer(rid, u) :- header(rid, "x-ol-user", u), u != "".

state file(id: str, name: str, ctype: str, bytes: int, sha256: str, added_by: str) {
  key id.
}
state sensitive(id: str) {
  key id.
}
state ocr_line(file: str, n: int, text: str) {
  key file, n.
}
state asked(id: int, file: str, n: int) {
  key id.
}
state finding(id: int, file: str, line: int, category: str, status: str, who: str) {
  key id.
}

// a stored file is recorded once, and kept
next file(id, name, ct, b, sha, u) :- blob_stored(_, id, u, name, ct, b, sha), not file(id, _, _, _, _, _).
next file(id, name, ct, b, sha, u) :- file(id, name, ct, b, sha, u).

// POST /mark with id: a viewer marks a file sensitive; the mark stays
view mark(rid: int, id: str)
mark(rid, id) :- request(rid, "POST", "/mark"), form(rid, "id", id), viewer(rid, _), file(id, _, _, _, _, _).
next sensitive(id) :- mark(_, id).
next sensitive(id) :- sensitive(id).
redirect(rid, "/") :- mark(rid, _).

// POST /ocr with file, n, text: a line the processor read from a file
view ocr_post(rid: int, file: str, n: int, text: str)
ocr_post(rid, f, n, t) :-
  request(rid, "POST", "/ocr"), viewer(rid, _), form(rid, "file", f), form(rid, "n", ns), some(n) = int(ns),
  form(rid, "text", t), file(f, _, _, _, _, _).
next ocr_line(f, n, t) :- ocr_post(_, f, n, t), not ocr_line(f, n, _).
next ocr_line(f, n, t) :- ocr_line(f, n, t).
response(rid, 200, "text/plain", "ok") :- ocr_post(rid, _, _, _).

// POST /classify with file, n: ask the model about a line of a file nobody marked sensitive
view ask(rid: int, file: str, n: int, text: str)
ask(rid, f, n, t) :-
  request(rid, "POST", "/classify"), viewer(rid, _), form(rid, "file", f), form(rid, "n", ns), some(n) = int(ns),
  form(rid, "text", t), ocr_line(f, n, t), not sensitive(f).
classify(rid, rid, f, t) :- ask(rid, f, _, t), sendable(f, t).
next asked(rid, f, n) :- ask(rid, f, n, _).
next asked(id, f, n) :- asked(id, f, n), not ask(id, _, _, _).
response(rid, 200, "text/plain", "asked") :- ask(rid, _, _, _).

// the reply: the findings the model proposes (a list, one per element of the
// body's array), each for a human to decide; a finding is named by the
// request and its position in the list
next finding(id * 100 + k, f, n, c, "proposed", "model") :-
  classify_data(_, id, _, _, fs), asked(id, f, _), (k, c, n) in enumerate(fs), k >= 0, k < 100,
  not finding(id * 100 + k, _, _, _, _, _).

// POST /finding/ID/accepted or /finding/ID/rejected, by a viewer
view decide(rid: int, id: int, status: str) {
  key id.
}
decide(rid, id, "accepted") :-
  request(rid, "POST", _), segment(rid, 0, "finding"), segment(rid, 1, ids), some(id) = int(ids), segment(rid, 2, "accepted"),
  viewer(rid, _), finding(id, _, _, _, "proposed", _).
decide(rid, id, "rejected") :-
  request(rid, "POST", _), segment(rid, 0, "finding"), segment(rid, 1, ids), some(id) = int(ids), segment(rid, 2, "rejected"),
  viewer(rid, _), finding(id, _, _, _, "proposed", _).
next finding(id, f, n, c, s, u) :- decide(rid, id, s), viewer(rid, u), finding(id, f, n, c, "proposed", _).
next finding(id, f, n, c, s, u) :- finding(id, f, n, c, s, u), not decide(_, id, _).
redirect(rid, "/") :- decide(rid, _, _).

// GET /file/ID: the file itself, for a viewer
view fetch(rid: int, id: str, ctype: str)
fetch(rid, id, ct) :- request(rid, "GET", p), p != "/", segment(rid, 0, "file"), segment(rid, 1, id), not segment(rid, 2, _), viewer(rid, _), file(id, _, ct, _, _, _).
blob_send(rid, id) :- fetch(rid, id, _), viewer(rid, _), file(id, _, _, _, _, _).
response(rid, 200, ct, "") :- fetch(rid, _, ct).

// what is proved of the files and the model
always fetch(rid, id, ct) => viewer(rid, _) && file(id, _, ct, _, _, _).
always blob_send(rid, id) => viewer(rid, _) && file(id, _, _, _, _, _).
// (a line that may be sent: of a file nobody marked sensitive)
view sendable(file: str, text: str)
sendable(f, t) :- ocr_line(f, _, t), not sensitive(f).
always classify(rid, id, f, text) => sendable(f, text).
always decide(rid, id, s) => viewer(rid, _) && finding(id, _, _, _, "proposed", _).

// GET /: the case, for a viewer
fn file_row(id: str, name: str, bytes: int, s: bool) =
  "<li><a href=\"/file/" ++ escape(id) ++ "\">" ++ escape(name) ++ "</a> (" ++ show(bytes) ++ " bytes)"
  ++ (if s then " <b>sensitive</b>" else
      " <form method=post action=/mark style=display:inline><input type=hidden name=id value=\"" ++ escape(id) ++ "\"><button>mark sensitive</button></form>")
  ++ "</li>".
fn finding_row(id: int, f: str, n: int, c: str, st: str, who: str) =
  "<li>#" ++ show(id) ++ " " ++ escape(c) ++ " (file " ++ escape(f) ++ ", line " ++ show(n) ++ "): " ++ escape(st) ++ " by " ++ escape(who)
  ++ (if st == "proposed" then
        " <form method=post action=\"/finding/" ++ show(id) ++ "/accepted\" style=display:inline><button>accept</button></form>"
        ++ " <form method=post action=\"/finding/" ++ show(id) ++ "/rejected\" style=display:inline><button>reject</button></form>"
      else "")
  ++ "</li>".
view file_line(rid: int, id: str, html: str)
file_line(rid, id, file_row(id, name, b, true)) :- request(rid, "GET", "/"), viewer(rid, _), file(id, name, _, b, _, _), sensitive(id).
file_line(rid, id, file_row(id, name, b, false)) :- request(rid, "GET", "/"), viewer(rid, _), file(id, name, _, b, _, _), not sensitive(id).
view finding_line(rid: int, id: int, html: str)
finding_line(rid, id, finding_row(id, f, n, c, st, who)) :- request(rid, "GET", "/"), viewer(rid, _), finding(id, f, n, c, st, who).
view files(rid: int, items: list<(str, str)>)
files(rid, collect((id, h))) :- file_line(rid, id, h).
view findings(rid: int, items: list<(int, str)>)
findings(rid, collect((id, h))) :- finding_line(rid, id, h).

fn render_s(items: list<(str, str)>) = join(fold items from nil<str> with (x, acc) => x.1 :: acc).
fn render_i(items: list<(int, str)>) = join(fold items from nil<str> with (x, acc) => x.1 :: acc).
fn head(user: str) =
  "<!doctype html><meta charset=utf-8><title>case</title><h1>case</h1><p>signed in as " ++ escape(user) ++ "</p>"
  ++ "<h2>files</h2><p>upload: <code>curl -T FILE '/__blob?name=FILE'</code></p><ul>".
view page(rid: int, html: str)
page(rid, head(u) ++ fs ++ "</ul><h2>findings</h2><ul>" ++ gs ++ "</ul>") :-
  request(rid, "GET", "/"), viewer(rid, u), files_html(rid, fs), findings_html(rid, gs).
view files_html(rid: int, html: str)
files_html(rid, render_s(items)) :- request(rid, "GET", "/"), files(rid, items).
files_html(rid, "") :- request(rid, "GET", "/"), not files(rid, _).
view findings_html(rid: int, html: str)
findings_html(rid, render_i(items)) :- request(rid, "GET", "/"), findings(rid, items).
findings_html(rid, "") :- request(rid, "GET", "/"), not findings(rid, _).
response(rid, 200, "text/html; charset=utf-8", h) :- page(rid, h).
response(rid, 500, "text/plain", "the page could not be drawn") :- request(rid, "GET", "/"), viewer(rid, _), not page(rid, _).

// everything else
response(rid, 403, "text/plain", "sign in through Cloudflare Access") :- request(rid, _, _), not viewer(rid, _).
response(rid, 404, "text/plain", "not found") :-
  request(rid, "GET", p), viewer(rid, _), p != "/", not fetch(rid, _, _).
response(rid, 404, "text/plain", "not found") :-
  request(rid, "POST", _), viewer(rid, _), not mark(rid, _), not ocr_post(rid, _, _, _), not ask(rid, _, _, _), not decide(rid, _, _).
response(rid, 405, "text/plain", "method not allowed") :- request(rid, m, _), viewer(rid, _), m != "GET", m != "POST".
