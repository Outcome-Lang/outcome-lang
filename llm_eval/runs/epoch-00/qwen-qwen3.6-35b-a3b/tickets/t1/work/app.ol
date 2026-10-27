input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)

state ticket(id: int, title: str, status: str)

output response(rid: int, status: int, ctype: str, body: str)

// --- Properties ---

always ticket(id, title, status) =>
  (status == "open" || status == "doing" || status == "done")
  && len(title) >= 1 && len(title) <= 100.

key ticket(id).

always next ticket(id, title, status) =>
  ticket(id, title, _) || form(id, "title", title).

answers request(rid) by response(rid).

// --- State rules ---

next ticket(rid, t, "open") :-
  request(rid, "POST", "/tickets"),
  form(rid, "title", t),
  len(t) >= 1, len(t) <= 100.

next ticket(id, t, s) :-
  ticket(id, t, s),
  not action(rid, id, _).

next ticket(id, t, "doing") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "start"),
  p == "/tickets",
  ticket(id, t, "open"),
  id == int(id_str).

next ticket(id, t, "done") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "finish"),
  p == "/tickets",
  ticket(id, t, "doing"),
  id == int(id_str).

next ticket(id, t, "open") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "reopen"),
  p == "/tickets",
  ticket(id, t, "done"),
  id == int(id_str).

// --- Response rules ---

response(rid, 201, "text/plain; charset=utf-8", show(rid)) :-
  request(rid, "POST", "/tickets"),
  form(rid, "title", t),
  len(t) >= 1, len(t) <= 100.

response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :-
  request(rid, "POST", "/tickets"),
  not form(rid, "title", _).

response(rid, 400, "text/plain; charset=utf-8", "invalid ticket") :-
  request(rid, "POST", "/tickets"),
  form(rid, "title", t),
  len(t) < 1 || len(t) > 100.

response(rid, 200, "text/plain; charset=utf-8", "doing") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "start"),
  p == "/tickets",
  ticket(int(id_str), _, "open").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "start"),
  p == "/tickets",
  not ticket(int(id_str), _, _).

response(rid, 409, "text/plain; charset=utf-8", "cannot start") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "start"),
  p == "/tickets",
  ticket(int(id_str), _, s),
  s != "open".

response(rid, 200, "text/plain; charset=utf-8", "done") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "finish"),
  p == "/tickets",
  ticket(int(id_str), _, "doing").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "finish"),
  p == "/tickets",
  not ticket(int(id_str), _, _).

response(rid, 409, "text/plain; charset=utf-8", "cannot finish") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "finish"),
  p == "/tickets",
  ticket(int(id_str), _, s),
  s != "doing".

response(rid, 200, "text/plain; charset=utf-8", "open") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "reopen"),
  p == "/tickets",
  ticket(int(id_str), _, "done").

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "reopen"),
  p == "/tickets",
  not ticket(int(id_str), _, _).

response(rid, 409, "text/plain; charset=utf-8", "cannot reopen") :-
  request(rid, "POST", p),
  segment(rid, 1, id_str),
  segment(rid, 2, "reopen"),
  p == "/tickets",
  ticket(int(id_str), _, s),
  s != "done".

// --- Views ---

view action(rid: int, id: int, act: str)
action(rid, int(seg1), seg2) :-
  request(rid, "POST", "/tickets"),
  segment(rid, 1, seg1),
  segment(rid, 2, seg2),
  seg2 == "start" || seg2 == "finish" || seg2 == "reopen".

view ticket_rows(rows: list<(int, str, str)>)
ticket_rows(collect((id, status, title))) :-
  ticket(id, title, status).

view ticket_rows_filtered(status: str, rows: list<(int, str, str)>)
ticket_rows_filtered(s, collect((id, st, t))) :-
  ticket(id, t, st),
  st == s.

view valid_get_list(rid: int)
valid_get_list(rid) :-
  request(rid, "GET", "/tickets").

view valid_get_single(rid: int)
valid_get_single(rid) :-
  request(rid, "GET", "/tickets"),
  segment(rid, 1, _),
  not segment(rid, 2, _).

view valid_post_create(rid: int)
valid_post_create(rid) :-
  request(rid, "POST", "/tickets").

view valid_post_action(rid: int)
valid_post_action(rid) :-
  request(rid, "POST", "/tickets"),
  segment(rid, 1, _),
  segment(rid, 2, act),
  act == "start" || act == "finish" || act == "reopen".

// --- More Response rules ---

response(rid, 200, "text/plain; charset=utf-8", formatted) :-
  valid_get_list(rid),
  not valid_get_single(rid),
  not form(rid, "status", _),
  ticket_rows(items),
  formatted = join(fold items from "" with (item, acc) => (show(item.0) ++ " " ++ item.1 ++ " " ++ item.2) ++ "\n" ++ acc).

response(rid, 200, "text/plain; charset=utf-8", "") :-
  valid_get_list(rid),
  not valid_get_single(rid),
  not form(rid, "status", _),
  not ticket_rows(_).

response(rid, 200, "text/plain; charset=utf-8", formatted) :-
  valid_get_list(rid),
  not valid_get_single(rid),
  form(rid, "status", s),
  ticket_rows_filtered(s, items),
  formatted = join(fold items from "" with (item, acc) => (show(item.0) ++ " " ++ item.1 ++ " " ++ item.2) ++ "\n" ++ acc).

response(rid, 200, "text/plain; charset=utf-8", "") :-
  valid_get_list(rid),
  not valid_get_single(rid),
  form(rid, "status", s),
  not ticket_rows_filtered(s, _).

response(rid, 200, "text/plain; charset=utf-8", body) :-
  valid_get_single(rid),
  ticket(int(segment(rid, 1, _)), title, status),
  body = show(int(segment(rid, 1, _))) ++ " " ++ status ++ " " ++ title.

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  valid_get_single(rid),
  not ticket(int(segment(rid, 1, _)), _, _).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "GET", p),
  not valid_get_list(rid),
  not valid_get_single(rid).

response(rid, 404, "text/plain; charset=utf-8", "not found") :-
  request(rid, "POST", p),
  not valid_post_create(rid),
  not valid_post_action(rid).

response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :-
  request(rid, m, _),
  m != "GET",
  m != "POST".
