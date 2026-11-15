(* Counterexamples (Cex, Cexsolve, Cexrun; untrusted, every one confirmed by
   running the verified core): what a failed proof shows.

   - linear integer constraints are solved, not guessed;
   - a case that reads views is shown as the input and state facts a whole
     tick makes them from, through every level of rules, aggregates too;
   - a case that needs state comes with events that reach it from the
     initial state, each tick run by the verified tick, and later events
     name what earlier ones made by its real id. *)

let fail fmt = Printf.ksprintf (fun m -> print_endline ("cex: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let count s sub =
  let n = String.length sub in
  let rec go i acc = if i + n > String.length s then acc else go (i + 1) (if String.sub s i n = sub then acc + 1 else acc) in
  go 0 0

(* the message of a program that must fail *)
let message what src =
  match Elab.compile ~file:"cex.ol" src with
  | _ -> fail "%s: proved, but it must not be" what
  | exception Ast.Error (_, m) -> m

let expect what m subs =
  List.iter (fun sub -> if not (has m sub) then fail "%s: no %S in:\n%s" what sub m) subs

let http =
  {|input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
|}

let () =
  (* linear equalities and bounds: solved, so the case has an example *)
  let m =
    message "linear bounds"
      {|input ev(rid: int, a: int, b: int)
view v(rid: int, n: int)
v(rid, a * 3 + b) :- ev(rid, a, b), a > 500, b > 2000, a + b == 3337.
always v(_, n) => n < 4000.
|}
  in
  expect "linear bounds" m [ "Nothing rules out this case"; "which breaks it"; "these input facts" ];
  let m =
    message "two equations"
      {|input ev(rid: int, a: int, b: int)
view v(rid: int, n: int)
v(rid, a) :- ev(rid, a, b), a + b == 3337, a - b == 1001.
always v(_, n) => n != 2169.
|}
  in
  expect "two equations" m [ "2169, 1168)"; "which breaks it" ];
  (* a string the case fixes through ++ *)
  let m =
    message "concatenation"
      {|input ev(rid: int, s: str)
view v(rid: int, t: str)
v(rid, s) :- ev(rid, s), "<" ++ s == "<hi there".
always v(_, t) => t != "hi there".
|}
  in
  expect "concatenation" m [ {|"hi there")|}; "which breaks it" ];
  (* views over views: the example is the input and state facts *)
  let m =
    message "two levels of views"
      {|input ev(rid: int, k: int, x: int)
state base(k: int, w: int) { key k. }
view mid(rid: int, y: int)
mid(rid, x + w) :- ev(rid, k, x), base(k, w).
view top(rid: int, z: int)
top(rid, y * 2) :- mid(rid, y), y > 10.
always top(_, z) => z < 100.
|}
  in
  expect "two levels of views" m [ "ev(1, "; "base(1, "; "a whole tick makes mid(1, "; "through the program's rules" ];
  (* an aggregate: as many facts as the count needs *)
  let m =
    message "count"
      {|input ev(rid: int, k: int, x: int)
view total(rid: int, n: int)
total(rid, count()) :- ev(rid, _, _).
view many(rid: int, n: int)
many(rid, n) :- total(rid, n), n > 1.
always many(_, n) => n < 3.
|}
  in
  expect "count" m [ "a whole tick makes total(1, 3)" ];
  if count m "    ev(1, " <> 3 then fail "count: not three ev facts:\n%s" m;
  (* state reached over several requests *)
  let m =
    message "counter"
      (http
      ^ {|state counter(n: int) { key. init (0). }
next counter(n + 1) :- counter(n), request(_, "POST", "/inc").
next counter(n) :- counter(n), not request(_, "POST", "/inc").
response(rid, 200, "text/plain", show(n)) :- request(rid, _, _), counter(n).
view big(n: int)
big(n) :- counter(n), n > 3.
always big(n) => n < 5.
|})
  in
  expect "counter" m [ "It happens"; "In the last tick, the rule at line"; "makes big(5), which breaks it: a bug." ];
  if count m ": POST /inc\n" <> 5 then fail "counter: not five POST /inc:\n%s" m;
  (* an entity named by the id of the tick that made it *)
  let m =
    message "ids"
      (http
      ^ {|state item(id: int, title: str, n: int) { key id. }
view bumped(i: int)
bumped(i) :- request(r, "POST", _), segment(r, 0, "bump"), segment(r, 1, s), some(i) = int(s).
next item(rid, t, 0) :- request(rid, "POST", "/add"), form(rid, "title", t), t != "".
next item(i, t, n + 1) :- item(i, t, n), bumped(i).
next item(i, t, n) :- item(i, t, n), not bumped(i).
response(rid, 200, "text/plain", "ok") :- request(rid, _, _).
view hot(id: int, n: int)
hot(i, n) :- item(i, _, n), n >= 2.
always hot(_, n) => n < 2.
|})
  in
  expect "ids" m [ "1. tick 1001: POST /add, form title="; "POST /bump/1001\n"; "makes hot(1001, 2), which breaks it: a bug." ];
  (* a key, in a state one request reaches *)
  let m =
    message "key"
      {|input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
state mode(m: int) { key. init (0). }
next mode(1) :- request(_, "POST", "/on").
next mode(m) :- mode(m), not request(_, "POST", "/on").
response(rid, 200, "text/plain", "ok") :- request(rid, "GET", _), mode(0).
response(rid, 200, "text/plain", "on") :- request(rid, "GET", _), mode(1).
response(rid, 201, "text/plain", "on") :- request(rid, "GET", "/x"), mode(1).
response(rid, 200, "text/plain", "ok") :- request(rid, "POST", _).
|}
  in
  expect "key" m
    [ "1. tick 1001: POST /on\n"; "2. tick 1002: GET /x\n"; "the rule at line 7 makes response(1002, 200"; "and the rule at line 8 makes response(1002, 201" ];
  (* an unanswered request: the case the checker gives (no stage at all)
     cannot happen, but the events the rules react to reach one that does *)
  let m =
    message "answers"
      {|input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
state stage(s: int) { key. init (0). }
next stage(s + 1) :- stage(s), request(_, "POST", "/next").
next stage(s) :- stage(s), not request(_, "POST", "/next").
answers request(rid) by response(rid).
response(rid, 200, "text/plain", "ok") :- request(rid, "POST", _).
response(rid, 200, "text/plain", "early") :- request(rid, "GET", _), stage(s), s < 3.
response(rid, 200, "text/plain", "late") :- request(rid, "GET", _), stage(s), s > 3.
response(rid, 404, "text/plain", "no") :- request(rid, m, _), m != "GET", m != "POST".
|}
  in
  expect "answers" m [ "It happens"; "no rule answers request(1004, \"GET\"" ];
  if count m ": POST /next\n" <> 3 then fail "answers: not three POST /next:\n%s" m;
  (* inputs a host gives: the trace is its facts, and only as possible as
     the host makes them *)
  let m =
    message "host"
      {|input ev(rid: int, k: int)
state total(n: int) { key. init (0). }
next total(n + k) :- total(n), ev(_, k), k > 0, k < 10.
next total(n) :- total(n), not ev(_, _).
view over(n: int)
over(n) :- total(n), n > 20.
always over(n) => n < 25.
|}
  in
  expect "host" m [ "1. tick 1001: ev(1001, "; "That is a bug if the host can send these input facts." ];
  (* state nothing makes: no trace, and the message says it may be unreachable *)
  let m =
    message "unreachable"
      {|input ev(rid: int, k: int)
state base(k: int, w: int) { key k. }
view v(k: int, w: int)
v(k, w) :- ev(_, k), base(k, w), w > 5.
always v(_, w) => w < 5.
|}
  in
  expect "unreachable" m [ "unless the program can never reach"; "this state, this is a bug." ];
  if has m "It happens" then fail "unreachable: a trace for state nothing makes:\n%s" m;
  (* --stopgap: an input contract that rules the case out, only when asked;
     with it the program compiles, the property proved *)
  let lin =
    {|input ev(rid: int, a: int, b: int)
view v(rid: int, n: int)
v(rid, a * 3 + b) :- ev(rid, a, b), a > 500, b > 2000, a + b == 3337.
always v(_, n) => n < 4000.
|}
  in
  if has (message "no stopgap by default" lin) "Stopgap" then fail "a stopgap without --stopgap";
  Elab.stopgap := true;
  let m = message "stopgap" lin in
  expect "stopgap" m [ "Stopgap (with it, the checker proves"; "add `checked ev(a, b) => "; "Suggested fix" ];
  let contract =
    let start = "add `checked " in
    let rec find i = if String.sub m i (String.length start) = start then i + 5 else find (i + 1) in
    let i = find 0 in
    String.sub m i (String.index_from m i '`' - i)
  in
  (match Elab.compile ~file:"cex.ol" (contract ^ "\n" ^ lin) with
   | _ -> ()
   | exception Ast.Error (_, e) -> fail "stopgap: the program with %S does not compile:\n%s" contract e);
  (* a case that needs state: no condition on one input fact rules it out *)
  let m =
    message "no stopgap for state"
      (http
      ^ {|state counter(n: int) { key. init (0). }
next counter(n + 1) :- counter(n), request(_, "POST", "/inc").
next counter(n) :- counter(n), not request(_, "POST", "/inc").
response(rid, 200, "text/plain", show(n)) :- request(rid, _, _), counter(n).
view big(n: int)
big(n) :- counter(n), n > 3.
always big(n) => n < 5.
|})
  in
  expect "no stopgap for state" m [ "No stopgap: no condition on one input fact" ];
  Elab.stopgap := false;
  print_endline "cex: ok"
