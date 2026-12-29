(* Regression suite covering Wave 1-4 language, prover, sandbox, storage,
   and stdlib ergonomics improvements. *)

module C = Oc_core
open Olc

let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("ergonomics_checks: " ^ m); exit 1) fmt
let require cond msg = if not cond then fail "%s" msg
let z n = C.VInt (Z.of_int n)

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let repo_root () =
  let rec up d =
    if Sys.file_exists (Filename.concat d "std/lists.ol") then d
    else if Filename.dirname d = d then fail "cannot locate repo root from %s" (Sys.getcwd ())
    else up (Filename.dirname d)
  in
  up (Sys.getcwd ())

let compile ?(strict = false) ?(sandbox = false) ?(name = "erg.ol") src =
  let old_strict = !Elab.strict_mode in
  let old_sandbox = !Elab.sandbox in
  let old_std = Sys.getenv_opt "OL_STD" in
  Unix.putenv "OL_STD" (Filename.concat (repo_root ()) "std");
  Elab.strict_mode := strict;
  Elab.sandbox := sandbox;
  Fun.protect
    ~finally:(fun () ->
      Elab.strict_mode := old_strict;
      Elab.sandbox := old_sandbox;
      match old_std with Some v -> Unix.putenv "OL_STD" v | None -> ())
    (fun () -> Elab.compile ~file:name src)

let expect_error ?(strict = false) ?(sandbox = false) what src check =
  match compile ~strict ~sandbox src with
  | _ -> fail "%s: expected compile error, but succeeded" what
  | exception Ast.Error (_, m) -> check m

let run_tick p st ins =
  match C.tick 100_000 p.Elab.prog st ins with
  | Some r -> r
  | None -> fail "tick failed to reach fixpoint"

let () =
  (* 1. count0 / sum0 / collect0 with _ wildcard anchor *)
  let p =
    compile
      {|
input ping(rid: int)
state item(id: int, v: int) { key id. }
view cnt(rid: int, n: int)
view tot(rid: int, s: int)
view xs(rid: int, l: list<int>)
output out(rid: int, n: int, s: int, l: int)
cnt(rid, count0()) :- ping(rid), item(_, _).
tot(rid, sum0(v)) :- ping(rid), item(_, v).
xs(rid, collect0(v)) :- ping(rid), item(_, v).
out(rid, n, s, len(l)) :- ping(rid), cnt(rid, n), tot(rid, s), xs(rid, l).
|}
  in
  let _, out = run_tick p [] [ ("ping", [ z 1 ]) ] in
  require (List.mem ("out", [ z 1; z 0; z 0; z 0 ]) out) "count0/sum0/collect0 empty wildcard anchor failed";

  (* 2. LIn wildcard destructuring (_, x) and (_, _, x) *)
  let p =
    compile
      {|
input ev(rid: int)
output out(rid: int, s: str)
output tri(rid: int, v: int)
out(rid, x) :- ev(rid), (_, x) in enumerate(["a", "b"]).
tri(rid, v) :- ev(rid), (_, _, v) in [(1, 2, 10), (3, 4, 20)].
|}
  in
  let _, out = run_tick p [] [ ("ev", [ z 1 ]) ] in
  require
    (List.mem ("out", [ z 1; C.VStr "a" ]) out
     && List.mem ("out", [ z 1; C.VStr "b" ]) out
     && List.mem ("tri", [ z 1; z 10 ]) out
     && List.mem ("tri", [ z 1; z 20 ]) out)
    "LIn wildcard destructuring failed";

  (* 3. opaque_parts: no misleading "most likely really happen: a bug" on string ops; strict hides checked hint *)
  expect_error ~strict:true "opaque + strict hint"
    {|
input ev(rid: int, s: str)
output out(rid: int, t: str) { always t == "ok". }
out(rid, lower(s)) :- ev(rid, s).
|}
    (fun m ->
      require (not (has m "most likely really happen: a bug")) ("misleading opaque message:\n" ^ m);
      require (not (has m "checked always")) ("--strict should suppress checked hint:\n" ^ m));

  (* 4. shared vs browser_keys collision rejected at compile time *)
  expect_error "shared file collision"
    {|
shared file(id: int, name: str)
input tick(rid: int)
output out(rid: int, n: int)
out(rid, id) :- tick(rid), file(id, _).
|}
    (fun m -> require (has m "browser" || has m "reserved") ("expected browser key collision error, got:\n" ^ m));

  (* 5. Bounds.rule names unbounded repeat builtin instead of fold accumulator *)
  let p_rep =
    compile
      {|
input ev(rid: int, s: str, n: int)
output out(rid: int, t: str)
out(rid, repeat(s, n)) :- ev(rid, s, n).
|}
  in
  let failures =
    List.filter_map
      (fun r -> match Bounds.rule r with Error f -> Some f | Ok _ -> None)
      (List.concat p_rep.Elab.prog.C.strata)
  in
  (match failures with
   | [ f ] -> require (f.Bounds.op = Some "repeat") "expected Bounds.failure to name repeat"
   | _ -> fail "expected exactly one Bounds.failure for repeat");

  (* 6. UTF-8 BOM accepted at start of source *)
  let _ = compile "\xEF\xBB\xBFinput ev(rid: int)\noutput out(rid: int)\nout(rid) :- ev(rid).\n" in

  (* 7. Stdlib: text.ol (lines, trim, pad_left, int_lenient, utc_date, utc_datetime) & lists.ol (range, abs, clamp, imin, imax) *)
  let p_std =
    compile
      {|
use "std/text.ol".
use "std/lists.ol".
input ev(rid: int)
output res(rid: int, nlines: int, tr: str, pad: str, ilen: int, dt: str, dtm: str, rng: int, ab: int, cl: int, mn: int, mx: int)
res(rid,
    len(lines("a\nb\nc")),
    trim("  hi \t\n"),
    pad_left("7", 3, "0"),
    match int_lenient(" 007 ") with some(n) => n | none => -1,
    utc_date(0),
    utc_datetime(1704067200000),
    len(range(2, 7)),
    abs(-9),
    clamp(15, 0, 10),
    imin(4, 9),
    imax(4, 9)) :- ev(rid).
|}
  in
  let _, out = run_tick p_std [] [ ("ev", [ z 1 ]) ] in
  require
    (List.mem
       ("res",
        [ z 1; z 3; C.VStr "hi"; C.VStr "007"; z 7; C.VStr "1970-01-01"; C.VStr "2024-01-01T00:00:00Z";
          z 5; z 9; z 10; z 4; z 9 ])
       out)
    ("stdlib mismatch: " ^ String.concat ", " (List.map Zint.show_fact out));

  (* 8. Contextual keywords, parens-free if/let/fold/match, bidirectional []/none/ok/err,
        view ok(...) compatibility, ok(x)=e / err(e)=e / some((a,_))=e, keep-by-default,
        permissive prefer, shared block, nested on, always LHS constants, len(list) *)
  let p_w2 =
    compile
      {|
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }

type Move = (from: str, to: str, by: str).

fn parse_pos(s: str) =
  match int(s) with
  some(n) => if n > 0 then ok<str>(n) else err("non-positive")
  | none => err<int>("bad").

fn pair_opt(n: int) = if n > 0 then some((n, "ok")) else none.

state score(kind: str, val: int) {
  key kind.
  prefer delete.
  init ("bonus", 10).
}
always score("bonus", n) => n >= 10.
shared ledger(state: str, match: int) { key state. }
view ok(rid: int)
view bag(rid: int, xs: list<int>, o: option<int>, r: result<int, str>)
view move_ok(rid: int, body: str)
view move_err(rid: int, msg: str)

ok(rid) :- request(rid, "GET", "/ok").
bag(rid, [], none, ok(5)) :- request(rid, "GET", "/ok").

move_ok(rid, from ++ "->" ++ to ++ ":" ++ show(len([1, 2]) + 1 + if from == "a" then 2 else 0)) :-
  request(rid, "POST", "/move"), form(rid, "from", from), form(rid, "to", to),
  ok(n) = parse_pos("5"),
  some((a, _)) = pair_opt(n),
  a > 0.

move_err(rid, msg) :-
  request(rid, "POST", "/badmove"),
  err(msg) = parse_pos("0").

on request(rid, "GET", "/nested") {
  on ok(rid) {
    response(rid, 200, "text/plain", "nested").
  }
  response(rid, 200, "text/plain", "get") :- not ok(rid).
}

update score("bonus", n + 1) :- request(_, "POST", "/bump"), score("bonus", n).
response(rid, 200, "text/plain", "ok") :- ok(rid), request(rid, "GET", "/ok").
response(rid, 200, "text/plain", "bumped") :- request(rid, "POST", "/bump").
response(rid, 200, "text/plain", b) :- move_ok(rid, b).
response(rid, 422, "text/plain", msg) :- move_err(rid, msg).
|}
  in
  let _, out_mv =
    run_tick p_w2 p_w2.Elab.init
      [ ("tick", [ z 1 ]);
        ("request", [ z 1; C.VStr "POST"; C.VStr "/move" ]);
        ("form", [ z 1; C.VStr "from"; C.VStr "a" ]);
        ("form", [ z 1; C.VStr "to"; C.VStr "b" ]) ]
  in
  require
    (List.mem ("response", [ z 1; z 200; C.VStr "text/plain"; C.VStr "a->b:5" ]) out_mv)
    ("wave 2 move response mismatch: " ^ String.concat ", " (List.map Zint.show_fact out_mv));
  let _, out_bm =
    run_tick p_w2 p_w2.Elab.init [ ("tick", [ z 2 ]); ("request", [ z 2; C.VStr "POST"; C.VStr "/badmove" ]) ]
  in
  require
    (List.mem ("response", [ z 2; z 422; C.VStr "text/plain"; C.VStr "non-positive" ]) out_bm)
    "wave 2 err(msg) destructuring mismatch";
  let _, out_nst =
    run_tick p_w2 p_w2.Elab.init [ ("tick", [ z 3 ]); ("request", [ z 3; C.VStr "GET"; C.VStr "/nested" ]) ]
  in
  require
    (List.mem ("response", [ z 3; z 200; C.VStr "text/plain"; C.VStr "get" ]) out_nst)
    "wave 2 nested on mismatch";
  (* Also verify contextual keywords inside route form(...) *)
  let _ =
    compile
      {|
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
route POST "/chess" form(from: str, to: str) {
  bad: response(rid, 400, "text/plain", "bad").
  response(rid, 200, "text/plain", from ++ "-" ++ to).
}
response(rid, 404, "text/plain", "nf") :- unrouted(rid).
|}
  in

  (* 9. page {} templates: {else}, {else if}, bare <, '...' inside {...} *)
  let p_page =
    compile
      {|
input tick(rid: int)
state mode(v: str) { key (). init ("a"). }
next mode(v) :- mode(v).
page {
  <div>
    {with mode(v)}
      {if v == 'a'}
        <p>x < 5</p>
      {else if v == '}'}
        <p>brace</p>
      {else}
        <p>other</p>
      {/if}
    {/with}
  </div>
}
|}
  in
  let _, out = run_tick p_page p_page.Elab.init [ ("tick", [ z 1 ]) ] in
  require (List.exists (fun (r, vs) -> r = "text" && List.mem (C.VStr "x < 5") vs) out) "page {else}/bare </'...' failed";

  (* 10. transient state: SQLite does not persist transient rows, transient-only write_delta succeeds, reopen re-seeds init *)
  let p_tr =
    compile
      {|
input ev(rid: int, k: int)
state durable(k: int) { key k. init (1). }
state ephemeral(k: int) { key k. transient. init (99). }
add durable(k) :- ev(_, k), k > 0, not durable(k).
add ephemeral(k) :- ev(_, k), k < 0, not ephemeral(k).
|}
  in
  require (List.mem "ephemeral" p_tr.Elab.transients) "ephemeral not marked transient";
  let db_path = Filename.temp_file "ol_transient" ".sqlite" in
  Fun.protect
    ~finally:(fun () ->
      List.iter (fun suf -> try Sys.remove (db_path ^ suf) with _ -> ()) [ ""; "-wal"; "-shm"; ".lock" ])
    (fun () ->
      let st = Server.load_state p_tr ~db_path:(Some db_path) in
      let store = Option.get st.Server.store in
      (* Transient-only delta succeeds cleanly *)
      ignore (Storage.write_delta store ~dels:[] ~adds:[ ("ephemeral", [ z (-5) ]) ] ~last_rid:1);
      (* Mixed delta persists only durable *)
      ignore (Storage.write_delta store ~dels:[] ~adds:[ ("durable", [ z 2 ]); ("ephemeral", [ z (-6) ]) ] ~last_rid:2);
      Storage.close store;
      let reopened, rows, rid, _ = Storage.open_db db_path p_tr in
      Storage.close reopened;
      require (rid = 2) "reopen last_rid mismatch";
      require (List.mem ("durable", [ z 1 ]) rows && List.mem ("durable", [ z 2 ]) rows) "durable rows missing after reopen";
      require (List.mem ("ephemeral", [ z 99 ]) rows) "transient init not re-seeded on reopen";
      require (not (List.mem ("ephemeral", [ z (-5) ]) rows) && not (List.mem ("ephemeral", [ z (-6) ]) rows))
        "transient runtime rows leaked into SQLite");

  (* 11. Multi-error recovery collects multiple errors in Ast.all_errors *)
  Ast.all_errors := [];
  (try ignore (compile "input a(rid: int)\noutput b(rid: int)\nb(rid) :- a(rid), x == 1.\nb(rid) :- a(rid), y == 2.\n")
   with Ast.Error _ -> ());
  require (List.length !Ast.all_errors >= 2)
    (Printf.sprintf "expected >= 2 recovered errors, got %d" (List.length !Ast.all_errors));

  (* 12. Wave 3 Rocq prover theories: string lengths, show non-empty, nested if sum, finite LIn bounds, enumerate k >= 0 *)
  let _ =
    compile ~strict:true
      {|
input ev(rid: int, a: str, b: str, n: int, x: bool, y: bool)
output s1(rid: int, s: str) { always length(s) <= len(s). }
output s2(rid: int, s: str) { always len(s) >= 2. }
output s3(rid: int, s: str) { always s != "" && len(s) >= 1 && length(s) >= 1. }
output s4(rid: int, k: int) { always k >= 0 && k <= 2. }
output s5(rid: int, c: int) { always c >= 0 && c <= 6. }
output s6(rid: int, idx: int) { always idx >= 0. }

s1(rid, a) :- ev(rid, a, _, _, _, _).
s2(rid, a ++ b) :- ev(rid, a, b, _, _, _), a != "", b != "".
s3(rid, show(n)) :- ev(rid, _, _, n, _, _).
s4(rid, (if x then 1 else 0) + (if y then 1 else 0)) :- ev(rid, _, _, _, x, y).
s5(rid, c) :- ev(rid, _, _, _, _, _), c in [0, 1, 2, 3, 4, 5, 6].
s6(rid, idx) :- ev(rid, a, _, _, _, _), (idx, _) in enumerate(chars(a)).
|}
  in

  (* 13. Wave 3 Bound.v: split, find, rev, sha256, slice_chars, hmac_sha256, password_hash, std/json.ol pass --sandbox *)
  let _ =
    compile ~strict:true ~sandbox:true
      {|
use "std/json.ol".
input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }

response(rid, 200, "application/json",
         json_object([json_member("h", json_string(sha256(s))),
                      json_member("m", json_string(hmac_sha256("k", s))),
                      json_member("p", json_string(password_hash(s, "salt"))),
                      json_member("f", show(find(s, "a", 0))),
                      json_member("n", show(len(rev(split(s, ","))))),
                      json_member("c", json_string(slice_chars(s, 0, 4)))])) :-
  request(rid, "POST", "/ops"), form(rid, "s", s).
response(rid, 404, "text/plain", "nf") :-
  request(rid, m, p), (m != "POST" || p != "/ops" || not form(rid, "s", _)).
|}
  in

  (* 14. Wave 3 Static.v/Cache.v: O(N log N) bucketed key proof on 250 constant-keyed rules completes quickly *)
  let buf = Buffer.create 16384 in
  Buffer.add_string buf "input tick(rid: int)\noutput widget_el(kind: str, id: int, tag: str) { key kind, id. }\n";
  for i = 1 to 250 do
    Buffer.add_string buf (Printf.sprintf "widget_el(\"el_%d\", 0, \"div\") :- tick(_).\n" i)
  done;
  let t0 = Unix.gettimeofday () in
  let _ = compile ~strict:true (Buffer.contents buf) in
  let dt = Unix.gettimeofday () -. t0 in
  require (dt < 5.0) (Printf.sprintf "250-rule bucketed key proof too slow: %.2fs" dt);

  (* 15. Wave 4 tail-recursive list_to_value / elems / canon at 25,000 elements *)
  let big_n = 25_000 in
  let big_list = List.init big_n (fun i -> z ((big_n - i) mod 10_000)) in
  let sorted = C.canon big_list in
  require (List.length sorted = 10_000) "canon dedup count mismatch";
  require (List.hd sorted = z 0) "canon min element mismatch";
  let p_big =
    compile
      {|
input go(rid: int)
state row(id: int) { key id. }
view all_ids(rid: int, xs: list<int>)
output cnt(rid: int, n: int)
all_ids(rid, collect(id)) :- go(rid), row(id).
cnt(rid, count()) :- all_ids(rid, xs), _ in xs.
|}
  in
  let big_st = List.init 8_000 (fun i -> ("row", [ z i ])) in
  let _, out = run_tick p_big big_st [ ("go", [ z 1 ]) ] in
  require (List.mem ("cnt", [ z 1; z 8_000 ]) out)
    ("collect + LIn on 8,000 rows failed: " ^ String.concat ", " (List.map Zint.show_fact out));

  print_endline "ergonomics_checks: all 15 check groups passed"
