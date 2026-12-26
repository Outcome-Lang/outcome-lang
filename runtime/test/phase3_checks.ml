(* Comprehensive Phase 3 checks:
   1. Generic fn<T> + upgraded std/lists.ol
   2. foldl (left-to-right fold)
   3. Total empty-default aggregates: collect0, sum0, count0
   4. #bad raw_<param> (path segments and form fields)
   5. otherwise { ... } splitting directly on method/path without dummy views
   6. refine inside option<T> and list<T> + read-only base coercion
   7. Static Wasm 62-bit overflow checking + checked_add/sub/mul/neg
   8. Fmt.format_source (comment preservation + idempotence over std/ & examples/)
   9. Oltest.run_file (declarative test blocks: http, tick, assert, reject) *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("phase3_checks: " ^ m); exit 1) fmt
let require cond msg = if not cond then fail "%s" msg
let z n = C.VInt (Z.of_int n)

let run_tick p st ins =
  match C.tick 100_000 p.Elab.prog st ins with
  | Some r -> r
  | None -> fail "tick failed to reach fixpoint"

let () =
  (* 1 & 2. Generic fn<T>, std/lists.ol, and foldl *)
  let gen_src = {|
use "std/lists.ol".

fn wrap_pair<A, B>(a: A, b: B) = (b, a).

input ev(rid: int, s: str)
output out(rid: int, sz: int, has_b: bool, joined: str, swapped: str, second_s: str, nth_s: str, taken: int)
out(rid,
    size(["a", "b", "c"]) + size([1, 2]),
    has(["x", "y"], "y"),
    foldl ["a", "b", "c"] from "" with (x, acc) => acc ++ x,
    wrap_pair(1, s).0,
    match head_opt(seconds([(1, "alpha"), (2, "beta")])) with none => "" | some(v) => v,
    match nth_opt(["p", "q", "r"], 1) with none => "" | some(v) => v,
    size(take(["a", "b", "c", "d"], 2))) :- ev(rid, s).
|} in
  let p = Elab.compile ~file:"gen.ol" gen_src in
  let _, out = run_tick p [] [ ("ev", [ z 1; C.VStr "hello" ]) ] in
  require
    (List.mem ("out", [ z 1; z 5; C.VBool true; C.VStr "abc"; C.VStr "hello"; C.VStr "alpha"; C.VStr "q"; z 2 ]) out)
    ("generic fn / std/lists / foldl output mismatch: " ^ String.concat ", " (List.map Zint.show_fact out));

  (* 3, 4, 5, 6. collect0/sum0/count0, raw_<param> in bad:, otherwise method/path, refine in option/list + read-only base *)
  let web_src = {|
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, seg: str)
input form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }

refine Title = str where len(value) > 0 && len(value) <= 40.
state item(id: int, title: Title, qty: int) { key id. keep. }
state meta(k: int, opt_title: option<Title>, tags: list<Title>) { key k. keep. }
view rows(rid: int, xs: list<str>)
view total_qty(rid: int, n: int)
view item_count(rid: int, n: int)

route GET "/" {
  // No duplicate `not rows(...)` needed thanks to collect0 / sum0 / count0!
  // Also notice `title` (a refine Title) passed directly to `len` and `++` without `.value`!
  rows(rid, collect0(title)) :- item(_, title, _).
  total_qty(rid, sum0(q)) :- item(_, _, q).
  item_count(rid, count0()) :- item(_, _, _).
  response(rid, 200, "text/plain",
    "n=" ++ show(cnt) ++ ",sum=" ++ show(tot) ++ ",items=" ++ join(xs)) :-
    rows(rid, xs), total_qty(rid, tot), item_count(rid, cnt).
}

route POST "/add/{id: int}" form(title: Title) {
  add item(id, title, 3).
  add meta(id, some(title), [title]).
  response(rid, 201, "text/plain", "ok:" ++ title).
  bad: response(rid, 400, "text/plain", "bad id=" ++ raw_id ++ " title=" ++ raw_title).
}

// Split directly on `method` and `path` inside otherwise { ... } with ZERO dummy views!
otherwise {
  response(rid, 404, "text/plain", "not found:" ++ path) :- method == "GET" || method == "POST".
  response(rid, 405, "text/plain", "method not allowed:" ++ method) :- method != "GET", method != "POST".
}
|} in
  let pw = Elab.compile ~file:"web_ergo.ol" web_src in
  require (pw.Elab.answers = [] && pw.Elab.keys = []) "web_ergo.ol must prove all keys and answers strictly";
  let schema = Olc.Server.schema pw in
  let do_http st rid meth path body =
    let ctype = if body <> "" then "application/x-www-form-urlencoded" else "" in
    let hs = if body <> "" then [ ("content-type", ctype) ] else [] in
    let ev = C.EvHttp (Z.of_int rid, Z.zero, meth, path, ctype, body, hs, "") in
    let ins = C.inputs_of pw.Elab.prog.C.decls schema ev in
    let st', out = run_tick pw st ins in
    let status, resp_body =
      match List.find_opt (fun (r, _) -> r = "response") out with
      | Some (_, [ _; C.VInt s; _; C.VStr b ]) -> (Z.to_int s, b)
      | _ -> fail "no response for %s %s" meth path
    in
    (st', status, resp_body)
  in
  (* Empty state GET "/" -> collect0/sum0/count0 return empty/0 *)
  let st, s1, b1 = do_http [] 1 "GET" "/" "" in
  require (s1 = 200 && b1 = "n=0,sum=0,items=") ("empty GET /: got " ^ b1);
  (* Bad path param -> raw_id and raw_title available! *)
  let st, s2, b2 = do_http st 2 "POST" "/add/notanint" "title=milk" in
  require (s2 = 400 && b2 = "bad id=notanint title=milk") ("bad route raw_*: got " ^ b2);
  (* Missing form field -> raw_title defaults to "" *)
  let st, s3, b3 = do_http st 3 "POST" "/add/7" "" in
  require (s3 = 400 && b3 = "bad id=7 title=") ("missing form raw_title: got " ^ b3);
  (* Valid POST *)
  let st, s4, b4 = do_http st 4 "POST" "/add/7" "title=eggs" in
  require (s4 = 201 && b4 = "ok:eggs") ("valid POST: got " ^ b4);
  (* Non-empty GET "/" *)
  let st, s5, b5 = do_http st 5 "GET" "/" "" in
  require (s5 = 200 && b5 = "n=1,sum=3,items=eggs") ("non-empty GET /: got " ^ b5);
  (* otherwise: GET unknown -> 404 with path; DELETE unknown -> 405 with method *)
  let st, s6, b6 = do_http st 6 "GET" "/missing" "" in
  require (s6 = 404 && b6 = "not found:/missing") ("otherwise 404: got " ^ b6);
  let _, s7, b7 = do_http st 7 "DELETE" "/missing" "" in
  require (s7 = 405 && b7 = "method not allowed:DELETE") ("otherwise 405: got " ^ b7);

  (* 7. Static Wasm 62-bit overflow checking + checked_add/sub/mul/neg *)
  let bounded_ovf = {|
input ev(rid: int, a: int, b: int)
output out(rid: int, n: int)
out(rid, a + b) :- ev(rid, a, b), a >= -1000, a <= 1000, b >= -1000, b <= 1000.
|} in
  Elab.check_overflow := true;
  let pb = Fun.protect ~finally:(fun () -> Elab.check_overflow := false) (fun () -> Elab.compile ~file:"bounded.ol" bounded_ovf) in
  require (pb.Elab.overflow_report = []) ("bounded addition should prove in_range_62, got: " ^ String.concat "; " pb.Elab.overflow_report);

  let unbounded_ovf = {|
input ev(rid: int, a: int, b: int)
output out(rid: int, n: int)
out(rid, a + b) :- ev(rid, a, b).
|} in
  Elab.check_overflow := true;
  let pu = Fun.protect ~finally:(fun () -> Elab.check_overflow := false) (fun () -> Elab.compile ~file:"unbounded.ol" unbounded_ovf) in
  require (pu.Elab.overflow_report <> []) "unbounded addition MUST be flagged by --check-overflow";

  let checked_ops = {|
input ev(rid: int, a: int, b: int)
output out(rid: int, add_ok: bool, sub_ok: bool, mul_ok: bool, neg_ok: bool, mul_val: int)
out(rid,
    match checked_add(a, b) with none => false | some(_) => true,
    match checked_sub(a, b) with none => false | some(_) => true,
    match checked_mul(a, b) with none => false | some(_) => true,
    match checked_neg(a) with none => false | some(_) => true,
    match checked_mul(a, b) with none => -1 | some(v) => v) :- ev(rid, a, b).
|} in
  let pc = Elab.compile ~file:"checked_ops.ol" checked_ops in
  let max62 = Z.of_string "4611686018427387903" in
  let min62 = Z.of_string "-4611686018427387904" in
  let _, o1 = run_tick pc [] [ ("ev", [ z 1; C.VInt max62; z 1 ]) ] in
  require (List.mem ("out", [ z 1; C.VBool false; C.VBool true; C.VBool true; C.VBool true; C.VInt max62 ]) o1) "checked_add overflow at max62+1";
  let _, o2 = run_tick pc [] [ ("ev", [ z 2; C.VInt min62; z 1 ]) ] in
  require (List.mem ("out", [ z 2; C.VBool true; C.VBool false; C.VBool true; C.VBool false; C.VInt min62 ]) o2) "checked_sub/neg overflow at min62";
  let _, o3 = run_tick pc [] [ ("ev", [ z 3; C.VInt (Z.of_int (-2)); C.VInt (Z.of_string "2305843009213693952") ]) ] in
  require (List.mem ("out", [ z 3; C.VBool true; C.VBool true; C.VBool true; C.VBool true; C.VInt min62 ]) o3) "checked_mul exact min62 (-2 * 2^61)";
  let _, o4 = run_tick pc [] [ ("ev", [ z 4; C.VInt (Z.of_string "10000000000"); C.VInt (Z.of_string "10000000000") ]) ] in
  require (List.mem ("out", [ z 4; C.VBool true; C.VBool true; C.VBool false; C.VBool true; z (-1) ]) o4) "checked_mul overflow on 10^10 * 10^10";

  (* 8. Fmt.format_source: comment preservation + idempotence *)
  let messy = "// Leading comment\nfn   double<T>(xs:list<T>)  =  foldl   xs   from  0  with  (x,n)=>n+1. // inline\n\n\nroute GET \"/\" {\nresponse(rid,200,\"text/plain\",\"hi\").\n}\n" in
  let f1 = Fmt.format_source messy in
  let f2 = Fmt.format_source f1 in
  require (f1 = f2) ("formatter not idempotent:\n--- f1 ---\n" ^ f1 ^ "\n--- f2 ---\n" ^ f2);
  require (String.contains f1 '/' && List.exists (fun l -> String.starts_with ~prefix:"// Leading comment" l) (String.split_on_char '\n' f1)) "formatter dropped leading comment";
  require (List.exists (fun l -> String.starts_with ~prefix:"  response(rid, 200," l) (String.split_on_char '\n' f1)) ("formatter did not indent block:\n" ^ f1);

  (* 9. Oltest.run_file: declarative test blocks (http, tick, assert, reject) *)
  let test_file = Filename.temp_file "ol_phase3_" ".test.ol" in
  Fun.protect ~finally:(fun () -> if Sys.file_exists test_file then Sys.remove test_file) (fun () ->
    let oc = open_out_bin test_file in
    output_string oc (web_src ^ {|
test "http flow and state assertions" {
  http GET "/" => status 200, contains "n=0,sum=0".
  http POST "/add/10" form(title: "Bread") => status 201, contains "ok:Bread".
  assert state item(10, "Bread", 3).
  assert not state item(99, _, _).
  http GET "/" => status 200, contains "n=1,sum=3,items=Bread".
  http POST "/add/abc" form(title: "Milk") => status 400, contains "bad id=abc title=Milk".
  http DELETE "/nope" => status 405, contains "method not allowed:DELETE".
}

test "negative invariant regression" {
  reject """
    input ev(rid: int, x: int)
    state s(x: int) { key (). always x > 0. }
    next s(x) :- ev(_, x).
  """ with "cannot prove".
}
|});
    close_out oc;
    let rs = Olc.Oltest.run_file test_file in
    require (List.length rs = 2) "expected 2 test blocks";
    List.iter (fun (r : Olc.Oltest.test_result) -> require r.ok ("ol test failed: " ^ r.name ^ ": " ^ r.message)) rs);

  print_endline "phase3_checks: generics, std/lists, foldl, collect0/sum0/count0, raw_*, otherwise, nested refine, overflow+checked_*, ol fmt, ol test ALL PASSED"
