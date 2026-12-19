(* Executable lessons: run the actual examples through multiple ticks, checking
   boundaries, retention, ordering, escaping, and asynchronous completion. *)
module C = Oc_core
open Olc

let fail fmt = Printf.ksprintf (fun message -> failwith ("examples: " ^ message)) fmt
let require label condition = if not condition then fail "%s" label
let z n = C.VInt (Z.of_int n)
let s text = C.VStr text
let b value = C.VBool value
let fact name values = Lexer.intern name, values
let rows name facts = List.filter_map (fun (r, values) -> if r = Lexer.intern name then Some values else None) facts
let has text fragment =
  let rec search i = i + String.length fragment <= String.length text &&
    (String.sub text i (String.length fragment) = fragment || search (i + 1)) in
  search 0

let rec root dir =
  if Sys.file_exists (Filename.concat dir "examples/todo/todo.ol") then dir
  else if Filename.dirname dir = dir then fail "no examples directory"
  else root (Filename.dirname dir)
let load relative =
  let file = Filename.concat (root (Sys.getcwd ())) ("examples/" ^ relative) in
  let p = Elab.compile ~file (Elab.read_text file) in
  require (relative ^ " has no deferred output/state outcomes") (p.Elab.keys = [] && p.Elab.answers = []);
  p

let step p state inputs =
  (match Olart.input_error p.Elab.input_contracts p.Elab.input_keys inputs with
  | Some error -> fail "%s" error | None -> ());
  match C.tick 1_000_000 p.Elab.prog state (C.norm inputs) with
  | None -> fail "tick ran out of fuel"
  | Some (next, out) ->
      let violations = Server.violations p ~before:state inputs next out in
      require (String.concat "; " violations) (violations = []);
      next, out

let request id method_ path form =
  let segments = List.filter (( <> ) "") (String.split_on_char '/' path) in
  [fact "tick" [z id]; fact "request" [z id; s method_; s path]]
  @ List.mapi (fun pos seg -> fact "segment" [z id; z pos; s seg]) segments
  @ List.map (fun (key, value) -> fact "form" [z id; s key; s value]) form
let event id name values = [fact "tick" [z id]; fact name (z id :: values)]
let reply out =
  match rows "response" out, rows "redirect" out with
  | [[_; C.VInt status; _; C.VStr body]], [] -> Z.to_int status, body
  | [], [[_; C.VStr location]] -> 303, location
  | _ -> fail "expected exactly one HTTP reply"
let status expected out = require (Printf.sprintf "HTTP status %d" expected) (fst (reply out) = expected)

let todo () =
  let p = load "todo/todo.ol" in
  let state = ref [] in
  let call id method_ path fields =
    let next, out = step p !state (request id method_ path fields) in state := next; out in
  status 200 (call 100 "GET" "/" []);
  status 400 (call 101 "POST" "/add" []);
  List.iter (fun title -> status 400 (call 102 "POST" "/add" ["title", title]))
    [""; " \t\n"];
  status 400 (call 103 "POST" "/add" ["title", String.make 201 'x']);
  require "invalid todos leave no state" (!state = []);
  status 303 (call 104 "POST" "/add" ["title", "<b>learn OL</b>"]);
  let html = snd (reply (call 105 "GET" "/" [])) in
  require "todo escapes submitted markup" (has html "&lt;b&gt;learn OL&lt;/b&gt;" && not (has html "<b>learn OL</b>"));
  status 404 (call 106 "POST" "/toggle/104/extra" []);
  status 404 (call 107 "POST" "/toggle/0104" []);
  require "malformed routes do not toggle" (rows "todo" !state = [[z 104; s "<b>learn OL</b>"; b false]]);
  status 303 (call 108 "POST" "/toggle/104" []);
  require "toggle changes only done" (rows "todo" !state = [[z 104; s "<b>learn OL</b>"; b true]]);
  status 303 (call 109 "POST" "/clear" []);
  require "clear removes completed todos" (!state = []);
  status 404 (call 110 "POST" "/unknown" []);
  status 405 (call 111 "PATCH" "/" []);
  (* Keep the guide's rename exercise executable, including its failing proof. *)
  let file = Filename.concat (root (Sys.getcwd ())) "examples/todo/todo.ol" in
  let source = Elab.read_text file in
  let rename = {|
route POST "/rename/{id: int}" form(title: Title) {
  update todo(id, title.value, done) :- todo(id, _, done), form(rid, "title", title.value), not toggling(_, id).
  redirect(rid, "/") :- todo(id: id, ..).
  response(rid, 404, "text/plain; charset=utf-8", "no such todo") :- not todo(id: id, ..).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id or title").
}
|} in
  (match Elab.compile ~file (source ^ rename) with
  | _ -> fail "renaming should contradict the original provenance property"
  | exception Ast.Error (_, message) -> require "rename fails its property" (has message "cannot prove this property"));
  let old = "form(id, \"title\", title)" in
  let pos = let rec find i = if String.sub source i (String.length old) = old then i else find (i+1) in find 0 in
  let changed = String.sub source 0 pos ^ "form(_, \"title\", title)" ^
    String.sub source (pos + String.length old) (String.length source - pos - String.length old) in
  let renamed = Elab.compile ~file (changed ^ rename) in
  let next, out = step renamed [fact "todo" [z 104; s "old"; b false]]
    (request 120 "POST" "/rename/104" ["title", "new"]) in
  status 303 out;
  require "guide rename works with the revised property" (rows "todo" next = [[z 104; s "new"; b false]])

let shop () =
  let p = load "shop/shop.ol" in
  let quote fields = snd (step p [] (request 200 "GET" "/quote" fields)) in
  let valid = ["price", "12.50"; "qty", "3"; "tax", "825"] in
  require "money quote uses tax cents, not the route's basis points" (reply (quote valid) = (200, "37.50 + 3.09 tax = 40.59\n"));
  List.iter (fun fields -> status 400 (quote fields))
    [[]; ["price", "-1.00"; "qty", "3"; "tax", "825"]; ["price", "1.00"; "qty", "03"; "tax", "0"]];
  let next, out = step p [] (request 201 "POST" "/add" ["item", "tea"; "price", "2.50"]) in
  status 200 out;
  let next, _ = step p next (request 202 "POST" "/add" ["item", "tea"; "price", "2.50"]) in
  require "equal prices still count twice" (reply (snd (step p next (request 203 "GET" "/cart" []))) = (200, "total 5.00\n"));
  status 405 (snd (step p next (request 204 "GET" "/add" [])))

let notes () =
  let p = load "notes/notes.ol" in
  let token = String.make 32 'a' in
  let initial = C.norm [fact "session" [s token; s "ada"]; fact "note" [z 1; s "ada"; s "<mine>"]; fact "note" [z 2; s "grace"; s "private"]] in
  let authenticated id method_ path fields = request id method_ path fields @ [fact "cookie" [z id; s "sid"; s token]] in
  let _, out = step p initial (authenticated 300 "GET" "/" []) in
  let html = snd (reply out) in
  require "only the viewer's note is rendered, escaped" (has html "&lt;mine&gt;" && not (has html "private"));
  let next, _ = step p initial (authenticated 301 "POST" "/delete" ["id", "2"]) in
  require "another owner's note is retained" (C.db_eqb initial next);
  let next, _ = step p next (authenticated 302 "POST" "/delete" ["id", "1"]) in
  require "own note is deleted" (rows "note" next = [[z 2; s "grace"; s "private"]]);
  let next, _ = step p next (authenticated 303 "POST" "/logout" []) in
  require "logout removes the session, retains notes" (rows "session" next = [] && List.length (rows "note" next) = 1)

let range () =
  let p = load "range/nearby.ol" in
  let search id radius = event id "search" [z 0; z 0; z radius] in
  let _, out = step p p.Elab.init (search 400 32) in
  require "circle includes its edge but excludes the box corner" (List.sort compare (rows "nearby" out) = [[z 400; z 1]; [z 400; z 2]]);
  let next, _ = step p p.Elab.init (event 401 "move" [z 3; z 0; z 1] @ [fact "erase" [z 401; z 3]]) in
  require "documented move-over-erase policy" (List.mem [z 3; z 0; z 1] (rows "point" next));
  let host = Server.load_state p ~db_path:None in
  let before = Server.db_of host in
  List.iter (fun bad ->
    (match Server.run_tick host bad with Server.Failed _ -> () | _ -> fail "invalid input batch was accepted");
    require "rejected batch leaves state untouched" (C.db_eqb before (Server.db_of host)))
    [search 402 (-1) @ [fact "move" [z 402; z 99; z 1; z 2]];
     event 403 "move" [z 1; z 2; z 3] @ [fact "move" [z 403; z 1; z 4; z 5]]]

let deadlines () =
  let p = load "deadlines/jobs.ol" in
  let next, out = step p [] (request 500 "POST" "/jobs" ["title", "index docs"] @ [fact "time" [z 500; z 100]]) in
  status 303 out;
  let clock id time = event id "clock" [] @ [fact "time" [z id; z time]] in
  let pending, _ = step p next (clock 501 10099) in
  require "waits until the deadline" (rows "waiting" pending = [[z 500; z 100]]);
  let expired, _ = step p pending (clock 502 10100) in
  require "deadline records a timeout" (rows "waiting" expired = [] && rows "timed_out" expired = [[z 500]]);
  let late, late_out = step p expired (request 503 "POST" "/jobs/500/done" []) in
  status 409 late_out;
  require "late completion cannot overwrite timeout" (rows "completed" late = []);
  let done_, done_out = step p next (request 504 "POST" "/jobs/500/done" []) in
  status 303 done_out;
  require "timely completion finishes waiting" (rows "waiting" done_ = [] && rows "completed" done_ = [[z 500]]);
  let retained, _ = step p done_ (request 505 "GET" "/" []) in
  require "completed job survives unrelated requests" (C.db_eqb done_ retained)

let ports () =
  let p = load "ports/words.ol" in
  let next, out = step p [] (request 510 "POST" "/notes" ["text", "two words"] @ [fact "time" [z 510; z 100]]) in
  status 303 out;
  require "post emits count command to port" (rows "count" out = [[z 510; z 510; s "two words"]]);
  let counted, _ = step p next (event 511 "counted" [z 510; z 2]) in
  require "port reply completes waiting" (rows "waiting" counted = [] && rows "words" counted = [[z 510; z 2]]);
  let clock id time = event id "clock" [] @ [fact "time" [z id; z time]] in
  let expired, _ = step p next (clock 512 10100) in
  require "stalled port times out to uncounted" (rows "waiting" expired = [] && rows "uncounted" expired = [[z 510]])

let desktop () =
  let p = load "desktop/notes.ol" in
  let state = ref p.Elab.init in
  let tick inputs =
    let next, out = step p !state inputs in state := next; out in
  ignore (tick [fact "tick" [z 900]; fact "click" [z 900; s "theme"; z 0]]);
  require "theme toggles to light" (rows "appearance" !state = [[b false]]);
  ignore (tick [fact "tick" [z 901]; fact "submitted" [z 901; s "new"; z 0]; fact "field" [z 901; s "title"; s "Ship clean samples"]]);
  require "new note added" (List.exists (function [C.VInt id; C.VStr t; C.VBool false] -> Z.to_int id = 901 && t = "Ship clean samples" | _ -> false) (rows "note" !state));
  ignore (tick [fact "tick" [z 902]; fact "click" [z 902; s "clear"; z 0]]);
  require "clear removes completed init note only" (List.length (rows "note" !state) = 2);
  let out = tick [fact "tick" [z 903]; fact "click" [z 903; s "pick"; z 0]] in
  require "pick emits pick_folder" (rows "pick_folder" out <> []);
  let out = tick [fact "tick" [z 904]; fact "folder_picked" [z 904; z 903; s "/tmp/notes"]] in
  require "picked folder stored and notified" (rows "folder" !state = [[s "/tmp/notes"]] && rows "notify" out <> [])

let epochs () =
  let p = load "epochs/epochs.ol" in
  let record id n get = request id "POST" "/epoch" ["n", string_of_int n; "label", "<epoch>"; "get10", "1000"; "get100", "2000"; "get1000", string_of_int get; "post1000", "3000"] in
  let next, _ = step p [] (record 600 0 10000) in
  let next, _ = step p next (record 601 1 9000) in
  let next, _ = step p next (record 602 2 8900) in
  let _, out = step p next (request 603 "GET" "/status" []) in
  require "record ordering retains chronological stall computation" (snd (reply out) = "epochs=3 todo_stalls=1 best_get1000_ns=8900 suite_stalls=0 best_suite_geo=none\n");
  let _, out = step p next (request 604 "GET" "/" []) in
  require "epoch labels remain escaped" (has (snd (reply out)) "&lt;epoch&gt;");
  let _, out = step p [] (request 605 "GET" "/llm" []) in
  require "empty model history renders" (has (snd (reply out)) "No results yet");
  let model_state = C.norm [
    fact "llm_epoch" [z 1; s "<change>"];
    fact "llm_result" [z 1; s "vendor/model-a"; z 1000; z 750; z 500; z 125; z 1234; z 90]] in
  let _, out = step p model_state (request 606 "GET" "/llm" []) in
  let html = snd (reply out) in
  List.iter (fun expected -> require ("model record field: " ^ expected) (has html expected))
    ["model-a"; "&lt;change&gt;"; ">100%</td>"; ">75%</td>"; ">50%</td>";
     ">12.5</td>"; ">$1.234</td>"; ">1 min</td>"]

let sandbox_feedback () =
  let file = Filename.concat (root (Sys.getcwd ())) "examples/egress/ask.ol" in
  let source = Elab.read_text file in
  let compile source =
    let previous = !Elab.sandbox in
    Fun.protect ~finally:(fun () -> Elab.sandbox := previous)
      (fun () -> Elab.sandbox := true; Elab.compile ~file source) in
  let p = compile source in
  let state, out = step p p.Elab.init (request 700 "POST" "/ask" ["q", "hello"]) in
  status 303 out;
  require "only the posted question and instruction are sent"
    (rows "answer" out = [[z 700; z 700; s "Answer briefly: hello"]]);
  let state, _ = step p state (event 701 "answer_data" [z 700; s "Answer briefly: hello"; s "<answer>"]) in
  let _, out = step p state (request 702 "GET" "/" []) in
  let html = snd (reply out) in
  require "public replies render escaped; private state never renders"
    (has html "&lt;answer&gt;" && not (has html "4417"));
  List.iter (fun (method_, path) -> status 404 (snd (step p state (request 703 method_ path []))))
    ["GET", "/unknown"; "POST", "/unknown"; "PATCH", "/"];
  let replace old replacement =
    let rec find i =
      if i + String.length old > String.length source then fail "mutation target missing: %s" old
      else if String.sub source i (String.length old) = old then i else find (i + 1) in
    let pos = find 0 in
    String.sub source 0 pos ^ replacement ^ String.sub source (pos + String.length old)
      (String.length source - pos - String.length old) in
  List.iter (fun (label, changed) ->
    match compile changed with
    | _ -> fail "%s leaked private state" label
    | exception Ast.Error (_, message) ->
        require (label ^ " rejected by its egress contract") (has message "contract of answer" && has message "4417"))
    ["direct egress", replace
       "answer(rid, rid, \"Answer briefly: \" ++ q) :- posted(rid, q)."
       "answer(rid, rid, q ++ private_text) :- posted(rid, q), staff_note(private_text).";
     "browser feedback", replace
       "home(rid), page(rid, items)."
       "home(rid), page(rid, items), staff_note(\"the staff room code is 4417\")."]

let access () =
  let p = load "access/access.ol" in
  let call path = snd (step p p.Elab.init (request 800 "GET" path [])) in
  status 200 (call "/access/ada/handbook");
  status 403 (call "/access/ada/payroll");
  status 200 (call "/access/grace/payroll");
  status 403 (call "/access/unknown/handbook");
  (* A cycle adds no new values; the recursive fixpoint still terminates. *)
  let cyclic = C.norm (fact "parent" [s "staff"; s "engineering"] :: p.Elab.init) in
  status 200 (snd (step p cyclic (request 801 "GET" "/access/ada/handbook" [])))

let shipping () =
  let p = load "shipping/shipping.ol" in
  let call raw = reply (snd (step p [] (request 810 "GET" "/quote/42" ["grams", raw]))) in
  require "box quote" (call "750" = (200, "order 42: 350 cents\n"));
  require "letter quote" (call "100" = (200, "order 42: 100 cents\n"));
  require "result error is rendered" (call "0" = (200, "order 42: weight must be 1 to 20000 grams\n"));
  require "malformed integer is rejected at the route" (fst (call "0750") = 400)

let projects () =
  let p = load "projects/projects.ol" in
  let state, out = step p [] (request 820 "POST" "/projects" ["name", "Compiler"]) in
  status 201 out;
  let state, out = step p state (request 821 "POST" "/projects/820/draft" ["text", "test ownership"]) in
  status 200 out;
  require "draft stored under its owner" (rows "draft" state = [[z 820; s "test ownership"]]);
  let state, _ = step p state (request 822 "POST" "/projects/820/close" []) in
  require "closing cascades to owned state" (rows "project" state = [] && rows "draft" state = []);
  let next, out = step p state (request 823 "POST" "/projects/820/draft" ["text", "orphan"]) in
  status 404 out;
  require "an absent owner cannot acquire a draft" (rows "draft" next = [])

let migration () =
  let before = load "migrations/before.ol" in
  let after = load "migrations/after.ol" in
  let path = Filename.temp_file "ol_example_migration" ".sqlite" in
  Sys.remove path;
  Fun.protect ~finally:(fun () ->
    List.iter (fun suffix -> try Sys.remove (path ^ suffix) with Sys_error _ -> ()) [""; "-wal"; "-shm"])
    (fun () ->
      ignore (Server.load_state before ~db_path:(Some path));
      let migrated = Server.load_state after ~db_path:(Some path) |> Server.db_of in
      require "stored row acquires a revision" (rows "preference" migrated = [[s "theme"; s "dark"; z 1]]);
      let reopened = Server.load_state after ~db_path:(Some path) |> Server.db_of in
      require "reopening does not migrate twice" (C.db_eqb migrated reopened))

let digest () =
  let p = load "digest/digest.ol" in
  let call value = snd (step p [] (request 830 "POST" "/digest" ["text", value])) in
  require "SHA-256 published abc vector" (reply (call "abc") =
    (200, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\n"));
  status 400 (call (String.make 4097 'x'))

let () =
  Server.quiet := true;
  List.iter (fun (name, test) -> test (); Printf.printf "examples: %s passed\n%!" name)
    ["todo routes and guide exercise", todo; "money and cart", shop; "session isolation", notes;
     "spatial input contracts", range; "job deadlines", deadlines; "port contracts and deadlines", ports; "desktop notes", desktop; "record folds", epochs;
     "sandbox feedback and private state", sandbox_feedback;
     "recursive access", access; "nominal shipping quotes", shipping;
     "owned drafts", projects; "stored schema migration", migration; "bounded digests", digest]
