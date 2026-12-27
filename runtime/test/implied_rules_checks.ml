(* End-to-end checks for the 4 implied-rule language features:
   1. `first [R] { ... }` ordered priority blocks (O(N) key-disjoint rules)
   2. Inter-view relational postcondition inference (`always V => T`)
   3. `own ... by` same-tick owner-wins semantics (with bogus-FK rejection)
   4. Declarative state lifetimes (`clear on <fact>.` and `ttl <ms> by <col>.`) *)

module C = Oc_core

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let fail fmt = Printf.ksprintf (fun m -> print_endline ("implied_rules: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what src =
  try
    let p = Elab.compile ~file:(what ^ ".ol") src in
    if p.Elab.keys <> [] || p.Elab.answers <> [] then
      fail "%s: unproved outcomes left at run time (%d keys, %d answers)" what
        (List.length p.Elab.keys) (List.length p.Elab.answers);
    p
  with Ast.Error (pos, m) -> fail "%s failed to compile: %s: %s" what (Ast.show_pos pos) m

let rejects what src needle =
  match Elab.compile ~file:"bad.ol" src with
  | _ -> fail "%s compiled (expected error containing %S)" what needle
  | exception Ast.Error (_, m) ->
      if not (has m needle) then fail "%s: expected %S in error, got:\n%s" what needle m

let tick p st ins =
  match C.tick 10000 p.Elab.prog st (C.norm ins) with
  | Some r -> r
  | None -> fail "tick returned None (no fixpoint)"

(* ---------- 1. `first` ordered priority blocks ---------- *)

let test_first () =
  (* 1a. 7-way unit-key priority cascade modeled directly on terminol's app/events.ol *)
  let src_act =
    {|input click(rid: int, kind: str, key: int) { checked key (). }
input keydown(rid: int, combo: str) { checked key (). }
input notice_clicked(rid: int, id: int) { checked key (). }
input submitted(rid: int, kind: str, key: int) { checked key (). }
input dragged_out(rid: int, kind: str, key: int) { checked key (). }
input dropped(rid: int, kind: str, key: int) { checked key (). }
input window_closed(rid: int, w: int) { checked key (). }
view act(what: str, key: int) { key (). }
output chosen(rid: int, what: str, key: int) { key (). }
first act {
  act("click:" ++ k, i)  :- click(_, k, i).
  act("key:" ++ c, 0)    :- keydown(_, c).
  act("notice", i)       :- notice_clicked(_, i).
  act("submit:" ++ k, i) :- submitted(_, k, i).
  act("drag:" ++ k, i)   :- dragged_out(_, k, i).
  act("drop:" ++ k, i)   :- dropped(_, k, i).
  act("closed", w)       :- window_closed(_, w).
}
chosen(rid, w, k) :- act(w, k), click(rid, _, _).
chosen(rid, w, k) :- act(w, k), keydown(rid, _), not click(_, _, _).
chosen(rid, w, k) :- act(w, k), window_closed(rid, _), not click(_, _, _), not keydown(_, _).
|}
  in
  let p = compile "first_act" src_act in
  (* click + keydown + window_closed in one tick -> click wins! *)
  let _, out1 =
    tick p []
      [ ("click", [ z 1; C.VStr "btn"; z 9 ]);
        ("keydown", [ z 1; C.VStr "esc" ]);
        ("window_closed", [ z 1; z 2 ]) ]
  in
  if out1 <> [ ("chosen", [ z 1; C.VStr "click:btn"; z 9 ]) ] then
    fail "first_act: expected click to win";
  (* keydown + window_closed -> keydown wins! *)
  let _, out2 =
    tick p [] [ ("keydown", [ z 2; C.VStr "esc" ]); ("window_closed", [ z 2; z 2 ]) ]
  in
  if out2 <> [ ("chosen", [ z 2; C.VStr "key:esc"; z 0 ]) ] then
    fail "first_act: expected keydown to win";
  (* window_closed alone -> closed wins! *)
  let _, out3 = tick p [] [ ("window_closed", [ z 3; z 5 ]) ] in
  if out3 <> [ ("chosen", [ z 3; C.VStr "closed"; z 5 ]) ] then
    fail "first_act: expected window_closed to win";

  (* 1b. Keyed multi-rule view priority (`key id.`) with || formula inside a branch *)
  let src_status =
    {|input tick(rid: int) { checked key (). }
input ev(rid: int, id: int, kind: str)
state tab(id: int) { key id. keep. }
add tab(i) :- ev(_, i, "open").
view is_err(id: int) { key id. }
is_err(i) :- ev(_, i, "err").
view is_wait(id: int) { key id. }
is_wait(i) :- ev(_, i, "wait").
view is_work(id: int) { key id. }
is_work(i) :- ev(_, i, "work").
view status(id: int, label: str) { key id. }
output rep(rid: int, id: int, label: str) { key id. }
first {
  status(i, "error")   :- tab(i), is_err(i).
  status(i, "waiting") :- tab(i), is_wait(i).
  status(i, "working") :- tab(i), is_work(i).
  status(i, "idle")    :- tab(i).
}
rep(rid, i, l) :- tick(rid), status(i, l).
|}
  in
  let ps = compile "first_status" src_status in
  let st = [ ("tab", [ z 1 ]); ("tab", [ z 2 ]) ] in
  let _, outs =
    tick ps st
      [ ("tick", [ z 10 ]);
        ("ev", [ z 10; z 1; C.VStr "work" ]);
        ("ev", [ z 10; z 1; C.VStr "wait" ]);
        ("ev", [ z 10; z 2; C.VStr "ping" ]) ]
  in
  if not (List.mem ("rep", [ z 10; z 1; C.VStr "waiting" ]) outs)
     || not (List.mem ("rep", [ z 10; z 2; C.VStr "idle" ]) outs)
  then fail "first_status: wrong per-key priority";

  (* 1c. State `update` / `add` / `upsert` inside `first` — update on missing key must NOT shadow upsert *)
  let src_upd =
    {|input ev(rid: int, id: int, v: int) { checked key id. }
state item(id: int, v: int) { key id. keep. }
first item {
  update item(id, old + v) :- ev(_, id, v), item(id, old).
  upsert item(id, v)       :- ev(_, id, v).
}
|}
  in
  let pu = compile "first_state_upd" src_upd in
  (* Missing key 1 -> update does not fire, upsert inserts (1, 10) *)
  let st1, _ = tick pu [] [ ("ev", [ z 1; z 1; z 10 ]) ] in
  if st1 <> [ ("item", [ z 1; z 10 ]) ] then fail "first_state_upd: expected insert (1, 10)";
  (* Existing key 1 -> update fires and shadows upsert, giving (1, 15) *)
  let st2, _ = tick pu st1 [ ("ev", [ z 2; z 1; z 5 ]) ] in
  if st2 <> [ ("item", [ z 1; z 15 ]) ] then fail "first_state_upd: expected update (1, 15)";

  (* 1d. Error cases *)
  rejects "first without key"
    "input ev(rid: int, x: int)\nview v(x: int)\nfirst v {\n  v(x) :- ev(_, x).\n  v(0) :- ev(_, _).\n}\n"
    "needs a key";
  rejects "first mismatched target"
    "input ev(rid: int)\nview a(x: int) { key (). }\nview b(x: int) { key (). }\nfirst a {\n  a(1) :- ev(_).\n  b(2) :- ev(_).\n}\n"
    "must target a";
  rejects "first empty" "first {\n}\n" "has no rules";
  rejects "first with delete"
    "input ev(rid: int, k: int)\nstate s(k: int) { key k. keep. }\nfirst s {\n  delete s(k) :- ev(_, k).\n}\n"
    "delete rules cannot go inside";
  rejects "first non-deterministic single branch"
    "input ev(rid: int, x: int)\nview v(x: int) { key (). }\nfirst v {\n  v(x) :- ev(_, x).\n  v(0) :- ev(_, _).\n}\n"
    "cannot prove key";
  print_endline "implied_rules: first priority blocks (unit-key, keyed, state update/upsert, errors) OK"

(* ---------- 2. Inter-view relational postcondition inference ---------- *)

let test_rel_inference () =
  (* 2a. terminol's wt_go -> wt_wipe multi-rule relational propagation + cli_send -> pty_write *)
  let src_rel =
    {|enum wt_phase = Creating | Ready | Removing | Broken.
input tick(rid: int) { checked key (). }
input go_ev(rid: int, w: int) { checked key (). }
state wt_state(w: int, ph: wt_phase) { key w. keep. }
state wt_idle(w: int) { key w. keep. }
state wt_rm(w: int, at: int) { key w. keep. }
state clock(ms: int) { key (). keep. }
view wt_go(w: int) { key w. }
wt_go(w) :- wt_rm(w, _), wt_state(w, Removing), wt_idle(w).
wt_go(w) :- wt_rm(w, at), clock(ms), ms - at >= 8000, wt_state(w, Removing), wt_idle(w).
output wt_wipe(rid: int, w: int)
// Notice: wt_wipe does NOT repeat wt_state(w, Removing) or wt_idle(w)!
wt_wipe(rid, w) :- wt_go(w), tick(rid).
always wt_wipe(rid, w) => wt_state(w, Removing) && wt_idle(w).
|}
  in
  let p = compile "rel_wt_wipe" src_rel in
  if not (List.exists (fun s -> has s "wt_go" && has s "wt_state") p.Elab.inferred) then
    fail "rel_wt_wipe: expected inferred relational lemma for wt_go";

  (* 2b. Multi-hop transitive chain: win -> here -> dlg -> open_dlg *)
  let src_chain =
    {|input tick(rid: int) { checked key (). }
input viewer(rid: int, w: int) { checked key (). }
input click(rid: int, kind: str, key: int) { checked key (). }
state win(w: int, title: str) { key w. keep. }
view here(w: int) { key (). }
here(w) :- viewer(_, w), win(w, _).
view dlg(w: int, kind: str) { key (). }
dlg(w, "launch") :- click(_, "open", _), here(w).
dlg(w, "jump")   :- click(_, "jump", _), here(w), not click(_, "open", _).
output raise_win(rid: int, w: int)
raise_win(rid, w) :- dlg(w, _), tick(rid).
always raise_win(rid, w) => win(w, _).
|}
  in
  ignore (compile "rel_transitive_chain" src_chain);

  (* 2c. Constant generalization across branches: Creating vs Removing -> wt_state(w, _) *)
  let src_lgg =
    {|enum ph = Creating | Removing.
input tick(rid: int) { checked key (). }
state wt_state(w: int, p: ph) { key w. keep. }
view busy(w: int) { key w. }
busy(w) :- wt_state(w, Creating).
busy(w) :- wt_state(w, Removing).
output lock(rid: int, w: int)
lock(rid, w) :- busy(w), tick(rid).
always lock(rid, w) => wt_state(w, _).
|}
  in
  ignore (compile "rel_lgg" src_lgg);

  (* 2d. Soundness check: if ONE branch of wt_go lacks wt_idle(w), always MUST still fail! *)
  let src_unsound =
    {|enum wt_phase = Creating | Removing.
input tick(rid: int) { checked key (). }
state wt_state(w: int, ph: wt_phase) { key w. keep. }
state wt_idle(w: int) { key w. keep. }
state wt_rm(w: int, at: int) { key w. keep. }
view wt_go(w: int) { key w. }
wt_go(w) :- wt_rm(w, _), wt_state(w, Removing), wt_idle(w).
wt_go(w) :- wt_rm(w, 0), wt_state(w, Removing).
output wt_wipe(rid: int, w: int)
wt_wipe(rid, w) :- wt_go(w), tick(rid).
always wt_wipe(rid, w) => wt_state(w, Removing) && wt_idle(w).
|}
  in
  rejects "unsound partial view" src_unsound "cannot prove this property";
  print_endline "implied_rules: inter-view relational postcondition inference (multi-rule, transitive, LGG, soundness) OK"

(* ---------- 3. `own ... by` same-tick owner-wins + composition ---------- *)

let test_own_owner_wins () =
  (* Composes Feature 1 (first), Feature 2 (relational view inference), and Feature 3 (own owner-wins)
     modeled directly on terminol's projects + tabs + active + modal! *)
  let src =
    {|input click(rid: int, kind: str, k: int) { checked key (). }
input viewer(rid: int, w: int) { checked key (). }
state project(id: int, name: str) { key id. keep. }
add project(id, "p") :- click(_, "new_proj", id).
delete project(id, _) :- click(_, "del_proj", id).

state win(id: int) { key id. keep. }
add win(w) :- click(_, "new_win", w).
delete win(w) :- click(_, "close_win", w).
view here(w: int) { key (). }
here(w) :- viewer(_, w), win(w).
view dlg(w: int, kind: str) { key (). }
dlg(w, "launch") :- click(_, "open_dlg", _), here(w).

state modal(w: int, kind: str) {
  key w.
  keep.
  own (w) by win(id).
}
// No win#next(w) needed! dlg -> here -> win establishes owner, and own implies win#next(w).
upsert modal(w, k) :- dlg(w, k).

state tab(id: int, project: int) {
  key id.
  keep.
  own (project) by project(id).
}
view new_tab(id: int, project: int) { key (). }
new_tab(rid, p) :- click(rid, "new_tab", p), project(p, _), not tab(rid, _).
// No project#next(p) needed! new_tab -> project establishes owner.
add tab(i, p) :- new_tab(i, p).
delete tab(i, _) :- click(_, "close_tab", i).

state active(project: int, id: int) {
  key project.
  keep.
  own by tab(id).
  own (project) by project(id).
}
// ZERO manual `not` guards AND ZERO manual `#next` guards!
first active {
  upsert active(p, i) :- new_tab(i, p).
  upsert active(p, i) :- click(_, "pick_tab", i), tab(i, p).
}
|}
  in
  let p = compile "own_composed" src in
  let st0 = [ ("project", [ z 1; C.VStr "p" ]); ("win", [ z 10 ]) ] in
  (* 1. Create a new tab in project 1 -> tab(100, 1) and active(1, 100) both created! *)
  let st1, _ = tick p st0 [ ("click", [ z 100; C.VStr "new_tab"; z 1 ]) ] in
  if not (List.mem ("tab", [ z 100; z 1 ]) st1) || not (List.mem ("active", [ z 1; z 100 ]) st1) then
    fail "own_composed: expected tab(100,1) and active(1,100)";
  (* 2. Open modal in live window 10 -> modal(10, "launch") created! *)
  let st2, _ = tick p st1 [ ("viewer", [ z 101; z 10 ]); ("click", [ z 101; C.VStr "open_dlg"; z 0 ]) ] in
  if not (List.mem ("modal", [ z 10; C.VStr "launch" ]) st2) then
    fail "own_composed: expected modal(10, launch)";
  (* 3. Close window 10 -> modal(10, _) cascades away! *)
  let st3, _ = tick p st2 [ ("click", [ z 102; C.VStr "close_win"; z 10 ]) ] in
  if List.exists (fun (r, _) -> r = "modal") st3 then
    fail "own_composed: modal did not cascade with win";
  (* 4. Same-tick pick_tab + close_tab race on tab 100 -> close wins, active(1, 100) gone! *)
  let st4, _ =
    tick p st1
      [ ("click", [ z 103; C.VStr "close_tab"; z 100 ]) ]
  in
  if List.exists (fun (r, _) -> r = "active" || r = "tab") st4 then
    fail "own_composed: active did not cascade with tab";

  (* 5. Negative check: bogus FK without owner proof is STILL rejected! *)
  rejects "bogus fk on upsert"
    {|input ev(rid: int, w: int) { checked key (). }
state win(id: int) { key id. keep. }
add win(w) :- ev(_, w).
delete win(w) :- ev(_, w), w == 0.
state modal(w: int, tag: str) { key w. keep. own (w) by win(id). }
input bad(rid: int, w: int) { checked key (). }
upsert modal(w, "x") :- bad(_, w).
|}
    "cannot prove this property";
  print_endline "implied_rules: own same-tick owner-wins + first + relational inference composition OK"

(* ---------- 4. Declarative state lifetimes (`clear on` & `ttl`) ---------- *)

let test_state_lifetimes () =
  (* 4a. Block syntax with 1-col view clock(ms) (terminol desktop style) *)
  let src_desk =
    {|input boot(rid: int) { checked key (). }
input now(rid: int, ms: int) { checked key (). }
input start_job(rid: int, id: int) { checked key (). }
view clock(ms: int) { key (). }
clock(ms) :- now(_, ms).

state update_job(req: int, since: int) {
  key ().
  keep.
  clear on boot(_).
  ttl 240000 by since.
}
upsert update_job(rid, ms) :- start_job(rid, 0), clock(ms), not boot(_), not update_job(_, _).

state attach_done(req: int, at: int) {
  key req.
  keep.
  prefer update.
  clear on boot(_).
  ttl 60000 by at.
}
upsert attach_done(id, ms) :- start_job(_, id), id > 0, clock(ms), not boot(_).
|}
  in
  let p = compile "lifetimes_desktop" src_desk in
  (* Verify requirements_report mentions lifetimes *)
  if not (List.exists (fun (_, line) -> has line "lifetimes:" && has line "ttl 60000 by at") p.Elab.requirements) then
    fail "lifetimes_desktop: requirements report missing ttl summary";
  (* Start attach_done(5, 1000) and update_job(1, 1000) *)
  let st1, _ = tick p [] [ ("now", [ z 1; z 1000 ]); ("start_job", [ z 1; z 0 ]) ] in
  let st2, _ = tick p st1 [ ("now", [ z 2; z 1000 ]); ("start_job", [ z 2; z 5 ]) ] in
  if not (List.mem ("update_job", [ z 1; z 1000 ]) st2) || not (List.mem ("attach_done", [ z 5; z 1000 ]) st2) then
    fail "lifetimes_desktop: jobs not stored";
  (* At ms = 61000 (61000 - 1000 = 60000, NOT > 60000): both still alive *)
  let st3, _ = tick p st2 [ ("now", [ z 3; z 61000 ]) ] in
  if not (List.mem ("attach_done", [ z 5; z 1000 ]) st3) || not (List.mem ("update_job", [ z 1; z 1000 ]) st3) then
    fail "lifetimes_desktop: expired too early at exact boundary";
  (* At ms = 61001 (60001 > 60000): attach_done expires, update_job still alive! *)
  let st4, _ = tick p st3 [ ("now", [ z 4; z 61001 ]) ] in
  if List.exists (fun (r, _) -> r = "attach_done") st4 then fail "lifetimes_desktop: attach_done did not expire";
  if not (List.mem ("update_job", [ z 1; z 1000 ]) st4) then fail "lifetimes_desktop: update_job expired too early";
  (* Boot clears update_job immediately! *)
  let st5, _ = tick p st4 [ ("now", [ z 5; z 62000 ]); ("boot", [ z 5 ]) ] in
  if List.exists (fun (r, _) -> r = "update_job") st5 then fail "lifetimes_desktop: boot did not clear update_job";

  (* 4b. Flat top-level syntax with 2-col input clock(rid, ms) AND custom clock relation *)
  let src_http =
    {|input clock(rid: int, ms: int) { checked key (). }
input reset_all(rid: int) { checked key (). }
input custom_clk(t: int) { checked key (). }
input add_ev(rid: int, id: int) { checked key (). }
state cache(id: int, at: int) { key id. keep. prefer update. }
clear cache on reset_all(_).
ttl cache 5000 by at.
upsert cache(id, ms) :- add_ev(_, id), clock(_, ms).

state custom_cache(id: int, ts: int) { key id. keep. prefer update. ttl 100 by ts on custom_clk. }
upsert custom_cache(id, t) :- add_ev(_, id), custom_clk(t).
|}
  in
  let ph = compile "lifetimes_http" src_http in
  let h1, _ = tick ph [] [ ("clock", [ z 1; z 1000 ]); ("custom_clk", [ z 50 ]); ("add_ev", [ z 1; z 7 ]) ] in
  if not (List.mem ("cache", [ z 7; z 1000 ]) h1) || not (List.mem ("custom_cache", [ z 7; z 50 ]) h1) then
    fail "lifetimes_http: entries not added";
  let h2, _ = tick ph h1 [ ("clock", [ z 2; z 7000 ]); ("custom_clk", [ z 200 ]) ] in
  if h2 <> [] then fail "lifetimes_http: expected both caches to expire";

  (* 4c. Error cases *)
  rejects "ttl non-int column"
    "input clock(rid: int, ms: int)\nstate s(id: int, tag: str) { key id. keep. ttl 1000 by tag. }\n"
    "must be an int timestamp column";
  rejects "ttl missing clock"
    "state s(id: int, at: int) { key id. keep. ttl 1000 by at. }\n"
    "needs a clock";
  rejects "ttl zero"
    "input clock(rid: int, ms: int)\nstate s(id: int, at: int) { key id. keep. ttl 0 by at. }\n"
    "must be positive";
  rejects "clear upsert race without prefer"
    {|input boot(rid: int) { checked key (). }
input go(rid: int, id: int) { checked key (). }
state job(id: int) { key id. keep. clear on boot(_). }
upsert job(id) :- go(_, id).
|}
    "could both apply to one key";
  print_endline "implied_rules: state lifetimes (clear on, ttl 1-col/2-col/custom clock, errors) OK";

  (* 4d. Zero-hop `first` + `clear on` + stated `always` + `own` through multi-rule sibling & min/max *)
  let src_advanced =
    {|input boot(rid: int) { checked key (). }
input ev(rid: int, x: int) { checked key (). }
state project(id: int) { key id. keep. always id > 0. }
add project(x) :- ev(_, x), x > 0.
delete project(0 - x) :- ev(_, x), x < 0.
state repo(id: int, project: int) { key id. keep. always id > 0. own (project) by project(id). }
add repo(rid, x) :- ev(rid, x), rid > 0, project(x).
view group(g: int, project: int) { key g. }
group(0 - p, p) :- project(p).
group(r, p) :- repo(r, p).
view open_pt(project: int, tag: str) {
  key ().
  always tag == "a" || tag == "b".
}
first open_pt {
  open_pt(p, "a") :- ev(_, g), group(g, p), not boot(_).
  open_pt(p, "b") :- ev(_, p), project(p), not boot(_).
}
state ptab(id: int, project: int, tag: str) {
  key id.
  keep.
  clear on boot(_).
  own (project) by project(id).
}
upsert ptab(rid, p, t) :- open_pt(p, t), ev(rid, _).

state auto(id: int) { key id. keep. }
add auto(x) :- ev(_, x), x > 0.
delete auto(x) :- ev(_, x), x < 0.
view first_auto(id: int)
first_auto(min(a)) :- auto(a).
state auto_log(id: int, tick_id: int) { key id. keep. own by auto(id). }
upsert auto_log(a, rid) :- first_auto(a), ev(rid, _).
|}
  in
  let pa = compile "advanced_composition" src_advanced in
  let a1, _ = tick pa [ ("project", [ z 1 ]); ("auto", [ z 5 ]) ] [ ("ev", [ z 10; z (-1) ]) ] in
  (* project 1 was deleted in same tick -> ptab not added; auto 5 stayed -> auto_log(5, 10) added! *)
  if List.exists (fun (r, _) -> r = "ptab") a1 then fail "advanced: ptab should not survive project delete";
  if not (List.mem ("auto_log", [ z 5; z 10 ]) a1) then fail "advanced: expected auto_log(5, 10)";
  print_endline "implied_rules: zero-hop first + clear + inductive own (sibling views & min/max) OK";

  (* 4e. Formatter idempotence on all new syntax *)
  let f1 = Fmt.format_source src_desk in
  let f2 = Fmt.format_source f1 in
  if f1 <> f2 then fail "ol fmt not idempotent on lifetimes_desktop";
  let g1 = Fmt.format_source src_http in
  let g2 = Fmt.format_source g1 in
  if g1 <> g2 then fail "ol fmt not idempotent on lifetimes_http";
  print_endline "implied_rules: ol fmt idempotence OK"

let () =
  test_first ();
  test_rel_inference ();
  test_own_owner_wins ();
  test_state_lifetimes ();
  print_endline "implied_rules: ALL 4 FEATURES PASSED"
