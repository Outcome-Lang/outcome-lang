(* [transient R.]: a desktop app never writes R's facts to its saved state, so
   what the app shows but must not leave on the disk (decrypted messages, say)
   lives only while it runs. The compiler lists the relations, the compiled app
   carries the list (and an app compiled before there was one still loads), and
   the host (runtime/desktop/ol_desktop.ml) leaves them out of every save and
   never reads them from a saved state. A transient relation outside a desktop
   app, or one that is not state, or one a migration reads, is a compile error. *)

open Olc

let fail fmt = Printf.ksprintf (fun m -> print_endline ("transient checks: " ^ m); exit 1) fmt

let has m needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length m && (String.sub m i n = needle || go (i + 1)) in
  go 0

let app ?(desktop = true) body =
  (if desktop then "desktop \"notes\" page \"notes.html\".\nuse \"std/desktop.ol\".\n" else "")
  ^ {|
state pref(id: int, v: str) {
  key id.
  keep.
  init (1, "dark").
}
|}
  ^ body

let msg block = Printf.sprintf {|
state msg(id: int, body: str) {
  key id.
  keep.
%s
  init (0, "nothing yet").
}
|} block

let compile what text =
  try Elab.compile ~file:"transient.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let refused what text needle =
  match Elab.compile ~file:"transient.ol" text with
  | _ -> fail "%s: compiled" what
  | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: unexpected message %s" what m

let () =
  Server.quiet := true;
  (* in the relation's block, and written out *)
  let p = compile "block" (app (msg "  transient.")) in
  if p.Elab.transients <> [ "msg" ] then fail "transient. in msg's block should list msg";
  let p = compile "written out" (app (msg "") ^ "transient msg.\n") in
  if p.Elab.transients <> [ "msg" ] then fail "transient msg. should list msg";
  let p = compile "none" (app (msg "")) in
  if p.Elab.transients <> [] then fail "a program without transient has no transient relations";
  (* a transient relation still keeps its facts from tick to tick *)
  let p = compile "keep" (app (msg "  transient.")) in
  if not (List.exists (fun l -> has l "proved: keep msg") p.Elab.keys_report) then
    fail "keep msg should still be proved of a transient relation";
  refused "not a desktop app" (app ~desktop:false (msg "  transient.")) "only a desktop app";
  refused "a view" (app "view shown(id: int)\nshown(id) :- pref(id, _).\ntransient shown.\n") "only a state relation";
  refused "no relation" (app "transient nothing.\n") "there is no relation";
  (* the compiled app carries the list, and one without it reads as none *)
  let client = Server.client_artifact p in
  let a =
    { Olart.app_name = "notes"; client; page = "<html></html>"; icon = ""; widgets = []; state_props = [];
      state_keys = p.Elab.state_keys; terminal = None; stored = []; stored_props = []; stored_keys = [];
      transient = p.Elab.transients }
  in
  let back = Olart.decode_app (Olart.encode_app a) in
  if back.Olart.transient <> [ "msg" ] then fail "the compiled app should carry its transient relations";
  if back.Olart.terminal <> None then fail "the transient section must not read as a terminal's program";
  let old = Olart.decode_app (Olart.encode_app { a with Olart.transient = [] }) in
  if old.Olart.transient <> [] then fail "an app compiled without transient relations has none";
  (* with a terminal's program and a migration beside it *)
  let full = { a with Olart.terminal = Some client; stored = [ ("old_pref", "pref") ] } in
  let back = Olart.decode_app (Olart.encode_app full) in
  if back.Olart.transient <> [ "msg" ] || back.Olart.terminal = None || back.Olart.stored <> [ ("old_pref", "pref") ] then
    fail "the transient section should round trip beside a terminal and stored inputs";
  print_endline "transient checks passed"
